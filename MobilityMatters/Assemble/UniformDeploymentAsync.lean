module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# The event engine of [Shibata2018Uniform]: FIFO links, serialised actions, local messages

`Assemble/UniformDeployment.lean` (the *atomic* engine) runs `Conf.next`: in one step every
activated agent reads the same old configuration, and a move is instantaneous.  The model of
[Shibata2018Uniform] (§2.1; the authors' full text, `RECN_2018-53.pdf`, read 6 and 10 Nov 2026)
is a different one, and its `O(log n)`-memory algorithm (§3.2) needs it:

* **The ring is unidirectional**: an agent staying at `v` can only move to `v + 1`.
* **Links are FIFO queues**: "when agent `a_p` leaves `v_i` after agent `a_q`, `a_p` reaches
  `v_{i+1}` after `a_q`".  `queue p` is the sequence `q_p` of the agents in transit towards `p`
  (on the link `(p - 1, p)`), head first.
* **One agent acts at a time** (an *atomic action*): it reaches its node (when in transit) or
  starts at its node (when staying), receives all its messages, computes, broadcasts at most one
  message to the agents **staying** at its node, and leaves (appended to the tail of the queue
  of the next link) or stays.  After the action it has no message.
* **Schedules**: a schedule is a sequence of agents, and it is **fair** when every agent appears
  in it infinitely often.  The scheduled agent acts when it stays at a node or is at the **head**
  of its queue; otherwise nothing happens ([Shibata2018Uniform], §2.1: the two cases of the
  definition of an execution).
* **Tokens**: every agent's token lies on its home.  In the source no node has a token in `C₀`,
  every agent is in the **incoming buffer of its home**, so it is the first agent to act there,
  and the source's algorithms release the token at that first action.  Here the initial
  configuration puts every agent in the queue of its home link, alone (homes are distinct), so no
  agent can stay at a home before its owner has acted there; a token present from the start is
  then observed by nobody before the owner's first action, exactly as if released at it.  The
  algorithms of this model release their token at once (the restriction of the atomic engine,
  its caveat 3).
* **The view**: whether a token lies on the node, whether some **other** agent stays there (the
  source's tests "a node with a token but with no agent", "there exists no agent staying at the
  current node"; weak multiplicity detection among the agents staying at the node), and the
  messages received.  Agents are anonymous and know `n` and `k` (the source's agents know `k`,
  "or `n`, since `k` and `n` can be easily obtained if one of them is given", §2.1).
* **Halting**: an agent in a halted state neither changes its state nor leaves its node, even if
  messages are sent to it (Definition 1); an agent whose new state is halted does not leave.
* **Goal** (Definition 1, with termination detection): every agent halted, no agent in transit,
  and the positions deployed (`Deployed`, the goal of the atomic engine).
* **Time**: the source measures the **ideal time** (an agent moves to the next node, or waits
  for its next action, within one time unit).  Here the time is counted in **rounds** of the
  schedule: a round ends when every agent has been **served** since it began (it acted at its
  node, or arrived at the head of its queue).  In an execution with the source's ideal timing
  every agent is served in every time interval of length one, so a bound of `T` rounds is a
  bound of `T + 1` ideal time units; the round bound is quantified over **every** fair
  schedule and is the stronger statement.
* **Moves**: the number of **departures** (edge traversals begun).  When the goal holds no
  agent is in transit, so every departure has arrived.
* **Memory**: `⌈log₂ states⌉ + ⌈log₂ msgs⌉` bits -- the agent's state, and one message (a
  message received while waiting is kept until the next action).

This engine is used for the variant `static-ring` only (directed, static; the generator's
`UDEPLOY_EVENT_MODELS`): it has no missing edges and no counter-clockwise moves, and it reads
the variant's axes only for the goal (`ax.goal`) and the assumptions.
-/

namespace MobilityMatters.Assemble.UniformDeploymentAsync

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment (UDAxes UDGoal UInstance InstanceOk Deployed
  axesToAssumptions)
open scoped BigOperators

/-! ## Programs -/

/-- What an agent sees in an action: whether a token lies on its node, whether some other agent
**stays** at its node, and the messages it has received since its last action, oldest first. -/
structure AView (μ : Type) where
  token : Bool
  occupied : Bool
  inbox : List μ

/-- **A program** for agents that know `n` and `k`: the number of memory states and of messages,
the initial state, the halted states, and the action: from the state and the view, the new
state, the message to broadcast (if any) and whether to move to the next node. -/
structure AAlgorithm where
  states : ℕ → ℕ → ℕ
  msgs : ℕ → ℕ → ℕ
  init : (n k : ℕ) → Fin (states n k)
  halted : (n k : ℕ) → Fin (states n k) → Bool
  step : (n k : ℕ) → Fin (states n k) → AView (Fin (msgs n k)) →
    Fin (states n k) × Option (Fin (msgs n k)) × Bool

/-! ## Configurations and events -/

/-- Where an agent is: staying at a node, or in transit towards a node (in the queue of the link
that ends there). -/
inductive Where (n : ℕ) where
  | stays (p : ZMod n)
  | toward (p : ZMod n)
  deriving DecidableEq

/-- The node of a place: where the agent stays, or where it is going. -/
def Where.node {n : ℕ} : Where n → ZMod n
  | .stays p => p
  | .toward p => p

/-- **A configuration**: where every agent is, the queue of every link (indexed by the node it
ends at, head first), the state of every agent and the messages it has received and not yet
consumed. -/
structure AConf (n k : ℕ) (σ μ : Type) where
  loc : Fin k → Where n
  queue : ZMod n → List (Fin k)
  st : Fin k → σ
  inbox : Fin k → List μ

section Engine

variable (alg : AAlgorithm) {n k : ℕ} (home : Fin k → ZMod n)

/-- The configurations of the program on a ring of `n` nodes with `k` agents. -/
abbrev Cfg (alg : AAlgorithm) (n k : ℕ) : Type :=
  AConf n k (Fin (alg.states n k)) (Fin (alg.msgs n k))

/-- A token lies on `p`: `p` is a home. -/
def tokenAt (p : ZMod n) : Bool := decide (∃ j, home j = p)

/-- Some agent other than `i` stays at `p`. -/
def occupiedBy {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) (p : ZMod n) : Bool :=
  decide (∃ j, j ≠ i ∧ c.loc j = .stays p)

/-- The view of agent `i` acting at `p`. -/
def viewAt {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) (p : ZMod n) : AView μ :=
  ⟨tokenAt home p, occupiedBy c i p, c.inbox i⟩

/-- The output of agent `i` acting at `p`. -/
def outAt (c : Cfg alg n k) (i : Fin k) (p : ZMod n) :
    Fin (alg.states n k) × Option (Fin (alg.msgs n k)) × Bool :=
  alg.step n k (c.st i) (viewAt home c i p)

/-- The agent leaves: it decided to move and its new state is not halted. -/
def goesAt (c : Cfg alg n k) (i : Fin k) (p : ZMod n) : Bool :=
  (outAt alg home c i p).2.2 && !alg.halted n k (outAt alg home c i p).1

/-- **The action of agent `i` at node `p`** (the agent is at `p` and in no queue): it consumes its
messages, takes its new state, broadcasts its message (if any) to the other agents staying at
`p`, and either stays at `p` or joins the tail of the queue towards `p + 1`. -/
def actAt (c : Cfg alg n k) (i : Fin k) (p : ZMod n) : Cfg alg n k where
  loc := Function.update c.loc i
    (if goesAt alg home c i p then .toward (p + 1) else .stays p)
  queue := if goesAt alg home c i p then
      Function.update c.queue (p + 1) (c.queue (p + 1) ++ [i]) else c.queue
  st := Function.update c.st i (outAt alg home c i p).1
  inbox := fun j => if j = i then [] else
    match (outAt alg home c i p).2.1 with
    | some m => if c.loc j = .stays p then c.inbox j ++ [m] else c.inbox j
    | none => c.inbox j

/-- **Arrival**: the head `i` of the queue towards `p` leaves the queue and reaches `p`. -/
def arrive {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) (p : ZMod n) : AConf n k σ μ :=
  { c with
    loc := Function.update c.loc i (.stays p)
    queue := Function.update c.queue p (c.queue p).tail }

/-- The scheduled agent is **served**: it stays at a node, or it is the head of its queue. -/
def Served {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) : Prop :=
  match c.loc i with
  | .stays _ => True
  | .toward p => (c.queue p).head? = some i

instance {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) : Decidable (Served c i) := by
  unfold Served; cases c.loc i <;> infer_instance

/-- **One event**: the scheduled agent `i` acts, if it is served.  A halted agent staying at a
node does nothing; an agent at the head of its queue arrives and acts in the same atomic action;
an agent behind the head of its queue does nothing. -/
def event (c : Cfg alg n k) (i : Fin k) : Cfg alg n k :=
  match c.loc i with
  | .stays p => if alg.halted n k (c.st i) then c else actAt alg home c i p
  | .toward p => if (c.queue p).head? = some i then actAt alg home (arrive c i p) i p else c

end Engine

/-- A **schedule**: the agent scheduled at each event. -/
def ASchedule (k : ℕ) : Type := ℕ → Fin k

/-- A **fair** schedule: every agent appears infinitely often. -/
def Fair {k : ℕ} (sch : ASchedule k) : Prop := ∀ i t, ∃ t' ≥ t, sch t' = i

/-- **The initial configuration**: every agent in the queue towards its home, alone there, in the
initial state, with no message. -/
def initA (alg : AAlgorithm) (w : UInstance) : Cfg alg w.n w.k where
  loc i := .toward (w.start i)
  queue p := (List.finRange w.k).filter fun i => w.start i = p
  st _ := alg.init w.n w.k
  inbox _ := []

/-- **The execution** of the program on the instance under the schedule. -/
def runA (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) : ℕ → Cfg alg w.n w.k
  | 0 => initA alg w
  | t + 1 => event alg w.start (runA alg w sch t) (sch t)

/-- Agent `i` is **served at event `u`** of the execution. -/
def ServedAt (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (u : ℕ) (i : Fin w.k) :
    Prop :=
  sch u = i ∧ Served (runA alg w sch u) i

instance (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (u : ℕ) (i : Fin w.k) :
    Decidable (ServedAt alg w sch u i) := by
  unfold ServedAt; infer_instance

/-- **Rounds**: by event `t`, `j` rounds have ended (a round ends when every agent has been
served at least once since it began). -/
def ERoundsBy (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) : ℕ → ℕ → Prop
  | 0, _ => True
  | j + 1, t => ∃ s ≤ t, ERoundsBy alg w sch j s ∧
      ∀ i, ∃ u, s ≤ u ∧ u < t ∧ ServedAt alg w sch u i

/-- The position of an agent: its node, or the node it is going to. -/
def AConf.pos {n k : ℕ} {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) : ZMod n := (c.loc i).node

/-- **The goal holds**: every agent stays at a node (no agent in transit), the positions are
deployed, and every agent has halted. -/
def ADone (ax : UDAxes) (alg : AAlgorithm) (w : UInstance) (c : Cfg alg w.n w.k) : Prop :=
  (∀ i, c.loc i = .stays (c.pos i)) ∧ Deployed ax.goal c.pos ∧
    ∀ i, alg.halted w.n w.k (c.st i) = true

/-- **The program solves the instance**: the instance is well formed and every execution under a
fair schedule reaches the goal. -/
def ASolves (ax : UDAxes) (alg : AAlgorithm) (w : UInstance) : Prop :=
  InstanceOk w ∧ ∀ sch : ASchedule w.k, Fair sch → ∃ t, ADone ax alg w (runA alg w sch t)

/-- **A time bound** `T`: under every fair schedule the goal holds once `T` rounds have ended. -/
def ATimeBound (ax : UDAxes) (alg : AAlgorithm) (w : UInstance) (T : ℕ) : Prop :=
  ∀ sch : ASchedule w.k, Fair sch → ∀ t, ERoundsBy alg w sch T t →
    ADone ax alg w (runA alg w sch t)

/-- The **time**: the least time bound, `0` when there is none. -/
noncomputable def aTime (ax : UDAxes) (alg : AAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ T, ATimeBound ax alg w T then Nat.find h else 0

/-- Event `s` is a **departure**: the scheduled agent is served and is in transit afterwards. -/
def Departs (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (s : ℕ) : Prop :=
  Served (runA alg w sch s) (sch s) ∧ ∃ p, (runA alg w sch (s + 1)).loc (sch s) = .toward p

/-- **The moves by event `t`**: the departures (edge traversals begun). -/
noncomputable def aMovesBy (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (t : ℕ) :
    ℕ := by
  classical
  exact ∑ s ∈ Finset.range t, if Departs alg w sch s then 1 else 0

/-- **A move bound** `m`: no execution under a fair schedule makes more than `m` moves. -/
def AMoveBound (alg : AAlgorithm) (w : UInstance) (m : ℕ) : Prop :=
  ∀ sch : ASchedule w.k, Fair sch → ∀ t, aMovesBy alg w sch t ≤ m

/-- The **moves**: the least move bound, `0` when there is none. -/
noncomputable def aMoves (alg : AAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ m, AMoveBound alg w m then Nat.find h else 0

/-- **The assembled event model** of a variant (used for `static-ring`): the instances, team,
size and goal of the atomic engine (`UniformDeployment.assemble`), run by the event engine. -/
noncomputable def assemble (ax : UDAxes) (_goal : UDGoal) : Model where
  assumptions := axesToAssumptions ax
  World := UInstance
  Algo := AAlgorithm
  goal alg w := ASolves ax alg w
  Solves alg w := ASolves ax alg w
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits alg w := by
    classical
    exact if InstanceOk w then
      Nat.clog 2 (alg.states w.n w.k) + Nat.clog 2 (alg.msgs w.n w.k) else 0
  time alg w := by
    classical
    exact if InstanceOk w then aTime ax alg w else 0
  admits _ w := InstanceOk w
  timeBounded alg w := ∃ T, ATimeBound ax alg w T
  teamAt _ w := w.k
  moves alg w := by
    classical
    exact if InstanceOk w then aMoves alg w else 0
  movesBounded alg w := ∃ m, AMoveBound alg w m

/-- The assembled event model carries the assumptions of the variant. -/
theorem assemble_assumptions (ax : UDAxes) (g : UDGoal) :
    (assemble ax g).assumptions = axesToAssumptions ax := rfl

/-! ## The least bounds -/

theorem aTime_le (ax : UDAxes) (alg : AAlgorithm) (w : UInstance) {T : ℕ}
    (h : ATimeBound ax alg w T) : aTime ax alg w ≤ T := by
  classical
  unfold aTime
  split_ifs with hh
  · exact Nat.find_min' _ h
  · exact absurd ⟨T, h⟩ hh

theorem aMoves_le (alg : AAlgorithm) (w : UInstance) {m : ℕ} (h : AMoveBound alg w m) :
    aMoves alg w ≤ m := by
  classical
  unfold aMoves
  split_ifs with hh
  · exact Nat.find_min' _ h
  · exact absurd ⟨m, h⟩ hh

/-! ## Reachable configurations: the queues hold exactly the agents in transit -/

section Invariants

variable (alg : AAlgorithm) {n k : ℕ} (home : Fin k → ZMod n)

/-- **The queues are well formed**: an agent is in the queue towards `p` exactly when it is in
transit towards `p`, and no queue holds an agent twice. -/
def QueuesOk {σ μ : Type} (c : AConf n k σ μ) : Prop :=
  (∀ i p, c.loc i = .toward p ↔ i ∈ c.queue p) ∧ ∀ p, (c.queue p).Nodup

/-- Events of other agents do not move an agent. -/
theorem actAt_loc_ne (c : Cfg alg n k) (i j : Fin k) (p : ZMod n) (hij : j ≠ i) :
    (actAt alg home c i p).loc j = c.loc j := by
  simp [actAt, Function.update_of_ne hij]

theorem arrive_loc_ne {σ μ : Type} (c : AConf n k σ μ) (i j : Fin k) (p : ZMod n)
    (hij : j ≠ i) : (arrive c i p).loc j = c.loc j := by
  simp [arrive, Function.update_of_ne hij]

theorem event_loc_ne (c : Cfg alg n k) (i j : Fin k) (hij : j ≠ i) :
    (event alg home c i).loc j = c.loc j := by
  unfold event
  cases h : c.loc i with
  | stays p =>
    simp only
    split_ifs
    · rfl
    · exact actAt_loc_ne alg home c i j p hij
  | toward p =>
    simp only
    split_ifs
    · rw [actAt_loc_ne alg home _ i j p hij, arrive_loc_ne c i j p hij]
    · rfl

/-- The action of an agent that stays at `p` and is in no queue keeps the queues well formed. -/
theorem actAt_queuesOk (c : Cfg alg n k) (i : Fin k) (p : ZMod n) (hq : QueuesOk c)
    (hi : c.loc i = .stays p) : QueuesOk (actAt alg home c i p) := by
  obtain ⟨hmem, hnd⟩ := hq
  have hnot : ∀ r, i ∉ c.queue r := fun r hr => by
    rw [← hmem] at hr; rw [hi] at hr; cases hr
  constructor
  · intro j r
    by_cases hji : j = i
    · subst hji
      by_cases hg : goesAt alg home c j p = true
      · simp only [actAt, hg, ite_true, Function.update_self]
        by_cases hr : r = p + 1
        · subst hr; simp
        · simp [Function.update_of_ne hr, hnot r, Ne.symm hr]
      · simp only [actAt, hg, Function.update_self]
        simp [hnot r]
    · rw [actAt_loc_ne alg home c i j p hji]
      by_cases hg : goesAt alg home c i p = true
      · simp only [actAt, hg, ite_true]
        by_cases hr : r = p + 1
        · subst hr; simp [hmem, hji]
        · simp [Function.update_of_ne hr, hmem]
      · simp only [actAt, hg]
        simp [hmem]
  · intro r
    by_cases hg : goesAt alg home c i p = true
    · simp only [actAt, hg, ite_true]
      by_cases hr : r = p + 1
      · subst hr
        simp only [Function.update_self]
        exact (hnd _).append (List.nodup_singleton i) (by simp [hnot])
      · simp [Function.update_of_ne hr, hnd r]
    · simp only [actAt, hg]
      exact hnd r

/-- Arrival of the head of a queue keeps the queues well formed. -/
theorem arrive_queuesOk {σ μ : Type} (c : AConf n k σ μ) (i : Fin k) (p : ZMod n)
    (hq : QueuesOk c) (hh : (c.queue p).head? = some i) :
    QueuesOk (arrive c i p) ∧ (arrive c i p).loc i = .stays p := by
  obtain ⟨hmem, hnd⟩ := hq
  obtain ⟨rest, hrest⟩ : ∃ rest, c.queue p = i :: rest := by
    cases h : c.queue p with
    | nil => rw [h] at hh; cases hh
    | cons a l => rw [h] at hh; simp at hh; exact ⟨l, by rw [hh]⟩
  have hirest : i ∉ rest := by have := hnd p; rw [hrest] at this; exact (List.nodup_cons.mp this).1
  have hip : c.loc i = .toward p := (hmem i p).2 (by rw [hrest]; simp)
  refine ⟨⟨fun j r => ?_, fun r => ?_⟩, by simp [arrive]⟩
  · by_cases hji : j = i
    · subst hji
      simp only [arrive, Function.update_self]
      constructor
      · intro h; cases h
      · intro hr
        by_cases hrp : r = p
        · subst hrp; simp [hrest] at hr; exact absurd hr hirest
        · rw [Function.update_of_ne hrp, ← hmem, hip] at hr
          cases hr; exact absurd rfl hrp
    · rw [arrive_loc_ne c i j p hji, hmem]
      by_cases hrp : r = p
      · subst hrp
        simp [arrive, hrest, hji]
      · simp [arrive, Function.update_of_ne hrp]
  · by_cases hrp : r = p
    · subst hrp; simp only [arrive, Function.update_self, hrest, List.tail_cons]
      have := hnd r; rw [hrest] at this; exact (List.nodup_cons.mp this).2
    · simp [arrive, Function.update_of_ne hrp, hnd r]

/-- **Events keep the queues well formed.** -/
theorem event_queuesOk (c : Cfg alg n k) (i : Fin k) (hq : QueuesOk c) :
    QueuesOk (event alg home c i) := by
  unfold event
  cases h : c.loc i with
  | stays p =>
    simp only
    split_ifs
    · exact hq
    · exact actAt_queuesOk alg home c i p hq h
  | toward p =>
    simp only
    split_ifs with hh
    · obtain ⟨hq', hat⟩ := arrive_queuesOk c i p hq hh
      exact actAt_queuesOk alg home _ i p hq' hat
    · exact hq

/-- The initial configuration has well-formed queues. -/
theorem initA_queuesOk (alg : AAlgorithm) (w : UInstance) : QueuesOk (initA alg w) := by
  refine ⟨fun i p => ?_, fun p => ?_⟩
  · simp [initA]
  · exact (List.nodup_finRange w.k).filter _

/-- **Every reachable configuration has well-formed queues.** -/
theorem runA_queuesOk (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) :
    ∀ t, QueuesOk (runA alg w sch t)
  | 0 => initA_queuesOk alg w
  | t + 1 => event_queuesOk alg w.start _ _ (runA_queuesOk alg w sch t)

/-- When the goal holds, no agent is in transit, so every queue is empty. -/
theorem queue_eq_nil_of_done (ax : UDAxes) (alg : AAlgorithm) (w : UInstance)
    (sch : ASchedule w.k) (t : ℕ) (hd : ADone ax alg w (runA alg w sch t)) (p : ZMod w.n) :
    (runA alg w sch t).queue p = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  rw [← (runA_queuesOk alg w sch t).1, hd.1 i] at hi
  cases hi

end Invariants

/-! ## Fairness: every agent is served infinitely often -/

section Fairness

variable (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k)

/-- The index of an agent in a queue (its length when absent). -/
def qIndex {k : ℕ} (q : List (Fin k)) (i : Fin k) : ℕ := q.idxOf i

/-- An event of another agent does not change the queue an agent is in, and does not move it
backwards in that queue; if that agent was the head, the index drops by one. -/
theorem event_qIndex (c : Cfg alg w.n w.k) (j i : Fin w.k) (hji : j ≠ i) (p : ZMod w.n)
    (hq : QueuesOk c) (hi : c.loc i = .toward p) :
    (event alg w.start c j).loc i = .toward p ∧
      qIndex ((event alg w.start c j).queue p) i ≤ qIndex (c.queue p) i := by
  have hloc := event_loc_ne alg w.start c j i (Ne.symm hji)
  refine ⟨hloc ▸ hi, ?_⟩
  have himem : i ∈ c.queue p := (hq.1 i p).1 hi
  unfold event
  cases hjl : c.loc j with
  | stays r =>
    simp only
    split_ifs
    · exact le_rfl
    · simp only [actAt]
      split_ifs with hg
      · by_cases hr : p = r + 1
        · subst hr; simp only [Function.update_self, qIndex]
          rw [List.idxOf_append_of_mem himem]
        · simp [Function.update_of_ne hr]
      · exact le_rfl
  | toward r =>
    simp only
    split_ifs with hh
    · obtain ⟨rest, hrest⟩ : ∃ rest, c.queue r = j :: rest := by
        cases h : c.queue r with
        | nil => rw [h] at hh; cases hh
        | cons a l => rw [h] at hh; simp at hh; exact ⟨l, by rw [hh]⟩
      have hstep : qIndex ((arrive c j r).queue p) i ≤ qIndex (c.queue p) i := by
        by_cases hrp : p = r
        · subst hrp
          simp only [arrive, Function.update_self, hrest, List.tail_cons, qIndex]
          rw [hrest] at himem
          rw [List.idxOf_cons_ne rest hji]
          omega
        · simp [arrive, Function.update_of_ne hrp]
      refine le_trans ?_ hstep
      have himem' : i ∈ (arrive c j r).queue p := by
        have hq' := (arrive_queuesOk c j r hq hh).1
        rw [← hq'.1, arrive_loc_ne c j i r (Ne.symm hji)]; exact hi
      simp only [actAt]
      split_ifs with hg
      · by_cases hr : p = r + 1
        · subst hr; simp only [Function.update_self, qIndex]
          rw [List.idxOf_append_of_mem himem']
        · simp [Function.update_of_ne hr]
      · exact le_rfl
    · exact le_rfl

/-- If the head of the queue of `i` arrives, the index of `i` drops. -/
theorem event_qIndex_head (c : Cfg alg w.n w.k) (j i : Fin w.k) (hji : j ≠ i) (p : ZMod w.n)
    (hq : QueuesOk c) (hi : c.loc i = .toward p) (hj : (c.queue p).head? = some j) :
    qIndex ((event alg w.start c j).queue p) i < qIndex (c.queue p) i := by
  have himem : i ∈ c.queue p := (hq.1 i p).1 hi
  obtain ⟨rest, hrest⟩ : ∃ rest, c.queue p = j :: rest := by
    cases h : c.queue p with
    | nil => rw [h] at hj; cases hj
    | cons a l => rw [h] at hj; simp at hj; exact ⟨l, by rw [hj]⟩
  have hjl : c.loc j = .toward p := (hq.1 j p).2 (by rw [hrest]; simp)
  have harr : qIndex ((arrive c j p).queue p) i < qIndex (c.queue p) i := by
    simp only [arrive, Function.update_self, hrest, List.tail_cons, qIndex]
    rw [List.idxOf_cons_ne rest hji]
    omega
  have himem' : i ∈ (arrive c j p).queue p := by
    have hq' := (arrive_queuesOk c j p hq hj).1
    rw [← hq'.1, arrive_loc_ne c j i p (Ne.symm hji)]; exact hi
  unfold event
  rw [hjl]
  simp only [hj, ite_true]
  refine lt_of_le_of_lt ?_ harr
  simp only [actAt]
  split_ifs with hg
  · by_cases hr : p = p + 1
    · rw [← hr]; simp only [Function.update_self, qIndex]
      rw [List.idxOf_append_of_mem himem']
    · simp [Function.update_of_ne hr]
  · exact le_rfl

/-- Another agent's event keeps the head of a queue. -/
theorem event_head_ne (c : Cfg alg w.n w.k) (a j : Fin w.k) (haj : a ≠ j) (p : ZMod w.n)
    (hj : (c.queue p).head? = some j) : ((event alg w.start c a).queue p).head? = some j := by
  have hne : ∀ (l : List (Fin w.k)) (x : Fin w.k), l.head? = some j → (l ++ [x]).head? = some j := by
    intro l x hl; cases l with
    | nil => cases hl
    | cons b l => simpa using hl
  have hact : ∀ (d : Cfg alg w.n w.k) (r : ZMod w.n), (d.queue p).head? = some j →
      ((actAt alg w.start d a r).queue p).head? = some j := by
    intro d r hd
    simp only [actAt]
    split_ifs
    · by_cases hr : p = r + 1
      · subst hr; simp only [Function.update_self]; exact hne _ _ hd
      · simp [Function.update_of_ne hr, hd]
    · exact hd
  unfold event
  cases hal : c.loc a with
  | stays r =>
    simp only
    split_ifs
    · exact hj
    · exact hact c r hj
  | toward r =>
    simp only
    split_ifs with hh
    · apply hact
      by_cases hrp : p = r
      · subst hrp; rw [hj] at hh; cases hh; exact absurd rfl haj
      · simp [arrive, Function.update_of_ne hrp, hj]
    · exact hj

/-- An agent not scheduled in `[t, u)` is where it was at `t`. -/
theorem loc_const (i : Fin w.k) (t : ℕ) :
    ∀ u, t ≤ u → (∀ v, t ≤ v → v < u → sch v ≠ i) →
      (runA alg w sch u).loc i = (runA alg w sch t).loc i := by
  intro u
  induction u with
  | zero => intro h0 _; have : t = 0 := by omega
            subst this; rfl
  | succ u ih =>
    intro htu hne
    by_cases hu : t ≤ u
    · show (event alg w.start _ _).loc i = _
      rw [event_loc_ne alg w.start _ _ i (Ne.symm (hne u hu (by omega)))]
      exact ih hu (fun v hv1 hv2 => hne v hv1 (by omega))
    · have : t = u + 1 := by omega
      subst this; rfl

/-- While the head `j` of the queue of `i` is not scheduled, it stays the head, and `i` stays in
the queue, not further back. -/
theorem head_const (i j : Fin w.k) (p : ZMod w.n) (t : ℕ)
    (hi : (runA alg w sch t).loc i = .toward p)
    (hj : ((runA alg w sch t).queue p).head? = some j) :
    ∀ u, t ≤ u → (∀ v, t ≤ v → v < u → sch v ≠ j) →
      ((runA alg w sch u).queue p).head? = some j ∧
      (i ≠ j → (runA alg w sch u).loc i = .toward p ∧
        qIndex ((runA alg w sch u).queue p) i ≤ qIndex ((runA alg w sch t).queue p) i) := by
  intro u
  induction u with
  | zero => intro h0 _; have : t = 0 := by omega
            subst this; exact ⟨hj, fun _ => ⟨hi, le_rfl⟩⟩
  | succ u ih =>
    intro htu hne
    by_cases hu : t ≤ u
    · obtain ⟨hh, hrest⟩ := ih hu (fun v hv1 hv2 => hne v hv1 (by omega))
      have hsj : sch u ≠ j := hne u hu (by omega)
      refine ⟨event_head_ne alg w _ _ j hsj p hh, fun hij => ?_⟩
      obtain ⟨hl, hidx⟩ := hrest hij
      by_cases hsi : sch u = i
      · -- `i` is not the head: its event does nothing
        have hnot : ¬ ((runA alg w sch u).queue p).head? = some i := by
          rw [hh]; intro h; cases h; exact hij rfl
        have : runA alg w sch (u + 1) = runA alg w sch u := by
          show event alg w.start _ (sch u) = _
          rw [hsi]; unfold event; rw [hl]; simp [hnot]
        rw [this]; exact ⟨hl, hidx⟩
      · obtain ⟨h1, h2⟩ := event_qIndex alg w (runA alg w sch u) (sch u) i hsi p
          (runA_queuesOk alg w sch u) hl
        exact ⟨h1, h2.trans hidx⟩
    · have : t = u + 1 := by omega
      subst this; exact ⟨hj, fun _ => ⟨hi, le_rfl⟩⟩

/-- The first time at or after `t` at which `i` is scheduled. -/
theorem first_sched (hf : Fair sch) (i : Fin w.k) (t : ℕ) :
    ∃ t₀, t ≤ t₀ ∧ sch t₀ = i ∧ ∀ v, t ≤ v → v < t₀ → sch v ≠ i := by
  classical
  have hex : ∃ t₀, t ≤ t₀ ∧ sch t₀ = i := hf i t
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun v hv1 hv2 hv3 => Nat.find_min hex hv2 ⟨hv1, hv3⟩⟩

/-- **Fairness serves**: under a fair schedule every agent is served at some event at or after
every time. -/
theorem fair_served (hf : Fair sch) (i : Fin w.k) (t : ℕ) : ∃ u ≥ t, ServedAt alg w sch u i := by
  classical
  rcases hloc : (runA alg w sch t).loc i with p | p
  · obtain ⟨t₀, ht₀, hs₀, hmin⟩ := first_sched w sch hf i t
    refine ⟨t₀, ht₀, hs₀, ?_⟩
    unfold Served
    rw [loc_const alg w sch i t t₀ ht₀ hmin, hloc]; trivial
  · -- strong induction on the index of `i` in its queue
    suffices H : ∀ m, ∀ t, (runA alg w sch t).loc i = .toward p →
        qIndex ((runA alg w sch t).queue p) i = m → ∃ u ≥ t, ServedAt alg w sch u i from
      H _ t hloc rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t hl hm
      have himem : i ∈ (runA alg w sch t).queue p := ((runA_queuesOk alg w sch t).1 i p).1 hl
      obtain ⟨j, hj⟩ : ∃ j, ((runA alg w sch t).queue p).head? = some j := by
        cases h : (runA alg w sch t).queue p with
        | nil => rw [h] at himem; cases himem
        | cons a l => exact ⟨a, rfl⟩
      obtain ⟨t₀, ht₀, hs₀, hmin⟩ := first_sched w sch hf j t
      obtain ⟨hh, hrest⟩ := head_const alg w sch i j p t hl hj t₀ ht₀ hmin
      by_cases hij : i = j
      · subst hij
        refine ⟨t₀, ht₀, hs₀, ?_⟩
        have hl0 : (runA alg w sch t₀).loc i = .toward p := by
          rw [loc_const alg w sch i t t₀ ht₀ hmin, hl]
        unfold Served; rw [hl0]; exact hh
      · obtain ⟨hl0, hidx⟩ := hrest hij
        have hlt := event_qIndex_head alg w (runA alg w sch t₀) j i (Ne.symm hij) p
          (runA_queuesOk alg w sch t₀) hl0 hh
        have hl1 := (event_qIndex alg w (runA alg w sch t₀) j i (Ne.symm hij) p
          (runA_queuesOk alg w sch t₀) hl0).1
        have hrun : runA alg w sch (t₀ + 1) = event alg w.start (runA alg w sch t₀) j := by
          show event alg w.start _ (sch t₀) = _; rw [hs₀]
        obtain ⟨u, hu, hsu⟩ := ih _ (by rw [← hm]; exact lt_of_lt_of_le hlt hidx) (t₀ + 1)
          (by rw [hrun]; exact hl1) (by rw [hrun])
        exact ⟨u, by omega, hsu⟩

/-- **Rounds never stop ending** under a fair schedule. -/
theorem fair_rounds (hf : Fair sch) : ∀ R, ∃ t, ERoundsBy alg w sch R t
  | 0 => ⟨0, trivial⟩
  | R + 1 => by
    classical
    obtain ⟨s, hs⟩ := fair_rounds hf R
    choose u hu hsu using fun i => fair_served alg w sch hf i s
    refine ⟨s + 1 + Finset.univ.sup u, s, by omega, hs, fun i => ⟨u i, hu i, ?_, hsu i⟩⟩
    have : u i ≤ Finset.univ.sup u := Finset.le_sup (Finset.mem_univ i)
    omega

/-- Rounds are monotone in the time. -/
theorem eRoundsBy_mono {R t t' : ℕ} (h : ERoundsBy alg w sch R t) (htt : t ≤ t') :
    ERoundsBy alg w sch R t' := by
  cases R with
  | zero => trivial
  | succ R =>
    obtain ⟨s, hs, hR, hall⟩ := h
    exact ⟨s, by omega, hR, fun i => by
      obtain ⟨u, h1, h2, h3⟩ := hall i; exact ⟨u, h1, by omega, h3⟩⟩

/-- **A time bound gives the goal**: under every fair schedule the goal is reached. -/
theorem solves_of_timeBound (ax : UDAxes) (hw : InstanceOk w) {T : ℕ}
    (hT : ATimeBound ax alg w T) : ASolves ax alg w :=
  ⟨hw, fun sch hf => by
    obtain ⟨t, ht⟩ := fair_rounds alg w sch hf T
    exact ⟨t, hT sch hf t ht⟩⟩

/-- **Rounds count services**: once `R` rounds have ended by `t`, every agent has been served at
`R` distinct events before `t`. -/
theorem served_count_of_rounds :
    ∀ R t, ERoundsBy alg w sch R t → ∀ i,
      R ≤ ((Finset.range t).filter fun u => ServedAt alg w sch u i).card
  | 0, _, _, _ => Nat.zero_le _
  | R + 1, t, ⟨s, hs, hR, hall⟩, i => by
    classical
    obtain ⟨u, hsu, hut, hserv⟩ := hall i
    have ih := served_count_of_rounds R s hR i
    have hsub : insert u ((Finset.range s).filter fun v => ServedAt alg w sch v i) ⊆
        (Finset.range t).filter fun v => ServedAt alg w sch v i := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hut, hserv⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp h1; omega), h2⟩
    have hnot : u ∉ (Finset.range s).filter fun v => ServedAt alg w sch v i := by
      intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

end Fairness

end MobilityMatters.Assemble.UniformDeploymentAsync
