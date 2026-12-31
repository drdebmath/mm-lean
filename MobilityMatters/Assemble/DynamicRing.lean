module

public import MobilityMatters.Assemble.DynamicGraph
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-! A synchronous deterministic team on a 1-interval-connected dynamic ring. -/
namespace MobilityMatters.Assemble.DynamicRing

open MobilityMatters.Assemble.DynamicGraph

/-- Any prescribed sequence of requests can be blocked at the starting node. -/
theorem fixed_start_blocking (n : ℕ) (start target : Fin (n + 3))
    (hne : target ≠ start) (requests : ℕ → Request (Fin (n + 3))) :
    MobilityMatters.Graphs.OneIntervalConnected (fun t =>
      block (SimpleGraph.cycleGraph (n + 3)) start (requests t)) ∧
    ¬ ∃ t : ℕ, (fun _ : ℕ => start) t = target := by
  apply cycle_blocked_run_misses n start target hne requests (fun _ => start) rfl
  intro t
  exact (block_move _ _ _).symm


open MobilityMatters.Formalization

/-- Ring size is `n + 3`; the known upper bound may exceed it by `boundSlack`.
Starts are indexed by the world's team. -/
structure World where
  n : ℕ
  team : ℕ
  start : Fin team → Fin (n + 3)
  boundSlack : ℕ := 0
  /-- The adversary chooses each agent's private orientation; `true` reverses
  the reference direction. Only indices below `team` are used. -/
  reversed : ℕ → Bool := fun _ => false

inductive Action where
  | stay | port0 | port1 | terminate
  deriving DecidableEq

/-- Local multiplicity includes stopped agents. A failed move is visible next round.
The current round's edge deletion is chosen after the computation. -/
structure View where
  nearby : ℕ
  lastBlocked : Bool
  /-- The common upper bound on ring size supplied to each agent. -/
  upperBound : ℕ
  /-- Other agents at the node, split by their positions. Port numbers are local. -/
  atNode : ℕ
  onPort0 : ℕ
  onPort1 : ℕ
  ownPort : Option Bool
  /-- The previous attempt to acquire a port was refused. -/
  lastFailed : Bool

structure Algorithm (State : Type) where
  k : ℕ
  initial : Fin k → State
  program : View → State → State × Action

variable {State : Type}

structure Config (a : Algorithm State) (w : World) where
  pos : Fin a.k → Fin (w.n + 3)
  state : Fin a.k → State
  stopped : Fin a.k → Bool
  lastBlocked : Fin a.k → Bool
  /-- `some false` and `some true` are the two reference ports. -/
  port : Fin a.k → Option Bool
  lastFailed : Fin a.k → Bool

/-- The absent edge is represented by its endpoints; `none` is the whole ring. -/
abbrev Deletion (w : World) := Option (Fin (w.n + 3) × Fin (w.n + 3))

def snapshot (w : World) : Deletion w → SimpleGraph (Fin (w.n + 3))
  | none => SimpleGraph.cycleGraph (w.n + 3)
  | some (x, y) => deleteEdge (SimpleGraph.cycleGraph (w.n + 3)) x y

theorem snapshot_connected (w : World) (d : Deletion w) : (snapshot w d).Connected := by
  cases d with
  | none => exact SimpleGraph.cycleGraph_connected
  | some e => exact cycle_deleteEdge_connected w.n e.1 e.2

/-- A reference port expressed in the agent's private orientation. -/
def localPort (w : World) (i : Fin k) (p : Option Bool) : Option Bool :=
  p.map (fun b => xor b (w.reversed i.val))

def observation (a : Algorithm State) (w : World) (c : Config a w) (i : Fin a.k) : View :=
  let others := Finset.univ.filter fun j : Fin a.k => j ≠ i ∧ c.pos j = c.pos i
  ⟨(Finset.univ.filter fun j => c.pos j = c.pos i).card, c.lastBlocked i,
    w.n + 3 + w.boundSlack,
    (others.filter fun j => c.port j = none).card,
    (others.filter fun j => localPort w i (c.port j) = some false).card,
    (others.filter fun j => localPort w i (c.port j) = some true).card,
    localPort w i (c.port i), c.lastFailed i⟩

theorem observation_size_le_bound (a : Algorithm State) (w : World)
    (c : Config a w) (i : Fin a.k) :
    w.n + 3 ≤ (observation a w c i).upperBound := by
  simp [observation]

def request {n : ℕ} (p : Fin (n + 3)) : Action → Request (Fin (n + 3))
  | .stay | .terminate => .wait
  | .port0 => .move (p + 1)
  | .port1 => .move (p - 1)

/-- Interpret a local port in the agent's private orientation. -/
def agentRequest (w : World) (i : Fin k) (p : Fin (w.n + 3)) (act : Action) :
    Request (Fin (w.n + 3)) :=
  if w.reversed i.val then
    match act with
    | .port0 => request p .port1
    | .port1 => request p .port0
    | _ => request p act
  else request p act

/-- Both ports are edges of the underlying cycle. -/
theorem request_is_cycle_edge {n : ℕ} (p u : Fin (n + 3)) (a : Action)
    (h : request p a = .move u) : (SimpleGraph.cycleGraph (n + 3)).Adj p u := by
  cases a with
  | stay | terminate => simp [request] at h
  | port0 =>
    simp only [request, Request.move.injEq] at h
    subst u
    have hm : p + 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet p := by
      rw [show (SimpleGraph.cycleGraph (n + 3)).neighborSet p = {p - 1, p + 1} from
        SimpleGraph.cycleGraph_neighborSet]
      simp
    exact hm
  | port1 =>
    simp only [request, Request.move.injEq] at h
    subst u
    have hm : p - 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet p := by
      rw [show (SimpleGraph.cycleGraph (n + 3)).neighborSet p = {p - 1, p + 1} from
        SimpleGraph.cycleGraph_neighborSet]
      simp
    exact hm

def proposed (a : Algorithm State) (w : World) (c : Config a w) (i : Fin a.k) : State × Action :=
  if c.stopped i then (c.state i, .stay)
  else a.program (observation a w c i) (c.state i)

/-- A physical port is a node together with a reference direction. -/
def desiredPort (w : World) (i : Fin k) (act : Action) : Option Bool :=
  match act with
  | .port0 => some (w.reversed i.val)
  | .port1 => some (!w.reversed i.val)
  | _ => none

/-- An agent may request an unoccupied port, or the port it already occupies.
A port occupied at the start of a round is reserved for its occupant throughout
that round, including when the occupant leaves it. -/
def eligible (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k) : Prop :=
  c.pos i = v ∧ desiredPort w i (proposed a w c i).2 = some p ∧
    ∀ j, j ≠ i → c.pos j = v → c.port j ≠ some p

/-- Ties are resolved by a fixed order on the agents. Every nonempty set of
eligible requesters has one winner; indices are not exposed in a view. -/
noncomputable def winner (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool) : Option (Fin a.k) := by
  classical
  let candidates := Finset.univ.filter (eligible a w c v p)
  exact if h : candidates.Nonempty then some (candidates.min' h) else none

theorem winner_eligible (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (h : winner a w c v p = some i) : eligible a w c v p i := by
  classical
  unfold winner at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst i
    exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  · simp at h

theorem winner_exists (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool)
    (h : ∃ i, eligible a w c v p i) : ∃ i, winner a w c v p = some i := by
  classical
  have hn : (Finset.univ.filter (eligible a w c v p)).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  unfold winner
  simp only [dif_pos hn]
  exact ⟨_, rfl⟩

theorem winner_of_unique (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i)
    (hu : ∀ j, eligible a w c v p j → j = i) : winner a w c v p = some i := by
  obtain ⟨j, hj⟩ := winner_exists a w c v p ⟨i, hi⟩
  have := hu j (winner_eligible a w c v p j hj)
  simpa [this] using hj

/-- A legal decision for each physical port in a configuration. -/
structure Arbitration (a : Algorithm State) (w : World) (c : Config a w) where
  select : Fin (w.n + 3) → Bool → Option (Fin a.k)
  eligible_of_select : ∀ v p i, select v p = some i → eligible a w c v p i
  select_of_nonempty : ∀ v p, (∃ i, eligible a w c v p i) → ∃ i, select v p = some i

/-- The previous fixed-priority rule is one legal adversary choice. -/
noncomputable def priorityArbitration (a : Algorithm State) (w : World)
    (c : Config a w) : Arbitration a w c where
  select := winner a w c
  eligible_of_select := winner_eligible a w c
  select_of_nonempty := winner_exists a w c

theorem arbitration_of_unique (a : Algorithm State) (w : World) (c : Config a w)
    (arb : Arbitration a w c) (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i)
    (hu : ∀ j, eligible a w c v p j → j = i) : arb.select v p = some i := by
  obtain ⟨j, hj⟩ := arb.select_of_nonempty v p ⟨i, hi⟩
  have := hu j (arb.eligible_of_select v p j hj)
  simpa [this] using hj

def granted (a : Algorithm State) (w : World) (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) : Prop :=
  ∃ p, desiredPort w i (proposed a w c i).2 = some p ∧
    arb.select (c.pos i) p = some i

/-- A physical port grants access to at most one agent in a round. -/
theorem granted_unique (a : Algorithm State) (w : World) (c : Config a w)
    (arb : Arbitration a w c)
    (i j : Fin a.k) (p : Bool) (hpos : c.pos i = c.pos j)
    (hi : arb.select (c.pos i) p = some i)
    (hj : arb.select (c.pos j) p = some j) : i = j := by
  rw [hpos] at hi
  exact Option.some.inj (hi.symm.trans hj)

/-- If precisely two agents are eligible for one physical port, the
arbiter selects one of them and cannot select the other. -/
theorem two_contenders_one_winner (a : Algorithm State) (w : World) (c : Config a w)
    (v : Fin (w.n + 3)) (p : Bool) (arb : Arbitration a w c)
    (i j : Fin a.k) (hne : i ≠ j)
    (hi : eligible a w c v p i)
    (only : ∀ k, eligible a w c v p k → k = i ∨ k = j) :
    (arb.select v p = some i ∧ arb.select v p ≠ some j) ∨
    (arb.select v p = some j ∧ arb.select v p ≠ some i) := by
  obtain ⟨k, hk⟩ := arb.select_of_nonempty v p ⟨i, hi⟩
  rcases only k (arb.eligible_of_select v p k hk) with rfl | rfl
  · left
    exact ⟨hk, fun hj => hne (Option.some.inj (hk.symm.trans hj))⟩
  · right
    exact ⟨hk, fun hi' => hne (Option.some.inj (hi'.symm.trans hk))⟩

/-- A granted request cannot take a port held by another agent at the
beginning of the round. -/
theorem granted_respects_occupant (a : Algorithm State) (w : World) (c : Config a w)
    (arb : Arbitration a w c)
    (i j : Fin a.k) (p : Bool) (hne : j ≠ i)
    (hpos : c.pos j = c.pos i) (hport : c.port j = some p)
    (hw : arb.select (c.pos i) p = some i) : False := by
  exact (arb.eligible_of_select (c.pos i) p i hw).2.2 j hne hpos hport

/-- The phase choices of Figure 1, parameterised by the counters maintained by
`Explore`. The blocked-streak threshold is interpreted as at least `N - 1`:
using equality misses longer streaks when `N` strictly exceeds the ring size. Times and blocked streaks are counts of completed rounds. The rule
is separated from the round engine while the round convention is being bridged. -/
inductive KnownNPhase where
  | init | bounce | forward
  deriving DecidableEq

def knownNRule (v : View) (phase : KnownNPhase) (elapsed blocked : ℕ) : KnownNPhase × Action :=
  if elapsed ≥ 3 * v.upperBound - 6 then (phase, .terminate)
  else match phase with
    | .bounce => (.bounce, .port1)
    | .forward => (.forward, .port0)
    | .init =>
      if (elapsed ≥ 2 * v.upperBound - 4 ∧ blocked ≥ v.upperBound - 1) ∨
          v.lastFailed = true ∨ (v.ownPort = none ∧ v.onPort0 > 0) then
        (.bounce, .port1)
      else if (v.ownPort = some false ∧ v.atNode > 0) ∨
          elapsed ≥ 2 * v.upperBound - 4 then
        (.forward, .port0)
      else (.init, .port0)

theorem knownNRule_terminates_at_bound (v : View) (phase : KnownNPhase)
    (elapsed blocked : ℕ) (h : elapsed ≥ 3 * v.upperBound - 6) :
    (knownNRule v phase elapsed blocked).2 = .terminate := by
  simp [knownNRule, h]

theorem knownNRule_bounces_on_refusal (v : View) (elapsed blocked : ℕ)
    (ht : elapsed < 3 * v.upperBound - 6) (hf : v.lastFailed = true) :
    knownNRule v .init elapsed blocked = (.bounce, .port1) := by
  simp [knownNRule, Nat.not_le_of_gt ht, hf]

/-- A streak that exceeds the threshold still triggers a bounce. -/
theorem knownNRule_bounces_on_long_streak (v : View) (elapsed blocked : ℕ)
    (ht : elapsed < 3 * v.upperBound - 6)
    (hlate : elapsed ≥ 2 * v.upperBound - 4)
    (hblocked : blocked ≥ v.upperBound - 1) :
    knownNRule v .init elapsed blocked = (.bounce, .port1) := by
  simp [knownNRule, Nat.not_le_of_gt ht, hlate, hblocked]

def knownNPhaseCode : KnownNPhase → ℕ
  | .init => 0 | .bounce => 1 | .forward => 2

def knownNPhaseOfCode (n : ℕ) : KnownNPhase :=
  if n = 0 then .init else if n = 1 then .bounce else .forward

/-- Counter encoding used by the two identical agents: completed rounds,
phase, and the previous consecutive blocked-round count. -/
def knownNState (elapsed : ℕ) (phase : KnownNPhase) (blocked : ℕ) : ℕ :=
  Nat.pair elapsed (Nat.pair (knownNPhaseCode phase) blocked)

def knownNProgram (v : View) (s : ℕ) : ℕ × Action :=
  let elapsed := (Nat.unpair s).1
  let phase := knownNPhaseOfCode (Nat.unpair (Nat.unpair s).2).1
  let oldBlocked := (Nat.unpair (Nat.unpair s).2).2
  let blocked := if v.lastBlocked then oldBlocked + 1 else 0
  let result := knownNRule v phase elapsed blocked
  (knownNState (elapsed + 1) result.1 blocked, result.2)

def knownNAlgorithm : Algorithm ℕ where
  k := 2
  initial := fun _ => knownNState 0 .init 0
  program := knownNProgram

theorem knownNProgram_clock (v : View) (s : ℕ) :
    (Nat.unpair (knownNProgram v s).1).1 = (Nat.unpair s).1 + 1 := by
  simp [knownNProgram, knownNState, Nat.unpair_pair]

theorem knownNProgram_stops (v : View) (s : ℕ)
    (h : (Nat.unpair s).1 ≥ 3 * v.upperBound - 6) :
    (knownNProgram v s).2 = .terminate := by
  exact knownNRule_terminates_at_bound v _ _ _ h

noncomputable def step (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) : Config a w := by
  classical
  let req := fun i => agentRequest w i (c.pos i) (proposed a w c i).2
  let access := fun i => decide (granted a w c arb i)
  let nextPos := fun i => if access i then move (snapshot w d) (c.pos i) (req i) else c.pos i
  exact {
    pos := nextPos
    state := fun i => (proposed a w c i).1
    stopped := fun i => c.stopped i || decide ((proposed a w c i).2 = .terminate)
    lastBlocked := fun i => access i && decide (nextPos i = c.pos i)
    port := fun i => match desiredPort w i (proposed a w c i).2 with
      | none => c.port i
      | some p => if access i && decide (nextPos i = c.pos i) then some p else none
    lastFailed := fun i => (desiredPort w i (proposed a w c i).2).isSome && !access i
  }

/-- If an agent occupies a port after a round, it has not changed nodes. -/
theorem step_port_stays (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (p : Bool)
    (hp : (step a w d c arb).port i = some p) : (step a w d c arb).pos i = c.pos i := by
  classical
  cases hd : desiredPort w i (proposed a w c i).2 with
  | none =>
    have hn : ¬ granted a w c arb i := by
      intro ⟨q, hq, _⟩
      rw [hd] at hq
      contradiction
    simp [step, hn]
  | some q =>
    by_cases hg : granted a w c arb i
    · by_cases hm : move (snapshot w d) (c.pos i)
        (agentRequest w i (c.pos i) (proposed a w c i).2) = c.pos i
      · simp [step, hg, hm]
      · simp [step, hd, hg, hm] at hp
    · simp [step, hg]

/-- A port occupant either remained on its old port without requesting another,
or was granted that port and failed to traverse its missing edge. -/
theorem step_port_origin (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (p : Bool)
    (hp : (step a w d c arb).port i = some p) :
    (c.port i = some p ∧ desiredPort w i (proposed a w c i).2 = none) ∨
    (desiredPort w i (proposed a w c i).2 = some p ∧
      arb.select (c.pos i) p = some i) := by
  classical
  cases hd : desiredPort w i (proposed a w c i).2 with
  | none =>
    left
    exact ⟨by simpa [step, hd] using hp, rfl⟩
  | some q =>
    by_cases hg : granted a w c arb i
    · by_cases hm : move (snapshot w d) (c.pos i)
        (agentRequest w i (c.pos i) (proposed a w c i).2) = c.pos i
      · have heq : q = p := by simpa [step, hd, hg, hm] using hp
        subst q
        obtain ⟨r, hr, hw⟩ := hg
        rw [hd] at hr
        have heq : r = p := Option.some.inj hr.symm
        right
        exact ⟨rfl, by simpa [heq] using hw⟩
      · simp [step, hd, hg, hm] at hp
    · simp [step, hd, hg] at hp

/-- No two agents occupy the same physical port. -/
def PortExclusive (a : Algorithm State) (w : World) (c : Config a w) : Prop :=
  ∀ i j p, c.pos i = c.pos j → c.port i = some p → c.port j = some p → i = j

theorem step_preserves_port_exclusive (a : Algorithm State) (w : World)
    (d : Deletion w) (c : Config a w) (arb : Arbitration a w c) (hc : PortExclusive a w c) :
    PortExclusive a w (step a w d c arb) := by
  intro i j p hp hi hj
  have hpos : c.pos i = c.pos j := by
    rw [step_port_stays a w d c arb i p hi, step_port_stays a w d c arb j p hj] at hp
    exact hp
  rcases step_port_origin a w d c arb i p hi with hi | hi <;>
    rcases step_port_origin a w d c arb j p hj with hj | hj
  · exact hc i j p hpos hi.1 hj.1
  · by_contra hne
    exact granted_respects_occupant a w c arb j i p hne hpos hi.1 hj.2
  · by_contra hne
    exact granted_respects_occupant a w c arb i j p (Ne.symm hne) hpos.symm hj.1 hi.2
  · exact granted_unique a w c arb i j p hpos hi.2 hj.2

theorem step_pos_granted (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (hg : granted a w c arb i) :
    (step a w d c arb).pos i =
      move (snapshot w d) (c.pos i) (agentRequest w i (c.pos i) (proposed a w c i).2) := by
  classical
  simp [step, hg]

def initialConfig (a : Algorithm State) (w : World) (h : w.team = a.k) : Config a w where
  pos i := w.start (Fin.cast h.symm i)
  state := a.initial
  stopped := fun _ => false
  lastBlocked := fun _ => false
  port := fun _ => none
  lastFailed := fun _ => false

/-- A round-indexed adversarial policy, choosing legally at every configuration. -/
abbrev ArbitrationSchedule (a : Algorithm State) (w : World) :=
  (t : ℕ) → (c : Config a w) → Arbitration a w c

noncomputable def prioritySchedule (a : Algorithm State) (w : World) : ArbitrationSchedule a w :=
  fun _ c => priorityArbitration a w c

noncomputable def run (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) : ℕ → Config a w
  | 0 => initialConfig a w h
  | t + 1 => step a w (schedule t) (run a w h schedule arbs t)
      (arbs t (run a w h schedule arbs t))


/-- Until it stops, each agent's clock is the number of completed rounds. -/
theorem knownN_clock (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w) (t : ℕ) (i : Fin 2) :
    (run knownNAlgorithm w h schedule arbs t).stopped i = true ∨
    (Nat.unpair ((run knownNAlgorithm w h schedule arbs t).state i)).1 = t := by
  induction t with
  | zero =>
    right
    simp [run, initialConfig, knownNAlgorithm, knownNState, Nat.unpair_pair]
  | succ t ih =>
    rcases ih with hs | hc
    · left
      simp [run, step, hs]
    · by_cases hs : (run knownNAlgorithm w h schedule arbs t).stopped i = true
      · left
        simp [run, step, hs]
      · right
        have hfalse : (run knownNAlgorithm w h schedule arbs t).stopped i = false := by
          cases hv : (run knownNAlgorithm w h schedule arbs t).stopped i <;> simp_all
        change (Nat.unpair (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).1).1 = t + 1
        rw [show proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i =
          knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
            ((run knownNAlgorithm w h schedule arbs t).state i) by simp only [proposed, hfalse, Bool.false_eq_true, ↓reduceIte]; rfl]
        rw [knownNProgram_clock, hc]

/-- With this engine's convention a terminate decision made at configuration T
is recorded in configuration T+1. This theorem does not assert coverage. -/
theorem knownN_stops_by_succ_bound (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w) (i : Fin 2) :
    (run knownNAlgorithm w h schedule arbs (3 * (w.n + 3 + w.boundSlack) - 6 + 1)).stopped i = true := by
  let T := 3 * (w.n + 3 + w.boundSlack) - 6
  rcases knownN_clock w h schedule arbs T i with hs | hc
  · change (step knownNAlgorithm w (schedule T) (run knownNAlgorithm w h schedule arbs T) (arbs T (run knownNAlgorithm w h schedule arbs T))).stopped i = true
    simp [step, hs]
  · by_cases hs : (run knownNAlgorithm w h schedule arbs T).stopped i = true
    · change (step knownNAlgorithm w (schedule T) (run knownNAlgorithm w h schedule arbs T) (arbs T (run knownNAlgorithm w h schedule arbs T))).stopped i = true
      simp [step, hs]
    · have hfalse : (run knownNAlgorithm w h schedule arbs T).stopped i = false := by
        cases hv : (run knownNAlgorithm w h schedule arbs T).stopped i <;> simp_all
      have hstop : (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs T) i)
          ((run knownNAlgorithm w h schedule arbs T).state i)).2 = .terminate := by
        apply knownNProgram_stops
        simpa [observation, T] using hc.ge
      change (step knownNAlgorithm w (schedule T) (run knownNAlgorithm w h schedule arbs T) (arbs T (run knownNAlgorithm w h schedule arbs T))).stopped i = true
      have hp : (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs T) i).2 = .terminate := by
        simp only [proposed, hfalse, Bool.false_eq_true, ↓reduceIte]
        change (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs T) i)
          ((run knownNAlgorithm w h schedule arbs T).state i)).2 = .terminate
        exact hstop
      simp only [step, hp, decide_true, Bool.or_true]

/-- Every configuration reachable from an initially empty set of ports has
exclusive port occupancy. -/
theorem run_port_exclusive (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (t : ℕ) : PortExclusive a w (run a w h schedule arbs t) := by
  induction t with
  | zero => simp [PortExclusive, run, initialConfig]
  | succ t ih => exact step_preserves_port_exclusive a w (schedule t) _ (arbs t _) ih

def CoveredBy (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (T : ℕ) : Prop :=
  (∀ v, ∃ t ≤ T, ∃ i, (run a w h schedule arbs t).pos i = v) ∧
  (∀ i, ∃ t ≤ T, (run a w h schedule arbs t).stopped i = true) ∧
  (∀ t i, (run a w h schedule arbs t).stopped i = true →
    ∀ v, ∃ s ≤ t, ∃ j, (run a w h schedule arbs s).pos j = v)

def Solves (a : Algorithm State) (w : World) : Prop :=
  ∀ h : w.team = a.k, ∀ schedule : ℕ → Deletion w, ∀ arbs : ArbitrationSchedule a w,
    ∃ T, CoveredBy a w h schedule arbs T

def UniformBound (a : Algorithm State) (w : World) (T : ℕ) : Prop :=
  ∀ h : w.team = a.k, ∀ schedule : ℕ → Deletion w, ∀ arbs : ArbitrationSchedule a w, CoveredBy a w h schedule arbs T

noncomputable def duration (a : Algorithm State) (w : World) : ℕ := by
  classical
  exact if h : ∃ T, UniformBound a w T then Nat.find h else 0

/-- **The run read with the decision convention** (10 Nov 2026, fix queue).  The engine records
a `terminate` chosen at configuration `T` in configuration `T + 1` (`step` sets `stopped`), and
an agent makes no move in that round.  `DecidedBy … T` counts the termination at the decision:
every node is visited by configuration `T`, every agent is stopped by configuration `T + 1`
(it has chosen `terminate` by configuration `T`), and no agent stops before the ring is
explored.  It is `CoveredBy … (T + 1)` with the coverage asked by configuration `T`.

This is the convention of [DiLuna2020Dynamic] §3.1: `Ttime` counts completed rounds, an agent
terminates when `Ttime ≥ 3N − 6` (Figure 1), and "the termination by round `3N − 6` is trivial
for the condition `Ttime ≥ 3N − 6`.  It is sufficient to show that the ring has been explored
when `Ttime = 3N − 6`" (proof of Theorem 3). -/
def DecidedBy (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (T : ℕ) : Prop :=
  (∀ v, ∃ t ≤ T, ∃ i, (run a w h schedule arbs t).pos i = v) ∧
  (∀ i, ∃ t ≤ T + 1, (run a w h schedule arbs t).stopped i = true) ∧
  (∀ t i, (run a w h schedule arbs t).stopped i = true →
    ∀ v, ∃ s ≤ t, ∃ j, (run a w h schedule arbs s).pos j = v)

/-- `DecidedBy` for every deletion schedule and every legal arbitration schedule. -/
def UniformDecision (a : Algorithm State) (w : World) (T : ℕ) : Prop :=
  ∀ h : w.team = a.k, ∀ schedule : ℕ → Deletion w, ∀ arbs : ArbitrationSchedule a w,
    DecidedBy a w h schedule arbs T

/-- **The time measure of the model**: the least `T` with `UniformDecision a w T`, that is the
number of completed rounds after which, in every execution, the ring is explored and every agent
has decided to stop; the junk `0` when there is none.  It is the duration with the terminating
round not counted: `decisionTime a w ≤ duration a w ≤ decisionTime a w + 1`
(`decisionTime_le_duration`, `duration_le_decisionTime_succ`). -/
noncomputable def decisionTime (a : Algorithm State) (w : World) : ℕ := by
  classical
  exact if h : ∃ T, UniformDecision a w T then Nat.find h else 0

/-- A bound in the engine's convention is a bound in the decision convention. -/
theorem uniformDecision_of_uniformBound (a : Algorithm State) (w : World) (T : ℕ)
    (hb : UniformBound a w T) : UniformDecision a w T := by
  intro h schedule arbs
  obtain ⟨hcov, hstop, hsafe⟩ := hb h schedule arbs
  refine ⟨hcov, fun i => ?_, hsafe⟩
  obtain ⟨t, ht, hs⟩ := hstop i
  exact ⟨t, by omega, hs⟩

/-- A bound in the decision convention, plus the round in which the stop is recorded, is a
bound in the engine's convention. -/
theorem uniformBound_succ_of_uniformDecision (a : Algorithm State) (w : World) (T : ℕ)
    (hd : UniformDecision a w T) : UniformBound a w (T + 1) := by
  intro h schedule arbs
  obtain ⟨hcov, hstop, hsafe⟩ := hd h schedule arbs
  refine ⟨fun v => ?_, hstop, hsafe⟩
  obtain ⟨t, ht, i, hi⟩ := hcov v
  exact ⟨t, by omega, i, hi⟩

/-- The two conventions bound the same algorithms. -/
theorem exists_uniformDecision_iff (a : Algorithm State) (w : World) :
    (∃ T, UniformDecision a w T) ↔ ∃ T, UniformBound a w T :=
  ⟨fun ⟨T, hd⟩ => ⟨T + 1, uniformBound_succ_of_uniformDecision a w T hd⟩,
    fun ⟨T, hb⟩ => ⟨T, uniformDecision_of_uniformBound a w T hb⟩⟩

/-- A uniform decision bound bounds the decision time. -/
theorem decisionTime_le_of_uniformDecision (a : Algorithm State) (w : World) (T : ℕ)
    (hd : UniformDecision a w T) : decisionTime a w ≤ T := by
  classical
  have hex : ∃ t, UniformDecision a w t := ⟨T, hd⟩
  simp only [decisionTime, dif_pos hex]
  exact Nat.find_min' hex hd

/-- The decision time, when some bound exists, is a uniform decision bound. -/
theorem decisionTime_spec (a : Algorithm State) (w : World) (h : ∃ T, UniformBound a w T) :
    UniformDecision a w (decisionTime a w) := by
  classical
  have hex : ∃ t, UniformDecision a w t := (exists_uniformDecision_iff a w).mpr h
  simp only [decisionTime, dif_pos hex]
  exact Nat.find_spec hex

/-- The duration is a uniform bound in the engine's convention, when some bound exists. -/
theorem duration_spec (a : Algorithm State) (w : World) (h : ∃ T, UniformBound a w T) :
    UniformBound a w (duration a w) := by
  classical
  simp only [duration, dif_pos h]
  exact Nat.find_spec h

theorem decisionTime_le_duration (a : Algorithm State) (w : World)
    (h : ∃ T, UniformBound a w T) : decisionTime a w ≤ duration a w :=
  decisionTime_le_of_uniformDecision a w _
    (uniformDecision_of_uniformBound a w _ (duration_spec a w h))

theorem duration_le_decisionTime_succ (a : Algorithm State) (w : World)
    (h : ∃ T, UniformBound a w T) : duration a w ≤ decisionTime a w + 1 := by
  classical
  have hb := uniformBound_succ_of_uniformDecision a w _ (decisionTime_spec a w h)
  simp only [duration, dif_pos h]
  exact Nat.find_min' h hb

/-- The policy removes exactly the edge requested by agent zero. -/
def blockingDeletion (a : Algorithm State) (w : World) (c : Config a w) : Deletion w :=
  if h : 0 < a.k then
    let i : Fin a.k := ⟨0, h⟩
    match agentRequest w i (c.pos i) (proposed a w c i).2 with
    | .wait => none
    | .move v => some (c.pos i, v)
  else none

noncomputable def blockedRun (a : Algorithm State) (w : World) (h : w.team = a.k) : ℕ → Config a w
  | 0 => initialConfig a w h
  | t + 1 => step a w (blockingDeletion a w (blockedRun a w h t)) (blockedRun a w h t)
      (priorityArbitration a w (blockedRun a w h t))

noncomputable def blockingSchedule (a : Algorithm State) (w : World) (h : w.team = a.k) : ℕ → Deletion w :=
  fun t => blockingDeletion a w (blockedRun a w h t)

theorem blockingSchedule_run (a : Algorithm State) (w : World) (h : w.team = a.k) (t : ℕ) :
    run a w h (blockingSchedule a w h) (prioritySchedule a w) t = blockedRun a w h t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, blockedRun, blockingSchedule, prioritySchedule]
    exact congrArg (fun c => step a w (blockingDeletion a w (blockedRun a w h t)) c
      (priorityArbitration a w c)) ih

theorem blocking_step (a : Algorithm State) (w : World) (c : Config a w) (hk : 0 < a.k) :
    (step a w (blockingDeletion a w c) c (priorityArbitration a w c)).pos ⟨0, hk⟩ = c.pos ⟨0, hk⟩ := by
  classical
  simp only [step]
  split
  · simp only [blockingDeletion, dif_pos hk]
    cases hreq : agentRequest w ⟨0, hk⟩ (c.pos ⟨0, hk⟩) (proposed a w c ⟨0, hk⟩).2 <;>
      simp [hreq, snapshot, move, deleteEdge]
  · rfl

theorem blockedRun_zero (a : Algorithm State) (w : World) (h : w.team = a.k) (hk : 0 < a.k)
    (t : ℕ) : (blockedRun a w h t).pos ⟨0, hk⟩ = w.start (Fin.cast h.symm ⟨0, hk⟩) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [blockedRun, blocking_step a w _ hk, ih]

/-- The adaptive deletion is the original blocking kernel on the actual request. -/
theorem snapshot_blocking (a : Algorithm State) (w : World) (c : Config a w) (hk : 0 < a.k) :
    snapshot w (blockingDeletion a w c) =
      block (SimpleGraph.cycleGraph (w.n + 3)) (c.pos ⟨0, hk⟩)
        (agentRequest w ⟨0, hk⟩ (c.pos ⟨0, hk⟩) (proposed a w c ⟨0, hk⟩).2) := by
  simp only [blockingDeletion, dif_pos hk]
  split <;> simp_all [snapshot, block]

theorem blockingSchedule_snapshot (a : Algorithm State) (w : World) (h : w.team = a.k)
    (hk : 0 < a.k) (t : ℕ) :
    snapshot w (blockingSchedule a w h t) =
      block (SimpleGraph.cycleGraph (w.n + 3)) (w.start (Fin.cast h.symm ⟨0, hk⟩))
        (agentRequest w ⟨0, hk⟩ ((run a w h (blockingSchedule a w h) (prioritySchedule a w) t).pos ⟨0, hk⟩)
          (proposed a w (run a w h (blockingSchedule a w h) (prioritySchedule a w) t) ⟨0, hk⟩).2) := by
  rw [blockingSchedule_run]
  change snapshot w (blockingDeletion a w (blockedRun a w h t)) = _
  rw [snapshot_blocking a w _ hk, blockedRun_zero a w h hk]

/-- `fixed_start_blocking` applies to the requests of this very execution. -/
theorem blocking_execution (a : Algorithm State) (w : World) (h : w.team = a.k)
    (hk : 0 < a.k) (target : Fin (w.n + 3))
    (hne : target ≠ w.start (Fin.cast h.symm ⟨0, hk⟩)) :
    MobilityMatters.Graphs.OneIntervalConnected (fun t => snapshot w (blockingSchedule a w h t)) ∧
    ¬ ∃ t, (run a w h (blockingSchedule a w h) (prioritySchedule a w) t).pos ⟨0, hk⟩ = target := by
  let requests := fun t => agentRequest w ⟨0, hk⟩ ((run a w h (blockingSchedule a w h) (prioritySchedule a w) t).pos ⟨0, hk⟩)
    (proposed a w (run a w h (blockingSchedule a w h) (prioritySchedule a w) t) ⟨0, hk⟩).2
  have hf := fixed_start_blocking w.n (w.start (Fin.cast h.symm ⟨0, hk⟩)) target hne requests
  constructor
  · intro t
    change (snapshot w (blockingSchedule a w h t)).Connected
    rw [blockingSchedule_snapshot a w h hk t]
    exact hf.1 t
  · rintro ⟨t, ht⟩
    apply hf.2
    refine ⟨t, ?_⟩
    rw [blockingSchedule_run, blockedRun_zero a w h hk] at ht
    exact ht


theorem no_small_team (a : Algorithm State) (w : World) (h : w.team = a.k) (hk : a.k < 2) :
    ¬ Solves a w := by
  intro hs
  by_cases hz : a.k = 0
  · obtain ⟨T, hc, _⟩ := hs h (fun _ => none) (prioritySchedule a w)
    obtain ⟨t, ht, i, hi⟩ := hc ⟨0, by omega⟩
    have := i.isLt
    omega
  · have hp : 0 < a.k := by omega
    let i : Fin a.k := ⟨0, hp⟩
    let s := w.start (Fin.cast h.symm i)
    have hex : ∃ v : Fin (w.n + 3), v ≠ s := by
      by_cases hs0 : s = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hs0]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hs0⟩
    obtain ⟨v, hv⟩ := hex
    obtain ⟨T, hc, _⟩ := hs h (blockingSchedule a w h) (prioritySchedule a w)
    obtain ⟨t, ht, j, hj⟩ := hc v
    have hij : j = i := by apply Fin.ext; dsimp [i]; have := j.isLt; omega
    subst j
    exact (blocking_execution a w h hp v hv).2 ⟨t, hj⟩

/-- Two agents initially occupy nodes 0 and 1 of a triangle. -/
def witnessWorld : World where
  n := 0
  team := 2
  start i := ⟨i.val, by have := i.isLt; omega⟩

/-- The agents try the two distinct edges leading to node 2, then terminate. -/
def witnessAlgorithm : Algorithm ℕ where
  k := 2
  initial i := i.val
  program _ s := if s = 0 then (2, .port1)
    else if s = 1 then (2, .port0) else (2, .terminate)

theorem witness_granted (arb : Arbitration witnessAlgorithm witnessWorld
    (initialConfig witnessAlgorithm witnessWorld rfl)) (i : Fin 2) :
    granted witnessAlgorithm witnessWorld (initialConfig witnessAlgorithm witnessWorld rfl) arb i := by
  classical
  fin_cases i
  · refine ⟨true, rfl, ?_⟩
    apply arbitration_of_unique
    · simp [eligible, desiredPort, proposed, initialConfig, witnessAlgorithm, witnessWorld]
    · intro j hj
      fin_cases j <;> simp_all [eligible, desiredPort, proposed, initialConfig, witnessAlgorithm, witnessWorld]
  · refine ⟨false, rfl, ?_⟩
    apply arbitration_of_unique
    · simp [eligible, desiredPort, proposed, initialConfig, witnessAlgorithm, witnessWorld]
    · intro j hj
      fin_cases j <;> simp_all [eligible, desiredPort, proposed, initialConfig, witnessAlgorithm, witnessWorld]

theorem witness_reaches_two (schedule : ℕ → Deletion witnessWorld) (arbs : ArbitrationSchedule witnessAlgorithm witnessWorld) :
    (run witnessAlgorithm witnessWorld rfl schedule arbs 1).pos ⟨0, by decide⟩ = ⟨2, by decide⟩ ∨
    (run witnessAlgorithm witnessWorld rfl schedule arbs 1).pos ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
  have hg0 := witness_granted (arbs 0 _) ⟨0, by decide⟩
  have hg1 := witness_granted (arbs 0 _) ⟨1, by decide⟩
  change (step witnessAlgorithm witnessWorld (schedule 0)
      (initialConfig witnessAlgorithm witnessWorld rfl) (arbs 0 _)).pos ⟨0, by decide⟩ = _ ∨
    (step witnessAlgorithm witnessWorld (schedule 0)
      (initialConfig witnessAlgorithm witnessWorld rfl) (arbs 0 _)).pos ⟨1, by decide⟩ = _
  rw [step_pos_granted witnessAlgorithm witnessWorld (schedule 0) (initialConfig witnessAlgorithm witnessWorld (rfl : witnessWorld.team = witnessAlgorithm.k)) (arbs 0 _) ⟨0, by decide⟩ hg0,
    step_pos_granted witnessAlgorithm witnessWorld (schedule 0) (initialConfig witnessAlgorithm witnessWorld (rfl : witnessWorld.team = witnessAlgorithm.k)) (arbs 0 _) ⟨1, by decide⟩ hg1]
  cases hd : schedule 0 with
  | none =>
    left
    simp [hd, initialConfig, witnessAlgorithm, witnessWorld, proposed, agentRequest, request,
      snapshot, move, SimpleGraph.cycleGraph_adj] <;> decide
  | some e =>
    rcases e with ⟨x, y⟩
    fin_cases x <;> fin_cases y <;>
      simp [hd, initialConfig, witnessAlgorithm, witnessWorld, proposed, agentRequest, request,
        snapshot, move, deleteEdge, SimpleGraph.cycleGraph_adj] <;> decide

theorem witness_terminates (schedule : ℕ → Deletion witnessWorld) (arbs : ArbitrationSchedule witnessAlgorithm witnessWorld) (i : Fin 2) :
    (run witnessAlgorithm witnessWorld rfl schedule arbs 2).stopped i = true := by
  fin_cases i <;> simp [run, step, initialConfig, witnessAlgorithm, witnessWorld, proposed]

theorem witness_uniform : UniformBound witnessAlgorithm witnessWorld 2 := by
  intro h schedule arbs
  have heq : h = (rfl : witnessWorld.team = witnessAlgorithm.k) := Subsingleton.elim _ _
  rw [heq]
  constructor
  · intro v
    fin_cases v
    · exact ⟨0, by omega, ⟨0, by decide⟩, rfl⟩
    · exact ⟨0, by omega, ⟨1, by decide⟩, rfl⟩
    · rcases witness_reaches_two schedule arbs with h | h
      · exact ⟨1, by omega, ⟨0, by decide⟩, h⟩
      · exact ⟨1, by omega, ⟨1, by decide⟩, h⟩
  · constructor
    · intro i
      exact ⟨2, le_rfl, witness_terminates schedule arbs i⟩
    · intro t i ht v
      have ht2 : 2 ≤ t := by
        by_contra hn
        have hlt : t < 2 := by omega
        interval_cases t <;> fin_cases i <;>
          simp [run, step, initialConfig, witnessAlgorithm, witnessWorld, proposed] at ht
      fin_cases v
      · exact ⟨0, by omega, ⟨0, by decide⟩, rfl⟩
      · exact ⟨0, by omega, ⟨1, by decide⟩, rfl⟩
      · rcases witness_reaches_two schedule arbs with hv | hv
        · exact ⟨1, by omega, ⟨0, by decide⟩, hv⟩
        · exact ⟨1, by omega, ⟨1, by decide⟩, hv⟩

theorem witness_solves : Solves witnessAlgorithm witnessWorld := by
  intro h schedule arbs
  exact ⟨2, witness_uniform h schedule arbs⟩

theorem stopped_persists (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (h : c.stopped i = true) :
    (step a w d c arb).stopped i = true ∧ (step a w d c arb).pos i = c.pos i := by
  simp [step, proposed, h, agentRequest, request, move]

def singleAlgorithm : Algorithm ℕ where
  k := 1
  initial := fun _ => 0
  program := fun _ s => (s, .stay)

def singleWorld : World where
  n := 0
  team := 1
  start := fun _ => 0

theorem witness_initially_unvisited : ∀ i : Fin 2, witnessWorld.start i ≠ 2 := by
  intro i
  fin_cases i <;> decide

#print axioms blocking_execution
#print axioms snapshot_connected
#print axioms witness_uniform
#print axioms witness_solves
#print axioms witness_initially_unvisited
#print axioms decisionTime_le_duration
#print axioms duration_le_decisionTime_succ
#print axioms two_contenders_one_winner
#print axioms knownN_clock
#print axioms knownN_stops_by_succ_bound
#print axioms run_port_exclusive
#print axioms knownNRule_terminates_at_bound
#print axioms knownNRule_bounces_on_refusal
#print axioms granted_respects_occupant
#print axioms winner_exists
#print axioms granted_unique
#print axioms request_is_cycle_edge
end MobilityMatters.Assemble.DynamicRing
