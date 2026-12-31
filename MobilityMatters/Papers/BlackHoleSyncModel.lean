module

public import MobilityMatters.Papers.BlackHoleMapTwoAgents

@[expose] public section

/-!
# Synchronous black hole search with a map

The synchronous model of [Czyzowicz2006Complexity]: the agents move in synchronous rounds,
they know the graph (a map), and they communicate when they are at the same node.

## The model

* `SView W S D`: what an agent sees at the start of a round: the degree of its node, the
  whiteboard, the port through which it entered, and `mates`, the states of the **other**
  agents at the same node that are neither dead nor terminated, in increasing identifier order.
* `SProtocol S W D`: initial states, initial whiteboard, and the rule `act`.
* `SStatus D`: `here`, `dead`, `done out` (a move takes one round: there is no transit).
* `round N b P c`: every agent with status `here` acts **simultaneously** on the view read
  from `c`; whiteboard writes are applied in increasing identifier order (the last writer at a
  node wins); `go p` with a valid port moves to `N.nbr x p` (entering through `N.rev x p`) and
  the agent becomes `dead` if that node is the black hole `b`; an invalid port or `wait` stays;
  `stop out` terminates with the output `out`.  Dead and terminated agents never change.
* `SSolved`: some agent is not dead and every agent that is not dead has terminated with an
  output that leads from its node to `b` (as `BlackHoleModel.Solved`).

## Results

* `sync_one_agent_fails`: on a simple graph with two nodes other than the home base, one
  agent fails for some black hole.
* `two_agents_solve_sync_map`: with an st-numbering `S` (the map), two agents solve every
  instance (`syncMapProtocol G h S`, which never changes a whiteboard), and
  `two_agents_solve_sync_map_coded` for the protocol coded by natural numbers.

The protocol (agent `0` = prober, agent `1` = waiter): for `j = 0, 1, …, m-2` (`m` =
`S.seq.length`), both agents follow the map path `path S 0 j` from `h` towards `x_j = seq[j]`
up to its second-to-last node `u_j` (an earlier neighbour of `x_j`); the prober takes the last
port into `x_j` and comes back, while the waiter waits two rounds at `u_j`; in the next round
the waiter checks its `mates`: if the prober is missing it stops at `u_j` with the output
`[last port]`; otherwise both walk back to `h` and go on with `j + 1`.  If `x_0, …, x_{m-2}`
are safe, both stop at `h` with the output `path S 0 (m-1)`.  A phase lasts `2 L + 1` rounds
(`L` = length of the path); the state is `(id, j, d)`, `d` the round within the phase.
-/

namespace MobilityMatters.Papers.BlackHoleSyncModel

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleStNumbering

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The synchronous model -/

/-- What an agent sees at the start of a round. -/
structure SView (W S : Type*) (D : ℕ) where
  /-- the number of ports of the node -/
  deg : ℕ
  /-- the whiteboard of the node -/
  board : W
  /-- the port through which the agent entered the node -/
  entry : Option (Fin D)
  /-- the states of the other agents at the node, neither dead nor terminated, by identifier -/
  mates : List S

/-- A synchronous protocol. -/
structure SProtocol (S W : Type*) (D : ℕ) where
  /-- the initial state of the agent with a given identifier -/
  init : ℕ → S
  /-- the initial content of every whiteboard -/
  board0 : W
  /-- one round: new state, new whiteboard content, action -/
  act : S → SView W S D → S × W × Action D

/-- The status of an agent (no transit: a move takes one round). -/
inductive SStatus (D : ℕ) where
  /-- at a node, acting every round -/
  | here
  /-- destroyed by the black hole -/
  | dead
  /-- terminated with the output `out` -/
  | done (out : List (Fin D))
  deriving DecidableEq

/-- A configuration. -/
structure SConfig (V S W : Type*) (D k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → V
  /-- the status of every agent -/
  status : Fin k → SStatus D
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option (Fin D)
  /-- the state of every agent -/
  state : Fin k → S
  /-- the whiteboard of every node -/
  board : V → W

variable {V : Type*} [DecidableEq V] {S W : Type*} {D k : ℕ}

/-- The initial configuration. -/
def init (P : SProtocol S W D) (h : V) : SConfig V S W D k where
  pos := fun _ => h
  status := fun _ => .here
  entry := fun _ => none
  state := fun i => P.init i.val
  board := fun _ => P.board0

/-- The other active agents at the node of `i`, in increasing identifier order. -/
def mateIds (c : SConfig V S W D k) (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter (fun j => decide (j ≠ i ∧ c.status j = .here ∧ c.pos j = c.pos i))

/-- The view of the agent `i`. -/
def sview (N : Net V D) (c : SConfig V S W D k) (i : Fin k) : SView W S D :=
  ⟨N.degree (c.pos i), c.board (c.pos i), c.entry i, (mateIds c i).map c.state⟩

/-- The effect of an action at the node `x` entered through `e`: node, entry, status. -/
def afterS (N : Net V D) (b x : V) (e : Option (Fin D)) :
    Action D → V × Option (Fin D) × SStatus D
  | .wait => (x, e, .here)
  | .go p =>
    if p.val < N.degree x then
      (N.nbr x p, some (N.rev x p), if N.nbr x p = b then .dead else .here)
    else (x, e, .here)
  | .stop out => (x, e, .done out)

/-- The agents writing the whiteboard of `x` in this round, in increasing identifier order. -/
def writers (c : SConfig V S W D k) (x : V) : List (Fin k) :=
  (List.finRange k).filter (fun i => decide (c.status i = .here ∧ c.pos i = x))

/-- The result of an agent's rule in the configuration `c`. -/
def res (N : Net V D) (P : SProtocol S W D) (c : SConfig V S W D k) (i : Fin k) :
    S × W × Action D :=
  P.act (c.state i) (sview N c i)

/-- The move of every agent in a round. -/
def moveOf (N : Net V D) (b : V) (P : SProtocol S W D) (c : SConfig V S W D k) (i : Fin k) :
    V × Option (Fin D) × SStatus D :=
  if c.status i = .here then afterS N b (c.pos i) (c.entry i) (res N P c i).2.2
  else (c.pos i, c.entry i, c.status i)

/-- One synchronous round. -/
def round (N : Net V D) (b : V) (P : SProtocol S W D) (c : SConfig V S W D k) :
    SConfig V S W D k where
  pos := fun i => (moveOf N b P c i).1
  entry := fun i => (moveOf N b P c i).2.1
  status := fun i => (moveOf N b P c i).2.2
  state := fun i => if c.status i = .here then (res N P c i).1 else c.state i
  board := fun x =>
    match (writers c x).getLast? with
    | none => c.board x
    | some i => (res N P c i).2.1

/-- The synchronous execution. -/
def srun (N : Net V D) (b h : V) (P : SProtocol S W D) : ℕ → SConfig V S W D k
  | 0 => init P h
  | t + 1 => round N b P (srun N b h P t)

/-- Solved: some agent is not dead, and every agent that is not dead has terminated with an
output leading to the black hole. -/
def SSolved (N : Net V D) (b : V) (c : SConfig V S W D k) : Prop :=
  (∃ i, c.status i ≠ .dead) ∧
  ∀ i, c.status i ≠ .dead → ∃ out, c.status i = .done out ∧ follow N (c.pos i) out = some b

/-- The protocol with `k` agents solves the instance `(G, h, b)`. -/
def SSolves (G : PortGraph V D) (h b : V) (P : SProtocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∃ T, SSolved (net G) b (srun (k := k) (net G) b h P T)

/-- The protocol with `k` agents fails on `(G, h, b)`: no round is solved. -/
def SFails (G : PortGraph V D) (h b : V) (P : SProtocol S W D) (k : ℕ) : Prop :=
  ∀ T, ¬ SSolved (net G) b (srun (k := k) (net G) b h P T)

lemma not_solves_of_fails {G : PortGraph V D} {h b : V} {P : SProtocol S W D} {k : ℕ}
    (hf : SFails G h b P k) : ¬ SSolves G h b P k := fun ⟨_, T, hT⟩ => hf T hT

/-! ## Basic facts -/

section Basic

variable (N : Net V D) (b : V) (P : SProtocol S W D)

lemma round_not_here (c : SConfig V S W D k) (i : Fin k) (hi : c.status i ≠ .here) :
    (round N b P c).status i = c.status i ∧ (round N b P c).pos i = c.pos i := by
  simp [round, moveOf, hi]

lemma round_dead (c : SConfig V S W D k) (i : Fin k) (hi : c.status i = .dead) :
    (round N b P c).status i = .dead := by
  rw [(round_not_here N b P c i (by rw [hi]; simp)).1, hi]

lemma round_done (c : SConfig V S W D k) (i : Fin k) (out : List (Fin D))
    (hi : c.status i = .done out) :
    (round N b P c).status i = .done out ∧ (round N b P c).pos i = c.pos i := by
  have := round_not_here N b P c i (by rw [hi]; simp)
  rw [hi] at this; exact this

/-- The whiteboard writes of a protocol that writes back what it read change nothing. -/
lemma round_board (c : SConfig V S W D k)
    (hP : ∀ s v, (P.act s v).2.1 = v.board) : (round N b P c).board = c.board := by
  funext x
  simp only [round]
  split
  · rfl
  · rename_i i hi
    have hm : i ∈ writers c x := List.mem_of_getLast? hi
    simp only [writers, List.mem_filter, decide_eq_true_eq] at hm
    simp only [res, hP, sview, hm.2.2]

variable (h : V)

lemma dead_stable {t t' : ℕ} (htt : t ≤ t') (i : Fin k)
    (hd : (srun N b h P t).status i = .dead) : (srun N b h P t').status i = .dead := by
  induction t', htt using Nat.le_induction with
  | base => exact hd
  | succ t' _ ih => exact round_dead N b P _ i ih

lemma done_stable {t t' : ℕ} (htt : t ≤ t') (i : Fin k) (out : List (Fin D))
    (hd : (srun N b h P t).status i = .done out) :
    (srun N b h P t').status i = .done out ∧ (srun N b h P t').pos i = (srun N b h P t).pos i := by
  induction t', htt using Nat.le_induction with
  | base => exact ⟨hd, rfl⟩
  | succ t' _ ih =>
    obtain ⟨h1, h2⟩ := round_done N b P _ i out ih.1
    exact ⟨h1, h2.trans ih.2⟩

end Basic

/-! ## One agent does not suffice -/

section OneAgent

variable (N : Net V D) (P : SProtocol S W D)

/-- The black hole enters a round only through the status of an agent that moves to it. -/
lemma round_congr (b₁ b₂ : V) (c : SConfig V S W D k)
    (hc : ∀ i, c.status i = .here →
      (round N b₁ P c).pos i ≠ b₁ ∧ (round N b₁ P c).pos i ≠ b₂) :
    round N b₁ P c = round N b₂ P c := by
  have hm : ∀ i, moveOf N b₁ P c i = moveOf N b₂ P c i := by
    intro i
    by_cases hi : c.status i = .here
    · have := hc i hi
      simp only [round, moveOf, hi, ↓reduceIte] at this ⊢
      generalize (res N P c i).2.2 = a at this ⊢
      cases a with
      | go p =>
        simp only [afterS] at this ⊢
        split_ifs at this ⊢ <;> simp_all
      | _ => rfl
    · simp [moveOf, hi]
  simp only [round, hm]

/-- A move that changes the node of an agent ends at the black hole exactly when the agent
dies. -/
lemma round_moved (b : V) (c : SConfig V S W D k) (i : Fin k) (hi : c.status i = .here)
    (hp : (round N b P c).pos i ≠ c.pos i) :
    (round N b P c).status i = .dead ↔ (round N b P c).pos i = b := by
  simp only [round, moveOf, hi, ↓reduceIte] at hp ⊢
  generalize (res N P c i).2.2 = a at hp ⊢
  cases a with
  | go p =>
    simp only [afterS] at hp ⊢
    split_ifs at hp ⊢ with h1 h2 <;> simp_all
  | _ => simp [afterS] at hp

lemma not_solved_of_dead (b h : V) (t : ℕ) (hd : (srun (k := 1) N b h P t).status 0 = .dead)
    (T : ℕ) : ¬ SSolved N b (srun (k := 1) N b h P T) := by
  rintro ⟨⟨i, hi⟩, hall⟩
  rw [Fin.fin_one_eq_zero i] at hi
  rcases le_total t T with htT | hTt
  · exact hi (dead_stable N b P h htT 0 hd)
  · obtain ⟨o, ho, -⟩ := hall 0 hi
    rw [(done_stable N b P h hTt 0 o ho).1] at hd
    cases hd

end OneAgent

set_option linter.unusedVariables false in
/-- **One synchronous agent does not suffice**: for every protocol, on a graph with two nodes
`u`, `v` other than the home base, some black hole `b ≠ h` is not located.  If the agent ever
leaves `h` (with the black hole at `u`), put the black hole on the first node it reaches: it
dies there.  Otherwise the executions for `u` and `v` coincide, and the agent cannot report
both.  (Simplicity, `hG`, is part of the statement of the papers but is not needed: a move
that changes the node of the agent reaches a node other than `h`.) -/
theorem sync_one_agent_fails {V S W : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hG : NoLoops G) (P : SProtocol S W D) (h u v : V) (hu : u ≠ h) (hv : v ≠ h)
    (huv : u ≠ v) : ∃ b, b ≠ h ∧ ¬ SSolves G h b P 1 := by
  set N := net G
  by_cases hmove : ∃ t, (srun (k := 1) N u h P t).pos 0 ≠ h
  · let t₀ := Nat.find hmove
    have ht₀ : (srun (k := 1) N u h P t₀).pos 0 ≠ h := Nat.find_spec hmove
    have hbefore : ∀ t < t₀, (srun (k := 1) N u h P t).pos 0 = h := fun t ht => by
      by_contra hc; exact Nat.find_min hmove ht hc
    obtain ⟨s, hs⟩ : ∃ s, t₀ = s + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred t₀ with h0 | h1
      · exact absurd (by rw [h0]; rfl) ht₀
      · exact ⟨_, h1⟩
    set b := (srun (k := 1) N u h P t₀).pos 0 with hbdef
    refine ⟨b, ht₀, not_solves_of_fails ?_⟩
    -- the two executions agree up to `s`
    have hagree : ∀ t ≤ s, srun (k := 1) N u h P t = srun (k := 1) N b h P t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        change round N u P _ = round N b P _
        rw [← ih (by omega)]
        apply round_congr
        intro i _
        rw [Fin.fin_one_eq_zero i]
        have : (round N u P (srun N u h P t)).pos 0 = h := hbefore (t + 1) (by omega)
        rw [this]; exact ⟨hu.symm, ht₀.symm⟩
    have hsh : (srun (k := 1) N u h P s).pos 0 = h := hbefore s (by omega)
    have hhere : (srun (k := 1) N u h P s).status 0 = .here := by
      by_contra hne
      have := (round_not_here N u P (srun (k := 1) N u h P s) 0 hne).2
      exact ht₀ (by rw [hbdef, hs]; change (round N u P _).pos 0 = h; rw [this, hsh])
    have hdead : (srun (k := 1) N b h P (s + 1)).status 0 = .dead := by
      change (round N b P (srun N b h P s)).status 0 = .dead
      rw [← hagree s le_rfl]
      have hpos : (round N b P (srun (k := 1) N u h P s)).pos 0 = b := by
        have h1 : (round N b P (srun (k := 1) N u h P s)).pos 0 =
            (round N u P (srun (k := 1) N u h P s)).pos 0 := by
          simp only [round, moveOf, hhere, ↓reduceIte]
          generalize (res N P (srun (k := 1) N u h P s) 0).2.2 = a
          cases a with
          | go p => simp only [afterS]; split_ifs <;> rfl
          | _ => rfl
        rw [h1, hbdef, hs]; rfl
      refine (round_moved N P b _ 0 hhere ?_).2 hpos
      rw [hpos, hsh]; exact ht₀
    exact not_solved_of_dead N P b h (s + 1) hdead
  · push Not at hmove
    have hagree : ∀ t, srun (k := 1) N u h P t = srun (k := 1) N v h P t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change round N u P _ = round N v P _
        rw [← ih]
        apply round_congr
        intro i _
        rw [Fin.fin_one_eq_zero i]
        have : (round N u P (srun N u h P t)).pos 0 = h := hmove (t + 1)
        rw [this]; exact ⟨hu.symm, hv.symm⟩
    by_cases hsol : ∃ T, SSolved N u (srun (k := 1) N u h P T)
    · obtain ⟨T, ⟨i, hi⟩, hall⟩ := hsol
      rw [Fin.fin_one_eq_zero i] at hi
      obtain ⟨o, ho, hf⟩ := hall 0 hi
      refine ⟨v, hv, not_solves_of_fails fun T' ⟨⟨i', hi'⟩, hall'⟩ => ?_⟩
      rw [Fin.fin_one_eq_zero i'] at hi'
      obtain ⟨o', ho', hf'⟩ := hall' 0 hi'
      rw [← hagree] at ho' hf'
      obtain ⟨h1, h2⟩ := done_stable N u P h (le_max_left T T') 0 o ho
      obtain ⟨h3, h4⟩ := done_stable N u P h (le_max_right T T') 0 o' ho'
      rw [h1] at h3
      cases h3
      rw [← h2, h4, hf'] at hf
      exact huv (Option.some_injective _ hf).symm
    · push Not at hsol
      exact ⟨u, hu, not_solves_of_fails hsol⟩

/-! ## Two agents with a map -/

section Map

open MobilityMatters.Papers.BlackHoleMapTwoAgents

/-- The state of an agent: its identifier, the phase `j` (the node `seq[j]` being probed) and
the round `d` within the phase. -/
structure St where
  /-- the identifier: `0` probes, `1` waits -/
  id : ℕ
  /-- the phase -/
  j : ℕ
  /-- the round within the phase -/
  d : ℕ

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The next state on the schedule: a phase of `j` has the rounds `d = 0, …, 2 L`. -/
noncomputable def nextSt (s : St) : St :=
  if s.d < 2 * len S 0 s.j then ⟨s.id, s.j, s.d + 1⟩ else ⟨s.id, s.j + 1, 0⟩

/-- The move of the prober at the round `d` of its phase: along the path to `seq[j]` and
back (the return ports read off the map), then a wait at `h`. -/
noncomputable def moveAct (s : St) : Action D :=
  if s.d < 2 * len S 0 s.j then
    match portAt S 0 s.j s.d with
    | some p => .go p
    | none => .wait
  else .wait

/-- The rule of the protocol.  It writes back the whiteboard it read. -/
noncomputable def actF (s : St) (v : SView ℕ St D) : St × ℕ × Action D :=
  if S.seq.length ≤ s.j + 1 then (s, v.board, .stop (path S 0 s.j))
  else if s.id = 1 ∧ s.d = len S 0 s.j + 1 ∧ v.mates.isEmpty = true then
    (s, v.board, .stop ((path S 0 s.j).drop (len S 0 s.j - 1)))
  else if s.id = 1 ∧ len S 0 s.j - 1 ≤ s.d ∧ s.d ≤ len S 0 s.j then (nextSt S s, v.board, .wait)
  else (nextSt S s, v.board, moveAct S s)

/-- **The synchronous protocol with a map**: agent `0` probes, agent `1` waits. -/
noncomputable def syncMapProtocol (G : PortGraph V D) (h : V) (S : StNumbering G h) :
    SProtocol St ℕ D where
  init := fun i => ⟨i, 0, 0⟩
  board0 := 0
  act := actF S

lemma syncMap_board (s : St) (v : SView ℕ St D) : ((syncMapProtocol G h S).act s v).2.1 = v.board := by
  simp only [syncMapProtocol, actF]; split_ifs <;> rfl

lemma act0 {j d : ℕ} (v : SView ℕ St D) (hj : j + 1 < S.seq.length) :
    actF S ⟨0, j, d⟩ v = (nextSt S ⟨0, j, d⟩, v.board, moveAct S ⟨0, j, d⟩) := by
  simp [actF, show ¬ S.seq.length ≤ j + 1 by omega]

lemma act1_wait {j d : ℕ} (v : SView ℕ St D) (hj : j + 1 < S.seq.length)
    (h2 : d ≠ len S 0 j + 1) (h3 : len S 0 j - 1 ≤ d ∧ d ≤ len S 0 j) :
    actF S ⟨1, j, d⟩ v = (nextSt S ⟨1, j, d⟩, v.board, .wait) := by
  simp [actF, show ¬ S.seq.length ≤ j + 1 by omega, h2, h3]

lemma act1_move {j d : ℕ} (v : SView ℕ St D) (hj : j + 1 < S.seq.length)
    (h2 : ¬ (d = len S 0 j + 1 ∧ v.mates.isEmpty = true))
    (h3 : ¬ (len S 0 j - 1 ≤ d ∧ d ≤ len S 0 j)) :
    actF S ⟨1, j, d⟩ v = (nextSt S ⟨1, j, d⟩, v.board, moveAct S ⟨1, j, d⟩) := by
  simp only [actF]
  split_ifs <;> first | omega | (exfalso; tauto) | rfl

lemma act1_stop {j d : ℕ} (v : SView ℕ St D) (hj : j + 1 < S.seq.length)
    (h2 : d = len S 0 j + 1) (hm : v.mates.isEmpty = true) :
    (actF S ⟨1, j, d⟩ v).2.2 = .stop ((path S 0 j).drop (len S 0 j - 1)) := by
  simp [actF, show ¬ S.seq.length ≤ j + 1 by omega, h2, hm]

lemma act_last (s : St) (v : SView ℕ St D) (hj : S.seq.length ≤ s.j + 1) :
    (actF S s v).2.2 = .stop (path S 0 s.j) := by
  simp [actF, hj]

lemma nextSt_lt {i j d : ℕ} (hd : d < 2 * len S 0 j) : nextSt S ⟨i, j, d⟩ = ⟨i, j, d + 1⟩ := by
  simp [nextSt, hd]

lemma nextSt_end {i j : ℕ} : nextSt S ⟨i, j, 2 * len S 0 j⟩ = ⟨i, j + 1, 0⟩ := by
  simp [nextSt]

lemma moveAct_end {i j : ℕ} : moveAct S (D := D) ⟨i, j, 2 * len S 0 j⟩ = .wait := by
  simp [moveAct]

lemma moveAct_go {i j d : ℕ} (hj : j < S.seq.length) (hd : d < 2 * len S 0 j) :
    ∃ p, moveAct S ⟨i, j, d⟩ = .go p ∧
      p.val < G.degree (u S 0 j (dist (len S 0 j) d)) ∧
      G.nbr (u S 0 j (dist (len S 0 j) d)) p = u S 0 j (dist (len S 0 j) (d + 1)) := by
  obtain ⟨p, hpe, hpv, hpn⟩ := port_lemma S (i := 0) hj hd
  exact ⟨p, by simp [moveAct, hd, hpe], hpv, hpn⟩

end Map

section MapProof

open MobilityMatters.Papers.BlackHoleMapTwoAgents

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) {b : V}

lemma round_here (N : Net V D) (P : SProtocol St ℕ D) (c : SConfig V St ℕ D 2) (i : Fin 2)
    (hi : c.status i = .here) :
    (round N b P c).state i = (P.act (c.state i) (sview N c i)).1 ∧
    (round N b P c).pos i = (afterS N b (c.pos i) (c.entry i) (P.act (c.state i) (sview N c i)).2.2).1 ∧
    (round N b P c).status i =
      (afterS N b (c.pos i) (c.entry i) (P.act (c.state i) (sview N c i)).2.2).2.2 := by
  simp [round, moveOf, res, hi]

lemma mates1 (N : Net V D) (c : SConfig V St ℕ D 2) :
    (sview N c 1).mates.isEmpty = true ↔ ¬ (c.status 0 = .here ∧ c.pos 0 = c.pos 1) := by
  simp [sview, mateIds, List.finRange_succ, List.filter_cons]

lemma afterS_go (x : V) (e : Option (Fin D)) (p : Fin D) (hp : p.val < G.degree x) :
    afterS (net G) b x e (.go p) =
      (G.nbr x p, some (G.rev x p), if G.nbr x p = b then .dead else .here) := by
  simp only [afterS]
  simp only [show p.val < (net G).degree x from hp, ↓reduceIte]
  rfl

lemma round_map (c : SConfig V St ℕ D 2) (i : Fin 2) (hi : c.status i = .here) :
    (round (net G) b (syncMapProtocol G h S) c).state i =
      (actF S (c.state i) (sview (net G) c i)).1 ∧
    (round (net G) b (syncMapProtocol G h S) c).pos i =
      (afterS (net G) b (c.pos i) (c.entry i) (actF S (c.state i) (sview (net G) c i)).2.2).1 ∧
    (round (net G) b (syncMapProtocol G h S) c).status i =
      (afterS (net G) b (c.pos i) (c.entry i) (actF S (c.state i) (sview (net G) c i)).2.2).2.2 :=
  round_here (net G) (syncMapProtocol G h S) c i hi

/-- Both agents alive at the round `d` of the phase `j`. -/
def Good (j d : ℕ) (c : SConfig V St ℕ D 2) : Prop :=
  c.status 0 = .here ∧ c.status 1 = .here ∧ c.state 0 = ⟨0, j, d⟩ ∧ c.state 1 = ⟨1, j, d⟩ ∧
  c.pos 0 = u S 0 j (BlackHoleMapTwoAgents.dist (len S 0 j) d) ∧
  c.pos 1 = u S 0 j (min (BlackHoleMapTwoAgents.dist (len S 0 j) d) (len S 0 j - 1))

/-- The prober is dead; the waiter waits at the round `d` of the phase `j`. -/
def Bad (j d : ℕ) (c : SConfig V St ℕ D 2) : Prop :=
  c.status 0 = .dead ∧ c.status 1 = .here ∧ c.state 1 = ⟨1, j, d⟩ ∧
  c.pos 1 = u S 0 j (len S 0 j - 1)

variable (hb : b ≠ h)
include hb

lemma step_good {j d : ℕ} (hjb : j ≤ mm S b 0) (hjm : j + 1 < S.seq.length)
    (hd : d < 2 * len S 0 j) (hsafe : j < mm S b 0 ∨ d + 1 < len S 0 j)
    (c : SConfig V St ℕ D 2) (hc : Good S j d c) :
    Good S j (d + 1) (round (net G) b (syncMapProtocol G h S) c) := by
  obtain ⟨hs0, hs1, hst0, hst1, hp0, hp1⟩ := hc
  have hj : j < S.seq.length := by omega
  have hL := len_pos S (i := 0) hj
  obtain ⟨p, hmv, hpv, hpn⟩ := moveAct_go S (i := 0) hj hd
  have hmv' : moveAct S ⟨1, j, d⟩ = .go p := by
    rw [← hmv]; rfl
  have hnb : u S 0 j (BlackHoleMapTwoAgents.dist (len S 0 j) (d + 1)) ≠ b := by
    rw [Ne, u_eq_b_iff S hb hjb (BlackHoleMapTwoAgents.dist_le _ _)]
    unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
  have hdl := BlackHoleMapTwoAgents.dist_le (len S 0 j) d
  obtain ⟨r0s, r0p, r0t⟩ := round_map S c 0 hs0 (b := b)
  obtain ⟨r1s, r1p, r1t⟩ := round_map S c 1 hs1 (b := b)
  simp only [hst0, act0 S _ hjm, nextSt_lt S hd, hmv, hp0, afterS_go _ _ _ hpv, hpn, hnb,
    ↓reduceIte] at r0s r0p r0t
  refine ⟨r0t, ?_, r0s, ?_, r0p, ?_⟩
  · by_cases h3 : len S 0 j - 1 ≤ d ∧ d ≤ len S 0 j
    · rw [r1t, hst1, act1_wait S _ hjm (by omega) h3]; rfl
    · have h2 : ¬ (d = len S 0 j + 1 ∧ (sview (net G) c 1).mates.isEmpty = true) := by
        rintro ⟨hdL, hm⟩
        rw [mates1] at hm
        refine hm ⟨hs0, ?_⟩
        rw [hp0, hp1]; congr 1
        unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
      have hmin : min (BlackHoleMapTwoAgents.dist (len S 0 j) d) (len S 0 j - 1) =
          BlackHoleMapTwoAgents.dist (len S 0 j) d := by
        unfold BlackHoleMapTwoAgents.dist at *; split_ifs at * <;> omega
      rw [hmin] at hp1
      rw [r1t, hst1, act1_move S _ hjm h2 h3, hmv', hp1, afterS_go _ _ _ hpv, hpn]
      simp only [hnb, ↓reduceIte]
  · by_cases h3 : len S 0 j - 1 ≤ d ∧ d ≤ len S 0 j
    · rw [r1s, hst1, act1_wait S _ hjm (by omega) h3, nextSt_lt S hd]
    · have h2 : ¬ (d = len S 0 j + 1 ∧ (sview (net G) c 1).mates.isEmpty = true) := by
        rintro ⟨hdL, hm⟩
        rw [mates1] at hm
        refine hm ⟨hs0, ?_⟩
        rw [hp0, hp1]; congr 1
        unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
      rw [r1s, hst1, act1_move S _ hjm h2 h3, nextSt_lt S hd]
  · by_cases h3 : len S 0 j - 1 ≤ d ∧ d ≤ len S 0 j
    · rw [r1p, hst1, act1_wait S _ hjm (by omega) h3]
      simp only [afterS, hp1]; congr 1
      unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
    · have h2 : ¬ (d = len S 0 j + 1 ∧ (sview (net G) c 1).mates.isEmpty = true) := by
        rintro ⟨hdL, hm⟩
        rw [mates1] at hm
        refine hm ⟨hs0, ?_⟩
        rw [hp0, hp1]; congr 1
        unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
      have hmin : min (BlackHoleMapTwoAgents.dist (len S 0 j) d) (len S 0 j - 1) =
          BlackHoleMapTwoAgents.dist (len S 0 j) d := by
        unfold BlackHoleMapTwoAgents.dist at *; split_ifs at * <;> omega
      rw [hmin] at hp1
      have hmin2 : min (BlackHoleMapTwoAgents.dist (len S 0 j) (d + 1)) (len S 0 j - 1) =
          BlackHoleMapTwoAgents.dist (len S 0 j) (d + 1) := by
        unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
      rw [r1p, hst1, act1_move S _ hjm h2 h3, hmv', hp1, afterS_go _ _ _ hpv, hpn, hmin2]

lemma end_good {j : ℕ} (hjb : j < mm S b 0) (c : SConfig V St ℕ D 2)
    (hc : Good S j (2 * len S 0 j) c) :
    Good S (j + 1) 0 (round (net G) b (syncMapProtocol G h S) c) := by
  obtain ⟨hs0, hs1, hst0, hst1, hp0, hp1⟩ := hc
  have hjm : j + 1 < S.seq.length := by have := mm_lt S hb 0; omega
  have hL := len_pos S (i := 0) (c := j) (by omega)
  have hd0 : BlackHoleMapTwoAgents.dist (len S 0 j) (2 * len S 0 j) = 0 := by
    unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
  have hz : ∀ L, BlackHoleMapTwoAgents.dist L 0 = 0 := fun L => by
    unfold BlackHoleMapTwoAgents.dist; simp
  rw [hd0, u_zero] at hp0
  rw [hd0, Nat.zero_min, u_zero] at hp1
  obtain ⟨r0s, r0p, r0t⟩ := round_map S c 0 hs0 (b := b)
  obtain ⟨r1s, r1p, r1t⟩ := round_map S c 1 hs1 (b := b)
  have h2 : ¬ (2 * len S 0 j = len S 0 j + 1 ∧ (sview (net G) c 1).mates.isEmpty = true) := by
    rintro ⟨-, hm⟩
    rw [mates1] at hm
    exact hm ⟨hs0, by rw [hp0, hp1]⟩
  have h3 : ¬ (len S 0 j - 1 ≤ 2 * len S 0 j ∧ 2 * len S 0 j ≤ len S 0 j) := by omega
  rw [hst0, act0 S _ hjm, nextSt_end, moveAct_end] at r0s r0p r0t
  rw [hst1, act1_move S _ hjm h2 h3, nextSt_end, moveAct_end] at r1s r1p r1t
  refine ⟨r0t, r1t, r0s, r1s, ?_, ?_⟩
  · rw [r0p, hz, u_zero]; exact hp0
  · rw [r1p, hz, Nat.zero_min, u_zero]; exact hp1

lemma iter {j : ℕ} (hjb : j ≤ mm S b 0) (hjm : j + 1 < S.seq.length) (t n : ℕ)
    (hc : Good S j 0 (srun (net G) b h (syncMapProtocol G h S) t))
    (hn : ∀ d < n, d < 2 * len S 0 j ∧ (j < mm S b 0 ∨ d + 1 < len S 0 j)) :
    Good S j n (srun (net G) b h (syncMapProtocol G h S) (t + n)) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hn n (by omega)
    exact step_good S hb hjb hjm h1 h2 _ (ih fun d hd => hn d (by omega))

lemma phase_reach : ∀ j ≤ mm S b 0, ∃ t, Good S j 0 (srun (net G) b h (syncMapProtocol G h S) t)
  | 0, _ => ⟨0, rfl, rfl, rfl, rfl, by simp [srun, init, BlackHoleMapTwoAgents.dist, u_zero],
      by simp [srun, init, BlackHoleMapTwoAgents.dist, u_zero]⟩
  | j + 1, hj => by
    obtain ⟨t, ht⟩ := phase_reach j (by omega)
    have hjm : j + 1 < S.seq.length := by have := mm_lt S hb 0; omega
    refine ⟨t + 2 * len S 0 j + 1, end_good S hb (by omega) _ ?_⟩
    exact iter S hb (by omega) hjm t _ ht fun d hd => ⟨hd, Or.inl (by omega)⟩

/-- The internal form of the main theorem. -/
theorem solves_syncMap : SSolves G h b (syncMapProtocol G h S) 2 := by
  refine ⟨by norm_num, ?_⟩
  set β := mm S b 0
  have hβ : β < S.seq.length := mm_lt S hb 0
  obtain ⟨t, hs0, hs1, hst0, hst1, hp0, hp1⟩ := phase_reach S hb β le_rfl
  have hL := len_pos S (i := 0) hβ
  have hord : ord S 0 β = b := (ord_eq_b_iff S hb 0 hβ).2 rfl
  have hspec := path_spec S (i := 0) hβ
  by_cases hlast : S.seq.length ≤ β + 1
  · -- every probe was safe: both agents stop at `h` with the path to the last node
    refine ⟨t + 1, ⟨0, ?_⟩, ?_⟩
    · obtain ⟨-, -, r0t⟩ := round_map S _ 0 hs0 (b := b)
      change (round _ _ _ _).status 0 ≠ _
      rw [r0t, act_last S _ _ (by rw [hst0]; exact hlast)]
      simp [afterS]
    · have hpos : ∀ i : Fin 2, (srun (net G) b h (syncMapProtocol G h S) t).pos i = h := by
        intro i
        have hz : BlackHoleMapTwoAgents.dist (len S 0 β) 0 = 0 := by
          unfold BlackHoleMapTwoAgents.dist; simp
        fin_cases i
        · simpa [hz, u_zero] using hp0
        · simpa [hz, u_zero] using hp1
      have hfol : follow (net G) h (path S 0 β) = some b := by
        rw [follow_eq G _ _ (fun k hk => (hspec.1 k hk).2), hspec.2, hord]
      intro i _
      have hi : (srun (net G) b h (syncMapProtocol G h S) t).status i = .here := by
        fin_cases i
        · exact hs0
        · exact hs1
      have hsj : ((srun (net G) b h (syncMapProtocol G h S) t).state i).j = β := by
        fin_cases i
        · exact congrArg St.j hst0
        · exact congrArg St.j hst1
      obtain ⟨-, r0p, r0t⟩ := round_map S _ i hi (b := b)
      refine ⟨path S 0 β, ?_, ?_⟩
      · change (round _ _ _ _).status i = _
        rw [r0t, act_last S _ _ (by rw [hsj]; exact hlast), hsj]
        rfl
      · change follow _ ((round _ _ _ _).pos i) _ = _
        rw [r0p, act_last S _ _ (by rw [hsj]; exact hlast), hsj]
        simpa [afterS, hpos i] using hfol
  · push Not at hlast
    -- the probe of `b`: the prober dies, the waiter stops at `u (L - 1)`
    set L := len S 0 β with hLdef
    have hG1 := iter S hb le_rfl hlast t (L - 1) ⟨hs0, hs1, hst0, hst1, hp0, hp1⟩
      fun d hd => ⟨by change d < 2 * L; omega, Or.inr (by change d + 1 < L; omega)⟩
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG1
    have hd1 : BlackHoleMapTwoAgents.dist L (L - 1) = L - 1 := by
      unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
    have hd2 : BlackHoleMapTwoAgents.dist L (L - 1 + 1) = L := by
      unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
    rw [hd1, min_self] at g5
    rw [hd1] at g4
    set c₀ := srun (net G) b h (syncMapProtocol G h S) (t + (L - 1))
    -- round 1: the prober enters `b`
    have hB1 : Bad S β L (round (net G) b (syncMapProtocol G h S) c₀) := by
      obtain ⟨p, hmv, hpv, hpn⟩ := moveAct_go S (i := 0) (d := L - 1) hβ (by change L - 1 < 2 * L; omega)
      rw [hd1, hd2] at *
      have hub : u S 0 β L = b := by rw [u_len S hβ, hord]
      obtain ⟨-, -, r0t⟩ := round_map S c₀ 0 g0 (b := b)
      obtain ⟨r1s, r1p, r1t⟩ := round_map S c₀ 1 g1 (b := b)
      have h3 : L - 1 ≤ L - 1 ∧ L - 1 ≤ L := by omega
      rw [g2, act0 S _ hlast, hmv, g4, afterS_go _ _ _ hpv, hpn] at r0t
      simp only [hub, ↓reduceIte] at r0t
      rw [g3, act1_wait S (j := β) (d := L - 1) _ hlast (by change L - 1 ≠ L + 1; omega) h3] at r1s r1p r1t
      refine ⟨r0t, r1t, ?_, ?_⟩
      · rw [r1s, nextSt_lt S (i := 1) (j := β) (d := L - 1) (by change L - 1 < 2 * L; omega)]
        show (⟨1, β, L - 1 + 1⟩ : St) = ⟨1, β, L⟩
        rw [Nat.sub_add_cancel hL]
      · rw [r1p]; exact g5
    -- round 2: the waiter waits
    have hB2 : Bad S β (L + 1) (round (net G) b (syncMapProtocol G h S) (round (net G) b (syncMapProtocol G h S) c₀)) := by
      obtain ⟨b0, b1, b2, b3⟩ := hB1
      obtain ⟨r1s, r1p, r1t⟩ := round_map S _ 1 b1 (b := b)
      have h3 : L - 1 ≤ L ∧ L ≤ L := by omega
      rw [b2, act1_wait S (j := β) (d := L) _ hlast (by change L ≠ L + 1; omega) h3] at r1s r1p r1t
      refine ⟨round_dead _ _ _ _ 0 b0, r1t, ?_, ?_⟩
      · rw [r1s, nextSt_lt S (i := 1) (j := β) (d := L) (by change L < 2 * L; omega)]
      · rw [r1p]; exact b3
    -- round 3: the prober is missing; the waiter stops
    refine ⟨t + (L - 1) + 3, ?_⟩
    rw [show srun (net G) b h (syncMapProtocol G h S) (t + (L - 1) + 3) =
      round (net G) b (syncMapProtocol G h S) (round (net G) b (syncMapProtocol G h S)
        (round (net G) b (syncMapProtocol G h S) c₀)) from rfl]
    refine ⟨⟨1, ?_⟩, ?_⟩
    all_goals obtain ⟨b0, b1, b2, b3⟩ := hB2
    all_goals obtain ⟨-, r1p, r1t⟩ := round_map S _ 1 b1 (b := b)
    all_goals have hm : (sview (net G) (round (net G) b (syncMapProtocol G h S) (round (net G) b (syncMapProtocol G h S) c₀)) 1).mates.isEmpty
        = true := by rw [mates1, b0]; simp
    all_goals rw [b2, act1_stop S _ hlast rfl hm] at r1p r1t
    · rw [r1t]; simp [afterS]
    · intro i hi
      fin_cases i
      · exact absurd (round_dead _ _ _ _ 0 b0) hi
      · refine ⟨_, r1t, ?_⟩
        change follow (net G) ((round (net G) b (syncMapProtocol G h S)
          (round (net G) b (syncMapProtocol G h S)
            (round (net G) b (syncMapProtocol G h S) c₀))).pos 1) _ = _
        rw [r1p]
        simp only [afterS]
        rw [b3]
        have hk : L - 1 < (path S 0 β).length := by
          change L - 1 < len S 0 β; omega
        rw [List.drop_eq_getElem_cons hk, List.drop_of_length_le (by
          change len S 0 β ≤ L - 1 + 1; omega)]
        have hv := (hspec.1 (L - 1) hk).2
        have hn := walk_take_succ G (path S 0 β) h (L - 1) hk
        have hub : u S 0 β (L - 1 + 1) = b := by
          rw [show L - 1 + 1 = len S 0 β by omega, u_len S hβ, hord]
        simp only [u] at hub ⊢
        rw [hn] at hub
        change follow (net G) (walk G h (List.take (L - 1) (path S 0 β))) [(path S 0 β)[L - 1]] = some b
        simp [follow, net, hv, hub]

end MapProof

/-! ## Coding states and whiteboards by natural numbers -/

section Code

variable {S₁ W₁ : Type*}

/-- The protocol `P` with its states and whiteboards coded by natural numbers: the coded rule
decodes the state, the whiteboard and the states of the mates, applies `P`, and codes the
result. -/
def codeS (P : SProtocol S₁ W₁ D) (enc : S₁ → ℕ) (dec : ℕ → S₁) (encW : W₁ → ℕ)
    (decW : ℕ → W₁) : SProtocol ℕ ℕ D where
  init := fun i => enc (P.init i)
  board0 := encW P.board0
  act := fun s v =>
    let r := P.act (dec s) ⟨v.deg, decW v.board, v.entry, v.mates.map dec⟩
    (enc r.1, encW r.2.1, r.2.2)

/-- A configuration with its states and whiteboards coded. -/
def mapC (enc : S₁ → ℕ) (encW : W₁ → ℕ) (c : SConfig V S₁ W₁ D k) : SConfig V ℕ ℕ D k where
  pos := c.pos
  status := c.status
  entry := c.entry
  state := fun i => enc (c.state i)
  board := fun x => encW (c.board x)

variable (N : Net V D) (b h : V) (P : SProtocol S₁ W₁ D) (enc : S₁ → ℕ) (dec : ℕ → S₁)
  (encW : W₁ → ℕ) (decW : ℕ → W₁) (hd : ∀ s, dec (enc s) = s) (hdw : ∀ w, decW (encW w) = w)
include hd hdw

lemma res_code (c : SConfig V S₁ W₁ D k) (i : Fin k) :
    res N (codeS P enc dec encW decW) (mapC enc encW c) i =
      (enc (res N P c i).1, encW (res N P c i).2.1, (res N P c i).2.2) := by
  have key : P.act (dec ((mapC enc encW c).state i))
      ⟨(sview N (mapC enc encW c) i).deg, decW (sview N (mapC enc encW c) i).board,
        (sview N (mapC enc encW c) i).entry, (sview N (mapC enc encW c) i).mates.map dec⟩ =
      res N P c i := by
    unfold res
    congr 1
    · exact hd _
    · simp only [sview, mapC, hdw, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ => hd _
  change (enc (P.act _ _).1, encW (P.act _ _).2.1, (P.act _ _).2.2) = _
  rw [key]

lemma round_code (c : SConfig V S₁ W₁ D k) :
    round N b (codeS P enc dec encW decW) (mapC enc encW c) = mapC enc encW (round N b P c) := by
  have hr := res_code N P enc dec encW decW hd hdw c
  have hmv : ∀ i, moveOf N b (codeS P enc dec encW decW) (mapC enc encW c) i =
      moveOf N b P c i := fun i => by
    unfold moveOf; rw [hr]; rfl
  unfold round
  simp only [hmv, hr]
  unfold mapC
  congr 1
  · funext i
    by_cases hh : c.status i = .here
    · simp [hh]
    · simp [hh]
  · funext x
    change (match (writers c x).getLast? with
      | none => encW (c.board x)
      | some i => encW (res N P c i).2.1) = encW (match (writers c x).getLast? with
      | none => c.board x
      | some i => (res N P c i).2.1)
    cases (writers c x).getLast? <;> rfl

lemma srun_code (t : ℕ) :
    srun (k := k) N b h (codeS P enc dec encW decW) t = mapC enc encW (srun N b h P t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change round _ _ _ (srun _ _ _ _ t) = _
    rw [ih, round_code N b P enc dec encW decW hd hdw]
    rfl

end Code

section Main

open MobilityMatters.Papers.BlackHoleMapTwoAgents

/-- The code of a state. -/
def encS (s : St) : ℕ := Nat.pair s.id (Nat.pair s.j s.d)

/-- The decoding of a state. -/
def decS (n : ℕ) : St := ⟨n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  simp [encS, decS, Nat.unpair_pair]

/-- **The synchronous protocol with a map**, coded by natural numbers (states, whiteboards and
the states of the mates). -/
noncomputable def syncMapProtocolCoded (G : PortGraph V D) (h : V) (S : StNumbering G h) :
    SProtocol ℕ ℕ D :=
  codeS (syncMapProtocol G h S) encS decS id id

/-- The protocol never changes a whiteboard: it writes back the whiteboard it read. -/
lemma syncMapProtocol_board {G : PortGraph V D} {h : V} (S : StNumbering G h) (s : St)
    (v : SView ℕ St D) : ((syncMapProtocol G h S).act s v).2.1 = v.board :=
  syncMap_board S s v

/-- The coded protocol never changes a whiteboard either. -/
lemma syncMapProtocolCoded_board {G : PortGraph V D} {h : V} (S : StNumbering G h) (s : ℕ)
    (v : SView ℕ ℕ D) : ((syncMapProtocolCoded G h S).act s v).2.1 = v.board := by
  simp only [syncMapProtocolCoded, codeS, id]
  exact syncMap_board S _ _

end Main

/-- **Two synchronous agents with a map locate the black hole** on every graph with an
st-numbering `S` from the home base `h`, for every black hole `b ≠ h`.  The protocol depends
on the map (`G`, `h`, `S`), not on `b`, and never changes a whiteboard. -/
theorem two_agents_solve_sync_map {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (h : V) (S : BlackHoleStNumbering.StNumbering G h) (b : V) (hb : b ≠ h) :
    SSolves G h b (syncMapProtocol G h S) 2 :=
  solves_syncMap S hb

/-- The same, for the protocol coded by natural numbers. -/
theorem two_agents_solve_sync_map_coded {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (h : V) (S : BlackHoleStNumbering.StNumbering G h) (b : V) (hb : b ≠ h) :
    SSolves G h b (syncMapProtocolCoded G h S) 2 := by
  obtain ⟨hk, T, hT⟩ := two_agents_solve_sync_map G h S b hb
  refine ⟨hk, T, ?_⟩
  rw [syncMapProtocolCoded, srun_code (net G) b h _ encS decS id id decS_encS (fun _ => rfl)]
  exact hT

end MobilityMatters.Papers.BlackHoleSyncModel
