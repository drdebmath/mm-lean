module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Common.Async
public import MobilityMatters.Common.ExplorationBounds
public import MobilityMatters.Survey.ObliviousExploration.MoveLowerBound

@[expose] public section

/-!
# The robots on graphs: the move cost of an execution (hub task #799, graph-robots finding 14)

**The discrepancy (GR-time0, audit #297, F7).**  Every graph-robots assembler sets `time _ _ := 0`
and leaves `moves`/`movesBounded` at the Framework defaults (`moves = 0`, `movesBounded = False`,
`Formalization/Framework/Core.lean`): a row that reads moves on this engine states nothing.  The
affected builders are `Topology/RingWholeView.assemble` (ObliviousExploration `Ring`, `RingSsync`,
`RingExclusivePerpetual`), `Topology/GridWholeView.assemble`, `Topology/Ring.assemble`,
`Topology/GridEgo.assemble` and `Topology/Triangular.assemble`.  This file does **not** edit any of
them (coordinator ruling of 4 Dec 2026, condition (2)); it adds the measure.

## The measure (design contract of #799, approved 4 Dec 2026)

* `eventPos e` is the **position trace** of an asynchronous execution `e : AsyncExecution`
  (`Common/Async.lean`), one configuration per **event**; `eventMoves e T` is
  `ExplorationBounds.movesBefore (eventPos e) T`: the number of (event, robot) pairs in the first
  `T` events at which the robot's node changes.  Only a *Move* of the robot itself can change its
  node (`eventPos_succ_of_ne_move`), so a *Look*, a *Compute*, an idle event and a *Move* that
  stays cost `0`, and an event costs at most one traversal (`movers_card_le_one`).
* **The atomic-round bridge** (`eventMoves_toAsync_roundStart`): for a round execution `e`, the
  event cost of its expansion `e.toAsync` up to `roundStart T` is the sampled count of per-robot
  node changes over the first `T` rounds, because an activated robot has exactly one *Move* slot in
  its round and the others have none.  This recovers the older sampled count on that embedding.
  Outside the embedding the sampled count does **not** determine the event cost: the contract's
  separating execution (note of #799, part 4/4: `n = 7`, three robots at `0, 2, 4`, the
  always-forward program; one window replaced by three ordered cycles of robot `0` with signs
  `+, +, −`) has the same round-boundary samples and event cost `3` instead of `1`.  That
  execution is recorded in the contract, **not formalised** here.
* **The model-level measure** (ring, `withEventMoves`): `RingMoveBound P p w m` says that **every**
  ordered, fair asynchronous execution of the program, from **every** start the start policy
  admits, with the chirality's orientation clause, makes at most `m` traversals in every prefix.
  The quantifier is universal over the event executions (the adversary's choice; ruling condition
  (1)), never over the existential witness trace of a sampled run (`Async.IsFairTrace`).
  `ringMoves` is the least such `m` (`Nat.find`, as `UniformDeployment.instanceMoves`), `0` when
  there is none; `movesBounded` is the existence of a bound.  The round `time` slot is untouched.
* **Separation from the old reading** (`withEventMoves_stay`): on an admitted always-stay program
  the new reading has `movesBounded` with `moves = 0`, where the old model has
  `movesBounded = False` (`assemble_movesBounded_false`).
* **Bridge to the run-level lower bound** (`eventMoves_eq_totalMoves`,
  `nodes_sub_robots_le_eventMoves`): `MoveLowerBound.nodes_sub_robots_le_moves` read on the event
  trace: a prefix of an event execution that covers every node makes at least `|V| - k` traversals.
  **No row credit is booked** by this file (ruling condition (4)).

## Scope and fidelity (ruling condition (5))

The generated ring model is **stronger than the sources**: the robots know `n`, the multiplicity
detection is exact-count, and ASYNC is read on atomic rounds (tracker "Audit #297").  The event cost
reading applies to **fault-free** executions only: an `AsyncExecution` has no faulty robots, and the
fault policies (crash, Byzantine) and the exclusivity clause of `RingWholeView.env` are not read by
`RingMoveBound`; other fault or topology policies need their own traversal proofs before they use
this interpretation.  `withEventMoves` is the ASYNC (CORDA) reading: it is meant for the generated
ObliviousExploration `Ring` variant only, selected by the generator in a later coordinator 2b.

## Rows (sources: [Lamani2010Ring], arXiv:0910.0832v1, p.1 abstract, p.2 Contribution, §4 Lemmas 3-5
pp.8-13)

| Source | Lean | Status |
|---|---|---|
| O(n) moves part of Lamani Thm (p.2), `obligation_Lamani2010Ring_ring_1` R2 moves | — | WITHHELD (2b restates on `M.onMoves`) |
| Ω(n) moves (p.2), `obligation_lb_Lamani2010Ring_ring_4` (tracker row 6) | — | WITHHELD |
| Θ(n) moves, `obligation_optimal_time_ring` (tracker row 7) | — | WITHHELD |
| `n - k` traversals on a covering prefix (p.2) | `nodes_sub_robots_le_eventMoves` | PROVED on event executions (no credit) |
| event cost = sampled cost on the round embedding | `eventMoves_toAsync_roundStart` | PROVED |
| separating execution, cost 1 vs 3 (contract 4/4) | — | NOT FORMALISED (argued in the contract) |
-/

namespace MobilityMatters.Assemble.GraphRobots.ExecutionCost

open Classical
open MobilityMatters.Common
open MobilityMatters.Common.Async
open MobilityMatters.Formalization

/-! ## The event cost of an asynchronous execution -/

section Generic

variable {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}

/-- The **position trace** of an asynchronous execution: the node of every robot after `t`
events. -/
noncomputable def eventPos (e : AsyncExecution sys alg) (t : ℕ) (i : ι) : sys.Pos :=
  (e.conf t i).1.1

/-- The **event cost** of the first `T` events: the number of (event, robot) pairs at which the
robot's node changes (`ExplorationBounds.movesBefore` on the position trace). -/
noncomputable def eventMoves [Fintype ι] (e : AsyncExecution sys alg) (T : ℕ) : ℕ :=
  ExplorationBounds.movesBefore (eventPos e) T

/-- An event that is not a *Move* of the robot `i` leaves its node unchanged. -/
theorem run_pos_of_ne_move (adv : sys.Adv) (s : AState sys S) (ev : Event ι) (i : ι)
    (h : ev ≠ .move i) : ((s.run alg adv ev).conf i).1.1 = (s.conf i).1.1 := by
  cases ev with
  | idle => rfl
  | look j => rfl
  | compute j =>
    rw [AState.run.eq_def]
    dsimp only
    split
    · rfl
    · rcases eq_or_ne i j with rfl | hij
      · simp [Function.update]
      · simp [Function.update, hij]
  | move j =>
    have hij : i ≠ j := fun h' => h (h' ▸ rfl)
    rw [AState.run.eq_def]
    dsimp only
    split
    · simp [Function.update, hij]
    · rfl

/-- Only a *Move* of the robot `i` changes its node. -/
theorem eventPos_succ_of_ne_move (e : AsyncExecution sys alg) {t : ℕ} {i : ι}
    (h : e.ev t ≠ .move i) : eventPos e (t + 1) i = eventPos e t i :=
  run_pos_of_ne_move (e.adv t) (e.state t) (e.ev t) i h

/-- A robot whose node changes at the event `t` is the robot that moves at `t`. -/
theorem ev_eq_move_of_mem_movers [Fintype ι] (e : AsyncExecution sys alg) {t : ℕ} {i : ι}
    (hi : i ∈ ExplorationBounds.movers (eventPos e) t) : e.ev t = .move i := by
  by_contra h
  simp only [ExplorationBounds.movers, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi (eventPos_succ_of_ne_move e h)

/-- **An event costs at most one traversal.** -/
theorem movers_card_le_one [Fintype ι] (e : AsyncExecution sys alg) (t : ℕ) :
    (ExplorationBounds.movers (eventPos e) t).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have h1 := ev_eq_move_of_mem_movers e ha
  have h2 := ev_eq_move_of_mem_movers e hb
  rw [h1] at h2
  exact Event.move.inj h2

/-- **A *Look*, a *Compute* and an idle event cost nothing.** -/
theorem movers_eq_empty_of_not_move [Fintype ι] (e : AsyncExecution sys alg) {t : ℕ}
    (h : ∀ i, e.ev t ≠ .move i) : ExplorationBounds.movers (eventPos e) t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  exact h i (ev_eq_move_of_mem_movers e hi)

/-- A robot that does not move between the events `a` and `b` keeps its node. -/
theorem eventPos_const (e : AsyncExecution sys alg) {i : ι} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → e.ev s ≠ .move i) : eventPos e b i = eventPos e a i := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [eventPos_succ_of_ne_move e (h b hab (Nat.lt_succ_self b))]
    exact ih (fun s h1 h2 => h s h1 (by omega))

/-- The event cost is monotone in the prefix. -/
theorem eventMoves_mono [Fintype ι] (e : AsyncExecution sys alg) {T T' : ℕ} (h : T ≤ T') :
    eventMoves e T ≤ eventMoves e T' := by
  unfold eventMoves ExplorationBounds.movesBefore
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-! ### The bridge to the run-level count of `MoveLowerBound` -/

/-- The event cost is the family's `totalMoves` of the configuration sequence of the execution. -/
theorem eventMoves_eq_totalMoves [Fintype ι] (e : AsyncExecution sys alg) (T : ℕ) :
    eventMoves e T = Survey.ObliviousExploration.totalMoves (fun t => e.conf t) T := by
  unfold eventMoves ExplorationBounds.movesBefore Survey.ObliviousExploration.totalMoves
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold Survey.ObliviousExploration.movesIn ExplorationBounds.movers
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hc : eventPos e (t + 1) i = eventPos e t i
  · have hc' : Survey.ObliviousExploration.nodeOf (e.conf (t + 1)) i =
        Survey.ObliviousExploration.nodeOf (e.conf t) i := hc
    simp [hc, hc']
  · have hc' : Survey.ObliviousExploration.nodeOf (e.conf (t + 1)) i ≠
        Survey.ObliviousExploration.nodeOf (e.conf t) i := hc
    simp [hc, hc']

/-- **`n - k` traversals on a covering prefix, on the event trace**
(`MoveLowerBound.nodes_sub_robots_le_moves` read on an asynchronous execution; [Lamani2010Ring]
p.2).  No row credit is booked by this theorem. -/
theorem nodes_sub_robots_le_eventMoves [Fintype ι] [Fintype sys.Pos]
    (e : AsyncExecution sys alg) (T : ℕ)
    (hcover : ∀ v : sys.Pos, ∃ t ≤ T, Survey.ObliviousExploration.visitedIn (e.conf t) v) :
    Fintype.card sys.Pos - Fintype.card ι ≤ eventMoves e T := by
  rw [eventMoves_eq_totalMoves]
  exact Survey.ObliviousExploration.MoveLowerBound.nodes_sub_robots_le_moves
    (fun t => e.conf t) T hcover

end Generic

/-! ## The atomic-round bridge -/

section Bridge

variable {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι} {S : Type*}
  {alg : Algorithm sys S}

/-- In the expansion of a round, the only slot that can be a *Move* of the robot `i` is its move
slot `2 N + idx i`. -/
theorem expandEvent_move_slot (σ : Schedule.RoundSchedule ι) {T s : ℕ} {i : ι}
    (hs : s < roundLength (ι := ι))
    (h : expandEvent σ (roundStart (ι := ι) T + s) = .move i) :
    s = 2 * N (ι := ι) + idx i := by
  have hL : roundLength (ι := ι) = 3 * N (ι := ι) := rfl
  simp only [expandEvent, roundStart_div (ι := ι) T s hs, roundStart_mod (ι := ι) T s hs] at h
  split_ifs at h with h1 h2
  · simp only [slotEvent] at h
    split_ifs at h
  · simp only [slotEvent] at h
    split_ifs at h
  · simp only [slotEvent] at h
    split_ifs at h with h3
    · simp only [Event.move.injEq] at h
      have he : ent (ι := ι) (s - 2 * N (ι := ι)) = ent (ι := ι) (idx i) := by
        rw [ent_idx]; exact h
      have := ent_inj (ι := ι) (by omega) (idx_lt i) he
      omega

/-- The expansion has the round configurations at every round boundary. -/
theorem toAsync_conf_all (e : Execution sys alg) (t : ℕ) :
    (e.toAsync.state (roundStart (ι := ι) t)).conf = e.conf t := by
  cases t with
  | zero => simp [Execution.toAsync, AsyncExecution.state, roundStart]
  | succ t => exact e.toAsync_conf t

/-- The position trace of the expansion `e.toAsync` of a round execution `e`, read at the start of round `t` (event `roundStart t`), is the node of robot `i` in the round configuration `e.conf t`. -/
theorem eventPos_toAsync_roundStart (e : Execution sys alg) (t : ℕ) (i : ι) :
    eventPos e.toAsync (roundStart (ι := ι) t) i = (e.conf t i).1.1 := by
  show ((e.toAsync.state (roundStart (ι := ι) t)).conf i).1.1 = _
  rw [toAsync_conf_all]

/-- In one round of the expansion a robot changes its node at most once, at its move slot, and
it does so exactly when the round changes its node. -/
theorem round_changes (e : Execution sys alg) (T : ℕ) (i : ι) :
    (∑ s ∈ Finset.range (roundLength (ι := ι)),
      if eventPos e.toAsync (roundStart (ι := ι) T + s + 1) i ≠
          eventPos e.toAsync (roundStart (ι := ι) T + s) i then 1 else 0)
      = if (e.conf (T + 1) i).1.1 ≠ (e.conf T i).1.1 then 1 else 0 := by
  have hL : roundLength (ι := ι) = 3 * N (ι := ι) := rfl
  have hs₀ : 2 * N (ι := ι) + idx i < roundLength (ι := ι) := by
    have := idx_lt i; omega
  have hnot : ∀ s, s < roundLength (ι := ι) → s ≠ 2 * N (ι := ι) + idx i →
      e.toAsync.ev (roundStart (ι := ι) T + s) ≠ .move i :=
    fun s hs hne hev => hne (expandEvent_move_slot e.sched hs hev)
  rw [Finset.sum_eq_single (2 * N (ι := ι) + idx i)]
  · have h1 : eventPos e.toAsync (roundStart (ι := ι) T + (2 * N (ι := ι) + idx i)) i =
        eventPos e.toAsync (roundStart (ι := ι) T) i :=
      eventPos_const e.toAsync (by omega) (fun s h1 h2 => by
        have := hnot (s - roundStart (ι := ι) T) (by omega) (by omega)
        rwa [show roundStart (ι := ι) T + (s - roundStart (ι := ι) T) = s by omega] at this)
    have h2 : eventPos e.toAsync (roundStart (ι := ι) T + roundLength (ι := ι)) i =
        eventPos e.toAsync (roundStart (ι := ι) T + (2 * N (ι := ι) + idx i) + 1) i :=
      eventPos_const e.toAsync (by omega) (fun s h1 h2 => by
        have := hnot (s - roundStart (ι := ι) T) (by omega) (by omega)
        rwa [show roundStart (ι := ι) T + (s - roundStart (ι := ι) T) = s by omega] at this)
    have ha : roundStart (ι := ι) T + roundLength (ι := ι) = roundStart (ι := ι) (T + 1) := by
      simp only [roundStart]; ring
    rw [h1, ← h2, ha, eventPos_toAsync_roundStart, eventPos_toAsync_roundStart]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    simp [eventPos_succ_of_ne_move e.toAsync (hnot s hs hne)]
  · intro h
    exact absurd (Finset.mem_range.mpr hs₀) h

/-- **The atomic-round bridge**: the event cost of the expansion of a round execution, up to the
start of round `T`, is the sampled count of per-robot node changes over the first `T` rounds. -/
theorem eventMoves_toAsync_roundStart (e : Execution sys alg) (T : ℕ) :
    eventMoves e.toAsync (roundStart (ι := ι) T) =
      ExplorationBounds.movesBefore (fun t i => (e.conf t i).1.1) T := by
  induction T with
  | zero => simp [eventMoves, ExplorationBounds.movesBefore, roundStart]
  | succ T ih =>
    have hR : roundStart (ι := ι) (T + 1) = roundStart (ι := ι) T + roundLength (ι := ι) := by
      simp only [roundStart]; ring
    have hsplit : eventMoves e.toAsync (roundStart (ι := ι) T + roundLength (ι := ι)) =
        eventMoves e.toAsync (roundStart (ι := ι) T) +
          ∑ s ∈ Finset.range (roundLength (ι := ι)),
            (ExplorationBounds.movers (eventPos e.toAsync) (roundStart (ι := ι) T + s)).card := by
      unfold eventMoves ExplorationBounds.movesBefore
      exact Finset.sum_range_add _ _ _
    rw [hR, hsplit, ih]
    unfold ExplorationBounds.movesBefore
    rw [Finset.sum_range_succ]
    congr 1
    simp only [ExplorationBounds.movers, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact round_changes e T i

/-- The same bridge, in the family's `totalMoves`: the event cost of the expansion up to round
`T` is the sampled `totalMoves` of the round execution. -/
theorem eventMoves_toAsync_eq_totalMoves (e : Execution sys alg) (T : ℕ) :
    eventMoves e.toAsync (roundStart (ι := ι) T) =
      Survey.ObliviousExploration.totalMoves (fun t => e.conf t) T := by
  rw [eventMoves_toAsync_roundStart]
  unfold ExplorationBounds.movesBefore Survey.ObliviousExploration.totalMoves
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold Survey.ObliviousExploration.movesIn ExplorationBounds.movers
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hc : (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
  · have hc' : Survey.ObliviousExploration.nodeOf (e.conf (t + 1)) i =
        Survey.ObliviousExploration.nodeOf (e.conf t) i := hc
    simp [hc, hc']
  · have hc' : Survey.ObliviousExploration.nodeOf (e.conf (t + 1)) i ≠
        Survey.ObliviousExploration.nodeOf (e.conf t) i := hc
    simp [hc, hc']

end Bridge

/-! ## The ring model read on its event cost -/

section Ring

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView

/-- The asynchronous executions of a program on a ring of `n` nodes. -/
abbrev RingAsync (p : ObliviousRingProgram) (n : ℕ) (read : ℕ → ℕ) : Type :=
  AsyncExecution (system n p.robots read) (toAlgorithm p n read)

/-- The event executions the cost reading quantifies over: **ordered** (every robot's events
follow *Look*, *Compute*, *Move*), **fair** (every robot completes infinitely many cycles), and
with every orientation `+1` under a common chirality.  Fault-free by construction. -/
def RingEventOk (P : Parts) {p : ObliviousRingProgram} {n : ℕ} {read : ℕ → ℕ}
    (e : RingAsync p n read) : Prop :=
  e.Ordered ∧ e.Fair ∧ (P.chirality.common → ∀ t i, e.adv t i = true)

/-- A **move bound** `m`: from every start the start policy admits, every admitted event
execution makes at most `m` traversals in every prefix. -/
def RingMoveBound (P : Parts) (p : ObliviousRingProgram) (w : ObliviousRingInstance) (m : ℕ) :
    Prop :=
  ∀ pos : Fin p.robots → ZMod w.n, P.start.allows (p.initPos w.n w.hn) pos →
    ∀ e : RingAsync p w.n P.multiplicity.reading,
      e.c₀ = initialConfiguration (system w.n p.robots P.multiplicity.reading)
        (toAlgorithm p w.n P.multiplicity.reading) pos →
      RingEventOk P e → ∀ T, eventMoves e T ≤ m

/-- The **moves** of a program on a ring: the least move bound, `0` when there is none. -/
noncomputable def ringMoves (P : Parts) (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    ℕ :=
  if h : ∃ m, RingMoveBound P p w m then Nat.find h else 0

/-- The least move bound is at most any move bound. -/
theorem ringMoves_le {P : Parts} {p : ObliviousRingProgram} {w : ObliviousRingInstance} {m : ℕ}
    (h : RingMoveBound P p w m) : ringMoves P p w ≤ m := by
  unfold ringMoves
  split_ifs with hh
  · exact Nat.find_min' hh h
  · exact absurd ⟨m, h⟩ hh

/-- The least move bound is a move bound. -/
theorem ringMoves_spec {P : Parts} {p : ObliviousRingProgram} {w : ObliviousRingInstance}
    (h : ∃ m, RingMoveBound P p w m) : RingMoveBound P p w (ringMoves P p w) := by
  unfold ringMoves
  split_ifs
  exact Nat.find_spec h

/-- **The ring model read on its event cost**: `RingWholeView.assemble` with `moves` the least
move bound over every admitted event execution and `movesBounded` its existence.  Every other
field, the round `time` slot included, is the assembled model's. -/
noncomputable def withEventMoves (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) :
    Model :=
  { assemble axes goal P with
    moves := ringMoves P
    movesBounded := fun p w => ∃ m, RingMoveBound P p w m }

@[simp] theorem withEventMoves_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (P : Parts) : (withEventMoves axes goal P).assumptions = axesToAssumptions axes goal := rfl

/-- Reading the event cost does not change what it means to solve the goal: for every program `p` and ring instance `w`, `(withEventMoves axes goal P).Solves p w` holds iff `(assemble axes goal P).Solves p w` does (by `Iff.rfl`). -/
theorem withEventMoves_solves (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).Solves p w ↔ (assemble axes goal P).Solves p w := Iff.rfl

/-- Reading the event cost does not change admissibility: for every program `p` and ring instance `w`, `(withEventMoves axes goal P).admits p w` holds iff `(assemble axes goal P).admits p w` does (by `Iff.rfl`). -/
theorem withEventMoves_admits (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).admits p w ↔ (assemble axes goal P).admits p w := Iff.rfl

/-- The round `time` slot is untouched: `(withEventMoves axes goal P).time p w` equals `(assemble axes goal P).time p w` for every program `p` and ring instance `w` (by `rfl`). -/
theorem withEventMoves_time (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).time p w = (assemble axes goal P).time p w := rfl

/-- The `moves` of `withEventMoves axes goal P` on a program `p` and ring instance `w` is `ringMoves P p w`, the least move bound over the admitted event executions (by `rfl`). -/
theorem withEventMoves_moves (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).moves p w = ringMoves P p w := rfl

/-- The move rows read the event cost through `Model.onMoves`. -/
theorem withEventMoves_onMoves_time (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).onMoves.time p w = ringMoves P p w := rfl

/-- The old reading: the assembled model has no move bound at all. -/
theorem assemble_movesBounded_false (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    ¬ (assemble axes goal P).movesBounded p w := fun h => h

/-- The **always-stay** program of `k` robots. -/
def stayProgram (k : ℕ) : ObliviousRingProgram where
  robots := k
  initPos := fun n _ _ => (0 : ZMod n)
  compute := fun _ _ => .stay

/-- Under the always-stay program no robot ever changes node, in any event execution (ordered or
not). -/
theorem stay_eventPos {k n : ℕ} {read : ℕ → ℕ} (e : RingAsync (stayProgram k) n read) :
    ∀ t, (∀ i, eventPos e t i = eventPos e 0 i) ∧
      (∀ i a, (e.state t).act i = some a → a = .stay) ∧
      (∀ i cf, (e.state t).seen i = some cf → (cf i).1 = eventPos e t i) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i => rfl, fun i a h => ?_, fun i cf h => ?_⟩
    · simp [AsyncExecution.state] at h
    · simp [AsyncExecution.state] at h
  | succ t ih =>
    obtain ⟨hpos, hact, hseen⟩ := ih
    -- every robot keeps its node at the event `t`
    have hstep : ∀ i, eventPos e (t + 1) i = eventPos e t i := by
      intro i
      by_cases hm : e.ev t = .move i
      · show (((e.state t).run (toAlgorithm (stayProgram k) n read) (e.adv t) (e.ev t)).conf i).1.1
            = ((e.state t).conf i).1.1
        rw [hm, AState.run.eq_def]
        dsimp only
        split
        · next _ _ a cf ha hcf =>
          have h1 := hact i a ha
          have h2 := hseen i cf hcf
          subst h1
          simp only [Function.update, dite_true]
          exact h2
        · rfl
      · exact eventPos_succ_of_ne_move e hm
    refine ⟨fun i => (hstep i).trans (hpos i), fun i a h => ?_, fun i cf h => ?_⟩
    · change ((e.state t).run (toAlgorithm (stayProgram k) n read) (e.adv t) (e.ev t)).act i
        = some a at h
      cases hev : e.ev t with
      | idle => rw [hev] at h; exact hact i a h
      | look j => rw [hev] at h; exact hact i a h
      | compute j =>
        rw [hev, AState.run.eq_def] at h
        dsimp only at h
        split at h
        · exact hact i a h
        · rcases eq_or_ne i j with rfl | hij
          · simp [Function.update] at h
            subst h
            rfl
          · simp [Function.update, hij] at h
            exact hact i a h
      | move j =>
        rw [hev, AState.run.eq_def] at h
        dsimp only at h
        split at h
        · rcases eq_or_ne i j with rfl | hij
          · simp [Function.update] at h
          · simp [Function.update, hij] at h
            exact hact i a h
        · exact hact i a h
    · rw [hstep i]
      change ((e.state t).run (toAlgorithm (stayProgram k) n read) (e.adv t) (e.ev t)).seen i
        = some cf at h
      cases hev : e.ev t with
      | idle => rw [hev] at h; exact hseen i cf h
      | look j =>
        rw [hev, AState.run.eq_def] at h
        dsimp only at h
        rcases eq_or_ne i j with rfl | hij
        · simp [Function.update] at h
          subst h
          rfl
        · simp [Function.update, hij] at h
          exact hseen i cf h
      | compute j =>
        rw [hev, AState.run.eq_def] at h
        dsimp only at h
        split at h
        · exact hseen i cf h
        · exact hseen i cf h
      | move j =>
        rw [hev, AState.run.eq_def] at h
        dsimp only at h
        split at h
        · exact hseen i cf h
        · exact hseen i cf h

/-- Under the always-stay program every event execution costs nothing. -/
theorem stay_eventMoves {k n : ℕ} {read : ℕ → ℕ} (e : RingAsync (stayProgram k) n read)
    (T : ℕ) : eventMoves e T = 0 := by
  unfold eventMoves ExplorationBounds.movesBefore
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [ExplorationBounds.movers, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi (((stay_eventPos e (t + 1)).1 i).trans ((stay_eventPos e t).1 i).symm)

/-- **Separation from the old reading**: on the always-stay program the event cost reading has a
move bound, of value `0`, while the assembled model has none (`assemble_movesBounded_false`). -/
theorem withEventMoves_stay (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) (k : ℕ)
    (w : ObliviousRingInstance) :
    (withEventMoves axes goal P).movesBounded (stayProgram k) w ∧
      (withEventMoves axes goal P).moves (stayProgram k) w = 0 ∧
      ¬ (assemble axes goal P).movesBounded (stayProgram k) w := by
  have hb : RingMoveBound P (stayProgram k) w 0 := by
    intro pos _ e _ _ T
    rw [stay_eventMoves e T]
  refine ⟨⟨0, hb⟩, ?_, assemble_movesBounded_false axes goal P _ _⟩
  exact Nat.le_zero.mp (ringMoves_le hb)

/-- The always-stay program is admitted on every ring with more nodes than robots, when it has a
robot. -/
theorem stayProgram_admitted (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) {k : ℕ}
    (w : ObliviousRingInstance) (hk : 0 < k) (hkn : k < w.n) :
    (withEventMoves axes goal P).admits (stayProgram k) w := ⟨hk, hkn⟩

end Ring

end MobilityMatters.Assemble.GraphRobots.ExecutionCost

