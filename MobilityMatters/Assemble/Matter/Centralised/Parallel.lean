module

public import MobilityMatters.Assemble.Matter.Centralised

@[expose] public section

/-!
# Programmable matter: parallel time for the family `centralised-transformations`

The **parallel** semantics of [Michail2019Transformation] (hub task 112, 17 Nov 2026).  The
sequential assembler `Centralised.assembleT` measures the least number of **sequential** moves
(one module per step, `Centralised.TimeBound`); the survey's measure `time` of the variant
`sliding` is **parallel time** ("any number of 'valid' movements may occur in parallel", §2,
p. 6), so its three rows on `time` (`O(n)`, `Ω(n)`, `Θ(n)`) are read over the assembler of this
file, `assembleParT`, and not over `assembleT` (on sequential moves the `O(n)` row is false:
Theorem 18, p. 31, gives `Θ(n²)` steps for a ladder into a line when one movement is performed per
step).

## The step

A parallel step (`ValidParallelStep`) moves a finite set `P` of modules simultaneously, the module
at `p` to `f p`:

* each movement is an allowed move of the mechanism, read in the shape `S` **before** the step,
  the moving modules and their destinations are distinct and every destination is empty
  (`Survey.CentralisedTransformations.ParallelStep`, reused);
* the movements are **valid**: "their whole movement paths correspond to pairwise disjoint
  sub-areas of the grid" ([Michail2019Transformation] §2, footnote 1, p. 6).  The area a
  movement sweeps (`sweep`) is its start and end cell and the empty cells adjacent to both: the
  corner cell of a rotation, and nothing more for a sliding (its two cells are adjacent, and two
  adjacent cells of the square grid have no common neighbour);
* the shape after the step is **connected** (§5.1, p. 32: "We now maintain the connectivity
  preservation requirement but allow an unbounded number of rotation and/or sliding movements to
  occur simultaneously in a single step"; Proposition 14, Theorem 19 and Proposition 15 are all
  in §5.1).

**Reading (coordinator approval of 17 Nov 2026).**  The footnote constrains only the movement
paths, so a module that serves as the pivot of a rotation or as the line of a sliding is read in
the shape before the step and **may itself move in the same step** (the literal reading; no extra
"supports stay" condition).  The `Ω(n)` lower bound holds under either reading, since every module
still moves to a cell at distance at most one per step.

## The measure

`ParTimeBound` / `parTime` mirror `Centralised.TimeBound` / `Centralised.time`: the least number
of parallel steps to the target, `0` if there is none (a junk value; `timeBounded` records
whether a bound exists).  `assembleParT` is `assembleT` with this measure and goal; its
assumptions are the variant's with the pair `("time", "parallel")` appended, so that the parallel
rows (`hassumptions : M.assumptions = assumptions_<v>_parallel`) cannot be instantiated by the
sequential model and conversely.

## Table

| source | Lean name | status |
|---|---|---|
| §2 fn. 1 p. 6 (valid parallel movements) | `sweep`, `ValidParallelStep` | DEFINITION |
| §5.1 p. 32 (connectivity kept) | `ValidParallelStep` (third conjunct) | DEFINITION |
| parallel time | `ParTimeBound`, `parTime`, `assembleParT` | DEFINITION |
| a sequential run is a parallel run (one module per step) | `exists_parTimeBound_of_timeBound`, `parTime_le_of_timeBound` | PROVED |
| Proposition 14, Theorem 19 (`O(n)`), Proposition 15 (`Ω(n)`) | the rows of `Claims/CentralisedTransformations/Sliding.lean` | NOT PROVED here (follow-ups) |

[Michail2019Transformation]: https://arxiv.org/abs/1703.04381
-/

namespace MobilityMatters.Assemble.Matter.Centralised.Parallel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.CentralisedTransformations (Cell grid ConnectedShape ParallelStep
  SoundMove)

/-- The **area a movement sweeps**, from the cell `p` to the cell `p'` in the shape `S`: the two
cells and the empty cells adjacent to both.  For a rotation (`p`, `p'` diagonal) the extra cell is
the empty corner it passes through (the pivot is occupied); for a sliding (`p`, `p'` adjacent)
there is none ([Michail2019Transformation] §2, footnote 1, p. 6). -/
def sweep (S : Set Cell) (p p' : Cell) : Set Cell :=
  {p, p'} ∪ {c | c ∉ S ∧ grid.Adj p c ∧ grid.Adj c p'}

/-- A **valid parallel step** from the shape `S` to the shape `S'`: the modules at the cells of
`P` move simultaneously, the one at `p` to `f p`, by allowed moves read in `S`
(`ParallelStep`), their swept areas are pairwise disjoint ([Michail2019Transformation] §2,
footnote 1, p. 6), and the shape after the step is connected (§5.1, p. 32).  A module used as a
pivot or as a sliding line may itself move in the same step (the literal footnote). -/
def ValidParallelStep (Move : Set Cell → Cell → Cell → Prop) (S S' : Set Cell)
    (P : Finset Cell) (f : Cell → Cell) : Prop :=
  ParallelStep Move S S' P f ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (sweep S p (f p)) (sweep S q (f q))) ∧
  ConnectedShape S'

/-- A **parallel transformation** chosen by the controller: the shape at each step, the modules
that move at each step and the cell each one moves to.  The conditions it must satisfy are in the
goal (`parGoalOf`). -/
structure ParPlan where
  /-- the shape the modules occupy at each step -/
  shapes : ℕ → Set Cell
  /-- the modules that move at each step -/
  moved : ℕ → Finset Cell
  /-- the cell each module moves to at each step -/
  dest : ℕ → Cell → Cell

/-- The **goal**: the shapes of the plan transform the start shape into the target shape by valid
parallel steps. -/
def parGoalOf (P : Parts) (plan : ParPlan) (w : Survey.CentralisedTransformations.Instance) :
    Prop :=
  plan.shapes 0 = w.start ∧ ∃ T, Survey.CentralisedTransformations.Placed w.target (plan.shapes T) ∧
    ∀ t < T, ValidParallelStep P.mechanism.move (plan.shapes t) (plan.shapes (t + 1))
      (plan.moved t) (plan.dest t)

/-- A parallel transformation reaches the target within `m` parallel steps. -/
def ParTimeBound (P : Parts) (plan : ParPlan) (w : Survey.CentralisedTransformations.Instance)
    (m : ℕ) : Prop :=
  plan.shapes 0 = w.start ∧ ∃ T ≤ m, Survey.CentralisedTransformations.Placed w.target (plan.shapes T) ∧
    ∀ t < T, ValidParallelStep P.mechanism.move (plan.shapes t) (plan.shapes (t + 1))
      (plan.moved t) (plan.dest t)

/-- The **parallel time**: the least number of parallel steps to the target, or zero if no bound
exists. -/
noncomputable def parTime (P : Parts) (plan : ParPlan)
    (w : Survey.CentralisedTransformations.Instance) : ℕ := by
  classical
  exact if h : ∃ m, ParTimeBound P plan w m then Nat.find h else 0

/-- The goal holds exactly when some parallel time bound exists. -/
theorem parGoalOf_iff_exists_parTimeBound (P : Parts) (plan : ParPlan)
    (w : Survey.CentralisedTransformations.Instance) :
    parGoalOf P plan w ↔ ∃ m, ParTimeBound P plan w m := by
  constructor
  · rintro ⟨h0, T, hT, hs⟩
    exact ⟨T, h0, T, le_rfl, hT, hs⟩
  · rintro ⟨m, h0, T, -, hT, hs⟩
    exact ⟨h0, T, hT, hs⟩

/-- The parallel time is at most every parallel time bound. -/
theorem parTime_le {P : Parts} {plan : ParPlan} {w : Survey.CentralisedTransformations.Instance}
    {m : ℕ} (h : ParTimeBound P plan w m) : parTime P plan w ≤ m := by
  classical
  have hex : ∃ m, ParTimeBound P plan w m := ⟨m, h⟩
  simp only [parTime, hex, ↓reduceDIte]
  exact Nat.find_min' hex h

/-- **The parallel assembler of the family `centralised-transformations`**: `assembleT` with
valid parallel steps and the parallel time as its measure.  Its assumptions are the variant's with
`("time", "parallel")` appended (the measure is parallel time, §2 fn. 1 and §5.1 of
[Michail2019Transformation]). -/
noncomputable def assembleParT (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  { assumptions := axesToAssumptions axes goal ++ [("time", "parallel")]
    World := Survey.CentralisedTransformations.Instance
    Algo := Survey.CentralisedTransformations.Instance → ParPlan
    goal := fun alg w => parGoalOf P (alg w) w
    Solves := fun alg w => parGoalOf P (alg w) w
    team := fun w => w.start.ncard
    size := fun w => w.start.ncard
    edges := fun _ => 0
    degree := fun _ => 4
    agents := fun _ => 1
    colours := fun _ => 0
    bits := fun _ _ => 0
    time := fun alg w => parTime P (alg w) w
    timeBounded := fun alg w => ∃ m, ParTimeBound P (alg w) w m
    teamAt := fun _ w => w.start.ncard }

@[simp] theorem assembleParT_assumptions (axes : MatterAxes) (goal : MatterGoal) (P : Parts) :
    (assembleParT axes goal P).assumptions = axesToAssumptions axes goal ++ [("time", "parallel")] :=
  rfl

/-- In the parallel assembler `assembleParT`, the team at any algorithm and world equals the team of that world (both are the number of modules of the start shape); the proof is `rfl`. -/
theorem assembleParT_teamAt (axes : MatterAxes) (goal : MatterGoal) {P : Parts}
    (u : (assembleParT axes goal P).Algo) (w : (assembleParT axes goal P).World) :
    (assembleParT axes goal P).teamAt u w = (assembleParT axes goal P).team w := rfl

/-- **Sanity (task 178)**: in the parallel model the one-cell instance is solved with no step
(the target is reached up to placement). -/
theorem parGoalOf_oneCell (P : Parts) :
    parGoalOf P ⟨fun _ => {(0, 0)}, fun _ => ∅, fun _ x => x⟩
      Survey.CentralisedTransformations.oneCellInstance :=
  ⟨rfl, 0, Survey.CentralisedTransformations.placed_oneCell,
    fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-! ## The bridge: a sequential transformation is a parallel one -/

open Classical in
/-- The move a run of shapes makes at step `t`, if the step is a sequential move. -/
noncomputable def seqMove (Move : Set Cell → Cell → Cell → Prop) (c : ℕ → Set Cell) (t : ℕ) :
    Cell × Cell :=
  if h : ∃ q : Cell × Cell, Move (c t) q.1 q.2 ∧ c (t + 1) = insert q.2 (c t \ {q.1})
  then h.choose else ((0, 0), (0, 0))

/-- The parallel plan of a sequential plan: one module moves at each step. -/
noncomputable def ofSeq (Move : Set Cell → Cell → Cell → Prop) (plan : CentralPlan) : ParPlan where
  shapes := plan.shapes
  moved := fun t => {(seqMove Move plan.shapes t).1}
  dest := fun t x => if x = (seqMove Move plan.shapes t).1 then (seqMove Move plan.shapes t).2
    else x

/-- A sequential move whose result is connected is a valid parallel step with one module. -/
theorem validParallelStep_single {Move : Set Cell → Cell → Cell → Prop} (hsound : SoundMove Move)
    {S S' : Set Cell} {p p' : Cell} (hm : Move S p p') (hs : S' = insert p' (S \ {p}))
    (hc : ConnectedShape S') :
    ValidParallelStep Move S S' {p} (fun x => if x = p then p' else x) := by
  obtain ⟨hp, hp'⟩ := hsound _ _ _ hm
  have hne : p' ≠ p := fun h => hp' (h ▸ hp)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hc⟩
  · intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    simpa using hm
  · intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    simpa using hp'
  · intro q hq r hr _
    rw [Finset.mem_singleton] at hq hr
    rw [hq, hr]
  · intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    simpa using hne
  · rw [hs, Set.insert_eq]
    simp [Set.union_comm]
  · intro q hq r hr hqr
    rw [Finset.mem_singleton] at hq hr
    exact absurd (hq.trans hr.symm) hqr

/-- **Bridge**: a sequential transformation within `m` moves whose shapes stay connected gives a
parallel transformation within `m` parallel steps (one module per step). -/
theorem exists_parTimeBound_of_timeBound {P : Parts} (hsound : SoundMove P.mechanism.move)
    {plan : CentralPlan} {w : Survey.CentralisedTransformations.Instance} {m : ℕ}
    (h : TimeBound P plan w m) (hconn : ∀ t, ConnectedShape (plan.shapes t)) :
    ParTimeBound P (ofSeq P.mechanism.move plan) w m := by
  obtain ⟨h0, T, hTm, hT, hs⟩ := h
  refine ⟨h0, T, hTm, hT, fun t ht => ?_⟩
  have hex : ∃ q : Cell × Cell, P.mechanism.move (plan.shapes t) q.1 q.2 ∧
      plan.shapes (t + 1) = insert q.2 (plan.shapes t \ {q.1}) := by
    obtain ⟨p, p', hm, hst⟩ := hs t ht
    exact ⟨(p, p'), hm, hst⟩
  have hq : seqMove P.mechanism.move plan.shapes t = hex.choose := by
    simp only [seqMove, hex, ↓reduceDIte]
  obtain ⟨hm, hst⟩ := hex.choose_spec
  rw [← hq] at hm hst
  exact validParallelStep_single hsound hm hst (hconn (t + 1))

/-- The parallel time of the one-module-per-step plan is at most the sequential bound. -/
theorem parTime_le_of_timeBound {P : Parts} (hsound : SoundMove P.mechanism.move)
    {plan : CentralPlan} {w : Survey.CentralisedTransformations.Instance} {m : ℕ}
    (h : TimeBound P plan w m) (hconn : ∀ t, ConnectedShape (plan.shapes t)) :
    parTime P (ofSeq P.mechanism.move plan) w ≤ m :=
  parTime_le (exists_parTimeBound_of_timeBound hsound h hconn)

end MobilityMatters.Assemble.Matter.Centralised.Parallel
