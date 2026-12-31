module

public import MobilityMatters.Assemble.Plane.SeparationAsync
public import MobilityMatters.Formalization.Claims.Separation.Async

@[expose] public section

/-!
# Separation in ASYNC with one common axis: the model, and [Flocchini2025Separation] Theorem 2

Hub task 6839 (step-1 contract approved by the coordinator on 24 Dec 2026).  This file holds the
leaf model of the variant `separation/async`, its sanity theorems, the statement of Theorem 2 with
its epoch bound, and the implication from that statement to the survey row.  **Theorem 2 and the
survey row are not proved here**, and nothing in this file assumes them.

## Source

[Flocchini2025Separation] Theorem 2, p. 189 (page 7 of the PDF): "Given any configuration `P(t)`,
Algorithm SEPARATELINES reaches `C_term` satisfying `SepL` in at most `O(n(⌈h/δ⌉+⌈w/δ⌉))` epochs,
where `h` and `w` are the height and width of `SER(P(t))` respectively, and `δ` is the minimum
distance traveled by a robot on each activation."

| source | Lean name | status |
|---|---|---|
| the model, for a minimum move `δ` | `axesAt`, `modelAt` | DEFINED |
| the variant's model, `δ = 1` | `model_async` | DEFINED |
| the survey's assumptions of the variant | `model_async_assumptions` | PROVED |
| Theorem 2, p. 189, with its epoch bound | `Theorem2` | STATED ONLY |
| row `obligation_Flocchini2025Separation_async_1` | the claims file | STATED ONLY |
| `Theorem2` implies the row | `row_of_theorem2` | PROVED (the implication) |
| no two robots ever meet (ours, not in Theorem 2) | `CollisionFree` | STATED ONLY |
| the case `n = 1` | none | NOT STATED (excluded by the world) |
| [Seike2023Separation] | none | NOT STATED (audit #314: another model) |
| the survey's "impossible if some robot is uniquely coloured" | none | NOT STATED (audit #314) |
| sanity: an admitted instance and a solver on it | `model_async_idle_solves_rows` | PROVED |
| sanity: the same instance, with an admitted run | `model_async_idle_goal_rows` | PROVED |
| sanity: a failing program | `model_async_idle_fails_mixed` | PROVED |
| F1: rows of one colour each, yet not separated | `term_rows_monochrome`, `term_not_separated` | PROVED |
| F1: a program that stops there does not solve the instance | `idle_fails_term` | PROVED |
| F2: the special signal is an ordinary signal | `special_signal_collision` | PROVED |

## The model

`modelAt δ` is the engine `colouredAsyncModel` (`Assemble/Plane/SeparationAsync.lean`) with the goal
`asyncGoal` (`GoalAsync`: from some time on nobody moves, and the colour classes lie on distinct
parallel lines).

* Robots: points, anonymous, deterministic, under a fair ASYNC scheduler (p. 184).  A robot sees the
  position and the colour of all the *other* robots (p. 185) and not its own colour, which is the axis
  `memory = .fcom`; the survey does not record it (`unrecorded`).  The frames share one axis, moves are
  non-rigid with minimum `δ`, visibility is unlimited and robots are transparent (p. 185).  The unit
  of length may change at every *Look*, so a program cannot use `δ`.
* Program: one for all numbers of robots and of colours, without memory between cycles.
* World: distinct starting positions, and every colour present is on at least two robots (p. 184).
  These are the start conditions of the source, and they are part of `ColouredWorld.WellFormed`.
  They exclude `n = 1`, which the paper treats as trivial.
* Size, team: the number of robots.  Colours: `0`, counting light colours, which the robots do not
  have; the given colours are input.  Agents and memory: not recorded by the survey, `0` in the engine.
* Time: epochs.  An epoch of the engine contains a *Look* and a later completion of every robot; the
  paper's epoch (p. 184) asks for one finished cycle of every robot.  One engine epoch is at most two of
  the paper's, so only the constant of the bound changes.
* The row records the time as finite only.  The source's bound is in `Theorem2`, for every `δ > 0`
  and for the same program; `model_async` takes `δ = 1`, a choice of the unit of length.

## Collisions

Theorem 2 as printed does not mention collisions, and neither does the goal `GoalAsync`.
`CollisionFree` is our own additional statement; it is not claimed for any program here.

## Findings on the printed algorithm

They concern the algorithm SEPARATELINES as written.  They do not refute Theorem 2 as an existence
statement.

* **F1** (p. 187, proved here).  The paper says that `C_term` (all robots on the grid, each row of one
  colour) clearly satisfies `SepL`.  It does not: one colour may occupy two rows.
* **F2** (p. 188, the angle identity is proved here).  With two colours and an odd number of robots, the
  special signal `π/2 - τ`, `τ = π/(n κ)`, is also the ordinary signal of row `(n-1)/2` and colour `2`.
* **F3** (p. 188, checked by hand, not in Lean).  The rule that breaks an invalid grid fixes neither
  the robot that moves nor the direction.  If all robots move alike, the grid is only translated.
* **F4** (a gap in the proof, not an error; no counterexample is known).  Lemmas 1 to 7 treat every
  *Look* as if it saw a configuration in which nobody is moving.

## Plan for the proof (follow-up tasks)

The result to prove is "Theorem 2, for SEPARATELINES with corrections D1 to D4", not the algorithm as
printed.  D1 (terminal test): each row has one colour *and* each colour has one row.  D2 (special
signal): the special angle differs from every ordinary one.  D3 (breaking an invalid grid): a fixed
rule for who moves and where.  D4 (order of the cases): a fixed priority that covers views of moving
robots.  D1 and D2 are approved; the exact rules of D3 and D4 are to be simulated and approved first.
-/

namespace MobilityMatters.Survey.Separation.AsyncModel

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Schedule

noncomputable section

/-- The axes of [Flocchini2025Separation], pp. 184-185, for the minimum move `δ`. -/
def axesAt (δ : ℝ) : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .fcom
  frames := .oneAxis
  movement := .nonRigid δ
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["memory"]

/-- The axes at `δ = 1`. -/
abbrev axes_async : PlaneAxes := axesAt 1

/-- The unit of length of a robot's frame may change at every *Look*. -/
theorem axesAt_unit (δ : ℝ) : (axesAt δ).unit = .variable := rfl

/-- The model of the variant for the minimum move `δ`. -/
def modelAt (δ : ℝ) : Model :=
  colouredAsyncModel (axesAt δ) asyncGoal ⟨rfl, rfl, rfl, by simp [axesAt], rfl⟩

/-- **The leaf model of `separation/async`**, at `δ = 1`. -/
def model_async : Model := modelAt 1

/-- The model has the assumptions that the survey records. -/
theorem model_async_assumptions : model_async.assumptions = Claims.separation.assumptions_async := by
  decide

/-! ## Sanity: a solved instance and a failing program -/

/-- Colours `0, 0, 1, 1`. -/
def asyncColours : Fin 4 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩

/-- Colours `0, 1, 0, 1`. -/
def mixedColours : Fin 4 → Fin 2 := fun i => ⟨i.val % 2, by omega⟩

/-- Abscissae `0, 1, 0, 1`. -/
def rowsX (i : Fin 4) : ℝ := ((i.val % 2 : ℕ) : ℝ)

/-- Ordinates `0, 0, 1, 1`. -/
def rowsY (i : Fin 4) : ℝ := ((i.val / 2 : ℕ) : ℝ)

/-- Abscissae `0, 1, 2, 3`. -/
def lineX4 (i : Fin 4) : ℝ := (i.val : ℝ)

/-- Two robots of each colour, each colour on its own row. -/
def rowsWorld : ColouredWorld := ⟨4, 2, asyncColours, fun i => !₂[rowsX i, rowsY i]⟩

/-- Four robots on one row with alternating colours. -/
def mixedWorld : ColouredWorld := ⟨4, 2, mixedColours, fun i => !₂[lineX4 i, 0]⟩

theorem rowsWorld_wellFormed : rowsWorld.WellFormed := by
  refine ⟨by decide, ?_, by decide⟩
  intro i j h
  change (!₂[rowsX i, rowsY i] : P) = !₂[rowsX j, rowsY j] at h
  have h0 := congrArg (fun p : P => p 0) h
  have h1 := congrArg (fun p : P => p 1) h
  simp only [rowsX, rowsY] at h0 h1
  simp at h0 h1
  exact Fin.ext (by omega)

theorem mixedWorld_wellFormed : mixedWorld.WellFormed := by
  refine ⟨by decide, ?_, by decide⟩
  intro i j h
  change (!₂[lineX4 i, 0] : P) = !₂[lineX4 j, 0] at h
  have h0 := congrArg (fun p : P => p 0) h
  simp only [lineX4] at h0
  simp at h0
  exact Fin.ext h0

/-- The two rows are separated by horizontal lines. -/
theorem separatedAt_rows :
    SeparatedAt asyncColours (ParallelLines ![0, 1]) rowsWorld.start := by
  refine ⟨0, fun j => Line ![0, 1] (j.val : ℝ), fun j => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j j' hne
    apply parallelLines_disjoint
    intro h
    exact hne (Fin.ext (by exact_mod_cast h))
  · intro i
    show (!₂[rowsX i, rowsY i] : P) ∈ Line ![0, 1] ((asyncColours i).val : ℝ)
    simp [Line, rowsX, rowsY, asyncColours]

/-- Alternating colours on one row are not separated by parallel lines of any direction. -/
theorem not_separatedAt_mixed (a : Fin 2 → ℝ) :
    ¬ SeparatedAt mixedColours (ParallelLines a) mixedWorld.start := by
  intro h
  obtain ⟨T, R, hR, hdis, hmem⟩ := h
  obtain ⟨b0, hb0⟩ := hR 0
  obtain ⟨b1, hb1⟩ := hR 1
  have m0 : (!₂[lineX4 ⟨0, by norm_num⟩, 0] : P) ∈ R 0 := hmem ⟨0, by norm_num⟩
  have m1 : (!₂[lineX4 ⟨1, by norm_num⟩, 0] : P) ∈ R 1 := hmem ⟨1, by norm_num⟩
  have m2 : (!₂[lineX4 ⟨2, by norm_num⟩, 0] : P) ∈ R 0 := by
    have h2 := hmem ⟨2, by norm_num⟩
    have hc : mixedColours ⟨2, by norm_num⟩ = 0 := by decide
    rw [hc] at h2
    exact h2
  rw [hb0] at m0 m2
  rw [hb1] at m1
  simp [Line, lineX4] at m0 m1 m2
  have hin1 : (!₂[0, 0] : P) ∈ R 1 := by
    rw [hb1]; simp [Line]; linarith
  have hin0 : (!₂[0, 0] : P) ∈ R 0 := by
    rw [hb0]; simp [Line]; linarith
  exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 2) ≠ 1)) hin0 hin1

/-- The schedule that activates all four robots in every round. -/
def constSched4 : RoundSchedule (Fin 4) := fun _ => Set.univ

theorem constSched4_fair : constSched4.Fair := fun _ t => ⟨t, le_rfl, trivial⟩

theorem rows_admitted (j0 : Fin 2) :
    EAdmitted axes_async rowsWorld (idleERun axes_async rowsWorld j0 constSched4 (compassAdv 4)) :=
  idleERun_admitted _ _ _ (by decide) _ constSched4_fair _ (compassAdv_ok _ _)

theorem mixed_admitted (j0 : Fin 2) :
    EAdmitted axes_async mixedWorld (idleERun axes_async mixedWorld j0 constSched4 (compassAdv 4)) :=
  idleERun_admitted _ _ _ (by decide) _ constSched4_fair _ (compassAdv_ok _ _)

/-- The solved instance, as a world of the model. -/
def rowsW : model_async.World := ⟨rowsWorld, rowsWorld_wellFormed⟩

/-- The unsolved instance, as a world of the model. -/
def mixedW : model_async.World := ⟨mixedWorld, mixedWorld_wellFormed⟩

/-- **A solver**: the program that never moves solves the instance with separated rows. -/
theorem model_async_idle_solves_rows :
    model_async.Solves (idleProgram _) rowsW := by
  intro r hr
  show GoalAsync asyncColours r.posAt
  rw [idle_erun_pos _ _ _ r hr.1]
  exact ⟨![0, 1], fun h => by simpa using congrFun h 1, 0, fun _ _ => rfl, separatedAt_rows⟩

/-- The same instance has an admitted run, and it meets the goal. -/
theorem model_async_idle_goal_rows :
    model_async.goal (idleProgram _) rowsW :=
  ⟨idleERun _ _ _ constSched4 (compassAdv 4), rows_admitted _,
    model_async_idle_solves_rows _ (rows_admitted _)⟩

/-- **A failing program**: the program that never moves fails on alternating colours. -/
theorem model_async_idle_fails_mixed :
    ¬ model_async.Solves (idleProgram _) mixedW := by
  intro h
  have hg : GoalAsync mixedColours (idleERun axes_async mixedWorld (mixedColours 0)
      constSched4 (compassAdv 4)).posAt := h _ (mixed_admitted _)
  obtain ⟨a, -, T, -, hs⟩ := hg
  rw [idle_erun_pos _ _ _ _ (mixed_admitted _).1] at hs
  exact not_separatedAt_mixed a hs

/-! ## Theorem 2: the statement, and the row it implies -/

/-- The height `h` of the smallest enclosing rectangle of the start. -/
def height (w : ColouredWorld) : ℝ := (⨆ i, w.start i 1) - ⨅ i, w.start i 1

/-- The width `w` of the smallest enclosing rectangle of the start. -/
def width (w : ColouredWorld) : ℝ := (⨆ i, w.start i 0) - ⨅ i, w.start i 0

/-- **[Flocchini2025Separation], Theorem 2, p. 189, STATED ONLY**: one program and one constant `C`
such that, for every `δ > 0` and every admitted world, the program solves the world and is in the goal
after `C n (⌈h/δ⌉ + ⌈w/δ⌉)` epochs. -/
def Theorem2 : Prop :=
  ∃ (π : ColouredProgram PlaneMultiplicity.none.level) (C : ℕ), ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
    (modelAt δ).Solves π w ∧
    ETimeBound (axesAt δ) asyncGoal π w.1 w.junk
      (C * w.1.n * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊))

/-- No two robots are ever at one point, at any event time, also during moves.  STATED ONLY; this is
our own additional statement, Theorem 2 as printed does not mention collisions. -/
def CollisionFree (π : ColouredProgram PlaneMultiplicity.none.level) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) π w.1 w.junk),
    EAdmitted (axesAt δ) w.1 r → ∀ t, Function.Injective (r.posAt t)

/-- Theorem 2 implies the survey row.  Only the implication is proved. -/
theorem row_of_theorem2 (h : Theorem2) :
    Claims.separation.obligation_Flocchini2025Separation_async_1
      model_async model_async_assumptions := by
  obtain ⟨π, C, h⟩ := h
  exact ⟨π, trivial, fun _ => le_rfl, trivial, trivial, ⟨rowsW, trivial⟩,
    fun w _ => (h 1 one_pos w).1⟩

/-! ## F1: the printed terminal class is not separated

Six robots, `x = 0, …, 5`, on the rows `0, -1, -2` with two robots each; the first and the last
row have the same colour. -/

/-- Colours `0, 0, 1, 1, 0, 0`. -/
def termColours : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 0]

/-- The row of each robot, counted downwards. -/
def termRow : Fin 6 → ℕ := ![0, 0, 1, 1, 2, 2]

/-- The six robots of F1. -/
def termWorld : ColouredWorld :=
  ⟨6, 2, termColours, fun i => !₂[(i.val : ℝ), -(termRow i : ℝ)]⟩

/-- The six robots are an admitted world. -/
theorem termWorld_wellFormed : termWorld.WellFormed := by
  refine ⟨by decide, ?_, by decide⟩
  intro i j h
  change (!₂[(i.val : ℝ), -(termRow i : ℝ)] : P) = !₂[(j.val : ℝ), -(termRow j : ℝ)] at h
  have h0 := congrArg (fun p : P => p 0) h
  simp at h0
  exact Fin.ext h0

/-- Robots on one row have one colour, as `C_term` (p. 187) asks. -/
theorem term_rows_monochrome :
    ∀ i j, termWorld.start i 1 = termWorld.start j 1 → termWorld.col i = termWorld.col j := by
  intro i j h
  change (!₂[(i.val : ℝ), -(termRow i : ℝ)] : P) 1 = (!₂[(j.val : ℝ), -(termRow j : ℝ)] : P) 1 at h
  have h' : termRow i = termRow j := by simpa using h
  change termColours i = termColours j
  have key : ∀ i j : Fin 6, termRow i = termRow j → termColours i = termColours j := by decide
  exact key i j h'

/-- **F1**: no family of parallel lines separates the colours. -/
theorem term_not_separated (a : Fin 2 → ℝ) (ha : a ≠ 0) :
    ¬ SeparatedAt termColours (ParallelLines a) termWorld.start := by
  rintro ⟨T, R, hR, hdis, hmem⟩
  obtain ⟨b, hb⟩ := hR 0
  have m0 : (!₂[(0 : ℝ), 0] : P) ∈ R 0 := by
    simpa [termWorld, termColours, termRow] using hmem (0 : Fin 6)
  have m1 : (!₂[(1 : ℝ), 0] : P) ∈ R 0 := by
    simpa [termWorld, termColours, termRow] using hmem (1 : Fin 6)
  have m4 : (!₂[(4 : ℝ), -2] : P) ∈ R 0 := by
    simpa [termWorld, termColours, termRow] using hmem (4 : Fin 6)
  rw [hb] at m0 m1 m4
  simp [Line] at m0 m1 m4
  apply ha
  funext i
  fin_cases i
  · show a 0 = 0
    linarith
  · show a 1 = 0
    linarith

/-- **F1**: a program that never moves in this instance of the printed `C_term` does not solve it. -/
theorem idle_fails_term :
    ¬ model_async.Solves (idleProgram _) ⟨termWorld, termWorld_wellFormed⟩ := by
  intro h
  obtain ⟨r, hr⟩ := colouredAsyncModel_admitted axes_async (idleProgram _)
    ⟨termWorld, termWorld_wellFormed⟩
  obtain ⟨a, ha, T, -, hs⟩ := h r hr
  rw [idle_erun_pos _ _ _ r hr.1] at hs
  exact term_not_separated a ha hs

/-! ## F2: the special signal is an ordinary signal -/

/-- **F2** (p. 188).  For `κ = 2` colours and `n = 2 m + 1` robots, the ordinary signal angle
`((i-1) κ + k) π/(n κ)` of row `i = m` and colour `k = 2` equals the special angle
`π/2 - π/(n κ)`. -/
theorem special_signal_collision (m : ℕ) (hm : 1 ≤ m) :
    ((((m - 1) * 2 + 2 : ℕ) : ℝ)) * (Real.pi / (((2 * m + 1) * 2 : ℕ) : ℝ))
      = Real.pi / 2 - Real.pi / (((2 * m + 1) * 2 : ℕ) : ℝ) := by
  have e : (m - 1) * 2 + 2 = 2 * m := by omega
  rw [e]
  have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end

end MobilityMatters.Survey.Separation.AsyncModel
