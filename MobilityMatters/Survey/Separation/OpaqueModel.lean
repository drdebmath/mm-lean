module

public import MobilityMatters.Assemble.Plane.Separation
public import MobilityMatters.Formalization.Claims.Separation.VOpaque

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the model, and [Pyati2026Separation] Theorem 1

Hub task #6840 (step-1 contract approved by the coordinator on 24 Dec 2026).  This file holds the
leaf model of the variant `separation/v-opaque` over the coloured plane assembler
(`Assemble/Plane/Separation.lean`, #833), its sanity theorems, the statement of Theorem 1 with its
`C * n` epoch bound, and the equivalence of that statement with the survey's row.  **Neither
Theorem 1 nor the row is proved here.**

## Source

[Pyati2026Separation], read in the arXiv version 2510.22434 (the journal version was not read).
Theorem 1, p. 23: "From an arbitrary initial configuration, a collection of n unconscious opaque
robots reaches a separated configuration of concentric semicircles by following
Con-SemCirc-Separation in O(n) epochs without collision."

| source | Lean name | status |
|---|---|---|
| the variant's model (pp. 3-4) | `axes_v_opaque`, `model_v_opaque` | DEFINED |
| the survey's assumptions of the variant | `model_v_opaque_assumptions` | PROVED |
| Theorem 1, p. 23, with one constant `C` and `C * n` epochs | `Theorem1` | STATED ONLY |
| row `obligation_Pyati2026Separation_v_opaque_0` | the claims file | STATED ONLY |
| the row is equivalent to `Theorem1` | `row_iff_theorem1` | PROVED (the equivalence only) |
| an epoch bound implies the goal | `solves_of_timeBound` | PROVED |
| Theorem 1, "without collision" | none | NOT FORMALISED |
| Lemmas 1 to 6 (pp. 8 to 23) | none | NOT STATED |
| sanity: every program has an admitted run on every instance | `syncRun_admitted` | PROVED |
| sanity: an admitted instance and a solver on it | `arcsW`, `model_v_opaque_idle_solves_arcs` | PROVED |
| sanity: a failing program | `model_v_opaque_idle_fails_line` | PROVED |
| gap G1: three robots in a horizontal row are admitted and not separated | `rowW`, `not_semicirclesAt_row` | PROVED |
| gap G1: a program that leaves them there fails | `model_v_opaque_idle_fails_row` | PROVED |
| repair G1: no two robots of a horizontal row choose one target | `rowLift_injective` | PROVED |

## The model

* **Robots** (p. 3): points, anonymous, silent, oblivious, starting at distinct positions; "if a
  robot `r_j` lies on the line segment connecting two other robots, it blocks the mutual view of
  the other two robots".
  Every present colour is on at least two robots.  A robot sees the colours of the others and not
  its own.  It does not know `n`: one program serves all `n` and all palettes `Fin m`.
* **Frames** (p. 3): the robots agree on the direction of the `y`-axis and "may disagree on the
  orientation of the x-axis".  The frames may change at every round, which only helps the adversary.
* **Rigid moves** (p. 4): "The movement is rigid, where a robot never stops before it reaches its
  destination."  **Declared deviation:** the survey's list for this variant does not record the
  movement, so the axes carry `movement` in `unrecorded`; the default of the family is non-rigid.
* **Memory.**  `memory` is in `unrecorded` too: the engine carries the input colours as lights seen
  by the others only (`.fcom`).  The program writes no light and cannot read its own colour.
* **Scheduler** (p. 4): fair SSYNC.
* **Goal** (Definition 1, p. 4): `GoalOpaque`, from some round on the robots do not move and stand on
  `k` concentric semicircles of radii `rad, 2 rad, ..., k rad`, one per present colour.
  **Collision-freedom is not part of the goal**, although Theorem 1 claims it: NOT FORMALISED.
* **Measures.**  `size = team = teamAt = n`.  `time` is the least number of epochs after which every
  admitted run is stationary and separated (p. 4: "Time is measured in terms of epochs"); its junk
  value `0` for "no such number" is excluded by `timeBounded`.  `colours = 0`: the robots have no
  lights, and the input colours are not counted (#314).  `bits = 0`: the robots are oblivious.

## Gaps in the algorithm as printed, and the repairs a proof will use

These concern Con-SemCirc-Separation as written; Theorem 1 is not refuted.  A later proof of the
row is to be recorded as "PROVED for a repaired Con-SemCirc-Separation, repairs G1 to G6".  Except
for the row facts listed in the table, they were found by reading and are not formalised.

* **G1** (Case B, pp. 7-8).  An inner robot of the bottom line moves up by `v`, the least vertical
  distance to a robot above it.  If all `n ≥ 3` robots are on one horizontal line there is none.
  *Repair:* it then moves vertically up by `h`, the least horizontal distance to another visible
  robot.  Targets of different robots have different abscissas (`rowLift_injective`).
* **G2** (p. 5, "At any time t, there are exactly two diameter robots").  False if all robots are on
  one vertical line: one lowest robot, and both its half-planes are empty.  *Repair:* it takes the
  half-plane on its local `+x` side.
* **G3** (Leader Repositioning, Case 2, p. 14).  If the two leaders are the only robots of a colour
  `c_j`, `j < k`, no robot of that colour is left in a sector to signal to them.  *Repair:* a leader
  that sees exactly one robot of colour `c_j` concludes that it has the colour `c_j`, as the paper
  does for `c_k` on p. 13.  This needs all robots visible, so it is for the stages where that has been
  proved.
* **G4** (pp. 9, 10, 13).  Choices "at random", while the algorithm is deterministic (p. 4).
  *Repair:* the local `+x` side, or a fixed order.
* **G5** (Case B, p. 8).  `h` is taken over the robots "above it", while the reason given is about
  the robots on the same horizontal line.  *Repair:* `h` is taken over all visible robots.
* **G6** (p. 11, "n > 3").  The later stages are not described for `n = 2, 3`, where `k = 1`.
  *Repair:* with one colour, stop when all robots are on one semicircle.

**Open step of the proof** (not an error): p. 22 says that during the last stage all robots see both
diameter robots; the argument given there covers only the opposite one.
-/

namespace MobilityMatters.Survey.Separation.OpaqueModel

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Schedule

/-- The axes of the variant: point robots, fair SSYNC, one agreed axis, rigid moves (p. 4), opaque
robots with unlimited range, no faults.  `movement` and `memory` are declared as unrecorded. -/
def axes_v_opaque : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fcom
  frames := .oneAxis
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["memory", "movement"]

/-- **The model of the variant `separation/v-opaque`.** -/
noncomputable def model_v_opaque : Model :=
  colouredModel axes_v_opaque opaqueGoal

/-- The team of a run is the number of robots of the instance. -/
theorem model_v_opaque_teamAt (u : model_v_opaque.Algo) (w : model_v_opaque.World) :
    model_v_opaque.teamAt u w = model_v_opaque.team w := rfl

/-- The assumptions of the model are the ones the survey records. -/
theorem model_v_opaque_assumptions : model_v_opaque.assumptions = Claims.separation.assumptions_v_opaque := by decide

/-! ## Sanity -/

/-- Abscissas `1, -1, 2, -2`: two robots at distance `1` from the origin, two at distance `2`. -/
def arcsX : Fin 4 → ℝ := ![1, -1, 2, -2]
/-- Abscissas `-1, 1, -2, 3`: the two colour pairs have different midpoints. -/
def lineX : Fin 4 → ℝ := ![-1, 1, -2, 3]
/-- Two colours, each on two robots. -/
def pairColours : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1

/-- Two pairs at the ends of two concentric diameters. -/
def arcsWorld : ColouredWorld := ⟨4, 2, pairColours, fun i => !₂[arcsX i, 0]⟩
/-- Two pairs on a line with different midpoints. -/
def lineWorld : ColouredWorld := ⟨4, 2, pairColours, fun i => !₂[lineX i, 0]⟩

/-- Points of the `x`-axis with distinct abscissas are distinct. -/
theorem injective_of_x {x : Fin 4 → ℝ} (hx : Function.Injective x) :
    Function.Injective (fun i => (!₂[x i, 0] : P)) := by
  intro i j h
  have := congrArg (fun p : P => p 0) h
  simp at this
  exact hx this

/-- Every robot shares its colour with another one. -/
theorem pairColours_twice : ∀ i, ∃ j, j ≠ i ∧ pairColours j = pairColours i := by
  decide

/-- The abscissas `arcsX` are distinct. -/
theorem arcsX_injective : Function.Injective arcsX := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [arcsX] at h)

/-- The abscissas `lineX` are distinct. -/
theorem lineX_injective : Function.Injective lineX := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [lineX] at h)

/-- `arcsWorld` is an admitted instance. -/
theorem arcsWorld_wellFormed : arcsWorld.WellFormed :=
  ⟨by decide, injective_of_x arcsX_injective, pairColours_twice⟩

/-- `lineWorld` is an admitted instance. -/
theorem lineWorld_wellFormed : lineWorld.WellFormed :=
  ⟨by decide, injective_of_x lineX_injective, pairColours_twice⟩

/-- The distance of a point of the `x`-axis to the origin. -/
theorem dist_axis_origin (a : ℝ) : dist (!₂[a, 0] : P) (!₂[0, 0] : P) = |a| := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- The squared distance of a point of the `x`-axis to any point. -/
theorem dist_axis_sq (a : ℝ) (o : P) :
    dist (!₂[a, 0] : P) o ^ 2 = (a - o 0) ^ 2 + (o 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- `j ↦ j + 1` numbers the two colours of `pairColours`. -/
theorem pairIndex : IsColourIndex pairColours (fun j => j.val + 1) := by
  refine ⟨?_, by decide⟩
  intro a _ b _ h
  have h' : a.val + 1 = b.val + 1 := h
  exact Fin.ext (by omega)

/-- `arcsWorld` starts in a separated configuration. -/
theorem semicirclesAt_arcs : SemicirclesAt pairColours arcsWorld.start := by
  refine ⟨!₂[0, 0], 1, false, fun j => j.val + 1, one_pos, pairIndex, ?_⟩
  intro i
  show (!₂[arcsX i, 0] : P) ∈ HalfCircle _ false _
  refine ⟨?_, by simp⟩
  rw [dist_axis_origin]
  fin_cases i <;> norm_num [arcsX, pairColours]

/-- `lineWorld` does not start in a separated configuration: a centre would be equidistant from
both pairs. -/
theorem not_semicirclesAt_line : ¬ SemicirclesAt pairColours lineWorld.start := by
  rintro ⟨o, rad, up, idx, -, -, hmem⟩
  have h : ∀ i : Fin 4, dist (!₂[lineX i, 0] : P) o = (idx (pairColours i) : ℝ) * rad :=
    fun i => (hmem i).1
  have d01 : dist (!₂[lineX 0, 0] : P) o = dist (!₂[lineX 1, 0] : P) o := by
    rw [h 0, h 1]; rfl
  have d23 : dist (!₂[lineX 2, 0] : P) o = dist (!₂[lineX 3, 0] : P) o := by
    rw [h 2, h 3]; rfl
  have s01 := congrArg (· ^ 2) d01
  have s23 := congrArg (· ^ 2) d23
  simp only [dist_axis_sq] at s01 s23
  norm_num [lineX] at s01 s23
  nlinarith

/-- The fully synchronous schedule on four robots. -/
def constSched : RoundSchedule (Fin 4) := fun _ => Set.univ

/-- The adversary that gives every robot the global frame. -/
def compassAdv : ℕ → PlaneAdv 4 := fun _ => ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The fully synchronous schedule is a fair SSYNC schedule. -/
theorem constSched_ssync : Schedule.IsSSync constSched :=
  ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩

/-- The global frame is a one-axis frame. -/
theorem compassAdv_oneAxis (t : ℕ) :
    FramesOk (framesValue axes_v_opaque.frames) (compassAdv t) := by
  intro i
  show (compassFrame).similarity ∈ Common.Plane.oneAxisFrames
  rw [mem_oneAxisFrames_similarity]
  simp [compassFrame]

/-- The idle run on `arcsWorld` is admitted. -/
theorem arcs_admitted (j0 : Fin 2) :
    Admitted axes_v_opaque arcsWorld
      (idleExec axes_v_opaque arcsWorld j0 constSched compassAdv) :=
  ⟨rfl, constSched_ssync, compassAdv_oneAxis⟩

/-- The idle run on `lineWorld` is admitted. -/
theorem line_admitted (j0 : Fin 2) :
    Admitted axes_v_opaque lineWorld
      (idleExec axes_v_opaque lineWorld j0 constSched compassAdv) :=
  ⟨rfl, constSched_ssync, compassAdv_oneAxis⟩

/-- `arcsWorld` as an instance of the model. -/
def arcsW : model_v_opaque.World := ⟨arcsWorld, arcsWorld_wellFormed⟩
/-- `lineWorld` as an instance of the model. -/
def lineW : model_v_opaque.World := ⟨lineWorld, lineWorld_wellFormed⟩

/-- **A solver on an admitted instance**: the idle program solves `arcsW`. -/
theorem model_v_opaque_idle_solves_arcs :
    model_v_opaque.Solves (idleProgram _) arcsW := by
  intro e he
  show GoalOpaque pairColours e.pos
  rw [idle_pos _ _ _ e he.1]
  exact ⟨0, fun _ _ => rfl, semicirclesAt_arcs⟩

/-- The idle program has an admitted run on `arcsW` that meets the goal. -/
theorem model_v_opaque_idle_goal_arcs :
    model_v_opaque.goal (idleProgram _) arcsW :=
  ⟨idleExec _ _ _ constSched compassAdv, arcs_admitted _,
    model_v_opaque_idle_solves_arcs _ (arcs_admitted _)⟩

/-- **A failing program**: the idle program does not solve `lineW`. -/
theorem model_v_opaque_idle_fails_line :
    ¬ model_v_opaque.Solves (idleProgram _) lineW := by
  intro h
  have hg : GoalOpaque pairColours (idleExec axes_v_opaque lineWorld (pairColours 0)
      constSched compassAdv).pos := h _ (line_admitted _)
  obtain ⟨T, -, hs⟩ := hg
  exact not_semicirclesAt_line hs

/-! ## Every program has an admitted run -/

/-- The fully synchronous run of a program, with the global frame for every robot. -/
noncomputable def syncRun (π : ColouredProgram axes_v_opaque.multiplicity.level) (w : ColouredWorld)
    (j0 : Fin w.m) : SepRun axes_v_opaque π w j0 where
  conf t := Nat.rec (startConf axes_v_opaque w)
    (fun _ c => Common.step (colouredSystem axes_v_opaque w.n w.m) (progAlg axes_v_opaque π w.n w.m j0)
      Set.univ (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv w.n) c) t
  sched _ := Set.univ
  adv _ := (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv w.n)
  step_eq _ := rfl

/-- **Every program has an admitted run on every instance**, so `Solves` is never vacuous. -/
theorem syncRun_admitted (π : ColouredProgram axes_v_opaque.multiplicity.level)
    (w : ColouredWorld) (hn : 0 < w.n) (j0 : Fin w.m) :
    Admitted axes_v_opaque w (syncRun π w j0) := by
  refine ⟨rfl, ⟨fun _ => ⟨⟨0, hn⟩, Set.mem_univ _⟩, fun i t => ⟨t, le_rfl, Set.mem_univ i⟩⟩, ?_⟩
  intro t i
  show (compassFrame).similarity ∈ Common.Plane.oneAxisFrames
  rw [mem_oneAxisFrames_similarity]
  simp [compassFrame]

/-! ## Theorem 1 as a statement -/

/-- **[Pyati2026Separation], Theorem 1 (p. 23)**, STATED ONLY and assumed nowhere: one program and
one constant `C` such that on every instance, in every admitted run, the robots are stationary in a
separated configuration (Definition 1, p. 4) once `C * n` epochs have passed.  The words "without
collision" are NOT FORMALISED. -/
def Theorem1 : Prop :=
  ∃ (π : model_v_opaque.Algo) (C : ℕ), ∀ w : model_v_opaque.World,
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk (C * w.1.n)

/-- **An epoch bound implies the goal**: a fair schedule completes any number of epochs. -/
theorem solves_of_timeBound {π : model_v_opaque.Algo} {w : model_v_opaque.World} {b : ℕ}
    (h : TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b) : model_v_opaque.Solves π w := by
  intro e he
  have hs : Schedule.IsSSync e.sched := he.2.1
  obtain ⟨T, hT⟩ := exists_epochsBetween hs.2 b 0
  exact ⟨T, h e he T hT⟩

/-- A larger number of epochs is a bound too. -/
theorem timeBound_mono {π : model_v_opaque.Algo} {w : model_v_opaque.World} {b b' : ℕ}
    (hb : b ≤ b') (h : TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b) :
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b' :=
  fun e he T hT => h e he T (hT.mono hb)

/-- The measure `time` is at most every epoch bound. -/
theorem time_le_of_timeBound {π : model_v_opaque.Algo} {w : model_v_opaque.World} {b : ℕ}
    (h : TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b) : model_v_opaque.time π w ≤ b := by
  classical
  have hex : ∃ b, TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b := ⟨b, h⟩
  simp only [model_v_opaque, colouredModel]
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

/-- If a bound exists, the measure `time` is one. -/
theorem timeBound_time {π : model_v_opaque.Algo} {w : model_v_opaque.World}
    (hex : ∃ b, TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b) :
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk (model_v_opaque.time π w) := by
  classical
  simp only [model_v_opaque, colouredModel]
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- **The survey's row is equivalent to `Theorem1`** (the equivalence only; both are STATED
ONLY).  The additive constant of the row's `O` is absorbed because `n ≥ 1`. -/
theorem row_iff_theorem1 :
    Claims.separation.obligation_Pyati2026Separation_v_opaque_0
      model_v_opaque model_v_opaque_assumptions ↔ Theorem1 := by
  constructor
  · rintro ⟨π, C, -, -, -, ⟨⟨D, hD⟩, hb⟩, -⟩
    refine ⟨π, 2 * D, fun w => ?_⟩
    have hw : Covers model_v_opaque .finite C π w := ⟨trivial, trivial⟩
    have h1 : model_v_opaque.time π w ≤ D * w.1.n + D := hD w hw
    have hn : 0 < w.1.n := w.2.1
    refine timeBound_mono ?_ (timeBound_time (hb w hw))
    nlinarith [Nat.mul_le_mul_left D hn]
  · rintro ⟨π, C, h⟩
    refine ⟨π, 0, ⟨arcsW, trivial, trivial⟩, fun _ _ => le_rfl, trivial,
      ⟨⟨C, fun w _ => ?_⟩, fun w _ => ⟨_, h w⟩⟩, fun w _ => solves_of_timeBound (h w)⟩
    exact (time_le_of_timeBound (h w)).trans (Nat.le_add_right _ _)

/-! ## Three collinear robots of one colour (the horizontal start of gap G1) -/

/-- Abscissas `-1, 0, 1`. -/
def rowX : Fin 3 → ℝ := ![-1, 0, 1]
/-- One colour on three robots. -/
def oneColour : Fin 3 → Fin 1 := fun _ => 0
/-- Three robots of one colour on a horizontal line. -/
def rowWorld : ColouredWorld := ⟨3, 1, oneColour, fun i => !₂[rowX i, 0]⟩

/-- The horizontal row is an admitted instance. -/
theorem rowWorld_wellFormed : rowWorld.WellFormed := by
  refine ⟨by decide, ?_, by decide⟩
  intro i j h
  have h' := congrArg (fun p : P => p 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h'; simp [rowWorld, rowX] <;> norm_num)

/-- Three robots on a line are not on one semicircle. -/
theorem not_semicirclesAt_row : ¬ SemicirclesAt oneColour rowWorld.start := by
  rintro ⟨o, rad, up, idx, -, -, hmem⟩
  have h : ∀ i : Fin 3, dist (!₂[rowX i, 0] : P) o = (idx 0 : ℝ) * rad := fun i => (hmem i).1
  have s01 := congrArg (· ^ 2) ((h 0).trans (h 1).symm)
  have s12 := congrArg (· ^ 2) ((h 1).trans (h 2).symm)
  simp only [dist_axis_sq] at s01 s12
  norm_num [rowX] at s01 s12
  nlinarith

/-- The horizontal row as an instance of the model. -/
def rowW : model_v_opaque.World := ⟨rowWorld, rowWorld_wellFormed⟩

/-- **Gap G1**: a program that leaves the horizontal row where it is does not solve it. -/
theorem model_v_opaque_idle_fails_row : ¬ model_v_opaque.Solves (idleProgram _) rowW := by
  intro h
  have ha := syncRun_admitted (idleProgram _) rowWorld rowWorld_wellFormed.1 rowW.junk
  have hg : GoalOpaque oneColour
      (syncRun (idleProgram _) rowWorld rowW.junk).pos := h _ ha
  rw [idle_pos _ _ _ _ ha.1] at hg
  obtain ⟨T, -, hs⟩ := hg
  exact not_semicirclesAt_row hs

/-- **Repair G1, the targets**: robot `i` of a horizontal row moves vertically up by `h i` (`0` for a
robot that stays). -/
def rowLift {n : ℕ} (p : Config n) (h : Fin n → ℝ) : Config n :=
  fun i => !₂[p i 0, p i 1 + h i]

/-- **Repair G1**: no two robots of a horizontal row choose one target, whatever the heights. -/
theorem rowLift_injective {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hrow : ∀ i j, p i 1 = p j 1) (h : Fin n → ℝ) : Function.Injective (rowLift p h) := by
  intro i j hij
  have h0 : p i 0 = p j 0 := by
    have := congrArg (fun q : P => q 0) hij
    simpa [rowLift] using this
  apply hp
  ext a
  fin_cases a
  · exact h0
  · exact hrow i j

end MobilityMatters.Survey.Separation.OpaqueModel
