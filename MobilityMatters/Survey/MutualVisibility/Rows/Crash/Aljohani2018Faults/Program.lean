module

public import MobilityMatters.Survey.MutualVisibility.Models.Crash
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

@[expose] public section

/-!
# Mutual visibility, variant `crash`: the program of [Aljohani2018Faults]

Split from hub task #1720 (plan of 4 Dec 2026, coordinator ruling of 6 Dec 2026).

The three-colour program of [Aljohani2018Faults] Algorithms 1-3 (PDF pp. 37-43) as a uniform
program of `model_crash`: `alStep` (Alg. 1), `cornerStep` (Alg. 2), `shrinkDest`,
`interiorDest`/`sideTarget`, `destination` (Alg. 3, law of sines).  Colours `Off = 0`,
`Red = 1`, `Green = 2`.  `alProgram_admissible` and `alProgram_colours` are proved; the
definitions are fixed (the analysis `Solves.al_solves`, a sibling subtask, is about them).
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- The colour `Off`. -/
def cOff : Fin 3 := 0
/-- The colour `Red`. -/
def cRed : Fin 3 := 1
/-- The colour `Green`. -/
def cGreen : Fin 3 := 2

open MobilityMatters.Plane in
/-- The signed area of two vectors. -/
def crs (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

open MobilityMatters.Plane in
/-- The clockwise perpendicular `(y, -x)` of `(x, y)`. -/
noncomputable def perpCW (v : P) : P :=
  (v 1) • EuclideanSpace.single 0 1 + (-(v 0)) • EuclideanSpace.single 1 1

open MobilityMatters.Plane in
/-- The counterclockwise perpendicular `(-y, x)` of `(x, y)`. -/
noncomputable def perpCCW (v : P) : P :=
  (-(v 1)) • EuclideanSpace.single 0 1 + (v 0) • EuclideanSpace.single 1 1

/-- A point of `s` minimising `f` (the junk `d` when `s` is empty). -/
noncomputable def argminOn {α : Type} (s : Finset α) (f : α → ℝ) (d : α) : α :=
  if h : s.Nonempty then Classical.choose (s.exists_min_image f h) else d

open MobilityMatters.Plane Classical in
/-- The robot of `s` with the largest `x`, and among those the largest `y`. -/
noncomputable def lexMax (s : Finset P) (d : P) : P :=
  argminOn (s.filter fun q => q 0 = (argminOn s (fun q => -(q 0)) d) 0) (fun q => -(q 1)) d

open MobilityMatters.Plane Classical in
/-- The counterclockwise neighbour of `p` on the boundary of the hull of `p` and `pts`: every
point is on the left of `p → q` or on that line, and `q` is the nearest such point. -/
noncomputable def ccwNb (p : P) (pts : Finset P) : P :=
  argminOn (pts.filter fun q => ∀ z ∈ pts, 0 ≤ crs (q - p) (z - p)) (fun q => dist p q) p

open MobilityMatters.Plane Classical in
/-- The clockwise neighbour of `p` on the boundary of the hull of `p` and `pts`. -/
noncomputable def cwNb (p : P) (pts : Finset P) : P :=
  argminOn (pts.filter fun q => ∀ z ∈ pts, crs (q - p) (z - p) ≤ 0) (fun q => dist p q) p

open MobilityMatters.Plane Classical in
/-- The `Off` robot closest to the corner `p` (Alg. 2 l. 16): least distance to the line through
`p` parallel to `ab`, ties broken towards `b`. -/
noncomputable def closestOff (p a b : P) (offs : Finset P) : P :=
  argminOn (offs.filter fun q => |crs (b - a) (q - p)| =
      |crs (b - a) (argminOn offs (fun q => |crs (b - a) (q - p)|) p - p)|)
    (fun q => dist q b) p

open MobilityMatters.Plane Classical in
/-- The move of a corner that sees at least two `Off` robots (Alg. 2 l. 16-21). -/
noncomputable def shrinkDest (p a b : P) (offs : Finset P) : P :=
  let x := midpoint ℝ p a
  let y := midpoint ℝ p b
  let rj := closestOff p a b offs
  if rj ∈ convexHull ℝ ({p, x, y} : Set P) then
    midpoint ℝ rj (p + (crs (b - a) (rj - p) / crs (b - a) (b - p)) • (b - p))
  else midpoint ℝ x y

open MobilityMatters.Plane in
/-- Algorithm 3, `Destination(p, rin, q)`: the point `r'` of the segment `p q` with
`∠ p rin r' = γ / 6`, `γ = ∠ p rin q` (law of sines in the triangle `p rin r'`). -/
noncomputable def destination (p rin q : P) : P :=
  p + (dist p rin * Real.sin (InnerProductGeometry.angle (p - rin) (q - rin) / 6) /
      (Real.sin (InnerProductGeometry.angle (rin - p) (q - p) +
        InnerProductGeometry.angle (p - rin) (q - rin) / 6) * dist p q)) • (q - p)

open MobilityMatters.Plane Classical in
/-- The target of a corner `p` that sees one `Off` robot `rin` (not a neighbour), on its side
`c` (`a` or `b`) with the first robot `rk` beyond `rin` (Alg. 2 l. 27-30 and 32-35). -/
noncomputable def sideTarget (p rin c rk : P) : P :=
  let W := p + (crs (rin - rk) (rin - p) / crs (rin - rk) (c - p)) • (c - p)
  if InnerProductGeometry.angle (p - rin) (W - rin) ≤
      InnerProductGeometry.angle (p - rin) (c - rin) then W else c

open MobilityMatters.Plane Classical in
/-- The move of a corner that sees exactly one `Off` robot `rin`, not a neighbour
(Alg. 2 l. 22-35); `none` when `rin`, `p` and `rmax` are collinear (no branch applies). -/
noncomputable def interiorDest (p a b rin : P) (V pts : Finset P) : Option P :=
  let rmax := if lexMax V p = p then lexMax pts p else lexMax V p
  let side := crs (rmax - rin) (p - rin)
  if 0 < side then
    some (destination p rin (sideTarget p rin a
      (argminOn ((pts.erase rin).filter fun q => 0 < crs (rin - p) (q - rin))
        (fun q => InnerProductGeometry.angle (rin - p) (q - rin)) rin)))
  else if side < 0 then
    some (destination p rin (sideTarget p rin b
      (argminOn ((pts.erase rin).filter fun q => crs (rin - p) (q - rin) < 0)
        (fun q => InnerProductGeometry.angle (rin - p) (q - rin)) rin)))
  else none

open MobilityMatters.Plane Classical in
/-- Algorithm 2, `Corner`: the new colour and the destination of a corner `p` with colour `myL`
that sees the robots `L` (position, colour).  Lines 4, 5 and 7 of the pseudocode are unreachable
after lines 1-2 (an `Off` corner turns `Red`; a `Red` corner seeing only `Red`/`Green` turns
`Green`); lines 3, 6 and 8 terminate (stay). -/
noncomputable def cornerStep (p : P) (myL : Fin 3) (L : Finset (P × Fin 3)) : Fin 3 × P :=
  let pts := L.image Prod.fst
  let V := insert p pts
  let offs := (L.filter fun q => q.2 = cOff).image Prod.fst
  if myL = cOff then (cRed, p)
  else if myL = cRed ∧ ∀ q ∈ L, q.2 = cRed ∨ q.2 = cGreen then (cGreen, p)
  else if myL = cGreen ∧ ∀ q ∈ L, q.2 = cGreen then (myL, p)
  else if ∃ k ∈ L, k.2 = cOff ∧ k.1 ∈ interior (convexHull ℝ (V : Set P)) ∧
      ∀ q ∈ L, q ≠ k → q.2 = cGreen then (myL, p)
  else if myL = cGreen ∧ ∃ k ∈ L, (k.2 = cRed ∨ k.2 = cOff) ∧
      k.1 ∉ convexHull ℝ ((V.erase k.1 : Finset P) : Set P) ∧
      ∀ q ∈ L, q ≠ k → q.2 = cGreen then (myL, p)
  else if 2 ≤ offs.card then (cRed, shrinkDest p (ccwNb p pts) (cwNb p pts) offs)
  else if offs.card = 1 then
    if argminOn offs (fun _ => 0) p = ccwNb p pts ∨ argminOn offs (fun _ => 0) p = cwNb p pts then
      (cGreen, midpoint ℝ (midpoint ℝ p (ccwNb p pts)) (midpoint ℝ p (cwNb p pts)))
    else match interiorDest p (ccwNb p pts) (cwNb p pts) (argminOn offs (fun _ => 0) p) V pts with
      | some d => (cGreen, d)
      | none => (myL, p)
  else (myL, p)

open MobilityMatters.Plane Classical in
/-- Algorithm 1: a robot that sees exactly one other robot (an end of a collinear configuration)
moves a quarter of their distance perpendicular to the line, every end to the same side; a corner
of its local hull runs `Corner`; every other robot stays. -/
noncomputable def alStep (v : LightView .none (Fin 3) 0) : (ℕ → Bool) × Fin 3 × P :=
  let p := v.own
  let myL := v.ownLight.getD cOff
  let L := v.othersLights.filter fun q => q.1 ≠ p
  let pts := L.image Prod.fst
  let res : Fin 3 × P :=
    if pts.card = 1 then
      if p 0 < (argminOn pts (fun _ => 0) p) 0 ∨
          (p 0 = (argminOn pts (fun _ => 0) p) 0 ∧ p 1 < (argminOn pts (fun _ => 0) p) 1) then
        (myL, p + perpCW ((1 / 4 : ℝ) • (argminOn pts (fun _ => 0) p - p)))
      else (myL, p + perpCCW ((1 / 4 : ℝ) • (argminOn pts (fun _ => 0) p - p)))
    else if p ∉ convexHull ℝ (pts : Set P) then cornerStep p myL L
    else (myL, p)
  (fun _ => false, res.1, res.2)

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The program of [Aljohani2018Faults], Algorithms 1-3, with the colours `Off`, `Red`,
`Green`. -/
noncomputable def alProgram : PlaneUniformProgram axes_crash where
  c := 3
  init := fun _ => false
  initLight := cOff
  compute := fun _ snap => alStep (show LightView .none (Fin 3) 0 from snap)

open MobilityMatters.Assemble.Plane in
/-- The program `alProgram` is admissible for the readings of `parts_crash` at every team size `k` that satisfies `TeamOk goal_crash.team`; this is the uniform-program admissibility lemma `Compose.Parts.uniform_admissible` applied to `alProgram`. -/
theorem alProgram_admissible : ∀ k, TeamOk goal_crash.team k →
    (parts_crash.readings axes_crash goal_crash).admissible k (alProgram.run k) :=
  Compose.Parts.uniform_admissible parts_crash axes_crash goal_crash rfl alProgram

open MobilityMatters.Assemble.Plane in
/-- In every well-formed world of `model_crash`, the program `alProgram` (with `alProgram_admissible`) uses at most 3 colours: the run it induces is `alProgram.run k`, whose colour count is `alProgram.c = 3`. -/
theorem alProgram_colours (w : model_crash.World) :
    model_crash.coloursAt ⟨alProgram, alProgram_admissible⟩ w ≤ 3 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_crash.team k := hwf.1
  have hrun : Compose.uniformRun axes_crash goal_crash
      (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl)
      ⟨alProgram, alProgram_admissible⟩ () k =
      ⟨k, alProgram.run k, alProgram_admissible k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  show (parts_crash.readings axes_crash goal_crash).colours
      (Compose.uniformRun axes_crash goal_crash
        (parts_crash.readings axes_crash goal_crash)
        (parts_crash.admitsIdle axes_crash goal_crash rfl)
        ⟨alProgram, alProgram_admissible⟩ () k).2.1.c ≤ 3
  rw [hrun]
  show (3 : ℕ) ≤ 3
  exact le_refl 3
open MobilityMatters.Plane in
/-- A robot that does not see exactly one other robot and lies in the convex hull of the robots
it sees stays where it is and keeps its colour (Alg. 1, the non-corner case). -/
theorem alStep_stay_of_mem_hull (v : LightView .none (Fin 3) 0)
    (h1 : ((v.othersLights.filter fun q => q.1 ≠ v.own).image Prod.fst).card ≠ 1)
    (h2 : v.own ∈ convexHull ℝ
      ((((v.othersLights.filter fun q => q.1 ≠ v.own).image Prod.fst : Finset P)) : Set P)) :
    (alStep v).2.2 = v.own ∧ (alStep v).2.1 = v.ownLight.getD cOff := by
  simp only [alStep, ite_eq_right h1, h2, not_true_eq_false, ite_false, and_self]

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program
