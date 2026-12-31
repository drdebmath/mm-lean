module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsFsyncChirality
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Injectivity

@[expose] public section

/-!
# Mutual visibility, Lights FSYNC rigid chirality: the 12-colour program (hub task #1741)

The concrete team-free program `prog R` of `model_lights_fsync_chirality` behind
`Solver.vaidyanathan_solver_exists`.  Route (coordinator redesign of #1741): the FSYNC complete
visibility phases of [Sharma2016Complete] Theorem 4 p. 342, as transcribed for the opaque FSYNC
model in hub task #1886 (`Survey/UniformCircleFormation/Rows/OpaqueLightsFsync/Solver/CV`):
Phase 0 (one round, break collinearity), Phase 1 (two rounds, every robot on the hull boundary),
Phase 2 (five rounds: label, scout, align, anchor, finish; every robot a corner).  The phases are
read through their rules (`Rules`) and their correctness (`Rules.Good`); the clock of #1886
(`T * c + 2` colours) is replaced by the following schedule of the 12 colours, decoded by the own
colour (`CView.mapColour`):

| own colour | global round | rule run | decoding of the seen colours | new colour |
|---|---|---|---|---|
| 0, no seen nonzero colour | 0 | Phase 0 | all `0` | 1 |
| 1 | 1 | Phase 1, round 1 | all `0` | `2 + bit` |
| 2, 3 | 2 | Phase 1, round 2 | `3 ↦ 1`, else `0` | 4 |
| 4 | 3 | Phase 2 label | all `0` | corner 5, side 6 |
| 6 | 4 | Phase 2 scout | `6 ↦ 1`, else `0` | waiting 7, scout 10 |
| 7, 10 | 5 | Phase 2 align | `7 ↦ 1`, `10 ↦ 2`, else `0` | waiting 8, parked scout 11 |
| 8 | 6 | Phase 2 anchor | `8 ↦ 1`, `11 ↦ 2`, else `0` | waiting 9, parked anchor 0 |
| 9 | 7 | Phase 2 finish | `9 ↦ 1`, `11 ↦ 2`, `0 ↦ 3`, else `0` | 5 |
| 5, 11, or 0 seeing a nonzero colour | any | stay | — | unchanged |

No global clock and no team size are read: FSYNC keeps every robot on the same row of the table.
After round 8 every robot shows 5, 11 or 0 and stays (a robot with colour 0 then sees a corner,
colour 5), so the final configuration is a fixpoint ([Vaidyanathan2015Log] p. 4: all robots end
in the same round).  Time `8 ≤ 8 log₂ N + 8` rounds.

| source | Lean name | status |
|---|---|---|
| program of the 12-colour schedule above | `Rules`, `prog`, `algo` | DEFINED |
| statements of the open pieces (state-2 injectivity, late anchors see a nonzero colour, run bridge) | `Inj2Stmt`, `AnchorSightStmt`, `RunStmt` | DEFINED |
| an arc point lies strictly outside its original side | `arc_height_pos` | PROVED |
| robots on original points or arc points never collide | `mix_injective` | PROVED |
| no collision at the Phase-2 round ends `t ≥ 1` (given state-2 injectivity) | `state_injective` | PROVED (CONDITIONAL: `Inj2Stmt`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Program

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

/-- The rules of the eight rounds: Phase 0 (one colour), Phase 1 (two colours, two rounds),
Phase 2 (four colours, five rounds), as in hub task #1886. -/
structure Rules where
  ph0 : CView 1 → P × Fin 1
  p1a : CView 2 → P × Fin 2
  p1b : CView 2 → P × Fin 2
  label : CView 4 → P × Fin 4
  scout : CView 4 → P × Fin 4
  align : CView 4 → P × Fin 4
  anchor : CView 4 → P × Fin 4
  finish : CView 4 → P × Fin 4

/-- Phase 0 as a clocked algorithm (`ph0Algo` when `ph0 = fun v => (ph0Rule v, 0)`). -/
def Rules.phase0 (R : Rules) : ClockedAlgo where
  c := 1
  T := 1
  init := 0
  step _ v := R.ph0 v

/-- Phase 1 as a clocked algorithm (`p1Algo E` when `p1a = p1Step0`, `p1b = p1Step1 E`). -/
def Rules.phase1 (R : Rules) : ClockedAlgo where
  c := 2
  T := 2
  init := 0
  step t v := if t = 0 then R.p1a v else R.p1b v

/-- The correctness of the rules: the phase contracts of #1886, and no collision after the first
round of Phase 1 (`P1AfterFirst.injective`). -/
structure Rules.Good (R : Rules) : Prop where
  ph0 : R.phase0.Correct StartOk Spread
  p1mid : ∀ (k : ℕ) (r : ClockedRun R.phase1 k), (∀ i, (r.conf 0 i).2 = R.phase1.init) →
    Spread k (fun i => (r.conf 0 i).1) → Function.Injective (fun i => (r.conf 1 i).1)
  p1 : R.phase1.Correct Spread OnBoundary
  label : Phase2Realizes 0 R.label
  scout : Phase2Realizes 1 R.scout
  align : Phase2Realizes 2 R.align
  anchor : Phase2Realizes 3 R.anchor
  finish : Phase2Realizes 4 R.finish

/-- Decoding to one colour. -/
def zero1 : Fin 12 → Fin 1 := fun _ => 0
/-- Decoding to the two colours of Phase 1, round 1. -/
def zero2 : Fin 12 → Fin 2 := fun _ => 0
/-- Decoding to the four colours of Phase 2, label round. -/
def zero4 : Fin 12 → Fin 4 := fun _ => 0
/-- Decoding for Phase 1, round 2: colour 3 is the marked colour 1. -/
def dec2 : Fin 12 → Fin 2 := fun l => if l = 3 then 1 else 0
/-- Decoding for the scout round: 6 is a side robot. -/
def decScout : Fin 12 → Fin 4 := fun l => if l = 6 then 1 else 0
/-- Decoding for the align round: 7 side, 10 scout. -/
def decAlign : Fin 12 → Fin 4 := fun l => if l = 7 then 1 else if l = 10 then 2 else 0
/-- Decoding for the anchor round: 8 side, 11 scout. -/
def decAnchor : Fin 12 → Fin 4 := fun l => if l = 8 then 1 else if l = 11 then 2 else 0
/-- Decoding for the finish round: 9 side, 11 scout, 0 anchor. -/
def decFinish : Fin 12 → Fin 4 :=
  fun l => if l = 9 then 1 else if l = 11 then 2 else if l = 0 then 3 else 0

open Classical in
/-- One *Compute* of the program on a view with 12 colours: destination (local) and colour. -/
noncomputable def step (R : Rules) (v : CView 12) : P × Fin 12 :=
  match v.ownLight with
  | none => (v.own, 0)
  | some l =>
    if l = 0 then
      (if ∃ z ∈ v.othersLights, z.2 ≠ 0 then (v.own, 0)
       else ((R.ph0 (v.mapColour zero1)).1, 1))
    else if l = 1 then
      ((R.p1a (v.mapColour zero2)).1, if (R.p1a (v.mapColour zero2)).2 = 1 then 3 else 2)
    else if l = 2 ∨ l = 3 then ((R.p1b (v.mapColour dec2)).1, 4)
    else if l = 4 then
      ((R.label (v.mapColour zero4)).1,
        if (R.label (v.mapColour zero4)).2 = 0 then 5 else 6)
    else if l = 6 then
      ((R.scout (v.mapColour decScout)).1,
        if (R.scout (v.mapColour decScout)).2 = 2 then 10 else 7)
    else if l = 7 ∨ l = 10 then
      ((R.align (v.mapColour decAlign)).1,
        if (R.align (v.mapColour decAlign)).2 = 2 then 11 else 8)
    else if l = 8 then
      ((R.anchor (v.mapColour decAnchor)).1,
        if (R.anchor (v.mapColour decAnchor)).2 = 3 then 0 else 9)
    else if l = 9 then ((R.finish (v.mapColour decFinish)).1, 5)
    else (v.own, l)

/-- The **12-colour team-free program**: every robot starts with colour 0. -/
noncomputable def prog (R : Rules) : PlaneUniformProgram axes_lights_fsync_chirality where
  c := 12
  init := (fun _ => false : ℕ → Bool)
  initLight := (0 : Fin 12)
  compute := fun _ v =>
    ((fun _ => false), (step R (show CView 12 from v)).2, (step R (show CView 12 from v)).1)

/-- The program as an algorithm of `model_lights_fsync_chirality` (admitted on every team). -/
noncomputable def algo (R : Rules) : model_lights_fsync_chirality.Algo :=
  ⟨prog R, fun _ hk => ⟨Common.lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩⟩

/-- **Open piece: no collision after the scout round** (Phase-2 state 2). -/
def Inj2Stmt : Prop :=
  ∀ {k : ℕ} {p : Fin k → P} (D : Phase2Layout p), Function.Injective (fun i => (D.state 2 i).1)

/-- **Open piece: a parked anchor sees a robot of another colour** in the configuration before
the finish round (Phase-2 state 4), so that its colour 0 is not read as the start colour. -/
def AnchorSightStmt : Prop :=
  ∀ {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k), (D.state 4 i).2 = 3 →
    ∃ j, j ≠ i ∧ (D.state 4 j).2 ≠ 3 ∧ SeesOpaque (fun l => (D.state 4 l).1) i j

/-- **Open piece: the run bridge.**  Every admitted run of `prog R` from an injective start
with at least three robots never collides, stands still from round 8 on, and is in strictly
convex position at round 8. -/
def RunStmt (R : Rules) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (w : PlaneInstance k), Function.Injective w.start →
  ∀ (e : PlaneRun axes_lights_fsync_chirality (((prog R).run k).at w.pattern)),
    Compose.Admitted (parts_lights_fsync_chirality.readings axes_lights_fsync_chirality
      goal_lights_fsync_chirality) _ rfl w e →
    (∀ t, Function.Injective (fun i => (show P from (e.conf t i).1.1))) ∧
    (∀ t, 8 ≤ t → ∀ i, (show P from (e.conf t i).1.1) = (e.conf 8 i).1.1) ∧
    ConvexIndependent ℝ (fun i => (show P from (e.conf 8 i).1.1))

/-- An arc point lies strictly outside the original side of its robot. -/
theorem arc_height_pos {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) : 0 < (D.sideEdge i).height (D.arcPoint i) := by
  obtain ⟨h0, hx0, hxl⟩ := D.side i hi
  have hdiam := D.diameter_pos
  have hcoeff : 0 < D.coeff := by
    unfold Phase2Layout.coeff Phase2Layout.cornerPoints
    exact div_pos D.clearance_pos (by positivity)
  have hn : inner ℝ (D.sideEdge i).n (D.sideEdge i).n = 1 := by
    rw [real_inner_self_eq_norm_sq, (D.sideEdge i).unit_n]; norm_num
  have harc : (D.sideEdge i).height (D.arcPoint i) = (D.sideEdge i).height (p i) +
      D.coeff * (D.sideEdge i).along (p i) *
        ((D.sideEdge i).length - (D.sideEdge i).along (p i)) := by
    simp only [Phase2Layout.arcPoint, Phase2Edge.height]
    rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, hn, mul_one]
  rw [harc]
  change (D.sideEdge i).height (p i) = 0 at h0
  change 0 < (D.sideEdge i).along (p i) at hx0
  change (D.sideEdge i).along (p i) < (D.sideEdge i).length at hxl
  rw [h0, zero_add]
  exact mul_pos (mul_pos hcoeff hx0) (by linarith)

/-- **No collision between original points and arc points**: if some non-corner robots stand
on their arc points and all others on their original points, no two robots share a point. -/
theorem mix_injective {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (s : Fin k → Prop)
    [DecidablePred s] (hs : ∀ i, s i → i ∉ D.corners) :
    Function.Injective (fun i => if s i then D.arcPoint i else p i) := by
  have hp : Function.Injective p := D.boundary.1.1.1
  have h5 := phase2_injective D
  have hcross : ∀ i j, s i → D.arcPoint i ≠ p j := by
    intro i j hi heq
    have hpos := arc_height_pos D (hs i hi)
    have hle := (D.sideEdge i).supports j
    change 0 < inner ℝ (D.sideEdge i).n (D.arcPoint i - p (D.sideEdge i).a) at hpos
    rw [heq] at hpos
    linarith
  intro i j h
  by_cases hi : s i <;> by_cases hj : s j <;> simp only [hi, hj, ↓reduceIte] at h
  · apply h5
    change (D.state 5 i).1 = (D.state 5 j).1
    simp only [Phase2Layout.state, hs i hi, hs j hj, ↓reduceIte]
    exact h
  · exact absurd h (hcross i j hi)
  · exact absurd h.symm (hcross j i hj)
  · exact hp h

/-- **No collision at the Phase-2 round ends** `t ≥ 1`, given state-2 injectivity
(`Inj2Stmt`): states 1, 3, 4 and the final state are mixtures of original and arc points. -/
theorem state_injective (h2 : Inj2Stmt) {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (t : ℕ) (ht : 1 ≤ t) : Function.Injective (fun i => (D.state t i).1) := by
  classical
  have hsc : ∀ i, D.scout i → i ∉ D.corners := fun i h => h.1
  match t, ht with
  | 1, _ =>
    have hp : Function.Injective p := D.boundary.1.1.1
    exact hp
  | 2, _ => exact h2 D
  | 3, _ =>
    have hf : (fun i => (D.state 3 i).1) = fun i => if D.scout i then D.arcPoint i else p i := by
      funext i
      by_cases hc : i ∈ D.corners <;> by_cases hs : D.scout i <;>
        simp [Phase2Layout.state, hc, hs]
      exact (hs.1 hc).elim
    rw [hf]
    exact mix_injective D _ hsc
  | 4, _ =>
    have hf : (fun i => (D.state 4 i).1) =
        fun i => if D.scout i ∨ D.anchor i then D.arcPoint i else p i := by
      funext i
      by_cases hc : i ∈ D.corners <;> by_cases hs : D.scout i <;> by_cases ha : D.anchor i <;>
        simp [Phase2Layout.state, hc, hs, ha]
      · exact (hs.1 hc).elim
      · exact (hs.1 hc).elim
      · exact (ha.1 hc).elim
    rw [hf]
    exact mix_injective D (fun i => D.scout i ∨ D.anchor i)
      (fun i h => h.elim (hsc i) (fun ha => ha.1))
  | t + 5, _ =>
    have hf : (fun i => (D.state (t + 5) i).1) =
        fun i => if i ∉ D.corners then D.arcPoint i else p i := by
      funext i
      by_cases hc : i ∈ D.corners <;> simp [Phase2Layout.state, hc]
    rw [hf]
    exact mix_injective D _ (fun _ h => h)

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Program
