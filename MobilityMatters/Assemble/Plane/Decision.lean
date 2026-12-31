module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Survey.LeaderElectionPlane.Goal

@[expose] public section

/-!
# The static-decision assembler of the plane (leader election)

A leaf assembler (hub task 378, option C3 of the step-2 check, coordinator ruling of
8 Dec 2026) for the family `leader-election-plane`.  It is the **static-decision reading** of
[Dieudonne2013Geoleader] §2 (G2 of the audit #277): the robots do not move; every robot takes
one snapshot of the configuration in its own local frame and decides, from that snapshot alone,
whether it is the leader.  It is **not** a run of the plane engine (`Assemble/Plane/Core.lean`):
the engine's programs have no decision output and its goals read positions only, so a
moving-robot reading of the family (the MakeAsym of [GanChaudhuri2015Leader]) would need the
engine patch C1 (`PlaneFamily.leaderElection`), which is not taken here.

## What is read from the plane engine (nothing is re-invented)

* the **frames axis**: the adversary picks the frame of every robot (`Plane.Frame`, any origin
  and unit) whose disorientation `Frame.similarity` lies in the group of the axis value, the
  group of the value files `Assumptions/Model/Frames/{None,Chirality,OneAxis,Compass}.lean`
  (`framesGroup`, the table of `PartsOf.framesOf`, restated because `PartsOf`'s import closure
  is 100 modules); `framesAdmissible_iff_framesOk` shows it is the engine's `FramesOk`;
* the **snapshot**: the robot's own position and the positions it has in sight, in its local
  coordinates, exactly as the engine's *Look* builds them (`visiblePositions` when transparent,
  `sightPositions` with the body's sight relation when opaque), without the frame itself;
* the **start**: the body's start condition (`Assumptions/Model/Body/{Point,Fat}.lean`) and
  distinct points (`Survey/LeaderElectionPlane/Goal.lean`: "the robots are `n` points of the
  plane, at distinct points"; [Dieudonne2013Geoleader] §2.1, sensors at distinct positions);
* the **assumptions**: `modelAssumptions axes` (`Core.lean`), so the generated claims bind.

The axes `scheduler`, `memory`, `movement`, `multiplicity` and `faults` are not read: a static
decision has no rounds, no memory and no move, and the starts are injective.  The model is
meant for the fault-free variants only; `fat-transparent` (whose recorded faults default to
`byzantine`, G1 of #277) is not to be generated on it before the survey-data decision.

## The goal

`Solves prog w`: the program's team is the instance's, the start is admitted, and **for every
admissible choice of frames exactly one robot decides true** -- the spec predicate
`Specs.ElectsPlaneLeader` through the family's `Goal` / `GoalDisoriented` /
`GoalFatTransparent` of `Survey/LeaderElectionPlane/Goal.lean` (`model_solves_iff…`, by `rfl`),
and the run reading `GoalForever (DecisionRun …)` (`model_solves_iff_goalForever`).  The
dynamic `ExecutionDecision` of `Goal.lean` is the reading on the Look–Compute–Move engine and
belongs to C1.

| source | Lean name | status |
|---|---|---|
| frames axis = group of disorientations | `framesGroup`, `FramesAdmissible`, `framesAdmissible_iff_framesOk` | PROVED (agrees with `FramesOk`) |
| identity frames are admissible in every value | `framesAdmissible_compassFrame` | PROVED |
| snapshot in the local frame | `decisionView`, `decisionOf` | definition |
| the model of the static decision | `DecisionProgram`, `Elects`, `model` | definition |
| bridge: `Solves` is the family goal | `model_solves_iff`, `model_solves_iff_goalDisoriented`, `model_solves_iff_goalFatTransparent`, `model_solves_iff_goalForever` | PROVED |
| a frame scales distances by its unit | `decision_dist_toLocal` | PROVED |
| same decision everywhere ⇒ no election | `not_solves_of_agreeing` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Decision

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.LeaderElectionPlane (LeaderDecision Goal GoalDisoriented
  GoalFatTransparent GoalForever DecisionRun goal_iff_goalForever_of_decisionRun)

noncomputable section

/-- The group of disorientations of a value of the frames axis, from its value file. -/
def framesGroup : PlaneFrames → Common.AxisValue Common.Plane.Similarity
  | .none => _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning.group
  | .chirality =>
      _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning.group
  | .oneAxis => _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning.group
  | .compass => _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning.group

/-- The start condition of a value of the body axis, from its value file. -/
def bodyStart : PlaneBody → ∀ {n : ℕ}, Config n → Prop
  | .point => _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning.holds
  | .fat => _root_.MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.meaning.holds

/-- The frames the adversary may give the robots: every disorientation lies in the group of
the frames axis. -/
def FramesAdmissible (axes : PlaneAxes) {k : ℕ} (F : Fin k → Frame) : Prop :=
  ∀ i, (F i).similarity ∈ (framesGroup axes.frames).frames

/-- The admissible frames are the engine's `FramesOk` constraint. -/
theorem framesAdmissible_iff_framesOk (axes : PlaneAxes) {k : ℕ} (adv : PlaneAdv k) :
    FramesAdmissible axes adv.frames ↔ FramesOk (framesGroup axes.frames) adv := Iff.rfl

/-- The global frame is admissible under every value of the frames axis. -/
theorem framesAdmissible_compassFrame (axes : PlaneAxes) (k : ℕ) :
    FramesAdmissible axes (fun _ : Fin k => compassFrame) := by
  intro i
  cases h : axes.frames with
  | none => exact Subgroup.mem_top _
  | chirality =>
      exact mem_chiralityFrames_similarity.2 (by simp [compassFrame])
  | oneAxis =>
      exact mem_oneAxisFrames_similarity.2 ⟨by simp [compassFrame], by simp [compassFrame]⟩
  | compass => exact mem_compassFrames_similarity.2 rfl

/-- An admitted start: distinct points, meeting the body's start condition. -/
def StartOk (axes : PlaneAxes) {k : ℕ} (c : Config k) : Prop :=
  Function.Injective c ∧ bodyStart axes.body c

/-- The snapshot of the robot `i` in the frame `F`: its own position and the positions it has
in sight, in local coordinates, as the engine's *Look* builds them. -/
def decisionView (axes : PlaneAxes) {k : ℕ} (F : Frame) (c : Config k) (i : Fin k) :
    Multiset P :=
  match axes.opacity with
  | .transparent => visiblePositions axes.visibility.visibility F c i
  | .opaque => sightPositions axes.visibility.visibility (fun c i j => axes.sight c i j) F c i

/-- A **decision program**: the team it is written for and one decision function, which reads
the robot's own local position and the local positions in its snapshot. -/
structure DecisionProgram where
  k : ℕ
  elect : P → Multiset P → Bool

/-- The decision of the robots of the start `c` under the frames `F`. -/
def decisionOf (axes : PlaneAxes) (prog : DecisionProgram) {k : ℕ} (c : Config k)
    (F : Fin k → Frame) : LeaderDecision k :=
  fun i => prog.elect ((F i).toLocal (c i)) (decisionView axes (F i) c i) = true

/-- The program elects on `c`: exactly one robot decides true, for every admissible frame choice. -/
def Elects (axes : PlaneAxes) (prog : DecisionProgram) {k : ℕ} (c : Config k) : Prop :=
  ∀ F : Fin k → Frame, FramesAdmissible axes F → Goal (decisionOf axes prog c F)

/-- The **static-decision model** of the leader election in the plane, for the axes `axes`. -/
def model (axes : PlaneAxes) : Formalization.Model where
  assumptions := modelAssumptions axes
  World := PlaneWorld
  Algo := DecisionProgram
  goal prog w := Elects axes prog w.2.start
  Solves prog w := prog.k = w.1 ∧ StartOk axes w.2.start ∧ Elects axes prog w.2.start
  team w := w.1
  size w := (Finset.univ.image w.2.start).card
  edges _ := 0
  degree _ := 0
  agents prog := prog.k
  teamAt _ w := w.1
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits prog w := prog.k = w.1 ∧ StartOk axes w.2.start

/-- The model carries the assumptions of the axes. -/
theorem model_assumptions (axes : PlaneAxes) :
    (model axes).assumptions = modelAssumptions axes := rfl

/-- **Bridge**: `Solves` is the spec predicate `ElectsPlaneLeader` for every admissible frames. -/
theorem model_solves_iff (axes : PlaneAxes) (prog : DecisionProgram) (w : PlaneWorld) :
    (model axes).Solves prog w ↔ prog.k = w.1 ∧ StartOk axes w.2.start ∧
      ∀ F : Fin w.1 → Frame, FramesAdmissible axes F →
        Specs.ElectsPlaneLeader (decisionOf axes prog w.2.start F) := Iff.rfl

/-- **Bridge** to the goal of the variant `disoriented`. -/
theorem model_solves_iff_goalDisoriented (axes : PlaneAxes) (prog : DecisionProgram)
    (w : PlaneWorld) :
    (model axes).Solves prog w ↔ prog.k = w.1 ∧ StartOk axes w.2.start ∧
      ∀ F : Fin w.1 → Frame, FramesAdmissible axes F →
        GoalDisoriented (decisionOf axes prog w.2.start F) := Iff.rfl

/-- **Bridge** to the goal of the variant `fat-transparent`. -/
theorem model_solves_iff_goalFatTransparent (axes : PlaneAxes) (prog : DecisionProgram)
    (w : PlaneWorld) :
    (model axes).Solves prog w ↔ prog.k = w.1 ∧ StartOk axes w.2.start ∧
      ∀ F : Fin w.1 → Frame, FramesAdmissible axes F →
        GoalFatTransparent (decisionOf axes prog w.2.start F) := Iff.rfl

/-- **Bridge** to the run reading: the decision held for ever with the same leader. -/
theorem model_solves_iff_goalForever (axes : PlaneAxes) (prog : DecisionProgram)
    (w : PlaneWorld) :
    (model axes).Solves prog w ↔ prog.k = w.1 ∧ StartOk axes w.2.start ∧
      ∀ F : Fin w.1 → Frame, FramesAdmissible axes F →
        GoalForever (DecisionRun (decisionOf axes prog w.2.start F)) := by
  simp only [model_solves_iff_goalDisoriented]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun F => imp_congr_right fun _ => ?_))
  exact goal_iff_goalForever_of_decisionRun _

/-- A frame scales every distance by its unit. -/
theorem decision_dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq F.scale_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Frame.toLocal, Real.dist_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
  linear_combination (F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) * h00 +
    (2 * F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 - y.ofLp 1)) * h01 +
    (F.scale ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) * h11

/-- If some admissible frames make all robots decide alike, the program does not solve. -/
theorem not_solves_of_agreeing (axes : PlaneAxes) (prog : DecisionProgram) (w : PlaneWorld)
    (hk : 2 ≤ w.1) (F : Fin w.1 → Frame) (hF : FramesAdmissible axes F)
    (hsame : ∀ i j, decisionOf axes prog w.2.start F i = decisionOf axes prog w.2.start F j) :
    ¬ (model axes).Solves prog w := fun h =>
  Survey.LeaderElectionPlane.not_goal_of_agreeing hk hsame (h.2.2 F hF)

end

end MobilityMatters.Assemble.Plane.Decision
