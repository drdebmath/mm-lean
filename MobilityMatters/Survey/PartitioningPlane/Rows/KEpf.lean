module

public import MobilityMatters.Formalization.Bound.PartitioningPlane.KEpf
public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Shared
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.Symmetry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The rows of the variant `k_epf` of the family `partitioning-plane`: both are false over every start

Hub task #6097; audit #302, model #724.  Until 24 Dec 2026 the two generated rows asked one
program to solve `k`-EPF from **every** admitted start.  The source does not claim that.
[Bhagat2021kCircle] Theorem 4 (p. 23) reads: "If the initial configuration
`C(0) ∈ {I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5}` and `C(0)` does not satisfy the unsolvability criterion stated
in Theorem 1, then the robots would eventually solve the k-epf problem under one axis agreement".
The criterion (Theorem 1, p. 6) is: `C(0) ∈ I5` and the group size is odd, where `I5` (p. 6) is
the class of the "configurations for which the y-axis is a line of symmetry for `F ∪ R(t)`" with
"no robot positions on the y-axis, but there are fixed points on the y-axis".
The model `model_k_epf` excludes only shared starts, so the former rows included the excluded
class.  The rows are now stated on its complement (`IsI5Odd`, `StartClass.lean`), which has an
admitted instance (`evenWorld`), with one program for each group size `n / |F|` (25 Dec 2026, hub
task #7060: `Rows/KEpf/Part2.lean`); whether they hold is not decided in this file.

This file proves that **every** program fails on **every** instance of that class, in the
generated model (`not_solves_of_isI5Odd`), that the class has an admitted instance
(`mirrorWorld`: two robots at `(-1, 0)` and `(1, 0)`, fixed points `(0, 0)` and `(0, 1)`), and
hence that both statements are false when they are read over every start.

**The argument** (the mirror argument of the proof of Theorem 1, p. 6, carried over to `k`-EPF).
The adversary activates all the robots together, lets every move end at its destination, and
gives the robots on the two sides of the axis mirrored frames, which agree on the direction and
orientation of the y-axis.  A robot and its mirror partner then have the same view and see the
same landmarks, so the configuration stays mirror-symmetric at the end of every round.  No robot
is its own partner, so an even number of robots stands at a fixed point of the axis, and the goal
asks for `n / |F|`, which is odd.

| source | Lean name | status |
|---|---|---|
| the criterion of Theorem 1, for `k`-EPF: no program solves an instance of the class | `not_solves_of_isI5Odd` | PROVED |
| the class has an admitted instance | `mirrorWorld`, `mirrorWorld_isI5Odd` | PROVED |
| the former reading of `obligation_Bhagat2021kCircle_k_epf_0`, over every start | `every_start_result_false` | REFUTED (it omits the hypothesis of Theorem 4, p. 23) |
| the former reading of `obligation_optimal_colours_k_epf`, over every start | `every_start_colours_false` | REFUTED (same omission) |
| the class of the two rows, the starts outside `IsI5Odd`, has an admitted instance | `evenWorld`, `obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited`, `obligation_optimal_colours_k_epf_at_model_inhabited` | PROVED |
| the two rows (Theorem 4, p. 23) | -- | PROVED in `Rows/KEpf/Solver.lean` (#7084), by another program than the paper's |

**Reading notes.**
* The paper states the impossibility for `k`-circle formation (Theorem 1) and uses it as the
  exclusion of Theorem 4; it does not state it for `k`-EPF.  `not_solves_of_isI5Odd` is therefore
  a fact about the model, not a result of the paper, and no survey row is claimed for it.
* The refutations do not contradict the paper: Theorem 4 excludes this class.
* The paper's `k` is the group size, `n / |F|` here; its `m` is `|F|`.
* The y-axis of the paper passes through the centroid of `F`.  Here it is a vertical line
  `x = c`; the symmetry of `F` about it makes `c` the abscissa of the centroid.  The symmetry of
  `F ∪ R` is read as that of `F` and of `R` separately.
* The frames of the run have their origin on the axis and do not change during the run.
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.PartitioningPlane.Models

noncomputable section

/-! ## The mirrored frames -/

/-- The first coordinate of `northMirror c x`, the reflection of `x` in the vertical line `x = c`: it is `2 * c - x 0`, so the abscissa is reflected about `c`. -/
theorem northMirror_zero (c : ℝ) (x : P) : northMirror c x 0 = 2 * c - x 0 := by
  simp [northMirror]

/-- The second coordinate of `northMirror c x`, the reflection of `x` in the vertical line `x = c`: it is `x 1`, so the ordinate is unchanged. -/
theorem northMirror_one (c : ℝ) (x : P) : northMirror c x 1 = x 1 := by
  simp [northMirror]

/-- Reflecting `x` in the vertical line `x = c` twice, with `northMirror c`, returns `x`: the reflection is an involution. -/
theorem northMirror_invol (c : ℝ) (x : P) : northMirror c (northMirror c x) = x := by
  ext m
  fin_cases m
  · show northMirror c (northMirror c x) 0 = x 0
    rw [northMirror_zero, northMirror_zero]; ring
  · show northMirror c (northMirror c x) 1 = x 1
    rw [northMirror_one, northMirror_one]

/-- The frame of a robot: its origin on the line `x = c`, the unit of the plane, North kept, and
East kept (`false`) or reversed (`true`). -/
def sideFrame (c : ℝ) (b : Bool) : Frame where
  origin := !₂[c, 0]
  scale := 1
  scale_pos := one_pos
  R := !![if b then -1 else 1, 0; 0, 1]
  orthogonal := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The similarity of `sideFrame c b` lies in `Common.Plane.oneAxisFrames`: the frame has origin on the line `x = c`, unit scale, and preserves the direction and orientation of the axis, reversing East exactly when `b` is `true`. -/
theorem sideFrame_mem (c : ℝ) (b : Bool) :
    (sideFrame c b).similarity ∈ Common.Plane.oneAxisFrames :=
  mem_oneAxisFrames_similarity.2 (by simp [sideFrame])

/-- The first local coordinate of `x` in the frame `sideFrame c b` is `(if b then -1 else 1) * (x 0 - c)`: the abscissa is measured from `c`, with sign reversed when `b` is `true`. -/
theorem sideFrame_toLocal_zero (c : ℝ) (b : Bool) (x : P) :
    (sideFrame c b).toLocal x 0 = (if b then -1 else 1) * (x 0 - c) := by
  cases b <;> simp [Frame.toLocal, sideFrame, Matrix.vecHead, Matrix.vecTail]

/-- The second local coordinate of `x` in the frame `sideFrame c b` is `x 1`: the ordinate is unchanged, since `sideFrame c b` keeps North. -/
theorem sideFrame_toLocal_one (c : ℝ) (b : Bool) (x : P) :
    (sideFrame c b).toLocal x 1 = x 1 := by
  cases b <;> simp [Frame.toLocal, sideFrame, Matrix.vecHead, Matrix.vecTail]

/-- Mirrored frames give mirrored points the same local coordinates. -/
theorem sideFrame_toLocal (c : ℝ) (b : Bool) (x : P) :
    (sideFrame c (!b)).toLocal (northMirror c x) = (sideFrame c b).toLocal x := by
  ext m
  fin_cases m
  · show (sideFrame c (!b)).toLocal (northMirror c x) 0 = (sideFrame c b).toLocal x 0
    rw [sideFrame_toLocal_zero, sideFrame_toLocal_zero, northMirror_zero]
    cases b
    · show (-1 : ℝ) * (2 * c - x 0 - c) = 1 * (x 0 - c)
      ring
    · show (1 : ℝ) * (2 * c - x 0 - c) = -1 * (x 0 - c)
      ring
  · show (sideFrame c (!b)).toLocal (northMirror c x) 1 = (sideFrame c b).toLocal x 1
    rw [sideFrame_toLocal_one, sideFrame_toLocal_one, northMirror_one]

/-- Mirrored frames send a local point to mirrored points. -/
theorem sideFrame_toGlobal (c : ℝ) (b : Bool) (u : P) :
    (sideFrame c (!b)).toGlobal u = northMirror c ((sideFrame c b).toGlobal u) := by
  have h := sideFrame_toLocal c b ((sideFrame c b).toGlobal u)
  rw [Frame.toLocal_toGlobal] at h
  calc (sideFrame c (!b)).toGlobal u
      = (sideFrame c (!b)).toGlobal
          ((sideFrame c (!b)).toLocal (northMirror c ((sideFrame c b).toGlobal u))) := by rw [h]
    _ = _ := Frame.toGlobal_toLocal _ _

/-! ## One synchronous round -/

variable {k : ℕ}

/-- The destination of robot `i`, in the global plane. -/
def aim (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (fr : Frame) (p : Config k)
    (i : Fin k) : P :=
  fr.toGlobal (prog.compute (F.map fr.toLocal) (viewAt fr p i)).2.2

/-- **Mirror partners have the same view.** -/
theorem viewAt_mirror {c : ℝ} {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i) {p : Config k}
    (hp : ∀ i, p (σ i) = northMirror c (p i)) (b : Bool) (i : Fin k) :
    viewAt (sideFrame c (!b)) p (σ i) = viewAt (sideFrame c b) p i := by
  have hseen : Multiplicity.observe .none (visiblePositions .unlimited (sideFrame c (!b)) p (σ i))
      = Multiplicity.observe .none (visiblePositions .unlimited (sideFrame c b) p i) := by
    simp only [Multiplicity.observe]
    ext x
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_visiblePositions, mem_visiblePositions]
    constructor
    · rintro ⟨j, h⟩
      refine ⟨σ j, ?_⟩
      rw [← h, ← sideFrame_toLocal, ← hp, hσ]
    · rintro ⟨j, h⟩
      exact ⟨σ j, by rw [hp, sideFrame_toLocal, h]⟩
  simp only [viewAt, hseen, hp i, sideFrame_toLocal]

/-- **Mirror partners have mirrored destinations.** -/
theorem aim_mirror (prog : PlaneProgram axes_k_epf k) {F : Multiset P} {c : ℝ}
    {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i) (hF : F.map (northMirror c) = F) {p : Config k}
    (hp : ∀ i, p (σ i) = northMirror c (p i)) (b : Bool) (i : Fin k) :
    aim prog F (sideFrame c (!b)) p (σ i) = northMirror c (aim prog F (sideFrame c b) p i) := by
  have hL : F.map (sideFrame c (!b)).toLocal = F.map (sideFrame c b).toLocal := by
    conv_lhs => rw [← hF]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => sideFrame_toLocal c b x
  unfold aim
  rw [viewAt_mirror hσ hp, hL, sideFrame_toGlobal]

/-- The adversary's choice: the frames by side, every move ending at its destination. -/
def sideAdv (c : ℝ) (side : Fin k → Bool) : PlaneAdv k :=
  ⟨fun i => sideFrame c (side i), fun _ => 1⟩

/-- The configurations of the synchronous execution. -/
def syncConf (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (c : ℝ) (side : Fin k → Bool)
    (c₀ : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)
  | 0 => c₀
  | t + 1 => stepW (prog.landmarkAlgorithm axes_k_epf F) (landmarkPaths axes_k_epf prog F)
      Set.univ (sideAdv c side) (syncConf prog F c side c₀ t)

/-- The **synchronous execution**: every robot is active in every round. -/
def syncExec (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (c : ℝ) (side : Fin k → Bool)
    (c₀ : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    WExecution (PlaneAlgo.system axes_k_epf (prog.at F)) (prog.landmarkAlgorithm axes_k_epf F)
      (landmarkPaths axes_k_epf prog F) where
  conf := syncConf prog F c side c₀
  sched := fun _ => Set.univ
  adv := fun _ => sideAdv c side
  step_eq := fun _ => rfl

/-- The positions of a configuration. -/
def places {prog : PlaneProgram axes_k_epf k} {F : Multiset P}
    (cf : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    Config k := fun i => (cf i).1.1

/-- In a synchronous round every robot reaches its destination. -/
theorem places_step (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (c : ℝ)
    (side : Fin k → Bool)
    (cf : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory))
    (i : Fin k) :
    places (stepW (prog.landmarkAlgorithm axes_k_epf F) (landmarkPaths axes_k_epf prog F)
      Set.univ (sideAdv c side) cf) i = aim prog F (sideFrame c (side i)) (places cf) i := by
  have h : places (stepW (prog.landmarkAlgorithm axes_k_epf F) (landmarkPaths axes_k_epf prog F)
      Set.univ (sideAdv c side) cf) i =
      stopPoint (places cf i) (aim prog F (sideFrame c (side i)) (places cf) i) 1 1 := by
    simp only [places, stepW, Set.mem_univ, ite_true]
    rfl
  rw [h]
  simp [stopPoint]

/-- **The configuration stays mirror-symmetric.** -/
theorem syncConf_mirror (prog : PlaneProgram axes_k_epf k) {F : Multiset P} {c : ℝ}
    {side : Fin k → Bool} {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i)
    (hside : ∀ i, side (σ i) = !(side i)) (hF : F.map (northMirror c) = F)
    (c₀ : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory))
    (h₀ : ∀ i, places c₀ (σ i) = northMirror c (places c₀ i)) (t : ℕ) (i : Fin k) :
    places (syncConf prog F c side c₀ t) (σ i) =
      northMirror c (places (syncConf prog F c side c₀ t) i) := by
  induction t generalizing i with
  | zero => exact h₀ i
  | succ t ih =>
    show places (stepW _ _ _ _ _) (σ i) = northMirror c (places (stepW _ _ _ _ _) i)
    rw [places_step, places_step, hside, aim_mirror prog hσ hF ih]

/-! ## The count at a fixed point of the axis -/

/-- In a mirror-symmetric configuration an **even** number of robots stands at a point of the
axis. -/
theorem even_robotsAt {c : ℝ} {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i)
    (hne : ∀ i, σ i ≠ i) {p : Config k} (hp : ∀ i, p (σ i) = northMirror c (p i)) {q : P}
    (hq : q 0 = c) : Even (robotsAt p q) := by
  classical
  have hqq : northMirror c q = q := by
    ext m
    fin_cases m
    · show northMirror c q 0 = q 0
      rw [northMirror_zero, hq]; ring
    · exact northMirror_one c q
  have hsum : ∑ _i ∈ Finset.univ.filter (fun i => p i = q), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => σ i) (fun _ _ => by decide) (fun i _ _ => hne i)
      (fun i hi => ?_) (fun i _ => hσ i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hp, hi, hqq]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at hsum
  unfold robotsAt
  convert hsum

/-! ## The impossibility on the class -/

/-- No program of the team of the instance solves an instance of the excluded class, in the
event branch of the model. -/
theorem not_landmark_solves (w : PlaneWorld) (hinj : Function.Injective w.2.start)
    (hnd : w.2.pattern.Nodup) (hpos : 0 < w.1) (hw : IsI5Odd w)
    (prog : PlaneProgram axes_k_epf w.1) :
    ¬ (parts_k_epf.landmarkEvents axes_k_epf).solves w.1 prog w := by
  intro hsol
  obtain ⟨c, hR, hF, hoff, ⟨q, hqF, hq⟩, hodd⟩ := hw
  choose σ hσm using hR
  have hσ : ∀ i, σ (σ i) = i := fun i => hinj (by rw [hσm, hσm, northMirror_invol])
  have hne : ∀ i, σ i ≠ i := by
    intro i h
    have h0 := hσm i
    rw [h] at h0
    have h1 := congrArg (fun x : P => x 0) h0
    simp only [northMirror_zero] at h1
    exact hoff i (by linarith)
  let side : Fin w.1 → Bool := fun i => decide (c < w.2.start i 0)
  have hside : ∀ i, side (σ i) = !(side i) := by
    intro i
    have h1 := hoff i
    simp only [side, hσm, northMirror_zero]
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [decide_eq_true (by linarith), decide_eq_false (by linarith)]; rfl
    · rw [decide_eq_false (by linarith), decide_eq_true h]; rfl
  let c₀ := PlaneInstance.initialConf axes_k_epf (prog.at w.2.pattern) rfl w.2
  let e := syncExec prog w.2.pattern c side c₀
  let r : LandmarkEventRun axes_k_epf prog w.2.pattern := e.run
  let d : LandmarkEventCrash r := ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩
  have hfair : r.Fair := e.run_fair hpos fun i T => ⟨T, le_rfl, Set.mem_univ i⟩
  have hnohalt : ∀ i t, ¬ r.HaltsAt t i := fun i t h => Bool.false_ne_true h.1
  have hadm : parts_k_epf.landmarkEventAdmitted axes_k_epf c₀ r d := by
    refine ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ _ T => hfair i T,
      fun i t h => absurd h (hnohalt i t)⟩
    exact fun m i => sideFrame_mem c (side i)
  have hgoal : Goal (w.2.pattern.toFinset) r.posAt := hsol rfl r d hadm
  obtain ⟨T, ⟨-, hcount⟩, hstay⟩ := goal_iff_validPartition.1 hgoal
  have hT : T ≤ 3 * w.1 * T := by nlinarith
  have hposT : r.posAt T = places (syncConf prog w.2.pattern c side c₀ T) := by
    rw [← hstay _ hT]
    funext i
    exact congrFun (congrArg (fun s i => (s i).1) (e.run_seen hpos T)) i
  have heven : Even (robotsAt (r.posAt T) q) := by
    rw [hposT]
    exact even_robotsAt hσ hne (syncConf_mirror prog hσ hside hF c₀ hσm T) hq
  rw [hcount q (Multiset.mem_toFinset.2 hqF), Multiset.toFinset_card_of_nodup hnd] at heven
  exact (Nat.not_even_iff_odd.2 hodd) heven

/-- **`k`-EPF is unsolvable on the excluded class** (the criterion of [Bhagat2021kCircle],
Theorem 1, p. 6, for `k`-EPF in the generated model): no program solves any admitted instance
whose start is in `I5` with an odd group size. -/
theorem not_solves_of_isI5Odd (u : model_k_epf.Algo) (w : model_k_epf.World)
    (hw : IsI5Odd w.1) : ¬ model_k_epf.Solves u w := by
  intro h
  obtain ⟨hteam, -, hinj, hnd, -, -, hpos⟩ := w.2
  have h' : (composeLandmark axes_k_epf goal_k_epf parts_k_epf).Solves
      ⟨w.1.1, u.1.run w.1.1, u.2 w.1.1 hteam⟩ w :=
    Eq.mp (congrArg (fun a => (composeLandmark axes_k_epf goal_k_epf parts_k_epf).Solves a w)
      (uniformRun_of_ok (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl) u hteam)) h
  exact not_landmark_solves w.1 hinj hnd hpos hw _
    ((composeLandmark_solves_iff axes_k_epf goal_k_epf parts_k_epf none ⟨rfl, rfl⟩ _ w).1 h').2

/-! ## An admitted instance of the class -/

/-- The start of the counterexample: two robots, at `(-1, 0)` and `(1, 0)`. -/
def mirrorStart : Config 2 := ![!₂[-1, 0], !₂[1, 0]]

/-- The fixed points of the counterexample: `(0, 0)` and `(0, 1)`. -/
def axisPattern : Multiset P := (!₂[0, 0] : P) ::ₘ {(!₂[0, 1] : P)}

/-- `mirrorStart` is injective: the two robots start at distinct points, `(-1, 0)` and `(1, 0)`, distinguished by their first coordinates. -/
theorem mirrorStart_injective : Function.Injective mirrorStart := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  fin_cases i <;> fin_cases j <;> simp [mirrorStart] at h0 ⊢ <;> norm_num at h0

/-- The fixed-point multiset `axisPattern` has no repetitions: its two points, `(0, 0)` and `(0, 1)`, differ in their second coordinates. -/
theorem axisPattern_nodup : axisPattern.Nodup := by
  refine Multiset.nodup_cons.2 ⟨fun h => ?_, Multiset.nodup_singleton _⟩
  have h1 := congrArg (fun x : P => x 1) (Multiset.mem_singleton.1 h)
  simp at h1

/-- The start `mirrorStart` is symmetric about the vertical line `x = 0`: for every robot `i` there is a robot `j` whose start is `northMirror 0 (mirrorStart i)`, its mirror partner across that line. -/
theorem mirrorStart_symm : ∀ i, ∃ j, mirrorStart j = northMirror 0 (mirrorStart i) := by
  intro i
  fin_cases i
  · exact ⟨1, by ext m; fin_cases m <;> simp [mirrorStart, northMirror]⟩
  · exact ⟨0, by ext m; fin_cases m <;> simp [mirrorStart, northMirror]⟩

/-- No robot of `mirrorStart` lies on the vertical line `x = 0`: for every `i`, the first coordinate `mirrorStart i 0` is different from `0`. -/
theorem mirrorStart_off : ∀ i, mirrorStart i 0 ≠ 0 := by
  intro i
  fin_cases i <;> simp [mirrorStart]

/-- The **instance of the counterexample**, admitted by the model. -/
def mirrorWorld : model_k_epf.World :=
  ⟨⟨2, ⟨mirrorStart, axisPattern⟩⟩, by
    refine ⟨?_, trivial, mirrorStart_injective, axisPattern_nodup, ?_, ?_, ?_⟩
    · show MobilityMatters.Problems.GatherAny 2
      simp [MobilityMatters.Problems.GatherAny]
    all_goals simp [axisPattern]⟩

/-- The counterexample world `mirrorWorld` is in the excluded class `IsI5Odd`, with axis `x = 0`: its starts are mirror-symmetric, `axisPattern` is fixed by `northMirror 0`, no start lies on the axis, `(0, 0)` is a fixed point on it, and the group size `2 / Multiset.card axisPattern` is odd. -/
theorem mirrorWorld_isI5Odd : IsI5Odd mirrorWorld.1 := by
  refine ⟨0, mirrorStart_symm, ?_, mirrorStart_off, ⟨!₂[0, 0], ?_, by simp⟩, ?_⟩
  · show axisPattern.map (northMirror 0) = axisPattern
    simp [axisPattern, northMirror]
  · show (!₂[0, 0] : P) ∈ axisPattern
    simp [axisPattern]
  · show Odd (2 / Multiset.card axisPattern)
    simp [axisPattern]

/-- Every program is run on the instance of the counterexample. -/
theorem admits_mirrorWorld (u : model_k_epf.Algo) : model_k_epf.admits u mirrorWorld := by
  exact congrArg Sigma.fst (uniformRun_of_ok
    (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl) u mirrorWorld.2.1)

/-- **No program solves every admitted instance**, with any number of colours. -/
theorem no_universal_solver (u : model_k_epf.Algo) :
    ¬ ∀ w : model_k_epf.World, model_k_epf.admits u w → model_k_epf.Solves u w :=
  fun h => not_solves_of_isI5Odd u mirrorWorld mirrorWorld_isI5Odd
    (h mirrorWorld (admits_mirrorWorld u))

/-! ## The two rows, read over every start -/

/-- **The result row is false over every start**: that reading omits the hypothesis of
[Bhagat2021kCircle], Theorem 4 (p. 23), that the start does not satisfy the unsolvability
criterion of Theorem 1. -/
theorem every_start_result_false :
    ¬ Claims.partitioning_plane.obligation_Bhagat2021kCircle_k_epf_0 (M := model_k_epf)
      (hassumptions := model_k_epf_assumptions) (ι := Unit) (instances := fun _ _ => True) := by
  intro h
  obtain ⟨u, -, -, -, -, -, h⟩ := h ()
  exact no_universal_solver u fun w hw => h w hw trivial

/-- **The optimality row is false over every start**, for the same reason: it asks for a program
that solves every admitted instance. -/
theorem every_start_colours_false :
    ¬ Claims.partitioning_plane.obligation_optimal_colours_k_epf (M := model_k_epf)
      (hassumptions := model_k_epf_assumptions) (ι := Unit) (instances := fun _ _ => True) := by
  intro h
  obtain ⟨u, -, -, -, -, -, h⟩ := h ()
  exact no_universal_solver u fun w hw => h w hw trivial

/-! ## An admitted instance of the class of the rows -/

/-- An admitted instance **outside** the excluded class: the two robots of `mirrorStart` and one
fixed point, so that the group size is two. -/
def evenWorld : model_k_epf.World :=
  ⟨⟨2, ⟨mirrorStart, {(!₂[0, 0] : P)}⟩⟩, by
    refine ⟨?_, trivial, mirrorStart_injective, Multiset.nodup_singleton _, ?_, ?_, ?_⟩
    · show MobilityMatters.Problems.GatherAny 2
      simp [MobilityMatters.Problems.GatherAny]
    all_goals simp⟩

/-- `evenWorld` is outside the excluded class: its group size is even. -/
theorem evenWorld_not_isI5Odd : ¬ IsI5Odd evenWorld.1 := by
  rintro ⟨c, -, -, -, -, hodd⟩
  have h : Odd (2 / Multiset.card ({(!₂[0, 0] : P)} : Multiset P)) := hodd
  simp at h
  exact absurd h (by decide)

/-- The group size of `evenWorld` is two. -/
theorem evenWorld_group : evenWorld.1.1 / Multiset.card evenWorld.1.2.pattern = 2 := by
  show 2 / Multiset.card ({(!₂[0, 0] : P)} : Multiset P) = 2
  simp

/-- Some program admits `evenWorld`. -/
theorem admits_evenWorld (u : model_k_epf.Algo) : model_k_epf.admits u evenWorld := by
  exact congrArg Sigma.fst (uniformRun_of_ok
    (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl) u evenWorld.2.1)

/-- Some program of the model: the robots never move. -/
def someProgram : model_k_epf.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_k_epf 2)),
    parts_k_epf.uniform_admissible axes_k_epf goal_k_epf rfl _⟩

/-- The class of the result row has an admitted instance. -/
theorem obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited :
    Claims.partitioning_plane.obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited :=
  ⟨⟨2, two_pos⟩, someProgram, evenWorld, admits_evenWorld _, evenWorld_not_isI5Odd, evenWorld_group⟩

/-- The class of the optimality row has an admitted instance. -/
theorem obligation_optimal_colours_k_epf_at_model_inhabited :
    Claims.partitioning_plane.obligation_optimal_colours_k_epf_at_model_inhabited :=
  ⟨⟨2, two_pos⟩, someProgram, evenWorld, admits_evenWorld _, evenWorld_not_isI5Odd, evenWorld_group⟩

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf
