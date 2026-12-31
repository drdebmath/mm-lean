module

public import MobilityMatters.Formalization.Bound.PartitioningPlane.KEpf
public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Shared
public import MobilityMatters.Assemble.Plane.Symmetry
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Exact `k`-point formation needs the group size: no program solves every group size

Hub task #7060, after #302 (audit), #724 (model) and #6097 (`Rows/KEpf.lean`).  The two rows asked
for one program that solves `k`-EPF from every admitted start outside the class `IsI5Odd`, the
exclusion of [Bhagat2021kCircle] Theorem 4 (p. 23).  In the generated model no program does.
Since 25 Dec 2026 the rows ask for one program for each group size `n / |F|`, which the algorithm of
the paper reads.  This file refutes the former reading only; the rows are
proved in `Rows/KEpf/Solver.lean` (#7084).

| source | Lean name | status |
|---|---|---|
| `obligation_Bhagat2021kCircle_k_epf_0` with one program for all group sizes | `uniform_result_false` | REFUTED in the model |
| `obligation_optimal_colours_k_epf` with one program for all group sizes | `uniform_colours_false` | REFUTED in the model |
| no program solves every admitted instance outside `IsI5Odd` | `not_solvesClass` | PROVED (a fact about the model) |
| [Bhagat2021kCircle] Theorem 4 (p. 23), for robots that know the group size | -- | PROVED in `Rows/KEpf/Solver.lean` (#7084), by another program; Algorithm-k-epf NOT FORMALISED |

**What the model withholds.**  The program is uniform: it receives neither the team size nor the
group size, and with `multiplicity := .none` it sees only the *set* of occupied points.  So it
cannot tell a team of eight with robots standing together from a team of four on the same points.
The paper's algorithm uses the group size `k` (its `k` is `n / |F|` here): a circle is saturated
when it "contains exactly k robots" (p. 5), and Property 1 (p. 23) asks for "at most k robots"
near each fixed point.  The refutation therefore **does not contradict the paper**; it says that the
model lacks an input that the paper's algorithm reads.

**The argument.**  The fixed points are `f = (0, 0)` and `g = (0, 1)`, both on the axis `x = 0`.
1. Eight robots start in four mirror pairs off the axis (group size four, which is even, so the
   start is in the class of the rows).  One pair is active per round, with mirrored frames and full
   moves, so the configuration stays symmetric (`pairRun_partner`).
2. Take the last round before the first partition.  Its pair moves to one fixed point, say `g`;
   the other fixed point `f` already holds four robots and `g` holds two.  The pair was not at a
   fixed point, since with exactly `f` and `g` occupied every robot stays (`dest_stay`).
3. If the pair stood at two mirrored points, four points are occupied.  If it stood at one point,
   the adversary activates one robot of the pair and stops it on its way; again four points are
   occupied.  (The stop needs a path longer than the least distance of a non-rigid move, so the
   world is scaled up; frames have their own unit, and the run is the same at every scale.)
4. Those four points are also a start of four robots (group size two, again in the class).  The
   synchronous run of the four robots puts two of them at each fixed point.  The eight robots,
   moved in groups, follow the same run (`no_win_four`), so the four robots that stood together at
   `f` end with at least one more: five robots at a fixed point instead of four.

**Reading notes.**
* The runs used are runs of rounds, which are admitted ASYNC runs; every frame keeps North.
* The number of colours plays no part: the variant's robots are oblivious and carry no light.
* `Rows/KEpf.lean`, the earlier file on the same two rows, is not imported (import budget; it is a
  proof file).  Its small facts on views, frames and `northMirror` are restated here, privately or
  for the axis `x = 0` only.
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Part2

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.PartitioningPlane.Models

noncomputable section

/-! ## The world of the fixed points, the frames and the views -/

/-- The two fixed points, `(0, 0)` and `(0, 1)`. -/
def axisPattern : Multiset P := (!₂[0, 0] : P) ::ₘ {(!₂[0, 1] : P)}

/-- The two fixed points are distinct. -/
theorem axisPattern_nodup : axisPattern.Nodup := by
  refine Multiset.nodup_cons.2 ⟨fun h => ?_, Multiset.nodup_singleton _⟩
  have h1 := congrArg (fun x : P => x 1) (Multiset.mem_singleton.1 h)
  simp at h1

private theorem northMirror_zero (c : ℝ) (x : P) : northMirror c x 0 = 2 * c - x 0 := by
  simp [northMirror]

private theorem northMirror_one (c : ℝ) (x : P) : northMirror c x 1 = x 1 := by
  simp [northMirror]

private theorem northMirror_invol (c : ℝ) (x : P) : northMirror c (northMirror c x) = x := by
  ext m
  fin_cases m <;> simp [northMirror]

/-- The frame with its origin at `(0, 0)`, the unit of the plane, North kept, and East kept
(`false`) or reversed (`true`). -/
def baseFrame (b : Bool) : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := !![if b then -1 else 1, 0; 0, 1]
  orthogonal := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Mirrored frames give mirrored points the same local coordinates. -/
theorem baseFrame_toLocal (b : Bool) (x : P) :
    (baseFrame (!b)).toLocal (northMirror 0 x) = (baseFrame b).toLocal x := by
  ext m
  fin_cases m <;> cases b <;>
    simp [Frame.toLocal, baseFrame, northMirror, Matrix.vecHead, Matrix.vecTail]

/-- Mirrored frames send a local point to mirrored points. -/
theorem baseFrame_toGlobal (b : Bool) (v : P) :
    (baseFrame (!b)).toGlobal v = northMirror 0 ((baseFrame b).toGlobal v) := by
  have h := baseFrame_toLocal b ((baseFrame b).toGlobal v)
  rw [Frame.toLocal_toGlobal] at h
  calc (baseFrame (!b)).toGlobal v
      = (baseFrame (!b)).toGlobal
          ((baseFrame (!b)).toLocal (northMirror 0 ((baseFrame b).toGlobal v))) := by rw [h]
    _ = _ := Frame.toGlobal_toLocal _ _

/-- The engine's destination of robot `i`, in the global plane. -/
def aim {k : ℕ} (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (fr : Frame) (p : Config k)
    (i : Fin k) : P :=
  fr.toGlobal (prog.compute (F.map fr.toLocal) (viewAt fr p i)).2.2

/-- The positions of a configuration. -/
def places {k : ℕ} {prog : PlaneProgram axes_k_epf k} {F : Multiset P}
    (cf : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    Config k := fun i => (cf i).1.1

/-! ## The destination as a function of the support -/

/-- The destination of a robot at `x` that sees the set of occupied points `S`, in the frame
`baseFrame b`.  The team size is not an argument: the program does not receive it. -/
def dest (u : PlaneUniformProgram axes_k_epf) (b : Bool) (S : Finset P) (x : P) : P :=
  (baseFrame b).toGlobal (u.compute (axisPattern.map (baseFrame b).toLocal)
    (⟨(baseFrame b).toLocal x,
      Multiplicity.observe .none (S.val.map (baseFrame b).toLocal)⟩ : View .none)).2.2

/-- The frame `baseFrame b` with the unit of length `l`. -/
def unitFrame (l : ℝ) (hl : 0 < l) (b : Bool) : Frame where
  origin := (baseFrame b).origin
  scale := l⁻¹
  scale_pos := inv_pos.2 hl
  R := (baseFrame b).R
  orthogonal := (baseFrame b).orthogonal

/-- The scaled frame preserves the direction and orientation of the axis. -/
theorem unitFrame_mem (l : ℝ) (hl : 0 < l) (b : Bool) :
    (unitFrame l hl b).similarity ∈ Common.Plane.oneAxisFrames :=
  mem_oneAxisFrames_similarity.2 (by simp [unitFrame, baseFrame])

/-- A scaled point has, in the scaled frame, the local coordinates of the point. -/
theorem unitFrame_toLocal (l : ℝ) (hl : 0 < l) (b : Bool) (x : P) :
    (unitFrame l hl b).toLocal (l • x) = (baseFrame b).toLocal x := by
  have h := hl.ne'
  ext m
  fin_cases m <;> cases b <;>
    simp [Frame.toLocal, unitFrame, baseFrame, Matrix.vecHead, Matrix.vecTail] <;> field_simp

/-- A local point denotes, in the scaled frame, the scaled point. -/
theorem unitFrame_toGlobal (l : ℝ) (hl : 0 < l) (b : Bool) (v : P) :
    (unitFrame l hl b).toGlobal v = l • (baseFrame b).toGlobal v := by
  have h := unitFrame_toLocal l hl b ((baseFrame b).toGlobal v)
  rw [Frame.toLocal_toGlobal] at h
  calc (unitFrame l hl b).toGlobal v
      = (unitFrame l hl b).toGlobal
          ((unitFrame l hl b).toLocal (l • (baseFrame b).toGlobal v)) := by rw [h]
    _ = _ := Frame.toGlobal_toLocal _ _

variable {k : ℕ}

/-- The engine's destination, in the world scaled by `l`, is the scaled `dest`. -/
theorem aim_eq (u : PlaneUniformProgram axes_k_epf) (l : ℝ) (hl : 0 < l) (b : Bool)
    (p : Config k) (i : Fin k) :
    aim (u.run k) (axisPattern.map (l • ·)) (unitFrame l hl b) (fun j => l • p j) i =
      l • dest u b (Finset.univ.image p) (p i) := by
  have hF : (axisPattern.map (l • ·)).map (unitFrame l hl b).toLocal =
      axisPattern.map (baseFrame b).toLocal := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => unitFrame_toLocal l hl b x
  have hv : viewAt (unitFrame l hl b) (fun j => l • p j) i =
      ⟨(baseFrame b).toLocal (p i), Multiplicity.observe .none
        ((Finset.univ.image p).val.map (baseFrame b).toLocal)⟩ := by
    have hs : Multiplicity.observe .none
        (visiblePositions .unlimited (unitFrame l hl b) (fun j => l • p j) i) =
        Multiplicity.observe .none
          ((Finset.univ.image p).val.map (baseFrame b).toLocal) := by
      simp only [Multiplicity.observe]
      ext x
      rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_visiblePositions]
      simp [unitFrame_toLocal]
    simp only [viewAt, hs, unitFrame_toLocal]
  unfold aim
  rw [hF, hv, unitFrame_toGlobal]
  rfl

/-! ## Runs of rounds, up to scale -/

/-- One round in the world scaled by `l`: the robots of `act` move towards their destinations
and stop where the adversary's fractions `τ` say (at least one unit of the plane, or at the
destination); the others stay. -/
def StepR (u : PlaneUniformProgram axes_k_epf) (l : ℝ) (act : Set (Fin k)) (side : Fin k → Bool)
    (τ : Fin k → ℝ) (p p' : Config k) : Prop :=
  ∀ i, (i ∈ act → l • p' i = stopPoint (l • p i)
      (l • dest u (side i) (Finset.univ.image p) (p i)) (τ i) 1) ∧ (i ∉ act → p' i = p i)

/-- The two halves of the team stand at the two fixed points. -/
def Good (p : Config k) : Prop :=
  (∀ i, p i ∈ axisPattern) ∧ ∀ f ∈ axisPattern, robotsAt p f = k / 2

/-- From `p`, in the world scaled by `l`, every fair run of rounds ends in a partition. -/
def Wins (u : PlaneUniformProgram axes_k_epf) (l : ℝ) (p : Config k) : Prop :=
  ∀ (q : ℕ → Config k) (act : ℕ → Set (Fin k)) (side : ℕ → Fin k → Bool) (τ : ℕ → Fin k → ℝ),
    q 0 = p → (∀ t, StepR u l (act t) (side t) (τ t) (q t) (q (t + 1))) →
    (∀ i T, ∃ t ≥ T, i ∈ act t) → ∃ T, (∀ t ≥ T, q t = q T) ∧ Good (q T)

/-- What wins from `p` wins from every configuration one round after `p`. -/
theorem Wins.step {u : PlaneUniformProgram axes_k_epf} {l : ℝ} {p p' : Config k}
    (h : Wins u l p) {act : Set (Fin k)} {side : Fin k → Bool} {τ : Fin k → ℝ}
    (hs : StepR u l act side τ p p') : Wins u l p' := by
  intro q A B C h0 hq hfair
  obtain ⟨T, hT, hG⟩ := h (fun t => Nat.casesOn t p q) (fun t => Nat.casesOn t act A)
    (fun t => Nat.casesOn t side B) (fun t => Nat.casesOn t τ C) rfl
    (fun t => by
      cases t with
      | zero => show StepR u l act side τ p (q 0); rw [h0]; exact hs
      | succ t => exact hq t)
    (fun i T => by
      obtain ⟨t, ht, hi⟩ := hfair i T
      exact ⟨t + 1, by omega, hi⟩)
  have h1 : q T = (Nat.casesOn T p q : Config k) := hT (T + 1) (by omega)
  refine ⟨T, fun t ht => ?_, by rw [h1]; exact hG⟩
  have h2 : q t = (Nat.casesOn T p q : Config k) := hT (t + 1) (by omega)
  rw [h1, h2]

/-- The configurations of the engine's rounds with arbitrary activations and choices. -/
def genConf (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (act : ℕ → Set (Fin k))
    (adv : ℕ → PlaneAdv k)
    (c₀ : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)
  | 0 => c₀
  | t + 1 => stepW (prog.landmarkAlgorithm axes_k_epf F) (landmarkPaths axes_k_epf prog F)
      (act t) (adv t) (genConf prog F act adv c₀ t)

/-- The execution of those rounds. -/
def genExec (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (act : ℕ → Set (Fin k))
    (adv : ℕ → PlaneAdv k)
    (c₀ : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory)) :
    WExecution (PlaneAlgo.system axes_k_epf (prog.at F)) (prog.landmarkAlgorithm axes_k_epf F)
      (landmarkPaths axes_k_epf prog F) where
  conf := genConf prog F act adv c₀
  sched := act
  adv := adv
  step_eq := fun _ => rfl

/-- The engine's round on the positions. -/
theorem places_stepW (prog : PlaneProgram axes_k_epf k) (F : Multiset P) (act : Set (Fin k))
    (adv : PlaneAdv k)
    (cf : Configuration (PlaneAlgo.system axes_k_epf (prog.at F)) (planeState axes_k_epf.memory))
    (i : Fin k) :
    (i ∈ act → places (stepW (prog.landmarkAlgorithm axes_k_epf F)
      (landmarkPaths axes_k_epf prog F) act adv cf) i =
        stopPoint (places cf i) (aim prog F (adv.frames i) (places cf) i) (adv.travel i) 1) ∧
    (i ∉ act → places (stepW (prog.landmarkAlgorithm axes_k_epf F)
      (landmarkPaths axes_k_epf prog F) act adv cf) i = places cf i) := by
  constructor
  · intro h
    simp only [places, stepW, h, ite_true]
    rfl
  · intro h
    simp only [places, stepW, h, ite_false]
    rfl

/-- Scaling keeps the number of robots at a point. -/
theorem robotsAt_smul {l : ℝ} (hl : 0 < l) (p : Config k) (f : P) :
    robotsAt (fun i => l • p i) (l • f) = robotsAt p f := by
  unfold robotsAt
  congr 1
  ext i
  simp [smul_right_injective P hl.ne' |>.eq_iff]

/-- The two rows' hypothesis on a program. -/
def SolvesClass (u : model_k_epf.Algo) : Prop :=
  ∀ w : model_k_epf.World, model_k_epf.admits u w → ¬ IsI5Odd w.1 → model_k_epf.Solves u w

/-- A program that solves the class wins from every distinct start of an even group size, in the
world of the two fixed points `axisPattern` at every scale. -/
theorem wins_start {u : model_k_epf.Algo} (hu : SolvesClass u) (hk : 2 ≤ k) (hdvd : 2 ∣ k)
    (hev : ¬ Odd (k / 2)) {l : ℝ} (hl : 0 < l) {p : Config k} (hp : Function.Injective p) :
    Wins u.1 l p := by
  intro q act side τ h0 hstep hfair
  have hinj : Function.Injective (fun x : P => l • x) := smul_right_injective P hl.ne'
  have hcard : Multiset.card (axisPattern.map (l • ·)) = 2 := by simp [axisPattern]
  let w : model_k_epf.World :=
    ⟨⟨k, ⟨fun i => l • p i, axisPattern.map (l • ·)⟩⟩, by
      refine ⟨?_, trivial, hinj.comp hp, axisPattern_nodup.map hinj, ?_, ?_, ?_⟩
      · exact hk
      · show 0 < Multiset.card (axisPattern.map (l • ·))
        omega
      · show Multiset.card (axisPattern.map (l • ·)) ∣ k
        rw [hcard]; exact hdvd
      · show 0 < k
        omega⟩
  have hteam : TeamOk goal_k_epf.team k := w.2.1
  have hcls : ¬ IsI5Odd w.1 := by
    rintro ⟨c, -, -, -, -, hodd⟩
    apply hev
    have : Odd (k / Multiset.card (axisPattern.map (l • ·))) := hodd
    rwa [hcard] at this
  have hrun := uniformRun_of_ok
    (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl) u hteam
  have hS := hu w (congrArg Sigma.fst hrun) hcls
  have h' : (composeLandmark axes_k_epf goal_k_epf parts_k_epf).Solves
      ⟨k, u.1.run k, u.2 k hteam⟩ w :=
    Eq.mp (congrArg (fun a => (composeLandmark axes_k_epf goal_k_epf parts_k_epf).Solves a w)
      hrun) hS
  have hsol := ((composeLandmark_solves_iff axes_k_epf goal_k_epf parts_k_epf none
    ⟨rfl, rfl⟩ _ w).1 h').2
  let F : Multiset P := axisPattern.map (l • ·)
  let prog := u.1.run k
  let adv : ℕ → PlaneAdv k := fun t => ⟨fun i => unitFrame l hl (side t i), τ t⟩
  let c₀ := PlaneInstance.initialConf axes_k_epf (prog.at F) rfl w.1.2
  let e := genExec prog F act adv c₀
  let r : LandmarkEventRun axes_k_epf prog F := e.run
  let d : LandmarkEventCrash r := ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩
  have hpos : 0 < k := by omega
  have hrf : r.Fair := e.run_fair hpos hfair
  have hnohalt : ∀ i t, ¬ r.HaltsAt t i := fun i t h => Bool.false_ne_true h.1
  have hadm : parts_k_epf.landmarkEventAdmitted axes_k_epf c₀ r d := by
    refine ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ _ T => hrf i T,
      fun i t h => absurd h (hnohalt i t)⟩
    exact fun m i => unitFrame_mem l hl _
  have hgoal : Goal F.toFinset r.posAt := hsol rfl r d hadm
  have hplaces : ∀ t, places (genConf prog F act adv c₀ t) = fun i => l • q t i := by
    intro t
    induction t with
    | zero => rw [h0]; rfl
    | succ t ih =>
      funext i
      have hs := places_stepW prog F (act t) (adv t) (genConf prog F act adv c₀ t) i
      show places (stepW _ _ _ _ _) i = _
      by_cases hi : i ∈ act t
      · rw [hs.1 hi, ih, (hstep t i).1 hi]
        congr 1
        exact aim_eq u.1 l hl (side t i) (q t) i
      · rw [hs.2 hi, ih, (hstep t i).2 hi]
  have hposAt : ∀ t, r.posAt (3 * k * t) = fun i => l • q t i := by
    intro t
    rw [← hplaces t]
    funext i
    exact congrFun (congrArg (fun s i => (s i).1) (e.run_seen hpos t)) i
  obtain ⟨T, ⟨hmem, hcount⟩, hstay⟩ := goal_iff_validPartition.1 hgoal
  have hle : ∀ t ≥ T, 3 * k * t ≥ T := fun t ht => by nlinarith
  have hq : ∀ t ≥ T, (fun i => l • q t i) = r.posAt T := fun t ht => by
    rw [← hposAt t, hstay _ (hle t ht)]
  refine ⟨T, fun t ht => ?_, fun i => ?_, fun f hf => ?_⟩
  · funext i
    exact hinj (congrFun ((hq t ht).trans (hq T le_rfl).symm) i)
  · have h1 := hmem i
    rw [← hq T le_rfl, Multiset.mem_toFinset] at h1
    obtain ⟨y, hy, hyq⟩ := Multiset.mem_map.1 h1
    rwa [← hinj hyq]
  · have h1 := hcount (l • f) (Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hf))
    rw [← hq T le_rfl, robotsAt_smul hl,
      Multiset.toFinset_card_of_nodup (axisPattern_nodup.map hinj), hcard] at h1
    exact h1

/-! ## A support of four points -/

/-- The synchronous run with all the frames `baseFrame false` and full moves. -/
def syncRun (u : PlaneUniformProgram axes_k_epf) (p : Config k) : ℕ → Config k
  | 0 => p
  | t + 1 => fun i => dest u false (Finset.univ.image (syncRun u p t)) (syncRun u p t i)

/-- A full move ends at the destination. -/
theorem stopPoint_one (x y : P) : stopPoint x y 1 1 = y := by simp [stopPoint]

/-- **Four occupied points, one of them holding half of the eight robots: no win.**  The four
points are a start of four robots, whose synchronous run puts two of them at each fixed point.
Eight robots on the same points, moved in groups, follow the same run, so the half that stands
together gets company. -/
theorem no_win_four {u : model_k_epf.Algo} (hu : SolvesClass u) {l : ℝ} (hl : 0 < l)
    {p : Config 8} (hw : Wins u.1 l p) (hcard : (Finset.univ.image p).card = 4) {f : P}
    (hf : 4 ≤ robotsAt p f) : False := by
  classical
  let E := (Finset.univ.image p).equivFinOfCardEq hcard
  let h : Fin 8 → Fin 4 := fun i => E ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  let e : Config 4 := fun j => (E.symm j : P)
  have heh : ∀ i, e (h i) = p i := fun i => by simp [e, h]
  have he : Function.Injective e := Subtype.val_injective.comp E.symm.injective
  have hsurj : Function.Surjective h := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (E.symm j).2
    exact ⟨i, he ((heh i).trans hi)⟩
  have hsync : ∀ {n : ℕ} (q : Config n) (t : ℕ), StepR u.1 l Set.univ (fun _ => false)
      (fun _ => 1) (syncRun u.1 q t) (syncRun u.1 q (t + 1)) := by
    intro n q t i
    exact ⟨fun _ => by rw [stopPoint_one]; rfl, fun hi => absurd (Set.mem_univ i) hi⟩
  have hlift : ∀ t, syncRun u.1 p t = fun i => syncRun u.1 e t (h i) := by
    intro t
    induction t with
    | zero => funext i; exact (heh i).symm
    | succ t ih =>
      have him : Finset.univ.image (syncRun u.1 p t) = Finset.univ.image (syncRun u.1 e t) := by
        rw [ih]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨h i, hi⟩, fun ⟨j, hj⟩ => by
          obtain ⟨i, rfl⟩ := hsurj j
          exact ⟨i, hj⟩⟩
      funext i
      show dest u.1 false _ (syncRun u.1 p t i) = dest u.1 false _ (syncRun u.1 e t (h i))
      rw [him, ih]
  obtain ⟨T4, h4, g4⟩ := wins_start hu (k := 4) (by norm_num) (by norm_num) (by decide) hl he
    (syncRun u.1 e) (fun _ => Set.univ) (fun _ _ => false) (fun _ _ => 1) rfl (hsync e)
    (fun i T => ⟨T, le_rfl, Set.mem_univ i⟩)
  obtain ⟨T8, h8, g8⟩ := hw (syncRun u.1 p) (fun _ => Set.univ) (fun _ _ => false)
    (fun _ _ => 1) rfl (hsync p) (fun i T => ⟨T, le_rfl, Set.mem_univ i⟩)
  rw [← h4 (max T4 T8) (le_max_left _ _)] at g4
  rw [← h8 (max T4 T8) (le_max_right _ _), hlift] at g8
  generalize syncRun u.1 e (max T4 T8) = q at g4 g8
  have hne : (Finset.univ.filter fun i => p i = f).Nonempty := by
    rw [← Finset.card_pos]
    exact lt_of_lt_of_le (by norm_num) hf
  obtain ⟨i0, hi0⟩ := hne
  have hi0 : p i0 = f := by simpa using hi0
  have h2 := g4.2 _ (g4.1 (h i0))
  obtain ⟨j, hj, hj0⟩ : ∃ j, q j = q (h i0) ∧ j ≠ h i0 := by
    by_contra hcon
    push Not at hcon
    have : robotsAt q (q (h i0)) ≤ 1 := by
      unfold robotsAt
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [hcon a ha, hcon b hb]
    omega
  obtain ⟨i1, rfl⟩ := hsurj j
  have h5 := g8.2 _ (g4.1 (h i0))
  have hsub : insert i1 (Finset.univ.filter fun i => p i = f) ⊆
      Finset.univ.filter fun i => q (h i) = q (h i0) := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa using hj
    · have : h i = h i0 := he (by rw [heh, heh, hi0]; simpa using hi)
      simp [this]
  have hnot : i1 ∉ Finset.univ.filter fun i => p i = f := by
    intro hi
    exact hj0 (he (by rw [heh, heh, hi0]; simpa using hi))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  unfold robotsAt at h5 hf
  have hc' : (Finset.univ.filter fun i => p i = f).card + 1 ≤ 8 / 2 := by
    rw [← h5]; convert hc
  have hf' : 4 ≤ (Finset.univ.filter fun i => p i = f).card := by convert hf
  omega

/-! ## Eight robots in mirror pairs -/

/-- The mirror partner. -/
def partner (i : Fin 8) : Fin 8 := i + 4

/-- The side of a robot. -/
def sideOf (i : Fin 8) : Bool := decide (4 ≤ i.val)

/-- The pair active in round `t`. -/
def pairAt (t : ℕ) : Set (Fin 8) := {i | i.val % 4 = t % 4}

/-- The start: the points `(±1, 0)`, …, `(±4, 0)`. -/
def start8 : Config 8 := fun i =>
  !₂[if 4 ≤ i.val then (i.val : ℝ) - 3 else -((i.val : ℝ) + 1), 0]

/-- The partner of the partner is the robot itself. -/
theorem partner_partner : ∀ i, partner (partner i) = i := by decide
/-- Partners are on opposite sides. -/
theorem sideOf_partner : ∀ i, sideOf (partner i) = !(sideOf i) := by decide
/-- Partners are active in the same rounds. -/
theorem partner_mod : ∀ i, (partner i).val % 4 = i.val % 4 := by decide
/-- The robots active in the same rounds are partners. -/
theorem eq_or_partner : ∀ i j : Fin 8, i.val % 4 = j.val % 4 → i = j ∨ i = partner j := by decide

/-- The start is mirror-symmetric. -/
theorem start8_partner (i : Fin 8) : start8 (partner i) = northMirror 0 (start8 i) := by
  ext m
  fin_cases m
  · show start8 (partner i) 0 = northMirror 0 (start8 i) 0
    rw [northMirror_zero]
    fin_cases i <;> simp [start8, partner] <;> norm_num
  · show start8 (partner i) 1 = northMirror 0 (start8 i) 1
    rw [northMirror_one]
    simp [start8]

/-- The start is distinct. -/
theorem start8_injective : Function.Injective start8 := by
  intro i j h
  have h0 : start8 i 0 = start8 j 0 := by rw [h]
  fin_cases i <;> fin_cases j <;> simp [start8] at h0 ⊢ <;> norm_num at h0

/-- No robot starts at a fixed point. -/
theorem start8_off (i : Fin 8) : start8 i ∉ axisPattern := by
  intro h
  have h0 : start8 i 0 = 0 := by
    simp only [axisPattern, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with h | h <;> rw [h] <;> simp
  fin_cases i <;> simp [start8] at h0 <;> norm_num at h0

/-- The fixed points are on the axis. -/
theorem mirror_fixed {f : P} (hf : f ∈ axisPattern) : northMirror 0 f = f := by
  simp only [axisPattern, Multiset.mem_cons, Multiset.mem_singleton] at hf
  ext m
  fin_cases m
  · show northMirror 0 f 0 = f 0
    rw [northMirror_zero]
    rcases hf with rfl | rfl <;> simp
  · exact northMirror_one 0 f

/-- Mirrored robots with mirrored frames, on a mirror-symmetric support, have mirrored
destinations. -/
theorem dest_mirror (u : PlaneUniformProgram axes_k_epf) (b : Bool) {S : Finset P}
    (hS : ∀ x ∈ S, northMirror 0 x ∈ S) (x : P) :
    dest u (!b) S (northMirror 0 x) = northMirror 0 (dest u b S x) := by
  have hL : axisPattern.map (baseFrame (!b)).toLocal =
      axisPattern.map (baseFrame b).toLocal := by
    refine Multiset.map_congr rfl fun f hf => ?_
    conv_lhs => rw [← mirror_fixed hf]
    exact baseFrame_toLocal b f
  have hO : Multiplicity.observe .none (S.val.map (baseFrame (!b)).toLocal) =
      Multiplicity.observe .none (S.val.map (baseFrame b).toLocal) := by
    simp only [Multiplicity.observe]
    ext y
    simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨northMirror 0 z, hS z hz, by rw [← baseFrame_toLocal, northMirror_invol]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨northMirror 0 z, hS z hz, baseFrame_toLocal b z⟩
  unfold dest
  rw [hL, hO, baseFrame_toLocal, baseFrame_toGlobal]

open Classical in
/-- The run of the eight robots: one mirror pair per round, full moves, mirrored frames. -/
def pairRun (u : PlaneUniformProgram axes_k_epf) : ℕ → Config 8
  | 0 => start8
  | t + 1 => fun i => if i ∈ pairAt t then
      dest u (sideOf i) (Finset.univ.image (pairRun u t)) (pairRun u t i) else pairRun u t i

/-- A robot of the active pair moves to its destination. -/
theorem pairRun_mem (u : PlaneUniformProgram axes_k_epf) {t : ℕ} {i : Fin 8} (h : i ∈ pairAt t) :
    pairRun u (t + 1) i =
      dest u (sideOf i) (Finset.univ.image (pairRun u t)) (pairRun u t i) := by
  simp [pairRun, h]

/-- The other robots stay. -/
theorem pairRun_not_mem (u : PlaneUniformProgram axes_k_epf) {t : ℕ} {i : Fin 8}
    (h : i ∉ pairAt t) : pairRun u (t + 1) i = pairRun u t i := by
  simp [pairRun, h]

/-- The run stays mirror-symmetric. -/
theorem pairRun_partner (u : PlaneUniformProgram axes_k_epf) (t : ℕ) (i : Fin 8) :
    pairRun u t (partner i) = northMirror 0 (pairRun u t i) := by
  induction t generalizing i with
  | zero => exact start8_partner i
  | succ t ih =>
    have hiff : partner i ∈ pairAt t ↔ i ∈ pairAt t := by
      show (partner i).val % 4 = _ ↔ i.val % 4 = _
      rw [partner_mod]
    by_cases hi : i ∈ pairAt t
    · rw [pairRun_mem u hi, pairRun_mem u (hiff.2 hi), sideOf_partner, ih]
      refine dest_mirror u _ (fun x hx => ?_) _
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨partner j, Finset.mem_univ _, ih j⟩
    · rw [pairRun_not_mem u hi, pairRun_not_mem u (fun h => hi (hiff.1 h)), ih]

/-- The run is a run of rounds at every scale. -/
theorem pairRun_step (u : PlaneUniformProgram axes_k_epf) (l : ℝ) (t : ℕ) :
    StepR u l (pairAt t) sideOf (fun _ => 1) (pairRun u t) (pairRun u (t + 1)) :=
  fun i => ⟨fun hi => by rw [stopPoint_one, pairRun_mem u hi], fun hi => pairRun_not_mem u hi⟩

/-- Every pair is active again and again. -/
theorem pairAt_fair (i : Fin 8) (T : ℕ) : ∃ t ≥ T, i ∈ pairAt t :=
  ⟨4 * T + i.val, by omega, by show i.val % 4 = _; omega⟩

/-- A program that solves the class wins from every configuration of the run, at every scale. -/
theorem wins_pairRun {u : model_k_epf.Algo} (hu : SolvesClass u) {l : ℝ} (hl : 0 < l) (t : ℕ) :
    Wins u.1 l (pairRun u.1 t) := by
  induction t with
  | zero => exact wins_start hu (by norm_num) (by norm_num) (by decide) hl start8_injective
  | succ t ih => exact ih.step (pairRun_step u.1 l t)

/-- In a partition of eight robots, both fixed points and no others are occupied. -/
theorem Good.image {p : Config 8} (h : Good p) :
    Finset.univ.image p = axisPattern.toFinset := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩; exact h.1 i
  · intro hx
    have h1 := h.2 x hx
    have h2 : 0 < robotsAt p x := by omega
    unfold robotsAt at h2
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h2
    exact ⟨i, by simpa using hi⟩

/-- **With exactly the two fixed points occupied, a robot at one of them stays**, in both frames
of the run. -/
theorem dest_stay {u : model_k_epf.Algo} (hu : SolvesClass u) (b : Bool) {f : P}
    (hf : f ∈ axisPattern) : dest u.1 b axisPattern.toFinset f = f := by
  obtain ⟨T, hT, hG⟩ := wins_pairRun hu one_pos 0 (pairRun u.1) pairAt (fun _ => sideOf)
    (fun _ _ => 1) rfl (pairRun_step u.1 1) pairAt_fair
  have key : ∀ i, pairRun u.1 T i = f → dest u.1 (sideOf i) axisPattern.toFinset f = f := by
    intro i hi
    obtain ⟨t, ht, hit⟩ := pairAt_fair i T
    have h1 := pairRun_mem u.1 hit
    rw [hT (t + 1) (by omega), hT t ht, hG.image, hi] at h1
    exact h1.symm
  have hx : f ∈ Finset.univ.image (pairRun u.1 T) := by
    rw [hG.image]; exact Multiset.mem_toFinset.2 hf
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
  by_cases hb : sideOf i = b
  · rw [← hb]; exact key i hi
  · have h1 := key (partner i) (by rw [pairRun_partner, hi, mirror_fixed hf])
    have h2 : sideOf (partner i) = b := by
      rw [sideOf_partner]; cases b <;> cases h : sideOf i <;> simp_all
    rwa [h2] at h1

/-! ## The refutation -/

/-- The other fixed point. -/
theorem exists_other {g : P} (hg : g ∈ axisPattern) :
    ∃ f ∈ axisPattern, f ≠ g ∧ ∀ x ∈ axisPattern, x = f ∨ x = g := by
  have hne : (!₂[0, 0] : P) ≠ !₂[0, 1] := by
    intro h
    have := congrArg (fun x : P => x 1) h
    simp at this
  simp only [axisPattern, Multiset.mem_cons, Multiset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl
  · exact ⟨_, Or.inr rfl, hne.symm, fun x hx => hx.symm⟩
  · exact ⟨_, Or.inl rfl, hne, fun x hx => hx⟩

/-- **No program solves every admitted instance outside the excluded class.** -/
theorem not_solvesClass (u : model_k_epf.Algo) : ¬ SolvesClass u := by
  classical
  intro hu
  have hex : ∃ T, Good (pairRun u.1 T) := by
    obtain ⟨T, -, hG⟩ := wins_pairRun hu one_pos 0 (pairRun u.1) pairAt (fun _ => sideOf)
      (fun _ _ => 1) rfl (pairRun_step u.1 1) pairAt_fair
    exact ⟨T, hG⟩
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h1 := Nat.find_spec hex
    rw [h0] at h1
    exact start8_off 0 (h1.1 0)
  have hG : Good (pairRun u.1 (s + 1)) := hs ▸ Nat.find_spec hex
  have hnG : ¬ Good (pairRun u.1 s) := Nat.find_min hex (by omega)
  let r : Fin 8 := ⟨s % 4, by omega⟩
  have hr : r ∈ pairAt s := by show s % 4 % 4 = s % 4; omega
  have hr' : partner r ∈ pairAt s := by
    show (partner r).val % 4 = _; rw [partner_mod]; exact hr
  have hrne : partner r ≠ r := by
    have : ∀ i, partner i ≠ i := by decide
    exact this r
  have hoth : ∀ i, i ≠ r → i ≠ partner r → pairRun u.1 (s + 1) i = pairRun u.1 s i := by
    intro i h1 h2
    refine pairRun_not_mem u.1 fun h => ?_
    have h3 : i.val % 4 = r.val % 4 := by
      have h4 : i.val % 4 = s % 4 := h
      have h5 : r.val % 4 = s % 4 := hr
      omega
    exact (eq_or_partner i r h3).elim h1 h2
  obtain ⟨g, hgdef⟩ : ∃ g, pairRun u.1 (s + 1) r = g := ⟨_, rfl⟩
  have hg : g ∈ axisPattern := hgdef ▸ hG.1 r
  have hg' : pairRun u.1 (s + 1) (partner r) = g := by
    rw [pairRun_partner, hgdef, mirror_fixed hg]
  obtain ⟨f, hf, hfg, hall⟩ := exists_other hg
  obtain ⟨z, hz⟩ : ∃ z, pairRun u.1 s r = z := ⟨_, rfl⟩
  have hz' : pairRun u.1 s (partner r) = northMirror 0 z := by rw [pairRun_partner, hz]
  -- the robots at `f` were there before the round
  have hfset : ∀ i, pairRun u.1 (s + 1) i = f →
      i ≠ r ∧ i ≠ partner r ∧ pairRun u.1 s i = f := by
    intro i hi
    have h1 : i ≠ r := by rintro rfl; exact hfg (hi.symm.trans hgdef)
    have h2 : i ≠ partner r := by rintro rfl; exact hfg (hi.symm.trans hg')
    exact ⟨h1, h2, by rw [← hoth i h1 h2, hi]⟩
  have hfcard : ∀ p : Config 8, (∀ i, i ≠ r → p i = pairRun u.1 s i) → 4 ≤ robotsAt p f := by
    intro p hp
    have h1 := hG.2 f hf
    unfold robotsAt at h1 ⊢
    have h2 : 8 / 2 = 4 := rfl
    rw [← h2, ← h1]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨h3, -, h4⟩ := hfset i hi
    rw [hp i h3, h4]
  obtain ⟨i1, hi1⟩ : ∃ i, pairRun u.1 (s + 1) i = f := by
    have h1 : f ∈ Finset.univ.image (pairRun u.1 (s + 1)) := by
      rw [hG.image]; exact Multiset.mem_toFinset.2 hf
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
    exact ⟨i, hi⟩
  obtain ⟨hi1r, -, hi1f⟩ := hfset i1 hi1
  -- a third robot stands at `g`, before the round too
  obtain ⟨i2, hi2r, hi2p, hi2⟩ : ∃ i, i ≠ r ∧ i ≠ partner r ∧ pairRun u.1 (s + 1) i = g := by
    by_contra hcon
    push Not at hcon
    have h1 := hG.2 g hg
    have h2 : robotsAt (pairRun u.1 (s + 1)) g ≤ ({r, partner r} : Finset (Fin 8)).card := by
      unfold robotsAt
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h3
      push Not at h3
      exact hcon i h3.1 h3.2 hi
    have h3 := Finset.card_le_two (a := r) (b := partner r)
    omega
  have hi2g : pairRun u.1 s i2 = g := by rw [← hoth i2 hi2r hi2p, hi2]
  -- the other robots stand at the fixed points
  have hrest : ∀ i, i ≠ r → i ≠ partner r → pairRun u.1 s i = f ∨ pairRun u.1 s i = g := by
    intro i h1 h2
    rw [← hoth i h1 h2]
    exact hall _ (hG.1 i)
  -- the pair was not at a fixed point
  have hzF : z ∉ axisPattern := by
    intro hzF
    have hz'' : pairRun u.1 s (partner r) = z := by rw [hz', mirror_fixed hzF]
    have him : Finset.univ.image (pairRun u.1 s) = axisPattern.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h1 : i = r
        · rw [h1, hz]; exact hzF
        by_cases h2 : i = partner r
        · rw [h2, hz'']; exact hzF
        rcases hrest i h1 h2 with h | h <;> rw [h] <;> assumption
      · intro hx
        rcases hall x hx with rfl | rfl
        · exact ⟨i1, hi1f⟩
        · exact ⟨i2, hi2g⟩
    have hzg : z = g := by
      rw [← hgdef, pairRun_mem u.1 hr, him, hz, dest_stay hu _ hzF]
    apply hnG
    have : pairRun u.1 s = pairRun u.1 (s + 1) := by
      funext i
      by_cases h1 : i = r
      · rw [h1, hz, hgdef, hzg]
      by_cases h2 : i = partner r
      · rw [h2, hz'', hg', hzg]
      exact (hoth i h1 h2).symm
    rw [this]; exact hG
  have hzf : z ≠ f := fun h => hzF (h ▸ hf)
  have hzg : z ≠ g := fun h => hzF (h ▸ hg)
  -- a configuration with the four points `f`, `g`, `x`, `y` occupied
  have hfour : ∀ (p : Config 8) (x y : P), (∀ i, i ≠ r → p i = pairRun u.1 s i) → p r = x →
      p (partner r) = y → x ≠ f → x ≠ g → y ≠ f → y ≠ g → x ≠ y →
      (Finset.univ.image p).card = 4 := by
    intro p x y hp hx hy h1 h2 h3 h4 h5
    have him : Finset.univ.image p = {f, g, x, y} := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h6 : i = r
        · rw [h6, hx]; simp
        by_cases h7 : i = partner r
        · rw [h7, hy]; simp
        rw [hp i h6]
        rcases hrest i h6 h7 with h | h <;> simp [h]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨i1, by rw [hp i1 hi1r, hi1f]⟩
        · exact ⟨i2, by rw [hp i2 hi2r, hi2g]⟩
        · exact ⟨r, hx⟩
        · exact ⟨partner r, hy⟩
    rw [him, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h5
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h2.symm, h4.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hfg, h1.symm, h3.symm⟩
  by_cases hm : northMirror 0 z = z
  · -- the pair stands together: stop one of the two robots on its way
    rw [hm] at hz'
    obtain ⟨τ, hτ1, hτ2, hτf⟩ : ∃ τ : ℝ, 1 / 3 ≤ τ ∧ τ ≤ 1 / 2 ∧ z + τ • (g - z) ≠ f := by
      by_cases h : z + (1 / 2 : ℝ) • (g - z) = f
      · refine ⟨1 / 3, le_rfl, by norm_num, fun h' => ?_⟩
        have h1 : ((1 / 2 : ℝ) - 1 / 3) • (g - z) = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact add_left_cancel (h.trans h'.symm)
        rcases smul_eq_zero.1 h1 with h2 | h2
        · norm_num at h2
        · exact hzg (sub_eq_zero.1 h2).symm
      · exact ⟨1 / 2, by norm_num, le_rfl, h⟩
    have hgz : g - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzg)
    have hd : 0 < dist z g := dist_pos.2 hzg
    have hl : 0 < 3 / dist z g := by positivity
    let p : Config 8 := Function.update (pairRun u.1 s) r (z + τ • (g - z))
    have hstep : StepR u.1 (3 / dist z g) {r} sideOf (fun _ => τ) (pairRun u.1 s) p := by
      intro i
      refine ⟨fun hi => ?_, fun hi => Function.update_of_ne hi _ _⟩
      obtain rfl : i = r := hi
      have h1 : dest u.1 (sideOf r) (Finset.univ.image (pairRun u.1 s)) (pairRun u.1 s r) = g := by
        rw [← pairRun_mem u.1 hr, hgdef]
      rw [h1, hz]
      have h2 : dist ((3 / dist z g) • z) ((3 / dist z g) • g) = 3 := by
        rw [dist_smul₀, Real.norm_of_nonneg hl.le]
        field_simp
      have h3 : p r = z + τ • (g - z) := Function.update_self _ _ _
      rw [h3]
      unfold stopPoint
      rw [dite_eq_right (by linarith), dite_eq_left ⟨by linarith, by rw [h2]; linarith⟩, smul_add,
        smul_comm, smul_sub]
    refine no_win_four hu hl ((wins_pairRun hu hl s).step hstep)
      (hfour p (z + τ • (g - z)) z (fun i hi => Function.update_of_ne hi _ _)
        (Function.update_self _ _ _) ?_ hτf ?_ hzf hzg ?_)
      (hfcard p fun i hi => Function.update_of_ne hi _ _)
    · rw [← hz']; exact Function.update_of_ne hrne _ _
    · intro h
      have h1 : (1 - τ) • (g - z) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact (eq_sub_of_add_eq' h).symm
      rcases smul_eq_zero.1 h1 with h2 | h2
      · linarith
      · exact hgz h2
    · intro h
      have h1 : τ • (g - z) = 0 := by simpa using h
      rcases smul_eq_zero.1 h1 with h2 | h2
      · linarith
      · exact hgz h2
  · -- the pair stands at two mirrored points
    have hmF : northMirror 0 z ∉ axisPattern := by
      intro h
      apply hm
      have h1 := mirror_fixed h
      rw [northMirror_invol] at h1
      exact h1.symm
    exact no_win_four hu one_pos (wins_pairRun hu one_pos s)
      (hfour _ z (northMirror 0 z) (fun _ _ => rfl) hz hz' hzf hzg (fun h => hmF (h ▸ hf))
        (fun h => hmF (h ▸ hg)) (Ne.symm hm))
      (hfcard _ fun _ _ => rfl)

/-- **The result row, read with one program for all group sizes, is false in the model.** -/
theorem uniform_result_false :
    ¬ Claims.partitioning_plane.obligation_Bhagat2021kCircle_k_epf_0 (M := model_k_epf)
      (hassumptions := model_k_epf_assumptions) (ι := Unit)
      (instances := fun _ w => ¬ IsI5Odd w.1) := by
  intro h
  obtain ⟨u, -, -, -, -, -, h⟩ := h ()
  exact not_solvesClass u h

/-- **The optimality row, read with one program for all group sizes, is false in the model**, for
the same reason. -/
theorem uniform_colours_false :
    ¬ Claims.partitioning_plane.obligation_optimal_colours_k_epf (M := model_k_epf)
      (hassumptions := model_k_epf_assumptions) (ι := Unit)
      (instances := fun _ w => ¬ IsI5Odd w.1) := by
  intro h
  obtain ⟨u, -, -, -, -, -, h⟩ := h ()
  exact not_solvesClass u h

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Part2
