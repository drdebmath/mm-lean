module

public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Survey.Gathering.Models.Assumptions.ByzantineFsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Gathering.ByzFsyncSafe

@[expose] public section

/-!
# Gathering, variant `byzantine_fsync`: the two rows over the generated model

Hub task #444 (rows of `gathering/byzantine_fsync` over `model_byzantine_fsync`), after the
accepted audit #254 (pilot of the plane engine; rulings of 19 and 20 Nov 2026, commit `eceae534`).

**The model** (`Models/ByzantineFsync.lean`): FSYNC, oblivious, anonymous, deterministic point
robots, common chirality (`frames = chirality`), strong multiplicity detection (a Look returns
the multiset of positions), unlimited visibility, non-rigid moves `.nonRigid 1`, Byzantine faults
with budget `f = 1`, teams `≥ 3`; the goal is that the correct robots (read from every fault
witness consistent with the run) meet at one point and stay there.

**The program.** The rows assert existence of a gathering program with no colours.
This proof uses a robust target for both team sizes. Every robot goes to `byzTarget` of the
multiset it sees. This is the point of the following safe set closest to the centroid of
the observed multiset (`ByzFsyncTarget.lean`):
* three robots: the **Thales set**, the points that see every pair of robots at a non-acute angle
  (the robot at a non-acute vertex, the middle robot of three collinear ones, or the orthocenter
  of an acute triangle);
* four robots or more: the **robust hull**, the intersection of the convex hulls of the
  configuration with one robot removed (nonempty by Helly, the role of `n ≥ 3f + 1` in
  [Agmon2006Fault] Thm 5.10).

**The proof.**
* The target is frame-equivariant (`byzTarget_equivariant`), so under FSYNC every correct robot
  moves towards the same global point (`step_position`), whatever the frames.
* With at most one faulty robot, two correct robots and the target lie in a convex set whose
  diameter is at most the span of the correct robots (`byzTarget_safe`), so the non-rigid moves
  contract the span by `δ = 1` per round down to `0` (`Plane.stopPoint_common_target_contraction`,
  in `gathers`); at span `0` the target is the common point and no correct robot moves.
* `byzAlgo_solves`: the program solves every admitted instance, for every fault set of at most
  one robot consistent with the run.

| source | Lean name | status |
|---|---|---|
| [Agmon2006Fault] §5, Thm 5.10 (`n ≥ 3f + 1`, specialized to `f = 1`, `n ≥ 4`) and Thm 5.3 (`n = 3`, `f = 1`) | `obligation_Agmon2006Fault_byzantine_fsync_0` | **PROVED** |
| Survey colour optimality (zero colours) | `obligation_optimal_colours_byzantine_fsync` | **PROVED** (the lower bound is `Nat.zero_le`) |

**Declared deviations of the audit used here.**
* The model fixes the fault budget at one Byzantine robot, specializing Thm 5.10 to `f = 1`.
* PE1 (unrestricted starts): faithful here (audit ruling item 6); the program works from every
  start, multiplicity points included.
* `.nonRigid 1` with the variable unit (#45): the contraction is by one unit per round.
  The audit reads this as the paper's positive minimum travel distance after rescaling.
* `frames = chirality`, `multiplicity = strong` (generator overrides of #254): the program reads
  the multiset. Target equivariance holds for every similarity, including reflections.
* PE2: the admissible teams have at least three robots. The model's size counts distinct start
  points, while the proof uses the team cardinality. The row's non-vacuity witness
  `worldDistinct3` has three robots at pairwise distinct points, so it does not rest on PE2.

The finite-time proof uses an integer threshold at least the sum of initial pairwise
distances. The survey's time optimality remains open.
-/

namespace MobilityMatters.Survey.Gathering.RowsByzantineFsync

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.ByzFsyncTarget

noncomputable section

/-- The program: go to the robust target of the multiset seen. -/
def byzCompute (v : planeView .strong .none 1 0) : Unit × Unit × P :=
  ((), (), byzTarget (Finsupp.toMultiset v.seen))

def byzAlgo0 : PlaneAlgo axes_byzantine_fsync 0 where
  c := 1 -- one light state, i.e. no colour (`byzAlgo_colours`: `coloursAt = 0`)
  init := ()
  initLight := ()
  compute := byzCompute

def byzUniform : PlaneUniformProgram axes_byzantine_fsync :=
  PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo byzAlgo0)

def byzAlgoU : Compose.UniformAlgo (parts_byzantine_fsync.readings axes_byzantine_fsync
    goal_byzantine_fsync) goal_byzantine_fsync :=
  ⟨byzUniform, parts_byzantine_fsync.uniform_admissible axes_byzantine_fsync goal_byzantine_fsync
    rfl byzUniform⟩

def byzAlgo : model_byzantine_fsync.Algo := byzAlgoU

theorem uniformRun_byz {k : ℕ} (hk : TeamOk goal_byzantine_fsync.team k) :
    Compose.uniformRun axes_byzantine_fsync goal_byzantine_fsync _
      (parts_byzantine_fsync.admitsIdle axes_byzantine_fsync goal_byzantine_fsync rfl) byzAlgoU () k
      = ⟨k, byzUniform.run k, parts_byzantine_fsync.uniform_admissible axes_byzantine_fsync
          goal_byzantine_fsync rfl byzUniform k hk⟩ := by
  simp [Compose.uniformRun, hk]
  rfl

theorem visiblePositions_unlimited {k : ℕ} (F : Frame) (c : Config k) (i : Fin k) :
    visiblePositions .unlimited F c i = (Finset.univ.val.map c).map F.toLocal := by
  classical
  have hv : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited, and_comm]
  rw [visiblePositions, hv, Multiset.map_map, Finset.erase_val]
  conv_rhs => rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons]
  rfl

theorem step_position {k : ℕ} {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_byzantine_fsync ((byzUniform.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes_byzantine_fsync ((byzUniform.run k).at pat))
      (planeState axes_byzantine_fsync.memory)) (i : Fin k) (hi : i ∈ A) :
    (step _ (PlaneAlgo.algorithm axes_byzantine_fsync ((byzUniform.run k).at pat)) A adv c i).1.1 =
      stopPoint (c i).1.1 (byzTarget (Finset.univ.val.map fun j => (c j).1.1)) (adv.travel i) 1 := by
  rw [step_active_position _ _ A adv c hi]
  change stopPoint (c i).1.1
      ((adv.frames i).toGlobal (byzTarget (Finsupp.toMultiset (Multiset.toFinsupp
        (visiblePositions .unlimited (adv.frames i) (fun j => (c j).1.1) i)))))
      (adv.travel i) 1 = _
  rw [Multiset.toFinsupp_toMultiset]
  erw [visiblePositions_unlimited]
  rw [
    byzTarget_equivariant _ _ (fun h => by
      have := Multiset.mem_map_of_mem (fun j => (c j).1.1) (Finset.mem_univ_val i)
      erw [h] at this
      exact Multiset.notMem_zero _ this)]

/-- **The correct robots gather and stay**: an abstract FSYNC run in which every robot outside
a set `Fs` of at most one robot moves, in every round, towards the robust target of the whole
configuration (faulty robot included) with a non-rigid stop of at least `δ = 1`. -/
theorem gathers {k : ℕ} (hk : 3 ≤ k) (pos : ℕ → Config k) (Fs : Set (Fin k))
    (hF : Fs.ncard ≤ 1) (τ : ℕ → Fin k → ℝ)
    (hstep : ∀ t i, i ∉ Fs →
      pos (t + 1) i = stopPoint (pos t i) (byzTarget (Finset.univ.val.map (pos t))) (τ t i) 1) :
    ∃ T p, ∀ t ≥ T, ∀ i, i ∉ Fs → pos t i = p := by
  classical
  set D0 : ℝ := ∑ a, ∑ b, dist (pos 0 a) (pos 0 b) with hD0
  have hD0b : ∀ a b, dist (pos 0 a) (pos 0 b) ≤ D0 := by
    intro a b
    calc dist (pos 0 a) (pos 0 b) ≤ ∑ b', dist (pos 0 a) (pos 0 b') :=
          Finset.single_le_sum (f := fun b' => dist (pos 0 a) (pos 0 b'))
            (fun _ _ => dist_nonneg) (Finset.mem_univ b)
      _ ≤ D0 := Finset.single_le_sum (f := fun a' => ∑ b', dist (pos 0 a') (pos 0 b'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ a)
  -- the span of the correct robots drops by one in every round, down to zero
  have hbound : ∀ t : ℕ, ∀ a b, a ∉ Fs → b ∉ Fs →
      dist (pos t a) (pos t b) ≤ max (D0 - t) 0 := by
    intro t
    induction t with
    | zero =>
      intro a b _ _
      have := hD0b a b
      simp only [CharP.cast_eq_zero, sub_zero]
      exact le_max_of_le_left this
    | succ t ih =>
      intro a b ha hb
      obtain ⟨K, hK, haK, hbK, hgK, hdiam⟩ := byzTarget_safe hk (pos t) Fs hF ih a b ha hb
      rw [hstep t a ha, hstep t b hb]
      refine (stopPoint_common_target_contraction hK haK hbK hgK (le_max_right _ _) one_pos hdiam
        (τ t a) (τ t b)).trans ?_
      push_cast
      apply max_le _ (le_max_right _ _)
      rcases le_total (D0 - t) 0 with h | h
      · rw [max_eq_right h]; exact le_max_of_le_right (by norm_num)
      · rw [max_eq_left h]; exact le_max_of_le_left (by linarith)
  obtain ⟨T, hT⟩ := exists_nat_ge D0
  have hzero : ∀ t ≥ T, ∀ a b, a ∉ Fs → b ∉ Fs → dist (pos t a) (pos t b) ≤ 0 := by
    intro t ht a b ha hb
    have h := hbound t a b ha hb
    have : D0 - t ≤ 0 := by
      have : (T : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rwa [max_eq_right this] at h
  -- once the span is zero the target is the common point, and no correct robot moves
  have hstay : ∀ t ≥ T, ∀ i, i ∉ Fs → pos (t + 1) i = pos t i := by
    intro t ht i hi
    obtain ⟨K, -, hiK, -, hgK, hdiam⟩ := byzTarget_safe hk (pos t) Fs hF (hzero t ht) i i hi hi
    have hg : byzTarget (Finset.univ.val.map (pos t)) = pos t i :=
      dist_le_zero.1 (hdiam _ hgK _ hiK)
    rw [hstep t i hi, hg]
    exact stopPoint_eq_target_of_dist_le one_pos (by simp)
  -- a correct robot exists
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ Fs := by
    by_contra hall
    push Not at hall
    have : Fs = Set.univ := Set.eq_univ_of_forall hall
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hF
    omega
  have hfix : ∀ t ≥ T, pos t i0 = pos T i0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hstay t ht i0 hi0, ih]
  refine ⟨T, pos T i0, fun t ht i hi => ?_⟩
  rw [← hfix t ht]
  exact dist_le_zero.1 (hzero t ht i i0 hi hi0)

theorem byzAlgo_solves (w : model_byzantine_fsync.World) :
    model_byzantine_fsync.Solves byzAlgo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : TeamOk goal_byzantine_fsync.team k := hwf.1
  change (Compose.compose axes_byzantine_fsync goal_byzantine_fsync parts_byzantine_fsync).Solves
    (Compose.uniformRun axes_byzantine_fsync goal_byzantine_fsync _
      (parts_byzantine_fsync.admitsIdle axes_byzantine_fsync goal_byzantine_fsync rfl) byzAlgoU () k)
    ⟨⟨k, inst⟩, hwf⟩
  rw [uniformRun_byz hk]
  refine ⟨rfl, ?_⟩
  intro h e _h0 hsched _hframes _hfaults
  have hs : ∀ t, e.sched t = Set.univ := hsched
  change ∀ F : Set (Fin k), AtMostFaulty 1 F →
    (∀ t i, i ∉ F → e.FollowsStep t i) →
    Survey.Gathering.CorrectGathers (correctRobots F) (fun t i => (e.conf t i).1.1)
  intro F hF hsteps
  obtain ⟨T, p, hTp⟩ := gathers (k := k) hk (fun t i => (e.conf t i).1.1) F hF.2
    (fun t i => (e.adv t).travel i) (fun t i hi => by
      have he := congrArg (fun c => c.1.1) (hsteps t i hi)
      exact he.trans (step_position (e.sched t) (e.adv t) (e.conf t) i (by rw [hs t]; trivial)))
  exact ⟨T, p, fun t ht i hi => hTp t ht i (by simpa [correctRobots] using hi)⟩

/-- The start of the non-vacuity witness: three robots at the pairwise distinct points
`(0, 0)`, `(1, 0)`, `(2, 0)`. -/
def startDistinct3 : Config 3 := fun i => EuclideanSpace.single 0 (i : ℝ)

theorem startDistinct3_injective : Function.Injective startDistinct3 := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  simp only [startDistinct3, PiLp.single_apply, ite_true] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- An admitted instance with three robots at pairwise distinct points
(`startDistinct3_injective`); it is the non-vacuity witness of the row. -/
def worldDistinct3 : model_byzantine_fsync.World :=
  ⟨⟨3, ⟨startDistinct3, 0⟩⟩, ⟨by change 3 ≤ 3; omega, trivial, trivial⟩⟩

theorem byzAlgo_colours (w : model_byzantine_fsync.World) :
    model_byzantine_fsync.coloursAt byzAlgo w ≤ 0 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change (Compose.compose axes_byzantine_fsync goal_byzantine_fsync parts_byzantine_fsync).colours
    (Compose.uniformRun axes_byzantine_fsync goal_byzantine_fsync _
      (parts_byzantine_fsync.admitsIdle axes_byzantine_fsync goal_byzantine_fsync rfl) byzAlgoU () k)
    ≤ 0
  rw [uniformRun_byz hwf.1]
  exact le_of_eq rfl

/-- **Row `obligation_Agmon2006Fault_byzantine_fsync_0`**: one program with no colour gathers
the correct robots of every admitted instance (every team `≥ 3`, at most one Byzantine robot,
FSYNC, common chirality, strong multiplicity, non-rigid moves). The non-vacuity witness is
`worldDistinct3`, three robots at pairwise distinct points. -/
theorem obligation_Agmon2006Fault_byzantine_fsync_0 :
    Claims.gathering.obligation_Agmon2006Fault_byzantine_fsync_0 model_byzantine_fsync
      model_byzantine_fsync_assumptions :=
  ⟨byzAlgo, 0, ⟨worldDistinct3,
    ⟨Compose.composeT_admits parts_byzantine_fsync rfl byzAlgo worldDistinct3, trivial⟩⟩,
    fun w _ => byzAlgo_colours w, trivial, trivial, fun w _ => byzAlgo_solves w⟩

/-- **Row `obligation_optimal_colours_byzantine_fsync`**: colour complexity `0` (the lower half,
`0 ≤ colours`, is trivial). -/
theorem obligation_optimal_colours_byzantine_fsync :
    Claims.gathering.obligation_optimal_colours_byzantine_fsync model_byzantine_fsync
      model_byzantine_fsync_assumptions :=
  ⟨obligation_Agmon2006Fault_byzantine_fsync_0, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end
end MobilityMatters.Survey.Gathering.RowsByzantineFsync
