module

public import MobilityMatters.Formalization.Bound.Gathering.Fsync
public import MobilityMatters.Formalization.Framework.Symmetricity
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Plane.CommonTargetContraction
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Gathering, variant `fsync`: the two rows for every team (hub task 7282)

FSYNC, oblivious robots, no multiplicity detection, no common frame, non-rigid moves with minimum
travel `δ = 1`, every team `k ≥ 2`.

| source | Lean name | status |
|---|---|---|
| [Balabonski2018Synchronous] Algorithm 2 (CoGiL), p. 10 | `prog` | DEFINED |
| the target does not depend on the frame (`round_simplify`, pp. 11-12) | `centroid_frame`, `step_position` | PROVED |
| the target is within `dm` of every robot (`barycenter_dist_decrease`, p. 14) | `centroid_mem_hull`, `hull_dist` | PROVED |
| `dm` drops by `δ` in a round, or becomes `0` (`round_lt_config`, `round_last_step`, pp. 12-15) | `round_dist` | PROVED |
| gathered robots stay (p. 15) | `round_stay` | PROVED |
| row `obligation_Balabonski2018Synchronous_fsync_0` | `obligation_Balabonski2018Synchronous_fsync_0` | PROVED (every team, zero colours, every admitted start) |
| row `obligation_optimal_colours_fsync` (survey: "No colours") | `obligation_optimal_colours_fsync` | PROVED (the lower half `0 ≤ colours` is trivial) |

**Program.** This is the paper's own protocol CoGiL, the centre of gravity of the *inhabited* locations:
every robot goes to the centroid of the set of points it sees, its own included, whatever the number
of robots on each of them.

**Proof.** The measure is the paper's: the largest distance `dm` between two robots. The centroid lies
in the convex hull of the robots, whose diameter is `dm`; all the robots move towards this common
point, each by at least `1` or up to it, so `dm` drops by at least `1` or becomes `0`
(`stopPoint_common_target_contraction`, which replaces the case analysis of pp. 13-14). So all robots
are on one point from round `⌈dm⌉` on (`run_gathers`). The paper does not state a bound on the number of rounds.

**Reading of the model.** The paper has an arbitrary `δ > 0`; the generated model fixes `δ = 1`, which is
a choice of the unit of length. Frames may be re-chosen in every round, with any origin, scale, rotation
and reflection. Starts with several robots on one point are admitted, as in the paper
(`FullSolGathering`, p. 11, quantifies over all configurations).
-/

namespace MobilityMatters.Survey.Gathering.FsyncAllTeams

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
open MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Plane (P Frame Config PlaneAdv stopPoint visiblePositions visibleRobots
  stopPoint_eq_target_of_dist_le stopPoint_common_target_contraction)
open MobilityMatters.Formalization.Symmetricity (centroid)

variable {k : ℕ}

/-! ## The centre of gravity of the inhabited locations -/

theorem toLocal_inj (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

open Classical in
/-- The centroid commutes with every frame. -/
theorem centroid_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    centroid (S.image F.toLocal) = F.toLocal (centroid S) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have key : ∀ (x : P) (ν : Fin 2), (F.toLocal x) ν =
      F.scale * (F.R ν 0 * (x 0 - F.origin 0) + F.R ν 1 * (x 1 - F.origin 1)) := by
    intro x ν
    fin_cases ν <;> simp [Frame.toLocal]
  have hsum : ∀ (f : P → P) (ν : Fin 2), (∑ x ∈ S, f x) ν = ∑ x ∈ S, f x ν := by
    intro f ν
    simp
  unfold centroid
  rw [Finset.card_image_of_injective _ (toLocal_inj F), Finset.sum_image (toLocal_inj F).injOn]
  ext ν
  rw [key]
  simp only [PiLp.smul_apply, smul_eq_mul, hsum, key]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-- The centroid of a nonempty set lies in its convex hull. -/
theorem centroid_mem_hull {S : Finset P} (hS : S.Nonempty) :
    centroid S ∈ convexHull ℝ (S : Set P) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold centroid
  rw [Finset.smul_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc])
    (fun x hx => subset_convexHull ℝ _ hx)

/-! ## One round -/

open Classical in
/-- The inhabited locations. -/
noncomputable def occ (x : Fin k → P) : Finset P := Finset.univ.image x

theorem mem_occ (x : Fin k → P) (i : Fin k) : x i ∈ occ x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Two points of the hull of the robots are at most as far apart as two robots can be. -/
theorem hull_dist {x : Fin k → P} {D : ℝ} (hD : 0 ≤ D) (h : ∀ i j, dist (x i) (x j) ≤ D) :
    ∀ p ∈ convexHull ℝ (occ x : Set P), ∀ q ∈ convexHull ℝ (occ x : Set P), dist p q ≤ D := by
  intro p hp q hq
  have hb : Bornology.IsBounded (convexHull ℝ (occ x : Set P)) :=
    isBounded_convexHull.2 (occ x).finite_toSet.isBounded
  refine (Metric.dist_le_diam_of_mem hb hp hq).trans ?_
  rw [convexHull_diam]
  refine Metric.diam_le_of_forall_dist_le hD ?_
  intro a ha b hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
  exact h i j

/-- **One round**: the largest distance between two robots drops by `1`, or becomes `0`. -/
theorem round_dist {x y : Fin k → P} {τ : Fin k → ℝ}
    (hy : ∀ i, y i = stopPoint (x i) (centroid (occ x)) (τ i) 1)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i j, dist (x i) (x j) ≤ D) (i j : Fin k) :
    dist (y i) (y j) ≤ max (D - 1) 0 := by
  rw [hy i, hy j]
  exact stopPoint_common_target_contraction (convex_convexHull ℝ (occ x : Set P))
    (subset_convexHull ℝ _ (mem_occ x i)) (subset_convexHull ℝ _ (mem_occ x j))
    (centroid_mem_hull ⟨_, mem_occ x i⟩) hD one_pos (hull_dist hD h) _ _

/-- Gathered robots stay. -/
theorem round_stay {x y : Fin k → P} {τ : Fin k → ℝ}
    (hy : ∀ i, y i = stopPoint (x i) (centroid (occ x)) (τ i) 1)
    (h : ∀ i j, dist (x i) (x j) ≤ 0) (i : Fin k) : y i = x i := by
  have hc : dist (x i) (centroid (occ x)) ≤ 0 :=
    hull_dist le_rfl h _ (subset_convexHull ℝ _ (mem_occ x i)) _
      (centroid_mem_hull ⟨_, mem_occ x i⟩)
  rw [hy i, stopPoint_eq_target_of_dist_le one_pos (hc.trans zero_le_one)]
  exact (dist_le_zero.1 hc).symm

/-- **The robots gather**: from round `⌈D⌉` on they all are on one point, when `D` bounds the
distances at the start. -/
theorem gathers (hk : 0 < k) (pos : ℕ → Fin k → P) (τ : ℕ → Fin k → ℝ)
    (hstep : ∀ t i, pos (t + 1) i = stopPoint (pos t i) (centroid (occ (pos t))) (τ t i) 1)
    {D : ℝ} (h0 : ∀ i j, dist (pos 0 i) (pos 0 j) ≤ D) :
    ∃ p, ∀ t ≥ ⌈D⌉₊, ∀ i, pos t i = p := by
  have hle : ∀ t i j, dist (pos t i) (pos t j) ≤ max (D - t) 0 := by
    intro t
    induction t with
    | zero => intro i j; simpa using Or.inl (h0 i j)
    | succ t ih =>
      intro i j
      refine (round_dist (hstep t) (le_max_right _ _) ih i j).trans ?_
      push_cast
      refine max_le ?_ (le_max_right _ _)
      rcases le_total (D - t) 0 with h | h
      · rw [max_eq_right h]; exact le_max_of_le_right (by norm_num)
      · rw [max_eq_left h]; exact le_max_of_le_left (by linarith)
  have hzero : ∀ t ≥ ⌈D⌉₊, ∀ i j, dist (pos t i) (pos t j) ≤ 0 := by
    intro t ht i j
    have hDt : D ≤ t := Nat.ceil_le.1 ht
    have h := hle t i j
    rwa [max_eq_right (by linarith)] at h
  refine ⟨pos ⌈D⌉₊ ⟨0, hk⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun i => dist_le_zero.1 (hzero _ le_rfl i _)
  | succ t ht ih => exact fun i => (round_stay (hstep t) (hzero t ht) i).trans (ih i)

/-! ## The bridge to the model -/

open Classical in
theorem seen_eq (F : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions .unlimited F c i) =
      (occ c).image F.toLocal := by
  apply Finset.ext
  intro v
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, occ]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨c i, ⟨i, rfl⟩, rfl⟩
    · exact ⟨c j, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases h : j = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨h, trivial⟩, rfl⟩

noncomputable section

/-- **The program CoGiL**, one for every team, with one light state (no colour) and no memory: go to
the centre of gravity of the inhabited locations. -/
def prog : PlaneUniformProgram axes_fsync where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), centroid v.seen)

/-- The program as an algorithm of the model. -/
def algo : model_fsync.Algo :=
  ⟨prog, Compose.Parts.uniform_admissible parts_fsync axes_fsync goal_fsync rfl prog⟩

/-- The readings of the model. -/
abbrev Rd : Compose.Readings axes_fsync := parts_fsync.readings axes_fsync goal_fsync

/-- An active robot moves towards the centre of gravity of the inhabited locations, in every frame. -/
theorem step_position {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_fsync ((prog.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes_fsync ((prog.run k).at pat))
      (planeState axes_fsync.memory)) (i : Fin k) (hi : i ∈ A) :
    (step _ (PlaneAlgo.algorithm axes_fsync ((prog.run k).at pat)) A adv c i).1.1 =
      stopPoint (c i).1.1 (centroid (occ (fun j => ((c j).1.1 : P))))
        ((show PlaneAdv k from adv).travel i) 1 := by
  classical
  rw [step_active_position _ _ A adv c hi]
  change stopPoint (c i).1.1 ((adv.frames i).toGlobal (centroid
    (Common.Multiplicity.observe .none (visiblePositions .unlimited (adv.frames i)
      (fun j => ((c j).1.1 : P)) i)))) (adv.travel i) 1 = _
  have hd := (congrArg centroid (seen_eq (adv.frames i) (fun j => ((c j).1.1 : P)) i)).trans
    (centroid_frame (adv.frames i) ⟨_, mem_occ (fun j => ((c j).1.1 : P)) i⟩)
  refine (congrArg (fun q => stopPoint (c i).1.1 ((adv.frames i).toGlobal q) (adv.travel i) 1)
    hd).trans ?_
  rw [Frame.toGlobal_toLocal]

/-- **Every admitted run gathers** within `⌈D⌉` rounds, `D` the diameter of the start. -/
theorem run_gathers {inst : PlaneInstance k} (hwf : Rd.wellFormed ⟨k, inst⟩) (h : k = k)
    (e : PlaneRun axes_fsync ((prog.run k).at inst.pattern))
    (hadm : Compose.Admitted Rd (prog.run k) h inst e) :
    ∃ p, ∀ t ≥ ⌈Metric.diam (Set.range inst.start)⌉₊, ∀ i, (e.conf t i).1.1 = p := by
  obtain ⟨h0, hsched, -, hnf⟩ := hadm
  have hk : 0 < k := Compose.teamOk_pos (t := goal_fsync.team) hwf.1
  have hs : ∀ t, e.sched t = Set.univ := hsched
  obtain ⟨pos, hpos⟩ : ∃ pos : ℕ → Fin k → P, ∀ t, pos t = fun i => (e.conf t i).1.1 :=
    ⟨fun t i => (e.conf t i).1.1, fun _ => rfl⟩
  have hp0 : pos 0 = inst.start := by
    rw [hpos, h0]
    rfl
  obtain ⟨p, hp⟩ := gathers hk pos (fun t i => (show PlaneAdv k from e.adv t).travel i)
    (fun t i => by
      rw [hpos (t + 1), hpos t]
      have he := congrArg (fun c => c.1.1) (hnf t i)
      exact he.trans (step_position (e.sched t) (e.adv t) (e.conf t) i (by rw [hs t]; trivial)))
    (D := Metric.diam (Set.range inst.start)) (fun i j => by
      rw [hp0]
      exact Metric.dist_le_diam_of_mem (Set.finite_range inst.start).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩)
  exact ⟨p, fun t ht i => (congrFun (hpos t) i).symm.trans (hp t ht i)⟩

/-- **The program solves every instance of the model**: every team and every start. -/
theorem solves (w : model_fsync.World) : model_fsync.Solves algo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hok : TeamOk goal_fsync.team k := hwf.1
  have hev : ¬ Rd.events := fun h => absurd h.1 (by
    change ¬ (PlaneScheduler.fsync = .async); decide)
  have hrun : Compose.uniformRun axes_fsync goal_fsync Rd
      (parts_fsync.admitsIdle axes_fsync goal_fsync rfl) algo () k =
        ⟨k, prog.run k, algo.2 k hok⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hok
  change (Compose.modelOf axes_fsync goal_fsync Rd).Solves
    (Compose.uniformRun _ _ Rd _ algo () k) ⟨⟨k, inst⟩, hwf⟩
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right hev]
  intro h e h0 h1 h2 h3
  obtain ⟨p, hp⟩ := run_gathers hwf h e ⟨h0, h1, h2, h3⟩
  exact ⟨_, p, hp⟩

/-! ## The rows -/

/-- An instance of the model: two robots at different points. -/
def world2 : model_fsync.World :=
  ⟨⟨2, Compose.spreadInstance 2⟩, by change 2 ≤ 2; omega, trivial, trivial⟩

/-- **Row `obligation_Balabonski2018Synchronous_fsync_0`**: one program with no colour gathers every
team of at least two robots, from every start, in finite time. -/
theorem obligation_Balabonski2018Synchronous_fsync_0 :
    Claims.gathering.obligation_Balabonski2018Synchronous_fsync_0_at_model :=
  ⟨algo, 0, ⟨world2, Compose.composeT_admits _ _ _ _, trivial⟩, fun _ _ => le_of_eq rfl, trivial,
    trivial, fun w _ => solves w⟩

/-- **Row `obligation_optimal_colours_fsync`**: colour complexity `0` (the lower half
`0 ≤ colours` is trivial). -/
theorem obligation_optimal_colours_fsync :
    Claims.gathering.obligation_optimal_colours_fsync_at_model :=
  ⟨obligation_Balabonski2018Synchronous_fsync_0,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Gathering.FsyncAllTeams
