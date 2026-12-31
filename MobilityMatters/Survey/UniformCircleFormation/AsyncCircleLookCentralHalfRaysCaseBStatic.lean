module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk ray clause, a mover does not overtake a case-B transfer

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 (halfDiskMoves, AsyncCircleAlgorithm.lean)
and Lemmas 5.3.4–5.3.6, pp. 59–63. Run-free geometry piece of task #2455
(`centralHalf_step_rays`, AsyncCircleLookCentralHalfInvStepRays.lean).

The fixed anchors and the off-line transfer robot determine a common half-plane. An advance
that reaches or passes the transfer robot’s angle has a point on its ray. The ray clause
forces the advancing robot to start on that ray, where the path classes rule out motion.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk ray clause | `centralHalf_rays_caseB_static` | PROVED (one-event geometry) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A vector on the line through a nonzero vector is its scalar multiple. -/
private theorem chbs_parallel {u v : P} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ t : ℝ, v = t • u := by
  let t := dot u v / dot u u
  have hdot : dot u u ≠ 0 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  refine ⟨t, sub_eq_zero.1 (chg_zero_of hu ?_ ?_)⟩
  · simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  · rw [← inner_eq_dot, inner_sub_right, real_inner_smul_right, inner_eq_dot, inner_eq_dot]
    simp [t, hdot]

/-- If `a = -b` and both `cross u a` and `cross u b` are nonpositive, then `cross u a = 0`: opposite vectors lie on the boundary line of the half-plane. -/
private theorem chbs_boundary {u a b : P} (hab : a = -b)
    (ha : cross u a ≤ 0) (hb : cross u b ≤ 0) : cross u a = 0 := by
  have hneg : cross u (-b) = -cross u b := by
    simp only [cross, PiLp.neg_apply]
    ring
  rw [hab, hneg] at ha ⊢
  linarith

/-- If `u` and `v` are nonzero and on the same ray, and `cross w v ≠ 0`, then `cross w u ≠ 0` (a positive scaling preserves non-vanishing of the cross product). -/
private theorem chbs_cross_ne_of_ray {u v w : P} (h : SameRay ℝ u v) (hu : u ≠ 0)
    (hv : v ≠ 0) (hcross : cross w v ≠ 0) : cross w u ≠ 0 := by
  intro hzero
  obtain ⟨t, -, ht⟩ := h.exists_pos_left hu hv
  apply hcross
  rw [← ht, ucf_cross_smul_right, hzero, mul_zero]

/-- Two points other than the centre whose offsets from the centre of `S` lie on the same ray have the same angle `theta S e` to the anchor `e`. -/
private theorem chbs_theta_ray {S : Finset P} (e : P) {u v : P}
    (hu : u ≠ center S) (hv : v ≠ center S) (h : SameRay ℝ (u - center S) (v - center S)) :
    theta S e u = theta S e v := by
  obtain ⟨t, hpos, ht⟩ := h.exists_pos_left (sub_ne_zero.2 hu) (sub_ne_zero.2 hv)
  exact (EuclideanGeometry.angle_smul_right_of_pos e hpos (by simpa [vsub_eq_sub] using ht)).symm

/-- On one closed side of the line through `e`, equal angles describe the same ray. -/
private theorem chbs_ray_of_angle {e u z : P} (he : e ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0)
    (hside : 0 ≤ cross e u * cross e z)
    (hangle : InnerProductGeometry.angle e z = InnerProductGeometry.angle e u) :
    SameRay ℝ z u := by
  let U := ‖z‖ • u
  let Z := ‖u‖ • z
  have hdot : dot e Z = dot e U := by
    rw [← inner_eq_dot, ← inner_eq_dot]
    simp only [Z, U, real_inner_smul_right]
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm e z,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm e u, hangle]
    ring
  have hlen : ‖Z‖ = ‖U‖ := by
    simp only [Z, U, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  have hdet (v : P) : cross e v ^ 2 + dot e v ^ 2 = ‖e‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
    simp only [cross, dot]
    ring
  have hprod : 0 ≤ cross e Z * cross e U := by
    simp only [Z, U, ucf_cross_smul_right]
    calc
      0 ≤ (‖u‖ * ‖z‖) * (cross e u * cross e z) := by positivity
      _ = (‖u‖ * cross e z) * (‖z‖ * cross e u) := by ring
  have hcross : cross e Z = cross e U := by
    have hsq : cross e Z ^ 2 = cross e U ^ 2 := by
      have h := hdet Z
      rw [hdot, hlen] at h
      linarith only [h, hdet U]
    have hfactor : (cross e Z - cross e U) * (cross e Z + cross e U) = 0 := by
      nlinarith only [hsq]
    rcases mul_eq_zero.1 hfactor with h | h
    · linarith
    · have hneg : cross e U = -cross e Z := by linarith
      rw [hneg, mul_neg] at hprod
      have hzero : cross e Z = 0 := by
        by_contra hne
        linarith only [hprod, mul_self_pos.mpr hne]
      linarith
  have hvec : Z = U := sub_eq_zero.1 (chg_zero_of he
    (by simp only [cross, PiLp.sub_apply] at hcross ⊢; linear_combination hcross)
    (by simp only [dot, PiLp.sub_apply] at hdot ⊢; linear_combination hdot))
  exact Or.inr (Or.inr ⟨‖u‖, ‖z‖, norm_pos_iff.2 hu, norm_pos_iff.2 hz, hvec⟩)

/-- If `e` differs from the centre of `S` and the set `T` avoids the centre, then `theta S e` is continuous on `T`. -/
private theorem chbs_theta_continuousOn {S : Finset P} {e : P} (he : e ≠ center S)
    {T : Set P} (havoid : ∀ q ∈ T, q ≠ center S) : ContinuousOn (theta S e) T := by
  intro q hq
  have hp : ContinuousAt (fun z : P => (e - center S, z - center S)) q :=
    continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
  have ha := InnerProductGeometry.continuousAt_angle (x := (e - center S, q - center S))
    (sub_ne_zero.2 he) (sub_ne_zero.2 (havoid q hq))
  have hc : ContinuousAt ((fun y : P × P => InnerProductGeometry.angle y.1 y.2) ∘
      fun z : P => (e - center S, z - center S)) q := ContinuousAt.comp ha hp
  change ContinuousWithinAt (fun z : P =>
    InnerProductGeometry.angle (e - center S) (z - center S)) T q
  exact hc.continuousWithinAt

/-- A segment between two points in a closed half-plane stays in that half-plane. -/
private theorem chbs_segment_side {w o u z q : P} (hu : cross w (u - o) ≤ 0)
    (hz : cross w (z - o) ≤ 0) (hq : q ∈ segment ℝ u z) : cross w (q - o) ≤ 0 := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have h : cross w (u + t • (z - u) - o) =
      (1 - t) * cross w (u - o) + t * cross w (z - o) := by
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hu)
    (mul_nonpos_of_nonneg_of_nonpos ht.1 hz)

/-- A robot that advances along its path during one event (all others keep their positions, and
the new configuration lies in a closed half-plane bounded by a line through the centre) never
becomes angularly closer to the anchor `e` of a case-B transfer of another robot `m` than `m`
(ties broken by distance): its path would have to cross the ray of `x m`. -/
theorem centralHalf_rays_caseB_static {n : ℕ} (hn : 5 ≤ n) {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hS : S = Finset.univ.image x) (hH : IsHalfDisk S) (hC : ¬ IsCentral S)
    (hR : 0 < radius S) (h3 : ∃ k, InSED3 S (x k))
    (havoid : ∀ i q, q ∈ p i → q ≠ center S) (hmem : ∀ i, x i ∈ p i)
    (hseg : ∀ i, ∃ d, p i = segment ℝ (x i) d) (hD : ∀ i j, i ≠ j → Disjoint (p i) (p j))
    (hab : let o := center S;
      Antipodal S (x a) (x b) ∧ p a = {x a} ∧ p b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, p i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ p i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            p i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x p (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ p k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ p i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ p j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} {y : P} (hpi : p i = segment ℝ (x i) y) {x' : Fin n → P}
    (hx'i : x' i ∈ segment ℝ (x i) y) (hx' : ∀ j, j ≠ i → x' j = x j) {w : P} (hw : w ≠ 0)
    (hH' : ∀ j, cross w (x' j - center S) ≤ 0) {m : Fin n} (hmi : m ≠ i) {e : P}
    (hB : CentralHalfCaseBCore S x p (x a - center S) m e) (hie : x' i ≠ e) :
    theta S e (x m) ≤ theta S e (x' i) ∧
      (theta S e (x' i) = theta S e (x m) → dist (x m) (center S) ≤ dist (x' i) (center S)) := by
  classical
  rcases hab with ⟨hab, hpa, hpb, hrays, hclasses⟩
  rcases hB with ⟨-, heSEC, heLine, hmLine, -, hmin⟩
  have hxp : x' i ∈ p i := by rwa [hpi]
  have hstay (j : Fin n) (hj : p j = {x j}) : x' j = x j := by
    by_cases hji : j = i
    · subst j
      simpa only [hj, Set.mem_singleton_iff] using hxp
    · exact hx' j hji
  have hne (j : Fin n) : x j ≠ center S := havoid j _ (hmem j)
  have hpoint (j : Fin n) : x j ∈ S := hS.symm ▸ Finset.mem_image_of_mem x (Finset.mem_univ j)
  have he : e ≠ center S := by
    intro h
    rw [OnSEC, h, dist_self] at heSEC
    exact hR.ne' heSEC.symm
  have hneg : x b - center S = -(x a - center S) := by rw [hab.2.2, neg_neg]
  have he_anchor : e = x a ∨ e = x b := by
    obtain ⟨t, ht⟩ := chbs_parallel (sub_ne_zero.2 (hne a)) heLine
    have hlen : ‖e - center S‖ = ‖x a - center S‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact heSEC.trans hab.1.symm
    rw [ht, norm_smul, Real.norm_eq_abs] at hlen
    have htabs : |t| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne a)))
      (by simpa only [one_mul] using hlen)
    rcases le_total 0 t with h | h
    · left
      rw [abs_of_nonneg h] at htabs
      apply sub_left_injective (b := center S)
      change e - center S = x a - center S
      rw [ht, htabs, one_smul]
    · right
      rw [abs_of_nonpos h] at htabs
      have htneg : t = -1 := by linarith
      apply sub_left_injective (b := center S)
      change e - center S = x b - center S
      rw [ht, htneg, neg_one_smul, hneg]
  have hinj : Function.Injective x := by
    intro j k h
    by_contra hjk
    exact Set.disjoint_left.1 (hD j k hjk) (hmem j) (h.symm ▸ hmem k)
  have hxi : x i ≠ e := by
    intro hi
    rcases he_anchor with h | h
    · have hia := hinj (hi.trans h)
      exact hie (by rw [hia, hstay a hpa, h])
    · have hib := hinj (hi.trans h)
      exact hie (by rw [hib, hstay b hpb, h])
  have hinit := hmin i hmi.symm hxi
  by_cases hi : x' i = x i
  · simpa only [hi] using hinit
  have hdiff : x i ≠ x m := fun h => hmi.symm (hinj h)
  obtain ⟨v, hv, hvS⟩ := hH
  have hva : cross v (x a - center S) = 0 :=
    chbs_boundary hab.2.2 (hvS _ (hpoint a)) (hvS _ (hpoint b))
  have hwa : cross w (x a - center S) = 0 := chbs_boundary hab.2.2
    (by simpa only [hstay a hpa] using hH' a) (by simpa only [hstay b hpb] using hH' b)
  obtain ⟨s, hs⟩ := chbs_parallel (sub_ne_zero.2 (hne a))
    (show cross (x a - center S) v = 0 by rw [ucf_cross_swap, hva, neg_zero])
  obtain ⟨t, ht⟩ := chbs_parallel hw
    (show cross w v = 0 by rw [hs, ucf_cross_smul_right, hwa, mul_zero])
  have hs0 : s ≠ 0 := by
    intro h
    apply hv
    rw [hs, h, zero_smul]
  have hvm : cross v (x m - center S) < 0 := by
    refine lt_of_le_of_ne (hvS _ (hpoint m)) ?_
    rw [hs, cross_smul_left]
    exact mul_ne_zero hs0 hmLine
  have hwm : cross w (x m - center S) < 0 := by
    refine lt_of_le_of_ne (by simpa only [hx' m hmi] using hH' m) ?_
    intro h
    rw [ht, cross_smul_left, h, mul_zero] at hvm
    exact (lt_irrefl _ hvm)
  have htpos : 0 < t := by
    rw [ht, cross_smul_left] at hvm
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn hwm.le)) hvm
  have hwxi : cross w (x i - center S) ≤ 0 := by
    have h := hvS _ (hpoint i)
    rw [ht, cross_smul_left] at h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_pos htpos hn)
  have hwe : cross w (e - center S) = 0 := by
    rcases he_anchor with h | h
    · rwa [h]
    · rw [h, hneg, ← neg_one_smul ℝ (x a - center S), ucf_cross_smul_right, hwa, mul_zero]
  obtain ⟨r, hr⟩ := chbs_parallel hw hwe
  have hsub : segment ℝ (x i) (x' i) ⊆ p i := by
    rw [hpi]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hx'i
  have hstrict : theta S e (x m) < theta S e (x' i) := by
    by_contra! hle
    have hcont := chbs_theta_continuousOn (T := segment ℝ (x i) (x' i))
      he (fun q hq => havoid i q (hsub hq))
    obtain ⟨q, hq, htheta⟩ := (convex_segment (𝕜 := ℝ) (x i) (x' i)).isPreconnected.intermediate_value
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) hcont ⟨hle, hinit.1⟩
    have hqne := havoid i q (hsub hq)
    have hside : 0 ≤ cross (e - center S) (x m - center S) * cross (e - center S) (q - center S) := by
      rw [hr, cross_smul_left, cross_smul_left]
      calc
        0 ≤ r ^ 2 * (cross w (x m - center S) * cross w (q - center S)) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos hwm.le
            (chbs_segment_side hwxi (hH' i) hq))
        _ = _ := by ring
    have hqm := chbs_ray_of_angle (sub_ne_zero.2 he) (sub_ne_zero.2 (hne m))
      (sub_ne_zero.2 hqne) hside (by simpa only [theta, EuclideanGeometry.angle, vsub_eq_sub] using htheta)
    have hqLine := chbs_cross_ne_of_ray hqm (sub_ne_zero.2 hqne) (sub_ne_zero.2 (hne m)) hmLine
    have hiq : SameRay ℝ (x i - center S) (q - center S) := by
      rcases (hrays i m hmi.symm q (hsub hq) (x m) (hmem m) hqm).1 with h | ⟨f, hf, hfq⟩
      · exact h
      · exfalso
        apply hqLine
        rw [hfq, antiFoot, add_sub_cancel_left, ucf_cross_smul_right, hf.2.2.1, mul_zero]
    have him := hiq.trans hqm (fun h => False.elim ((sub_ne_zero.2 hqne) h))
    have hiLine := chbs_cross_ne_of_ray him (sub_ne_zero.2 (hne i)) (sub_ne_zero.2 (hne m)) hmLine
    rcases hclasses i with h | ⟨hco, -⟩ | ⟨hline, -⟩ | ⟨f, hf⟩ | ⟨hline, -⟩
    · exact hi (hstay i h)
    · exact hco ⟨x m, hpoint m, hdiff, him⟩
    · exact hiLine hline
    · obtain ⟨-, -, hfLine, -, -, hfmin⟩ := hf
      have hmf : x m ≠ f := fun h => hmLine (h.symm ▸ hfLine)
      have hdi := hinit.2 (chbs_theta_ray e (hne i) (hne m) him)
      have hdm := (hfmin m hmi hmf).2 (chbs_theta_ray f (hne i) (hne m) him).symm
      apply hdiff
      apply sub_left_injective (b := center S)
      apply him.eq_of_norm_eq
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact le_antisymm hdm hdi
    · exact hiLine hline
  exact ⟨hstrict.le, fun h => (hstrict.ne h.symm).elim⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
