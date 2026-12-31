module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrCrossSelf

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a Co-radial configuration has a robot that procedure Co-radial moves

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61.
Subtask of hub #1290 (`co_radial_ends`).

In a Co-radial, not Central, not Half-disk set of at least five points, procedure Co-radial (p. 36) commands some robot to leave its position.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 | `coRadial_some_mover` | PROVED |

Proof along the three branches of `coRadialDest`: a non-co-radial robot inside `SED/3` and a
closest co-radial robot outside `SED/3` are sent to their anti-footprints at distance
`radius / 3`; otherwise the robot closest to the centre on a co-radial ray turns by
`minGap / 3 > 0` (not Half-disk gives a robot off its line), and such a point of `SEC/3`
exists by the intermediate value theorem on the angle.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The planar cross product `cross v` is additive in its second argument: `cross v (p + q) = cross v p + cross v q`. -/
private theorem mv_cross_add (v p q : P) : cross v (p + q) = cross v p + cross v q := by
  simp only [cross, WithLp.ofLp_add, Pi.add_apply]
  ring

/-- The planar cross product of a vector with itself is zero. -/
private theorem mv_cross_self (v : P) : cross v v = 0 := ucf_cross_self v

/-- `theta S a b` unfolds (by `rfl`) to the unoriented angle between `a - center S` and `b - center S`, the angle at the centre of `S` between the robots at `a` and `b`. -/
private theorem mv_theta_eq (S : Finset P) (a b : P) :
    theta S a b = InnerProductGeometry.angle (a - center S) (b - center S) := rfl

/-- If the destination set `A` is nonempty, then `orStay A x` is `A` itself: the robot at `x` is not told to stay. -/
private theorem mv_orStay_of_nonempty {A : Set P} (h : A.Nonempty) (x : P) :
    orStay A x = A := by
  unfold orStay
  rw [ite_eq_left h]

/-- If the radius of `S` is positive and `y` is not the centre of `S`, then the anti-footprint `antiFoot S y` lies at distance `radius S / 3` from the centre, that is, on `SEC/3`. -/
private theorem mv_dist_antiFoot {S : Finset P} {y : P} (hR : 0 < radius S)
    (hy : y ≠ center S) : dist (antiFoot S y) (center S) = radius S / 3 := by
  have hd : 0 < dist y (center S) := dist_pos.mpr hy
  rw [antiFoot, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (div_pos hR (by norm_num)) hd), ← dist_eq_norm,
    div_mul_cancel₀ _ hd.ne']

/-- If some robots `a, b ∈ S` make a positive angle `theta S a b` at the centre, then `minGap S` is positive and is at most every positive angle `theta S a' b'` between robots `a', b' ∈ S`. -/
private theorem mv_minGap {S : Finset P} {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (hab : 0 < theta S a b) :
    0 < minGap S ∧ ∀ a' ∈ S, ∀ b' ∈ S, 0 < theta S a' b' → minGap S ≤ theta S a' b' := by
  unfold minGap
  dsimp only
  split
  · rename_i hne
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, ?_⟩
    intro a' ha' b' hb' hab'
    apply Finset.min'_le
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨(a', b'), Finset.mem_product.mpr ⟨ha', hb'⟩, rfl⟩, hab'⟩
  · rename_i hne
    exfalso
    apply hne
    refine ⟨theta S a b, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, hab⟩

/-- If the radius of `S` is positive, `v ≠ 0`, and the angle between `x - center S` and `v` is `g`, then the point `center S + (radius S / 3 / ‖v‖) • v` (on the ray from the centre along `v`, at distance `radius S / 3`) belongs to `turnPts S x g`: it lies on `SEC/3` and makes angle `g` with `x` at the centre. -/
private theorem mv_turn_mem {S : Finset P} {x v : P} (hR : 0 < radius S) (hv : v ≠ 0) {g : ℝ}
    (hg : InnerProductGeometry.angle (x - center S) v = g) :
    center S + (radius S / 3 / ‖v‖) • v ∈ turnPts S x g := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hk : 0 < radius S / 3 / ‖v‖ := div_pos (div_pos hR (by norm_num)) hvn
  refine ⟨?_, ?_⟩
  · unfold OnSEC3
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
      div_mul_cancel₀ _ hvn.ne']
  · show theta S x (center S + (radius S / 3 / ‖v‖) • v) = g
    rw [mv_theta_eq, add_sub_cancel_left, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]
    exact hg

/-- [Flocchini2017Uniform], Lemma 5.3.5, pp. 59-61: in a set `S` of at least five points that is Co-radial, not Central and not Half-disk, procedure Co-radial moves some robot, i.e. some `x ∈ S` is not in its own destination set `orStay (coRadialDest S x) x`. The mover is a non-co-radial robot inside `SED/3` or a closest co-radial robot outside `SED/3` (both sent to their anti-footprints on `SEC/3`), or else the robot closest to the centre on a co-radial ray, which turns by `minGap S / 3 > 0`. -/
theorem coRadial_some_mover {S : Finset P} (hS : 5 ≤ S.card) (hco : IsCoRadial S)
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) :
    ∃ x ∈ S, x ∉ orStay (coRadialDest S x) x := by
  classical
  have hne : ∀ z ∈ S, z ≠ center S := by
    intro z hz h
    apply hc
    unfold IsCentral
    rw [← h]
    exact hz
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hR : 0 < radius S := radius_pos ha0 hb0 hab0
  -- branch 1: a non-co-radial robot inside SED/3
  by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
  · obtain ⟨y, hy, hyc, hyi⟩ := h1
    refine ⟨y, hy, ?_⟩
    have hd : coRadialDest S y = {antiFoot S y} := by
      rw [coRadialDest, ite_eq_left ⟨y, hy, hyc, hyi⟩, ite_eq_left ⟨hyc, hyi⟩]
    rw [hd, mv_orStay_of_nonempty (Set.singleton_nonempty _)]
    intro hm
    have hdist := mv_dist_antiFoot hR (hne y hy)
    rw [← Set.mem_singleton_iff.mp hm] at hdist
    unfold InInt3 at hyi
    linarith
  -- branch 2: a closest co-radial robot outside SED/3
  by_cases h2 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
  · obtain ⟨y, hy, hyc, hyo⟩ := h2
    refine ⟨y, hy, ?_⟩
    have hd : coRadialDest S y = {antiFoot S y} := by
      rw [coRadialDest, ite_eq_right h1, ite_eq_left ⟨y, hy, hyc, hyo⟩, ite_eq_left ⟨hyc, hyo⟩]
    rw [hd, mv_orStay_of_nonempty (Set.singleton_nonempty _)]
    intro hm
    have hdist := mv_dist_antiFoot hR (hne y hy)
    rw [← Set.mem_singleton_iff.mp hm] at hdist
    unfold InSED3 at hyo
    linarith
  -- branch 3: the closest robot on a co-radial ray turns by minGap / 3
  obtain ⟨x0, hx0, y0, hy0, hxy0, hray0⟩ := hco
  have hx0c : x0 - center S ≠ 0 := sub_ne_zero.mpr (hne x0 hx0)
  have hT : (S.filter fun z => SameRay ℝ (x0 - center S) (z - center S)).Nonempty :=
    ⟨x0, Finset.mem_filter.mpr ⟨hx0, SameRay.refl _⟩⟩
  obtain ⟨x, hxT, hxmin⟩ := Finset.exists_min_image _ (fun z => dist z (center S)) hT
  obtain ⟨hx, hxr⟩ := Finset.mem_filter.mp hxT
  have hxc : x - center S ≠ 0 := sub_ne_zero.mpr (hne x hx)
  have hxco : IsCoRadialPt S x := by
    by_cases hxx : x = x0
    · subst hxx
      exact ⟨y0, hy0, hxy0, hray0⟩
    · exact ⟨x0, hx0, hxx, hxr.symm⟩
  have hclose : ClosestCoRadial S x := by
    refine ⟨hxco, fun y hy hxy => ?_⟩
    obtain ⟨hxy, hr⟩ := hxy
    have hyT : y ∈ S.filter fun z => SameRay ℝ (x0 - center S) (z - center S) :=
      Finset.mem_filter.mpr ⟨hy, hxr.trans hr (fun h => (hxc h).elim)⟩
    have hle : dist x (center S) ≤ dist y (center S) := hxmin y hyT
    refine lt_of_le_of_ne hle (fun heq => hxy ?_)
    have he : x - center S = y - center S :=
      hr.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, heq])
    exact sub_left_injective he
  have hd : coRadialDest S x = turnPts S x (minGap S / 3) := by
    rw [coRadialDest, ite_eq_right h1, ite_eq_right h2, ite_eq_left hclose]
  -- a robot off the line of x (not Half-disk)
  obtain ⟨b, hb, hcr⟩ : ∃ b ∈ S, cross (x - center S) (b - center S) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh ⟨x - center S, hxc, fun z hz => (hall z hz).le⟩
  have hθb : 0 < theta S x b := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (fun h0 => hcr ?_)
    have h0' : InnerProductGeometry.angle (x - center S) (b - center S) = 0 := by
      rw [← mv_theta_eq]
      exact h0.symm
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0'
    rw [hr, ucf_cross_smul_right, mv_cross_self, mul_zero]
  have hgap := mv_minGap hx hb hθb
  have hg0 : 0 < minGap S := hgap.1
  have hgle : minGap S ≤ theta S x b := hgap.2 x hx b hb hθb
  -- the segment from x - c to b - c avoids the origin
  have hv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (1 - s) • (x - center S) + s • (b - center S) ≠ 0 := by
    intro s _ _ h0
    have hc0 := congrArg (cross (x - center S)) h0
    have hz := ucf_cross_smul_right (x - center S) 0 0
    rw [zero_smul, zero_mul] at hz
    rw [mv_cross_add, ucf_cross_smul_right, ucf_cross_smul_right, mv_cross_self, mul_zero, zero_add, hz]
      at hc0
    have hs : s = 0 := by
      rcases mul_eq_zero.mp hc0 with h | h
      · exact h
      · exact absurd h hcr
    subst hs
    rw [sub_zero, one_smul, zero_smul, add_zero] at h0
    exact hxc h0
  have hcont : ContinuousOn (fun s : ℝ => InnerProductGeometry.angle (x - center S)
      ((1 - s) • (x - center S) + s • (b - center S))) (Set.Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hpair : ContinuousAt (fun s : ℝ =>
        (x - center S, (1 - s) • (x - center S) + s • (b - center S))) s :=
      by fun_prop
    have hA := InnerProductGeometry.continuousAt_angle (V := P) (x := (x - center S,
        (1 - s) • (x - center S) + s • (b - center S))) hxc (hv s hs.1 hs.2)
    exact ContinuousAt.comp (f := fun s : ℝ =>
      (x - center S, (1 - s) • (x - center S) + s • (b - center S))) (x := s) hA hpair
  have hf0 : InnerProductGeometry.angle (x - center S)
      ((1 - (0 : ℝ)) • (x - center S) + (0 : ℝ) • (b - center S)) = 0 := by
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact InnerProductGeometry.angle_self hxc
  have hf1 : InnerProductGeometry.angle (x - center S)
      ((1 - (1 : ℝ)) • (x - center S) + (1 : ℝ) • (b - center S)) = theta S x b := by
    rw [sub_self, zero_smul, zero_add, one_smul, mv_theta_eq]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (show minGap S / 3 ∈ Set.Icc _ _ from ⟨by rw [hf0]; linarith,
      by rw [hf1]; linarith⟩)
  have hturn := mv_turn_mem hR (hv s hs.1 hs.2) hfs
  refine ⟨x, hx, ?_⟩
  rw [hd, mv_orStay_of_nonempty ⟨_, hturn⟩]
  intro hm
  have hθ := hm.2
  unfold theta at hθ
  rw [EuclideanGeometry.angle_self_of_ne (hne x hx)] at hθ
  linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
