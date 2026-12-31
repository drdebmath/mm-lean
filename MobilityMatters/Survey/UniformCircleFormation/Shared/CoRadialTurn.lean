module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CftSegmentSub
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-!
# ASYNC uniform circle formation: shared co-radial turn facts (cleanup of task #6741)

One proof each of the turn-segment fact and of the invariance of `theta` along a ray, with the
ray written out as `SameRay ℝ (a - center S) (b - center S)`. They replace the copies
`cft_turn_segment`, `cft_theta_congr` (AsyncCircleCentralHalfCoRadialFresh) and
`fresh_turn_segment`, `fresh_theta_congr` (AsyncCircleCoRadialFresh), which stay as thin
applications. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `theta` is unchanged along a ray | `crt_theta_congr` | PROVED |
| (helper) a turn segment stays off the centre, in SED/3, within the angle | `crt_turn_segment` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The angle `theta S b d` is unchanged when `b` is replaced by `a` on the same ray from `center S`, both away from `center S`. -/
theorem crt_theta_congr {S : Finset P} {a b d : P}
    (ha : a ≠ center S) (hb : b ≠ center S) (h : SameRay ℝ (a - center S) (b - center S)) :
    theta S b d = theta S a d := by
  obtain ⟨k, hk, he⟩ := h.exists_pos_right (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  change InnerProductGeometry.angle (b - center S) (d - center S) =
    InnerProductGeometry.angle (a - center S) (d - center S)
  rw [he, InnerProductGeometry.angle_smul_left_of_pos _ _ hk]

/-- A point `q` of the segment from `a` to `d` stays off `center S`, in `InSED3 S`, with `theta S a q ≤ theta S a d`, and is `a` itself if on the ray of `a`; for `0 < theta S a d < π/2`, `a` in `InSED3 S` and `d` on `OnSEC3 S`. -/
theorem crt_turn_segment {S : Finset P} {a d q : P}
    (ha : a ≠ center S) (hq : q ∈ segment ℝ a d)
    (hpos : 0 < theta S a d) (hlt : theta S a d < Real.pi / 2)
    (ha3 : InSED3 S a) (hd3 : OnSEC3 S d) :
    q ≠ center S ∧ InSED3 S q ∧ theta S a q ≤ theta S a d ∧
      (SameRay ℝ (a - center S) (q - center S) → q = a) := by
  obtain ⟨s, t, hs, ht, hst, hq⟩ := hq
  let u := a - center S
  let v := d - center S
  have hu : u ≠ 0 := sub_ne_zero.mpr ha
  have hq' : q - center S = s • u + t • v := ucf_segment_sub hst hq
  have huv : 0 < inner ℝ u v := lt_of_not_ge
    (fun hh => hlt.not_ge (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hh))
  have huu : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
  have hq0 : q ≠ center S := by
    intro he
    have hin : inner ℝ u (q - center S) = s * inner ℝ u u + t * inner ℝ u v := by
      rw [hq', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [he, sub_self, inner_zero_right] at hin
    rcases hs.eq_or_lt with hs0 | hs'
    · have ht' : 0 < t := by linarith
      nlinarith [mul_pos ht' huv, mul_nonneg hs huu.le]
    · nlinarith [mul_pos hs' huu, mul_nonneg ht huv.le]
  have hsplit : theta S a d = theta S a q + theta S q d := by
    apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
      (sub_ne_zero.mpr hq0)
    rw [Submodule.mem_span_pair]
    exact ⟨⟨s, hs⟩, ⟨t, ht⟩, hq'.symm⟩
  refine ⟨hq0, ?_, ?_, ?_⟩
  · change dist q (center S) ≤ _
    rw [dist_eq_norm, hq']
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    change s * ‖a - center S‖ + t * ‖d - center S‖ ≤ _
    rw [← dist_eq_norm, ← dist_eq_norm, ← one_mul (radius S / 3), ← hst, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha3 hs)
      (mul_le_mul_of_nonneg_left hd3.le ht)
  · have hnon : 0 ≤ theta S q d := EuclideanGeometry.angle_nonneg _ _ _
    linarith
  · intro hray
    obtain ⟨k, hk, he⟩ := hray.exists_pos_left hu (sub_ne_zero.mpr hq0)
    by_cases ht0 : t = 0
    · have hs1 : s = 1 := by linarith
      simpa [hs1, ht0] using hq.symm
    have htv : t • v = (k - s) • u := by
      rw [sub_smul, he, hq']
      abel
    have hv : v = (t⁻¹ * (k - s)) • u := by
      rw [mul_smul, ← htv, inv_smul_smul₀ ht0]
    change 0 < InnerProductGeometry.angle u v at hpos
    change InnerProductGeometry.angle u v < Real.pi / 2 at hlt
    rcases lt_trichotomy (t⁻¹ * (k - s)) 0 with hz | hz | hz
    · rw [hv, InnerProductGeometry.angle_smul_right_of_neg _ _ hz,
        InnerProductGeometry.angle_self_neg_of_nonzero hu] at hlt
      linarith [Real.pi_pos]
    · rw [hv, hz, zero_smul, InnerProductGeometry.angle_zero_right] at hlt
      exact (lt_irrefl _ hlt).elim
    · rw [hv, InnerProductGeometry.angle_smul_right_of_pos _ _ hz,
        InnerProductGeometry.angle_self hu] at hpos
      exact (lt_irrefl _ hpos).elim

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
