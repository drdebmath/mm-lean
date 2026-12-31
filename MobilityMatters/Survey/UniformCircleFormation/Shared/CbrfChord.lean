module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfCrossZero

@[expose] public section

/-!
# Shared chord lemma for uniform circle formation in ASYNC

Elementary plane geometry: a point of the chord from `p` (off the line of `w`) to a point on the
ray of `w` is `p`, the endpoint, or strictly on the side of `p` and strictly closer in angle to `w`.
Previously proved three times: `cbrf_chord` (AsyncCircleLookCentralHalfRaysFreshB.lean),
`cbo_chord` (AsyncCircleLookCentralHalfSafeBOffLine.lean) and `hdo_chord`
(AsyncCircleLookHalfDiskOuterPaths.lean); cleanup task #4990. The old names remain as thin
applications.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_chord_angle`, `ucf_chord` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Scaling the second argument `v` of `cross w v` by the scalar `c` scales the result by `c`: `cross w (c • v) = c * cross w v`. -/
theorem ucf_chord_cross_smul (w v : P) (c : ℝ) : cross w (c • v) = c * cross w v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- The cross product of a vector `w` with itself is `0`. -/
theorem ucf_chord_cross_self (w : P) : cross w w = 0 := by
  simp only [cross]; ring

/-- Scaling the second argument `v` of `dot w v` by the scalar `c` scales the result by `c`: `dot w (c • v) = c * dot w v`. -/
theorem ucf_chord_dot_smul (w v : P) (c : ℝ) : dot w (c • v) = c * dot w v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

/-- The cosine of the angle between `w` and `v` is their dot product divided by the product of their norms. -/
theorem ucf_chord_cos (w v : P) :
    Real.cos (InnerProductGeometry.angle w v) = dot w v / (‖w‖ * ‖v‖) := by
  rw [InnerProductGeometry.cos_angle, inner_eq_dot]

/-- Pythagorean identity for `w` and `v`: the squares of `cross w v` and `dot w v` add up to `dot w w * dot v v`. -/
theorem ucf_chord_id (w v : P) : cross w v ^ 2 + dot w v ^ 2 = dot w w * dot v v := by
  simp only [cross, dot]; ring

/-- If `w ≠ 0`, then `dot w w` is strictly positive. -/
theorem ucf_chord_dot_pos {w : P} (hw : w ≠ 0) : 0 < dot w w := by
  rw [← ucf_norm_sq]; exact pow_pos (norm_pos_iff.2 hw) 2

/-- Moving from `v` towards the ray of `w` strictly decreases the angle from `w`. -/
theorem ucf_chord_angle {w v : P} {α β : ℝ} (hw : w ≠ 0) (hc : cross w v ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) :
    InnerProductGeometry.angle w (α • v + β • w) < InnerProductGeometry.angle w v := by
  have hcy : cross w (α • v + β • w) = α * cross w v := by
    rw [chg_cross_add, ucf_chord_cross_smul, ucf_chord_cross_smul, ucf_chord_cross_self]; ring
  have hy0 : α • v + β • w ≠ 0 := by
    intro h; rw [h, ucf_cross_zero] at hcy
    exact hc ((mul_eq_zero.1 hcy.symm).resolve_left hα.ne')
  have hv0 : v ≠ 0 := by intro h; rw [h, ucf_cross_zero] at hc; exact hc rfl
  by_contra hle
  push Not at hle
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg w v)
    (InnerProductGeometry.angle_le_pi w (α • v + β • w)) hle
  rw [ucf_chord_cos, ucf_chord_cos] at hcos
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hny : 0 < ‖α • v + β • w‖ := norm_pos_iff.2 hy0
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcos
  have hA : dot w (α • v + β • w) = α * dot w v + β * dot w w := by
    rw [chg_dot_add, ucf_chord_dot_smul, ucf_chord_dot_smul]
  have hY : dot (α • v + β • w) (α • v + β • w) =
      α ^ 2 * dot v v + 2 * α * β * dot w v + β ^ 2 * dot w w := by
    simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hny2 := ucf_norm_sq (α • v + β • w)
  have hnv2 := ucf_norm_sq v
  have hid := ucf_chord_id w v
  have hW := ucf_chord_dot_pos hw
  have hc2 : 0 < cross w v ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  rw [hA] at hcos
  generalize ‖α • v + β • w‖ = ny at hny hny2 hcos
  generalize dot (α • v + β • w) (α • v + β • w) = Y at hY hny2
  generalize ‖v‖ = nv at hnv hnv2 hcos
  generalize dot w v = d at hcos hY hid
  generalize ‖w‖ = nw at hnw hcos
  generalize cross w v = c at hc2 hid
  generalize dot v v = V at hY hnv2 hid
  generalize dot w w = W at hY hid hW hcos
  have key : (α * d + β * W) * nv ≤ d * ny := by
    have h1 : nw * ((α * d + β * W) * nv) ≤ nw * (d * ny) := by
      calc nw * ((α * d + β * W) * nv) = (α * d + β * W) * (nw * nv) := by ring
        _ ≤ d * (nw * ny) := hcos
        _ = nw * (d * ny) := by ring
    exact le_of_mul_le_mul_left h1 hnw
  have hkey : ((α * d + β * W) * nv - d * ny) * ((α * d + β * W) * nv + d * ny) =
      β * c ^ 2 * (2 * α * d + β * W) := by
    linear_combination (α * d + β * W) ^ 2 * hnv2 - d ^ 2 * hny2 - d ^ 2 * hY
      - β * (2 * α * d + β * W) * hid
  rcases le_or_gt (α * d + β * W) 0 with hA0 | hA0
  · have hd0 : d < 0 := by
      by_contra hd; push Not at hd
      nlinarith [mul_pos hβ hW, mul_nonneg hα.le hd]
    have h1 : (α * d + β * W) * nv - d * ny ≤ 0 := by linarith
    have h2 : (α * d + β * W) * nv + d * ny < 0 := by
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hA0, hnv.le⟩), mul_neg_of_neg_of_pos hd0 hny]
    have h3 : β * c ^ 2 * (2 * α * d + β * W) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hβ hc2) (by nlinarith [mul_neg_of_pos_of_neg hα hd0])
    nlinarith [mul_nonneg (neg_nonneg.2 h1) (neg_nonneg.2 h2.le)]
  · have hd0 : 0 < d := by
      by_contra hd; push Not at hd
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hd, hny.le⟩), mul_pos hA0 hnv]
    have h1 : (α * d + β * W) * nv - d * ny ≤ 0 := by linarith
    have h2 : 0 ≤ (α * d + β * W) * nv + d * ny := by
      nlinarith [mul_pos hA0 hnv, mul_pos hd0 hny]
    have h3 : 0 < β * c ^ 2 * (2 * α * d + β * W) :=
      mul_pos (mul_pos hβ hc2) (by nlinarith [mul_pos hα hd0])
    nlinarith [mul_nonneg (neg_nonneg.2 h1) h2]

/-- A point of the chord from `p` to a point `A` on the ray of `w` (with `p` off the line of `w`)
is `p`, `A`, or strictly on the side of `p` and strictly closer in angle to `w`. -/
theorem ucf_chord {o p A q w : P} {k : ℝ} (hw : w ≠ 0) (hk : 0 < k) (hA : A - o = k • w)
    (hp : cross w (p - o) ≠ 0) (hq : q ∈ segment ℝ p A) :
    q = p ∨ q = A ∨ (0 < cross w (q - o) * cross w (p - o) ∧
      InnerProductGeometry.angle w (q - o) < InnerProductGeometry.angle w (p - o)) := by
  have hA' : A = k • w + o := eq_add_of_sub_eq hA
  subst hA'
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  rcases ht0.lt_or_eq with h0 | h0
  · rcases ht1.lt_or_eq with h1 | h1
    · right; right
      have hq' : p + t • (k • w + o - p) - o = (1 - t) • (p - o) + (t * k) • w := by module
      rw [hq', chg_cross_add, ucf_chord_cross_smul, ucf_chord_cross_smul, ucf_chord_cross_self]
      refine ⟨?_, ucf_chord_angle hw hp (by linarith) (mul_pos h0 hk)⟩
      have h1t : 0 < 1 - t := by linarith
      have h2 : ((1 - t) * cross w (p - o) + t * k * 0) * cross w (p - o) =
          (1 - t) * (cross w (p - o) * cross w (p - o)) := by ring
      rw [h2]; exact mul_pos h1t (mul_self_pos.2 hp)
    · right; left; rw [h1]; show p + (1 : ℝ) • (k • w + o - p) = k • w + o
      rw [one_smul]; abel
  · left; rw [← h0]; show p + (0 : ℝ) • (k • w + o - p) = p
    rw [zero_smul, add_zero]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
