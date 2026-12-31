module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk ray clause, a case-B chord approaches its anchor

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 (halfDiskMoves, AsyncCircleAlgorithm.lean)
and Lemmas 5.3.4–5.3.6, pp. 59–63. Run-free geometry piece of task #2455
(`centralHalf_step_rays`, AsyncCircleLookCentralHalfInvStepRays.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk ray clause | `centralHalf_rays_caseB_mover` | PROVED |
| plane geometry (helpers) | `crbm_inner`, `crbm_norm_sq`, `crbm_key`, `crbm_core` | PROVED |

Proof notes. With `o` the centre, `w = e - o`, `y = x - o`, a point of the chord is
`x' - o = a • y + c • w` with `a, c > 0` (`antiFoot S e - o` is a positive multiple of `w`).
`cross v` is linear and kills `w`, so `cross v (x' - o) = a * cross v y ≠ 0`. For the angle,
compare cosines: with `p = ⟪w, y⟫`, `n = ‖w‖²`, `q = ‖y‖²`, Lagrange's identity gives
`n q - p² = cross w y ² > 0` (`w ∥ v`), and
`((a p + c n) ‖y‖)² - (p ‖x' - o‖)² = c (n q - p²) (2 a p + c n)`, which settles each sign case
(`crbm_key`); `arccos` is strictly antitone.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The inner product of the plane in coordinates. -/
theorem crbm_inner (u w : P) : inner ℝ u w = dot u w := by
  simp only [dot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The squared norm of the plane in coordinates. -/
theorem crbm_norm_sq (u : P) : ‖u‖ ^ 2 = dot u u := by
  rw [← real_inner_self_eq_norm_sq, crbm_inner]

/-- Moving along `w` increases the normalised component on `w` when `y` is not parallel to `w`. -/
theorem crbm_key {a c p n q Y Z : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) (hY : 0 ≤ Y)
    (hZ : 0 < Z) (hYq : Y ^ 2 = q) (hZq : Z ^ 2 = a ^ 2 * q + 2 * a * c * p + c ^ 2 * n)
    (hcs : p ^ 2 < n * q) : p * Z < (a * p + c * n) * Y := by
  have hD : ((a * p + c * n) * Y) ^ 2 - (p * Z) ^ 2 = c * (n * q - p ^ 2) * (2 * a * p + c * n) := by
    rw [mul_pow, mul_pow, hYq, hZq]; ring
  have hcs' : 0 < n * q - p ^ 2 := by linarith
  have hcq : 0 < c * (n * q - p ^ 2) := mul_pos hc hcs'
  rcases le_or_gt 0 p with hp | hp
  · have hP : 0 < a * p + c * n := by positivity
    have h2 : 0 < 2 * a * p + c * n := by positivity
    have hpos : 0 < c * (n * q - p ^ 2) * (2 * a * p + c * n) := mul_pos hcq h2
    by_contra h
    push Not at h
    have h0 : 0 ≤ (a * p + c * n) * Y := by positivity
    have := mul_self_le_mul_self h0 h
    nlinarith
  · rcases le_or_gt 0 (a * p + c * n) with hP | hP
    · have h1 : p * Z < 0 := mul_neg_of_neg_of_pos hp hZ
      have h0 : 0 ≤ (a * p + c * n) * Y := mul_nonneg hP hY
      linarith
    · have hap : a * p < 0 := mul_neg_of_pos_of_neg ha hp
      have h2 : 2 * a * p + c * n < 0 := by linarith
      have hneg : c * (n * q - p ^ 2) * (2 * a * p + c * n) < 0 := mul_neg_of_pos_of_neg hcq h2
      by_contra h
      push Not at h
      have h0 : 0 ≤ -(p * Z) := by nlinarith
      have h3 : -(p * Z) ≤ -((a * p + c * n) * Y) := by linarith
      have := mul_self_le_mul_self h0 h3
      nlinarith

/-- The coordinate core of `centralHalf_rays_caseB_mover`. -/
theorem crbm_core {v y w z : P} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hz0 : z.ofLp 0 = a * y.ofLp 0 + c * w.ofLp 0) (hz1 : z.ofLp 1 = a * y.ofLp 1 + c * w.ofLp 1)
    (hw : 0 < dot w w) (hce : cross v w = 0) (hcy : cross v y ≠ 0) :
    InnerProductGeometry.angle w z < InnerProductGeometry.angle w y ∧ cross v z ≠ 0 := by
  have hcz : cross v z = a * cross v y := by
    simp only [cross, hz0, hz1] at hce ⊢; linear_combination c * hce
  have hcz0 : cross v z ≠ 0 := by rw [hcz]; exact mul_ne_zero ha.ne' hcy
  refine ⟨?_, hcz0⟩
  have hwy : cross w y ≠ 0 := by
    intro h
    have e0 : w.ofLp 0 * cross v y = v.ofLp 0 * cross w y + y.ofLp 0 * cross v w := by
      simp only [cross]; ring
    have e1 : w.ofLp 1 * cross v y = v.ofLp 1 * cross w y + y.ofLp 1 * cross v w := by
      simp only [cross]; ring
    rw [h, hce] at e0 e1
    have w0 : w.ofLp 0 = 0 := (mul_eq_zero.1 (by linarith [e0])).resolve_right hcy
    have w1 : w.ofLp 1 = 0 := (mul_eq_zero.1 (by linarith [e1])).resolve_right hcy
    simp only [dot, w0, w1] at hw; linarith
  have hy : y ≠ 0 := by rintro rfl; apply hcy; simp [cross]
  have hz : z ≠ 0 := by rintro rfl; apply hcz0; simp [cross]
  have hw0 : w ≠ 0 := by rintro rfl; simp [dot] at hw
  have hY := norm_pos_iff.2 hy
  have hZ := norm_pos_iff.2 hz
  have hW := norm_pos_iff.2 hw0
  have hdz : dot w z = a * dot w y + c * dot w w := by simp only [dot, hz0, hz1]; ring
  have hzz : dot z z = a ^ 2 * dot y y + 2 * a * c * dot w y + c ^ 2 * dot w w := by
    simp only [dot, hz0, hz1]; ring
  have hcs : dot w y ^ 2 < dot w w * dot y y := by
    have hid : dot w w * dot y y = cross w y ^ 2 + dot w y ^ 2 := by simp only [dot, cross]; ring
    have : 0 < cross w y ^ 2 := by positivity
    linarith
  have key := crbm_key (p := dot w y) (n := dot w w) (q := dot y y) ha hc hw hY.le hZ
    (crbm_norm_sq y) (by rw [crbm_norm_sq, hzz]) hcs
  unfold InnerProductGeometry.angle
  have b1 := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one w y)
  have b2 := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one w z)
  apply Real.arccos_lt_arccos b1.1 _ b2.2
  rw [div_lt_div_iff₀ (by positivity) (by positivity), crbm_inner, crbm_inner, hdz]
  have h := mul_lt_mul_of_pos_left key hW
  convert h using 1 <;> ring

/-- Along a case-B chord from a point `x` off the principal line to `antiFoot S e` (with `e` on
`SEC` and on the line), the angular distance to `e` strictly decreases, and the chord stays off the
line until its endpoint. -/
theorem centralHalf_rays_caseB_mover {S : Finset P} {v x x' e : P} (hR : 0 < radius S)
    (he : OnSEC S e) (hv : v ≠ 0) (hce : cross v (e - center S) = 0)
    (hcx : cross v (x - center S) ≠ 0) (hx' : x' ∈ segment ℝ x (antiFoot S e)) (hne : x' ≠ x)
    (hnA : x' ≠ antiFoot S e) :
    theta S e x' < theta S e x ∧ cross v (x' - center S) ≠ 0 := by
  -- `v ≠ 0` already follows from `hcx`
  clear hv
  have hdist : dist e (center S) = radius S := he
  obtain ⟨a, b, ha, hb, hab, hxe⟩ := hx'
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hnA; rw [← hxe, show b = 1 by linarith]; simp
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hne; rw [← hxe, show a = 1 by linarith]; simp
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hk0 : 0 < radius S / 3 / dist e (center S) := by rw [hdist]; positivity
  have hc : 0 < b * (radius S / 3 / dist e (center S)) := mul_pos hb' hk0
  have hz0 : (x' - center S).ofLp 0 = a * (x - center S).ofLp 0
      + b * (radius S / 3 / dist e (center S)) * (e - center S).ofLp 0 := by
    rw [← hxe]
    simp only [antiFoot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (center S).ofLp 0 * hab
  have hz1 : (x' - center S).ofLp 1 = a * (x - center S).ofLp 1
      + b * (radius S / 3 / dist e (center S)) * (e - center S).ofLp 1 := by
    rw [← hxe]
    simp only [antiFoot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (center S).ofLp 1 * hab
  have hw : 0 < dot (e - center S) (e - center S) := by
    rw [← chg_dist_sq_dot, hdist]; positivity
  have := crbm_core ha' hc hz0 hz1 hw hce hcx
  unfold theta EuclideanGeometry.angle
  simpa only [vsub_eq_sub] using this

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
