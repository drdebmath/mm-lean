module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a segment that meets no other ray lies in one sector

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 (a turning robot sweeps an
arc free of the other robots' rays, so it stays in one open main sector) and Lemma 5.3.4 p. 59
(`EarlyRadial`). Subtask of #1291.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61, sector of a free segment | `coRadialExit_sameSector_of_segment` | PROVED |

Proof notes. With `X`, `D` the complex vectors from `c` to `x`, `d` and `X * ω = D`, the point
`(1 - s) • x + s • d` has vector `X * ((1 - s) + s ω)`. Since the segment avoids `c`, the path
`(1 - s) + s ω` stays in the slit plane (a segment from `1` to a non-positive real meets `0`), so
its argument is continuous. If `arg ω ≤ 0`, then `cw c x d = -arg ω`, and an `e ∈ E` with
`cw c x e ≤ cw c x d` would, by the intermediate value theorem, give a segment point with the
same clockwise angle from `x` as `e`, hence on the ray of `e`: excluded. Otherwise swap `x` and
`d` (`ω⁻¹`, `Complex.arg_inv`). The angle helpers (`ucf_*`) come from
`Shared/Helpers03`; the complex-vector helpers keep the prefix `crx_`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `w` and `z` have the same clockwise angle from `e` around `c` (`h : cw c e w = cw c e z`), then the vectors `w - c` and `z - c` lie on the same real ray (`SameRay ℝ (w - c) (z - c)`). -/
theorem crx_cw_sameRay {c e w z : P} (h : cw c e w = cw c e z) : SameRay ℝ (w - c) (z - c) :=
  ucf_sameRay_of_arg (ucf_cw_eq_zero (by rw [ucf_cw_trans c e w z, h, sub_self, ucf_tm_zero]))

/-- The vector from `c` to `p` as a complex number (the argument of `argAt c p`). -/
noncomputable def crx_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

/-- If the complex vector `crx_z c p` from `c` to `p` is zero (`h : crx_z c p = 0`), then `p = c`. -/
theorem crx_eq_of_z_zero {c p : P} (h : crx_z c p = 0) : p = c := by
  unfold crx_z at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im] at h0 h1
  have : p - c = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact sub_eq_zero.1 this

/-- If `p` is distinct from `c` (`hp : p ≠ c`), then the complex vector `crx_z c p` from `c` to `p` is nonzero (`crx_z c p ≠ 0`). -/
theorem crx_z_ne {c p : P} (hp : p ≠ c) : crx_z c p ≠ 0 := fun h => hp (crx_eq_of_z_zero h)

/-- For real weights `p` and `q` with `hpq : p + q = 1`, the complex vector `crx_z c (p • x + q • d)` from `c` to the affine combination `p • x + q • d` equals `(p : ℂ) * crx_z c x + (q : ℂ) * crx_z c d`. -/
theorem crx_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    crx_z c (p • x + q • d) = (p : ℂ) * crx_z c x + (q : ℂ) * crx_z c d := by
  apply Complex.ext
  · simp [crx_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [crx_z]
    linear_combination (c.ofLp 1) * hpq

/-- Given `ω : ℂ` with `hω : crx_z c x * ω = crx_z c d`, for any `s : ℝ` the complex vector `crx_z c ((1 - s) • x + s • d)` factors as `crx_z c x * (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω)`. -/
theorem crx_z_seg {c x d : P} {ω : ℂ} (hω : crx_z c x * ω = crx_z c d) (s : ℝ) :
    crx_z c ((1 - s) • x + s • d) = crx_z c x * (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) := by
  rw [crx_z_comb c x d (by ring : (1 - s) + s = 1), ← hω]; ring

/-- If `hX : crx_z c x ≠ 0`, `hQ : Q ≠ 0`, and `h : crx_z c y = crx_z c x * Q`, then the clockwise angle `cw c x y` from `x` to `y` around `c` equals `toIcoMod Real.two_pi_pos 0 (-Complex.arg Q)`. -/
theorem crx_cw_of_mul {c x y : P} {Q : ℂ} (hX : crx_z c x ≠ 0) (hQ : Q ≠ 0)
    (h : crx_z c y = crx_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) := by
  have hA := Complex.arg_mul_coe_angle hX hQ
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hA
  obtain ⟨k, hk⟩ := hA
  show toIcoMod Real.two_pi_pos 0 (Complex.arg (crx_z c x) - Complex.arg (crx_z c y)) = _
  rw [h]
  refine (toIcoMod_eq_toIcoMod Real.two_pi_pos).2 ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination hk

/-- Along a segment avoiding `c`, the path `(1 - s) + s ω` stays in the slit plane. -/
theorem crx_slit {c x d : P} (hc : ∀ a ∈ segment ℝ x d, a ≠ c) {ω : ℂ}
    (hω : crx_z c x * ω = crx_z c d) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) ∈ Complex.slitPlane := by
  have hre : ∀ s : ℝ, (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω).re = (1 - s) + s * ω.re := by
    intro s
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have him : ∀ s : ℝ, (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω).im = s * ω.im := by
    intro s
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add]
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) ≠ 0 := by
    intro s hs h0
    apply hc ((1 - s) • x + s • d) ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    apply crx_eq_of_z_zero
    rw [crx_z_seg hω, h0, mul_zero]
  intro s hs
  rw [Complex.mem_slitPlane_iff]
  by_contra hn
  push Not at hn
  obtain ⟨hr, hi⟩ := hn
  rw [hre] at hr
  rw [him] at hi
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · have : (1 - s) + s * ω.re = 1 := by rw [← h]; ring
      linarith
    · exact h
  have hωim : ω.im = 0 := by
    rcases mul_eq_zero.1 hi with h | h
    · linarith
    · exact h
  have e1 : s * (1 - ω.re) = s - s * ω.re := by ring
  have ha : 0 < 1 - ω.re := by
    by_contra hn
    push Not at hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.1 hn
    linarith
  have hk : (1 - ω.re)⁻¹ * (1 - ω.re) = 1 := inv_mul_cancel₀ ha.ne'
  have hpos : 0 < (1 - ω.re)⁻¹ := inv_pos.2 ha
  have hle : (1 - ω.re)⁻¹ ≤ s :=
    le_of_mul_le_mul_right (by rw [hk]; linarith) ha
  apply hzero (1 - ω.re)⁻¹ ⟨hpos.le, by linarith [hs.2]⟩
  apply Complex.ext
  · rw [hre, Complex.zero_re]
    have e2 : (1 - ω.re)⁻¹ * (1 - ω.re) = (1 - ω.re)⁻¹ - (1 - ω.re)⁻¹ * ω.re := by ring
    linarith
  · rw [him, Complex.zero_im, hωim, mul_zero]

/-- The core: with `X * ω = D` and `arg ω ≤ 0`, the segment's clockwise sweep from `x` to `d`
meets no ray of `E`. -/
theorem crx_core {c x d : P} {E : Finset P}
    (hc : ∀ a ∈ segment ℝ x d, a ≠ c)
    (hE : ∀ z ∈ E, ∀ a ∈ segment ℝ x d, ¬ SameRay ℝ (a - c) (z - c))
    (ω : ℂ) (hω : crx_z c x * ω = crx_z c d) (harg : Complex.arg ω ≤ 0) :
    ∀ e ∈ E, cw c x d < cw c x e := by
  have hx : x ≠ c := hc x (left_mem_segment ℝ x d)
  have hd : d ≠ c := hc d (right_mem_segment ℝ x d)
  have hX := crx_z_ne hx
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hω
    exact crx_z_ne hd hω.symm
  have hslit := crx_slit hc hω
  have hcwd : cw c x d = -Complex.arg ω := by
    rw [crx_cw_of_mul hX hω0 hω.symm]
    exact ucf_tm_nonneg (by linarith)
      (by linarith [Complex.neg_pi_lt_arg ω, Real.pi_pos])
  intro e he
  by_contra hlt
  push Not at hlt
  obtain ⟨h0, h1⟩ := ucf_cw_mem c x e
  have hcont : ContinuousOn (fun s : ℝ => Complex.arg (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω))
      (Set.Icc 0 1) := by
    intro s hs
    exact ((Complex.continuousAt_arg (hslit s hs)).comp
      (f := fun s : ℝ => (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω)) (by fun_prop)).continuousWithinAt
  have hf0 : Complex.arg (((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ω) = 0 := by simp
  have hf1 : Complex.arg (((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω) = Complex.arg ω := by simp
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
    (show -(cw c x e) ∈
        Set.Icc (Complex.arg (((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω))
          (Complex.arg (((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ω)) by
      rw [hf1, hf0]; constructor <;> linarith)
  have hfs' : Complex.arg (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) = -(cw c x e) := hfs
  have hQ0 : (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) ≠ 0 := Complex.slitPlane_ne_zero (hslit s hs)
  have hcwy := crx_cw_of_mul hX hQ0 (crx_z_seg hω s)
  rw [hfs', neg_neg, ucf_tm_nonneg h0 h1] at hcwy
  exact hE e he ((1 - s) • x + s • d) ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    (crx_cw_sameRay hcwy)

/-- If the segment from `x` to `d` avoids `c` and no point of it lies on the ray from `c` through
any point of `E`, then `x` and `d` lie in the same open main sector of `E` around `c`. -/
theorem coRadialExit_sameSector_of_segment {c x d : P} {E : Finset P}
    (hc : ∀ a ∈ segment ℝ x d, a ≠ c)
    (hE : ∀ z ∈ E, ∀ a ∈ segment ℝ x d, ¬ SameRay ℝ (a - c) (z - c)) :
    SameSector c E x d := by
  have hx : x ≠ c := hc x (left_mem_segment ℝ x d)
  have hX := crx_z_ne hx
  obtain ⟨ω, hω⟩ : ∃ ω, crx_z c x * ω = crx_z c d :=
    ⟨(crx_z c x)⁻¹ * crx_z c d, by
      rw [← mul_assoc, mul_inv_cancel₀ hX, one_mul]⟩
  by_cases harg : Complex.arg ω ≤ 0
  · exact Or.inl (crx_core hc hE ω hω harg)
  · right
    have hslit1 : ω ∈ Complex.slitPlane := by
      have := crx_slit hc hω 1 ⟨zero_le_one, le_rfl⟩
      simpa using this
    have hω0 : ω ≠ 0 := Complex.slitPlane_ne_zero hslit1
    have hπ : Complex.arg ω ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit1
    have hc' : ∀ a ∈ segment ℝ d x, a ≠ c := by simpa only [segment_symm ℝ d x] using hc
    have hE' : ∀ z ∈ E, ∀ a ∈ segment ℝ d x, ¬ SameRay ℝ (a - c) (z - c) := by
      simpa only [segment_symm ℝ d x] using hE
    refine crx_core hc' hE' ω⁻¹ ?_ ?_
    · rw [← hω, mul_assoc, mul_inv_cancel₀ hω0, mul_one]
    · rw [Complex.arg_inv]
      split_ifs with h
      · exact absurd h hπ
      · linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
