module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c), Pre-regular slides from the threshold to `R`

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46, Lemmas 5.2.7, 5.2.15
pp. 42-44; supporting polygon / Pre-regular §4.1 p. 19. Subtask of #1289 (#1128, #1108).

With `A_j` the regular `m`-gon on the circle of radius `R` and `B_j` the points at distance `lam`
on the rays at angle `θ0 + α + 2πj/m`, a regular `2m`-gon centred at `c` supports `A ∪ B` for every
`lam` from `R cos(π/2m) / cos(μ - π/2m)` (`μ = min α (2π/m - α)`) up to `R`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c), construction | `bcs_build` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The point at distance `r` from the centre `c` in direction `t`: `c` plus the vector `(r * Real.cos t, r * Real.sin t)`. The radius `r` and angle `t` are unrestricted, so a negative `r` gives the opposite direction. -/
def bcs_polarPoint (c : P) (r t : ℝ) : P :=
  c + !₂[r * Real.cos t, r * Real.sin t]

/-- The scalar projection of the displacement `x - c` onto the unit direction `(Real.cos t, Real.sin t)`, computed from the coordinates of `x` and `c`. It is the signed distance from the line through `c` perpendicular to that direction, measured along the direction itself. -/
def bcs_normalValue (c : P) (t : ℝ) (x : P) : ℝ :=
  (x.ofLp 0 - c.ofLp 0) * Real.cos t + (x.ofLp 1 - c.ofLp 1) * Real.sin t

/-- The normal value at angle `t` of the polar point at radius `r` and angle `u` about `c` is `r * Real.cos (u - t)`: only the angle between the point and the normal direction matters, and the value is the radius times the cosine of that difference. -/
theorem bcs_normalValue_polar (c : P) (r t u : ℝ) :
    bcs_normalValue c t (bcs_polarPoint c r u) = r * Real.cos (u - t) := by
  simp [bcs_normalValue, bcs_polarPoint, PiLp.add_apply, Real.cos_sub] <;> ring

/-- For a convex combination `a • x + b • y` with `a + b = 1`, the normal value about `c` in direction `t` is the same convex combination of the normal values of `x` and `y`. No sign conditions on `a` or `b` are assumed beyond `hab`. -/
theorem bcs_normalValue_combo (c : P) (t : ℝ) (x y : P) {a b : ℝ}
    (hab : a + b = 1) :
    bcs_normalValue c t (a • x + b • y) =
      a * bcs_normalValue c t x + b * bcs_normalValue c t y := by
  simp only [bcs_normalValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

/-- A point `z` on the closed segment from `x` to `y` has normal value at most `H` (about `c`, in direction `t`) whenever both endpoints have normal value at most `H`. This is the bound form of convexity of the half-plane `bcs_normalValue c t · ≤ H`. -/
theorem bcs_normalValue_segment {c x y z : P} {t H : ℝ}
    (hz : z ∈ segment ℝ x y) (hx : bcs_normalValue c t x ≤ H)
    (hy : bcs_normalValue c t y ≤ H) : bcs_normalValue c t z ≤ H := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [bcs_normalValue_combo c t x y hab]
  calc
    _ ≤ a * H + b * H :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = H := by rw [← add_mul, hab, one_mul]

/-- The strict form of `bcs_normalValue_segment` for the open segment: if `z` lies on the open segment from `x` to `y`, both endpoints have normal value at most `H`, and at least one endpoint has normal value strictly below `H`, then `z` itself has normal value strictly below `H`. -/
theorem bcs_normalValue_openSegment {c x y z : P} {t H : ℝ}
    (hz : z ∈ openSegment ℝ x y) (hx : bcs_normalValue c t x ≤ H)
    (hy : bcs_normalValue c t y ≤ H)
    (hlt : bcs_normalValue c t x < H ∨ bcs_normalValue c t y < H) :
    bcs_normalValue c t z < H := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hsum : a * H + b * H = H := by rw [← add_mul, hab, one_mul]
  rw [bcs_normalValue_combo c t x y hab, ← hsum]
  rcases hlt with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left hy hb.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx ha.le)
      (mul_lt_mul_of_pos_left h hb)

/-- Cosine is even: `Real.cos |u| = Real.cos u` for every real `u`, since `|u|` is either `u` or `-u` and cosine takes the same value at both. -/
theorem bcs_cos_abs (u : ℝ) : Real.cos |u| = Real.cos u := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.cos_neg]

/-- If `0 ≤ d ≤ Real.pi` and `|u| ≤ d`, then `Real.cos d ≤ Real.cos u`. Cosine is decreasing on `[0, Real.pi]`, so a smaller absolute angle has the larger cosine, with `d` as the worst case in the window. -/
theorem bcs_cos_window {u d : ℝ} (hd : 0 ≤ d) (hdπ : d ≤ Real.pi) (hu : |u| ≤ d) :
    Real.cos d ≤ Real.cos u := by
  calc
    Real.cos d ≤ Real.cos |u| :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hu.trans hdπ⟩ ⟨hd, hdπ⟩ hu
    _ = Real.cos u := bcs_cos_abs u

/-- For `0 ≤ d ≤ |u|` with `|u| ≤ 2 * Real.pi - d`, the cosine lies below the cosine at the band edge: `Real.cos u ≤ Real.cos d`. The bound is strict when both inequalities are strict, `d < |u| < 2 * Real.pi - d`, reflecting strict decrease of cosine up to `Real.pi` and its periodicity. -/
theorem bcs_cos_band {u d : ℝ} (hd : 0 ≤ d) (hl : d ≤ |u|)
    (hh : |u| ≤ 2 * Real.pi - d) :
    Real.cos u ≤ Real.cos d ∧
      (d < |u| → |u| < 2 * Real.pi - d → Real.cos u < Real.cos d) := by
  let v := min |u| (2 * Real.pi - |u|)
  have hv : d ≤ v := le_min hl (by linarith)
  have hvπ : v ≤ Real.pi := by
    by_cases h : |u| ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hcv : Real.cos v = Real.cos u := by
    by_cases h : |u| ≤ 2 * Real.pi - |u|
    · exact (congrArg Real.cos (min_eq_left h)).trans (bcs_cos_abs u)
    · calc
        Real.cos v = Real.cos (2 * Real.pi - |u|) :=
          congrArg Real.cos (min_eq_right (le_of_not_ge h))
        _ = Real.cos |u| := by
          rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
          ring
        _ = Real.cos u := bcs_cos_abs u
  have hdm : d ∈ Set.Icc 0 Real.pi := ⟨hd, hv.trans hvπ⟩
  have hvm : v ∈ Set.Icc 0 Real.pi := ⟨hd.trans hv, hvπ⟩
  rw [← hcv]
  refine ⟨Real.strictAntiOn_cos.antitoneOn hdm hvm hv, ?_⟩
  intro hl' hh'
  exact Real.strictAntiOn_cos hdm hvm (lt_min hl' (by linarith))

/-- For `3 ≤ m`, the half-step `d = Real.pi / (2 * m)` satisfies `0 < d < Real.pi / 2` and `2 * Real.pi / m = 4 * d`, so one full angular step of an `m`-gon is four half-steps. -/
theorem bcs_halfstep {m : ℕ} (hm : 3 ≤ m) :
    let d : ℝ := Real.pi / (2 * m)
    0 < d ∧ d < Real.pi / 2 ∧ 2 * Real.pi / m = 4 * d := by
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < (m : ℝ) - 1 by linarith)]
  · field_simp [hm₀.ne'] <;> ring

/-- A polar point on the circle of radius `r` at angle `t + u`, with `0 < r`, `0 < ρ`, `0 < d < Real.pi / 2` and `-d ≤ u ≤ d`, lies on the chord joining the polar points of radius `ρ` at angles `t - d` and `t + d`, provided its normal value along the chord matches the chord's, i.e. `r * Real.cos u = ρ * Real.cos d`. -/
theorem bcs_polar_on_chord {c : P} {ρ r t u d : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hd : 0 < d) (hdπ : d < Real.pi / 2) (hlo : -d ≤ u) (hhi : u ≤ d)
    (he : r * Real.cos u = ρ * Real.cos d) :
    bcs_polarPoint c r (t + u) ∈
      segment ℝ (bcs_polarPoint c ρ (t - d)) (bcs_polarPoint c ρ (t + d)) := by
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hcos := bcs_cos_window hd.le (by linarith [Real.pi_pos]) (abs_le.2 ⟨hlo, hhi⟩)
  have hrρ : r ≤ ρ := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left hcos hr.le
    have h₂ := mul_lt_mul_of_pos_right h hcosd
    linarith only [h₁, h₂, he]
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  have hdm : d ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hdπ.le⟩
  have hnm : -d ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hum : u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hnm.1.trans hlo, hhi.trans hdm.2⟩
  have hs₁ := Real.strictMonoOn_sin.monotoneOn hnm hum hlo
  have hs₂ := Real.strictMonoOn_sin.monotoneOn hum hdm hhi
  rw [Real.sin_neg] at hs₁
  let D := ρ * Real.sin d
  let w := r * Real.sin u
  have hD : 0 < D := mul_pos hρ hsin
  have hw₁ : -D ≤ w := by
    have h₁ := mul_le_mul_of_nonneg_left hs₁ hr.le
    have h₂ := mul_le_mul_of_nonneg_right hrρ hsin.le
    dsimp only [D, w]
    linarith only [h₁, h₂]
  have hw₂ : w ≤ D :=
    (mul_le_mul_of_nonneg_left hs₂ hr.le).trans (mul_le_mul_of_nonneg_right hrρ hsin.le)
  let a := (D - w) / (2 * D)
  let b := (D + w) / (2 * D)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, show D - w + (D + w) = 2 * D by ring, div_self (by positivity)]
  have hc : (a + b) * (ρ * Real.cos d) = r * Real.cos u := by rw [hab, one_mul, he]
  have hs : (b - a) * (ρ * Real.sin d) = r * Real.sin u := by
    change ((D + w) / (2 * D) - (D - w) / (2 * D)) * D = w
    rw [← sub_div]
    field_simp [hD.ne'] <;> ring
  refine ⟨a, b, div_nonneg (sub_nonneg.mpr hw₂) (by positivity),
    div_nonneg (by linarith only [hw₁]) (by positivity), hab, ?_⟩
  ext i
  fin_cases i
  · simp [bcs_polarPoint, PiLp.add_apply, PiLp.smul_apply, Real.cos_sub, Real.cos_add] <;>
      linear_combination (c.ofLp 0) * hab + Real.cos t * hc - Real.sin t * hs
  · simp [bcs_polarPoint, PiLp.add_apply, PiLp.smul_apply, Real.sin_sub, Real.sin_add] <;>
      linear_combination (c.ofLp 1) * hab + Real.sin t * hc + Real.cos t * hs

/-- The `k`-th vertex `polyVertex c r φ n k` of the `n`-gon of radius `r` centred at `c` with first angle `φ` is the polar point at radius `r` and angle `φ + 2 * (k : ℝ) * (Real.pi / n)`, i.e. `φ` advanced by `k` steps of `2 * Real.pi / n`. -/
theorem bcs_vertex_angle (c : P) (r φ : ℝ) (n k : ℕ) :
    polyVertex c r φ n k =
      bcs_polarPoint c r (φ + 2 * (k : ℝ) * (Real.pi / n)) := by
  change bcs_polarPoint c r (φ + 2 * Real.pi * (k : ℝ) / n) = _
  congr 1
  ring

theorem bcs_vertex_period (c : P) (r φ : ℝ) {n : ℕ} (hn : 0 < n) (k q : ℕ) :
    polyVertex c r φ n (k + n * q) = polyVertex c r φ n k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let t := φ + 2 * Real.pi * (k : ℝ) / n
  change bcs_polarPoint c r (φ + 2 * Real.pi * ((k + n * q : ℕ) : ℝ) / n) =
    bcs_polarPoint c r t
  rw [show φ + 2 * Real.pi * ((k + n * q : ℕ) : ℝ) / n =
      t + (q : ℝ) * (2 * Real.pi) by
    dsimp only [t]
    push_cast
    field_simp [hn'] <;> ring]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show t + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (t + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring]
    simpa [bcs_polarPoint, Real.cos_add, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi] using ih

theorem bcs_vertex_cap (c : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n e k : ℕ}
    (hn : 0 < n) (he : e + 1 < n) (hk : k ≤ n) :
    let d : ℝ := Real.pi / n
    let H := ρ * Real.cos d
    let v := bcs_normalValue c (φ + (2 * (e : ℝ) + 1) * d) (polyVertex c ρ φ n k)
    v ≤ H ∧ (k ≠ e → k ≠ e + 1 → (k ≠ n ∨ e ≠ 0) → v < H) := by
  let d : ℝ := Real.pi / n
  let w : ℝ := 2 * (k : ℝ) - 2 * (e : ℝ) - 1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos Real.pi_pos hn'
  have hnd : (n : ℝ) * d = Real.pi := by
    dsimp only [d]
    field_simp [hn'.ne']
  have htop : (2 * (n : ℝ) - 1) * d = 2 * Real.pi - d := by
    calc
      _ = 2 * ((n : ℝ) * d) - d := by ring
      _ = _ := by rw [hnd]
  have he' : (e : ℝ) + 1 < (n : ℝ) := by exact_mod_cast he
  have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have he₀ : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have hwlo : -(2 * (n : ℝ) - 1) < w := by dsimp only [w]; linarith
  have hw₁ : 1 ≤ |w| := by
    by_cases h : k ≤ e
    · have h' : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast h
      have hw : w ≤ -1 := by dsimp only [w]; linarith
      rw [abs_of_nonpos (by linarith only [hw])]
      linarith only [hw]
    · have h' : (e : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show e + 1 ≤ k by omega)
      exact (show 1 ≤ w by dsimp only [w]; linarith).trans (le_abs_self w)
  have hw₂ : |w| ≤ 2 * (n : ℝ) - 1 :=
    abs_le.2 ⟨hwlo.le, by dsimp only [w]; linarith⟩
  have habs : |w * d| = |w| * d := by rw [abs_mul, abs_of_pos hd]
  have hband := bcs_cos_band hd.le
    (show d ≤ |w * d| by
      rw [habs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw₁ hd.le)
    (show |w * d| ≤ 2 * Real.pi - d by
      rw [habs, ← htop]
      exact mul_le_mul_of_nonneg_right hw₂ hd.le)
  have hvalue :
      bcs_normalValue c (φ + (2 * (e : ℝ) + 1) * d) (polyVertex c ρ φ n k) =
        ρ * Real.cos (w * d) := by
    rw [bcs_vertex_angle, bcs_normalValue_polar]
    change ρ * Real.cos ((φ + 2 * (k : ℝ) * d) - (φ + (2 * (e : ℝ) + 1) * d)) = _
    rw [show (φ + 2 * (k : ℝ) * d) - (φ + (2 * (e : ℝ) + 1) * d) = w * d by
      dsimp only [w]
      ring]
  dsimp only
  rw [hvalue]
  refine ⟨mul_le_mul_of_nonneg_left hband.1 hρ.le, ?_⟩
  intro hke hke' hwrap
  have hw₃ : 1 < |w| := by
    by_cases h : k < e
    · have h' : (k : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast (show k + 1 ≤ e by omega)
      have hw : w < -1 := by dsimp only [w]; linarith
      rw [abs_of_neg (by linarith only [hw])]
      linarith only [hw]
    · have h' : (e : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show e + 2 ≤ k by omega)
      exact (show 1 < w by dsimp only [w]; linarith).trans_le (le_abs_self w)
  have hw₄ : |w| < 2 * (n : ℝ) - 1 := by
    refine abs_lt.2 ⟨hwlo, ?_⟩
    rcases hwrap with h | h
    · have h' : (k : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_ne hk h)
      dsimp only [w]
      linarith
    · have h' : 0 < (e : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
      dsimp only [w]
      linarith
  apply mul_lt_mul_of_pos_left _ hρ
  apply hband.2
  · rw [habs]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hw₃ hd
  · rw [habs, ← htop]
    exact mul_lt_mul_of_pos_right hw₄ hd

theorem bcs_shift_image (c : P) (r θ : ℝ) {m : ℕ} (hm : 0 < m) :
    (Finset.range m).image (polyVertex c r (θ + 2 * Real.pi / m) m) =
      (Finset.range m).image (polyVertex c r θ m) := by
  have hshift (j : ℕ) :
      polyVertex c r (θ + 2 * Real.pi / m) m j = polyVertex c r θ m (j + 1) := by
    rw [bcs_vertex_angle, bcs_vertex_angle]
    congr 1
    push_cast
    ring
  have hcycle : polyVertex c r θ m m = polyVertex c r θ m 0 := by
    simpa only [Nat.mul_one, Nat.zero_add] using bcs_vertex_period c r θ hm 0 1
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j + 1 < m
    · exact ⟨j + 1, h, (hshift j).symm⟩
    · exact ⟨0, hm, by rw [hshift, show j + 1 = m by omega, hcycle]⟩
  · rintro ⟨j, hj, rfl⟩
    cases j with
    | zero =>
      exact ⟨m - 1, by omega, by rw [hshift, show m - 1 + 1 = m by omega, hcycle]⟩
    | succ j =>
      exact ⟨j, by omega, hshift j⟩

theorem bcs_support_angles {c : P} {r s θ δ ψ : ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hr : 0 < r) (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 2 * (Real.pi / (2 * m)))
    (hlo : δ - Real.pi / (2 * m) ≤ ψ) (hhi : ψ ≤ Real.pi / (2 * m))
    (hbal : s * Real.cos (δ - ψ) = r * Real.cos ψ) :
    IsPreRegular ((Finset.range m).image (polyVertex c r θ m) ∪
      (Finset.range m).image (polyVertex c s (θ + δ) m)) := by
  let n := 2 * m
  let d : ℝ := Real.pi / (2 * m)
  have hn : 0 < n := by dsimp only [n]; omega
  have hdn : Real.pi / (n : ℝ) = d := by simp only [n, d, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨hd, hdπ, hstep⟩ := bcs_halfstep hm
  have hd₀ : 0 < d := hd
  have hd₁ : d < Real.pi / 2 := hdπ
  have hψ₀ : -d ≤ ψ := le_trans (by linarith only [hδ]) hlo
  have hψ₁ : ψ ≤ d := hhi
  have hδψ₀ : -d ≤ δ - ψ := by linarith only [hψ₁, hδ]
  have hδψ₁ : δ - ψ ≤ d := by
    have h : δ - d ≤ ψ := hlo
    linarith only [h]
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd₁⟩
  have hcosψ : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hψ₀, hd₁], hψ₁.trans_lt hd₁⟩
  let ρ := r * Real.cos ψ / Real.cos d
  let φ := θ + ψ - d
  let H := ρ * Real.cos d
  let V := polyVertex c ρ φ n
  let N := fun e : ℕ => φ + (2 * (e : ℝ) + 1) * d
  let A := polyVertex c r θ m
  let B := polyVertex c s (θ + δ) m
  let U := (Finset.range m).image A ∪ (Finset.range m).image B
  have hρ : 0 < ρ := div_pos (mul_pos hr hcosψ) hcosd
  have hH : H = r * Real.cos ψ := div_mul_cancel₀ _ hcosd.ne'
  have hangle (i : ℕ) : 2 * Real.pi * (i : ℝ) / m = 4 * (i : ℝ) * d := by
    calc
      _ = (2 * Real.pi / m) * (i : ℝ) := by ring
      _ = _ := by rw [hstep]; ring
  have hV (e : ℕ) : V e = bcs_polarPoint c ρ (N e - d) ∧
      V (e + 1) = bcs_polarPoint c ρ (N e + d) := by
    constructor
    · change polyVertex c ρ φ n e = _
      rw [bcs_vertex_angle, hdn]
      congr 1
      dsimp only [N]
      ring
    · change polyVertex c ρ φ n (e + 1) = _
      rw [bcs_vertex_angle, hdn]
      congr 1
      dsimp only [N]
      push_cast
      ring
  have hseg (i : ℕ) :
      A i ∈ segment ℝ (V (2 * i)) (V (2 * i + 1)) ∧
      B i ∈ segment ℝ (V (2 * i)) (V (2 * i + 1)) := by
    rw [(hV (2 * i)).1, (hV (2 * i)).2]
    have hA : A i = bcs_polarPoint c r (N (2 * i) + (-ψ)) := by
      change bcs_polarPoint c r (θ + 2 * Real.pi * (i : ℝ) / m) = _
      rw [hangle]
      congr 1
      dsimp only [N, φ]
      push_cast
      ring
    have hB : B i = bcs_polarPoint c s (N (2 * i) + (δ - ψ)) := by
      change bcs_polarPoint c s (θ + δ + 2 * Real.pi * (i : ℝ) / m) = _
      rw [hangle]
      congr 1
      dsimp only [N, φ]
      push_cast
      ring
    constructor
    · rw [hA]
      apply bcs_polar_on_chord hρ hr hd₀ hd₁
      · linarith only [hψ₁]
      · linarith only [hψ₀]
      · rw [Real.cos_neg]
        exact hH.symm
    · rw [hB]
      exact bcs_polar_on_chord hρ hs hd₀ hd₁ hδψ₀ hδψ₁ (hbal.trans hH.symm)
  have hline (e : ℕ) {x : P} (hx : x ∈ segment ℝ (V e) (V (e + 1))) :
      bcs_normalValue c (N e) x = H := by
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    rw [bcs_normalValue_combo c (N e) _ _ hab, (hV e).1, (hV e).2,
      bcs_normalValue_polar, bcs_normalValue_polar,
      show N e - d - N e = -d by ring, show N e + d - N e = d by ring,
      Real.cos_neg, ← add_mul, hab, one_mul]
  have hcap (i k : ℕ) (hi : i < m) (hk : k ≤ n) :
      bcs_normalValue c (N (2 * i)) (V k) ≤ H ∧
        (k ≠ 2 * i → k ≠ 2 * i + 1 → (k ≠ n ∨ 2 * i ≠ 0) →
          bcs_normalValue c (N (2 * i)) (V k) < H) := by
    have he : 2 * i + 1 < n := by dsimp only [n]; omega
    simpa only [N, V, H, hdn] using bcs_vertex_cap c hρ φ hn he hk
  have hidx {i j : ℕ} (hi : i < m) (hj : j < m) {x : P}
      (hx : x ∈ segment ℝ (V (2 * i)) (V (2 * i + 1)))
      (hy : x ∈ segment ℝ (V (2 * j)) (V (2 * j + 1))) : i = j := by
    by_contra h
    have h₀ := (hcap i (2 * j) hi (by dsimp only [n]; omega)).2
      (by omega) (by omega) (Or.inl (by dsimp only [n]; omega))
    have h₁ := (hcap i (2 * j + 1) hi (by dsimp only [n]; omega)).2
      (by omega) (by omega) (Or.inl (by dsimp only [n]; omega))
    have hlt := (bcs_normalValue_segment hy (le_max_left _ _) (le_max_right _ _)).trans_lt
      (max_lt_iff.2 ⟨h₀, h₁⟩)
    exact (ne_of_lt hlt) (hline (2 * i) hx)
  have hne (i : ℕ) : A i ≠ B i := by
    intro h
    let t := θ + 2 * Real.pi * (i : ℝ) / m
    have hA : A i = bcs_polarPoint c r t := rfl
    have hB : B i = bcs_polarPoint c s (t + δ) := by
      change bcs_polarPoint c s (θ + δ + 2 * Real.pi * (i : ℝ) / m) = _
      congr 1
      dsimp only [t]
      ring
    have hv := congrArg (bcs_normalValue c (t + Real.pi / 2)) h
    rw [hA, hB, bcs_normalValue_polar, bcs_normalValue_polar,
      show t - (t + Real.pi / 2) = -(Real.pi / 2) by ring,
      show t + δ - (t + Real.pi / 2) = δ - Real.pi / 2 by ring] at hv
    simp only [Real.cos_neg, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, mul_one, zero_add] at hv
    have hgap : δ ≤ 2 * d := hδ'
    have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith only [hgap, hd₁])
    exact (ne_of_gt (mul_pos hs hsin)) hv.symm
  have hAinj : Set.InjOn A (↑(Finset.range m) : Set ℕ) := by
    intro i hi j hj h
    exact hidx (Finset.mem_range.1 (Finset.mem_coe.1 hi))
      (Finset.mem_range.1 (Finset.mem_coe.1 hj)) (hseg i).1 (by rw [h]; exact (hseg j).1)
  have hBinj : Set.InjOn B (↑(Finset.range m) : Set ℕ) := by
    intro i hi j hj h
    exact hidx (Finset.mem_range.1 (Finset.mem_coe.1 hi))
      (Finset.mem_range.1 (Finset.mem_coe.1 hj)) (hseg i).2 (by rw [h]; exact (hseg j).2)
  have hdisj : Disjoint ((Finset.range m).image A) ((Finset.range m).image B) := by
    apply Finset.disjoint_left.2
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 hy
    have hij := hidx (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (hseg i).1
      (by rw [← h]; exact (hseg j).2)
    subst j
    exact hne i h.symm
  have hcard : U.card = n := by
    simp only [U, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hAinj,
      Finset.card_image_of_injOn hBinj, Finset.card_range, n]
    omega
  have hfilter (i : ℕ) (hi : i < m) :
      (U.filter fun x => x ∈ segment ℝ (V (2 * i)) (V (2 * i + 1))) = {A i, B i} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxseg⟩
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact Or.inl (congrArg A (hidx hi (Finset.mem_range.1 hj) hxseg (hseg j).1).symm)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact Or.inr (congrArg B (hidx hi (Finset.mem_range.1 hj) hxseg (hseg j).2).symm)
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem A (Finset.mem_range.2 hi)), (hseg i).1⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem B (Finset.mem_range.2 hi)), (hseg i).2⟩
  have hempty (j : ℕ) (hj : j < m) (x : P) (hx : x ∈ U) :
      x ∉ openSegment ℝ (V (2 * j + 1)) (V (2 * j + 2)) := by
    obtain ⟨i, hi, hxi⟩ : ∃ i < m, x ∈ segment ℝ (V (2 * i)) (V (2 * i + 1)) := by
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨i, Finset.mem_range.1 hi, (hseg i).1⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨i, Finset.mem_range.1 hi, (hseg i).2⟩
    intro hxopen
    have h₁ := hcap i (2 * j + 1) hi (by dsimp only [n]; omega)
    have h₂ := hcap i (2 * j + 2) hi (by dsimp only [n]; omega)
    have hlt : bcs_normalValue c (N (2 * i)) x < H := by
      apply bcs_normalValue_openSegment hxopen h₁.1 h₂.1
      by_cases h : i = j
      · subst j
        apply Or.inr (h₂.2 (by omega) (by omega) ?_)
        by_cases hzero : i = 0
        · exact Or.inl (by dsimp only [n]; omega)
        · exact Or.inr (by omega)
      · exact Or.inl (h₁.2 (by omega) (by omega) (Or.inl (by dsimp only [n]; omega)))
    exact (ne_of_lt hlt) (hline (2 * i) hxi)
  change IsPreRegular U
  unfold IsPreRegular IsSupporting IsMarkedSupporting
  refine ⟨by rw [hcard]; exact hn, c, ρ, φ, 0, hρ, ⟨m, ?_⟩, ?_⟩
  · rw [hcard]
    dsimp only [n]
    omega
  · intro j
    simp only [Nat.add_zero]
    let i := j % m
    let q := j / m
    have hi : i < m := Nat.mod_lt _ (by omega)
    have hj : j = i + m * q := (Nat.mod_add_div j m).symm
    have hperiod (k : ℕ) : V (2 * j + k) = V (2 * i + k) := by
      rw [show 2 * j + k = (2 * i + k) + n * q by rw [hj]; dsimp only [n]; ring]
      exact bcs_vertex_period c ρ φ hn (2 * i + k) q
    constructor
    · unfold EdgePair
      rw [hcard]
      change (U.filter fun x => x ∈ segment ℝ (V (2 * j)) (V (2 * j + 1))).card = 2
      have hperiod₀ : V (2 * j) = V (2 * i) := by simpa only [Nat.add_zero] using hperiod 0
      rw [hperiod₀, hperiod 1, hfilter i hi]
      exact Finset.card_pair (hne i)
    · unfold EdgeEmpty
      rw [hcard]
      change ∀ x ∈ U, x ∉ openSegment ℝ (V (2 * j + 1)) (V (2 * j + 2))
      rw [hperiod 1, hperiod 2]
      exact hempty i hi

/-- Construction: for every `lam` from `R cos(π/2m) / cos(μ - π/2m)` (`μ = min α (2π/m - α)`) up
to `R`, a regular `2m`-gon centred at `c` supports the slide (its marked edges hold `A_j` and the
`B_j` at angular gap `μ`). -/
theorem bcs_build {c : P} {R θ0 α : ℝ} {m : ℕ} (hm : 3 ≤ m) (hR : 0 < R) (hα0 : 0 < α)
    (hα : α < 2 * Real.pi / m) :
    R * Real.cos (Real.pi / (2 * m)) / Real.cos (min α (2 * Real.pi / m - α) - Real.pi / (2 * m))
        ≤ R ∧
      ∀ lam : ℝ, R * Real.cos (Real.pi / (2 * m)) /
          Real.cos (min α (2 * Real.pi / m - α) - Real.pi / (2 * m)) ≤ lam → lam ≤ R →
        IsPreRegular ((Finset.range m).image (fun j => polyVertex c R θ0 m j) ∪
          (Finset.range m).image (fun j => polyVertex c lam (θ0 + α) m j)) := by
  let d : ℝ := Real.pi / (2 * m)
  let μ := min α (2 * Real.pi / m - α)
  obtain ⟨hd, hdπ, hstep⟩ := bcs_halfstep hm
  have hd₀ : 0 < d := hd
  have hd₁ : d < Real.pi / 2 := hdπ
  have hμ₀ : 0 < μ := lt_min hα0 (sub_pos.mpr hα)
  have hμ₁ : μ ≤ 2 * d := by
    have h₁ : μ ≤ α := min_le_left _ _
    have h₂ : μ ≤ 2 * Real.pi / m - α := min_le_right _ _
    change 2 * Real.pi / m = 4 * d at hstep
    linarith only [h₁, h₂, hstep]
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd₁⟩
  have hcos : Real.cos d ≤ Real.cos (μ - d) :=
    bcs_cos_window hd₀.le (by linarith [Real.pi_pos])
      (abs_le.2 ⟨by linarith only [hμ₀], by linarith only [hμ₁]⟩)
  have hcosμ : 0 < Real.cos (μ - d) := hcosd.trans_le hcos
  refine ⟨(div_le_iff₀ hcosμ).2 (mul_le_mul_of_nonneg_left hcos hR.le), ?_⟩
  intro lam hlow hu
  change R * Real.cos d / Real.cos (μ - d) ≤ lam at hlow
  have hlam : 0 < lam := (div_pos (mul_pos hR hcosd) hcosμ).trans_le hlow
  let f := fun x : ℝ => lam * Real.cos (μ - x) - R * Real.cos x
  have hfc : Continuous f := by dsimp only [f]; continuity
  have hleft : f (μ - d) ≤ 0 := by
    dsimp only [f]
    rw [show μ - (μ - d) = d by ring]
    linarith only [mul_le_mul_of_nonneg_right hu hcosd.le,
      mul_le_mul_of_nonneg_left hcos hR.le]
  have hright : 0 ≤ f d := by
    have h := (div_le_iff₀ hcosμ).1 hlow
    dsimp only [f]
    linarith only [h]
  have hend : μ - d ≤ d := by linarith only [hμ₁]
  have hzero : (0 : ℝ) ∈ f '' Set.Icc (μ - d) d :=
    intermediate_value_Icc hend hfc.continuousOn ⟨hleft, hright⟩
  obtain ⟨ψ, ⟨hψ₀, hψ₁⟩, hψ⟩ := hzero
  have hbal : lam * Real.cos (μ - ψ) = R * Real.cos ψ := sub_eq_zero.mp hψ
  by_cases hgap : α ≤ 2 * Real.pi / m - α
  · have hμ : μ = α := min_eq_left hgap
    simpa only [hμ] using
      (bcs_support_angles (c := c) (θ := θ0) hm hR hlam hμ₀ hμ₁ hψ₀ hψ₁ hbal)
  · have hμ : μ = 2 * Real.pi / m - α := min_eq_right (le_of_not_ge hgap)
    have hθ : θ0 + α + μ = θ0 + 2 * Real.pi / m := by rw [hμ]; ring
    have hlo' : μ - d ≤ μ - ψ := by linarith only [hψ₁]
    have hhi' : μ - ψ ≤ d := by linarith only [hψ₀]
    have hbal' : R * Real.cos (μ - (μ - ψ)) = lam * Real.cos (μ - ψ) := by
      rw [show μ - (μ - ψ) = ψ by ring]
      exact hbal.symm
    have h := bcs_support_angles (c := c) (θ := θ0 + α) hm hlam hR hμ₀ hμ₁ hlo' hhi' hbal'
    rw [hθ, bcs_shift_image c R θ0 (show 0 < m by omega), Finset.union_comm] at h
    exact h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
