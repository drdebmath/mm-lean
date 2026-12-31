module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoSpeedsHalfChord

@[expose] public section

/-!
# Half-Chord of [Lamprou2020Fast]: every exit is evacuated by the Half-Chord time

Hub task 435 (subtask), `evacuation` / `disk_two_speeds`.  Source: [Lamprou2020Fast]
(arXiv 1604.04217), Theorem 5 (printed p. 4, PDF p. 5), with Proposition 4 (p. 3),
Lemma 6 (Phase I, p. 4), Lemma 7 (Phase II, p. 5) and Lemma 8 (Phase III, p. 6), Table 1.

The exit at angle `θ ∈ [0, 2π]` (from `B = circlePoint 0`, counterclockwise) is found by Fast
at the time `(1 + θ)/V` (`fastPath_angle`); Slow, at `slowPath V ((1 + θ)/V)` at that time,
then walks the straight segment to the exit at speed `1`.  The theorem says that this total
is at most the Half-Chord time `hcBound V` for every `V ≥ 2`: Phase I is `θ ∈ [0, 1]`,
Phase II is `θ ∈ [1, 2α]`, Phase III is `θ ∈ [2α, 2π]` (`α = hcAlpha V`).  Slow's own visits
of the boundary are ignored, as in the paper ("ignore it when Slow finds the exit first",
p. 2).  The bound is tight at `θ = 2α` (the point `A`).

| statement | content | status |
|---|---|---|
| `halfChord_cost` | [Lamprou2020Fast] Theorem 5: `(1 + θ)/V + |slow((1+θ)/V) − exit θ| ≤ hcBound V` | PROVED |

Proof (coordinates, `c = 2/V`, `s = √(1 - c²)`, `cos α = -c`, `sin α = s`): Phase I by the
triangle inequality and `α ≥ π/2 + c` (`arcsin c ≥ c`); Phase II from
`2c²(1 - cos z) + 2cs(sin z - z) ≤ c²z²`, `z = α - θ/2`; Phase III from
`|S - B|² - |S - E|² = 4 sin(θ/2) c (sin y - y cos y) ≥ 0`, `y = θ/2 - α ≤ π/2`.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk

/-- A distance in the plane is bounded by `R ≥ 0` once its squared coordinates are. -/
theorem hc_dist_le_of_coords {p q : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ R ^ 2) : dist p q ≤ R := by
  have h2 : dist p q ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
    exact h
  exact (sq_le_sq₀ dist_nonneg hR).mp h2

/-- `y cos y ≤ sin y` on `[0, π/2]` (`y ≤ tan y`). -/
theorem hc_mul_cos_le_sin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Real.pi / 2) :
    y * Real.cos y ≤ Real.sin y := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have ht := Real.le_tan h0 h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht

/-- **[Lamprou2020Fast] Theorem 5.**  For `V ≥ 2` and every exit `circlePoint θ` with
`0 ≤ θ ≤ 2π`, the discovery time by Fast plus Slow's straight walk to the exit is at most the
Half-Chord time. -/
theorem halfChord_cost {V θ : ℝ} (hV : 2 ≤ V) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * Real.pi) :
    (1 + θ) / V + dist (slowPath V ((1 + θ) / V)) (circlePoint θ) ≤ hcBound V := by
  have hVpos : 0 < V := by linarith
  set c : ℝ := 2 / V with hcdef
  set s : ℝ := Real.sqrt (1 - 4 / V ^ 2) with hsdef
  set α : ℝ := hcAlpha V with hαdef
  have hdiv : ∀ x : ℝ, x / V = x * c / 2 := by
    intro x; rw [hcdef]; field_simp
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hVpos]; linarith
  have hc4 : c ^ 2 = 4 / V ^ 2 := by rw [hcdef]; ring
  have hcα : Real.cos α = -c := by
    rw [hαdef, hcAlpha, Real.cos_arccos (by rw [neg_div]; linarith) (by rw [neg_div]; linarith)]
    rw [neg_div]
  have hsα : Real.sin α = s := by
    rw [hαdef, hcAlpha, Real.sin_arccos, hsdef]; congr 1; ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    rw [hsdef, Real.sq_sqrt (by rw [← hc4]; nlinarith), hc4]
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi _
  have hαlow : Real.pi / 2 + c ≤ α := by
    have h1 : α = Real.pi / 2 + Real.arcsin c := by
      rw [hαdef, hcAlpha, Real.arccos_eq_pi_div_two_sub_arcsin, neg_div, Real.arcsin_neg]
      ring
    have h2 : 0 ≤ Real.arcsin c := Real.arcsin_nonneg.mpr hc0.le
    have h3 := Real.sin_le h2
    rw [Real.sin_arcsin (by linarith) hc1] at h3
    linarith
  have hB : hcBound V = (1 + 2 * α) * c / 2 + s := by
    rw [hcBound, ← hαdef, ← hsdef, hdiv]
  rw [hB]
  unfold slowPath
  rw [← hαdef]
  split_ifs with h1 h2
  · -- Phase I
    have hθ1 : θ ≤ 1 := by
      rw [div_le_div_iff_of_pos_right hVpos] at h1; linarith
    set t : ℝ := (1 + θ) / V with htdef
    have ht0 : 0 ≤ t := by positivity
    have hD : dist (t • circlePoint (Real.pi + 1 / 2)) (circlePoint θ) ≤ t + 1 := by
      apply hc_dist_le_of_coords (by linarith)
      simp only [PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one]
      set a : ℝ := Real.pi + 1 / 2
      have hX : -1 ≤ Real.cos a * Real.cos θ + Real.sin a * Real.sin θ := by
        nlinarith [sq_nonneg (Real.cos a + Real.cos θ), sq_nonneg (Real.sin a + Real.sin θ),
          Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq θ]
      nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ 1 + (Real.cos a * Real.cos θ +
        Real.sin a * Real.sin θ)), Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq θ]
    have hs1 : 1 - c ^ 2 ≤ s := by nlinarith
    have htc : t = (1 + θ) * c / 2 := hdiv _
    have hαc : (Real.pi / 2 + c) * c ≤ α * c := mul_le_mul_of_nonneg_right hαlow hc0.le
    have hπc : 3 * c ≤ Real.pi * c := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hc0.le
    have hθc : θ * c ≤ 1 * c := mul_le_mul_of_nonneg_right hθ1 hc0.le
    nlinarith
  · -- Phase II
    have hθ1 : 1 < θ := by
      rw [not_le, div_lt_div_iff_of_pos_right hVpos] at h1; linarith
    have hθα : θ ≤ 2 * α := by
      rw [div_le_div_iff_of_pos_right hVpos] at h2; linarith
    have harg : Real.pi + 1 / 2 + V / 2 * ((1 + θ) / V - 2 / V) = Real.pi + θ / 2 := by
      field_simp; ring
    rw [harg]
    set h : ℝ := θ / 2 with hhdef
    set z : ℝ := α - h with hzdef
    have hz0 : 0 ≤ z := by rw [hzdef, hhdef]; linarith
    have hCz : Real.cos h = -c * Real.cos z + s * Real.sin z := by
      have : h = α - z := by rw [hzdef]; ring
      rw [this, Real.cos_sub, hcα, hsα]
    have hθh : θ = 2 * h := by rw [hhdef]; ring
    have hD : dist ((2 / V) • circlePoint (Real.pi + h)) (circlePoint θ) ≤ s + c * z := by
      apply hc_dist_le_of_coords (by positivity)
      simp only [PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one]
      rw [← hcdef, add_comm Real.pi h, Real.cos_add_pi, Real.sin_add_pi, hθh, Real.cos_two_mul,
        Real.sin_two_mul]
      have hu := Real.cos_sq_add_sin_sq h
      have hE : (c * -Real.cos h - (2 * Real.cos h ^ 2 - 1)) ^ 2 +
          (c * -Real.sin h - 2 * Real.sin h * Real.cos h) ^ 2 =
          c ^ 2 + 1 + 2 * c * Real.cos h := by
        linear_combination (c ^ 2 + 4 * c * Real.cos h + 4 * Real.cos h ^ 2) * hu
      rw [hE, hCz]
      have k1 : c ^ 2 * (1 - z ^ 2 / 2) ≤ c ^ 2 * Real.cos z :=
        mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos) (sq_nonneg c)
      have k2 : c * s * Real.sin z ≤ c * s * z :=
        mul_le_mul_of_nonneg_left (Real.sin_le hz0) (mul_nonneg hc0.le hs0)
      nlinarith
    have hz : z = α - θ / 2 := by rw [hzdef, hhdef]
    rw [hz] at hD
    have h3 := hdiv (1 + θ)
    rw [h3]
    refine (add_le_add le_rfl hD).trans (le_of_eq ?_)
    ring
  · -- Phase III
    have hθα : 2 * α < θ := by
      rw [not_le, div_lt_div_iff_of_pos_right hVpos] at h2; linarith
    set τ : ℝ := (1 + θ) / V - (1 + 2 * α) / V with hτdef
    set y : ℝ := θ / 2 - α with hydef
    have hτy : τ = c * y := by rw [hτdef, hdiv, hdiv, hydef]; ring
    have hy0 : 0 < y := by rw [hydef]; linarith
    have hyγ : y ≤ Real.pi - α := by rw [hydef]; linarith
    -- `τ ≤ s`
    have hγ := hc_mul_cos_le_sin (y := Real.pi - α) (by linarith) (by linarith)
    rw [Real.cos_pi_sub, Real.sin_pi_sub, hcα, hsα, neg_neg] at hγ
    have hτs : τ ≤ s := by
      rw [hτy]
      have := mul_le_mul_of_nonneg_left hyγ hc0.le
      linarith only [this, hγ, show c * (Real.pi - α) = (Real.pi - α) * c by ring]
    have hτ0 : 0 < τ := by rw [hτy]; exact mul_pos hc0 hy0
    have hspos : 0 < s := by linarith
    -- the chord `MB`
    have hM0 : hcM V 0 = c ^ 2 := by
      simp only [hcM, PiLp.smul_apply, smul_eq_mul, circlePoint_zero]
      rw [← hcdef, ← hαdef, add_comm, Real.cos_add_pi, hcα]; ring
    have hM1 : hcM V 1 = -(c * s) := by
      simp only [hcM, PiLp.smul_apply, smul_eq_mul, circlePoint_one]
      rw [← hcdef, ← hαdef, add_comm, Real.sin_add_pi, hsα]; ring
    have hMB : dist (hcM V) (circlePoint 0) = s := by
      have hd2 : dist (hcM V) (circlePoint 0) ^ 2 = s ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
          sq_abs, hM0, hM1, circlePoint_zero, circlePoint_one, Real.cos_zero, Real.sin_zero]
        linear_combination (c ^ 2 - 1) * hcs
      exact (pow_left_inj₀ dist_nonneg hs0 two_ne_zero).mp hd2
    have htr : TwoWireless.travel (hcM V) (circlePoint 0) τ =
        hcM V + (τ / s) • (circlePoint 0 - hcM V) := by
      rw [TwoWireless.travel, hMB, max_eq_left hτ0.le, min_eq_left hτs]
    rw [htr]
    have hD : dist (hcM V + (τ / s) • (circlePoint 0 - hcM V)) (circlePoint θ) ≤ s - τ := by
      apply hc_dist_le_of_coords (by linarith only [hτs])
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        circlePoint_zero, circlePoint_one, Real.cos_zero, Real.sin_zero, hM0, hM1]
      have hk : τ / s * s = τ := div_mul_cancel₀ τ hspos.ne'
      have hS0 : c ^ 2 + τ / s * (1 - c ^ 2) = c ^ 2 + τ * s := by
        rw [← hs2]; linear_combination s * hk
      have hS1 : -(c * s) + τ / s * (0 - -(c * s)) = -(c * s) + τ * c := by
        linear_combination c * hk
      rw [hS0, hS1]
      have hθh : θ = 2 * (α + y) := by rw [hydef]; ring
      have hC : Real.cos (α + y) = -c * Real.cos y - s * Real.sin y := by
        rw [Real.cos_add, hcα, hsα]
      have hSh : Real.sin (α + y) = s * Real.cos y - c * Real.sin y := by
        rw [Real.sin_add, hcα, hsα]; ring
      have hSh0 : 0 ≤ Real.sin (α + y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hαlow, hy0, hc0, Real.pi_pos])
          (by linarith only [hydef, hθ])
      rw [hSh] at hSh0
      rw [hθh, Real.cos_two_mul, Real.sin_two_mul, hC, hSh, hτy]
      have hyc := hc_mul_cos_le_sin hy0.le (by linarith only [hyγ, hαlow, hc0])
      have hy := Real.cos_sq_add_sin_sq y
      set cy := Real.cos y
      set sy := Real.sin y
      have hid : (s - c * y) ^ 2 - ((c ^ 2 + c * y * s - (2 * (-c * cy - s * sy) ^ 2 - 1)) ^ 2 +
          (-(c * s) + c * y * c - 2 * (s * cy - c * sy) * (-c * cy - s * sy)) ^ 2) =
          4 * (s * cy - c * sy) * c * (sy - y * cy) := by
        linear_combination
          (-4*c^2*cy^4 - 4*c^2*cy^2*sy^2 + 4*c^2*cy^2 + 4*c^2*cy*sy*y - c^2*y^2 - c^2
            - 8*c*cy^3*s*sy - 8*c*cy*s*sy^3 + 4*c*cy*s*sy + 4*c*s*sy^2*y - 4*cy^4
            - 4*cy^2*s^2*sy^2 - 4*cy^2*sy^2 + 8*cy^2 - 4*s^2*sy^4 + 4*sy^2 - 3) * hcs
          + (-8*c*cy*s*sy + 4*c*s*y + 4*cy^2*s^2 - 4*cy^2 - 4*s^2*sy^2 - 4*s^2 + 4) * hy
      have hpos : 0 ≤ 4 * (s * cy - c * sy) * c * (sy - y * cy) := by
        have : 0 ≤ sy - y * cy := by linarith only [hyc]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSh0) hc0.le) this
      linarith only [hid, hpos]
    have hτθ : τ = (θ - 2 * α) * c / 2 := by rw [hτdef, hdiv, hdiv]; ring
    have h3 := hdiv (1 + θ)
    rw [h3]
    refine (add_le_add le_rfl hD).trans (le_of_eq ?_)
    rw [hτθ]; ring


end MobilityMatters.Survey.Evacuation.DiskTwoSpeeds
