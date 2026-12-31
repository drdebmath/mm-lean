module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoSpeedsLowerLarge
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSpeeds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The Half-Chord lower bound of [Lamprou2020Fast] for every `V ≥ 2.75`, model `disk_two_speeds`

Hub task 7304 (follow-up of #435 and #599), family `evacuation`, variant `disk_two_speeds`.
Source: [Lamprou2020Fast] (`papers/Lamprou2020Fast.pdf`), Lemma 14 (p. 11), Lemma 15 (FES,
pp. 11-12), Lemma 17 (BES, p. 13), §4.3 (Improved BES, pp. 13-14) and §5.1 (p. 15).

**The argument on `[2.75, c4.97)` is ours, not the paper's.**  The paper takes the minimum of an
FES and a BES bound, and its BES bound on this range is computed in Matlab on a grid (§4.3).
The proof here is exact, needs no split into FES, BES and SES strategies, and covers all
`V ≥ 2.75` at once.  Write `H = HC(V)`, `cos b = 2/V`, `t* = (1 + 2π - 2b)/V`, so that
`H - t* = sin b`, and suppose that the deadline is `T < H`.

* **At time `t*`** every unexplored exit is within `T - t* < sin b` of Slow, so the unexplored
  exits lie in an arc shorter than `2b`, and more than `2π - 2b` of the circle is explored.  Fast
  alone has explored at most `V t* - 1 = 2π - 2b`.  So Slow visited an exit that is farther than
  `T - t*` from its position at `t*`, hence before time `2t* - T`.
* **At Slow's first visit of the boundary**, at a time `s` with `1 ≤ s < 2t* - T`, only Fast has
  explored, at most a length `V s - 1`, and every unexplored exit is within `T - s` of Slow's
  boundary point.  This forces `T ≥ s + 2 sin ((2π + 1 - V s)/4)`.  The right side is concave in
  `s` and at least `H` at both ends of `[1, 2t* - H]`: at `s = 2t* - H` because `b ≤ tan b`, at
  `s = 1` because `1 + 2 cos ((V - 1)/4) ≥ H` (`dtl_key`).  For `V ≥ 3.2` the interval is empty.

The witness is `c = 2.75`.  Numerically the inequality at `s = 1` holds down to about `V = 2.703`.
As in `Lemmas/DiskTwoSpeedsLowerLarge.lean` (#599), time is rescaled by `V`, and the measure of
Lemma 14 is replaced by a grid of `p` equally spaced exits, `p` a large prime.

| source | Lean name | status |
|---|---|---|
| Lemma 15, second item (FES, `s ≥ 2`) | none | NOT STATED as such (a bound for FES strategies only) |
| FES, BES and SES together, `V ≥ 2.75`, abstract runs | `DiskTwoSpeeds.dtl_core` | PROVED (our argument) |
| the same in the generated model, attained | `DiskTwoSpeeds.halfChord_lower` | PROVED (our argument) |
| §5.1, §5.3: row `obligation_lb_Lamprou2020Fast_disk_two_speeds_0` | `RowsDiskTwoSpeeds.obligation_lb_Lamprou2020Fast_disk_two_speeds_0` | PROVED, as generated, `c = 2.75` |

Declared reading (audit #224): the row is read per slice `v = V`, so the strategies may use `V`;
robot `0` is Slow (speed `1`), robot `1` is Fast; the score is the deadline `alg.T`.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## The real inequality -/

/-- A lower bound on the angle `b` with `cos b = 2/V`. -/
theorem dtl_angle_ge {V b x : ℝ} (hb0 : 0 < b) (hc : Real.cos b = 2 / V)
    (hx3 : x ≤ 3) (hx : 2 / V ≤ 1 - x ^ 2 / 2) : x ≤ b := by
  by_contra h
  push Not at h
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hb0.le (by linarith [Real.pi_gt_three]) h
  have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

/-- `dtl_key` at the end `u = V`: `1 + 2 cos ((V - 1)/4) ≥ HC(V)` for `2.75 ≤ V ≤ 3.2`. -/
theorem dtl_key_left {V b W : ℝ} (hV : 2.75 ≤ V) (hV32 : V < 3.2) (hb7 : 0.738 ≤ b)
    (hWup : W * 3.8 ≤ V ^ 2 - 0.39) :
    1 + 2 * Real.pi - 2 * b + W ≤ V + 2 * V * Real.sin ((2 * Real.pi + 1 - V) / 4) := by
  have hpi6 := Real.pi_lt_d6
  have h1 : Real.sin ((2 * Real.pi + 1 - V) / 4) = Real.cos ((V - 1) / 4) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  have h2 := Real.one_sub_sq_div_two_le_cos (x := (V - 1) / 4)
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * V)
  rw [h1]
  have h4 : 0 ≤ (V - 2.75) * (3.2 - V) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (V - 2.75) * (3.2 - V) * V := mul_nonneg h4 (by linarith)
  refine le_trans ?_ (add_le_add_right h3 V)
  linarith

/-- `dtl_key` between its two ends (concavity of the sine) and just after the right end. -/
theorem dtl_key_mid {V b W g u : ℝ} (hV : 2.75 ≤ V) (hV32 : V < 3.2) (hb0 : 0 < b)
    (hWlo : 1.88 ≤ W) (hW3 : W ≤ 2.7) (hb3 : b < Real.pi / 3)
    (hA : 1 + 2 * Real.pi - 2 * b + W ≤ V + 2 * V * Real.sin ((2 * Real.pi + 1 - V) / 4))
    (hB : 1 + 2 * Real.pi - 2 * b + W ≤
      (1 + 2 * Real.pi - 2 * b - W) + 2 * V * Real.sin ((2 * b + W) / 4))
    (hu : V ≤ u) (hg0 : 0 < g) (hu2 : u ≤ 1 + 2 * Real.pi - 2 * b - W + g) :
    1 + 2 * Real.pi - 2 * b + W - 3 / 5 * g ≤
      u + 2 * V * Real.sin ((2 * Real.pi + 1 - u) / 4) := by
  have hpi3 := Real.pi_gt_three
  rcases le_or_gt u (1 + 2 * Real.pi - 2 * b - W) with hle | hgt
  · have hmem : (2 * Real.pi + 1 - u) / 4 ∈
        Set.Icc ((2 * b + W) / 4) ((2 * Real.pi + 1 - V) / 4) := ⟨by linarith, by linarith⟩
    rw [← segment_eq_Icc (𝕜 := ℝ) (hmem.1.trans hmem.2)] at hmem
    obtain ⟨r, c, hr, hc0, hrc, hEq⟩ := hmem
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2
      (⟨by linarith, by linarith⟩ : (2 * b + W) / 4 ∈ Set.Icc 0 Real.pi)
      (⟨by linarith, by linarith⟩ : (2 * Real.pi + 1 - V) / 4 ∈ Set.Icc 0 Real.pi) hr hc0 hrc
    rw [hEq] at hconc
    simp only [smul_eq_mul] at hconc hEq
    have h1 := mul_le_mul_of_nonneg_left hB hr
    have h2 := mul_le_mul_of_nonneg_left hA hc0
    have h3 := mul_le_mul_of_nonneg_left hconc (by linarith : 0 ≤ 2 * V)
    obtain rfl : r = 1 - c := by linarith
    linarith
  · have h1 := Real.abs_sin_sub_sin_le ((2 * b + W) / 4) ((2 * Real.pi + 1 - u) / 4)
    have h2 := le_abs_self (Real.sin ((2 * b + W) / 4) - Real.sin ((2 * Real.pi + 1 - u) / 4))
    rw [abs_of_nonneg (by linarith : 0 ≤ (2 * b + W) / 4 - (2 * Real.pi + 1 - u) / 4)] at h1
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith : 0 ≤ 2 * V)
    have h4 : 0 ≤ (3.2 - V) * (u - (1 + 2 * Real.pi - 2 * b - W)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- **The inequality behind the bound** (time rescaled by `V`).  If Slow first visits the boundary
at time `u ∈ [V, 2τ - H + g]`, where `τ = 1 + 2π - 2b` and `H = τ + V sin b`, then
`u + 2V sin ((2π + 1 - u)/4) ≥ H - 3g/5`. -/
theorem dtl_key {V b g u : ℝ} (hV : 2.75 ≤ V) (hb0 : 0 < b) (hb2 : b < Real.pi / 2)
    (hc : Real.cos b = 2 / V) (hg0 : 0 < g) (hgV : g ≤ V / 100) (hu : V ≤ u)
    (hu2 : u ≤ 1 + 2 * Real.pi - 2 * b - V * Real.sin b + g) :
    1 / 2 ≤ (2 * Real.pi + 1 - u) / 4 ∧ (2 * Real.pi + 1 - u) / 4 < Real.pi / 2 ∧
      1 + 2 * Real.pi - 2 * b + V * Real.sin b - 3 / 5 * g ≤
        u + 2 * V * Real.sin ((2 * Real.pi + 1 - u) / 4) := by
  have hV0 : 0 < V := by linarith
  have hpi3 := Real.pi_gt_three
  have hpi6 := Real.pi_lt_d6
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = V * Real.sin b := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  have hW2 : W ^ 2 = V ^ 2 - 4 := by
    rw [hW, mul_pow, Real.sin_sq, hc]; field_simp; ring
  have hWb : 2 * b ≤ W := by
    have h1 := Real.le_tan hb0.le hb2
    rw [Real.tan_eq_sin_div_cos, hc] at h1
    have h2 : Real.sin b / (2 / V) = W / 2 := by rw [hW]; field_simp
    linarith
  rw [← hW] at hu2 ⊢
  -- for `V ≥ 3.2` Slow cannot be on the boundary in time
  have hV32 : V < 3.2 := by
    by_contra h
    push Not at h
    have h1 : 2 / V ≤ 2 / 3.2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    have h2 : (0.86 : ℝ) ≤ b := dtl_angle_ge hb0 hc (by norm_num) (h1.trans (by norm_num))
    have h3 : (2.49 : ℝ) ≤ W := by
      refine le_of_sq_le_sq ?_ hW0.le
      have h4 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3.2) h
      linarith
    linarith
  have hb7 : (0.738 : ℝ) ≤ b := by
    have h1 : 2 / V ≤ 2 / 2.75 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hV
    exact dtl_angle_ge hb0 hc (by norm_num) (h1.trans (by norm_num))
  have hWup : W * 3.8 ≤ V ^ 2 - 0.39 := by linarith [sq_nonneg (W - 1.9)]
  have hWlo : (1.88 : ℝ) ≤ W := by
    refine le_of_sq_le_sq ?_ hW0.le
    have h4 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2.75) hV
    linarith
  have hW3 : W ≤ 2.7 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have h4 := mul_self_le_mul_self hV0.le hV32.le
    linarith
  have hb3 : b < Real.pi / 3 := by
    by_contra h
    push Not at h
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith : b ≤ Real.pi) h
    rw [hc, Real.cos_pi_div_three, div_le_iff₀ hV0] at h1
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hA := dtl_key_left hV hV32 hb7 hWup
  -- the end `u = 2τ - H`
  have hB : 1 + 2 * Real.pi - 2 * b + W ≤
      (1 + 2 * Real.pi - 2 * b - W) + 2 * V * Real.sin ((2 * b + W) / 4) := by
    have h1 : Real.sin b ≤ Real.sin ((2 * b + W) / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * V)
    linarith
  exact dtl_key_mid hV hV32 hb0 hWlo hW3 hb3 hA hB hu hg0 hu2

/-! ## The grid -/

/-- The choice of an index `K` with `πK/p` just below `x`. -/
theorem dtl_grid {x : ℝ} {p : ℕ} (hx : 1 / 2 ≤ x) (hx2 : x < Real.pi / 2) (hp : 100 ≤ p) :
    ∃ K : ℕ, 1 ≤ K ∧ 2 * K < p ∧ Real.pi * K ≤ p * x - 2 * Real.pi ∧
      Real.sin x - 3 * Real.pi / p ≤ Real.sin (Real.pi * K / p) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hpR : (100 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = p * x / Real.pi := ⟨_, rfl⟩
  have hyπ : Real.pi * y = p * x := by rw [hy]; field_simp
  have hy10 : 10 ≤ y := by
    rw [hy, le_div_iff₀ Real.pi_pos]; nlinarith
  have hfl := Nat.floor_le (by linarith : 0 ≤ y)
  have hfl1 := Nat.lt_floor_add_one y
  have hf3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hcast : ((⌊y⌋₊ - 2 : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hup : Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) ≤ p * x - 2 * Real.pi := by
    rw [hcast, ← hyπ]
    have := mul_le_mul_of_nonneg_left hfl Real.pi_pos.le
    linarith
  have hlo : p * x - 3 * Real.pi ≤ Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) := by
    rw [hcast, ← hyπ]
    have := mul_le_mul_of_nonneg_left hfl1.le Real.pi_pos.le
    linarith
  refine ⟨⌊y⌋₊ - 2, by omega, ?_, hup, ?_⟩
  · have h1 : (p : ℝ) * x ≤ p * (Real.pi / 2) := mul_le_mul_of_nonneg_left hx2.le hp0.le
    have h2 : Real.pi * (2 * ((⌊y⌋₊ - 2 : ℕ) : ℝ)) < Real.pi * p := by linarith
    have h3 := lt_of_mul_lt_mul_left h2 Real.pi_pos.le
    exact_mod_cast h3
  · have h1 := Real.abs_sin_sub_sin_le x (Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) / p)
    have h2 := le_abs_self (Real.sin x - Real.sin (Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) / p))
    have h3 : Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) / p ≤ x := by
      rw [div_le_iff₀ hp0]; linarith
    have h4 : x - Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) / p ≤ 3 * Real.pi / p := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp0]; linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x - Real.pi * ((⌊y⌋₊ - 2 : ℕ) : ℝ) / p)] at h1
    linarith

/-- `n` steps of the grid cost almost the length `2πn/p` of the arc. -/
theorem dtl_steps {p : ℕ} (hp : 100 ≤ p) {n y : ℝ} (hn0 : 0 ≤ n) (hnp : n ≤ p)
    (h : n * (2 * Real.sin (Real.pi / p)) ≤ y) : 2 * Real.pi * n - Real.pi ≤ p * y := by
  have hpi4 := Real.pi_lt_d2
  have hpR : (100 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.pi / p := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact div_pos Real.pi_pos hp0
  have hpx : (p : ℝ) * x = Real.pi := by rw [hx]; field_simp
  have hx1 : x ≤ 1 / 10 := by rw [hx, div_le_iff₀ hp0]; linarith
  rw [← hx] at h
  have hsin := Real.sin_gt_sub_cube hx0
  have h1 := mul_le_mul_of_nonneg_left h hp0.le
  have h2 := mul_le_mul_of_nonneg_left hsin.le (by positivity : 0 ≤ 2 * n * p)
  have h3 : 2 * n * p * (x - x ^ 3 / 6) = 2 * Real.pi * n - n * Real.pi * x ^ 2 / 3 := by
    rw [← hpx]; ring
  have h4 : n * Real.pi * x ^ 2 / 3 ≤ Real.pi := by
    have h5 : n * x ≤ Real.pi := by
      rw [← hpx]; exact mul_le_mul_of_nonneg_right hnp hx0.le
    have h6 : Real.pi * x ≤ 1 := by nlinarith [Real.pi_pos]
    have h7 : n * x * (Real.pi * x) ≤ Real.pi * 1 :=
      mul_le_mul h5 h6 (by positivity) Real.pi_pos.le
    have h8 : n * Real.pi * x ^ 2 = n * x * (Real.pi * x) := by ring
    rw [h8]
    linarith [Real.pi_pos]
  linarith

/-- **Fast alone**: a unit-speed robot from the centre that visits the grid points of `J` by time
`x` has `|J|` spacings at most `x - 1` plus one spacing. -/
theorem dtl_fast {γ : ℝ → E} (hs : γ 0 = 0) (hsp : SpeedBounded 1 γ) {p : ℕ} (hp2 : 2 ≤ p)
    (J : Finset ℕ) (hJ : ∀ l ∈ J, l < p) {x : ℝ} (hx : 1 ≤ x)
    (hv : ∀ l ∈ J, ∃ t, 0 ≤ t ∧ t ≤ x ∧ γ t = gridPt p l) :
    (J.card : ℝ) * (2 * Real.sin (Real.pi / p)) ≤ x - 1 + 2 * Real.sin (Real.pi / p) := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * Real.sin (Real.pi / (p : ℝ)) := ⟨_, rfl⟩
  have hdpos : 0 < d := by
    have h1 : Real.pi / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hpR]
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hpR) h1
    rw [hd]; linarith
  rw [← hd]
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  let toExit : ℕ → Exit := fun l => ⟨gridPt p l, gridPt_mem p l⟩
  have hsep : ∀ a ∈ J, ∀ c ∈ J, a ≠ c → d ≤ dist (gridPt p a) (gridPt p c) :=
    fun a ha c hc hac => by rw [hd]; exact gridPt_sep hp2 (hJ a ha) (hJ c hc) hac
  have hinj : Set.InjOn toExit J := by
    intro a ha c hc hac
    by_contra hcon
    have h1 := hsep a ha c hc hcon
    have h2 : gridPt p a = gridPt p c := congrArg Exit.pos hac
    rw [h2, dist_self] at h1
    linarith
  have hb := counting_bound (k := 1) le_rfl (fun _ => γ) (fun _ => hs) (fun _ => hsp)
    (J.image toExit) (hne.image _) d hdpos
    (by
      intro e₁ he₁ e₂ he₂ hcon
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he₂
      exact hsep a ha c hc (fun h' => hcon (by rw [h'])))
    x hx
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t, h0, h1, h2⟩ := hv l hl
      exact ⟨0, t, h0, h1, h2⟩)
  rw [Finset.card_image_of_injOn hinj] at hb
  push_cast at hb
  linarith

/-- At least `p - 2m + 1` grid points are at least `2 sin (πm/p)` from a given grid point. -/
theorem dtl_far_card {p m l₀ : ℕ} (h2m : 2 * m < p) (hm : 1 ≤ m) (hl₀ : l₀ < p) :
    p - 2 * m + 1 ≤ ((Finset.range p).filter (fun l =>
      2 * Real.sin (Real.pi * m / p) ≤ dist (gridPt p l₀) (gridPt p l))).card := by
  classical
  have hcard : (Finset.Icc m (p - m)).card = p - 2 * m + 1 := by
    rw [Nat.card_Icc]; omega
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun j => if l₀ + j < p then l₀ + j else l₀ + j - p)
  · intro j hj
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    dsimp only
    split_ifs with hlt
    · refine ⟨Finset.mem_range.mpr hlt, ?_⟩
      rw [dist_comm]
      exact lhc_chord h2m (by omega) (by omega) (by omega)
    · refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact lhc_chord h2m (by omega) (by omega) (by omega)
  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    dsimp only at hij
    split_ifs at hij <;> omega

/-! ## The bound for a family of runs -/

/-- **The Half-Chord lower bound for a family of runs** (time rescaled by `V`): for `V ≥ 2.75` and
`cos b = 2/V`, every deadline is at least `1 + 2π - 2b + V sin b`. -/
theorem dtl_core {run : E → Fin 2 → ℝ → E} {T V b : ℝ} (h₀ : RunFamily 2 run T)
    (hV : 2.75 ≤ V) (hslow : ∀ q ∈ S1, SpeedBounded (1 / V) (run q 0))
    (hb0 : 0 < b) (hb2 : b < Real.pi / 2) (hc : Real.cos b = 2 / V) :
    1 + 2 * Real.pi - 2 * b + V * Real.sin b ≤ T := by
  classical
  by_contra hT
  push Not at hT
  have hV0 : 0 < V := by linarith
  have hpi3 := Real.pi_gt_three
  have hb7 : (0.738 : ℝ) ≤ b := by
    have h1 : 2 / V ≤ 2 / 2.75 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hV
    exact dtl_angle_ge hb0 hc (by norm_num) (h1.trans (by norm_num))
  -- a deadline `T₁ ≥ T` with a small gap `g`
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = min (1 + 2 * Real.pi - 2 * b + V * Real.sin b - T) (V / 100) :=
    ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact lt_min (by linarith) (by positivity)
  have hgV : g ≤ V / 100 := by rw [hg]; exact min_le_right _ _
  have hgT : g ≤ 1 + 2 * Real.pi - 2 * b + V * Real.sin b - T := by rw [hg]; exact min_le_left _ _
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 + 2 * Real.pi - 2 * b := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = τ + V * Real.sin b - g := ⟨_, rfl⟩
  have hTT : T ≤ T₁ := by linarith
  have h : RunFamily 2 run T₁ := ⟨h₀.start, h₀.speed, h₀.agree, fun p hp i => by
    obtain ⟨t, h1, h2, h3⟩ := h₀.solve p hp i
    exact ⟨t, h1, h2.trans hTT, h3⟩⟩
  have hτ1 : 1 ≤ τ := by linarith
  have hsb : 2 / 5 ≤ Real.sin b := by
    have h1 : Real.sin (2 / 3) ≤ Real.sin b :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb2.le (by linarith)
    have h2 := Real.sin_gt_sub_cube (x := 2 / 3) (by norm_num)
    linarith
  have hτT : τ < T₁ := by
    have := mul_le_mul_of_nonneg_left hsb hV0.le
    linarith
  -- the grid
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈15 * Real.pi * V / g⌉₊ + 101)
  have hp100 : 100 ≤ p := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hpR0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpg : 15 * Real.pi / p < g / V := by
    have h1 : 15 * Real.pi * V / g ≤ (⌈15 * Real.pi * V / g⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈15 * Real.pi * V / g⌉₊ + 101 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpge
    push_cast at h2
    have h3 : 15 * Real.pi * V / g < p := by linarith
    rw [div_lt_iff₀ hg0] at h3
    rw [div_lt_div_iff₀ hpR0 hV0]
    linarith
  have hπp : 0 < Real.pi / p := div_pos Real.pi_pos hpR0
  have h15 : 15 * Real.pi / p = 15 * (Real.pi / p) := by ring
  have h3p : 3 * Real.pi / p = 3 * (Real.pi / p) := by ring
  let pt : ℕ → E := gridPt p
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem p l
  -- first hits
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec (by norm_num) (h.speed _ (hpt l)) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := h.solve _ (hpt l) i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  have agree_first : ∀ l l', F l ≤ F l' → ∀ i,
      run (pt l) i (F l) = run (pt l') i (F l) := by
    intro l l' hle i
    apply agree_at_limit (h.speed _ (hpt l) i) (h.speed _ (hpt l') i)
      (by linarith [hF1 l])
    intro s hs0 hsF
    apply h.agree _ _ (hpt l) (hpt l') s hs0
    · intro j u hu0 hus hu
      have := hFmin l j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin l' j u hu0 hu
      linarith
  -- the run of the exit found last
  obtain ⟨q, -, hqmax⟩ := Finset.exists_max_image (Finset.range p) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have found : ∀ l, l < p → ∃ i, run (pt q) i (F l) = pt l := by
    intro l hl
    obtain ⟨i, hi⟩ := hFhit l
    exact ⟨i, by rw [← agree_first l q (hqmax l (Finset.mem_range.mpr hl)) i]; exact hi⟩
  -- Slow is near every exit that is still unexplored
  have near : ∀ x l, 0 ≤ x → l < p → x < F l →
      dist (run (pt q) 0 x) (pt l) ≤ (T₁ - x) / V := by
    intro x l hx0 hl hxF
    have hq := hqmax l (Finset.mem_range.mpr hl)
    have hag : run (pt l) 0 x = run (pt q) 0 x :=
      h.agree _ _ (hpt l) (hpt q) x hx0
        (fun j u hu0 hus hu => by have := hFmin l j u hu0 hu; linarith)
        (fun j u hu0 hus hu => by have := hFmin q j u hu0 hu; linarith) 0
    obtain ⟨t, ht0, htT, ht⟩ := h.solve _ (hpt l) 0
    have htF := hFmin l 0 t ht0 ht
    have hsp := hslow _ (hpt l) x t hx0 (by linarith)
    rw [ht, hag] at hsp
    calc _ ≤ 1 / V * (t - x) := hsp
      _ ≤ 1 / V * (T₁ - x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (T₁ - x) / V := by ring
  have hρ : (T₁ - τ) / V = Real.sin b - g / V := by
    rw [hT₁]; field_simp; ring
  by_cases hcase : ∃ l t, l < p ∧ 0 ≤ t ∧ t ≤ τ ∧ run (pt q) 0 t = pt l ∧
      (T₁ - τ) / V < dist (run (pt q) 0 τ) (pt l)
  · -- Slow visited an exit far from its position at time `τ`
    obtain ⟨l, t₀, hl, ht0, htτ, hhit, hfar⟩ := hcase
    have hsq := hslow _ (hpt q)
    have hd1 := hsq t₀ τ ht0 htτ
    rw [hhit, dist_comm] at hd1
    have ht₀ : t₀ < 2 * τ - T₁ := by
      have h1 : (T₁ - τ) / V < (τ - t₀) / V := by
        calc _ < _ := hfar
          _ ≤ _ := hd1
          _ = _ := by ring
      have h2 := (div_lt_div_iff_of_pos_right hV0).mp h1
      linarith
    -- Slow's first visit of a grid point
    have hH : ∀ l, ∃ s : ℝ, (∃ t, 0 ≤ t ∧ run (pt q) 0 t = pt l) →
        0 ≤ s ∧ run (pt q) 0 s = pt l ∧ ∀ t, 0 ≤ t → run (pt q) 0 t = pt l → s ≤ t := by
      intro l
      by_cases hl : ∃ t, 0 ≤ t ∧ run (pt q) 0 t = pt l
      · obtain ⟨s, h1, h2, h3⟩ := hit_spec (h.speed _ (hpt q) 0) hl
        exact ⟨s, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨0, fun h' => absurd h' hl⟩
    choose s hs using hH
    obtain ⟨l₀, hl₀Z, hl₀min⟩ := Finset.exists_min_image
      ((Finset.range p).filter (fun l => ∃ t, 0 ≤ t ∧ run (pt q) 0 t = pt l)) s
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, t₀, ht0, hhit⟩⟩
    have hl₀ := Finset.mem_range.mp (Finset.mem_filter.mp hl₀Z).1
    obtain ⟨hu0, huhit, -⟩ := hs l₀ (Finset.mem_filter.mp hl₀Z).2
    have hmin : ∀ l t, l < p → 0 ≤ t → run (pt q) 0 t = pt l → s l₀ ≤ t := by
      intro l t hl ht hlt
      exact (hl₀min l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, t, ht, hlt⟩)).trans
        ((hs l ⟨t, ht, hlt⟩).2.2 t ht hlt)
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s l₀ := ⟨_, rfl⟩
    rw [← hu] at hu0 huhit hmin
    have hut : u ≤ t₀ := hmin l t₀ hl ht0 hhit
    have hVu : V ≤ u := by
      have h1 := hsq 0 u le_rfl hu0
      have h2 := hpt l₀
      rw [Metric.mem_sphere, dist_comm] at h2
      rw [h.start _ (hpt q) 0, huhit, h2, sub_zero, one_div, inv_mul_eq_div,
        le_div_iff₀ hV0] at h1
      linarith
    obtain ⟨hθ1, hθ2, hkey⟩ := dtl_key hV hb0 hb2 hc hg0 hgV hVu (by linarith)
    obtain ⟨m, hm1, h2m, hmup, hmsin⟩ := dtl_grid hθ1 hθ2 hp100
    have hfars : (T₁ - u) / V < 2 * Real.sin (Real.pi * m / p) := by
      have h1 : (T₁ - u) / V ≤
          2 * Real.sin ((2 * Real.pi + 1 - u) / 4) - 2 / 5 * (g / V) := by
        rw [div_le_iff₀ hV0, sub_mul, mul_assoc (2 / 5 : ℝ), div_mul_cancel₀ _ hV0.ne']
        linarith
      linarith
    have huT : 0 ≤ (T₁ - u) / V := div_nonneg (by linarith) hV0.le
    have hcnt := dtl_fast (h.start _ (hpt q) 1) (h.speed _ (hpt q) 1) hp2
      ((Finset.range p).filter (fun l =>
        2 * Real.sin (Real.pi * m / p) ≤ dist (gridPt p l₀) (gridPt p l)))
      (fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1) (by linarith : 1 ≤ u)
      (by
        intro l hl
        have hlp := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
        have hld : 2 * Real.sin (Real.pi * m / p) ≤ dist (pt l₀) (pt l) :=
          (Finset.mem_filter.mp hl).2
        have hFu : F l ≤ u := by
          by_contra hcon
          have := near u l hu0 hlp (lt_of_not_ge hcon)
          rw [huhit] at this
          linarith
        obtain ⟨i, hi⟩ := found l hlp
        have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi01 with rfl | rfl
        · exfalso
          have h1 := hmin l (F l) hlp (hF0 l) hi
          have h2 : F l = u := le_antisymm hFu h1
          rw [h2, huhit] at hi
          rw [hi, dist_self] at hld
          linarith
        · exact ⟨F l, hF0 l, hFu, hi⟩)
    have hcard := dtl_far_card h2m hm1 hl₀
    have hcardR : (p : ℝ) - 2 * m + 1 ≤ (((Finset.range p).filter (fun l =>
        2 * Real.sin (Real.pi * m / p) ≤ dist (gridPt p l₀) (gridPt p l))).card : ℝ) := by
      have h1 : p + 1 ≤ ((Finset.range p).filter (fun l =>
        2 * Real.sin (Real.pi * m / p) ≤ dist (gridPt p l₀) (gridPt p l))).card + 2 * m := by omega
      have h2 : ((p : ℝ) + 1) ≤ (((Finset.range p).filter (fun l =>
        2 * Real.sin (Real.pi * m / p) ≤ dist (gridPt p l₀) (gridPt p l))).card : ℝ) + 2 * m := by
        exact_mod_cast h1
      linarith
    have hd0 : 0 ≤ 2 * Real.sin (Real.pi / p) := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hπp.le
        (div_le_self Real.pi_pos.le (by exact_mod_cast hp.one_le))
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcardR hd0
    have h2mR : 2 * (m : ℝ) ≤ p := by exact_mod_cast h2m.le
    have hst := dtl_steps hp100 (n := (p : ℝ) - 2 * m) (y := u - 1) (by linarith)
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by linarith)
    linarith
  · -- all exits far from Slow's position at time `τ` were explored by Fast
    push Not at hcase
    obtain ⟨K, hK1, h2K, hKup, hKsin⟩ := dtl_grid (by linarith : 1 / 2 ≤ b) hb2 hp100
    let N := (Finset.range p).filter (fun l => dist (run (pt q) 0 τ) (pt l) ≤ (T₁ - τ) / V)
    let J := (Finset.range p).filter (fun l => ¬ dist (run (pt q) 0 τ) (pt l) ≤ (T₁ - τ) / V)
    have hNJ : N.card + J.card = p := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hN : N.card ≤ K := by
      by_contra hcon
      obtain ⟨l₁, hl₁, l₂, hl₂, h21, hlo, hhi⟩ := lhc_far_pair hp hK1 h2K N
        (fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1) (by omega)
      have hch := lhc_chord (p := p) h2K h21 hlo hhi
      have h1 := (Finset.mem_filter.mp hl₁).2
      have h2 := (Finset.mem_filter.mp hl₂).2
      have htri := dist_triangle (pt l₁) (run (pt q) 0 τ) (pt l₂)
      rw [dist_comm (pt l₁) (run (pt q) 0 τ)] at htri
      change 2 * Real.sin (Real.pi * K / p) ≤ dist (pt l₁) (pt l₂) at hch
      linarith
    have hcnt := dtl_fast (h.start _ (hpt q) 1) (h.speed _ (hpt q) 1) hp2 J
      (fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1) hτ1
      (by
        intro l hl
        have hlp := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
        have hld := lt_of_not_ge (Finset.mem_filter.mp hl).2
        have hFτ : F l ≤ τ := by
          by_contra hcon
          have := near τ l (by linarith) hlp (lt_of_not_ge hcon)
          linarith
        obtain ⟨i, hi⟩ := found l hlp
        have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi01 with rfl | rfl
        · have := hcase l (F l) hlp (hF0 l) hFτ hi
          linarith
        · exact ⟨F l, hF0 l, hFτ, hi⟩)
    have hJR : (p : ℝ) - K ≤ J.card := by
      have h1 : p ≤ J.card + K := by omega
      have h2 : (p : ℝ) ≤ (J.card : ℝ) + K := by exact_mod_cast h1
      linarith
    have hd0 : 0 ≤ 2 * Real.sin (Real.pi / p) := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hπp.le
        (div_le_self Real.pi_pos.le (by exact_mod_cast hp.one_le))
      linarith
    have h1 := mul_le_mul_of_nonneg_right hJR hd0
    have h2KR : (K : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : K + 1 ≤ p)
    have hst := dtl_steps hp100 (n := (p : ℝ) - K - 1) (y := τ - 1) (by linarith)
      (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) (by linarith)
    rw [hτ] at hst
    linarith

/-! ## The generated model -/

/-- **The Half-Chord lower bound in the generated model**: for `V ≥ 2.75`, every strategy that
solves the slice `v = V` has deadline at least
`HC(V) = (1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`. -/
theorem halfChord_lower {V : ℝ} (hV : 2.75 ≤ V) (A : Models.model_disk_two_speeds.Algo)
    (hsol : ∀ w : Models.model_disk_two_speeds.World, Models.model_disk_two_speeds.admits A w →
      Models.model_disk_two_speeds.realParam (.speedOf 1) w = V →
      Models.model_disk_two_speeds.Solves A w)
    (w₀ : Models.model_disk_two_speeds.World) (hadm : Models.model_disk_two_speeds.admits A w₀)
    (hD : w₀.val.speeds 1 = V) :
    (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2) ≤ A.val.T := by
  have hV0 : 0 < V := by linarith
  have hadm' : Compose.Admissible Models.parts_disk_two_speeds A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm'
  have hk2 : A.val.k = 2 := hk
  have hw₀ : Compose.WellFormed Models.parts_disk_two_speeds w₀.val := w₀.property
  have hsp0 : w₀.val.speeds 0 = 1 := hw₀.2.2.2.2.2.2.1.2.1
  have hfaulty : w₀.val.faulty = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp hw₀.2.2.2.2.2.1)
  let wp : E → SearchInstance := fun p => lhcWorld w₀.val p
  let ix : Fin 2 → Fin A.val.k := fun i => Fin.cast hk2.symm i
  let run : E → Fin 2 → ℝ → E := fun p i s => A.val.γ (wp p) A.val.coins (ix i) (s / V)
  have hspd : ∀ p ∈ S1, ∀ i : Fin 2,
      SpeedBounded (w₀.val.speeds i.val / V) (run p i) := by
    intro p hp i
    have hb : SpeedBounded (w₀.val.speeds (ix i).val) (A.val.γ (wp p) A.val.coins (ix i)) :=
      (hspeed (wp p) (lhcWorld_wf hw₀ hp)).2 (ix i)
    exact lhc_rescale hV0 hb
  have hslow : ∀ q ∈ S1, SpeedBounded (1 / V) (run q 0) := by
    intro q hq
    have := hspd q hq 0
    simp only [Fin.val_zero, hsp0] at this
    exact this
  have hfam : RunFamily 2 run (V * A.val.T) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp i
      show A.val.γ (wp p) A.val.coins (ix i) (0 / V) = 0
      rw [zero_div, hstart (wp p) (lhcWorld_wf hw₀ hp) A.val.coins (ix i)]
      exact hw₀.2.2.1.2.2.1
    · intro p hp i
      apply lhc_speed_mono (hspd p hp i)
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [Fin.val_zero, hsp0]
        rw [div_le_one hV0]; linarith
      · simp only [Fin.val_one, hD]
        rw [div_self hV0.ne']
    · intro p q hp hq s hs0 hnp hnq i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hnews⟩ := hcomm (wp p) (wp q) (lhcWorld_wf hw₀ hp)
        (lhcWorld_wf hw₀ hq) (lhcWorld_sameShape w₀.val p q) A.val.coins (ix i) (s / V) hne
      have hjx : ix (Fin.cast hk2 j) = j := Fin.ext rfl
      rcases hnews with ⟨-, s', hs'0, hs'u, hs'⟩ | ⟨-, s', hs'0, hs'u, hs'⟩
      · apply hnp (Fin.cast hk2 j) (V * s') (by positivity)
        · have := (le_div_iff₀ hV0).mp (hs'u.trans hus); linarith
        · show A.val.γ (wp p) A.val.coins (ix (Fin.cast hk2 j)) (V * s' / V) = p
          rw [mul_div_cancel_left₀ _ hV0.ne', hjx]
          exact hs'
      · apply hnq (Fin.cast hk2 j) (V * s') (by positivity)
        · have := (le_div_iff₀ hV0).mp (hs'u.trans hus); linarith
        · show A.val.γ (wp q) A.val.coins (ix (Fin.cast hk2 j)) (V * s' / V) = q
          rw [mul_div_cancel_left₀ _ hV0.ne', hjx]
          exact hs'
    · intro p hp i
      have hsolp : ∀ i : Fin A.val.k, i.val ∉ (wp p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (wp p).exits, A.val.γ (wp p) A.val.coins i t = e :=
        hsol ⟨wp p, lhcWorld_wf hw₀ hp⟩ hadm hD
      obtain ⟨t, ht0, htT, e, he, het⟩ := hsolp (ix i) (by
        show (ix i).val ∉ w₀.val.faulty
        rw [hfaulty]; simp)
      have hep : e = p := Finset.mem_singleton.mp he
      refine ⟨V * t, by positivity, mul_le_mul_of_nonneg_left htT hV0.le, ?_⟩
      show A.val.γ (wp p) A.val.coins (ix i) (V * t / V) = p
      rw [mul_div_cancel_left₀ _ hV0.ne', het, hep]
  have h2V : 0 < 2 / V := by positivity
  have h2V1 : 2 / V < 1 := (div_lt_one hV0).mpr (by linarith)
  have hcore := dtl_core hfam hV hslow (b := Real.arccos (2 / V)) (Real.arccos_pos.mpr h2V1)
    (Real.arccos_lt_pi_div_two.mpr h2V) (Real.cos_arccos (by linarith) h2V1.le)
  have hneg : Real.arccos (-2 / V) = Real.pi - Real.arccos (2 / V) := by
    rw [neg_div, Real.arccos_neg]
  have hsq : Real.sqrt (1 - 4 / V ^ 2) = Real.sin (Real.arccos (2 / V)) := by
    rw [Real.sin_arccos]; congr 1; ring
  rw [hneg, hsq, div_add' _ _ _ hV0.ne', div_le_iff₀ hV0]
  linarith

end MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

namespace MobilityMatters.Survey.Evacuation.RowsDiskTwoSpeeds

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- **[Lamprou2020Fast], §5.1 and §5.3**: for every `V ≥ c`, with `c = 2.75` in the row's window
`[2.745, 2.755)`, every strategy that solves the slice `v = V` needs the Half-Chord time
`(1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`.  The proof is ours (module docstring). -/
theorem obligation_lb_Lamprou2020Fast_disk_two_speeds_0 :
    Claims.evacuation.obligation_lb_Lamprou2020Fast_disk_two_speeds_0
      Models.model_disk_two_speeds Models.model_disk_two_speeds_assumptions := by
  refine ⟨2.75, by norm_num, by norm_num, ?_⟩
  intro V hV A hsol w₀ hadm₀ hD₀ ε hε
  refine ⟨w₀, hadm₀, hD₀, ?_⟩
  have hb := DiskTwoSpeeds.halfChord_lower hV A hsol w₀ hadm₀ hD₀
  change (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2) - ε ≤
    A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskTwoSpeeds
