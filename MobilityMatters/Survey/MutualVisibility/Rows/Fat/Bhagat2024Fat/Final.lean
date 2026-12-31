module

public import MobilityMatters.Assemble.Plane.Fat
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): robots on a semicircle see each other (S7)

Piece S7 of hub task #3395 (plan of hub task #924), [Bhagat2024Fat] Lemma 3.16 and §3.6 (p. 93).
**To prove** `semicircle_sees`: unit discs whose centres lie on the closed upper half of a circle
(centre `O`, radius `R`), pairwise at distance at least 2, and such that two robots on the same
closed side of the vertical through `O` are at least 3 apart vertically (the spacing of the
dodging destinations `u_k`, §3.4 p. 91), see each other pairwise with **closed-disc boundary
sight** `SeesFatBoundary` (fidelity item (b)).  Witness suggested (checked numerically on 4000
random configurations, least clearance 1.11 > 1, `ownscratch/lane6/s7check.py`): the inner
boundary points `c i + (O - c i) / R`, whose chord keeps every other centre more than 1 away.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.16, §3.6 (all robots on `S(t*)` are mutually visible) | `semicircle_sees` | PROVED (uses only the circle and `hfat`; `hsp` and the upper-half condition are not needed) |
| (helper) three robots on one circle pairwise ≥ 2 apart force radius > 1 | `three_on_circle_radius` | PROVED |
| (helper) the chord of the inner points stays more than 1 from every other centre | `inner_chord_clear` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Final

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane

/-- Three points on a circle of radius `R` about the origin, pairwise at least `2` apart,
force `R > 1`. -/
theorem three_on_circle_radius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b e : V) (R : ℝ) (ha : ‖a‖ = R) (hb : ‖b‖ = R) (he : ‖e‖ = R)
    (hab : 2 ≤ ‖a - b‖) (hae : 2 ≤ ‖a - e‖) (hbe : 2 ≤ ‖b - e‖) : 1 < R := by
  have h1 := norm_sub_sq_real a b
  have h2 := norm_sub_sq_real a e
  have h3 := norm_sub_sq_real b e
  have h4 := norm_add_sq_real (a + b) e
  have h5 := norm_add_sq_real a b
  rw [inner_add_left] at h4
  have n0 := sq_nonneg ‖a + b + e‖
  have s1 : 4 ≤ ‖a - b‖ ^ 2 := by nlinarith [norm_nonneg (a - b)]
  have s2 : 4 ≤ ‖a - e‖ ^ 2 := by nlinarith [norm_nonneg (a - e)]
  have s3 : 4 ≤ ‖b - e‖ ^ 2 := by nlinarith [norm_nonneg (b - e)]
  have hR : 0 ≤ R := ha ▸ norm_nonneg a
  rw [ha, hb] at h1 h5
  rw [ha, he] at h2
  rw [hb, he] at h3
  rw [he] at h4
  nlinarith

/-- The chord between the inner points `(1 - R⁻¹) • a`, `(1 - R⁻¹) • b` of two points `a`, `b`
on the circle of radius `R > 1` stays more than `1` away from any point `e` of that circle at
distance at least `2` from both. -/
theorem inner_chord_clear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b e : V) (R θ : ℝ) (hR : 1 < R) (ha : ‖a‖ = R) (hb : ‖b‖ = R) (he : ‖e‖ = R)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hae : 2 ≤ ‖a - e‖) (hbe : 2 ≤ ‖b - e‖) :
    1 < ‖(1 - R⁻¹) • ((1 - θ) • a + θ • b) - e‖ := by
  set y := (1 - θ) • a + θ • b with hy
  set k := 1 - R⁻¹ with hk
  have hR0 : 0 < R := by linarith
  have hkR : k * R = R - 1 := by rw [hk]; field_simp
  have hk0 : 0 < k := by
    rw [hk]
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    linarith
  have hs : ‖y‖ ≤ R := by
    calc ‖y‖ ≤ ‖(1 - θ) • a‖ + ‖θ • b‖ := norm_add_le _ _
      _ = (1 - θ) * R + θ * R := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
          ha, hb]
      _ = R := by ring
  have hs0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hae' : inner ℝ a e ≤ R ^ 2 - 2 := by
    have h := norm_sub_sq_real a e
    rw [ha, he] at h
    nlinarith [norm_nonneg (a - e)]
  have hbe' : inner ℝ b e ≤ R ^ 2 - 2 := by
    have h := norm_sub_sq_real b e
    rw [hb, he] at h
    nlinarith [norm_nonneg (b - e)]
  have hm : inner ℝ y e = (1 - θ) * inner ℝ a e + θ * inner ℝ b e := by
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hm1 : inner ℝ y e ≤ R ^ 2 - 2 := by
    rw [hm]
    nlinarith [mul_le_mul_of_nonneg_left hae' (by linarith : (0:ℝ) ≤ 1 - θ),
      mul_le_mul_of_nonneg_left hbe' hθ0]
  have hm2 : inner ℝ y e ≤ ‖y‖ * R := by
    have := real_inner_le_norm y e
    rwa [he] at this
  have hexp : ‖k • y - e‖ ^ 2 = k ^ 2 * ‖y‖ ^ 2 - 2 * k * inner ℝ y e + R ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, he, Real.norm_of_nonneg hk0.le]
    ring
  have hf : 1 < k ^ 2 * ‖y‖ ^ 2 - 2 * k * inner ℝ y e + R ^ 2 := by
    rcases lt_or_eq_of_le hs with hlt | heq
    · have hks : k * ‖y‖ < R - 1 := by
        rw [← hkR]
        exact mul_lt_mul_of_pos_left hlt hk0
      have hks0 : 0 ≤ k * ‖y‖ := mul_nonneg hk0.le hs0
      have h1 : 1 < (R - k * ‖y‖) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hm2 hk0.le]
    · rw [heq]
      have h2 : k ^ 2 * R ^ 2 = (R - 1) ^ 2 := by rw [← hkR]; ring
      have h3 : k * R ^ 2 = (R - 1) * R := by rw [← hkR]; ring
      nlinarith [mul_le_mul_of_nonneg_left hm1 hk0.le]
  by_contra hn
  replace hn := not_lt.mp hn
  nlinarith [norm_nonneg (k • y - e)]

/-- **Robots on an upper semicircle with the dodging spacing see each other.** -/
theorem semicircle_sees {n : ℕ} (c : Config n) (O : P) (R : ℝ)
    (hfat : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))
    (hon : ∀ i, dist (c i) O = R ∧ O 1 ≤ c i 1)
    (hsp : ∀ i j, i ≠ j → 0 ≤ (c i 0 - O 0) * (c j 0 - O 0) → 3 ≤ |c i 1 - c j 1|) :
    ∀ i j, i ≠ j → SeesFatBoundary c i j := by
  intro i j hij
  have hR' : ∀ m, ‖c m - O‖ = R := fun m => by rw [← dist_eq_norm]; exact (hon m).1
  have hd : ∀ m m', m ≠ m' → 2 ≤ ‖(c m - O) - (c m' - O)‖ := fun m m' h => by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hfat m m' h
  have hR1 : 1 ≤ R := by
    have h1 := hfat i j hij
    have h2 := dist_triangle (c i) O (c j)
    rw [dist_comm O (c j), (hon i).1, (hon j).1] at h2
    linarith
  have hR0 : 0 < R := by linarith
  have hsph : ∀ m, c m + R⁻¹ • (O - c m) ∈ Metric.sphere (c m) 1 := fun m => by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← dist_eq_norm, dist_comm O (c m), (hon m).1,
      inv_mul_cancel₀ hR0.ne']
  refine ⟨_, hsph i, _, hsph j, ?_⟩
  intro l hli hlj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxl⟩
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hxl
  have hR : 1 < R := three_on_circle_radius (c i - O) (c j - O) (c l - O) R (hR' i) (hR' j)
    (hR' l) (hd i j hij) (hd i l (Ne.symm hli)) (hd j l (Ne.symm hlj))
  have key := inner_chord_clear (c i - O) (c j - O) (c l - O) R θ hR (hR' i) (hR' j) (hR' l)
    hθ0 hθ1 (hd i l (Ne.symm hli)) (hd j l (Ne.symm hlj))
  have hid : (1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) - c l =
      (1 - R⁻¹) • ((1 - θ) • (c i - O) + θ • (c j - O)) - (c l - O) := by
    module
  rw [hid] at hxl
  linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Final
