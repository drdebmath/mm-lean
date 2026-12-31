module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared helpers: polar points on a circle, the half-step angle, cardinality of a bijective image

Source: cleanup task #6497. The private lemmas `lac_polar_of_arg`, `lac_polar_of_cw`,
`lac_reflected_cw` and `lac_chord_sq` were proved identically in five files of
`Survey/UniformCircleFormation` (`AsyncManyLinkAxisCut`, `AsyncManyLinkAxisTargetFix`,
`AsyncManyLinkSymMeanCases`, `AsyncManyLinkSymMiddleCase3`, `AsyncManyLinkSymMiddleCase4`); they are
stated here once. `lac_delta_bounds` was in the same five files (with `5 ≤ n` in four of them, which
follows from the `3 ≤ n` version kept here), and `mlc4_card` in `AsyncManyLinkSymMiddleCase3` and
`AsyncManyLinkSymMiddleCase4`. The repeated `lac_iso_agree` is `ucf_iso_unique`
(`Shared/FsuoIsoUnique.lean`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_polar_of_arg` | PROVED |
| helper (no paper statement) | `ucf_lac_polar_of_cw` | PROVED |
| helper (no paper statement) | `ucf_lac_reflected_cw` | PROVED |
| helper (no paper statement) | `ucf_lac_chord_sq` | PROVED |
| helper (no paper statement) | `ucf_lac_delta_bounds` | PROVED |
| helper (no paper statement) | `ucf_lac_bij_card` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical
open MobilityMatters.Plane

/-- Rebuilding a point from its polar data: if `hr` gives `0 < r` and `hx` gives `‖x - c‖ = r`, then the polar point at centre `c`, radius `r` and angle `argAt c x` is `x` itself. -/
theorem ucf_lac_polar_of_arg {c x : P} {r : ℝ} (hr : 0 < r) (hx : ‖x - c‖ = r) :
    lacPolar c r (argAt c x) = x := by
  have ha : argAt c (lacPolar c r (argAt c x)) = argAt c x := by
    unfold lacPolar
    rw [acc_arg_polar c hr, toIocMod_eq_self]
    unfold argAt
    refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
    have h := Complex.arg_le_pi (⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ)
    linarith
  apply mlg_eq_of_cw (c := c) (p := x)
  · rw [lac_polar_norm c hr.le, hx]
  · unfold cw
    rw [ha]

/-- Rebuilding a point from its clockwise angle: if `hr` gives `0 < r` and `hx` gives `‖x - c‖ = r`, then for every reference angle `a`, the point `x` is the polar point at centre `c`, radius `r` and angle `a - cw c (lacPolar c r a) x`, where `cw c (lacPolar c r a) x` is the clockwise angle from the polar point at angle `a` to `x`. -/
theorem ucf_lac_polar_of_cw {c x : P} {r : ℝ} (hr : 0 < r) (hx : ‖x - c‖ = r)
    (a : ℝ) :
    x = lacPolar c r (a - cw c (lacPolar c r a) x) := by
  symm
  apply mlg_eq_of_cw (c := c) (p := lacPolar c r a)
  · rw [lac_polar_norm c hr.le, hx]
  · rw [lac_polar_cw c hr, sub_sub_cancel]
    exact fc_tm_nonneg (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2

/-- The reflection of a point on the circle stays on the circle and mirrors its clockwise angle. With `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r` and `hx0 : 0 < cw c (lacPolar c r a) x`, letting `y := reflect c (lacPolar 0 s a) x`, one has `‖y - c‖ = r` and `cw c (lacPolar c r a) y = 2 * Real.pi - cw c (lacPolar c r a) x`. -/
theorem ucf_lac_reflected_cw {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) (hx0 : 0 < cw c (lacPolar c r a) x) :
    let y := reflect c (lacPolar 0 s a) x
    ‖y - c‖ = r ∧ cw c (lacPolar c r a) y = 2 * Real.pi - cw c (lacPolar c r a) x := by
  dsimp only
  let q := cw c (lacPolar c r a) x
  have hq0 : 0 < q := hx0
  have hq2 : q < 2 * Real.pi := (fc_cw_mem _ _ _).2
  have he : reflect c (lacPolar 0 s a) x = lacPolar c r (a + q) :=
    (congrArg (reflect c (lacPolar 0 s a)) (ucf_lac_polar_of_cw hr hx a)).trans
      (ucf_lac_polar_reflect c hs r a q)
  rw [he]
  refine ⟨lac_polar_norm c hr.le _, ?_⟩
  change cw c (lacPolar c r a) (lacPolar c r (a + q)) = 2 * Real.pi - q
  rw [lac_polar_cw c hr,
    show a - (a + q) = (2 * Real.pi - q) + (-1 : ℤ) • (2 * Real.pi) by
      rw [zsmul_eq_mul]
      push_cast
      ring,
    toIcoMod_add_zsmul]
  exact fc_tm_nonneg (by linarith) (by linarith)

/-- Squared chord length between two points on a circle of radius `r`: if `hr : 0 < r`, `hx : ‖x - c‖ = r` and `hy : ‖y - c‖ = r`, then for every reference angle `a`, `dist x y ^ 2 = 2 * r ^ 2 * (1 - Real.cos (cw c (lacPolar c r a) x - cw c (lacPolar c r a) y))`, where the angles are the clockwise angles from the polar point at angle `a` to `x` and to `y`. -/
theorem ucf_lac_chord_sq {c x y : P} {r : ℝ} (hr : 0 < r)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    dist x y ^ 2 = 2 * r ^ 2 *
      (1 - Real.cos (cw c (lacPolar c r a) x - cw c (lacPolar c r a) y)) := by
  let p := cw c (lacPolar c r a) x
  let q := cw c (lacPolar c r a) y
  have hdot : dot (y - c) (x - c) = r ^ 2 * Real.cos (p - q) := by
    have ex : x = lacPolar c r (a - p) := ucf_lac_polar_of_cw hr hx a
    have ey : y = lacPolar c r (a - q) := ucf_lac_polar_of_cw hr hy a
    change dot (y - c) (x - c) = r ^ 2 * Real.cos (p - q)
    conv_lhs => rw [ex, ey]
    rw [show p - q = (a - q) - (a - p) by ring, Real.cos_sub]
    simp [lacPolar, dot]
    ring
  have hy' : dot (y - c) (y - c) = r ^ 2 := by rw [← ucf_norm_sq, hy]
  have hx' : dist x c = r := by rwa [dist_eq_norm]
  have he := ft_dist_sq x c (y - c) 1
  rw [one_smul, show c + (y - c) = y by abel, hx', hdot, hy'] at he
  change dist x y ^ 2 = 2 * r ^ 2 * (1 - Real.cos (p - q))
  linear_combination he

/-- If `hn : 3 ≤ n`, then the half-step `Real.pi / n` is positive and strictly below `Real.pi / 2`. -/
theorem ucf_lac_delta_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.pi / n ∧ Real.pi / n < Real.pi / 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_pos
  refine ⟨div_pos hp (by linarith), (div_lt_iff₀ (show (0 : ℝ) < n by linarith)).2 ?_⟩
  have he := mul_le_mul_of_nonneg_left hnR (show 0 ≤ Real.pi / 2 by positivity)
  linarith

/-- If `f` maps the finite set `A` bijectively onto `B`, then `B.card = A.card`. -/
theorem ucf_lac_bij_card {A B : Finset P} {f : P → P}
    (h : Set.BijOn f (A : Set P) (B : Set P)) : B.card = A.card :=
  (Finset.card_nbij f (fun _ hx => h.mapsTo hx) h.injOn h.surjOn).symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
