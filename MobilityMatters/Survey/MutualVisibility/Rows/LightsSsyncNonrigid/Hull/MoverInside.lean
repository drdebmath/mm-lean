module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewSide
public import MobilityMatters.Survey.MutualVisibility.Shared.Inner2

@[expose] public section


/-!
# hullProg (hub task #1844, piece of #1923): an outward move stays inside the other supporting lines

Status: PROVED (`mover_inside : MoverInsideStmt`; hub task #1925; new program, no paper attribution).
In coordinates along the line `ab` (`x`) and the normal `n` (`y`) at `q = c i`: every robot lies in
`⟪x - q, n⟫ ≤ 0` (`ViewSide.view_side`), so `w = c j` has `w_y < 0`; the seen robot in the
direction of `w` (`ViewSide.seen_first'`) has sine `|w_y| / ‖w - q‖`, which bounds the step
(`stepLen_le`); the endpoint of `a`, `b` on the side of `m_x` bounds `d |m_x| ≤ -⟪q - w, m⟫`
(`d = min (|qa|, |qb|)`), and `|w_y| m_y < w_x m_x ≤ ‖w - q‖ |m_x|` gives
`θ · stepLen · m_y ≤ -⟪q - w, m⟫ / 4`.

| source | Lean name | status |
|---|---|---|
| an outward (R2) move stays strictly inside every other supporting line (new program, #1844) | `mover_inside` | PROVED |
| plane coordinates of inner products and norms | `inner2` (thin application of the shared `Shared.Inner2.inner_coord2`), `coord_perp_inner`, `coord_perp_norm`, `coord_inner`, `coord_norm` | PROVED |
| the real inequality of the step | `real_core` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.MoverInside

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **An outward (R2) move stays strictly inside every other supporting line**: if every robot is
in the closed half-plane `⟪x - c j, m⟫ ≤ 0` of a supporting line through the robot `c j`, the
mover `c i` is strictly inside it, and `c j` is off the mover's line (`⟪c j - c i, n⟫ ≠ 0`), then
every point `c i + θ (outDest - c i)`, `0 < θ ≤ 1`, of the move is strictly inside it. -/
def MoverInsideStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ (l : Fin k → Fin 2) (i j : Fin k)
    (a b n m : P), Bdry (c i) (pts (gview c l i)) a b n →
    (∀ x, inner ℝ (c x - c j) m ≤ 0) → inner ℝ (c i - c j) m < 0 →
    inner ℝ (c j - c i) n ≠ 0 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    inner ℝ (c i + θ • (outDest (c i) a b n (pts (gview c l i)) - c i) - c j) m < 0

/-- The inner product in plane coordinates; the proof is the shared
`Shared.Inner2.inner_coord2`. -/
theorem inner2 (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.Inner2.inner_coord2 x y

/-- A vector orthogonal to a unit normal: its inner products in the coordinate along the line. -/
theorem coord_perp_inner (u m n : P) (hn : n 0 * n 0 + n 1 * n 1 = 1)
    (hu : inner ℝ u n = 0) :
    inner ℝ u m = (u 1 * n 0 - u 0 * n 1) * (m 1 * n 0 - m 0 * n 1) := by
  rw [inner2] at hu ⊢
  linear_combination (-(u 0 * m 0 + u 1 * m 1)) * hn + (m 0 * n 0 + m 1 * n 1) * hu

/-- A vector `u` orthogonal to a unit normal `n` (`n₀² + n₁² = 1`) has squared norm equal to the square of its coordinate along the line, `(u₁ n₀ - u₀ n₁)²`. -/
theorem coord_perp_norm (u n : P) (hn : n 0 * n 0 + n 1 * n 1 = 1)
    (hu : inner ℝ u n = 0) : ‖u‖ ^ 2 = (u 1 * n 0 - u 0 * n 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]
  rw [inner2] at hu
  linear_combination (-(u 0 * u 0 + u 1 * u 1)) * hn + (u 0 * n 0 + u 1 * n 1) * hu

/-- The inner product of `w` and `m` in coordinates along and normal to a unit vector `n`: the product of the along-line coordinates plus the product of the normal components `⟪w, n⟫ ⟪m, n⟫`. -/
theorem coord_inner (w m n : P) (hn : n 0 * n 0 + n 1 * n 1 = 1) :
    inner ℝ w m = (w 1 * n 0 - w 0 * n 1) * (m 1 * n 0 - m 0 * n 1) +
      inner ℝ w n * inner ℝ m n := by
  rw [inner2, inner2, inner2]
  linear_combination (-(w 0 * m 0 + w 1 * m 1)) * hn

/-- Pythagoras in coordinates for a unit normal `n`: `‖w‖² = (w₁ n₀ - w₀ n₁)² + ⟪w, n⟫²`. -/
theorem coord_norm (w n : P) (hn : n 0 * n 0 + n 1 * n 1 = 1) :
    ‖w‖ ^ 2 = (w 1 * n 0 - w 0 * n 1) ^ 2 + inner ℝ w n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2, inner2]
  linear_combination (-(w 0 * w 0 + w 1 * w 1)) * hn

/-- A point of the view is a robot's point. -/
theorem exists_of_mem_pts {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i : Fin k} {y : P}
    (h : y ∈ pts (gview c l i)) : ∃ x, c x = y := by
  classical
  unfold pts gview at h
  rw [Finset.image_image, Finset.mem_image] at h
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j, hj⟩

/-- The real inequality behind `mover_inside`. -/
theorem real_core {G my h θ d U ux mx wx wy N t : ℝ} (hG : 0 < G) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hh0 : 0 < h) (hstep : h ≤ d / 4 * (-wy / N)) (hN : 0 < N) (hd0 : 0 ≤ d)
    (hd1 : d ≤ t * U) (hd2 : d ≤ (1 - t) * U) (ht0 : 0 < t) (ht1 : t < 1) (hU : U ≤ |ux|)
    (hA : -G - t * (ux * mx) ≤ 0) (hB : -G + (1 - t) * (ux * mx) ≤ 0)
    (hWm : G = wx * mx + wy * my) (hwx : |wx| ≤ N) : -G + θ * h * my < 0 := by
  by_cases hmy : my ≤ 0
  · have : θ * h * my ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hmy
    linarith
  push Not at hmy
  have hmx := abs_nonneg mx
  have hdm : d * |mx| ≤ G := by
    rcases le_total 0 (ux * mx) with hp | hp
    · have e : |ux| * |mx| = ux * mx := by rw [← abs_mul, abs_of_nonneg hp]
      have h1 : d * |mx| ≤ (1 - t) * U * |mx| := mul_le_mul_of_nonneg_right hd2 hmx
      have h2 : (1 - t) * U * |mx| ≤ (1 - t) * |ux| * |mx| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by linarith)) hmx
      nlinarith
    · have e : |ux| * |mx| = -(ux * mx) := by rw [← abs_mul, abs_of_nonpos hp]
      have h1 : d * |mx| ≤ t * U * |mx| := mul_le_mul_of_nonneg_right hd1 hmx
      have h2 : t * U * |mx| ≤ t * |ux| * |mx| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU ht0.le) hmx
      nlinarith
  have hS : -wy * my ≤ N * |mx| := by
    have h1 : wx * mx ≤ |wx| * |mx| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |wx| * |mx| ≤ N * |mx| := mul_le_mul_of_nonneg_right hwx hmx
    nlinarith
  have hS' : -wy * my / N ≤ |mx| := by rw [div_le_iff₀ hN]; linarith
  have h3 : h * my ≤ d / 4 * |mx| := by
    calc h * my ≤ d / 4 * (-wy / N) * my := mul_le_mul_of_nonneg_right hstep hmy.le
      _ = d / 4 * (-wy * my / N) := by ring
      _ ≤ d / 4 * |mx| := mul_le_mul_of_nonneg_left hS' (by positivity)
  have h4 : θ * h * my ≤ h * my := by nlinarith [mul_pos hh0 hmy]
  linarith

/-- **An outward (R2) move stays strictly inside every other supporting line** (proof of `MoverInsideStmt`): bounds the step by the sine to the first seen robot in the direction of `c j` and by the distance to the nearer endpoint of `a b`, then closes with `real_core`. -/
theorem mover_inside : MoverInsideStmt := by
  intro k c hc l i j a b n m hB hall hij hjn θ hθ0 hθ1
  have hji : j ≠ i := by
    rintro rfl
    rw [sub_self, inner_zero_left] at hij
    exact lt_irrefl _ hij
  have hpos := stepLen_pos hB
  obtain ⟨ha, hb, -, hq, hn1, hbn, hside⟩ := hB
  obtain ⟨j', -, hs, μ, hμ0, -, hμ⟩ := ViewSide.seen_first' k c hc i j hji
  have hj'V : c j' ∈ pts (gview c l i) := ViewSide.mem_pts_gview c l i j' (Or.inr hs)
  have hwy : inner ℝ (c j - c i) n < 0 :=
    lt_of_le_of_ne ((ViewSide.view_side k c hc l i n).1 hside j) hjn
  have hW : 0 < ‖c j - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hji (hc h))
  have hsine : sineTo (c i) n (c j') = -inner ℝ (c j - c i) n / ‖c j - c i‖ := by
    unfold sineTo
    rw [hμ, real_inner_smul_left, ite_eq_right (mul_ne_zero hμ0.ne' hwy.ne), norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_pos hμ0, abs_of_neg hwy, mul_div_mul_left _ _ hμ0.ne']
  have hstep := stepLen_le (p := c i) (a := a) (b := b) hn1 hj'V
  rw [hsine] at hstep
  obtain ⟨t, ht0, ht1, ht⟩ := ViewSide.openSegment_sub' hq
  obtain ⟨xa, hxa⟩ := exists_of_mem_pts ha
  obtain ⟨xb, hxb⟩ := exists_of_mem_pts hb
  have hA := hall xa
  have hBb := hall xb
  rw [hxa, show a - c j = (c i - c j) - (c i - a) by abel, ht, inner_sub_left,
    real_inner_smul_left] at hA
  rw [hxb, show b - c j = (c i - c j) + ((b - a) - (c i - a)) by abel, ht,
    show (b - a) - t • (b - a) = (1 - t) • (b - a) by rw [sub_smul, one_smul],
    inner_add_left, real_inner_smul_left] at hBb
  have hda : dist (c i) a = t * ‖b - a‖ := by
    rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hdb : dist (c i) b = (1 - t) * ‖b - a‖ := by
    rw [dist_eq_norm, show c i - b = (c i - a) - (b - a) by abel, ht,
      show t • (b - a) - (b - a) = -((1 - t) • (b - a)) by rw [sub_smul, one_smul]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 - t)]
  have hd1 : min (dist (c i) a) (dist (c i) b) ≤ t * ‖b - a‖ := hda ▸ min_le_left _ _
  have hd2 : min (dist (c i) a) (dist (c i) b) ≤ (1 - t) * ‖b - a‖ := hdb ▸ min_le_right _ _
  have hd0 : 0 ≤ min (dist (c i) a) (dist (c i) b) := le_min dist_nonneg dist_nonneg
  have hnn : n 0 * n 0 + n 1 * n 1 = 1 := by
    have h0 := real_inner_self_eq_norm_sq n
    rw [hn1, inner2] at h0
    linarith
  have hum := coord_perp_inner (b - a) m n hnn hbn
  have hu2 := coord_perp_norm (b - a) n hnn hbn
  have hWm := coord_inner (c j - c i) m n hnn
  have hW2 := coord_norm (c j - c i) n hnn
  have hU : ‖b - a‖ ≤ |(b - a) 1 * n 0 - (b - a) 0 * n 1| := by
    nlinarith [sq_abs ((b - a) 1 * n 0 - (b - a) 0 * n 1),
      abs_nonneg ((b - a) 1 * n 0 - (b - a) 0 * n 1), norm_nonneg (b - a)]
  have hwx : |(c j - c i) 1 * n 0 - (c j - c i) 0 * n 1| ≤ ‖c j - c i‖ := by
    nlinarith [sq_abs ((c j - c i) 1 * n 0 - (c j - c i) 0 * n 1),
      abs_nonneg ((c j - c i) 1 * n 0 - (c j - c i) 0 * n 1), norm_nonneg (c j - c i),
      sq_nonneg (inner ℝ (c j - c i) n)]
  have hG : inner ℝ (c i - c j) m = -inner ℝ (c j - c i) m := by
    rw [← neg_sub, inner_neg_left]
  rw [hG, hum] at hA hBb
  rw [hG] at hij
  have e : c i + θ • (outDest (c i) a b n (pts (gview c l i)) - c i) - c j =
      (c i - c j) + (θ * stepLen (c i) a b n (pts (gview c l i))) • n := by
    unfold outDest
    rw [add_sub_cancel_left, smul_smul]
    abel
  rw [e, inner_add_left, real_inner_smul_left, hG, real_inner_comm m n]
  exact real_core (by linarith) hθ0 hθ1 hpos
    hstep hW hd0 hd1 hd2 ht0 ht1 hU hA hBb hWm hwx

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.MoverInside
