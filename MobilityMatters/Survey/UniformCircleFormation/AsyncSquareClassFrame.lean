module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry

@[expose] public section

/-!
# Similarity invariance of the square-formation classes

Mamino2016Square §2 (robots have arbitrary similarity frames: scale, rotation, reflection, translation) and §§3–4.
The statements are the bodies of the predicates of `AsyncSquareClasses.lean` with `y` the image of `x` under
`p ↦ F.toLocal p - o`; `c s` stand for the thin-hexagon constants.

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §§2–4 | `frame_orthogonal`, `frame_inThin`, `frame_beacons`, `frame_nonConvex`, `frame_squareLabelling`, `frame_signedDistance`, `frame_convergence` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareClasses

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

/-! ## The linear part of a frame -/

/-- The linear part `v ↦ scale • R v` of a frame. -/
noncomputable def cfM (F : Frame) (v : P) : P :=
  WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp v))

/-- The determinant of the frame's orthogonal matrix. -/
noncomputable def cfD (F : Frame) : ℝ := F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0

/-- The local coordinates of `p` are the linear part `cfM F` applied to the displacement `p - F.origin` from the frame's origin. This is the definition of `Frame.toLocal`, so it holds with no extra hypotheses. -/
theorem cf_toLocal (F : Frame) (p : P) : F.toLocal p = cfM F (p - F.origin) := rfl

/-- The first (local `x`) coordinate of `cfM F v` is `F.scale` times the first row of `F.R` applied to `v`. No extra hypotheses. -/
theorem cfM0 (F : Frame) (v : P) : cfM F v 0 = F.scale * (F.R 0 0 * v 0 + F.R 0 1 * v 1) := by
  simp [cfM]

/-- The second (local `y`) coordinate of `cfM F v` is `F.scale` times the second row of `F.R` applied to `v`. No extra hypotheses. -/
theorem cfM1 (F : Frame) (v : P) : cfM F v 1 = F.scale * (F.R 1 0 * v 0 + F.R 1 1 * v 1) := by
  simp [cfM]

/-- The squared scale of a frame is positive, using `F.scale_pos : 0 < F.scale`. No extra hypotheses. -/
theorem cf_k (F : Frame) : 0 < F.scale ^ 2 := pow_pos F.scale_pos 2

/-- The columns of the orthogonal matrix `F.R` are orthonormal: the first column has squared length `1`, the columns are orthogonal, and the second column has squared length `1`. This unpacks `F.orthogonal : F.R.transpose * F.R = 1`. -/
theorem cf_orth (F : Frame) :
    F.R 0 0 * F.R 0 0 + F.R 1 0 * F.R 1 0 = 1 ∧ F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0 ∧
      F.R 0 1 * F.R 0 1 + F.R 1 1 * F.R 1 1 = 1 := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h11⟩

/-- The `(1, 1)` entry of `F.R` is `cfD F` times the `(0, 0)` entry, where `cfD F` is the determinant of `F.R`. Follows from the first two column relations in `cf_orth`; no extra hypotheses. -/
theorem cf_d (F : Frame) : F.R 1 1 = cfD F * F.R 0 0 := by
  obtain ⟨h00, h01, -⟩ := cf_orth F
  unfold cfD
  linear_combination (-(F.R 1 1)) * h00 + F.R 1 0 * h01

/-- The `(1, 0)` entry of `F.R` is the negative of `cfD F` times the `(0, 1)` entry, where `cfD F` is the determinant of `F.R`. Follows from the second and third column relations in `cf_orth`; no extra hypotheses. -/
theorem cf_c (F : Frame) : F.R 1 0 = -(cfD F * F.R 0 1) := by
  obtain ⟨-, h01, h11⟩ := cf_orth F
  unfold cfD
  linear_combination F.R 1 1 * h01 - F.R 1 0 * h11

/-- The determinant `cfD F` of the orthogonal matrix `F.R` squares to `1`. Follows from the three column relations in `cf_orth`. -/
theorem cf_D2 (F : Frame) : cfD F * cfD F = 1 := by
  obtain ⟨h00, h01, h11⟩ := cf_orth F
  unfold cfD
  linear_combination (F.R 0 1 * F.R 0 1 + F.R 1 1 * F.R 1 1) * h00 + h11 -
    (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) * h01

/-- The determinant `cfD F` of the orthogonal matrix `F.R` is either `1` (no reflection) or `-1` (reflection), from `cf_D2`. -/
theorem cf_D_cases (F : Frame) : cfD F = 1 ∨ cfD F = -1 := mul_self_eq_one_iff.1 (cf_D2 F)

/-- The determinant `cfD F` of the orthogonal matrix `F.R` is nonzero, since it squares to `1` by `cf_D2`. -/
theorem cfD_ne (F : Frame) : cfD F ≠ 0 := by
  intro h
  have := cf_D2 F
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- The linear part `cfM F` preserves addition of displacement vectors: `cfM F (u + v) = cfM F u + cfM F v`. No extra hypotheses. -/
theorem cfM_add (F : Frame) (u v : P) : cfM F (u + v) = cfM F u + cfM F v := by
  apply P_ext <;> simp only [PiLp.add_apply, cfM0, cfM1] <;> ring

/-- The linear part `cfM F` is homogeneous in the real scalar `c`: `cfM F (c • u) = c • cfM F u`. Together with `cfM_add`, this is linearity of the linear part. No extra hypotheses. -/
theorem cfM_smul (F : Frame) (c : ℝ) (u : P) : cfM F (c • u) = c • cfM F u := by
  apply P_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, cfM0, cfM1] <;> ring

/-- The linear part `cfM F` sends the negation of a displacement vector to the negation of its image. No extra hypotheses. -/
theorem cfM_neg (F : Frame) (u : P) : cfM F (-u) = -cfM F u := by
  apply P_ext <;> simp only [PiLp.neg_apply, cfM0, cfM1] <;> ring

/-- The difference of the shifted local coordinates of `p` and `q`, both shifted by the same `o`, is the linear part `cfM F` applied to the displacement `p - q`. No extra hypotheses. -/
theorem cf_sub (F : Frame) (o : P) (p q : P) :
    F.toLocal p - o - (F.toLocal q - o) = cfM F (p - q) := by
  apply P_ext <;> simp only [PiLp.sub_apply, cf_toLocal, cfM0, cfM1] <;> ring

/-- Shifting `a` by the displacement `w` and taking local coordinates then subtracting `o` adds `cfM F w` to the shifted local coordinates of `a`. No extra hypotheses. -/
theorem cf_add (F : Frame) (o : P) (a w : P) :
    F.toLocal (a + w) - o = F.toLocal a - o + cfM F w := by
  apply P_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, cf_toLocal, cfM0, cfM1] <;> ring

/-- Shifting `a` by the displacement `-w` and taking local coordinates then subtracting `o` subtracts `cfM F w` from the shifted local coordinates of `a`. No extra hypotheses. -/
theorem cf_subv (F : Frame) (o : P) (a w : P) :
    F.toLocal (a - w) - o = F.toLocal a - o - cfM F w := by
  apply P_ext <;> simp only [PiLp.sub_apply, cf_toLocal, cfM0, cfM1] <;> ring

/-- The midpoint of the shifted local coordinates of `a` and `b`, minus the shifted local coordinates of `c`, is `cfM F` applied to the midpoint of `a` and `b` minus `c`. No extra hypotheses. -/
theorem cf_mid (F : Frame) (o : P) (a b c : P) :
    midpoint ℝ (F.toLocal a - o) (F.toLocal b - o) - (F.toLocal c - o) =
      cfM F (midpoint ℝ a b - c) := by
  apply P_ext <;> simp only [PiLp.sub_apply, mid0, mid1, cf_toLocal, cfM0, cfM1] <;> ring

/-- The linear part `cfM F` scales the dot product `sqDot` by the squared scale `F.scale ^ 2`, using orthonormality of the columns of `F.R` from `cf_orth`. No extra hypotheses. -/
theorem cf_dot (F : Frame) (u v : P) :
    sqDot (cfM F u) (cfM F v) = F.scale ^ 2 * sqDot u v := by
  obtain ⟨h00, h01, h11⟩ := cf_orth F
  simp only [dot_eq, cfM0, cfM1]
  linear_combination (F.scale ^ 2 * u 0 * v 0) * h00 +
    (F.scale ^ 2 * (u 0 * v 1 + u 1 * v 0)) * h01 + (F.scale ^ 2 * u 1 * v 1) * h11

/-- The linear part `cfM F` scales the cross product `sqCross` by `cfD F * F.scale ^ 2`: the determinant `cfD F` records the sign change under reflection. No extra hypotheses. -/
theorem cf_cross (F : Frame) (u v : P) :
    sqCross (cfM F u) (cfM F v) = cfD F * F.scale ^ 2 * sqCross u v := by
  simp only [sqCross, dot_eq, qt0, qt1, cfM0, cfM1, cfD]
  ring

/-- Scaling the second argument `v` of `sqCross u` by the real scalar `μ` scales the cross product by `μ`. No frame or other hypotheses. -/
theorem cf_cross_smul (u v : P) (μ : ℝ) : sqCross u (μ • v) = μ * sqCross u v := by
  simp only [sqCross, dot_smul_r]

/-- A quarter turn commutes with the linear part `cfM F` up to the determinant factor `cfD F`: under a reflection (`cfD F = -1`) the quarter turn is reversed. No extra hypotheses. -/
theorem cf_qt (F : Frame) (u : P) : quarterTurn (cfM F u) = cfD F • cfM F (quarterTurn u) := by
  have hd := cf_d F
  have hc := cf_c F
  have hD := cf_D2 F
  apply P_ext
  · simp only [qt0, qt1, cfM0, cfM1, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(F.scale * u 0)) * hc + (-(F.scale * u 1)) * hd
  · simp only [qt0, qt1, cfM0, cfM1, PiLp.smul_apply, smul_eq_mul]
    linear_combination (cfD F * F.scale * u 1) * hc + (-(cfD F * F.scale * u 0)) * hd +
      (-(F.scale * (F.R 0 0 * u 0 + F.R 0 1 * u 1))) * hD

/-- The absolute value of `cfD F * F.scale ^ 2 * X` is `F.scale ^ 2 * |X|`: `cfD F` is `±1` by `cf_D_cases` and `F.scale ^ 2` is positive by `cf_k`. No extra hypotheses. -/
theorem cf_abs (F : Frame) (X : ℝ) : |cfD F * F.scale ^ 2 * X| = F.scale ^ 2 * |X| := by
  rw [abs_mul, abs_mul, abs_of_pos (cf_k F)]
  rcases cf_D_cases F with h | h <;> rw [h] <;> norm_num

/-- The orientation `orient`, defined via `sqCross`, of the shifted local coordinates of `a`, `b`, `c` is `cfD F * F.scale ^ 2` times the orientation of `a`, `b`, `c`. No extra hypotheses. -/
theorem cf_orient (F : Frame) (o : P) (a b c : P) :
    orient (F.toLocal a - o) (F.toLocal b - o) (F.toLocal c - o) =
      cfD F * F.scale ^ 2 * orient a b c := by
  simp only [orient, cf_sub F o, cf_cross]

/-! ## The frame map is an affine bijection -/

/-- If the shifted local coordinates of `p` and `q` agree, namely `F.toLocal p - o = F.toLocal q - o`, then `p = q`: the linear part is injective because `cf_dot` and positivity of `F.scale ^ 2` force `p - q = 0`. -/
theorem cf_inj (F : Frame) (o : P) {p q : P} (h : F.toLocal p - o = F.toLocal q - o) :
    p = q := by
  have h1 : cfM F (p - q) = 0 := by rw [← cf_sub F o, h, sub_self]
  by_contra hne
  have hpos := dot_self_pos (sub_ne_zero.2 hne)
  have h2 := cf_dot F (p - q) (p - q)
  rw [h1, SquareGeometry.dot_zero] at h2
  have hk := cf_k F
  nlinarith

/-- The shifted local map `p ↦ F.toLocal p - o` is surjective: for every target `q` in shifted local coordinates, the preimage `F.toGlobal (q + o)` maps to `q`. No hypotheses. -/
theorem cf_surj (F : Frame) (o : P) (q : P) : ∃ p, F.toLocal p - o = q :=
  ⟨F.toGlobal (q + o), by rw [Frame.toLocal_toGlobal, add_sub_cancel_right]⟩

/-- Segment membership is preserved by the shifted local map: `F.toLocal p - o` lies in the segment from `F.toLocal a - o` to `F.toLocal b - o` if and only if `p` lies in the segment from `a` to `b`. No hypotheses. -/
theorem cf_seg (F : Frame) (o : P) (a b p : P) :
    F.toLocal p - o ∈ segment ℝ (F.toLocal a - o) (F.toLocal b - o) ↔ p ∈ segment ℝ a b := by
  have key : ∀ θ : ℝ, (F.toLocal a - o) + θ • ((F.toLocal b - o) - (F.toLocal a - o)) =
      F.toLocal (a + θ • (b - a)) - o := by
    intro θ
    rw [cf_sub F o, cf_add F o, cfM_smul]
  rw [segment_eq_image', segment_eq_image']
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact ⟨θ, hθ, cf_inj F o ((key θ).symm.trans h)⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, key θ⟩

/-- The two shifted segments from `a` to `b` and from `c` to `d` have a common point if and only if the original segments from `a` to `b` and from `c` to `d` have a common point. No hypotheses. -/
theorem cf_segEx (F : Frame) (o : P) (a b c d : P) :
    (∃ z ∈ segment ℝ (F.toLocal a - o) (F.toLocal b - o),
        z ∈ segment ℝ (F.toLocal c - o) (F.toLocal d - o)) ↔
      (∃ z ∈ segment ℝ a b, z ∈ segment ℝ c d) := by
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨p, rfl⟩ := cf_surj F o z
    exact ⟨p, (cf_seg F o a b p).1 h1, (cf_seg F o c d p).1 h2⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨F.toLocal p - o, (cf_seg F o a b p).2 h1, (cf_seg F o c d p).2 h2⟩

/-- There is a point `p` in the shifted segment from `b` to `c` with `F.toLocal d - o` in the shifted segment from `a` to `p` if and only if there is a point `p` in the segment from `b` to `c` with `d` in the segment from `a` to `p`. No hypotheses. -/
theorem cf_ncEx (F : Frame) (o : P) (a b c d : P) :
    (∃ p ∈ segment ℝ (F.toLocal b - o) (F.toLocal c - o),
        F.toLocal d - o ∈ segment ℝ (F.toLocal a - o) p) ↔
      (∃ p ∈ segment ℝ b c, d ∈ segment ℝ a p) := by
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨p, rfl⟩ := cf_surj F o z
    exact ⟨p, (cf_seg F o b c p).1 h1, (cf_seg F o a p d).1 h2⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨F.toLocal p - o, (cf_seg F o b c p).2 h1, (cf_seg F o a p d).2 h2⟩

/-! ## Real-number bookkeeping -/

/-- If `a ≠ 0`, then `a * X = 0` if and only if `X = 0`. -/
theorem cf_mulz {a : ℝ} (ha : a ≠ 0) (X : ℝ) : a * X = 0 ↔ X = 0 :=
  ⟨fun h => (mul_eq_zero.1 h).resolve_left ha, fun h => by rw [h, mul_zero]⟩

/-- If `k` is positive, then `k * X = 0` if and only if `X = 0`. -/
theorem cf_z {k : ℝ} (hk : 0 < k) (X : ℝ) : k * X = 0 ↔ X = 0 := cf_mulz hk.ne' X

/-- If `k` is positive, then `0 < 1 * k * X` if and only if `0 < X`: multiplying by the positive factor `1 * k` preserves positivity. -/
theorem cf_s1 {k : ℝ} (hk : 0 < k) (X : ℝ) : 0 < 1 * k * X ↔ 0 < X := by
  constructor <;> intro h <;> nlinarith

/-- If `k` is positive, then `1 * k * X < 0` if and only if `X < 0`: multiplying by the positive factor `1 * k` preserves negativity. -/
theorem cf_s2 {k : ℝ} (hk : 0 < k) (X : ℝ) : 1 * k * X < 0 ↔ X < 0 := by
  constructor <;> intro h <;> nlinarith

/-- If `k` is positive, then `0 < -1 * k * X` if and only if `X < 0`: the factor `-1 * k` is negative, so it reverses the sign. -/
theorem cf_s3 {k : ℝ} (hk : 0 < k) (X : ℝ) : 0 < -1 * k * X ↔ X < 0 := by
  constructor <;> intro h <;> nlinarith

/-- If `k` is positive, then `-1 * k * X < 0` if and only if `0 < X`: the factor `-1 * k` is negative, so it reverses the sign. -/
theorem cf_s4 {k : ℝ} (hk : 0 < k) (X : ℝ) : -1 * k * X < 0 ↔ 0 < X := by
  constructor <;> intro h <;> nlinarith

/-- Scaling every quantity by a positive factor `k` preserves the five thin-hexagon inequalities: `0 ≤ A`, `A ≤ B`, `|X| ≤ s * B`, `c * |X| ≤ s * A` and `c * |X| ≤ s * (B - A)` hold if and only if the same inequalities hold with `A`, `B` and `|X|` replaced by `k * A`, `k * B` and `k * |X|`. No other hypotheses. -/
theorem cf_thin_real {k : ℝ} (hk : 0 < k) (A B X c s : ℝ) :
    (0 ≤ k * A ∧ k * A ≤ k * B ∧ k * |X| ≤ s * (k * B) ∧
      c * (k * |X|) ≤ s * (k * A) ∧ c * (k * |X|) ≤ s * (k * B - k * A)) ↔
    (0 ≤ A ∧ A ≤ B ∧ |X| ≤ s * B ∧ c * |X| ≤ s * A ∧ c * |X| ≤ s * (B - A)) := by
  have hX := abs_nonneg X
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Negating a signed side value swaps the side: `-1 * (if side then s else -s)` equals `s` when `side` is false and `-s` when `side` is true, i.e. `if !side then s else -s`. No hypotheses. -/
theorem cf_flip (side : Bool) (s : ℝ) :
    -1 * (if side then s else -s) = if (!side) then s else -s := by
  cases side <;> simp

/-! ## The adjacent-beacon equations -/

theorem cf_beq (F : Frame) (o : P) (p a b : P) (near : Bool) (cc σ : ℝ) :
    (F.toLocal p - o = (if near then (F.toLocal a - o) + cc • ((F.toLocal b - o) - (F.toLocal a - o))
        else (F.toLocal b - o) - cc • ((F.toLocal b - o) - (F.toLocal a - o))) +
        σ • quarterTurn ((F.toLocal b - o) - (F.toLocal a - o))) ↔
      (p = (if near then a + cc • (b - a) else b - cc • (b - a)) +
        (cfD F * σ) • quarterTurn (b - a)) := by
  cases near
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cf_sub F o, cf_qt,
      show F.toLocal b - o - cc • cfM F (b - a) + σ • (cfD F • cfM F (quarterTurn (b - a))) =
        F.toLocal (b - cc • (b - a) + (cfD F * σ) • quarterTurn (b - a)) - o by
          rw [cf_add F o, cf_subv F o, cfM_smul, cfM_smul, smul_smul, mul_comm σ (cfD F)]]
    exact ⟨fun h => cf_inj F o h, fun h => by rw [h]⟩
  · simp only [↓reduceIte]
    rw [cf_sub F o, cf_qt,
      show F.toLocal a - o + cc • cfM F (b - a) + σ • (cfD F • cfM F (quarterTurn (b - a))) =
        F.toLocal (a + cc • (b - a) + (cfD F * σ) • quarterTurn (b - a)) - o by
          rw [cf_add F o, cf_add F o, cfM_smul, cfM_smul, smul_smul, mul_comm σ (cfD F)]]
    exact ⟨fun h => cf_inj F o h, fun h => by rw [h]⟩

/-! ## Equivariance of the construction of §3 -/

theorem cf_hX {x : Config 4} (hx : SquareLabelling x) : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0 := by
  rw [cross_pos_eq]
  rcases strictCycle_iff.1 hx.1 with h | h
  · exact h.2.2.2.ne'
  · exact h.2.2.2.ne

theorem cf_cp (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hX : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0) :
    constructionPoint y = F.toLocal (constructionPoint x) - o := by
  have hk := cf_k F
  simp only [constructionPoint, hy, cf_sub F o, cf_cross, cf_qt]
  rcases cf_D_cases F with hD | hD <;> rw [hD] <;> rcases lt_or_gt_of_ne hX with h | h
  · have c1 : ¬ (0 < 1 * F.scale ^ 2 * sqCross (x 3 - x 1) (x 0 - x 1)) := not_lt.2 (by nlinarith)
    have c2 : ¬ (0 < sqCross (x 3 - x 1) (x 0 - x 1)) := not_lt.2 h.le
    simp only [c1, c2, ↓reduceIte]
    rw [cf_add F o, one_smul]
  · have c1 : 0 < 1 * F.scale ^ 2 * sqCross (x 3 - x 1) (x 0 - x 1) := by
      rw [one_mul]; exact mul_pos hk h
    simp only [c1, h, ↓reduceIte]
    rw [cf_add F o, cfM_neg, one_smul]
  · have c1 : 0 < -1 * F.scale ^ 2 * sqCross (x 3 - x 1) (x 0 - x 1) := by nlinarith
    have c2 : ¬ (0 < sqCross (x 3 - x 1) (x 0 - x 1)) := not_lt.2 h.le
    simp only [c1, c2, ↓reduceIte]
    rw [cf_add F o, neg_one_smul, neg_neg]
  · have c1 : ¬ (0 < -1 * F.scale ^ 2 * sqCross (x 3 - x 1) (x 0 - x 1)) := not_lt.2 (by nlinarith)
    simp only [c1, h, ↓reduceIte]
    rw [cf_add F o, cfM_neg, neg_one_smul]

theorem cf_gd (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hX : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0) (i : Fin 4) :
    ∃ μ : ℝ, μ ≠ 0 ∧ guideDir y i = μ • cfM F (guideDir x i) := by
  have hcp := cf_cp F o hy hX
  by_cases h : i = 0 ∨ i = 2
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [guideDir, eq_true h, ↓reduceIte, one_smul]
    rw [hcp, hy 2, cf_sub F o]
  · refine ⟨cfD F, cfD_ne F, ?_⟩
    simp only [guideDir, eq_false h, ↓reduceIte]
    rw [hcp, hy 2, cf_sub F o, cf_qt]

theorem cf_onto (F : Frame) {μ : ℝ} (hμ : μ ≠ 0) (u g : P) :
    onto (cfM F u) (μ • cfM F g) = cfM F (onto u g) := by
  rw [onto_smul hμ]
  simp only [onto, cf_dot, cfM_smul]
  rw [mul_div_mul_left _ _ (cf_k F).ne']

theorem cf_tc (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hX : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0) :
    targetCentre y = F.toLocal (targetCentre x) - o := by
  obtain ⟨μ0, h0, e0⟩ := cf_gd F o hy hX 0
  obtain ⟨μ1, h1, e1⟩ := cf_gd F o hy hX 1
  simp only [targetCentre, e0, e1, hy, cf_mid F o, cf_onto F h0, cf_onto F h1, cf_add F o]

theorem cf_vt (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hX : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0) (i : Fin 4) :
    vertexTarget y i = F.toLocal (vertexTarget x i) - o := by
  obtain ⟨μ, hμ, e⟩ := cf_gd F o hy hX i
  simp only [vertexTarget, e, cf_tc F o hy hX, hy, cf_sub F o, cf_onto F hμ, cf_add F o]

theorem cf_guide (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hX : sqCross (x 3 - x 1) (x 0 - x 1) ≠ 0) (i : Fin 4) (p : P) :
    F.toLocal p - o ∈ guide y i ↔ p ∈ guide x i := by
  obtain ⟨μ, hμ, e⟩ := cf_gd F o hy hX i
  simp only [guide, Set.mem_ofPred_eq, Parallel, e, hy i, cf_sub F o, cf_cross_smul, cf_cross]
  rw [← mul_assoc]
  exact cf_mulz (mul_ne_zero hμ (mul_ne_zero (cfD_ne F) (cf_k F).ne')) _

/-! ## The class predicates -/

theorem frame_orthogonal (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) :
    (sqDot (y 2 - y 0) (y 3 - y 1) = 0 ∧ ∃ c ∈ segment ℝ (y 0) (y 2), c ∈ segment ℝ (y 1) (y 3)) ↔ (sqDot (x 2 - x 0) (x 3 - x 1) = 0 ∧ ∃ c ∈ segment ℝ (x 0) (x 2), c ∈ segment ℝ (x 1) (x 3)) := by
  simp only [hy, cf_sub F o, cf_dot]
  rw [cf_segEx F o (x 0) (x 2) (x 1) (x 3)]
  exact and_congr (cf_z (cf_k F) _) Iff.rfl

theorem frame_inThin (F : Frame) (o a b z : P) (c s : ℝ) :
    (0 ≤ sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o)) ∧ sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o)) ≤ sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal b - o) - (F.toLocal a - o)) ∧ |sqCross ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o))| ≤ s * sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal b - o) - (F.toLocal a - o)) ∧
      c * |sqCross ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o))| ≤ s * sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o)) ∧ c * |sqCross ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o))| ≤ s * (sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal b - o) - (F.toLocal a - o)) - sqDot ((F.toLocal b - o) - (F.toLocal a - o)) ((F.toLocal z - o) - (F.toLocal a - o)))) ↔
    (0 ≤ sqDot (b - a) (z - a) ∧ sqDot (b - a) (z - a) ≤ sqDot (b - a) (b - a) ∧ |sqCross (b - a) (z - a)| ≤ s * sqDot (b - a) (b - a) ∧
      c * |sqCross (b - a) (z - a)| ≤ s * sqDot (b - a) (z - a) ∧ c * |sqCross (b - a) (z - a)| ≤ s * (sqDot (b - a) (b - a) - sqDot (b - a) (z - a))) := by
  simp only [cf_sub F o, cf_dot, cf_cross, cf_abs F]
  exact cf_thin_real (cf_k F) _ _ _ c s

theorem frame_beacons (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) (c s : ℝ) :
    (∃ nearA side : Bool,
      y 2 = ((if nearA then y 0 + c • (y 1 - y 0) else y 1 - c • (y 1 - y 0)) + (if side then s else -s) • quarterTurn (y 1 - y 0)) ∧
      y 3 = ((if (!nearA) then y 0 + c • (y 1 - y 0) else y 1 - c • (y 1 - y 0)) + (if side then s else -s) • quarterTurn (y 1 - y 0))) ↔
    (∃ nearA side : Bool,
      x 2 = ((if nearA then x 0 + c • (x 1 - x 0) else x 1 - c • (x 1 - x 0)) + (if side then s else -s) • quarterTurn (x 1 - x 0)) ∧
      x 3 = ((if (!nearA) then x 0 + c • (x 1 - x 0) else x 1 - c • (x 1 - x 0)) + (if side then s else -s) • quarterTurn (x 1 - x 0))) := by
  simp only [hy, cf_beq F o]
  rcases cf_D_cases F with hD | hD
  · simp only [hD, one_mul]
  · simp only [hD, cf_flip]
    constructor
    · rintro ⟨n, sd, h⟩
      exact ⟨n, !sd, h⟩
    · rintro ⟨n, sd, h⟩
      exact ⟨n, !sd, by simpa only [Bool.not_not] using h⟩

theorem frame_nonConvex (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) :
    (orient (y 0) (y 1) (y 2) ≠ 0 ∧ ∃ p ∈ segment ℝ (y 1) (y 2), y 3 ∈ segment ℝ (y 0) p) ↔ (orient (x 0) (x 1) (x 2) ≠ 0 ∧ ∃ p ∈ segment ℝ (x 1) (x 2), x 3 ∈ segment ℝ (x 0) p) := by
  simp only [hy, cf_orient F o]
  rw [cf_ncEx F o (x 0) (x 1) (x 2) (x 3)]
  exact and_congr (not_congr (cf_mulz (mul_ne_zero (cfD_ne F) (cf_k F).ne') _)) Iff.rfl

theorem frame_squareLabelling (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) :
    SquareLabelling y ↔ SquareLabelling x := by
  have hk := cf_k F
  unfold SquareLabelling StrictCycle DiagPerp
  simp only [hy, cf_orient F o, cf_sub F o, cf_dot]
  rcases cf_D_cases F with hD | hD
  · simp only [hD, cf_s1 hk, cf_s2 hk, cf_z hk]
  · simp only [hD, cf_s3 hk, cf_s4 hk, cf_z hk]
    exact and_congr or_comm Iff.rfl

/-- The signed distances are multiplied by one nonzero constant (negative for reflections). -/
theorem frame_signedDistance (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) (hx : SquareLabelling x) :
    ∃ κ : ℝ, 0 < κ ∧
      ((∀ i, sqCross (y i - targetCentre y) (vertexTarget y i - targetCentre y) = κ * sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x)) ∨
       (∀ i, sqCross (y i - targetCentre y) (vertexTarget y i - targetCentre y) = -(κ * sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x)))) := by
  have hX := cf_hX hx
  refine ⟨F.scale ^ 2, cf_k F, ?_⟩
  have e : ∀ i, sqCross (y i - targetCentre y) (vertexTarget y i - targetCentre y) =
      cfD F * F.scale ^ 2 * sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) := by
    intro i
    rw [cf_tc F o hy hX, cf_vt F o hy hX i, hy i, cf_sub F o, cf_sub F o, cf_cross]
  rcases cf_D_cases F with hD | hD
  · left; intro i; rw [e i, hD, one_mul]
  · right; intro i; rw [e i, hD]; ring

theorem frame_convergence (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o) (hx : SquareLabelling x) (i j : Fin 4) :
    (∃ g ∈ guide y i ∩ guide y j, vertexTarget y i ∈ segment ℝ (y i) g ∧ vertexTarget y j ∈ segment ℝ (y j) g) ↔ (∃ g ∈ guide x i ∩ guide x j, vertexTarget x i ∈ segment ℝ (x i) g ∧ vertexTarget x j ∈ segment ℝ (x j) g) := by
  have hX := cf_hX hx
  constructor
  · rintro ⟨g, ⟨hgi, hgj⟩, hsi, hsj⟩
    obtain ⟨p, rfl⟩ := cf_surj F o g
    rw [cf_vt F o hy hX i, hy i, cf_seg F o] at hsi
    rw [cf_vt F o hy hX j, hy j, cf_seg F o] at hsj
    exact ⟨p, ⟨(cf_guide F o hy hX i p).1 hgi, (cf_guide F o hy hX j p).1 hgj⟩, hsi, hsj⟩
  · rintro ⟨p, ⟨hgi, hgj⟩, hsi, hsj⟩
    refine ⟨F.toLocal p - o, ⟨(cf_guide F o hy hX i p).2 hgi, (cf_guide F o hy hX j p).2 hgj⟩, ?_, ?_⟩
    · rw [cf_vt F o hy hX i, hy i, cf_seg F o]; exact hsi
    · rw [cf_vt F o hy hX j, hy j, cf_seg F o]; exact hsj

end MobilityMatters.Survey.UniformCircleFormation.SquareClasses
