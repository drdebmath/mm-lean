module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC, regular hexagon: two marked edges fix the third direction

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-55 (the lines `l`, `l'` are
parallel: the movers' edge has a fixed direction). Subtask of #1203 (`sixFamily_ratio`).

The unit edge vectors `e_p, e_{p+2}, e_{p+4}` of the alternate edges of a regular hexagon sum to
`0` and make angles of `2π/3`. For `v1 = ±e_{2i+p}`, `v2 = ±e_{2j+p}` (unit vectors along two
marked edges, signs unknown) `v1 + v2` has norm `1` iff the signs agree, and then it is
`∓e_{2k+p}`; otherwise `v1 - v2 = ±e_{2k+p}`. So `sixDir w1 w2` is parallel to the third marked
edge whatever the orientations of `w1`, `w2`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31: the third marked edge has the direction fixed by the other two | `sixDir_edge` | PROVED |
| edge `m` of the hexagon is `ρ` times the unit vector at `φ + πm/3 + 2π/3` | `six_edge` | PROVED |
| alternate unit edge vectors sum to `0` | `six_sum` | PROVED |
| the sign analysis of `sixDir` for unit `a + b + c = 0` | `sixDir_unit` | PROVED |

Proof. `six_seg` writes `y - x = t • (V_{m+1} - V_m)` on edge `m`; `six_edge` and the angle
identity put the three marked edges at `β, β + 2π/3, β + 4π/3`, whose unit vectors sum to `0`
(`six_sum`). `sixDir_unit` then gives `sixDir (t1 • a) (t2 • b) = -(sign t1) • c` in all four sign
cases (`‖a - b‖² = 3` from `⟪a, b⟫ = -1/2`), and the cross product of two multiples of `c` is `0`.
`hρ` is not needed: `ρ = 0` makes `x1 = y1`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-- The direction of the third marked edge of a regular hexagon, from difference vectors `w1`,
`w2` along the other two marked edges. -/
def sixDir (w1 w2 : P) : P :=
  if ‖‖w1‖⁻¹ • w1 + ‖w2‖⁻¹ • w2‖ = 1 then ‖w1‖⁻¹ • w1 + ‖w2‖⁻¹ • w2
  else ‖w1‖⁻¹ • w1 - ‖w2‖⁻¹ • w2

/-- The unit vector at angle `α`. -/
abbrev sixU (α : ℝ) : P := !₂[Real.cos α, Real.sin α]

/-- The unit vector `sixU α` has Euclidean norm `1`, by `cos² α + sin² α = 1`. -/
theorem sixU_norm (α : ℝ) : ‖sixU α‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Rotating the angle `α` by `π/3` acts on cosine and sine by the matrix with entries `1/2` and `√3/2`: gives the formulas for `cos (α + π/3)` and `sin (α + π/3)` in terms of `cos α`, `sin α`. -/
theorem six_rot (α : ℝ) : Real.cos (α + Real.pi / 3) =
      Real.cos α / 2 - Real.sqrt 3 / 2 * Real.sin α ∧
    Real.sin (α + Real.pi / 3) = Real.sin α / 2 + Real.sqrt 3 / 2 * Real.cos α := by
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> ring

/-- Rotating the angle `α` by `2π/3` (two steps of `π/3`): gives `cos` and `sin` of `α + π/3 + π/3` in terms of `cos α`, `sin α`, using `√3 * √3 = 3`. -/
theorem six_rot2 (α : ℝ) : Real.cos (α + Real.pi / 3 + Real.pi / 3) =
      -Real.cos α / 2 - Real.sqrt 3 / 2 * Real.sin α ∧
    Real.sin (α + Real.pi / 3 + Real.pi / 3) = -Real.sin α / 2 + Real.sqrt 3 / 2 * Real.cos α := by
  obtain ⟨c1, s1⟩ := six_rot α
  obtain ⟨c2, s2⟩ := six_rot (α + Real.pi / 3)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [c2, s2, c1, s1]
  constructor
  · linear_combination (-(Real.cos α) / 4) * h3
  · linear_combination (-(Real.sin α) / 4) * h3

/-- The edge vector of edge `m` of the regular hexagon. -/
theorem six_edge (o : P) (ρ φ : ℝ) (m : ℕ) :
    polyVertex o ρ φ 6 (m + 1) - polyVertex o ρ φ 6 m =
      ρ • sixU (φ + 2 * Real.pi * m / 6 + 2 * Real.pi / 3) := by
  set α := φ + 2 * Real.pi * m / 6
  have e1 : φ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = α + Real.pi / 3 := by
    simp only [α]; push_cast; ring
  have e0 : φ + 2 * Real.pi * (m : ℝ) / ((6 : ℕ) : ℝ) = α := by
    simp only [α]; push_cast; ring
  have e2 : α + 2 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi / 3 := by ring
  obtain ⟨c1, s1⟩ := six_rot α
  obtain ⟨c2, s2⟩ := six_rot2 α
  unfold polyVertex sixU
  rw [e1, e0, e2, c1, s1, c2, s2]
  ext i
  fin_cases i <;> simp <;> ring

/-- The three unit vectors at angles `β`, `β + 2π/3`, `β + 4π/3` sum to `0`. -/
theorem six_sum (β : ℝ) :
    sixU β + sixU (β + 2 * Real.pi / 3) + sixU (β + 2 * (2 * Real.pi / 3)) = 0 := by
  have ea : β + 2 * Real.pi / 3 = (β + Real.pi / 3) + Real.pi / 3 := by ring
  have eb : β + 2 * (2 * Real.pi / 3) =
      (((β + Real.pi / 3) + Real.pi / 3) + Real.pi / 3) + Real.pi / 3 := by ring
  obtain ⟨c2, s2⟩ := six_rot2 β
  obtain ⟨c4, s4⟩ := six_rot2 ((β + Real.pi / 3) + Real.pi / 3)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have C : Real.cos β + (-Real.cos β / 2 - Real.sqrt 3 / 2 * Real.sin β) +
      (-(-Real.cos β / 2 - Real.sqrt 3 / 2 * Real.sin β) / 2 -
        Real.sqrt 3 / 2 * (-Real.sin β / 2 + Real.sqrt 3 / 2 * Real.cos β)) = 0 := by
    linear_combination (-(Real.cos β) / 4) * h3
  have S : Real.sin β + (-Real.sin β / 2 + Real.sqrt 3 / 2 * Real.cos β) +
      (-(-Real.sin β / 2 + Real.sqrt 3 / 2 * Real.cos β) / 2 +
        Real.sqrt 3 / 2 * (-Real.cos β / 2 - Real.sqrt 3 / 2 * Real.sin β)) = 0 := by
    linear_combination (-(Real.sin β) / 4) * h3
  unfold sixU
  rw [ea, eb, c4, s4, c2, s2]
  ext i
  fin_cases i
  · simpa using C
  · simpa using S

/-- Two points `x`, `y` of the segment `[A, B]` differ by a real multiple of `B - A`: `y - x = t • (B - A)` for some `t`. -/
theorem six_seg {A B x y : P} (hx : x ∈ segment ℝ A B) (hy : y ∈ segment ℝ A B) :
    ∃ t : ℝ, y - x = t • (B - A) := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  obtain ⟨a', b', -, -, hab', rfl⟩ := hy
  refine ⟨b' - b, ?_⟩
  rw [show a = 1 - b by linarith, show a' = 1 - b' by linarith]
  module

/-- The abstract step: unit vectors `a + b + c = 0`, `w1 = t1 • a`, `w2 = t2 • b`. -/
theorem sixDir_unit {a b c : P} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hs : a + b + c = 0) {t1 t2 : ℝ} (h1 : t1 ≠ 0) (h2 : t2 ≠ 0) :
    sixDir (t1 • a) (t2 • b) = (-(|t1|⁻¹ * t1)) • c := by
  have hab : a + b = -c := by rw [← sub_eq_zero, sub_neg_eq_add]; exact hs
  have hσ : ∀ t : ℝ, t ≠ 0 → |t|⁻¹ * t = 1 ∨ |t|⁻¹ * t = -1 := by
    intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · right; rw [abs_of_neg h]; field_simp
    · left; rw [abs_of_pos h]; field_simp
  have v1 : ‖t1 • a‖⁻¹ • (t1 • a) = (|t1|⁻¹ * t1) • a := by
    rw [norm_smul, ha, mul_one, smul_smul, Real.norm_eq_abs]
  have v2 : ‖t2 • b‖⁻¹ • (t2 • b) = (|t2|⁻¹ * t2) • b := by
    rw [norm_smul, hb, mul_one, smul_smul, Real.norm_eq_abs]
  unfold sixDir
  rw [v1, v2]
  have hinner : inner ℝ a b = -1 / 2 := by
    have := norm_add_sq_real a b
    rw [hab, norm_neg, hc, ha, hb] at this
    linarith
  have hsub : ‖a - b‖ ≠ 1 := by
    intro h
    have := norm_sub_sq_real a b
    rw [h, ha, hb, hinner] at this
    norm_num at this
  rcases hσ t1 h1 with e1 | e1 <;> rcases hσ t2 h2 with e2 | e2 <;> rw [e1, e2]
  · have hp : ‖(1 : ℝ) • a + (1 : ℝ) • b‖ = 1 := by rw [one_smul, one_smul, hab, norm_neg, hc]
    simp only [hp, ↓reduceIte]
    rw [one_smul, one_smul, hab]; simp
  · have hn : ‖(1 : ℝ) • a + (-1 : ℝ) • b‖ ≠ 1 := by
      rw [show (1 : ℝ) • a + (-1 : ℝ) • b = a - b by module]; exact hsub
    simp only [hn, ↓reduceIte]
    rw [show (1 : ℝ) • a - (-1 : ℝ) • b = a + b by module, hab]; simp
  · have hn : ‖(-1 : ℝ) • a + (1 : ℝ) • b‖ ≠ 1 := by
      rw [show (-1 : ℝ) • a + (1 : ℝ) • b = -(a - b) by module, norm_neg]; exact hsub
    simp only [hn, ↓reduceIte]
    rw [show (-1 : ℝ) • a - (1 : ℝ) • b = -(a + b) by module, hab]; simp
  · have hp : ‖(-1 : ℝ) • a + (-1 : ℝ) • b‖ = 1 := by
      rw [show (-1 : ℝ) • a + (-1 : ℝ) • b = -(a + b) by module, hab, neg_neg, hc]
    simp only [hp, ↓reduceIte]
    rw [show (-1 : ℝ) • a + (-1 : ℝ) • b = -(a + b) by module, hab]; simp

/-- The cross product of two real multiples of the same vector `u` is `0`. -/
theorem six_cross_smul (u : P) (r s : ℝ) : cross (r • u) (s • u) = 0 := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `x1 ≠ y1` on the marked edge `2i + p`, `x2 ≠ y2` on `2j + p` and `x3, y3` on `2k + p` of a
regular hexagon (`i, j, k < 3` distinct): `sixDir (y1 - x1) (y2 - x2)` is non-zero and parallel to
`y3 - x3`. -/
theorem sixDir_edge {o : P} {ρ φ : ℝ} {p i j k : ℕ} (hρ : 0 < ρ) (hi : i < 3) (hj : j < 3)
    (hk : k < 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x1 y1 x2 y2 x3 y3 : P}
    (h1 : x1 ≠ y1) (h2 : x2 ≠ y2)
    (hx1 : x1 ∈ supEdge o ρ φ 6 (2 * i + p)) (hy1 : y1 ∈ supEdge o ρ φ 6 (2 * i + p))
    (hx2 : x2 ∈ supEdge o ρ φ 6 (2 * j + p)) (hy2 : y2 ∈ supEdge o ρ φ 6 (2 * j + p))
    (hx3 : x3 ∈ supEdge o ρ φ 6 (2 * k + p)) (hy3 : y3 ∈ supEdge o ρ φ 6 (2 * k + p)) :
    sixDir (y1 - x1) (y2 - x2) ≠ 0 ∧ cross (sixDir (y1 - x1) (y2 - x2)) (y3 - x3) = 0 := by
  have _hρ := hρ
  obtain ⟨t1, ht1⟩ := six_seg hx1 hy1
  obtain ⟨t2, ht2⟩ := six_seg hx2 hy2
  obtain ⟨t3, ht3⟩ := six_seg hx3 hy3
  set β := φ + 2 * Real.pi * (p : ℝ) / 6 + 2 * Real.pi / 3
  have hang : ∀ m : ℕ, φ + 2 * Real.pi * ((2 * m + p : ℕ) : ℝ) / 6 + 2 * Real.pi / 3 =
      β + (m : ℝ) * (2 * Real.pi / 3) := by
    intro m; simp only [β]; push_cast; ring
  rw [six_edge, hang, smul_smul] at ht1 ht2 ht3
  have t1n : t1 * ρ ≠ 0 := by
    intro h
    rw [h, zero_smul, sub_eq_zero] at ht1; exact h1 ht1.symm
  have t2n : t2 * ρ ≠ 0 := by
    intro h
    rw [h, zero_smul, sub_eq_zero] at ht2; exact h2 ht2.symm
  have hsum : sixU (β + (i : ℝ) * (2 * Real.pi / 3)) + sixU (β + (j : ℝ) * (2 * Real.pi / 3)) +
      sixU (β + (k : ℝ) * (2 * Real.pi / 3)) = 0 := by
    have h0 := six_sum β
    have z : β + ((0 : ℕ) : ℝ) * (2 * Real.pi / 3) = β := by push_cast; ring
    have o : β + ((1 : ℕ) : ℝ) * (2 * Real.pi / 3) = β + 2 * Real.pi / 3 := by push_cast; ring
    have w : β + ((2 : ℕ) : ℝ) * (2 * Real.pi / 3) = β + 2 * (2 * Real.pi / 3) := by
      push_cast; ring
    interval_cases i <;> interval_cases j <;> interval_cases k <;> (try omega) <;>
      simp only [z, o, w] <;> rw [← h0] <;> abel
  rw [ht1, ht2, ht3, sixDir_unit (sixU_norm _) (sixU_norm _) (sixU_norm _) hsum t1n t2n]
  refine ⟨?_, ?_⟩
  · refine smul_ne_zero ?_ ?_
    · exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr t1n)) t1n)
    · intro h; have := sixU_norm (β + (k : ℝ) * (2 * Real.pi / 3)); rw [h, norm_zero] at this
      exact zero_ne_one this
  · exact six_cross_smul _ _ _

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

