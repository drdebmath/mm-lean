module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry

@[expose] public section

/-!
# Configurations outside the target-square construction

Mamino2016Square §4, Configurations 1–3. Four distinct robots are Orthogonal, in a closed Thin Hexagon
(collinear quadruples: extreme to extreme), Non-Convex (a point in a closed nondegenerate triangle, edges
included), or admit a strictly convex non-orthogonal cyclic labelling. The disjuncts are the bodies of
`Orthogonal`, `ThinHexagon`, `NonConvex` of `AsyncSquareClasses.lean` for a relabelling `z = x ∘ e`.

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Configurations 1–3 | `cover_nonsquare` | PROVED |

Proof: the signed areas of the four triangles give the affine dependence of the robots
(`cv_lam`, a Radon partition). One robot against three puts it in the closed triangle of the
others (`cv_tri`, Non-Convex); two against two gives a strictly convex cycle whose diagonals
cross (`cv_cross`, Orthogonal or `SquareLabelling`); all four collinear, the two extremes span
the closed Thin Hexagon and no robot is a beacon (`cv_collinear`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareClasses

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

/-- The disjunction of `cover_nonsquare` for one labelling (bodies of the class predicates). -/
def CoverBody (z : Config 4) : Prop :=
      ((sqDot (z 2 - z 0) (z 3 - z 1) = 0 ∧ ∃ c ∈ segment ℝ (z 0) (z 2), c ∈ segment ℝ (z 1) (z 3)) ∨
       ((0 ≤ sqDot (z 1 - z 0) (z 2 - z 0) ∧ sqDot (z 1 - z 0) (z 2 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0) ∧ |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 1 - z 0) ∧
      (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 2 - z 0) ∧ (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * (sqDot (z 1 - z 0) (z 1 - z 0) - sqDot (z 1 - z 0) (z 2 - z 0))) ∧
    (0 ≤ sqDot (z 1 - z 0) (z 3 - z 0) ∧ sqDot (z 1 - z 0) (z 3 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0) ∧ |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 1 - z 0) ∧
      (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 3 - z 0) ∧ (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * (sqDot (z 1 - z 0) (z 1 - z 0) - sqDot (z 1 - z 0) (z 3 - z 0))) ∧
    ¬ (∃ nearA side : Bool,
      z 2 = ((if nearA then z 0 + (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0) else z 1 - (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0)) + (if side then (Real.sin (5 * Real.pi / 36) / 4) else -(Real.sin (5 * Real.pi / 36) / 4)) • quarterTurn (z 1 - z 0)) ∧
      z 3 = ((if (!nearA) then z 0 + (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0) else z 1 - (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0)) + (if side then (Real.sin (5 * Real.pi / 36) / 4) else -(Real.sin (5 * Real.pi / 36) / 4)) • quarterTurn (z 1 - z 0)))) ∨
       (orient (z 0) (z 1) (z 2) ≠ 0 ∧ ∃ p ∈ segment ℝ (z 1) (z 2), z 3 ∈ segment ℝ (z 0) p) ∨
       SquareLabelling z)

/-- The determinant form of `sqCross`: for vectors `u w : P`, `sqCross u w` is `u 0 * w 1 - u 1 * w 0`. -/
theorem cv_cross_eq (u w : P) : sqCross u w = u 0 * w 1 - u 1 * w 0 := by
  simp only [sqCross, dot_eq, qt0, qt1]; ring

/-- The signed-area form of `orient`: `orient a b c` is the determinant of the edge vectors `b - a` and `c - a`, expanded in coordinates. -/
theorem cv_orient_eq (a b c : P) :
    orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  unfold orient; rw [cv_cross_eq]; simp only [PiLp.sub_apply]

/-- Two expansion identities for `sqDot` and `sqCross` in vectors `u v w : P`: the first expresses `sqDot u u * sqCross v w` through the pairwise dots and crosses with `u`, and the second expands `sqDot u u * sqDot v w` as `sqDot u v * sqDot u w + sqCross u v * sqCross u w`. -/
theorem cv_line (u v w : P) :
    sqDot u u * sqCross v w = sqCross u w * sqDot u v - sqCross u v * sqDot u w ∧
    sqDot u u * sqDot v w = sqDot u v * sqDot u w + sqCross u v * sqCross u w := by
  simp only [cv_cross_eq, dot_eq]; constructor <;> ring

/-- Difference form of `sqCross u (a - b)` with respect to a third point `c`: `sqCross u (a - b) = sqCross u (a - c) - sqCross u (b - c)`. -/
theorem cv_cross_sub3 (u a b c : P) :
    sqCross u (a - b) = sqCross u (a - c) - sqCross u (b - c) := by
  simp only [cv_cross_eq, PiLp.sub_apply]; ring

/-- Difference form of `sqDot u (a - b)` with respect to a third point `c`: `sqDot u (a - b) = sqDot u (a - c) - sqDot u (b - c)`. -/
theorem cv_dot_sub3 (u a b c : P) :
    sqDot u (a - b) = sqDot u (a - c) - sqDot u (b - c) := by
  simp only [dot_eq, PiLp.sub_apply]; ring

/-- Dividing by a nonzero real preserves nonnegativity when the numerator and denominator have the same sign: if `D ≠ 0` and `0 ≤ D * A`, then `0 ≤ A / D`. -/
theorem cv_div_nonneg {D A : ℝ} (hD : D ≠ 0) (h : 0 ≤ D * A) : 0 ≤ A / D := by
  rcases lt_or_gt_of_ne hD with h' | h'
  · exact div_nonneg_of_nonpos (by nlinarith) h'.le
  · exact div_nonneg (by nlinarith) h'.le

/-- A convex combination of three points lies in the closed triangle, as a cevian. -/
theorem cv_seg3 (z0 z1 z2 : P) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    ∃ p ∈ segment ℝ z1 z2, a • z0 + b • z1 + c • z2 ∈ segment ℝ z0 p := by
  by_cases hs : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    subst hb0 hc0 ha1
    refine ⟨z1, left_mem_segment ℝ z1 z2, ?_⟩
    simp only [one_smul, zero_smul, add_zero]
    exact left_mem_segment ℝ z0 z1
  · have hs0 : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hs)
    refine ⟨(b / (b + c)) • z1 + (c / (b + c)) • z2,
      ⟨b / (b + c), c / (b + c), div_nonneg hb hs0.le, div_nonneg hc hs0.le, ?_, rfl⟩,
      ⟨a, b + c, ha, hs0.le, by linarith, ?_⟩⟩
    · rw [← add_div, div_self hs]
    · have e1 : (b + c) * (b / (b + c)) = b := by field_simp
      have e2 : (b + c) * (c / (b + c)) = c := by field_simp
      rw [smul_add, smul_smul, smul_smul, e1, e2, add_assoc]

/-- From signed barycentric data for `z3` with respect to `z0 z1 z2`: if `D ≠ 0`, `0 ≤ D * A`, `0 ≤ D * B` and `0 ≤ D * C`, `A + B + C = D`, and `D * z3` agrees coordinatewise with `A • z0 + B • z1 + C • z2` in coordinates `0` and `1`, then `z3` is a convex combination of `z0 z1 z2` and lies on a cevian: some `p` in the closed segment `z1 z2` has `z3` in the closed segment `z0 p`. -/
theorem cv_tri_core (z0 z1 z2 z3 : P) (D A B C : ℝ) (hD : D ≠ 0) (h1 : 0 ≤ D * A)
    (h2 : 0 ≤ D * B) (h3 : 0 ≤ D * C) (ks : A + B + C = D)
    (k0 : D * z3 0 = A * z0 0 + B * z1 0 + C * z2 0)
    (k1 : D * z3 1 = A * z0 1 + B * z1 1 + C * z2 1) :
    ∃ p ∈ segment ℝ z1 z2, z3 ∈ segment ℝ z0 p := by
  have hz : z3 = (A / D) • z0 + (B / D) • z1 + (C / D) • z2 := by
    apply P_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show A / D * z0 0 + B / D * z1 0 + C / D * z2 0 =
        (A * z0 0 + B * z1 0 + C * z2 0) / D by ring, eq_div_iff hD]
      linear_combination k0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show A / D * z0 1 + B / D * z1 1 + C / D * z2 1 =
        (A * z0 1 + B * z1 1 + C * z2 1) / D by ring, eq_div_iff hD]
      linear_combination k1
  rw [hz]
  exact cv_seg3 z0 z1 z2 _ _ _ (cv_div_nonneg hD h1) (cv_div_nonneg hD h2)
    (cv_div_nonneg hD h3) (by rw [← add_div, ← add_div, ks, div_self hD])

/-- Non-Convex: `z 3` in the closed nondegenerate triangle `z 0 z 1 z 2` (signed barycentrics). -/
theorem cv_tri (z : Config 4) (D A B C : ℝ)
    (eD : orient (z 0) (z 1) (z 2) = D) (eA : orient (z 3) (z 1) (z 2) = A)
    (eB : orient (z 0) (z 3) (z 2) = B) (eC : orient (z 0) (z 1) (z 3) = C)
    (hD : D ≠ 0) (h1 : 0 ≤ D * A) (h2 : 0 ≤ D * B) (h3 : 0 ≤ D * C) : CoverBody z := by
  have k0 : orient (z 0) (z 1) (z 2) * z 3 0 = orient (z 3) (z 1) (z 2) * z 0 0 +
      orient (z 0) (z 3) (z 2) * z 1 0 + orient (z 0) (z 1) (z 3) * z 2 0 := by
    simp only [cv_orient_eq]; ring
  have k1 : orient (z 0) (z 1) (z 2) * z 3 1 = orient (z 3) (z 1) (z 2) * z 0 1 +
      orient (z 0) (z 3) (z 2) * z 1 1 + orient (z 0) (z 1) (z 3) * z 2 1 := by
    simp only [cv_orient_eq]; ring
  have ks : orient (z 3) (z 1) (z 2) + orient (z 0) (z 3) (z 2) + orient (z 0) (z 1) (z 3) =
      orient (z 0) (z 1) (z 2) := by
    simp only [cv_orient_eq]; ring
  rw [eD, eA, eB, eC] at k0 k1 ks
  exact Or.inr (Or.inr (Or.inl ⟨by rw [eD]; exact hD,
    cv_tri_core _ _ _ _ D A B C hD h1 h2 h3 ks k0 k1⟩))

/-- Sign coherence of four reals: if the opposite pairs have positive products, `0 < t0 * t2` and `0 < t1 * t3`, and their sums agree, `t0 + t2 = t1 + t3`, then all four are positive or all four are negative. -/
theorem cv_signs (t0 t1 t2 t3 : ℝ) (h02 : 0 < t0 * t2) (h13 : 0 < t1 * t3)
    (hid : t0 + t2 = t1 + t3) :
    (0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ 0 < t3) ∨ (t0 < 0 ∧ t1 < 0 ∧ t2 < 0 ∧ t3 < 0) := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h02 with ⟨a0, a2⟩ | ⟨a0, a2⟩ <;>
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h13 with ⟨a1, a3⟩ | ⟨a1, a3⟩
  · exact Or.inl ⟨a0, a1, a2, a3⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr ⟨a0, a1, a2, a3⟩

/-- Diagonals of a strictly convex cycle cross. -/
theorem cv_cross_core (z0 z1 z2 z3 : P) (t0 t1 t2 t3 : ℝ)
    (hsgn : (0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ 0 < t3) ∨ (t0 < 0 ∧ t1 < 0 ∧ t2 < 0 ∧ t3 < 0))
    (hid : t0 + t2 = t1 + t3)
    (k0 : t1 * z0 0 + t3 * z2 0 = t2 * z1 0 + t0 * z3 0)
    (k1 : t1 * z0 1 + t3 * z2 1 = t2 * z1 1 + t0 * z3 1) :
    ∃ c ∈ segment ℝ z0 z2, c ∈ segment ℝ z1 z3 := by
  have hS : t1 + t3 ≠ 0 := by
    rcases hsgn with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
    · exact (add_pos a1 a3).ne'
    · exact (add_neg a1 a3).ne
  have q0 : 0 ≤ (t1 + t3) * t0 := by
    rcases hsgn with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;> nlinarith
  have q1 : 0 ≤ (t1 + t3) * t1 := by
    rcases hsgn with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;> nlinarith
  have q2 : 0 ≤ (t1 + t3) * t2 := by
    rcases hsgn with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;> nlinarith
  have q3 : 0 ≤ (t1 + t3) * t3 := by
    rcases hsgn with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;> nlinarith
  refine ⟨(t1 / (t1 + t3)) • z0 + (t3 / (t1 + t3)) • z2,
    ⟨t1 / (t1 + t3), t3 / (t1 + t3), cv_div_nonneg hS q1, cv_div_nonneg hS q3, ?_, rfl⟩,
    ⟨t2 / (t1 + t3), t0 / (t1 + t3), cv_div_nonneg hS q2, cv_div_nonneg hS q0, ?_, ?_⟩⟩
  · rw [← add_div, div_self hS]
  · rw [← add_div, add_comm t2 t0, hid, div_self hS]
  · apply P_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-1 / (t1 + t3)) * k0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-1 / (t1 + t3)) * k1

/-- Strictly convex cycles: Orthogonal if the diagonals are perpendicular, else `SquareLabelling`. -/
theorem cv_cross (z : Config 4) (T0 T1 T2 T3 : ℝ)
    (e0 : orient (z 0) (z 1) (z 2) = T0) (e1 : orient (z 1) (z 2) (z 3) = T1)
    (e2 : orient (z 2) (z 3) (z 0) = T2) (e3 : orient (z 3) (z 0) (z 1) = T3)
    (h02 : 0 < T0 * T2) (h13 : 0 < T1 * T3) : CoverBody z := by
  have hid : T0 + T2 = T1 + T3 := by
    rw [← e0, ← e1, ← e2, ← e3]; simp only [cv_orient_eq]; ring
  have k0 : T1 * z 0 0 + T3 * z 2 0 = T2 * z 1 0 + T0 * z 3 0 := by
    rw [← e0, ← e1, ← e2, ← e3]; simp only [cv_orient_eq]; ring
  have k1 : T1 * z 0 1 + T3 * z 2 1 = T2 * z 1 1 + T0 * z 3 1 := by
    rw [← e0, ← e1, ← e2, ← e3]; simp only [cv_orient_eq]; ring
  have hsgn := cv_signs T0 T1 T2 T3 h02 h13 hid
  have hsc : StrictCycle z := by
    rw [strictCycle_iff]; unfold PosCyc NegCyc; rw [e0, e1, e2, e3]; exact hsgn
  by_cases hp : DiagPerp z
  · exact Or.inl ⟨hp, cv_cross_core (z 0) (z 1) (z 2) (z 3) T0 T1 T2 T3 hsgn hid k0 k1⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hsc, hp⟩))

/-- A point off the line through `z0` and `z1`: if `z0 ≠ z1`, `σ ≠ 0`, and `z2 = z0 + κ • (z1 - z0) + σ • quarterTurn (z1 - z0)`, then `sqCross (z1 - z0) (z2 - z0) ≠ 0`, so `z2` is not collinear with `z0` and `z1`. -/
theorem cv_exc (z0 z1 z2 : P) (κ σ : ℝ) (hσ : σ ≠ 0) (h01 : z0 ≠ z1)
    (h : z2 = z0 + κ • (z1 - z0) + σ • quarterTurn (z1 - z0)) :
    sqCross (z1 - z0) (z2 - z0) ≠ 0 := by
  subst h
  have e : sqCross (z1 - z0) (z0 + κ • (z1 - z0) + σ • quarterTurn (z1 - z0) - z0) =
      σ * sqDot (z1 - z0) (z1 - z0) := by
    simp only [cv_cross_eq, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, qt0, qt1]
    ring
  rw [e]
  exact mul_ne_zero hσ (dot_self_pos (sub_ne_zero.mpr h01.symm)).ne'

/-- The variant of `cv_exc` based at `z1`: if `z0 ≠ z1`, `σ ≠ 0`, and `z2 = z1 - κ • (z1 - z0) + σ • quarterTurn (z1 - z0)`, then `sqCross (z1 - z0) (z2 - z0) ≠ 0`, so `z2` is not collinear with `z0` and `z1`. -/
theorem cv_exc2 (z0 z1 z2 : P) (κ σ : ℝ) (hσ : σ ≠ 0) (h01 : z0 ≠ z1)
    (h : z2 = z1 - κ • (z1 - z0) + σ • quarterTurn (z1 - z0)) :
    sqCross (z1 - z0) (z2 - z0) ≠ 0 := by
  subst h
  have e : sqCross (z1 - z0) (z1 - κ • (z1 - z0) + σ • quarterTurn (z1 - z0) - z0) =
      σ * sqDot (z1 - z0) (z1 - z0) := by
    simp only [cv_cross_eq, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, qt0, qt1]
    ring
  rw [e]
  exact mul_ne_zero hσ (dot_self_pos (sub_ne_zero.mpr h01.symm)).ne'

/-- Collinear labellings with `z 0`, `z 1` extreme lie in the closed Thin Hexagon. -/
theorem cv_col (z : Config 4) (h01 : z 0 ≠ z 1)
    (c2 : sqCross (z 1 - z 0) (z 2 - z 0) = 0) (c3 : sqCross (z 1 - z 0) (z 3 - z 0) = 0)
    (d2 : 0 ≤ sqDot (z 1 - z 0) (z 2 - z 0))
    (d2' : sqDot (z 1 - z 0) (z 2 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0))
    (d3 : 0 ≤ sqDot (z 1 - z 0) (z 3 - z 0))
    (d3' : sqDot (z 1 - z 0) (z 3 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0)) :
    CoverBody z := by
  have hsin : 0 < Real.sin (5 * Real.pi / 36) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin (5 * Real.pi / 36) / 4 := div_pos hsin (by norm_num)
  refine Or.inr (Or.inl ⟨⟨d2, d2', ?_, ?_, ?_⟩, ⟨d3, d3', ?_, ?_, ?_⟩, ?_⟩)
  · rw [c2, abs_zero]; exact mul_nonneg hs.le (d2.trans d2')
  · rw [c2, abs_zero, mul_zero]; exact mul_nonneg hs.le d2
  · rw [c2, abs_zero, mul_zero]; exact mul_nonneg hs.le (by linarith)
  · rw [c3, abs_zero]; exact mul_nonneg hs.le (d3.trans d3')
  · rw [c3, abs_zero, mul_zero]; exact mul_nonneg hs.le d3
  · rw [c3, abs_zero, mul_zero]; exact mul_nonneg hs.le (by linarith)
  · rintro ⟨nearA, side, h2, -⟩
    split_ifs at h2
    all_goals first
      | exact cv_exc _ _ _ _ _ hs.ne' h01 h2 c2
      | exact cv_exc _ _ _ _ _ (neg_ne_zero.mpr hs.ne') h01 h2 c2
      | exact cv_exc2 _ _ _ _ _ hs.ne' h01 h2 c2
      | exact cv_exc2 _ _ _ _ _ (neg_ne_zero.mpr hs.ne') h01 h2 c2

/-- A permutation of `Fin 4` sending the first two indices to any prescribed distinct pair: for `i j : Fin 4` with `i ≠ j`, there is an equivalence `e : Fin 4 ≃ Fin 4` with `e 0 = i` and `e 1 = j`. -/
theorem cv_perm2 (i j : Fin 4) (h : i ≠ j) : ∃ e : Fin 4 ≃ Fin 4, e 0 = i ∧ e 1 = j := by
  refine ⟨(Equiv.swap 1 (Equiv.swap 0 i j)).trans (Equiv.swap 0 i), ?_⟩
  revert i j
  decide

/-- Reindexing a covering labelling by an injective map: if `f : Fin 4 → Fin 4` is injective and `CoverBody (x ∘ f)`, then `f` is a bijection, and taking `e` to be that equivalence gives a labelling `z = x ∘ e` with `CoverBody z`. -/
theorem cv_wrap {x : Config 4} (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (h : CoverBody (x ∘ f)) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧ CoverBody z :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), x ∘ f, rfl, h⟩

/-- All four robots on one line: the two extremes span the Thin Hexagon. -/
theorem cv_collinear {x : Config 4} (hx : Function.Injective x)
    (hc : orient (x 0) (x 1) (x 3) = 0) (hd : orient (x 0) (x 1) (x 2) = 0) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧ CoverBody z := by
  have hu : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have hU : 0 < sqDot (x 1 - x 0) (x 1 - x 0) := dot_self_pos hu
  have hcr : ∀ k, sqCross (x 1 - x 0) (x k - x 0) = 0 := by
    intro k
    fin_cases k
    · show sqCross (x 1 - x 0) (x 0 - x 0) = 0
      simp only [cv_cross_eq, PiLp.sub_apply]; ring
    · show sqCross (x 1 - x 0) (x 1 - x 0) = 0
      simp only [cv_cross_eq]; ring
    · exact hd
    · exact hc
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k => sqDot (x 1 - x 0) (x k - x 0)) Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => sqDot (x 1 - x 0) (x k - x 0)) Finset.univ_nonempty
  have hi' : ∀ k, sqDot (x 1 - x 0) (x i - x 0) ≤ sqDot (x 1 - x 0) (x k - x 0) :=
    fun k => hi k (Finset.mem_univ k)
  have hj' : ∀ k, sqDot (x 1 - x 0) (x k - x 0) ≤ sqDot (x 1 - x 0) (x j - x 0) :=
    fun k => hj k (Finset.mem_univ k)
  have hij : i ≠ j := by
    rintro rfl
    have h00 : sqDot (x 1 - x 0) (x 0 - x 0) = 0 := by simp
    linarith [hi' 0, hj' 1]
  have key : ∀ k, sqCross (x j - x i) (x k - x i) = 0 ∧ 0 ≤ sqDot (x j - x i) (x k - x i) ∧
      sqDot (x j - x i) (x k - x i) ≤ sqDot (x j - x i) (x j - x i) := by
    intro k
    have l1 := (cv_line (x 1 - x 0) (x j - x i) (x k - x i)).1
    have l2 := (cv_line (x 1 - x 0) (x j - x i) (x k - x i)).2
    have l3 := (cv_line (x 1 - x 0) (x j - x i) (x j - x i)).2
    have cj : sqCross (x 1 - x 0) (x j - x i) = 0 := by
      rw [cv_cross_sub3 _ _ _ (x 0), hcr j, hcr i, sub_zero]
    have ck : sqCross (x 1 - x 0) (x k - x i) = 0 := by
      rw [cv_cross_sub3 _ _ _ (x 0), hcr k, hcr i, sub_zero]
    have dj : sqDot (x 1 - x 0) (x j - x i) =
        sqDot (x 1 - x 0) (x j - x 0) - sqDot (x 1 - x 0) (x i - x 0) := cv_dot_sub3 _ _ _ _
    have dk : sqDot (x 1 - x 0) (x k - x i) =
        sqDot (x 1 - x 0) (x k - x 0) - sqDot (x 1 - x 0) (x i - x 0) := cv_dot_sub3 _ _ _ _
    rw [cj, ck] at l1 l2
    rw [cj, dj] at l3
    rw [dj, dk] at l2
    refine ⟨?_, ?_, ?_⟩
    · have h0 : sqDot (x 1 - x 0) (x 1 - x 0) * sqCross (x j - x i) (x k - x i) = 0 := by
        rw [l1]; ring
      exact (mul_eq_zero.mp h0).resolve_left hU.ne'
    · nlinarith [hi' k, hj' k, hi' j,
        mul_nonneg (sub_nonneg.2 (hi' j)) (sub_nonneg.2 (hi' k))]
    · nlinarith [hi' k, hj' k, hi' j,
        mul_nonneg (sub_nonneg.2 (hi' j)) (sub_nonneg.2 (hj' k))]
  obtain ⟨e, he0, he1⟩ := cv_perm2 i j hij
  refine ⟨e, _, rfl, cv_col (x ∘ e) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [Function.comp_apply, he0, he1]
  · exact fun h => hij (hx h)
  · exact (key (e 2)).1
  · exact (key (e 3)).1
  · exact (key (e 2)).2.1
  · exact (key (e 2)).2.2
  · exact (key (e 3)).2.1
  · exact (key (e 3)).2.2

set_option synthInstance.maxSize 4096 in
theorem cv_sgn : ∀ s0 s1 s2 s3 : SignType,
    ¬ (s0 ≠ -1 ∧ s1 ≠ -1 ∧ s2 ≠ -1 ∧ s3 ≠ -1 ∧ (s0 = 1 ∨ s1 = 1 ∨ s2 = 1 ∨ s3 = 1)) →
    ¬ (s0 ≠ 1 ∧ s1 ≠ 1 ∧ s2 ≠ 1 ∧ s3 ≠ 1 ∧ (s0 = -1 ∨ s1 = -1 ∨ s2 = -1 ∨ s3 = -1)) →
    ¬ (s0 = 0 ∧ s1 = 0 ∧ s2 = 0 ∧ s3 = 0) →
    (s0 ≠ 0 ∧ s0 * s1 ≠ 1 ∧ s0 * s2 ≠ 1 ∧ s0 * s3 ≠ 1) ∨
    (s1 ≠ 0 ∧ s1 * s0 ≠ 1 ∧ s1 * s2 ≠ 1 ∧ s1 * s3 ≠ 1) ∨
    (s2 ≠ 0 ∧ s2 * s0 ≠ 1 ∧ s2 * s1 ≠ 1 ∧ s2 * s3 ≠ 1) ∨
    (s3 ≠ 0 ∧ s3 * s0 ≠ 1 ∧ s3 * s1 ≠ 1 ∧ s3 * s2 ≠ 1) ∨
    (s0 * s2 = 1 ∧ s1 * s3 = 1) ∨ (s0 * s1 = 1 ∧ s2 * s3 = 1) ∨
    (s0 * s3 = 1 ∧ s1 * s2 = 1) := by
  intro s0 s1 s2 s3
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- Radon partition of the affine dependence `l` of four points: one point against three, or two
against two. -/
theorem cv_lam (l0 l1 l2 l3 : ℝ) (hs : l0 + l1 + l2 + l3 = 0)
    (hnz : ¬ (l0 = 0 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 0)) :
    (l0 ≠ 0 ∧ l0 * l1 ≤ 0 ∧ l0 * l2 ≤ 0 ∧ l0 * l3 ≤ 0) ∨
    (l1 ≠ 0 ∧ l1 * l0 ≤ 0 ∧ l1 * l2 ≤ 0 ∧ l1 * l3 ≤ 0) ∨
    (l2 ≠ 0 ∧ l2 * l0 ≤ 0 ∧ l2 * l1 ≤ 0 ∧ l2 * l3 ≤ 0) ∨
    (l3 ≠ 0 ∧ l3 * l0 ≤ 0 ∧ l3 * l1 ≤ 0 ∧ l3 * l2 ≤ 0) ∨
    (0 < l0 * l2 ∧ 0 < l1 * l3) ∨ (0 < l0 * l1 ∧ 0 < l2 * l3) ∨
    (0 < l0 * l3 ∧ 0 < l1 * l2) := by
  have key := cv_sgn (SignType.sign l0) (SignType.sign l1) (SignType.sign l2)
    (SignType.sign l3) ?_ ?_ ?_
  · simp only [← sign_mul, ne_eq, sign_eq_one_iff, sign_eq_zero_iff, not_lt] at key
    exact key
  · rintro ⟨h0, h1, h2, h3, h⟩
    simp only [ne_eq, sign_eq_neg_one_iff, not_lt, sign_eq_one_iff] at h0 h1 h2 h3 h
    rcases h with h | h | h | h <;> linarith
  · rintro ⟨h0, h1, h2, h3, h⟩
    simp only [ne_eq, sign_eq_one_iff, not_lt, sign_eq_neg_one_iff] at h0 h1 h2 h3 h
    rcases h with h | h | h | h <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [sign_eq_zero_iff] at h0 h1 h2 h3
    exact hnz ⟨h0, h1, h2, h3⟩

theorem cv_main {x : Config 4} (hx : Function.Injective x) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧ CoverBody z := by
  obtain ⟨oa, hoa⟩ : ∃ r, orient (x 1) (x 2) (x 3) = r := ⟨_, rfl⟩
  obtain ⟨ob, hob⟩ : ∃ r, orient (x 0) (x 2) (x 3) = r := ⟨_, rfl⟩
  obtain ⟨oc, hoc⟩ : ∃ r, orient (x 0) (x 1) (x 3) = r := ⟨_, rfl⟩
  obtain ⟨od, hod⟩ : ∃ r, orient (x 0) (x 1) (x 2) = r := ⟨_, rfl⟩
  by_cases hcol : oc = 0 ∧ od = 0
  · exact cv_collinear hx (hoc.trans hcol.1) (hod.trans hcol.2)
  have hs : -oa + ob + -oc + od = 0 := by
    rw [← hoa, ← hob, ← hoc, ← hod]; simp only [cv_orient_eq]; ring
  have hnz : ¬ (-oa = 0 ∧ ob = 0 ∧ -oc = 0 ∧ od = 0) :=
    fun h => hcol ⟨neg_eq_zero.mp h.2.2.1, h.2.2.2⟩
  rcases cv_lam _ _ _ _ hs hnz with h | h | h | h | h | h | h
  · -- `x 0` inside the triangle of the others
    have eB : orient (x 1) (x 0) (x 3) = -oc := by
      rw [← hoc]; simp only [cv_orient_eq]; ring
    have eC : orient (x 1) (x 2) (x 0) = od := by
      rw [← hod]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![1, 2, 3, 0] (by decide)
      (cv_tri (x ∘ ![1, 2, 3, 0]) oa ob (-oc) od hoa hob eB eC
        (fun h0 => h.1 (by rw [h0, neg_zero])) (by nlinarith [h.2.1]) (by nlinarith [h.2.2.1])
        (by nlinarith [h.2.2.2]))
  · -- `x 1` inside
    have eC : orient (x 0) (x 2) (x 1) = -od := by
      rw [← hod]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 2, 3, 1] (by decide)
      (cv_tri (x ∘ ![0, 2, 3, 1]) ob oa oc (-od) hob hoa hoc eC
        h.1 (by nlinarith [h.2.1]) (by nlinarith [h.2.2.1]) (by nlinarith [h.2.2.2]))
  · -- `x 2` inside
    have eA : orient (x 2) (x 1) (x 3) = -oa := by
      rw [← hoa]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 1, 3, 2] (by decide)
      (cv_tri (x ∘ ![0, 1, 3, 2]) oc (-oa) ob od hoc eA hob hod
        (fun h0 => h.1 (by rw [h0, neg_zero])) (by nlinarith [h.2.1]) (by nlinarith [h.2.2.1])
        (by nlinarith [h.2.2.2]))
  · -- `x 3` inside
    have eA : orient (x 3) (x 1) (x 2) = oa := by
      rw [← hoa]; simp only [cv_orient_eq]; ring
    have eB : orient (x 0) (x 3) (x 2) = -ob := by
      rw [← hob]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 1, 2, 3] (by decide)
      (cv_tri (x ∘ ![0, 1, 2, 3]) od oa (-ob) oc hod eA eB hoc
        h.1 (by nlinarith [h.2.1]) (by nlinarith [h.2.2.1]) (by nlinarith [h.2.2.2]))
  · -- diagonals `x 0 x 2` and `x 1 x 3`
    have e2 : orient (x 2) (x 3) (x 0) = ob := by
      rw [← hob]; simp only [cv_orient_eq]; ring
    have e3 : orient (x 3) (x 0) (x 1) = oc := by
      rw [← hoc]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 1, 2, 3] (by decide)
      (cv_cross (x ∘ ![0, 1, 2, 3]) od oa ob oc hod hoa e2 e3
        (by nlinarith [h.2]) (by nlinarith [h.1]))
  · -- diagonals `x 0 x 1` and `x 2 x 3`
    have e0 : orient (x 0) (x 2) (x 1) = -od := by
      rw [← hod]; simp only [cv_orient_eq]; ring
    have e1 : orient (x 2) (x 1) (x 3) = -oa := by
      rw [← hoa]; simp only [cv_orient_eq]; ring
    have e2 : orient (x 1) (x 3) (x 0) = oc := by
      rw [← hoc]; simp only [cv_orient_eq]; ring
    have e3 : orient (x 3) (x 0) (x 2) = ob := by
      rw [← hob]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 2, 1, 3] (by decide)
      (cv_cross (x ∘ ![0, 2, 1, 3]) (-od) (-oa) oc ob e0 e1 e2 e3
        (by nlinarith [h.2]) (by nlinarith [h.1]))
  · -- diagonals `x 0 x 3` and `x 1 x 2`
    have e1 : orient (x 1) (x 3) (x 2) = -oa := by
      rw [← hoa]; simp only [cv_orient_eq]; ring
    have e2 : orient (x 3) (x 2) (x 0) = -ob := by
      rw [← hob]; simp only [cv_orient_eq]; ring
    have e3 : orient (x 2) (x 0) (x 1) = od := by
      rw [← hod]; simp only [cv_orient_eq]; ring
    exact cv_wrap ![0, 1, 3, 2] (by decide)
      (cv_cross (x ∘ ![0, 1, 3, 2]) oc (-oa) (-ob) od hoc e1 e2 e3
        (by nlinarith [h.2]) (by nlinarith [h.1]))

theorem cover_nonsquare {x : Config 4} (hx : Function.Injective x) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧
      ((sqDot (z 2 - z 0) (z 3 - z 1) = 0 ∧ ∃ c ∈ segment ℝ (z 0) (z 2), c ∈ segment ℝ (z 1) (z 3)) ∨
       ((0 ≤ sqDot (z 1 - z 0) (z 2 - z 0) ∧ sqDot (z 1 - z 0) (z 2 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0) ∧ |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 1 - z 0) ∧
      (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 2 - z 0) ∧ (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 2 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * (sqDot (z 1 - z 0) (z 1 - z 0) - sqDot (z 1 - z 0) (z 2 - z 0))) ∧
    (0 ≤ sqDot (z 1 - z 0) (z 3 - z 0) ∧ sqDot (z 1 - z 0) (z 3 - z 0) ≤ sqDot (z 1 - z 0) (z 1 - z 0) ∧ |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 1 - z 0) ∧
      (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * sqDot (z 1 - z 0) (z 3 - z 0) ∧ (Real.cos (5 * Real.pi / 36) / 4) * |sqCross (z 1 - z 0) (z 3 - z 0)| ≤ (Real.sin (5 * Real.pi / 36) / 4) * (sqDot (z 1 - z 0) (z 1 - z 0) - sqDot (z 1 - z 0) (z 3 - z 0))) ∧
    ¬ (∃ nearA side : Bool,
      z 2 = ((if nearA then z 0 + (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0) else z 1 - (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0)) + (if side then (Real.sin (5 * Real.pi / 36) / 4) else -(Real.sin (5 * Real.pi / 36) / 4)) • quarterTurn (z 1 - z 0)) ∧
      z 3 = ((if (!nearA) then z 0 + (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0) else z 1 - (Real.cos (5 * Real.pi / 36) / 4) • (z 1 - z 0)) + (if side then (Real.sin (5 * Real.pi / 36) / 4) else -(Real.sin (5 * Real.pi / 36) / 4)) • quarterTurn (z 1 - z 0)))) ∨
       (orient (z 0) (z 1) (z 2) ≠ 0 ∧ ∃ p ∈ segment ℝ (z 1) (z 2), z 3 ∈ segment ℝ (z 0) p) ∨
       SquareLabelling z) := by
  exact cv_main hx

end MobilityMatters.Survey.UniformCircleFormation.SquareClasses
