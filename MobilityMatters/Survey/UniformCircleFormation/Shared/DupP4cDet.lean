module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared trigonometric helpers of the period-3 and period-4 centre proofs (cleanup #6608)

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.24 p. 50 (determinant step) | `dup4c_det` | PROVED |
| Lemma 5.2.24 p. 50 (normal cone at a vertex) | `dup4c_band` | PROVED |
| Lemma 5.2.24 p. 50 (centre strictly inside every edge line) | `dup4c_int` | PROVED |

Used by `p4c_*` (AsyncPreRegularCoverPeriodicFourCentre) and `p3g_*` (AsyncPreRegularCoverPeriodicThreeCentreGeom).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- A vector `(w₀, w₁)` orthogonal to the unit directions at angles `a` and `b`, with `sin(b - a) ≠ 0`, is zero (shared by `p4c_det` and `p3g_det`). -/
theorem dup4c_det {w0 w1 a b : ℝ} (h1 : w0 * Real.cos a + w1 * Real.sin a = 0)
    (h2 : w0 * Real.cos b + w1 * Real.sin b = 0) (hs : Real.sin (b - a) ≠ 0) :
    w0 = 0 ∧ w1 = 0 := by
  have e0 : w0 * Real.sin (b - a) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.sin b * h1 - Real.sin a * h2
  have e1 : w1 * Real.sin (b - a) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.cos a * h2 - Real.cos b * h1
  exact ⟨(mul_eq_zero.1 e0).resolve_right hs, (mul_eq_zero.1 e1).resolve_right hs⟩


/-- Normal cone at a vertex of a regular polygon: the supporting normal is within `δ/2` of the vertex direction (shared by `p4c_band` and `p3g_band`). -/
theorem dup4c_band {R A g δ W h : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ : δ < Real.pi)
    (h0 : W + R * Real.cos (A - g) = h) (h1 : W + R * Real.cos (A + δ - g) ≤ h)
    (h2 : W + R * Real.cos (A - δ - g) ≤ h) :
    ∃ q : ℤ, |A - g - q * (2 * Real.pi)| ≤ δ / 2 := by
  obtain ⟨hl, hu⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (A - g)
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul] at hl hu
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) (A - g), ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = toIocDiv Real.two_pi_pos (-Real.pi) (A - g) := ⟨_, rfl⟩
  rw [← hq] at hl hu ⊢
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = A - g - q * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← he] at hl hu ⊢
  have ce : Real.cos e = Real.cos (A - g) := by rw [he]; exact Real.cos_sub_int_mul_two_pi _ _
  have c1 : Real.cos (e + δ) = Real.cos (A + δ - g) := by
    rw [show e + δ = (A + δ - g) - q * (2 * Real.pi) by rw [he]; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have c2 : Real.cos (e - δ) = Real.cos (A - δ - g) := by
    rw [show e - δ = (A - δ - g) - q * (2 * Real.pi) by rw [he]; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have k1 : Real.cos (e + δ) ≤ Real.cos e := by
    rw [c1, ce]; exact le_of_mul_le_mul_left (by linarith) hR
  have k2 : Real.cos (e - δ) ≤ Real.cos e := by
    rw [c2, ce]; exact le_of_mul_le_mul_left (by linarith) hR
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hneg : Real.sin (e + δ / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hc := Real.cos_sub_cos (x := e + δ) (y := e)
    rw [show (e + δ + e) / 2 = e + δ / 2 by ring, show (e + δ - e) / 2 = δ / 2 by ring] at hc
    nlinarith [mul_pos (neg_pos.2 hneg) hs]
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < Real.sin (e - δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc := Real.cos_sub_cos (x := e - δ) (y := e)
    rw [show (e - δ + e) / 2 = e - δ / 2 by ring, show (e - δ - e) / 2 = -(δ / 2) by ring,
      Real.sin_neg] at hc
    nlinarith [mul_pos hpos hs]


/-- The centre of the regular polygon lies strictly inside every edge line (shared by `p4c_int` and `p3g_int`). -/
theorem dup4c_int {W h R X g δ : ℝ} (hR : 0 < R) (hs : Real.sin δ ≠ 0)
    (e0 : W + R * Real.cos (X - g) ≤ h) (e1 : W + R * Real.cos (X + Real.pi - g) ≤ h)
    (e2 : W + R * Real.cos (X + δ - g) ≤ h) (e3 : W + R * Real.cos (X + δ + Real.pi - g) ≤ h) :
    W < h := by
  rw [show X + Real.pi - g = (X - g) + Real.pi by ring, Real.cos_add_pi] at e1
  rw [show X + δ + Real.pi - g = (X - g + δ) + Real.pi by ring, Real.cos_add_pi] at e3
  rw [show X + δ - g = X - g + δ by ring] at e2
  by_contra hc
  push Not at hc
  have c0 : R * Real.cos (X - g) = 0 := by nlinarith
  have c1 : R * Real.cos (X - g + δ) = 0 := by nlinarith
  have d0 := (mul_eq_zero.1 c0).resolve_left hR.ne'
  have d1 := (mul_eq_zero.1 c1).resolve_left hR.ne'
  rw [Real.cos_add, d0, zero_mul, zero_sub, neg_eq_zero] at d1
  have d2 := (mul_eq_zero.1 d1).resolve_right hs
  have := Real.sin_sq_add_cos_sq (X - g)
  rw [d0, d2] at this
  norm_num at this


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
