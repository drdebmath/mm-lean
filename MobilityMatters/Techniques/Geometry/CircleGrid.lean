module

public import MobilityMatters.Techniques.Geometry.UnitCircle

@[expose] public section

/-!
# Equally spaced boundary points and inscribed equilateral triangles

`gridPt M l` is the point at angle `2π l / M`. Distinct points of one grid are at
least `2 sin (π/M)` apart (`gridPt_sep`). With `M = 3N`, two indices with the same
residue mod `N` are distinct vertices of one inscribed equilateral triangle, at
distance exactly `√3` (`gridPt_triangle`).

Moved verbatim from `Survey/EvacuationDiskWirelessLower/Grid.lean` (hub task 6420; namespace unchanged).
-/

namespace MobilityMatters.Survey.EvacuationDisk.WirelessLower

open MobilityMatters.Techniques.Geometry.UnitCircle

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The `l`-th of `M` equally spaced points of the unit circle. -/
noncomputable def gridPt (M l : ℕ) : E := circlePoint (2 * Real.pi * l / M)

theorem gridPt_mem (M l : ℕ) : gridPt M l ∈ Metric.sphere (0 : E) 1 :=
  circlePoint_mem_sphere _

/-- `2 - 2 cos (2θ) = 4 sin² θ`. -/
theorem two_sub_two_cos_two_mul (θ : ℝ) :
    2 - 2 * Real.cos (2 * θ) = 4 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']
  ring

/-- On `[a, π - a]`, with `0 ≤ a ≤ π/2`, the sine is at least `sin a`. -/
theorem sin_ge_of_mem {a θ : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ Real.pi / 2)
    (h1 : a ≤ θ) (h2 : θ ≤ Real.pi - a) : Real.sin a ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hθ | hθ
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- Distinct grid points are at least `2 sin (π/M)` apart. -/
theorem gridPt_sep {M l l' : ℕ} (hM : 2 ≤ M) (hl : l < M) (hl' : l' < M) (hne : l ≠ l') :
    2 * Real.sin (Real.pi / M) ≤ dist (gridPt M l) (gridPt M l') := by
  -- reduce to `l' < l`
  wlog hlt : l' < l generalizing l l'
  · rw [dist_comm]
    exact this hl' hl (Ne.symm hne) (by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hsq := dist_circlePoint_sq (2 * Real.pi * l / M) (2 * Real.pi * l' / M)
  set θ : ℝ := Real.pi * ((l : ℝ) - l') / M with hθ
  have harg : 2 * Real.pi * l / M - 2 * Real.pi * l' / M = 2 * θ := by
    rw [hθ]; field_simp
  rw [harg, two_sub_two_cos_two_mul] at hsq
  have hm1 : (1 : ℝ) ≤ (l : ℝ) - l' := by
    have : l' + 1 ≤ l := hlt
    have : ((l' : ℝ) + 1) ≤ l := by exact_mod_cast this
    linarith
  have hm2 : (l : ℝ) - l' ≤ M - 1 := by
    have : l + 1 ≤ M := hl
    have : ((l : ℝ) + 1) ≤ M := by exact_mod_cast this
    have : (0 : ℝ) ≤ l' := Nat.cast_nonneg _
    linarith
  have ha0 : 0 ≤ Real.pi / M := div_nonneg Real.pi_pos.le hMpos.le
  have ha2 : Real.pi / M ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM2
  have hθ1 : Real.pi / M ≤ θ := by
    rw [hθ]
    apply div_le_div_of_nonneg_right _ hMpos.le
    nlinarith [Real.pi_pos]
  have hθ2 : θ ≤ Real.pi - Real.pi / M := by
    rw [hθ]
    have : Real.pi - Real.pi / M = Real.pi * (M - 1) / M := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hMpos.le
    nlinarith [Real.pi_pos]
  have hs := sin_ge_of_mem ha0 ha2 hθ1 hθ2
  have hs0 : 0 ≤ Real.sin (Real.pi / M) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have hd0 : 0 ≤ dist (gridPt M l) (gridPt M l') := dist_nonneg
  have hsq' : (2 * Real.sin (Real.pi / M)) ^ 2 ≤ dist (gridPt M l) (gridPt M l') ^ 2 := by
    unfold gridPt; rw [hsq]; nlinarith
  nlinarith

/-- `cos (2π q / 3) = -1/2` for `q ∈ {±1, ±2}`. -/
theorem cos_two_pi_third (q : ℤ) (hq : q = 1 ∨ q = -1 ∨ q = 2 ∨ q = -2) :
    Real.cos (2 * Real.pi * q / 3) = -1 / 2 := by
  have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have h2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  rcases hq with rfl | rfl | rfl | rfl
  · simpa using h1
  · have : 2 * Real.pi * ((-1 : ℤ) : ℝ) / 3 = -(2 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.cos_neg, h1]
  · have : 2 * Real.pi * ((2 : ℤ) : ℝ) / 3 = 4 * Real.pi / 3 := by push_cast; ring
    rw [this, h2]
  · have : 2 * Real.pi * ((-2 : ℤ) : ℝ) / 3 = -(4 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.cos_neg, h2]

/-- Two distinct indices of `range (3N)` with the same residue mod `N` are
vertices of one inscribed equilateral triangle: their distance is `√3`. -/
theorem gridPt_triangle {N l₁ l₂ : ℕ} (hN : 0 < N) (h₁ : l₁ < 3 * N) (h₂ : l₂ < 3 * N)
    (hne : l₁ ≠ l₂) (hmod : l₁ % N = l₂ % N) :
    dist (gridPt (3 * N) l₁) (gridPt (3 * N) l₂) = Real.sqrt 3 := by
  have hq₁ : l₁ / N < 3 := by rw [Nat.div_lt_iff_lt_mul hN]; linarith
  have hq₂ : l₂ / N < 3 := by rw [Nat.div_lt_iff_lt_mul hN]; linarith
  have hd₁ := Nat.div_add_mod l₁ N
  have hd₂ := Nat.div_add_mod l₂ N
  generalize l₁ / N = a at hq₁ hd₁
  generalize l₂ / N = b at hq₂ hd₂
  generalize hr : l₂ % N = r at hd₂ hmod
  rw [hmod] at hd₁
  have hab : a ≠ b := by
    intro h; apply hne; rw [← hd₁, ← hd₂, h]
  set q : ℤ := (a : ℤ) - (b : ℤ) with hqdef
  have hq : q = 1 ∨ q = -1 ∨ q = 2 ∨ q = -2 := by
    rw [hqdef]; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiff : ((l₁ : ℝ) - l₂) = (q : ℝ) * N := by
    have e1 : (l₁ : ℝ) = N * (a : ℝ) + (r : ℝ) := by exact_mod_cast hd₁.symm
    have e2 : (l₂ : ℝ) = N * (b : ℝ) + (r : ℝ) := by exact_mod_cast hd₂.symm
    rw [e1, e2, hqdef]; push_cast; ring
  have hsq := dist_circlePoint_sq (2 * Real.pi * l₁ / ((3 * N : ℕ) : ℝ))
    (2 * Real.pi * l₂ / ((3 * N : ℕ) : ℝ))
  have harg : 2 * Real.pi * l₁ / ((3 * N : ℕ) : ℝ) - 2 * Real.pi * l₂ / ((3 * N : ℕ) : ℝ)
      = 2 * Real.pi * q / 3 := by
    push_cast
    have : 2 * Real.pi * l₁ / (3 * N) - 2 * Real.pi * l₂ / (3 * N)
        = 2 * Real.pi * ((l₁ : ℝ) - l₂) / (3 * N) := by ring
    rw [this, hdiff]; field_simp
  rw [harg, cos_two_pi_third q hq] at hsq
  have hd0 : 0 ≤ dist (gridPt (3 * N) l₁) (gridPt (3 * N) l₂) := dist_nonneg
  have h3 : dist (gridPt (3 * N) l₁) (gridPt (3 * N) l₂) ^ 2 = 3 := by
    unfold gridPt; rw [hsq]; norm_num
  rw [← h3, Real.sqrt_sq hd0]

end MobilityMatters.Survey.EvacuationDisk.WirelessLower
