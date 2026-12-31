module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: two regular polygons sharing a vertex coincide

Used by the uniqueness of point-target correspondences (Remark 4.1.13, [Flocchini2017Uniform]
pp. 25–26). It replaces the identical private copies `au_poly_subset`/`au_poly_eq` of
`AsyncCircleTargetAsymUnique` and `symUnique_poly_subset`/`symUnique_poly_eq` of
`AsyncCircleTargetSymUnique`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 25, shared vertex ⇒ same polygon | `ucf_poly_subset`, `ucf_poly_eq` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Given `hn : 0 < n`, if a point `x` lies in both regular `n`-gon vertex sets defined by `polyVertex` with centre `c`, radius `ρ`, and phases `φ₁` and `φ₂` (`h₁` and `h₂`), then `(Finset.range n).image (polyVertex c ρ φ₁ n) ⊆ (Finset.range n).image (polyVertex c ρ φ₂ n)`. -/
theorem ucf_poly_subset {c : P} {ρ φ₁ φ₂ : ℝ} {n : ℕ} (hn : 0 < n) {x : P}
    (h₁ : x ∈ (Finset.range n).image (polyVertex c ρ φ₁ n))
    (h₂ : x ∈ (Finset.range n).image (polyVertex c ρ φ₂ n)) :
    (Finset.range n).image (polyVertex c ρ φ₁ n) ⊆
      (Finset.range n).image (polyVertex c ρ φ₂ n) := by
  obtain ⟨i, -, hxi⟩ := Finset.mem_image.1 h₁
  obtain ⟨j, -, hxj⟩ := Finset.mem_image.1 h₂
  intro y hy
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_image]
  by_cases hρ : ρ = 0
  · exact ⟨0, Finset.mem_range.2 hn, by simp [polyVertex, hρ]⟩
  have e := hxi.trans hxj.symm
  have e0 := congrArg (fun p : P => p.ofLp 0) e
  have e1 := congrArg (fun p : P => p.ofLp 1) e
  simp [polyVertex, hρ] at e0 e1
  set a := φ₁ + 2 * Real.pi * (i : ℝ) / n
  set b := φ₂ + 2 * Real.pi * (j : ℝ) / n
  have hA : (a : Real.Angle) = b := by
    rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 e0 with h | h
    · exact h
    · rcases Real.Angle.sin_eq_iff_coe_eq_or_add_eq_pi.1 e1 with h' | h'
      · exact h'
      · exfalso
        rw [h, neg_add_cancel] at h'
        exact Real.Angle.pi_ne_zero h'.symm
  obtain ⟨K, hK⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  set t : ℤ := (k : ℤ) + j - i
  have hm0 : 0 ≤ t % n := Int.emod_nonneg _ hn'.ne'
  have hm1 : t % n < n := Int.emod_lt_of_pos _ hn'
  refine ⟨(t % n).toNat, Finset.mem_range.2 (by omega), ?_⟩
  have hmR : (((t % n).toNat : ℕ) : ℝ) = ((t % n : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have htR : ((t : ℤ) : ℝ) = ((t % n : ℤ) : ℝ) + (n : ℝ) * ((t / n : ℤ) : ℝ) := by
    have h := Int.mul_ediv_add_emod t n
    have h' : (((n : ℤ) * (t / n) + t % n : ℤ) : ℝ) = ((t : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have htdef : ((t : ℤ) : ℝ) = (k : ℝ) + j - i := by simp [t]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hang : φ₁ + 2 * Real.pi * (k : ℝ) / n =
      (φ₂ + 2 * Real.pi * (((t % n).toNat : ℕ) : ℝ) / n) +
        ((t / n + K : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hmR]
    have hK' : a - b = 2 * Real.pi * K := hK
    simp only [a, b] at hK'
    have e2 : ((t % n : ℤ) : ℝ) = (k : ℝ) + j - i - n * ((t / n : ℤ) : ℝ) := by
      rw [← htdef, htR]
      ring
    rw [e2]
    have e3 : 2 * Real.pi * ((k : ℝ) + j - i - n * ((t / n : ℤ) : ℝ)) / n =
        2 * Real.pi * (k : ℝ) / n + 2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n -
          2 * Real.pi * ((t / n : ℤ) : ℝ) := by
      field_simp
    rw [e3]
    push_cast
    linarith
  unfold polyVertex
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Given `hn : 0 < n`, if a point `x` lies in both regular `n`-gon vertex sets defined by `polyVertex` with centre `c`, radius `ρ`, and phases `φ₁` and `φ₂` (`h₁` and `h₂`), then `(Finset.range n).image (polyVertex c ρ φ₁ n) = (Finset.range n).image (polyVertex c ρ φ₂ n)`. -/
theorem ucf_poly_eq {c : P} {ρ φ₁ φ₂ : ℝ} {n : ℕ} (hn : 0 < n) {x : P}
    (h₁ : x ∈ (Finset.range n).image (polyVertex c ρ φ₁ n))
    (h₂ : x ∈ (Finset.range n).image (polyVertex c ρ φ₂ n)) :
    (Finset.range n).image (polyVertex c ρ φ₁ n) = (Finset.range n).image (polyVertex c ρ φ₂ n) :=
  Finset.Subset.antisymm (ucf_poly_subset hn h₁ h₂) (ucf_poly_subset hn h₂ h₁)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
