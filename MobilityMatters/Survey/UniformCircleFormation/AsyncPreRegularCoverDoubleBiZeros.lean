module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges

@[expose] public section

/-!
# Uniform circle formation in ASYNC: zeros of a nontrivial edge-normal equation

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (the polygon phase is
fixed by two still points with different relative angles). Subtask of #1349.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20, finitely many phases | `dbf_zeros_finite` | PROVED |

Proof: `ψ ↦ ⟪u, N_ψ(A)⟫ - ⟪v, N_ψ(B)⟫` equals `X cos ψ + Y sin ψ` (`dbf_lin`); it is not
identically zero, so `(X, Y) ≠ 0`. Two zeros `ψ₁, ψ` then satisfy `sin (ψ - ψ₁) = 0`, so in
`[0, 2π)` every zero lies in `{ψ₁ - π, ψ₁, ψ₁ + π}` (`dbf_trig_finite`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The inner product with the unit vector at angle `θ`, in coordinates. -/
theorem dbf_inner (u : P) (θ : ℝ) :
    inner ℝ u (!₂[Real.cos θ, Real.sin θ] : P) =
      u.ofLp 0 * Real.cos θ + u.ofLp 1 * Real.sin θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

/-- The difference of the two edge-normal inner products is a linear trigonometric form. -/
theorem dbf_lin (u v : P) (n A B : ℕ) :
    ∃ X Y : ℝ, ∀ ψ : ℝ,
      inner ℝ u (polyEdgesNormal ψ n A) - inner ℝ v (polyEdgesNormal ψ n B) =
        X * Real.cos ψ + Y * Real.sin ψ := by
  refine ⟨u.ofLp 0 * Real.cos (Real.pi * (2 * A + 1) / n) +
      u.ofLp 1 * Real.sin (Real.pi * (2 * A + 1) / n) -
      (v.ofLp 0 * Real.cos (Real.pi * (2 * B + 1) / n) +
        v.ofLp 1 * Real.sin (Real.pi * (2 * B + 1) / n)),
    u.ofLp 1 * Real.cos (Real.pi * (2 * A + 1) / n) -
      u.ofLp 0 * Real.sin (Real.pi * (2 * A + 1) / n) -
      (v.ofLp 1 * Real.cos (Real.pi * (2 * B + 1) / n) -
        v.ofLp 0 * Real.sin (Real.pi * (2 * B + 1) / n)), fun ψ => ?_⟩
  rw [polyEdgesNormal, polyEdgesNormal, dbf_inner, dbf_inner]
  simp only [Real.cos_add, Real.sin_add]
  ring

/-- A nontrivial form `X cos ψ + Y sin ψ` has finitely many zeros in `[0, 2π)`. -/
theorem dbf_trig_finite (X Y : ℝ) (hXY : X ≠ 0 ∨ Y ≠ 0) :
    {ψ : ℝ | ψ ∈ Set.Ico 0 (2 * Real.pi) ∧ X * Real.cos ψ + Y * Real.sin ψ = 0}.Finite := by
  by_cases hne : ∃ ψ₁, ψ₁ ∈ Set.Ico 0 (2 * Real.pi) ∧ X * Real.cos ψ₁ + Y * Real.sin ψ₁ = 0
  · obtain ⟨ψ₁, h1I, h1⟩ := hne
    apply Set.Finite.subset
      (((Set.finite_singleton (ψ₁ + Real.pi)).insert ψ₁).insert (ψ₁ - Real.pi))
    intro ψ hψ
    rw [Set.mem_ofPred_eq] at hψ
    obtain ⟨hI, h2⟩ := hψ
    have hD : Real.sin (ψ - ψ₁) = 0 := by
      rw [Real.sin_sub]
      by_contra hD
      have hX : X * (Real.sin ψ * Real.cos ψ₁ - Real.cos ψ * Real.sin ψ₁) = 0 := by
        linear_combination Real.sin ψ * h1 - Real.sin ψ₁ * h2
      have hY : Y * (Real.sin ψ * Real.cos ψ₁ - Real.cos ψ * Real.sin ψ₁) = 0 := by
        linear_combination Real.cos ψ₁ * h2 - Real.cos ψ * h1
      rcases hXY with hX0 | hY0
      · exact hD ((mul_eq_zero.1 hX).resolve_left hX0)
      · exact hD ((mul_eq_zero.1 hY).resolve_left hY0)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hD
    obtain ⟨hI0, hI1⟩ := hI
    obtain ⟨h1I0, h1I1⟩ := h1I
    have hpi := Real.pi_pos
    have hk1 : (k : ℝ) < 2 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk2 : (-2 : ℝ) < k := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk1' : k < 2 := by exact_mod_cast hk1
    have hk2' : -2 < k := by exact_mod_cast hk2
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcases with rfl | rfl | rfl
    · left
      push_cast at hk
      linarith
    · right; left
      push_cast at hk
      linarith
    · right; right
      push_cast at hk
      linarith
  · push Not at hne
    apply Set.Finite.subset Set.finite_empty
    intro ψ hψ
    rw [Set.mem_ofPred_eq] at hψ
    exact (hne ψ hψ.1 hψ.2).elim

/-- A not identically vanishing equation `⟪u, N_ψ(A)⟫ = ⟪v, N_ψ(B)⟫` has finitely many solutions
`ψ ∈ [0, 2π)`. -/
theorem dbf_zeros_finite (u v : P) (n A B : ℕ)
    (h : ∃ ψ0 : ℝ, inner ℝ u (polyEdgesNormal ψ0 n A) ≠ inner ℝ v (polyEdgesNormal ψ0 n B)) :
    {ψ : ℝ | ψ ∈ Set.Ico 0 (2 * Real.pi) ∧
      inner ℝ u (polyEdgesNormal ψ n A) = inner ℝ v (polyEdgesNormal ψ n B)}.Finite := by
  obtain ⟨X, Y, hf⟩ := dbf_lin u v n A B
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨ψ0, h0⟩ := h
    apply h0
    have he := hf ψ0
    rw [hc.1, hc.2, zero_mul, zero_mul, add_zero] at he
    exact sub_eq_zero.1 he
  apply (dbf_trig_finite X Y hXY).subset
  intro ψ hψ
  rw [Set.mem_ofPred_eq] at hψ ⊢
  obtain ⟨hI, he⟩ := hψ
  refine ⟨hI, ?_⟩
  rw [← hf ψ, he, sub_self]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
