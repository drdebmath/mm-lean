module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform circle formation: the cosine sum over equally spaced angles

Shared lemma (cleanup #5053): the cosines of `m ≥ 2` equally spaced angles `β + 2πj/m` sum to `0`.
It replaces the identical proofs of `eqc_cos_sum` (AsyncPreRegularCoverEqui),
`p4s_cos_sum` (AsyncPreRegularCoverPeriodicFourSED) and `p3s_cos_sum`
(AsyncPreRegularCoverPeriodicThreeSED), which are now thin applications.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Flocchini2017Uniform] §5.2 | `ucf_cos_sum` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- The cosines of `m ≥ 2` equally spaced angles `β + 2πj/m`, `j < m`, sum to `0`
(telescoping with `2 sin(π/m)`). -/
theorem ucf_cos_sum (β : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Real.cos (β + 2 * Real.pi * j / m) = 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / m) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hm0]; nlinarith
  set f : ℕ → ℝ := fun j => Real.sin (β + 2 * Real.pi * j / m - Real.pi / m)
  have hterm : ∀ j : ℕ, 2 * Real.sin (Real.pi / m) * Real.cos (β + 2 * Real.pi * j / m) =
      f (j + 1) - f j := by
    intro j
    simp only [f]
    have e : β + 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / m - Real.pi / m =
        (β + 2 * Real.pi * j / m) + Real.pi / m := by push_cast; field_simp; ring
    rw [e, Real.sin_add, Real.sin_sub]
    ring
  have htot : 2 * Real.sin (Real.pi / m) *
      ∑ j ∈ Finset.range m, Real.cos (β + 2 * Real.pi * j / m) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_range_sub]
    simp only [f]
    have e : β + 2 * Real.pi * (m : ℝ) / m - Real.pi / m = (β - Real.pi / m) + 2 * Real.pi := by
      field_simp; ring
    rw [e, Real.sin_add_two_pi]
    simp
  have h2 : 2 * Real.sin (Real.pi / m) ≠ 0 := by positivity
  exact (mul_eq_zero.1 htot).resolve_left h2

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
