module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Shared parameter choice of the `NbrIds` counterexamples (collaborative exploration)

One copy of the arithmetic lemma used by `LargeGlobal/NbrIdsCounterexample.lean` and
`LargeLocal/NbrIdsCounterexample.lean` (deduplication task 5060).

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 3.4 counterexample (GA-nbr-ids), parameters | `exists_counterexample_parameters` | PROVED (arithmetic only) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

/-- The large-team threshold holds with `m = t²` and `k = 96t³`, while `m²`
eventually exceeds the total number of moves in `12C + C` rounds. -/
theorem exists_counterexample_parameters (C N₀ : ℕ) :
    ∃ m k : ℕ, 2 ≤ m ∧ 1 ≤ k ∧ N₀ ≤ 2 * (2 * m) ∧ 2 * (2 * m) ≤ k ∧
      (12 : ℝ) * ((2 * (2 * m) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ∧
      (C * 12 + C) * k < m * m := by
  let A := (C * 12 + C) * 96
  let t := A + N₀ + 2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hN : N₀ ≤ t := by dsimp [t]; omega
  have hA : A < t := by dsimp [t]; omega
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ t ^ 2 := by
    calc
      t = t * 1 := (Nat.mul_one _).symm
      _ ≤ t * t := Nat.mul_le_mul_left _ ht1
      _ = t ^ 2 := (pow_two _).symm
  have ht3 : t ^ 2 ≤ t ^ 3 := by
    calc
      t ^ 2 = t ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ t ^ 2 * t := Nat.mul_le_mul_left _ ht1
      _ = t ^ 3 := rfl
  have hn : 2 * (2 * t ^ 2) ≤ 96 * t ^ 3 := by omega
  refine ⟨t ^ 2, 96 * t ^ 3, by omega, by omega, by omega, hn, ?_, ?_⟩
  · apply le_of_eq
    push_cast
    rw [show 2 * (2 * (t : ℝ) ^ 2) = (2 * (t : ℝ)) ^ 2 by ring,
      ← Real.rpow_natCast_mul (show 0 ≤ 2 * (t : ℝ) by positivity) 2 (3 / 2),
      show ((2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat]
    ring
  · calc
      (C * 12 + C) * (96 * t ^ 3) = A * t ^ 3 := by unfold A; ring
      _ < t * t ^ 3 := Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = t ^ 2 * t ^ 2 := by ring

end MobilityMatters.Survey.CollaborativeExploration.Shared
