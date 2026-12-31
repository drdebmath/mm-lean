module

public import MobilityMatters.Survey.EvacuationPairLower

@[expose] public section

/-!
# The wireless line lower bound at an arbitrary positive radius

For any positive number of robots and any `d > 0`, successful evacuation in
both actual instances `+d` and `-d` by time `T * d` forces `3 ≤ T`.
Equivalently, a common absolute deadline `B` forces `3 * d ≤ B`.

As in `Lower.lean`, let `a` be the infimum of the nonnegative exit-hit times
in the two instances. Every such time is at least `d`. Under `T < 3`, use
`ε = d * (3 - T) / 4` and the common pre-discovery position at `t = a - ε`.
An actual hit at `u < a + ε`, together with that robot's evacuation in the
opposite instance at some `v ≤ T * d`, gives
`2 * d ≤ (u - t) + (v - t)`, hence `3 * d < T * d + 3 * ε`, a contradiction.

This is a radius-uniform argument, with no unit-radius boundary assumption,
no infimum-attainment argument, and no additional exit-free trajectory.
The shared infimum proof now lives in `EvacuationPairLower.lean`. This module
specializes that single argument to the line and preserves its source API;
unit-radius and source obligation wrappers are not separate adversary proofs.
-/

namespace MobilityMatters.Survey.EvacuationLine.WirelessLower

open MobilityMatters.Search
open MobilityMatters.Specs

/-- Evacuating both opposite exits at any positive radius requires ratio at
least three, using only the physical constraints. -/
theorem pair_ratio_ge_three {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {T d : ℝ} (hd : 0 < d)
    (hphys : EqualSpeedPhysical γ 0)
    (hplus : GoalAll γ T d d) (hminus : GoalAll γ T d (-d)) :
    3 ≤ T := by
  exact PairLower.line_pair_ratio_ge_three hk hd hphys hplus hminus

/-- With the same absolute deadline `B` in both instances, evacuation requires
`3 * d ≤ B`. Here `GoalAll γ 1 B e` means arrival by time `B`. -/
theorem pair_budget_ge_three {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {B d : ℝ} (hd : 0 < d)
    (hphys : EqualSpeedPhysical γ 0)
    (hplus : GoalAll γ 1 B d) (hminus : GoalAll γ 1 B (-d)) :
    3 * d ≤ B := by
  have hdne : d ≠ 0 := ne_of_gt hd
  have hbudget : (B / d) * d = B := by
    field_simp [hdne]
  have hp : GoalAll γ (B / d) d d := by
    simpa only [GoalAll, hbudget, one_mul] using hplus
  have hm : GoalAll γ (B / d) d (-d) := by
    simpa only [GoalAll, hbudget, one_mul] using hminus
  have hratio : 3 ≤ B / d := pair_ratio_ge_three hk hd hphys hp hm
  have h := mul_le_mul_of_nonneg_right hratio (le_of_lt hd)
  rw [hbudget] at h
  exact h

/-- A uniform solver of every legal exit has real competitive ratio at least
three. Radius two also avoids the strict `|x| > 1` boundary in the 2021 source. -/
theorem physical_line_ratio_ge_three {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {T : ℝ}
    (hphys : EqualSpeedPhysical γ 0)
    (hsol : ∀ w : LineInstance, GoalAll γ T |w.val| w.val) :
    3 ≤ T := by
  have hp : GoalAll γ T 2 2 := by
    simpa using hsol ⟨2, by norm_num [LineExit]⟩
  have hm : GoalAll γ T 2 (-2) := by
    simpa using hsol ⟨-2, by norm_num [LineExit]⟩
  exact pair_ratio_ge_three hk (by norm_num) hphys hp hm

/-- Any radius beyond an arbitrary threshold gives an actual opposite-exit
counterexample to a claimed ratio below three. This is not restricted to unit
exits, and does not require formalizing a limsup of evacuation times. -/
theorem arbitrarily_far_counterexample {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {T : ℝ}
    (hphys : EqualSpeedPhysical γ 0) (hT : T < 3) (R : ℝ) :
    ∃ x : ℝ, R < |x| ∧ 1 < |x| ∧ ¬ GoalAll γ T |x| x := by
  classical
  let d := max R 1 + 1
  have hd : 0 < d := by dsimp [d]; have := le_max_right R 1; linarith
  have hR : R < d := by dsimp [d]; have := le_max_left R 1; linarith
  have hone : 1 < d := by dsimp [d]; have := le_max_right R 1; linarith
  by_cases hp : GoalAll γ T d d
  · refine ⟨-d, ?_, ?_, ?_⟩
    · simpa [abs_neg, abs_of_pos hd] using hR
    · simpa [abs_neg, abs_of_pos hd] using hone
    · intro hm
      have hm' : GoalAll γ T d (-d) := by simpa [abs_neg, abs_of_pos hd] using hm
      have hbound := pair_ratio_ge_three hk hd hphys hp hm'
      linarith
  · refine ⟨d, ?_, ?_, ?_⟩
    · simpa [abs_of_pos hd] using hR
    · simpa [abs_of_pos hd] using hone
    · simpa [abs_of_pos hd] using hp

/-- Even an eventual uniform guarantee with an arbitrary additive constant
cannot have multiplicative factor below three. This is a deadline formulation,
not a definition or computation of a limsup of realized evacuation times. -/
theorem eventual_additive_factor_ge_three {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {T C R : ℝ}
    (hphys : EqualSpeedPhysical γ 0)
    (hbudget : ∀ d : ℝ, R < d → 1 < d →
      GoalAll γ 1 (T * d + C) d ∧ GoalAll γ 1 (T * d + C) (-d)) :
    3 ≤ T := by
  by_contra h
  have hgap : 0 < 3 - T := by linarith
  obtain ⟨d, hd⟩ := exists_gt (max (max R 1) (C / (3 - T)))
  have hR : R < d := lt_of_le_of_lt (le_trans (le_max_left R 1) (le_max_left _ _)) hd
  have hone : 1 < d := lt_of_le_of_lt (le_trans (le_max_right R 1) (le_max_left _ _)) hd
  have hquot : C / (3 - T) < d := lt_of_le_of_lt (le_max_right _ _) hd
  have hC : C < d * (3 - T) := (div_lt_iff₀ hgap).mp hquot
  obtain ⟨hp, hm⟩ := hbudget d hR hone
  have hb := pair_budget_ge_three hk (by linarith : 0 < d) hphys hp hm
  nlinarith

end MobilityMatters.Survey.EvacuationLine.WirelessLower
