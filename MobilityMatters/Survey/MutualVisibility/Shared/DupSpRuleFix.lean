module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): shared rule lemmas of the pivot step

Two rule-level lemmas used by both `ArrangedStepPiv` (`sp_*`) and `PhaseCertArrPiv` (`ap_*`; it must
not import `ArrangedStepPiv`, which imports it through `PhaseCertificate`): the rules of `pivot`, `free`, `pivot moving`, `expanded` keep the robot in
place, and no seen pivot above the own point excludes the `horizontal move` branch of `pivotRule`.

| source | Lean name | status |
|---|---|---|
| (rule level) pivot-like colours keep the robot at its point | `rule_fix` | PROVED |
| (rule level) no seen pivot above excludes `horizontal move` | `no_hmove` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupSpRuleFix

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The rules of `pivot`, `free`, `pivot moving` and `expanded` keep the robot at `p`. -/
theorem rule_fix (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded) :
    (bRule p col O).2 = p := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | rfl
    | (unfold pivotRule; split_ifs <;> rfl)
    | (unfold prefreeRule; split_ifs <;> rfl)
    | (unfold freeRule; split_ifs <;> rfl)
    | (unfold expandedRule; split_ifs <;> rfl)

/-- No seen pivot above the own point excludes the `horizontal move` branch of `pivotRule`. -/
theorem no_hmove (p : P) (O : Finset (P × Col))
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : ¬ ((pivs O).card = 2 ∧ p 1 < pY O) := by
  rintro ⟨hcard, hlt⟩
  have hne : (pivs O).Nonempty := by
    rw [← Finset.card_pos]; omega
  have hle : pY O ≤ p 1 := by
    unfold pY
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.sup'_le _ _ (fun x hx =>
      hO x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
  linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupSpRuleFix
