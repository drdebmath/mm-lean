module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.DupSpRuleFix

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): shared lemmas of the pivot step, colours and fixing

Used by both `ArrangedStepPiv` (`sp_*`) and `PhaseCertArrPiv` (`ap_*`; it must not import
`ArrangedStepPiv`).  Builds on `DupSpRuleFix`.

| source | Lean name | status |
|---|---|---|
| (global coordinates) pivot-like colours keep the robot at `p` | `grule_fix` | PROVED |
| (rule level) no seen pivot above keeps a pivot colour | `rule_col` | PROVED |
| (global coordinates) the same | `grule_col` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupSpGruleFix

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The rules of `pivot`, `free`, `pivot moving` and `expanded` keep the robot at `p` (global). -/
theorem grule_fix {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded) :
    (gRule σ p col O).2 = p := by
  unfold gRule
  dsimp only
  rw [DupSpRuleFix.rule_fix _ _ _ hc]
  exact Bridge.fb_flip_flip hσ p

/-- With no seen pivot above the own point, the rule of a pivot colour outputs a pivot colour. -/
theorem rule_col (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : (bRule p col O).1 ∈ pivFam := by
  have key : ∀ c : Col, c ∈ pivFam → c = cPivot ∨ c = cPrefree ∨ c = cFree ∨
      c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by decide
  have hc' := key col hc
  have hn := DupSpRuleFix.no_hmove p O hO
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | (unfold pivotRule
       rw [ite_eq_right hn]
       split_ifs <;> first | decide | (dsimp only; decide))
    | (unfold prefreeRule; split_ifs <;> first | decide | (dsimp only; decide))
    | (unfold freeRule; split_ifs <;> first | decide | (dsimp only; decide))
    | (unfold expRule; split_ifs <;> first | decide | (dsimp only; decide))
    | (unfold expandedRule; split_ifs <;> first | decide | (dsimp only; decide))

/-- The same in global coordinates. -/
theorem grule_col (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : (gRule σ p col O).1 ∈ pivFam := by
  unfold gRule
  dsimp only
  refine rule_col _ _ _ hc ?_
  intro x hx hxc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  have fy (v : P) : flipX σ v 1 = v 1 := rfl
  show flipX σ z.1 1 ≤ flipX σ p 1
  rw [fy, fy]
  exact hO z hz hxc

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupSpGruleFix
