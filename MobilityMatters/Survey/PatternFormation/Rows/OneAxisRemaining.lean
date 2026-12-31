module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Pond
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Pod

@[expose] public section

/-!
# Pattern formation with one common axis: the outstanding rows (hub task 929)

[Flocchini2008Arbitrary] §5, Result 2 (p.434): an odd number of oblivious anonymous robots
agreeing on the direction and orientation of one axis form any pattern (ASYNC, non-rigid).
The proof rests on the engine bridge `claim_of_forms` (`Bridge.lean`), on `pond_forms` for the
patterns not on one vertical line (Thm 5.1, `Pond.lean`) and on `pod_forms` for the vertical
patterns (Thm 5.2, `Pod.lean`).  This file joins the two rules by the case of the pattern
(`OneAxisRule.byCases`) and derives both rows.

The rows say that *some* algorithm without colours forms every pattern.  The algorithm here is not
the printed one: for non-vertical patterns it is **our own (repaired) program**, not Algorithm Pond
(Algorithms 3, 4; see `PondDesign.lean`); for vertical patterns it is a serialised Algorithm Pod
(one robot moves per batch; see `PodRule.lean`).

Scope: teams of odd size, as in the positive half of Result 2 (in the row, the agent bound
`team + 1` excludes the even teams).  The model re-chooses the frames, with North common, at every
activation; the paper's robots keep their frames, so the upper row is proved in a stronger model.

| Source | Lean | Status |
|---|---|---|
| [Flocchini2008Arbitrary] Thm 5.1 (p. 434) + Thm 5.2 (§5.3), Result 2 (p. 434, odd `n`), as the existence of an algorithm | `proof_Flocchini2008Arbitrary_one_axis_0` | PROVED (with our own rule on non-vertical patterns) |
| colours tight at 0 on the odd teams (survey row) | `proof_optimal_colours_one_axis` | PROVED; the lower half is only `0 ≤ c`, not a counting argument |
| the printed Algorithm Pond and Lemmas 5.1-5.10, pp. 425-434 | none | NOT STATED (not formalised) |
| Result 2, second sentence (an even number of robots cannot form every pattern) | none | NOT STATED here (not part of these rows) |

Import closure: 82 files, over the budget of 60, because `PondCert.lean` alone has 77 (it carries
the obligations of the non-vertical rule) and both rules are needed here.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open MobilityMatters.Plane MobilityMatters.Survey.Gathering

/-- The abstract rule depends on `R` only through `R.dest F`. -/
theorem OneAxisRule.out_congr {n : ℕ} {R R' : OneAxisRule} {F : Multiset P}
    (h : R.dest F = R'.dest F) : (R.out F : EventAbs.Snap n Unit → _) = R'.out F := by
  funext cf i b
  cases b <;> simp [OneAxisRule.out, OneAxisRule.globalDest, h]

theorem OneAxisRule.formsAt_congr {R R' : OneAxisRule} {F : Multiset P}
    (h : R.dest F = R'.dest F) (hR : R.FormsAt F) : R'.FormsAt F := by
  intro n start hc hi g tr bit ev hrun h0
  rw [← OneAxisRule.out_congr h] at hrun
  exact hR start hc hi g tr bit ev hrun h0

/-- The rule `R₁` on the patterns with `Q`, `R₂` on the others. -/
noncomputable def OneAxisRule.byCases (Q : Multiset P → Prop) (R₁ R₂ : OneAxisRule) :
    OneAxisRule where
  dest F := by classical exact if Q F then R₁.dest F else R₂.dest F
  equivariant F S p a s hs := by
    classical
    by_cases hQ : Q F
    · simp only [hQ, ite_true]; exact R₁.equivariant F S p a s hs
    · simp only [hQ, ite_false]; exact R₂.equivariant F S p a s hs

/-- One rule forms every odd pattern (Pod on vertical patterns, Pond on the others). -/
theorem exists_forms : ∃ R : OneAxisRule, R.Forms := by
  classical
  obtain ⟨R₁, h₁⟩ := pod_forms
  obtain ⟨R₂, h₂⟩ := pond_forms
  refine ⟨OneAxisRule.byCases VerticalPattern R₁ R₂, fun F hF hodd => ?_⟩
  by_cases hV : VerticalPattern F
  · exact OneAxisRule.formsAt_congr (by simp [OneAxisRule.byCases, hV]) (h₁ F hF hodd hV)
  · exact OneAxisRule.formsAt_congr (by simp [OneAxisRule.byCases, hV]) (h₂ F hF hodd hV)

/-- **Row 9** ([Flocchini2008Arbitrary] Result 2, odd `n`), at the variant's model. -/
theorem proof_Flocchini2008Arbitrary_one_axis_0 :
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_one_axis_0_at_model := by
  obtain ⟨R, hR⟩ := exists_forms
  exact claim_of_forms R hR

/-- **Row 10**: the colours are tight at 0 on the odd teams (the lower half is `0 ≤ c`). -/
theorem proof_optimal_colours_one_axis :
    Claims.pattern_formation.obligation_optimal_colours_one_axis_at_model := by
  refine ⟨proof_Flocchini2008Arbitrary_one_axis_0, ?_⟩
  intro alg C ⟨w, hw⟩ _
  exact ⟨w, hw, Nat.zero_le _⟩

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
