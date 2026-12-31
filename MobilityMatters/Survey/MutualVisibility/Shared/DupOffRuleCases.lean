module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Shared facts (fat robots, [Bhagat2024Fat]): rule branches of an `off`/`mid` robot, staying *Look*

Status: PROVED.  Two reusable lemmas replacing identical copies (`PhaseCertOffShared.off_rule_cases`,
`PhaseCertOffShared.sep_stay`, `PhaseCertS2LookPre.lp_off_rule_cases`, `PhaseCertS2LookPre.lp_sep_stay`).
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| engine reading: the rule of an `off`/`mid` robot by branch | `off_rule_cases` | PROVED |
| engine reading: a staying idle *Look* keeps the reservation separation | `sep_stay` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **The rule of an `off`/`mid` robot, by branch** (rule level, in the flipped frame): it stays,
or it takes one of the four moves of `offRule`. -/
theorem off_rule_cases (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).2 = p ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧ aboveS p O = ∅ ∧
        (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧ lineS p O = ∅ ∧
        (bRule p col O).2 = vDest p O) ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧
        ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)) ∧
        ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
          (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)) ∧
        ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
          (∀ x ∈ O, x.2 ∉ candFam) ∧
          (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) ∧
        (bRule p col O).2 = !₂[p 0, aboveY p O]) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ BothPivot O ∧ DodgeSel p O ∧
        (bRule p col O).2 = upDest' p O (sgn (p 0 - cx O)) 3) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ ¬ BothPivot O ∧ AlignSel p O ∧
        (bRule p col O).2 = upDest p O (alignSide p O) 3) := by
  have hb : bRule p col O = offRule p col O := by
    unfold bRule
    rw [ite_eq_left hcol]
  rw [hb]
  unfold offRule
  by_cases h1 : TwoPiv O ∧ p 1 < pY O
  · rw [ite_eq_left h1]
    unfold interRule
    by_cases h2 : p 1 = secY O
    · rw [ite_eq_right (not_not.2 h2)]
      by_cases h3 : BothPivot O
      · rw [ite_eq_left h3]
        by_cases h4 : DodgeSel p O
        · right; right; right; left
          rw [ite_eq_left h4]
          exact ⟨h1, h2, h3, h4, rfl⟩
        · left
          rw [ite_eq_right h4]
      · rw [ite_eq_right h3]
        by_cases h4 : AlignSel p O ∧ FreeS O (alignSide p O)
        · right; right; right; right
          rw [ite_eq_left h4]
          exact ⟨h1, h2, h3, h4.1, by split_ifs <;> rfl⟩
        · left
          rw [ite_eq_right h4]
    · left
      rw [ite_eq_left h2]
  · rw [ite_eq_right h1]
    unfold selectRule
    by_cases h2 : col = cOff
    · rw [ite_eq_right (not_not.2 h2)]
      by_cases h3 : aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
      · rw [ite_eq_left h3]
        by_cases h4 : lineS p O = ∅
        · right; left
          rw [ite_eq_left h4]
          exact ⟨h1, h2, h3.1, h3.2, h4, rfl⟩
        · left
          rw [ite_eq_right h4]
      · rw [ite_eq_right h3]
        by_cases h4 : (aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
            (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)
        · left
          rw [ite_eq_left h4]
        · rw [ite_eq_right h4]
          by_cases h5 : (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧
              (pivs O).card = 1 ∧ (∀ x ∈ O, x.2 ∉ candFam) ∧
              (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)
          · right; right; left
            rw [ite_eq_left h5]
            exact ⟨h1, h2, h3, h4, h5, rfl⟩
          · left
            rw [ite_eq_right h5]
    · left
      rw [ite_eq_left h2]

/-- **A staying *Look***: if the new target of the looking robot is its position, its new
reservation is its position, separated from the others as before. -/
theorem sep_stay {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i j : Fin k) (hj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle))
    (hpos : r.posAt (t + 1) i = r.posAt t i) (htgt : tgt r (t + 1) i = r.posAt t i)
    (h : SepAt r t i j) : SepAt r (t + 1) i j := by
  obtain ⟨hsj, hbj⟩ := si_res_step r t j hj
  have hsi : res r (t + 1) i ⊆ res r t i := by
    intro x hx
    have hx' : x ∈ segment ℝ (r.posAt (t + 1) i) (tgt r (t + 1) i) := hx
    rw [hpos, htgt, segment_same, Set.mem_singleton_iff] at hx'
    subst hx'
    exact left_mem_segment ℝ _ _
  intro x hx q hq
  obtain ⟨h1, h2⟩ := h x (hsi hx) q (hsj hq)
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨hx1, hq1⟩ | h2
  · subst hx1 hq1
    exact Or.inl ⟨hpos.symm, (hbj hq).symm⟩
  · exact Or.inr h2

end MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases
