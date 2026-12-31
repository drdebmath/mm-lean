module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots: helpers of the S1 `off` rule and ends

Shared helpers of `Fat/Bhagat2024Fat/PhaseCertLookS1Lead` (`ld_*`) and
`PhaseCertLookS1OffSecond` (`os_*`), which each had a copy of the proofs.

| Lean name | status |
|---|---|
| `ld_off_cases` (rule of an `off` robot without two seen pivots) | PROVED |
| `ld_end` (S1 clause about an end) | PROVED |
| `ld_exta`, `ld_extb` (ends of the topmost start line) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The rule of an `off` robot without two seen pivots: it stays, or it moves by `vDest` (empty
view above and on its line), or the fourth branch holds. -/
theorem ld_off_cases (p : P) (O : Finset (P × Col)) (h2 : ¬ (TwoPiv O ∧ p 1 < pY O)) :
    (bRule p cOff O).2 = p ∨ (aboveS p O = ∅ ∧ lineS p O = ∅) ∨
    ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) := by
  have hcol : cOff = cOff ∨ cOff = cMid := Or.inl rfl
  unfold bRule
  rw [ite_eq_left hcol]
  unfold offRule
  rw [ite_eq_right h2]
  unfold selectRule
  rw [ite_eq_right (not_not.2 rfl)]
  by_cases h1 : aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
  · rw [ite_eq_left h1]
    by_cases hl : lineS p O = ∅
    · exact Or.inr (Or.inl ⟨h1.1, hl⟩)
    · rw [ite_eq_right hl]
      exact Or.inl rfl
  · rw [ite_eq_right h1]
    by_cases h3 : (aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
        (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)
    · rw [ite_eq_left h3]
      exact Or.inl rfl
    · rw [ite_eq_right h3]
      by_cases h4 : (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧
          (pivs O).card = 1 ∧ (∀ x ∈ O, x.2 ∉ candFam) ∧
          (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)
      · exact Or.inr (Or.inr h4)
      · rw [ite_eq_right h4]
        exact Or.inl rfl

/-- What the S1 clause says about an end `e`: not below `Y`, and at its start when not above. -/
theorem ld_end {k : ℕ} {inst : PlaneInstance k} {r : Fat.Bhagat2024Fat.Stmts.Run bhagatProg k inst} {Y : ℝ}
    {s : ℕ} {e : Fin k} (h : EN inst r Y s e) (hY : inst.start e 1 = Y) :
    Y ≤ r.posAt s e 1 ∧ (r.posAt s e 1 ≤ Y → r.posAt s e = inst.start e) := by
  rcases h with ⟨-, hpe, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, -⟩
  · exact ⟨by rw [hpe, hY], fun _ => hpe⟩
  · exact ⟨h1, h2⟩
  · exact ⟨by linarith, fun h => absurd h (by linarith)⟩

/-- The left end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_exta {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y (-1) a := by
  obtain ⟨-, -, hYa, -, hext⟩ := hS
  exact ⟨hYa, fun l hl hla => by
    have h1 := (hext l hl).1
    have hne : inst.start l 0 ≠ inst.start a 0 :=
      fun he => hla (hinj (point_ext he (hl.trans hYa.symm)))
    have := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith⟩

/-- The right end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_extb {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y 1 b := by
  obtain ⟨-, -, -, hYb, hext⟩ := hS
  exact ⟨hYb, fun l hl hlb => by
    have h1 := (hext l hl).2
    have hne : inst.start l 0 ≠ inst.start b 0 :=
      fun he => hlb (hinj (point_ext he (hl.trans hYb.symm)))
    have := lt_of_le_of_ne h1 hne
    linarith⟩

end MobilityMatters.Survey.MutualVisibility.Shared
