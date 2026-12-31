module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPreLow
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPostB4

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntry (piece of #3721)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, in prefix form.  **To prove** `no_entry_s1 :
NoEntryObl (G inst r Y a b) r a b`: for every `t`, given `Inv` and the certificate
`PhaseQ (G inst r Y a b) r a b` at every `s ≤ t`, every idle *Look* at a time `m ≤ t` of a robot
`l ∉ {a, b}` not showing a colour of `candFam ∪ pivFam` leads, for either frame sign `σ = ±1`,
to a rule output (`gRule σ` on the *Look*-time view `viewAt r m l`) outside `candFam ∪ pivFam`.
This covers the *Look*s before the first ready time (where `G` holds at `m`: the #3408 S1 pieces
`top_marks`, `low_no_mark`, `no_branch4_s1`, made prefix-bounded with `g_unmoved`, `g_hpos`,
`g_hcm`) and the *Look*s after it (where `PostQ` gives `ArrInvW` at `m`: two pivots on `L_p`,
the clearance for `off` and `mid` from `DodgePart`, and visibility excluding an entering output).  Pre-ready *Look*s computed
after the ready time are included (the cut `readyW_cut` needs `NoEntryRule (T - 1)`).  Useful:
`EntryRule.entry_rule` (an entering output is branch 1, 2 or 4 of `selectRule` from `off`),
`g_no_two`, `select_quiet`, `sees_line`, `PivotsS1AlignSight.al_sight`.

Assembly (hub task #3796): `EntryRuleS1.entry_rule_s1` reduces an entering output to colour
`off` and a MarkEntry or Branch4 view; the phase of `PhaseQ` at `m` splits pre-ready (then `G`
on the whole prefix, since a `PostQ` time gives a ready time by `readyS1_of_readyW`) and
post-ready (`PostQ`); the start height of `l` (≤ Y by `S1Config`) splits below / on the
topmost line.  The six cases are the pieces #3801–#3806.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2 (case S1), §3.3–3.4 | `no_entry_s1` | PROVED here from the pieces #3801–#3806 (`pre_low`, `pre_top_b1`, `pre_top_b2`, `pre_b4`, `post_mark`, `post_b4`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntry

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate


/-- **P2**: non-entry outside the two ends of the topmost line, on the prefix (case S1). -/
theorem no_entry_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) :
    NoEntryObl (G inst r Y a b) r a b := by
  intro t hP m hm l hl hev hidle hcol σ hσ hin
  have hla : l ≠ a := fun h => hl (by simp [h])
  have hlb : l ≠ b := fun h => hl (by simp [h])
  obtain ⟨hoff, hME⟩ := EntryRuleS1.entry_rule_s1 σ hσ _ _ _ hcol hin
  rw [hoff] at hin
  have hPm : ∀ s ≤ m, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s :=
    fun s hs => hP s (hs.trans hm)
  rcases (hPm m le_rfl).2.2 with ⟨hGm, hnr⟩ | hpost
  · have hG : ∀ s ≤ m, G inst r Y a b s := by
      intro s hs
      rcases (hPm s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₀, -, ht₀, -, hW⟩
      · exact h
      · exact absurd (readyS1_of_readyW r x y t₀ (hW t₀ le_rfl ht₀).1) (hnr t₀ (ht₀.trans hs))
    rcases lt_or_eq_of_le (hS.1 l) with hlow | htop
    · rcases hME with hM | hB
      · exact PhaseCertNoEntryPreLow.pre_low k inst hk hinj hfat r d hadm Y a b hS m hPm l hla
          hlb hev hidle hoff σ hσ hin hG hnr hlow hM
      · exact PhaseCertNoEntryPreB4.pre_b4 k inst hk hinj hfat r d hadm Y a b hS m hPm l hla
          hlb hev hidle hoff σ hσ hin hG hnr hB
    · rcases hME with (hM | hM) | hB
      · exact PhaseCertNoEntryTopB1.pre_top_b1 k inst hk hinj hfat r d hadm Y a b hS m hPm l
          hla hlb hev hidle hoff σ hσ hin hG hnr htop hM
      · exact PhaseCertNoEntryTopB2.pre_top_b2 k inst hk hinj hfat r d hadm Y a b hS m hPm l
          hla hlb hev hidle hoff σ hσ hin hG hnr htop hM
      · exact PhaseCertNoEntryPreB4.pre_b4 k inst hk hinj hfat r d hadm Y a b hS m hPm l hla
          hlb hev hidle hoff σ hσ hin hG hnr hB
  · rcases hME with hM | hB
    · exact PhaseCertNoEntryPostMark.post_mark k inst hk hinj hfat r d hadm Y a b hS m hPm l hla
        hlb hev hidle hoff σ hσ hin hpost hM
    · exact PhaseCertNoEntryPostB4.post_b4 k inst hk hinj hfat r d hadm Y a b hS m hPm l hla
        hlb hev hidle hoff σ hσ hin hpost hB

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntry
