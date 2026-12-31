module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdTb1Side
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdOffCases
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): shared `ld_ne_tgt`

| source | Lean name | status |
|---|---|---|
| helper: a non-end's target is its position before the first ready time (shared by `PhaseCertLookS1Lead.ld_ne_tgt` and `PhaseCertLookS1OffSecond.os_ne_tgt`) | `ld_ne_tgt` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **A robot other than the ends keeps its target at its position** before the first ready time:
idle or moving to its start by `G`; holding a snapshot, its pending *Compute* stays (no two pivots
by `g_no_two`, no entering branch: `vDest` needs an empty view above and on its line, branch 4 is
refuted by `Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_ne_tgt (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Fat.Bhagat2024Fat.Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hG : ∀ s ≤ t, G inst r Y a b s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (j : Fin k) (hja : j ≠ a) (hjb : j ≠ b) :
    tgt r t j = r.posAt t j := by
  have hNE := (hG t le_rfl j).1 hja hjb
  rcases hphj : (r.state t).phase j with _ | ⟨adv', cf'⟩ | y
  · unfold tgt
    rw [hphj]
  · obtain ⟨m, hmt, hevm, hidm, -, hcfm, hcolm, -⟩ :=
      snap_prefix r (fun _ => True) t j adv' cf' (fun _ _ => trivial) hphj
    obtain ⟨-, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm t j adv' cf' hphj
    subst hcfm
    have htg' : tgt r t j = (gRule σ' (r.posAt m j) (colAt r m j) (viewAt r m j)).2 := htg
    have hpm : r.posAt m j = inst.start j := g_unmoved (hG m hmt.le) j hja hjb
    have hpt : r.posAt t j = r.posAt m j := hNE.2.1.trans hpm.symm
    have hcm : colAt r m j = cOff ∨ colAt r m j = cMid := by rw [← hcolm]; exact hNE.1
    have hnt := g_no_two (hG m hmt.le) hS.1 (hn m hmt.le) j σ'
    have h2 : ¬ (TwoPiv ((viewAt r m j).image (fun x => (flipX σ' x.1, x.2))) ∧
        (flipX σ' (r.posAt m j)) 1 <
          pY ((viewAt r m j).image (fun x => (flipX σ' x.1, x.2)))) :=
      fun h => hnt h.1
    have key : (bRule (flipX σ' (r.posAt m j)) (colAt r m j)
        ((viewAt r m j).image (fun x => (flipX σ' x.1, x.2)))).2 = flipX σ' (r.posAt m j) := by
      by_cases hout : (bRule (flipX σ' (r.posAt m j)) (colAt r m j)
          ((viewAt r m j).image (fun x => (flipX σ' x.1, x.2)))).1 ∈ candFam ∪ pivFam
      · have hcl : colAt r m j ∉ candFam ∪ pivFam := by
          rcases hcm with h | h <;> rw [h] <;> decide
        have hin : (gRule σ' (r.posAt m j) (colAt r m j) (viewAt r m j)).1 ∈ candFam ∪ pivFam := by
          rw [gRule_eq]
          exact hout
        obtain ⟨hoff, -⟩ := EntryRule.entry_rule σ' hσ' _ _ _ hcl hin
        rw [hoff] at hin
        rw [hoff]
        rcases ld_off_cases _ _ h2 with h | ⟨hab, hl⟩ | h4
        · exact h
        · exfalso
          rw [EntryRule.er_above hσ', Finset.image_eq_empty] at hab
          rw [EntryRule.er_line hσ', Finset.image_eq_empty] at hl
          have hsep := sep_of_inv r m (hcert m hmt.le).1
          by_cases hup : ∃ w, r.posAt m j 1 < r.posAt m w 1
          · obtain ⟨w, hw⟩ := hup
            obtain ⟨f, hfj, hf1, -, hsees⟩ := LowerSeen.lower_seen (r.posAt m) hsep j w hw
            have hmem := view_oth r m j f hfj hsees (hsep f j hfj)
            have hab' : (r.posAt m f, colAt r m f) ∈ aboveS (r.posAt m j) (viewAt r m j) :=
              Finset.mem_filter.2 ⟨hmem, hf1⟩
            rw [hab] at hab'
            exact Finset.notMem_empty _ hab'
          · push Not at hup
            have hGm := hG m hmt.le
            have hYa : inst.start a 1 = Y := hS.2.2.1
            have hYb : inst.start b 1 = Y := hS.2.2.2.1
            have hjle : inst.start j 1 ≤ Y := hS.1 j
            have hlowY : ∀ w, r.posAt m w 1 ≤ Y := by
              intro w
              have := hup w
              rw [hpm] at this
              linarith
            have hjY : inst.start j 1 = Y := by
              refine le_antisymm hjle ?_
              have h1 := (ld_end ((hGm a).2 (Or.inl rfl)) hYa).1
              have h2 := hup a
              rw [hpm] at h2
              linarith
            have hall : ∀ w, r.posAt m w = inst.start w := by
              intro w
              by_cases hwa : w = a
              · rw [hwa]
                exact (ld_end ((hGm a).2 (Or.inl rfl)) hYa).2 (hlowY a)
              · by_cases hwb : w = b
                · rw [hwb]
                  exact (ld_end ((hGm b).2 (Or.inr rfl)) hYb).2 (hlowY b)
                · exact g_unmoved hGm w hwa hwb
            have hlt := (ld_exta hinj hS).2 j hjY hja
            obtain ⟨z, hz, -⟩ := ld_tb1_side inst r m j Y hall hS.1 hsep hjY (-1) (Or.inr rfl)
              a hYa (by linarith)
            rw [hl] at hz
            exact Finset.notMem_empty _ hz
        · exfalso
          exact Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4.pre_b4 k inst hk hinj hfat r d hadm Y a b hS m
            (fun s hs => hcert s (hs.trans hmt.le)) j hja hjb hevm hidm hoff σ' hσ' hin
            (fun s hs => hG s (hs.trans hmt.le)) (fun s hs => hn s (hs.trans hmt.le))
            (EntryRule.er_branch4 hσ' _ _ h4)
      · exact (select_quiet _ _ _ hcm h2 hout).1
    rw [htg', hpt, gRule_eq]
    show flipX σ' (bRule (flipX σ' (r.posAt m j)) (colAt r m j)
      ((viewAt r m j).image (fun x => (flipX σ' x.1, x.2)))).2 = r.posAt m j
    rw [key, Bridge.fb_flip_flip hσ']
  · have h1 : tgt r t j = y := by
      unfold tgt
      rw [hphj]
    rw [h1, hNE.2.2.2 y hphj, hNE.2.1]

end MobilityMatters.Survey.MutualVisibility.Shared
