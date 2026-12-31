module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryPreLow (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: case S1 before the first ready time, an `off` robot below the topmost start line never sees a corner-mark view (MarkEntry).
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

Branch 1 dies because an end (at height ≥ Y > l) is above and the robot sees some robot above it (sees_above style, separation from `sep_prefix`); branch 2 dies because a `cand`/`mid` robot is at its start (`g_hcm`) on the topmost line Y (`cand` only on the ends, `mid` on a non-end only if its start is not below Y: clause 3 of `NE`), so it is not a line-mate of l (l at its start, height < Y, `g_unmoved`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `pre_low` | PROVED (hub task #3801) |

Proof: branch 1 dies by `EntrantsS2SeesAbove.sees_above` (the end `a` is at height at least `Y`,
above `l`, so `l` sees some robot above it); branch 2 dies because a seen `cand`/`mid` robot is at
its start (`g_hcm`) at height at least `Y` (ends: on `Y`; others: clause 3 of `NE`), while `l` is
at its start below `Y` (`g_unmoved`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPreLow

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- Case S1 before the first ready time, an `off` robot below the topmost start line never sees a corner-mark view (MarkEntry). -/
theorem pre_low
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (m : ℕ)
    (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt m l) cOff (viewAt r m l)).1 ∈ candFam ∪ pivFam)
    (hG : ∀ s ≤ m, G inst r Y a b s) (hnr : ∀ s ≤ m, ¬ ReadyS1 r s)
    (hlow : inst.start l 1 < Y) :
    ¬ EntryRuleS1.MarkEntry (r.posAt m l) (viewAt r m l) := by
  classical
  have hsep := sep_prefix r _ m hP m le_rfl
  have hGm := hG m le_rfl
  have hl : r.posAt m l = inst.start l := g_unmoved hGm l hla hlb
  rintro (⟨habv, -, -⟩ | ⟨-, -, ⟨x, hx, hxc⟩, -⟩)
  · have haY : Y ≤ r.posAt m a 1 := by
      rcases (hGm a).2 (Or.inl rfl) with ⟨-, hp, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · rw [hp, hS.2.2.1]
      · exact h
      · linarith
    obtain ⟨e, he, hlt, hs⟩ := SeesAbove.sees_above (r.posAt m) hsep l
      ⟨a, by rw [hl]; linarith⟩
    have hmem := view_oth r m l e he hs (hsep e l he)
    have : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) :=
      Finset.mem_filter.2 ⟨hmem, hlt⟩
    rw [habv] at this
    exact Finset.notMem_empty _ this
  · obtain ⟨hxo, hxy⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, -, rfl⟩ := oth_view hxo
    simp only at hxy hxc
    have hj : r.posAt m j = inst.start j := g_hcm hGm j hxc
    have hjY : Y ≤ inst.start j 1 := by
      by_cases hab : j = a ∨ j = b
      · rcases hab with rfl | rfl
        · exact hS.2.2.1.ge
        · exact hS.2.2.2.1.ge
      · push Not at hab
        by_contra hlt
        have h3 := ((hGm j).1 hab.1 hab.2).2.2.1 (not_le.1 hlt)
        rcases hxc with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
    rw [hj, hl] at hxy
    linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPreLow
