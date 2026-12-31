module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdTb1Side
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpSight

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryTopB1 (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: case S1 before the first ready time, an inner `off` robot of the topmost start line never sees branch 1 of MarkEntry.
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

If some robot is strictly above Y the robot sees a robot above it (aboveS nonempty; separation from `sep_prefix`); otherwise by `g_hpos` every robot is at its start, l is strictly between the ends a, b (S1Config, injective starts), and its nearest start line-mate on each side is seen (adjacent robots of a line, as PivotsS1UpSight.up_sight), so l is not a corner.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `pre_top_b1` | PROVED (hub task #3802) |

Helper `tb1_side`: with every robot at its start, the nearest start line-mate of `l` on a side
is seen (`PivotsS1UpSight.up_sight`). Above-case: `SeesAbove.sees_above`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The nearest start line-mate on a side is seen (shared: `Shared.ld_tb1_side`). -/
theorem tb1_side {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (l : Fin k) (Y : ℝ) (hc : ∀ j, r.posAt m j = inst.start j)
    (hlow : ∀ j, inst.start j 1 ≤ Y)
    (hsep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hlY : inst.start l 1 = Y) (e : ℝ) (he : e = 1 ∨ e = -1) (w : Fin k)
    (hwY : inst.start w 1 = Y) (hw : 0 < e * (inst.start w 0 - inst.start l 0)) :
    ∃ x ∈ lineS (r.posAt m l) (viewAt r m l), 0 < e * (x.1 0 - r.posAt m l 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_tb1_side inst r m l Y hc hlow hsep hlY e he w hwY hw

/-- Case S1 before the first ready time, an inner `off` robot of the topmost start line never sees branch 1 of MarkEntry. -/
theorem pre_top_b1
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
    (htop : inst.start l 1 = Y) :
    ¬ (aboveS (r.posAt m l) (viewAt r m l) = ∅ ∧
      (∀ x ∈ viewAt r m l, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧
      IsCorner (r.posAt m l) (viewAt r m l)) := by
  rintro ⟨habove, -, hcorner⟩
  have hsep := sep_prefix r _ m hP m le_rfl
  have hGm := hG m le_rfl
  have hlpos : r.posAt m l = inst.start l := g_unmoved hGm l hla hlb
  by_cases hup : ∃ e, Y < r.posAt m e 1
  · obtain ⟨e0, he0⟩ := hup
    obtain ⟨e, hel, hlt, hse⟩ := SeesAbove.sees_above (r.posAt m) hsep l
      ⟨e0, by rw [hlpos, htop]; exact he0⟩
    have hmem := PhaseCertificate.view_oth r m l e hel hse (hsep e l hel)
    have hab : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
      unfold aboveS
      exact Finset.mem_filter.2 ⟨hmem, hlt⟩
    rw [habove] at hab
    exact absurd hab (Finset.notMem_empty _)
  · push Not at hup
    have hc : ∀ j, r.posAt m j = inst.start j := fun j =>
      (g_hpos hGm j).resolve_right (not_lt.2 (hup j))
    obtain ⟨hlow, hab, hYa, hYb, hext⟩ := hS
    obtain ⟨hal, hlb'⟩ := hext l htop
    have hal' : inst.start a 0 < inst.start l 0 := by
      refine lt_of_le_of_ne hal fun h => hla (hinj ?_).symm
      exact PhaseCertificate.point_ext h (by rw [hYa, htop])
    have hlb'' : inst.start l 0 < inst.start b 0 := by
      refine lt_of_le_of_ne hlb' fun h => hlb (hinj ?_)
      exact PhaseCertificate.point_ext h (by rw [hYb, htop])
    obtain ⟨x, hx, hx0⟩ := tb1_side inst r m l Y hc hlow hsep htop (-1) (Or.inr rfl) a hYa
      (by linarith)
    obtain ⟨y, hy, hy0⟩ := tb1_side inst r m l Y hc hlow hsep htop 1 (Or.inl rfl) b hYb
      (by linarith)
    exact hcorner ⟨⟨x, hx, by linarith⟩, ⟨y, hy, by linarith⟩⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB1
