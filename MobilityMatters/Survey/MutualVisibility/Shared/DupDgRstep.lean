module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Shared facts (fat robots, [Bhagat2024Fat]): one step of one robot, two pivots on a line

Status: PROVED.  Replaces two identical copies each of `dg_rstep`/`al_rstep` and `dg_pair`/`al_pair`
(`PhaseCertArrDodge`, `PhaseCertArrLook`); the old names stay as thin applications.  New helper,
no survey claim.

| source | Lean name | status |
|---|---|---|
| (run level) one step of one robot: unchanged, *Look*, *Compute*, progress or arrival | `dup_rstep` | PROVED |
| (view level) two pivots on one line give `pY`, `cx`, `rad` | `dup_pair` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- One step of one robot: unchanged, *Look*, *Compute*, progress or arrival. -/
theorem dup_rstep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    (r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = (r.state s).phase l) ∨
    (r.ev s = .look l ∧ (r.state s).phase l = .idle ∧ r.posAt (s + 1) l = r.posAt s l ∧
        colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .looked (r.adv s) (r.state s).seen) ∨
    (r.ev s = .compute l ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase l = .looked a cf ∧
        r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          colAt r (s + 1) l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
          (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) ∨
    (∃ (y : P) (q : P), r.ev s = .progress l q ∧ (r.state s).phase l = .moving y ∧
        r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .moving y) ∨
    (∃ y : P, r.ev s = .arrive l ∧ (r.state s).phase l = .moving y ∧ r.posAt (s + 1) l = y ∧
        colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = .idle) := by
  have hcol : colAt r (s + 1) l ≠ colAt r s l → r.ev s = .compute l := fun hne =>
    (EntryLook.el_col (r.state s) (r.adv s) (r.ev s) l hne).1
  rcases si_cases (r.state s) (r.adv s) (r.ev s) l (r.state (s + 1)) rfl with
    ⟨hc1, hp1⟩ | ⟨he, hph0, hc1, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ |
      ⟨y, q, he, hph0, hon, hc1, hp1⟩ | ⟨y, he, hph0, hc1, hp1⟩
  · left
    refine ⟨?_, ?_, hp1⟩
    · show ((r.state (s + 1)).conf l).1.1 = ((r.state s).conf l).1.1
      rw [hc1]
    · show ((r.state (s + 1)).conf l).1.2 = ((r.state s).conf l).1.2
      rw [hc1]
  · right; left
    refine ⟨he, hph0, ?_, ?_, hp1⟩
    · show ((r.state (s + 1)).conf l).1.1 = ((r.state s).conf l).1.1
      rw [hc1]
    · show ((r.state (s + 1)).conf l).1.2 = ((r.state s).conf l).1.2
      rw [hc1]
  · right; right; left
    obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm s l a cf he hph0
    have hcl : (cf l).2 = colAt r s l := congrArg Prod.snd (si_looked r s l a cf hph0).2
    exact ⟨he, a, cf, hph0, hc1, hcf, hcl, σ, hσ, hcn, hpn⟩
  · right; right; right; left
    have hcc : colAt r (s + 1) l = colAt r s l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    have hq : r.posAt (s + 1) l = q := hc1
    exact ⟨y, q, he, hph0, by rw [hq]; exact hon, hcc, hp1⟩
  · right; right; right; right
    have hcc : colAt r (s + 1) l = colAt r s l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    exact ⟨y, he, hph0, hc1, hcc, hp1⟩

/-- Two pivots on one line. -/
theorem dup_pair (O : Finset (P × Col)) (A B : P × Col) (hAB : pivs O = {A, B})
    (hY : A.1 1 = B.1 1) :
    pY O = A.1 1 ∧ cx O = (A.1 0 + B.1 0) / 2 ∧ rad O = |A.1 0 - B.1 0| / 2 := by
  have hn : (pivs O).Nonempty := by rw [hAB]; simp
  have hsup : ∀ f : P × Col → ℝ, (pivs O).sup' hn f = max (f A) (f B) := by
    intro f
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x hx => by
        rw [hAB] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.mp hx]; exact le_max_right _ _
    · exact max_le (Finset.le_sup' f (by rw [hAB]; simp)) (Finset.le_sup' f (by rw [hAB]; simp))
  have hinf : ∀ f : P × Col → ℝ, (pivs O).inf' hn f = min (f A) (f B) := by
    intro f
    apply le_antisymm
    · exact le_min (Finset.inf'_le f (by rw [hAB]; simp)) (Finset.inf'_le f (by rw [hAB]; simp))
    · exact Finset.le_inf' _ _ fun x hx => by
        rw [hAB] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact min_le_left _ _
        · rw [Finset.mem_singleton.mp hx]; exact min_le_right _ _
  have h3 : pxMin O = min (A.1 0) (B.1 0) := by unfold pxMin; rw [dite_eq_left hn, hinf]
  have h4 : pxMax O = max (A.1 0) (B.1 0) := by unfold pxMax; rw [dite_eq_left hn, hsup]
  refine ⟨?_, ?_, ?_⟩
  · unfold pY; rw [dite_eq_left hn, hsup]; simp [hY]
  · unfold cx; rw [h3, h4, min_add_max]
  · unfold rad; rw [h3, h4, max_sub_min_eq_abs, abs_sub_comm]
end MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep
