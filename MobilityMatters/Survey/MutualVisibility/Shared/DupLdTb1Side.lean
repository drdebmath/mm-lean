module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpSight

@[expose] public section

/-!
# Mutual visibility, fat robots: the side line-mate helper of case S1

Shared by `PhaseCertNoEntryTopB1` (`tb1_side`), `PhaseCertLookS1Lead` (`ld_tb1_side`) and
`PhaseCertLookS1OffSecond` (`os_tb1_side`), which each had a copy of the proof.

| Lean name | status |
|---|---|
| `ld_tb1_side` (with every robot at its start, the nearest start line-mate on a side is seen) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- A line-mate on side `e` of `l` (case S1, every robot at its start): the nearest start
line-mate of `l` on that side is seen (`PivotsS1UpSight.up_sight`), so `l`'s view has a robot of
its line on side `e`. -/
theorem ld_tb1_side {k : ℕ} (inst : PlaneInstance k) (r : Fat.Bhagat2024Fat.Stmts.Run bhagatProg k inst) (m : ℕ)
    (l : Fin k) (Y : ℝ) (hc : ∀ j, r.posAt m j = inst.start j)
    (hlow : ∀ j, inst.start j 1 ≤ Y)
    (hsep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hlY : inst.start l 1 = Y) (e : ℝ) (he : e = 1 ∨ e = -1) (w : Fin k)
    (hwY : inst.start w 1 = Y) (hw : 0 < e * (inst.start w 0 - inst.start l 0)) :
    ∃ x ∈ lineS (r.posAt m l) (viewAt r m l), 0 < e * (x.1 0 - r.posAt m l 0) := by
  classical
  set S := Finset.univ.filter
    (fun j : Fin k => inst.start j 1 = Y ∧ 0 < e * (inst.start j 0 - inst.start l 0)) with hS
  have hwS : w ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwY, hw⟩
  obtain ⟨n, hnS, hmin⟩ := Finset.exists_min_image S
    (fun j => e * (inst.start j 0 - inst.start l 0)) ⟨w, hwS⟩
  obtain ⟨-, hnY, hn⟩ := Finset.mem_filter.1 hnS
  have hln : l ≠ n := by
    rintro rfl
    simp at hn
  have hlc : r.posAt m l 1 = Y := by rw [hc]; exact hlY
  have hnc : r.posAt m n 1 = Y := by rw [hc]; exact hnY
  have hsees : SeesFatBoundary (r.posAt m) l n := by
    refine Fat.Bhagat2024Fat.PivotsS1UpSight.up_sight (r.posAt m) hsep l n hln Y hlc hnc ?_ ?_
    · intro j hjl hjn hjY hb
      rw [hc, hc, hc] at hb
      rw [hc] at hjY
      have hjS : j ∈ S := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hjY, ?_⟩
        rcases he with rfl | rfl
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hb
          linarith [hb.1]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hb
          linarith [hb.2]
      have := hmin j hjS
      rcases he with rfl | rfl
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hb
        linarith [hb.2]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hb
        linarith [hb.1]
    · intro j _ _
      left; rw [hc]; exact hlow j
  have hmem := view_oth r m l n hln.symm hsees (hsep n l hln.symm)
  refine ⟨(r.posAt m n, colAt r m n), ?_, ?_⟩
  · unfold lineS
    exact Finset.mem_filter.2 ⟨hmem, by simp only; rw [hnc, hlc]⟩
  · simp only; rw [hc, hc]; exact hn

end MobilityMatters.Survey.MutualVisibility.Shared
