module

public import MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen

@[expose] public section

/-!
# Mutual visibility: the seen line gap bounds the distance to any line robot (shared)

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] §5 sight fact (f = 0): the seen line is nonempty and its gap is at most the distance to any robot of the line | `ol_gapL_common` | PROVED |

Shared by `OneLineStepNC.ol_gapL` and `VisibleGapL.vpa_gapL`, which were identical copies.
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen

/-- The seen line is nonempty and its gap is at most the distance to any robot of the line. -/
theorem ol_gapL_common {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k) (p : P) (hi : (cf i).1 = p)
    (hj1 : (cf j).1 1 = p 1) (hj0 : (cf j).1 0 ≠ p 0) :
    (lineL p (gview cf i)).Nonempty ∧ gapL p (gview cf i) ≤ |(cf j).1 0 - p 0| := by
  subst hi
  classical
  rcases lt_or_gt_of_ne hj0 with hx | hx
  · -- `j` is on the left: take the nearest robot of the line on the left
    have hne : (Finset.univ.filter (fun l : Fin k =>
        (cf l).1 1 = (cf i).1 1 ∧ (cf l).1 0 < (cf i).1 0)).Nonempty :=
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1, hx⟩⟩
    obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image _ (fun l => (cf l).1 0) hne
    obtain ⟨-, hm1, hm0⟩ := Finset.mem_filter.1 hmem
    have hmi : m ≠ i := by
      rintro rfl
      exact absurd hm0 (lt_irrefl _)
    have hsee : SeesOpaque (fun l => (cf l).1) i m := by
      intro l hli hlm hseg
      have h0 : (cf m).1 0 < (cf l).1 0 ∧ (cf l).1 0 < (cf i).1 0 :=
        openSegment_coord_lt hseg (i := (0 : Fin 2)) hm0
      have h1 : (cf l).1 1 = (cf i).1 1 :=
        openSegment_coord_eq hseg (i := (1 : Fin 2)) hm1.symm
      have hle : (cf l).1 0 ≤ (cf m).1 0 :=
        hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h0.2⟩)
      exact absurd hle (not_le.2 h0.1)
    have hjm : (cf j).1 0 ≤ (cf m).1 0 :=
      hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1, hx⟩)
    obtain ⟨hn, hg⟩ := ol_gapL_le_of_seen cf i m hmi hsee hm1 hm0.ne
    refine ⟨hn, hg.trans ?_⟩
    have e1 : |(cf m).1 0 - (cf i).1 0| = -((cf m).1 0 - (cf i).1 0) :=
      abs_of_neg (by linarith)
    have e2 : |(cf j).1 0 - (cf i).1 0| = -((cf j).1 0 - (cf i).1 0) :=
      abs_of_neg (by linarith)
    rw [e1, e2]
    linarith
  · -- `j` is on the right: take the nearest robot of the line on the right
    have hne : (Finset.univ.filter (fun l : Fin k =>
        (cf l).1 1 = (cf i).1 1 ∧ (cf i).1 0 < (cf l).1 0)).Nonempty :=
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1, hx⟩⟩
    obtain ⟨m, hmem, hmin⟩ := Finset.exists_min_image _ (fun l => (cf l).1 0) hne
    obtain ⟨-, hm1, hm0⟩ := Finset.mem_filter.1 hmem
    have hmi : m ≠ i := by
      rintro rfl
      exact absurd hm0 (lt_irrefl _)
    have hsee : SeesOpaque (fun l => (cf l).1) i m := by
      intro l hli hlm hseg
      have hsym : (cf l).1 ∈ openSegment ℝ (cf m).1 (cf i).1 := by
        rw [openSegment_symm]
        exact hseg
      have h0 : (cf i).1 0 < (cf l).1 0 ∧ (cf l).1 0 < (cf m).1 0 :=
        openSegment_coord_lt hsym (i := (0 : Fin 2)) hm0
      have h1 : (cf l).1 1 = (cf m).1 1 :=
        openSegment_coord_eq hsym (i := (1 : Fin 2)) hm1
      have hle : (cf m).1 0 ≤ (cf l).1 0 :=
        hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.trans hm1, h0.1⟩)
      exact absurd hle (not_le.2 h0.2)
    have hjm : (cf m).1 0 ≤ (cf j).1 0 :=
      hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1, hx⟩)
    obtain ⟨hn, hg⟩ := ol_gapL_le_of_seen cf i m hmi hsee hm1 hm0.ne'
    refine ⟨hn, hg.trans ?_⟩
    have e1 : |(cf m).1 0 - (cf i).1 0| = (cf m).1 0 - (cf i).1 0 :=
      abs_of_pos (by linarith)
    have e2 : |(cf j).1 0 - (cf i).1 0| = (cf j).1 0 - (cf i).1 0 :=
      abs_of_pos (by linarith)
    rw [e1, e2]
    linarith

end MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon
