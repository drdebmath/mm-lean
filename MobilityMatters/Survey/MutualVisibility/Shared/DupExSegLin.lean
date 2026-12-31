module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Shared facts (fat robots, [Bhagat2024Fat]): three helpers of the S1 `expansion` and `vertex` Looks

Status: PROVED.  One proof each replacing two identical copies
(`PhaseCertLookS1Exp.ex_seg_lin`/`PhaseCertLookS1Vertex.vx_seg_lin`, `ex_pivs_vals`/`vx_pivs_vals`,
`off_out`/`vx_off_out`).  New helpers, no survey claim.

| source | Lean name | status |
|---|---|---|
| plane geometry: an affine lower bound at both ends of a segment holds along it | `seg_lin` | PROVED |
| engine reading: `pxMin`, `pxMax`, `pY` of a view with two pivot entries | `pivs_vals` | PROVED |
| rule reading: outputs of an `off`/`mid` robot | `off_out` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- An affine lower bound at both ends of a segment holds along it. -/
theorem seg_lin {p q z : P} (hz : z ∈ segment ℝ p q) (α β c : ℝ)
    (hp : c ≤ α * p 0 + β * p 1) (hq : c ≤ α * q 0 + β * q 1) : c ≤ α * z 0 + β * z 1 := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := pc_segment_parameter p q z hz
  have e0 : (p + s • (q - p)) 0 = p 0 + s * (q 0 - p 0) := by simp
  have e1 : (p + s • (q - p)) 1 = p 1 + s * (q 1 - p 1) := by simp
  rw [e0, e1]
  nlinarith [mul_le_mul_of_nonneg_left hq hs0, mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hs1)]

/-- The values `pxMin`, `pxMax`, `pY` of a view with exactly two pivots. -/
theorem pivs_vals (O : Finset (P × Col)) (pa pb : P) (ca cb : Col)
    (h : pivs O = {(pa, ca), (pb, cb)}) :
    pxMin O = min (pa 0) (pb 0) ∧ pxMax O = max (pa 0) (pb 0) ∧ pY O = max (pa 1) (pb 1) := by
  have hne : (pivs O).Nonempty := by rw [h]; exact Finset.insert_nonempty _ _
  have hA : (pa, ca) ∈ pivs O := by rw [h]; simp
  have hB : (pb, cb) ∈ pivs O := by rw [h]; simp
  have hm : ∀ w ∈ pivs O, w = (pa, ca) ∨ w = (pb, cb) := by
    intro w hw
    rw [h] at hw
    simpa using hw
  refine ⟨?_, ?_, ?_⟩
  · unfold pxMin
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    apply le_antisymm
    · exact le_min (Finset.inf'_le (fun x : P × Col => x.1 0) hA)
        (Finset.inf'_le (fun x : P × Col => x.1 0) hB)
    · exact Finset.le_inf' _ _ (fun w hw => by
        rcases hm w hw with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _)
  · unfold pxMax
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun w hw => by
        rcases hm w hw with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _)
    · exact max_le (Finset.le_sup' (fun x : P × Col => x.1 0) hA)
        (Finset.le_sup' (fun x : P × Col => x.1 0) hB)
  · unfold pY
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun w hw => by
        rcases hm w hw with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _)
    · exact max_le (Finset.le_sup' (fun x : P × Col => x.1 1) hA)
        (Finset.le_sup' (fun x : P × Col => x.1 1) hB)

/-- The outputs of an `off`/`mid` robot. -/
theorem off_out (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).1 ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam := by
  rcases hcol with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold offRule interRule selectRule markCol
    split_ifs <;> first | decide | (dsimp only; decide)

end MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin
