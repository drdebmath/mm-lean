module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Clockwise iterates stay in the set

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (Flocchini2017Uniform): clockwise sequence `cwSeq` | `ucf_cwNext_mem`, `ucf_seq_mem` | PROVED |

Shared proof of the helpers `fc_seq_mem`, `su_seq_mem` and `wat_seq_mem` (their old names are thin
applications). No co-radiality hypothesis is needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The clockwise successor of a point of `S` lies in `S`. -/
theorem ucf_cwNext_mem {S : Finset P} {y : P} (hy : y ∈ S) : cwNext S y ∈ S := by
  by_cases h : (S.erase y).Nonempty
  · unfold cwNext
    rw [dite_eq_left h]
    exact Finset.mem_of_mem_erase
      (Classical.choose_spec (Finset.exists_min_image (S.erase y) (cw (center S) y) h)).1
  · unfold cwNext
    rw [dite_eq_right h]
    exact hy

/-- Every point of the clockwise sequence from `x ∈ S` lies in `S`. -/
theorem ucf_seq_mem {S : Finset P} {x : P} (hx : x ∈ S) (i : ℕ) : cwSeq S x i ∈ S := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [cwSeq, Function.iterate_succ_apply']
    exact ucf_cwNext_mem ih

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
