module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec

@[expose] public section

/-!
# The clockwise successor stays in the set

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (Flocchini2017Uniform): clockwise successor `cwNext` | `ucf_next_mem` | PROVED |

Shared proof of the helpers `fc_next_mem`, `su_next_mem` and `wat_next_mem` (their old names
are thin applications). No co-radiality hypothesis is needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The clockwise successor of a point of `S` is again a point of `S`: it lies in `S \ {y}`
when that set is nonempty, and is `y` itself otherwise. -/
theorem ucf_next_mem {S : Finset P} {y : P} (hy : y ∈ S) : cwNext S y ∈ S := by
  by_cases h : (S.erase y).Nonempty
  · exact Finset.mem_of_mem_erase (ucf_next_spec h).1
  · unfold cwNext; rw [dite_eq_right h]; exact hy

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
