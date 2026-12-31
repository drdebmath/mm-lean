module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# The clockwise successor is a least-angle point

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (Flocchini2017Uniform): clockwise successor `cwNext` | `ucf_next_spec` | PROVED |

Shared proof of the helpers `fc_next_spec`, `su_next_spec` and `wat_next_spec` (their old names are
thin applications). No co-radiality hypothesis is needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `S \ {y}` is nonempty, `cwNext S y` is a point of it with least clockwise angle from `y`. -/
theorem ucf_next_spec {S : Finset P} {y : P} (h : (S.erase y).Nonempty) :
    cwNext S y ∈ S.erase y ∧ ∀ z ∈ S.erase y, cw (center S) y (cwNext S y) ≤ cw (center S) y z := by
  unfold cwNext; rw [dite_eq_left h]
  exact Classical.choose_spec (Finset.exists_min_image (S.erase y) (cw (center S) y) h)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
