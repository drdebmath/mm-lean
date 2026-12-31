module

public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# The least bound is at most every bound

Shared helper of the mutual-visibility rows `crash_one_axis` (#6467), `fat` (#3394) and
`lights_async_one_axis` (#1729), factored out by the cleanup task 6552: the three files proved the
identical statement (`leastBound_le'`, `fa_leastBound_le`, `as_leastBound_le`), now thin
applications of `MobilityMatters.Survey.MutualVisibility.Shared.leastBound_le_of`.

| source | Lean name | status |
|---|---|---|
| time measure `Compose.leastBound` of the plane models | `leastBound_le_of` | PROVED (helper, no survey claim) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Assemble.Plane

/-- The least bound is at most every bound: if `B m` holds then `Compose.leastBound B ≤ m`. -/
theorem leastBound_le_of {B : ℕ → Prop} {m : ℕ} (h : B m) : Compose.leastBound B ≤ m := by
  classical
  unfold Compose.leastBound
  rw [dite_eq_left ⟨m, h⟩]
  exact Nat.find_min' _ h

end MobilityMatters.Survey.MutualVisibility.Shared
