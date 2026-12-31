module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Views of two adjacent occupied nodes, shared by `ThreeConsecutiveConverge` and `ThreeConsecutiveInAway`

Hub task 6758.  The proofs `cv_vT_x`, `cv_vT_x1` (Converge) and `ia_vT_x`, `ia_vT_x1` (InAway) were
identical up to the names of the views `cv_T`/`ia_T`, which are the same functions.  They are proved
once here with the views written out; the old names stay as one-line applications.  No survey claim.

| source | Lean name | status |
|---|---|---|
| helper (no survey claim) | `Shared.vT_x`, `Shared.vT_x1` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

/-- If the occupied nodes of `c` are exactly `x` and `x + 1`, a robot at `x` with orientation `u` sees the view `T` (offsets `0, 1`) when `u = true` and `T'` (offsets `0, -1`) when `u = false`. -/
theorem vT_x {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c x u = cond u (fun z : ZMod n => if z = 0 ∨ z = 1 then 1 else 0)
      (fun z : ZMod n => if z = 0 ∨ z = -1 then 1 else 0) := by
  cases u
  · exact view_eq_ite_of_iff c x false (fun z => z = 0 ∨ z = -1) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h)
        | (left; linear_combination -h)
        | (right; linear_combination -h))
  · exact view_eq_ite_of_iff c x true (fun z => z = 0 ∨ z = 1) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h))

/-- If the occupied nodes of `c` are exactly `x` and `x + 1`, a robot at `x + 1` with orientation `!u` sees the same view as a robot at `x` with orientation `u`. -/
theorem vT_x1 {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c (x + 1) (!u) = cond u (fun z : ZMod n => if z = 0 ∨ z = 1 then 1 else 0)
      (fun z : ZMod n => if z = 0 ∨ z = -1 then 1 else 0) := by
  cases u
  · exact view_eq_ite_of_iff c (x + 1) true (fun z => z = 0 ∨ z = -1) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h))
  · exact view_eq_ite_of_iff c (x + 1) false (fun z => z = 0 ∨ z = 1) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h)
        | (left; linear_combination -h)
        | (right; linear_combination -h))

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
