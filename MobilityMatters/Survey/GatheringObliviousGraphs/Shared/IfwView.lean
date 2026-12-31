module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Shared: the view from `y + d` when the occupied offsets from `y` are those of `R`

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): `view .none (y + off ·) (y + d) o` is the indicator of `R (d + sign o * z)` | `view_offsets_eq_ite` | PROVED |

Reusable helper (hub task 5110) replacing the identical private proofs `ifw_view`
(`RingRRUC/FiveFourEitoFrIFwd.lean`) and `ws_view` (`RingRRUC/FiveFourEitoFrWStay.lean`), which
are kept as thin applications with their names and statements (there for `ZMod 5`; here for every
`ZMod n`). No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwView

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The view from `y + d` when the occupied offsets (from `y`) are those of `R`. -/
theorem view_offsets_eq_ite {n k : ℕ} (y : ZMod n) (off : Fin k → ZMod n) (R : ZMod n → Prop)
    [DecidablePred R] (hocc : ∀ e, (∃ l, off l = e) ↔ R e) (d : ZMod n) (o : Bool) :
    view .none (fun l => y + off l) (y + d) o = fun z => if R (d + sign o * z) then 1 else 0 := by
  refine RingRRUC.view_eq_ite_of_iff _ _ _ (fun z => R (d + sign o * z)) (fun z => ?_)
  rw [← hocc]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hl' : y + off l = y + (d + sign o * z) := by rw [← add_assoc]; exact hl
    exact add_left_cancel hl'
  · rintro ⟨l, hl⟩
    exact ⟨l, show y + off l = y + d + sign o * z by rw [hl, add_assoc]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwView
