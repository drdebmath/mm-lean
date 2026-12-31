module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Shared: cancelling the common offset and orientation factor `y + sign e * ·`

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): on `ZMod n`, `y + sign e * a = y + sign e * b ↔ a = b` | `sign_add_mul_cancel` | PROVED |

Reusable algebraic helper for the `FiveFourEsmo*` files of `RingRRUC`. The per-file private
copies `ebto_cancel`, `efam_cancel`, `eftf_cancel` and `efto_cancel` (stated for `ZMod 5`) are
kept as thin applications of `sign_add_mul_cancel`, preserving their names and statements.
No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Cancelling the common offset `y` and the unit `sign e` in `ZMod n`. -/
theorem sign_add_mul_cancel {n : ℕ} (y : ZMod n) (e : Bool) (a b : ZMod n) :
    y + sign e * a = y + sign e * b ↔ a = b := by
  cases e <;> simp [sign]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel
