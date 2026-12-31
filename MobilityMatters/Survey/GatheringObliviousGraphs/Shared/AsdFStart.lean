module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared start fact of the 5-ring tower adversaries

The tower robot on `0` of the 5-ring tower start (occupied nodes `0, 1, 3`) moves backward under the
frame `true`, to node `4`. One proof serves the four case files `asd_f_start`, `sd_f_start`,
`si_f_start`, `sf_f_start` (hub task 4867, cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_start5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, `0 ≠ 1`, `0 ≠ 3`, and a backward step from `0` under frame `true`
lands on `4`. -/
theorem gog_f_start5 : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
