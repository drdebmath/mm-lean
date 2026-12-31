module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end `a` of two nodes at distance two under frame `true`

On the ring of five nodes, the indicator of the two occupied nodes `a` and `a + 2`,
seen from the end node `a` under frame `true`, is the view `{0, 2}`. One proof
serves the three case files `asd_f_Dat`, `sd_f_Dat` and `si_f_Dat` (hub task 6658,
cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Dat5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a` under frame `true`, the two occupied nodes
`a` and `a + 2` give the view `{0, 2}`. -/
theorem gog_f_Dat5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
