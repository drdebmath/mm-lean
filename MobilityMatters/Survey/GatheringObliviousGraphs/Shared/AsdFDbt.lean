module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end `a + 2` of two nodes at distance two under frame `true`

On the ring of five nodes, the indicator of the two occupied nodes `a` and `a + 2`,
seen from the end node `a + 2` under frame `true`, is the view `{0, 3}`. One proof
serves the three case files `asd_f_Dbt`, `sd_f_Dbt` and `si_f_Dbt` (hub task 5256,
cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Dbt5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 2` under frame `true`, the two occupied nodes
`a` and `a + 2` give the view `{0, 3}`. -/
theorem gog_f_Dbt5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
