module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end `a` of two nodes at distance two under frame `false`

On the ring of five nodes, the indicator of the two occupied nodes `a` and `a + 2`,
seen from the end node `a` under frame `false`, is the view `{0, 3}`. One proof
serves the three case files `asd_f_Daf`, `sd_f_Daf` and `si_f_Daf` (hub task 6549,
cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Daf5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a` under frame `false`, the two occupied nodes
`a` and `a + 2` give the view `{0, 3}`. -/
theorem gog_f_Daf5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
