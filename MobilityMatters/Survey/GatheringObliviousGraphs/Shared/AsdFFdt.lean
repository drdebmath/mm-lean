module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the far end under frame `true`

On the ring of five nodes, the indicator of four consecutive nodes `a, a+1, a+2, a+3`, seen from
the end node `a + 3` under frame `true`, is the view `{0, 2, 3, 4}`. One proof serves the four
case files `asd_f_Fdt`, `sd_f_Fdt`, `si_f_Fdt`, `sf_f_Fdt` (hub task 5017, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Fdt5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 3` under frame `true`, four consecutive occupied nodes
`a, …, a + 3` give the view `{0, 2, 3, 4}`. -/
theorem gog_f_Fdt5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 3 + sign true * z = a ∨ a + 3 + sign true * z = a + 1 ∨
      a + 3 + sign true * z = a + 2 ∨ a + 3 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
