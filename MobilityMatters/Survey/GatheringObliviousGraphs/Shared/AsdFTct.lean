module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the centre of three consecutive nodes under frame `true`

On the ring of five nodes, the indicator of three consecutive nodes `a, a+1, a+2`, seen from
the centre node `a + 1` under frame `true`, is the view `{0, 1, 4}`. One proof serves the four
case files `asd_f_Tct`, `sd_f_Tct`, `si_f_Tct`, `sf_f_Tct` (hub task 4951, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Tct5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 1` under frame `true`, three consecutive occupied nodes
`a, a + 1, a + 2` give the view `{0, 1, 4}`. -/
theorem gog_f_Tct5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
