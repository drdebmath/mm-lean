module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end `a + 2` of three consecutive nodes under frame `true`

On the ring of five nodes, the indicator of three consecutive nodes `a, a+1, a+2`, seen from
the end node `a + 2` under frame `true`, is the view `{0, 3, 4}`. One proof serves the four
case files `asd_f_Tbt`, `sd_f_Tbt`, `si_f_Tbt`, `sf_f_Tbt` (hub task 5010, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Tbt5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 2` under frame `true`, three consecutive occupied nodes
`a, a + 1, a + 2` give the view `{0, 3, 4}`. -/
theorem gog_f_Tbt5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
