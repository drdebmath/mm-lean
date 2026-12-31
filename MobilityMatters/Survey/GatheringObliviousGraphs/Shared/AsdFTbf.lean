module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end `a + 2` of three consecutive nodes under frame `false`

On the ring of five nodes, the indicator of three consecutive nodes `a, a+1, a+2`, seen from
the end node `a + 2` under frame `false`, is the view `{0, 1, 2}`. One proof serves the four
case files `asd_f_Tbf`, `sd_f_Tbf`, `si_f_Tbf`, `sf_f_Tbf` (hub task 4978, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Tbf5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 2` under frame `false`, three consecutive occupied nodes
`a, a + 1, a + 2` give the view `{0, 1, 2}`. -/
theorem gog_f_Tbf5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
