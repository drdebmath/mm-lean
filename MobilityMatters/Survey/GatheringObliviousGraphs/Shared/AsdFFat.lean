module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the end node under frame `true`

On the ring of five nodes, the indicator of four consecutive nodes `a, a+1, a+2, a+3`, seen from
the end node `a` under frame `true`, is the view `{0, 1, 2, 3}`. One proof serves the four
case files `asd_f_Fat`, `sd_f_Fat`, `si_f_Fat`, `sf_f_Fat` (hub task 5037, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_Fat5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a` under frame `true`, four consecutive occupied nodes
`a, …, a + 3` give the view `{0, 1, 2, 3}`. -/
theorem gog_f_Fat5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 1 ∨ a + sign true * z = a + 2 ∨
      a + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
