module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared finite fact of the 5-ring tower adversaries: view of the inner node under frame `true`

On the ring of five nodes, the indicator of four consecutive nodes `a, a+1, a+2, a+3`, seen from
the inner node `a + 1` under frame `true`, is the view `{0, 1, 2, 4}`. One proof serves the four
case files `asd_f_F1t`, `sd_f_F1t`, `si_f_F1t`, `sf_f_F1t` (hub task 4925, cleanup only; no survey
claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_F1t5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from `a + 1` under frame `true`, four consecutive occupied nodes
`a, …, a + 3` give the view `{0, 1, 2, 4}`. -/
theorem gog_f_F1t5 : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2 ∨ a + 1 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
