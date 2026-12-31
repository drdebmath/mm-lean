module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared four-node fact of the 5-ring tower adversaries

On the ring of five nodes, the four consecutive nodes `3, 4, 0, 1` are exactly the nodes
`0, 1, 3, 4`. One proof serves the four case files `asd_f_four3`, `sd_f_four3`, `si_f_four3`,
`sf_f_four3` (hub task 5047, cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_four3` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

/-- On the ring of five nodes, `3, 3+1, 3+2, 3+3` are the nodes `0, 1, 3, 4`. -/
theorem gog_f_four3 : ∀ m, m = 5 → ∀ x : ZMod m,
    (x = 3 ∨ x = 3 + 1 ∨ x = 3 + 2 ∨ x = 3 + 3) ↔ (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
