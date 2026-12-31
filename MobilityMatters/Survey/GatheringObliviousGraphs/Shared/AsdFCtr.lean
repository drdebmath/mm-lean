module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared centre-move fact of the 5-ring tower adversaries

On the ring of five nodes, the centre `a + 1` of three consecutive nodes steps to `a + 2` (forward)
or `a` (backward) under the frame `true`, and the ends differ from the centre. One proof serves the
three case files `asd_f_ctr`, `sd_f_ctr`, `si_f_ctr` (hub task 5137, cleanup only; no survey claim).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (helper) | `gog_f_ctr5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the ring of five nodes, from the centre `a + 1` under frame `true`, a forward step lands on
`a + 2`, a backward step on `a`, and `a ≠ a + 1`, `a + 2 ≠ a + 1`. -/
theorem gog_f_ctr5 : ∀ m, m = 5 → ∀ a : ZMod m,
    a + 1 + sign true * (Move.delta Move.fwd : ZMod m) = a + 2 ∧
    a + 1 + sign true * (Move.delta Move.bwd : ZMod m) = a ∧ a ≠ a + 1 ∧ a + 2 ≠ a + 1 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
