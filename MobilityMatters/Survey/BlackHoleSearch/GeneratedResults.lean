module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedEmerging

@[expose] public section

/-!
# Black hole search: the solving halves of three result rows

Until 5 Nov 2026 the generator could not state the cost bounds of three result rows, and the
rows said only that two agents solve every instance; this file proved that.  Since 5 Nov the
generated statements carry the bounds: `2n log n + O(n)` moves for `async-ring`
([Dobrev2007Ring]) and the approximation ratios `9.3` and `3 3/8` for `sync-map`
([Czyzowicz2006Complexity], [Klasing2007Hardness]).  The rows are no longer discharged here;
the solving halves remain, as plain theorems:

* the two-agent ring protocol solves every admitted instance of `async-ring` (its cost is
  `O(n²)` moves, not the `2n log n + O(n)` of the paper's DIVIDE);
* the two-agent map protocol solves every admitted instance of `sync-map` (no ratio is
  proved; note that the model does not count computation, so a protocol that runs a
  time-optimal solver per instance would meet any ratio at least `1` -- the generated
  approximation statements are weaker than the papers' polynomial-time claims).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedResults

open MobilityMatters.Formalization MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models MobilityMatters.Survey.BlackHoleSearch.Generated

/-- `async-ring`: the two-agent ring protocol solves every admitted instance. -/
theorem result_async_ring :
    ∀ w, (model_async_ring).admits (ringAlgo : Algo axes_async_ring) w →
      (model_async_ring).Solves (ringAlgo : Algo axes_async_ring) w :=
  fun w _ => ringAlgo_solves w

/-- `sync-map`: the two-agent map protocol solves every admitted instance. -/
theorem result_sync_map_0 :
    ∀ w, (model_sync_map).admits (syncMapAlgo : Algo axes_sync_map) w →
      (model_sync_map).Solves (syncMapAlgo : Algo axes_sync_map) w :=
  fun w _ => syncMapAlgo_solves w

/-- `sync-map`: the two-agent map protocol solves every admitted instance. -/
theorem result_sync_map_1 :
    ∀ w, (model_sync_map).admits (syncMapAlgo : Algo axes_sync_map) w →
      (model_sync_map).Solves (syncMapAlgo : Algo axes_sync_map) w :=
  fun w _ => syncMapAlgo_solves w

#print axioms result_async_ring
#print axioms result_sync_map_0
#print axioms result_sync_map_1

end MobilityMatters.Survey.BlackHoleSearch.GeneratedResults
