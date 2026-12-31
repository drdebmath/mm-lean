module

public import MobilityMatters.Survey.BroadcastAgents.HoleProgram

@[expose] public section

/-!
# Broadcast by agents on dynamic complete graphs: `n - 1` agents are optimal

The optimality row of the variant `dynamic_complete` of the family `broadcast-agents`
(model `model_dynamic_complete`, `Survey/BroadcastAgents/Models/DynamicComplete.lean`).
The generated proposition
`Claims.broadcast_agents.obligation_optimal_agents_dynamic_complete` is the conjunction of
the variant's upper-bound row and lower-bound row; both are already proved, so this file
only pairs the two proofs.

To keep the import closure small this file does not import `Proofs.lean` (a proof file of
other rows); it repeats the two one-line proofs that `Proofs.lean` gives for the rows,
from the same lemmas: `HoleProgram.hole_claim` (upper half) and
`TeamShapes.complete_lower` (lower half).

| Source | Lean name | Status |
|---|---|---|
| [Das2026Broadcast] Theorem 6.1, p. 18, upper half via Observation 3.4, p. 8 (one program for every team of at least `n - 1` agents) | `HoleProgram.hole_claim axes_dynamic_complete 1` (as `Proofs.obligation_Das2026Broadcast_dynamic_complete_0`) | PROVED |
| [Das2026Broadcast] Theorem 6.1 with Lemma 6.1, p. 18 (fewer than `n - 1` agents never solve) | `TeamShapes.complete_lower` (as `Proofs.obligation_lb_Das2026Broadcast_dynamic_complete_0`) | PROVED |
| [Das2026Broadcast] Theorem 6.1: exactly `n - 1` agents (survey optimality row) | `obligation_optimal_agents_dynamic_complete` | PROVED |

Model reading: engine finding BA1 (hub task 176) applies to the upper half: the program
receives `G` as well as the snapshot; `holeProgram`'s use of it is as in
`HoleProgram.lean`, which this file does not change.
-/

namespace MobilityMatters.Survey.BroadcastAgents.OptimalComplete

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core

/-- **[Das2026Broadcast], Theorem 6.1** (with Observation 3.4 and Lemma 6.1): on dynamic
complete graphs broadcast needs, and is solved by, exactly `n - 1` agents. -/
theorem obligation_optimal_agents_dynamic_complete :
    Claims.broadcast_agents.obligation_optimal_agents_dynamic_complete
      model_dynamic_complete model_dynamic_complete_assumptions :=
  ⟨HoleProgram.hole_claim axes_dynamic_complete 1
      ⟨k3Instance,
        ⟨SimpleGraph.connected_top (V := Fin 3), rfl, le_rfl, k3Instance_injective⟩,
        by decide⟩
      (fun w _ h => Or.inl (by omega)),
    TeamShapes.complete_lower⟩

end MobilityMatters.Survey.BroadcastAgents.OptimalComplete
