module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.DirectedAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Techniques.GraphInstances.PathInstance

@[expose] public section

/-!
# The path instance (11 Nov 2026)

A path of `m + 2` nodes as an instance of the graph-agent engine, for the tree variants: the port
`0` of a node leads to the next node (to the previous one at the last node), the port `1` of an
inner node to the previous one; the footprint is Mathlib's `pathGraph`, a tree (`pathGraph_isTree`:
connected, with `n - 1` edges).  All `k ≤ m + 2` agents start on node `0`.

Migration status (task 90, round 2, 16 Nov 2026): MIGRATED. `pathInst_ok` reads the composed
engine at the parts of the axes, `(Compose.partsOf axes goal).instanceOk axes` (any goal: the
instance conditions do not read it); the import closure contains no legacy graph-agent engine.
The legacy statement is derived in `Assemble/GraphAgents/RestateCheck.lean` (`pathInst_ok_old`).

The port graph, the tree facts and the instance (`pnbr`, `pdeg`, `prev`, `pathPG`, `path_adj_iff`,
`pathGraph_card_edge`, `pathGraph_isTree`, `pathInst`) moved on 18 Dec 2026 to
`Techniques/GraphInstances/PathInstance.lean` (hub task 4674, same names); this file keeps
`pathInst_ok`.
-/

namespace MobilityMatters.Survey.Dispersion.PathInstance

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound

/-- The path instance is well formed for the tree variants (over the parts of the axes, for any
goal). -/
theorem pathInst_ok {goal : GraphAgentGoal} (axes : GraphAgentAxes) (m k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ m + 2)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .tree) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes goal).instanceOk axes (pathInst m k hk) := by
  have htree := pathGraph_isTree (m + 1)
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all axes.graphSize _, by rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · rw [hc]; exact ⟨hk, hkn⟩
  · rw [hi]
    intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · rcases hin with h | h <;> rw [h]
    · trivial
    · intro a b; rfl
  · have hshape : (topologyOf .tree).ok (pathInst m k hk) := htree
    simpa [topologyOfAxes, ht] using hshape
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · rw [hteam]; exact hk

end MobilityMatters.Survey.Dispersion.PathInstance
