module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Exploration.Models.Stop

@[expose] public section

/-!
# Lemmas of `Proofs.lean` used by other proof files

Moved on 13 Nov 2026 from `MobilityMatters/Survey/Exploration/Proofs.lean`, verbatim and in the same namespaces (the full
names are unchanged), so that a proof file that needs only these lemmas need not import
the whole file (`scripts/move_lemmas.py`).
-/

namespace MobilityMatters.Survey.Exploration.Proofs

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Problems
open MobilityMatters.Schedule

/-- **The ring of three nodes, with a team of `k` agents**: the instance of the family
`exploration` used below.

It is the ring of the assembler (`ComposeFacts.ring3PortGraph`), with the team of the algorithm: the
family `exploration` is the family of a **lone** agent, and the model says so -- the
program of the family must use exactly one agent, and the instances it admits are the
instances of that team (`graphTask`, `Model.admits`). -/
def exploration3Instance (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := SimpleGraph.cycleGraph 3
  hAdj := inferInstance
  compat := by decide
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := by omega
  weights := fun _ => 0
  treasure := 0

/-- **The instance is well formed for the axes of every variant of the family whose
topology is the arbitrary one**: it is a connected graph, the edges are symmetric, the
team is any number of agents, and the agents may start anywhere.

The variants whose topology is `tree` or `ring` are not covered: the ring of three nodes
is not a tree. -/
theorem exploration3Instance_ok (axes : GraphAgentAxes) (k : ℕ) (hk : 1 ≤ k)
    (hcount : axes.count = .any) (hids : axes.ids = .anonymous)
    (hinit : axes.initial = .arbitrary) (htop : axes.topology = .arbitrary)
    (hteam : axes.team = .any) (hsize : axes.graphSize = .countable)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (exploration3Instance k hk) := by
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcount]; exact hk
  · rw [hids]; trivial
  · intro i
    exact i.isLt
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · rw [hinit]; trivial
  · rw [htop]
    exact cycleGraph_connected_of_three (by decide)
  · intro _
    exact cycleGraph_connected_of_three (by decide)
  · intro _ u v huv
    exact huv.symm
  · rw [hteam]; exact hk
  · exact ⟨graphSizeOf_ok_all axes.graphSize _, by rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩

end MobilityMatters.Survey.Exploration.Proofs
