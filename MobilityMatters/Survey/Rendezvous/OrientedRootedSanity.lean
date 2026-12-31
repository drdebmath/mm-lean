module

public import MobilityMatters.Assemble.GraphAgents.Rooted
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.OrientedRooted
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTreesSimultaneous

@[expose] public section

/-!
# Admission sanity for oriented-tree rendezvous

| Source | Lean name | Status |
|---|---|---|
| Bhagat2024Deterministic §3, p. 20 and §4, p. 25, finite oriented tree with distinct starts | `oriented_simultaneous_admits_separated` | PROVED (model sanity) |
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models

/-- The two-node path instance with labels `i + 1` for node `i`, made visible to the agents; used as the witness instance for the admission sanity check. -/
def markedTwoPath : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with
    labels := fun i => i.val + 1
    labelsVisible := true }

/-- In `markedTwoPath`, the ports toward the root `0` are oriented correctly: the only non-root node `1` has port `0` starting a path to the root. -/
private theorem markedTwoPath_ports : PortsTowardRoot markedTwoPath (0 : Fin 2) := by
  intro v hv
  have hv1 : v = (1 : Fin 2) := by
    fin_cases v
    · exact (hv rfl).elim
    · rfl
  subst v
  refine ⟨(0 : Fin 1), rfl, (by decide : 0 < 1), ?_⟩
  change ∃ (h : (⊤ : SimpleGraph (Fin 2)).Adj 1 0) (tail : (⊤ : SimpleGraph (Fin 2)).Walk 0 0),
    (SimpleGraph.Walk.cons h tail).IsPath
  have h : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by
    change (1 : Fin 2) ≠ 0
    decide
  exact ⟨h, .nil, by simp [SimpleGraph.Walk.isPath_def]⟩

/-- The oriented finite-tree model with simultaneous starts admits two agents
starting at distinct nodes, with the non-root port zero directed toward the mark. -/
theorem oriented_simultaneous_admits_separated :
    let M := composeArbitraryRooted axes_labelled_infinite_trees_simultaneous familyGoal false
      parts_labelled_infinite_trees_simultaneous
      (fun w => ∃ r : Fin w.n, w.nodeLabel r = 0 ∧ PortsTowardRoot w r)
    ∃ (alg : M.Algo) (w : GraphAgentInstance),
      M.admits alg w ∧ w.team = 2 ∧ ∃ i j : Fin w.team, w.start i ≠ w.start j := by
  dsimp only
  refine ⟨⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩,
    markedTwoPath, ?_, rfl, (0 : Fin 2), (1 : Fin 2), by decide⟩
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩,
    ⟨(0 : Fin 2), rfl, markedTwoPath_ports⟩⟩
  · exact (by decide : 1 ≤ 2)
  · intro i j h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro i
    exact Nat.succ_pos i.val
  · exact ⟨by decide, by decide, fun _ => rfl⟩
  · change (⊤ : SimpleGraph (Fin 2)).IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨ComposeFacts.twoPath_connected, ?_⟩
    simp [Nat.card_eq_fintype_card]
    decide
  · exact fun _ => ComposeFacts.twoPath_connected
  · exact fun _ _ _ huv => huv.symm
  · exact (by decide : 1 ≤ 2)
  · exact ⟨inferInstanceAs (Countable (Fin 2)), fun _ => Set.toFinite _⟩
  · exact LabelSpaceOk.of_zero _ _ rfl

end MobilityMatters.Survey.Rendezvous
