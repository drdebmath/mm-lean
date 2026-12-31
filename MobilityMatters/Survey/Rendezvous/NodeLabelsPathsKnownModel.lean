module

public import MobilityMatters.Survey.Rendezvous.NodeLabelsPathsModel

@[expose] public section

/-!
# Rendezvous on rings with labelled nodes: the model whose agents know the start distance

A sibling of `model_node_labels_paths` (hub task #6842) for survey row 2 of the variant
`rendezvous/node-labels-paths`, proposed by hub task #7003. [Miller2025Fast] Theorem 4.2, p. 23, assumes
that both agents know their start distance `D` (`startDistance` here, `d` in the survey). So an algorithm
of this model is a function of `d`, and on an instance both agents run its value at the start distance of
that instance. They do not learn the delay, the size or anything else. All measures are those of
`model_node_labels_paths` for the algorithm that is run.

The model has rings only. The source's theorem is about the infinite line, and section 1.3, p. 5, gives
the ring form without a written proof.

| source | Lean name | status |
|---|---|---|
| the model of section 1.2 with `D` known (Theorem 4.2, p. 23) | `model_node_labels_paths_known_distance` | DEFINED |
| the survey's assumptions of the variant | `model_node_labels_paths_known_distance_assumptions` | PROVED |
| row 2, `obligation_Miller2025Fast_node_labels_paths_2` | none here | see `NodeLabels/KnownDistanceRow.lean` |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels

/-- The labelled rings of `model_node_labels_paths`, with agents that know the start distance: an
algorithm is a function of `d`, used at the start distance of the instance. -/
noncomputable def model_node_labels_paths_known_distance : Model where
  assumptions := nlAssumptions axes_node_labels_paths
  World := NLWorld
  Algo := ℕ → NLAlgo
  goal a w := NLSolves (a (startDistance w.1)) w.1
  Solves a w := NLSolves (a (startDistance w.1)) w.1
  team w := w.1.team
  size w := w.1.n
  edges w := instanceEdges w.1
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits a w := nlBits (a (startDistance w.1)) w.1
  time a w := nlTime (a (startDistance w.1)) w.1
  timeBounded a w := ∃ T, NLMeetsBy (a (startDistance w.1)) w.1 T
  startDistance w := startDistance w.1

/-- The model has the assumptions of the survey's variant. -/
theorem model_node_labels_paths_known_distance_assumptions :
    model_node_labels_paths_known_distance.assumptions =
      Claims.rendezvous.assumptions_node_labels_paths := by decide

end MobilityMatters.Survey.Rendezvous.Models
