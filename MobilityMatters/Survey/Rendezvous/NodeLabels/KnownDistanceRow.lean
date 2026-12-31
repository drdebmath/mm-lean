module

public import MobilityMatters.Formalization.Bound.Rendezvous.NodeLabelsPaths
public import MobilityMatters.Survey.Rendezvous.NodeLabels.KnownDistance

@[expose] public section

/-!
# Rendezvous on rings with labelled nodes, known start distance: survey row 2

Row 2 of `rendezvous/node-labels-paths` ([Miller2025Fast] Theorem 4.2, p. 23) at the model whose agents
know the start distance `d`. Since 27 Dec 2026 the generated row has the bound of the source, in its
ring form `O(min(n, d log* σ_max))` (section 1.3, p. 5); it is `millerKnownUpper_holds` in KnownDistance.lean
(hub task #7003), and the row is derived from it. The algorithm is that of [Bourreau2026Optimal], not
`Arv-D` of Theorem 4.2, and the model has rings only.

| source | Lean name | status |
|---|---|---|
| survey row 2, [Miller2025Fast] Theorem 4.2, p. 23, on rings | `obligation_Miller2025Fast_node_labels_paths_2` | PROVED, from `millerKnownUpper_holds` |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.KnownDistance

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels
open MobilityMatters.Survey.Rendezvous.Models

/-- **Survey row 2**: agents that know the start distance meet on every labelled ring, under every delay
of the wake-up, within `O(min(n, d log* σ_max))` rounds. -/
theorem obligation_Miller2025Fast_node_labels_paths_2 :
    Claims.rendezvous.obligation_Miller2025Fast_node_labels_paths_2_at_model := by
  obtain ⟨c, a, H⟩ := millerKnownUpper_holds
  refine ⟨a, trivial, trivial, trivial, ⟨⟨c, fun w => ?_⟩, fun w _ => ⟨_, H _ w rfl⟩⟩, ⟨triWorld, trivial⟩, fun w _ wake hw => ?_⟩
  · classical
    refine le_trans ?_ (Nat.le_add_right _ _)
    show nlTime (a (startDistance w.1)) w.1 ≤ _
    unfold nlTime
    rw [dite_eq_left ⟨_, H _ w rfl⟩]
    exact Nat.find_min' _ (H _ w rfl)
  · obtain ⟨t, -, ht⟩ := H _ w rfl wake hw
    exact ⟨t, ht⟩

end MobilityMatters.Survey.Rendezvous.NodeLabels.KnownDistance
