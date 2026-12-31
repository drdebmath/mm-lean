module

public import MobilityMatters.Assemble.GraphAgents.Delay

@[expose] public section

/-!
# The delayed time is at most every delayed time bound

| source | Lean name | status |
|---|---|---|
| shared engine fact (legacy `GraphAgentsDelay.instanceTimeD_le`, over the parts) | `MobilityMatters.Survey.Rendezvous.Shared.instanceTimeD_le_of_timeBoundD` | PROVED |

Used by the Kowalski–Malinowski and Ta-Shma–Zwick engine bridges and by the tree upper bound.
-/

namespace MobilityMatters.Survey.Rendezvous.Shared

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The delayed time is at most every delayed time bound. -/
theorem instanceTimeD_le_of_timeBoundD (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ)
    (ht : X.TimeBoundD axes a w h t) : X.instanceTimeD axes a w ≤ t := by
  classical
  unfold Parts.instanceTimeD
  rw [dite_eq_left h, dite_eq_left ⟨t, ht⟩]
  exact Nat.find_min' _ ht

end MobilityMatters.Survey.Rendezvous.Shared
