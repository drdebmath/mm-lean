module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Temporal
open MobilityMatters.Assemble.GraphAgents

/-- The spanning graphs of the rounds, with the dynamics of this assumption. -/
def reading (w : GraphAgentInstance) (G : ℕ → SimpleGraph (Fin w.n)) : Prop :=
  (∀ t, G t ≤ w.H) ∧ (Graphs.TemporallyConnected G)

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Temporal
