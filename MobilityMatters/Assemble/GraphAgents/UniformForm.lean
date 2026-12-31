module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.TeamFromInstance.ComposeUniform

@[expose] public section

/-!
# The generated model without a known bound on the size is the uniform model

`assembleT_eq_uniform` is `composeT_eq_composeU` at the parts of the axes.  Moved here from
`Survey/Dispersion/UniformTime.lean` on 23 Dec 2026, so that gathering-graphs need not import
dispersion; the name and the namespace are kept.  It is not in `Techniques/`, because `partsOf` reaches
the goals of the families, which a shared technique must not import.
-/

namespace MobilityMatters.Survey.Dispersion.UniformTime

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-- The generated model of a variant without the knowledge `bound-n` is the uniform model (a
corollary of `composeT_eq_composeU`). -/
theorem assembleT_eq_uniform (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (h : axes.knowledge ≠ .boundN) : composeT axes goal false (partsOf axes goal) = composeU axes goal false (partsOf axes goal) := by
  have hk : (knowledgeOf axes.knowledge).knowsBound = false := by
    cases hk : axes.knowledge <;> first | exact absurd hk h | rfl
  exact composeT_eq_composeU axes goal false (partsOf axes goal) hk

end MobilityMatters.Survey.Dispersion.UniformTime
