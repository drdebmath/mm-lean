module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# The team builder without a known bound is the uniform model

`composeT` reads the knowledge part only through `knowsBound`: when it is `false`, the composed
team builder is the composed uniform model (`composeT_eq_composeU`), for any parts.  This is the
parts-level form of `assembleT_eq_uniform` (at `partsOf axes goal`, in
`Assemble/GraphAgents/UniformForm.lean`), generalised on 18 Dec 2026 (hub task 4674,
technique layer) because dispersion and gathering-graphs use it.
-/

namespace MobilityMatters.Survey.Dispersion.UniformTime

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-- **The team builder is the uniform model when the size bound is not known**, for any parts. -/
theorem composeT_eq_composeU (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (h : X.knowledge.knowsBound = false) :
    composeT axes goal epochs X = composeU axes goal epochs X := by
  show cond X.knowledge.knowsBound _ _ = _
  rw [h]
  rfl

end MobilityMatters.Survey.Dispersion.UniformTime
