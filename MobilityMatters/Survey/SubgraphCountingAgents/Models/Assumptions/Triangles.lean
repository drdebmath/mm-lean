module

public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Triangles
public import MobilityMatters.Formalization.Claims.SubgraphCountingAgents.Triangles

@[expose] public section

/-!
# The checks of the model of the variant `triangles` of the family `subgraph-counting-agents` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **assumptions** of the model of the variant "Triangle counting" of the
family `subgraph-counting-agents` are the ones the survey records for it. -/
theorem model_triangles_assumptions :
    model_triangles.assumptions = Claims.subgraph_counting_agents.assumptions_triangles := by
  decide

end MobilityMatters.Survey.SubgraphCountingAgents.Models
