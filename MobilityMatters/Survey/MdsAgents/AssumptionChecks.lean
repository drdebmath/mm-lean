module

public import MobilityMatters.Survey.MdsAgents.Goal
public import MobilityMatters.Formalization.Claims.MdsAgents.NoKnowledge

@[expose] public section

/-!
# The assumption checks of the family `MdsAgents`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.MdsAgents.Goal`
namespace MobilityMatters.Survey.MdsAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The assumptions the survey records for the variant `no-knowledge`. -/
theorem variant_assumptions :
    (("communication", "local") ∈ Claims.mds_agents.assumptions_no_knowledge) ∧
      (("direction", "undirected") ∈ Claims.mds_agents.assumptions_no_knowledge) ∧
      (("dynamics", "static") ∈ Claims.mds_agents.assumptions_no_knowledge) ∧
      (("ids", "unique") ∈ Claims.mds_agents.assumptions_no_knowledge) ∧
      (("timing", "sync") ∈ Claims.mds_agents.assumptions_no_knowledge) := by
  simp [Claims.mds_agents.assumptions_no_knowledge]

end MobilityMatters.Survey.MdsAgents
