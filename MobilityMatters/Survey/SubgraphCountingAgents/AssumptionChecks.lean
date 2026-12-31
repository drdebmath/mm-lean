module

public import MobilityMatters.Survey.SubgraphCountingAgents.Goal
public import MobilityMatters.Formalization.Claims.SubgraphCountingAgents.Butterflies
public import MobilityMatters.Formalization.Claims.SubgraphCountingAgents.Triangles

@[expose] public section

/-!
# The assumption checks of the family `SubgraphCountingAgents`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.SubgraphCountingAgents.Goal`
namespace MobilityMatters.Survey.SubgraphCountingAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The default assumptions of the family are the ones the generated file records for
the standard variant. -/
theorem standardAssumptions_eq :
    standardAssumptions = Claims.subgraph_counting_agents.assumptions_triangles := rfl

/-- The assumptions the survey records for the variant `butterflies`: the ones of the
standard variant, plus a **dispersed** start and a **bipartite** graph. -/
theorem variant_assumptions :
    (("communication", "local") ∈ Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("direction", "undirected") ∈
        Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("dynamics", "static") ∈ Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("ids", "unique") ∈ Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("timing", "sync") ∈ Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("initial", "dispersed") ∈
        Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("topology", "bipartite") ∈
        Claims.subgraph_counting_agents.assumptions_butterflies) := by
  simp [Claims.subgraph_counting_agents.assumptions_butterflies]

/-- The variant `butterflies` leaves the family's own `knowledge` axis out, so it takes
the default value "none". -/
theorem butterflies_defaults :
    (("knowledge", "none") ∈
        effectiveAssumptions Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("initial", "dispersed") ∈
        effectiveAssumptions Claims.subgraph_counting_agents.assumptions_butterflies) ∧
      (("topology", "bipartite") ∈
        effectiveAssumptions Claims.subgraph_counting_agents.assumptions_butterflies) := by
  simp [effectiveAssumptions, defaultAssumptions,
    Claims.subgraph_counting_agents.assumptions_butterflies]

/-- The standard variant leaves the family's own `knowledge` axis out, so it takes the
default value "none". -/
theorem standard_defaults :
    ("knowledge", "none") ∈
      effectiveAssumptions Claims.subgraph_counting_agents.assumptions_triangles := by
  simp [effectiveAssumptions, defaultAssumptions,
    Claims.subgraph_counting_agents.assumptions_triangles]

end MobilityMatters.Survey.SubgraphCountingAgents
