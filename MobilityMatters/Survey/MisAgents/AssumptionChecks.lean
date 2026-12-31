module

public import MobilityMatters.Survey.MisAgents.Goal
public import MobilityMatters.Formalization.Claims.MisAgents.KnownNDelta
public import MobilityMatters.Formalization.Claims.MisAgents.NoKnowledge

@[expose] public section

/-!
# The assumption checks of the family `MisAgents`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.MisAgents.Goal`
namespace MobilityMatters.Survey.MisAgents

open Classical
open MobilityMatters.Goals
open MobilityMatters.Graphs
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The assumptions the survey records for the variant `known-n-delta` are exactly the
ones of `Claims.mis_agents.assumptions_known_n_delta`. -/
theorem knownNDeltaAssumptions_eq :
    Claims.mis_agents.assumptions_known_n_delta =
      [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"),
        ("ids", "unique"), ("knowledge", "n-delta"), ("timing", "sync")] := by
  rfl

/-- The assumptions the survey records for the variant `no-knowledge` are exactly the
ones of `Claims.mis_agents.assumptions_no_knowledge`. -/
theorem noKnowledgeAssumptions_eq :
    Claims.mis_agents.assumptions_no_knowledge =
      [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"),
        ("ids", "unique"), ("timing", "sync")] := by
  rfl

/-- The variant `no-knowledge` leaves the `knowledge` axis out: it takes its level-0
value `none`, the component of which is `Problems.KnowsNothing`. -/
theorem noKnowledge_knowledge_none :
    ("knowledge", "none") ∉ Claims.mis_agents.assumptions_no_knowledge := by
  simp [Claims.mis_agents.assumptions_no_knowledge]

/-- The variant `known-n-delta` records the `knowledge` axis at its level-1 value
`n-delta`, the component of which is `Problems.KnowsNDelta`. -/
theorem knownNDelta_knowledge_n_delta :
    ("knowledge", "n-delta") ∈ Claims.mis_agents.assumptions_known_n_delta := by
  simp [Claims.mis_agents.assumptions_known_n_delta]

end MobilityMatters.Survey.MisAgents
