module

public import MobilityMatters.Survey.LeaderElectionAgents.Goal
public import MobilityMatters.Formalization.Claims.LeaderElectionAgents.KnownNDelta
public import MobilityMatters.Formalization.Claims.LeaderElectionAgents.NoKnowledge

@[expose] public section

/-!
# The assumption checks of the family `LeaderElectionAgents`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.LeaderElectionAgents.Goal`
namespace MobilityMatters.Survey.LeaderElectionAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs
variable {k : ℕ} {V : Type*}

/-- The assumptions the survey records for the two variants of the family: the
`no-knowledge` variant assumes a static undirected graph, synchronous rounds, local
communication and distinct identifiers, and the `known-n-delta` variant adds
`knowledge = n-delta`. -/
theorem variant_assumptions :
    (("communication", "local") ∈ Claims.leader_election_agents.assumptions_no_knowledge) ∧
      (("direction", "undirected") ∈
        Claims.leader_election_agents.assumptions_no_knowledge) ∧
      (("dynamics", "static") ∈ Claims.leader_election_agents.assumptions_no_knowledge) ∧
      (("ids", "unique") ∈ Claims.leader_election_agents.assumptions_no_knowledge) ∧
      (("timing", "sync") ∈ Claims.leader_election_agents.assumptions_no_knowledge) ∧
      (("knowledge", "n-delta") ∈
        Claims.leader_election_agents.assumptions_known_n_delta) ∧
      (("dynamics", "static") ∈ Claims.leader_election_agents.assumptions_known_n_delta) ∧
      (("timing", "sync") ∈ Claims.leader_election_agents.assumptions_known_n_delta) := by
  simp [Claims.leader_election_agents.assumptions_no_knowledge,
    Claims.leader_election_agents.assumptions_known_n_delta]

end MobilityMatters.Survey.LeaderElectionAgents
