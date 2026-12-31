module

public import MobilityMatters.Assemble.Matter
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.DeterministicChirality

@[expose] public section

/-!
# The assumption checks of the family `LeaderElectionAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Assemble.Matter`
namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-- The assumptions of the variant `deterministic-chirality`, as the survey
records them. -/
theorem axesToAssumptions_deterministic_chirality :
    axesToAssumptions deterministicChiralityAxes leaderElectionGoal =
      Claims.leader_election_amoebots.assumptions_deterministic_chirality := by
  simp [axesToAssumptions, recorded, deterministicChiralityAxes, leaderElectionGoal,
    MatterFamily.axes, MatterFamily.fixedAxes, Randomness.id, Connectivity.id,
    Mechanism.id, Memory.id, Movement.id, Orientation.id, Scheduler.id, Shape.id,
    Space.id, Claims.leader_election_amoebots.assumptions_deterministic_chirality]

/-- The assumptions of the **assembled model** of the variant
`deterministic-chirality` are the ones the survey records. -/
theorem assemble_deterministic_chirality_assumptions :
    (assemble deterministicChiralityAxes leaderElectionGoal).assumptions =
      Claims.leader_election_amoebots.assumptions_deterministic_chirality := by
  rw [assemble_assumptions, axesToAssumptions_deterministic_chirality]

end MobilityMatters.Assemble.Matter
