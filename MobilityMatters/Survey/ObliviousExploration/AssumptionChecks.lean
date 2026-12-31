module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Survey.ObliviousExploration.Goal
public import MobilityMatters.Assemble.GraphRobots.Sanity
public import MobilityMatters.Formalization.Claims.ObliviousExploration.Ring

@[expose] public section

/-!
# The assumption checks of the family `ObliviousExploration`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Assemble.GraphRobots`
namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-- The assumptions of the variant `ring` are the ones the survey records. -/
theorem axesToAssumptions_oblivious_ring :
    axesToAssumptions obliviousRingAxes obliviousRingGoalSpec =
      Claims.oblivious_exploration.assumptions_ring := by
  decide

end MobilityMatters.Assemble.GraphRobots

-- from `MobilityMatters.Survey.ObliviousExploration.Goal`
namespace MobilityMatters.Survey.ObliviousExploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
variable {ι : Type*} {sys : System ι} {S : Type*}

/-- The defaults of the family are the assumptions the survey records for its standard
variant: the list `Claims.oblivious_exploration.assumptions_ring`. -/
theorem defaultAssumptions_eq_claims :
    defaultAssumptions = Claims.oblivious_exploration.assumptions_ring := rfl

end MobilityMatters.Survey.ObliviousExploration
