module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.GraphRobots.Sanity
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetual

@[expose] public section

/-!
# The assumption checks of the family `ExplorationLuminous`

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

/-- The assumptions of the variant `ring-fsync-perpetual` are the ones the
survey records. -/
theorem axesToAssumptions_ring_fsync_perpetual :
    axesToAssumptions ringFsyncPerpetualAxes ringFsyncPerpetualGoal =
      Claims.exploration_luminous.assumptions_ring_fsync_perpetual := by
  decide

end MobilityMatters.Assemble.GraphRobots
