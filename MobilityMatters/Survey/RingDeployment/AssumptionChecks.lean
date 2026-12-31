module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Survey.RingDeployment.Goal
public import MobilityMatters.Assemble.GraphRobots.Sanity
public import MobilityMatters.Formalization.Claims.RingDeployment.Oriented

@[expose] public section

/-!
# The assumption checks of the family `RingDeployment`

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

/-- The assumptions of the variant `oriented` are the ones the survey records. -/
theorem axesToAssumptions_ring_deployment_oriented :
    axesToAssumptions ringDeploymentOrientedAxes ringDeploymentOrientedGoal =
      Claims.ring_deployment.assumptions_oriented := by
  decide

end MobilityMatters.Assemble.GraphRobots

-- from `MobilityMatters.Survey.RingDeployment.Goal`
namespace MobilityMatters.Survey.RingDeployment

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
variable {n : ℕ}

/-- The assumptions the survey records for the standard variant `oriented` are the
ones the family uses: the point robots of the plane, the unlimited visibility, the
transparent robots, the absence of faults and the common chirality -- the *oriented*
ring of [Flocchini2008Deployment], §3. -/
theorem standardAssumptions_agrees :
    (("body", "point") ∈ Claims.ring_deployment.assumptions_oriented) ∧
      (("visibility", "unlimited") ∈ Claims.ring_deployment.assumptions_oriented) ∧
      (("opacity", "transparent") ∈ Claims.ring_deployment.assumptions_oriented) ∧
      (("faults", "none") ∈ Claims.ring_deployment.assumptions_oriented) ∧
      (("frames", "chirality") ∈ Claims.ring_deployment.assumptions_oriented) ∧
      (("body", "point") ∈ standardAssumptions) ∧
      (("visibility", "unlimited") ∈ standardAssumptions) ∧
      (("opacity", "transparent") ∈ standardAssumptions) ∧
      (("faults", "none") ∈ standardAssumptions) ∧
      (("frames", "chirality") ∈ standardAssumptions) ∧
      (("scheduler", "async") ∈ standardAssumptions) ∧
      (("memory", "oblivious") ∈ standardAssumptions) ∧
      (("movement", "non-rigid") ∈ standardAssumptions) ∧
      (("multiplicity", "none") ∈ standardAssumptions) ∧
      (("algorithm", "deterministic") ∈ standardAssumptions) ∧
      (("ids", "anonymous") ∈ standardAssumptions) := by
  simp [Claims.ring_deployment.assumptions_oriented, standardAssumptions, defaults]

end MobilityMatters.Survey.RingDeployment
