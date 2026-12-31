module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# Grid topology of an oriented square-grid instance (shared)

| Source | Lean name | Status |
| --- | --- | --- |
| `CrashGridLabelSymmetry.gridInst_topology_ok`, `GridTimeLower.gridInst_topology_ok` | `topologyOfAxes_ok_of_squareGridOriented` | PROVED (abstract over the instance) |

`CrashGridLabelSymmetry.gridInst_topology_ok` and `GridTimeLower.gridInst_topology_ok` had the same proof
over two structurally identical local definitions of `gridInst`.  This lemma states that proof once, for
any instance satisfying the oriented square-grid meaning; each file keeps its old name as a one-line
application to its own `gridInst_oriented`.  Task 5086.  No survey claim.
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology
open MobilityMatters.Survey.Dispersion.Models

/-- An instance satisfying the oriented square-grid meaning has the topology that Dispersion's grid
axes require, for either orientation. -/
theorem topologyOfAxes_ok_of_squareGridOriented (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (horiented : SquareGridOriented.meaning.ok w) (ht : axes.topology = .grid) :
    (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok w := by
  have hsquare := SquareGridOriented.isSquareGrid horiented
  cases h : axes.orientation with
  | oriented =>
    simpa [topologyOfAxes, show familyGoal.family = .dispersion from rfl, ht, h] using horiented
  | unoriented =>
    simpa [topologyOfAxes, show familyGoal.family = .dispersion from rfl, ht, h] using hsquare

end MobilityMatters.Survey.Dispersion.Shared
