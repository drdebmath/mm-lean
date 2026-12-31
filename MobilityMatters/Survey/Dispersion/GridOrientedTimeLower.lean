module

public import MobilityMatters.Survey.Dispersion.GridTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.GridOriented

@[expose] public section

/-!
# Dispersion on oriented grids needs `Ω(√k)` rounds, in the generated model

Kshemkalyani–Ali 2019, the time lower bound of dispersion on grids, for the variant
`grid-oriented` of the family `dispersion`, proved over the **generated** model
`model_grid_oriented` (`Survey/Dispersion/Models.lean`).

The axes of `grid-oriented` differ from those of `grid` only in the orientation
(`axes_grid_oriented.orientation = .oriented`).  The argument of
`GridTimeLower.time_lower` uses neither the orientation nor the port numbering: after
`t` synchronous rounds from the corner, both coordinates of every agent are at most `t`,
whatever the agents know of the compass.  So the same theorem applies as it is.

Fidelity: the engine numbers the ports independently at every node, and the value
`oriented` of the orientation axis is recorded but not yet restricting
(`Assemble/GraphAgents.lean`, "the orientation `oriented`").  The bound proved here is
the one the paper states, and its argument does not use the orientation, so a compass
given to the agents would not weaken it.

Non-vacuity: `GridTimeLower.nonvacuous axes_grid_oriented` (the one-agent algorithm
meets the goal in every admitted instance) is the non-vacuity of the fixed-team assembler.
Since 6 Nov 2026 the generated model is the uniform one (`UniformTime`), and its non-vacuity
(one program that disperses every team) is pending.
-/

namespace MobilityMatters.Survey.Dispersion.GridOrientedTimeLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.GridTimeLower

/-- **Kshemkalyani–Ali 2019, the grid time lower bound, oriented grids, generated
model.** -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0
      model_grid_oriented model_grid_oriented_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_grid_oriented_eq Nat.sqrt
    UniformTime.grow_sqrt (time_uniformTimeLower axes_grid_oriented rfl rfl rfl rfl rfl rfl rfl rfl)

/-- **Non-vacuity** for the fixed-team oriented grid assembler. -/
theorem nonvacuous :
    ∃ alg : (compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal)).Algo,
      ∀ w, (compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal)).admits alg w →
        (compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal)).Solves alg w :=
  GridTimeLower.nonvacuous axes_grid_oriented

#print axioms obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_generated
#print axioms nonvacuous

end MobilityMatters.Survey.Dispersion.GridOrientedTimeLower
