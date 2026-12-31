module

public import MobilityMatters.Survey.Dispersion.RingTimeLower

@[expose] public section

/-! A booked ring time lower bound, including growth in the input team.

Since 6 Nov 2026 the generated model `model_ring` is itself `composeT axes_ring familyGoal false (partsOf axes_ring familyGoal)`
(lane L4b), so this file is an alias of the generated model (checked by `rfl`) and of the
generated obligation (`RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_ring_0_generated`). -/
namespace MobilityMatters.Survey.Dispersion.TeamShapes
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RingTimeLower

/-- The dispersion model of the variant `ring`, kept under this name: it is the generated
`model_ring` itself (`modelT_ring_eq`). -/
noncomputable def modelT_ring := model_ring

/-- The model of this file is the generated one. -/
theorem modelT_ring_eq : modelT_ring = model_ring := rfl

/-- Time lower bound of dispersion on rings, with growth in the team: `modelT_ring` needs
`Ω(team)` rounds (`NeedsOmegaTimeT`, the bound read in the size of the input team
`modelT_ring.team w`). It is the generated obligation
`RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_ring_0_generated` (Kshemkalyani–Ali 2019,
Theorem 2.1), restated for this alias. -/
theorem ring_time_lower : NeedsOmegaTimeT modelT_ring (fun w => modelT_ring.team w) :=
  obligation_lb_Kshemkalyani2019Efficient_ring_0_generated

#print axioms ring_time_lower
end MobilityMatters.Survey.Dispersion.TeamShapes
