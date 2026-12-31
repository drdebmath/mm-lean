module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation

@[expose] public section

/-!
# Programmable matter: activation `event-driven`

The value `event-driven` (ED-Async of [Navarra2025Scattering]): a contracted particle with no
neighbour is not activated, and an awake particle is activated later.  Under a non-atomic
scheduler the run is `Matter.EventDrivenAsync`; under an atomic one it is
`Matter.EventDrivenRounds` with at most one active particle per step.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Event-driven**: the fairness of event-driven activation replaces the scheduler's. -/
def meaning : Activation.Meaning where
  run Sc _ _ _ e :=
    bif Sc.atomic then
      (EventDrivenRounds e.sched (fun t i => (e.conf t i).1.1) ∧
        ∀ t i j, i ∈ e.sched t → j ∈ e.sched t → i = j)
    else EventDrivenAsync e

theorem keepsAtomic : meaning.KeepsAtomic := by
  intro Sc hSc n S alg e he t i hi j hj
  have h : meaning.run Sc e = (EventDrivenRounds e.sched (fun t i => (e.conf t i).1.1) ∧
      ∀ t i j, i ∈ e.sched t → j ∈ e.sched t → i = j) := by
    simp only [meaning, hSc.1, cond_true]
  rw [h] at he
  exact he.2 t i j hi hj

end MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven
