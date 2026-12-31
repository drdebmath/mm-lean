module

public import MobilityMatters.Assemble.Matter.Centralised.Base
public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism
public import MobilityMatters.Survey.CentralisedTransformations.Goal

@[expose] public section

/-!
# Programmable matter: the assembler of the family `centralised-transformations`

The centralised model of [Michail2019Transformation]: the modules of the square grid, moved by a
central controller, composed from the meaning of the family's one axis, `mechanism` (the split of
the engine by assumption, 13 Nov 2026).  The controller chooses a plan from the complete input
instance; the measured time counts the moves of the transformation.  It is the old engine's
`centralisedModelT` (`Assemble/MatterTeam.lean`), with the move relation read from the meaning of
the mechanism instead of a `match` on its value (`Assemble/Matter/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.Matter.Centralised

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **parts** of a variant of `centralised-transformations`: the meaning of its mechanism. -/
structure Parts where
  /-- the mechanism (`Assumptions/Family/CentralisedTransformations/Mechanism/<Value>.lean`) -/
  mechanism : Assumptions.Family.CentralisedTransformations.Mechanism.Meaning

/-- The **goal**: the shapes of the plan transform the start shape into the target shape, one
module moving at each step (the old `CentralGoal`). -/
def goalOf (P : Parts) (plan : CentralPlan) (w : Survey.CentralisedTransformations.Instance) :
    Prop :=
  Survey.CentralisedTransformations.RunGoalPlaced P.mechanism.move plan.shapes w.start w.target

/-- A sequential transformation reaches the target within `m` actual moves (the old
`CentralTimeBound`). -/
def TimeBound (P : Parts) (plan : CentralPlan) (w : Survey.CentralisedTransformations.Instance)
    (m : ℕ) : Prop :=
  plan.shapes 0 = w.start ∧ ∃ T ≤ m, Survey.CentralisedTransformations.Placed w.target (plan.shapes T) ∧
    ∀ t < T, ∃ p p', P.mechanism.move (plan.shapes t) p p' ∧
      plan.shapes (t + 1) = insert p' (plan.shapes t \ {p})

/-- Least number of sequential moves to the target, or zero if no bound exists (the old
`centralTime`). -/
noncomputable def time (P : Parts) (plan : CentralPlan)
    (w : Survey.CentralisedTransformations.Instance) : ℕ := by
  classical
  exact if h : ∃ m, TimeBound P plan w m then Nat.find h else 0

/-- **The assembler of the family `centralised-transformations`**: a controller chooses a plan
from the complete input instance (a mathematical controller, with no computability or running-time
guarantee for constructing the plan); the measured time counts only transformation moves.  It
matches on no value. -/
noncomputable def assembleT (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  { assumptions := axesToAssumptions axes goal
    World := Survey.CentralisedTransformations.Instance
    Algo := Survey.CentralisedTransformations.Instance → CentralPlan
    goal := fun alg w => goalOf P (alg w) w
    Solves := fun alg w => goalOf P (alg w) w
    team := fun w => w.start.ncard
    size := fun w => w.start.ncard
    edges := fun _ => 0
    degree := fun _ => 4
    agents := fun _ => 1
    colours := fun _ => 0
    bits := fun _ _ => 0
    time := fun alg w => time P (alg w) w
    timeBounded := fun alg w => ∃ m, TimeBound P (alg w) w m
    teamAt := fun _ w => w.start.ncard }

@[simp] theorem assembleT_assumptions (axes : MatterAxes) (goal : MatterGoal) (P : Parts) :
    (assembleT axes goal P).assumptions = axesToAssumptions axes goal := rfl

theorem assembleT_teamAt (axes : MatterAxes) (goal : MatterGoal) {P : Parts}
    (u : (assembleT axes goal P).Algo) (w : (assembleT axes goal P).World) :
    (assembleT axes goal P).teamAt u w = (assembleT axes goal P).team w := rfl

/-- **Sanity (task 178)**: in every centralised model the one-cell instance (one module at
`(0, 0)`, target `{(1, 0)}`) is solved with no move: the target is reached up to placement. -/
theorem goalOf_oneCell (P : Parts) :
    goalOf P ⟨fun _ => {(0, 0)}, 0⟩ Survey.CentralisedTransformations.oneCellInstance :=
  Survey.CentralisedTransformations.runGoalPlaced_oneCell _

end MobilityMatters.Assemble.Matter.Centralised
