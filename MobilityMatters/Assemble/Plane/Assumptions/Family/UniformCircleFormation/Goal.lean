module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `uniform-circle-formation`

The robots form a regular polygon and stay there (`Survey.UniformCircleFormation.Goal`).

The goal record of the variant (`PlaneGoal`) is the argument.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **The goal of the family `uniform-circle-formation`**, for the goal record `goal`. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start
  holdsRun F {_} {_} {_} e _ :=
    F.ifNone (Survey.UniformCircleFormation.Goal (fun t i => (e.conf t i).1.1))
      (Survey.UniformCircleFormation.Goal (fun t i => (e.conf t i).1.1))
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let uc : Prop := Survey.UniformCircleFormation.FinishedAt pos T
    F.ifNone uc uc
  holdsEv F {_} pos _ _ _ :=
    F.ifNone (Survey.UniformCircleFormation.Goal pos) (Survey.UniformCircleFormation.Goal pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    let uc : Prop := Survey.UniformCircleFormation.FinishedAt pos T
    F.ifNone uc uc

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
