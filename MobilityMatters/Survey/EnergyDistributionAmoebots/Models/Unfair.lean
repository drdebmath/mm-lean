module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `unfair` of the family `energy-distribution-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Unfair adversary" of the family
`energy-distribution-amoebots`, as the survey records them:
`memory = constant`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_unfair : MatterAxes where
  orientation := .none
  scheduler := .sequential
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Unfair adversary" of
the family `energy-distribution-amoebots`: one value file per assumption its
assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_unfair : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots.meaning

/-- The **model** of the variant "Unfair adversary" of the family
`energy-distribution-amoebots`: the energy is distributed among the particles
([Daymude2021Energy]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_unfair familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_unfair : Model :=
  Assemble.Matter.Amoebot.assembleT axes_unfair familyGoal parts_unfair

/-- The team belongs to the instance. -/
theorem model_unfair_teamAt (u : model_unfair.Algo) (w : model_unfair.World) :
    model_unfair.teamAt u w = model_unfair.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.EnergyDistributionAmoebots.Models
