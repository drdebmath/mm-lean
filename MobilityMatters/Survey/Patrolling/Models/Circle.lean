module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Circle
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Patrolling.Models.Common

@[expose] public section

/-!
# The model of the variant `circle` of the family `patrolling`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Patrolling.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Closed fence, one-way, distinct speeds" of
the family `patrolling`, as the survey records them: `domain = circle`,
`faults = none`, `movement = one-way`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_circle : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .circle
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["movement"]

/-- The **meanings of the assumptions** of the variant "Closed fence, one-way,
distinct speeds" of the family `patrolling`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_circle : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Circle.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Patrolling.Goal.meaning
  budget := 0

/-- The **model** of the variant "Closed fence, one-way, distinct speeds" of
the family `patrolling`: the robots patrol the fence
([Czyzowicz2011Patrolling]), scored by the **idle time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemblePatrol axes_circle familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_circle : Model :=
  Assemble.Search.Compose.assemble axes_circle familyGoal parts_circle

end MobilityMatters.Survey.Patrolling.Models
