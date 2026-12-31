module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `line_sr` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Line, a sender and a receiver" of the family
`evacuation`, as the survey records them: `communication = sr`,
`domain = line`, `faults = none`, `robots = two`, `speeds = equal`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_line_sr : SearchAxes where
  communication := .sr
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Line, a sender and a
receiver" of the family `evacuation`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_line_sr : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Sr.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Line, a sender and a receiver" of the family
`evacuation`: every robot of the team reaches one of the exits
([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2021GroupEvacuation] and their Lean reading**
(hub task 226, ruling of 19 Nov 2026; PDF pages): abstract p. 1, §1.1 pp. 2-3,
Thm 1, Thm 10 p. 10, Cor. 15.

Line, both robots starting at 0, one exit at an unknown point x with |x| ≥ 1
(`Family/Domain/Line.lean` l. 24-27); the deadline is `alg.T · |x|`
(`Goal/All.lean` l. 33-35, `Goal/Queen.lean` l. 31), so the measure `alg.T` is
the competitive ratio, as in the sources (EF2); two labelled robots (`robots
:= .two`), the team known (EF1).

Goal `all`: both robots reach the exit. [Czyzowicz2021GroupEvacuation] takes
|x| > 1; the model's |x| ≥ 1 gives the same supremum.

Communication sender/receiver (`Communication/Sr.lean` l. 23-24,
`Search/Domains.lean` l. 51-52): senders "can only transmit messages
wirelessly", receivers "only receive", face to face always (§1.1). The set of
senders belongs to the strategy (`Core.lean` l. 655-668); with two robots S =
∅ or both is face to face and a singleton is exactly SR, so FAITHFUL for two
robots (as hub task 224). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_sr familyGoal` of the old engine, by `rfl`
-- (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_sr : Model :=
  Assemble.Search.Compose.assemble axes_line_sr familyGoal parts_line_sr

end MobilityMatters.Survey.Evacuation.Models
