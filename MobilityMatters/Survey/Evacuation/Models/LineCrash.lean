module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `line_crash` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Line, $2f+1$ wireless robots, $f$ crash
faults" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = line`, `faults = crash`,
`speeds = equal`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 1`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_line_crash : SearchAxes where
  communication := .wireless
  faults := .crash
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Line, $2f+1$ wireless
robots, $f$ crash faults" of the family `evacuation`: one value file per
assumption the assembler reads, the goal of the family, and the fault budget
(the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_line_crash : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Crash.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 1

/-- The **model** of the variant "Line, $2f+1$ wireless robots, $f$ crash
faults" of the family `evacuation`: every robot of the team reaches one of the
exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2021GroupEvacuation] and [Kupavskii2018Lower]
and their Lean reading** (hub task 225, ruling of 19 Nov 2026; PDF pages):
[CKKS21] §1.1 pp. 2-3.

n = 2f+1 robots, crash (silent) faults, faulty agents follow their
trajectories; the engine's crashed robots are silent from time 0 and keep
their trajectories (SE-fault-motion), equivalent here since true announcements
only help. Bi-infinite zig-zags with turning points accumulating at 0 are
1-Lipschitz paths from 0 and are admitted.

Budget f = 1 (SE-budget), so the one team is k = 3 (the rows fix it); the
values for (5,2), (7,3), (9,4) and 4+2√2 stay text. The open question about
Byzantine robots is text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_crash familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_crash : Model :=
  Assemble.Search.Compose.assemble axes_line_crash familyGoal parts_line_crash

end MobilityMatters.Survey.Evacuation.Models
