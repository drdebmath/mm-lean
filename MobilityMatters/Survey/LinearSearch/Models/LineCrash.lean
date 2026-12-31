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
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_crash` of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "$k$ robots on a line, $f$ crash faults" of
the family `linear-search`, as the survey records them:
`communication = wireless`, `domain = line`, `emergence = present`,
`faults = crash`, `goal = search`, `speeds = equal`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 1`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_line_crash : SearchAxes where
  communication := .wireless
  faults := .crash
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .search
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide
  written := ["emergence"]

/-- The **meanings of the assumptions** of the variant "$k$ robots on a line,
$f$ crash faults" of the family `linear-search`: one value file per assumption
the assembler reads, the goal of the family, and the fault budget (the split
of the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_line_crash : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Crash.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search.meaning
  budget := 1

/-- The **model** of the variant "$k$ robots on a line, $f$ crash faults" of
the family `linear-search`: a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2019FaultyLine] and [Kupavskii2018Lower] and
their Lean reading** (hub task 278, 20 Nov 2026): FAITHFUL, one declared
slice.

Faults: a faulty robot "follows its assigned trajectory ... except that a
faulty robot does not detect the target" ([Czyzowicz2019FaultyLine] p. 2;
[Kupavskii2018Lower] p. 1-2, crash type): the crash robots keep `alg.γ` and
never report (engine finding SE-fault-motion, equivalent here); search time =
the first visit by a reliable robot.

Budget: f = 1 only (engine finding SE-budget): the rows state the teams k = 2,
3 (f < k < 2f+2); k ≥ 2f+2 = 4 (ratio 1) is text. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_crash familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_crash : Model :=
  Assemble.Search.Compose.assemble axes_line_crash familyGoal parts_line_crash

end MobilityMatters.Survey.LinearSearch.Models
