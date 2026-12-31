module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `line_priority_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Line, priority evacuation, queen and one
face-to-face servant" of the family `evacuation`, as the survey records them:
`communication = f2f`, `domain = line`, `faults = none`, `goal = queen`,
`robots = two`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_line_priority_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .queen
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["communication"]

/-- The **meanings of the assumptions** of the variant "Line, priority
evacuation, queen and one face-to-face servant" of the family `evacuation`:
one value file per assumption the assembler reads, the goal of the family, and
the fault budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_line_priority_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen.meaning
  budget := 0

/-- The **model** of the variant "Line, priority evacuation, queen and one
face-to-face servant" of the family `evacuation`: the queen, one distinguished
robot, reaches one of the exits (the other robots need not;
[Czyzowicz2018GodSaveQueen]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Georgiou2023WeightedLine] and their Lean reading** (hub
task 226, ruling of 19 Nov 2026; PDF pages): §6 p. 15, Thm 6.2 p. 16
(Non-Strict, face to face, 2 + √5), §7 p. 16.

Line, both robots starting at 0, one exit at an unknown point x with |x| ≥ 1
(`Family/Domain/Line.lean` l. 24-27); the deadline is `alg.T · |x|`
(`Goal/All.lean` l. 33-35, `Goal/Queen.lean` l. 31), so the measure `alg.T` is
the competitive ratio, as in the sources (EF2); two labelled robots (`robots
:= .two`), the team known (EF1).

Goal `queen` (`Goal/Queen.lean` l. 26-27): robot `w.queen` reaches an exit by
`T·|x|`; the queen is known (EF1), as in [Georgiou2023WeightedLine] §6 p. 15
("a distinguished (and known) searcher, the queen"). This is Non-Strict
priority; Strict priority (the servant must also reach the exit) implies it
with the same cost (p. 15), so Thm 6.1 (Strict) and Thm 6.2 (Non-Strict) both
read on this goal.

Communication face to face (`written := ["communication"]`), as in the source;
with two robots the one-hop rule of the engine (SE-f2f-hop) does not bind. In
Thm 6.2 the QUEEN moves at speed √5 − 2 and the servant at unit speed and
catches her (R₂(t) = −rt, r = √5 − 2; "If the queen finds exit, then
competitive ratio is 1/r"); the survey note has the speeds swapped
(survey-data correction). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_priority_f2f familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_priority_f2f : Model :=
  Assemble.Search.Compose.assemble axes_line_priority_f2f familyGoal parts_line_priority_f2f

end MobilityMatters.Survey.Evacuation.Models
