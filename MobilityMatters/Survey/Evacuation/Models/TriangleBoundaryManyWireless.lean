module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundary
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `triangle_boundary_many_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Triangle, any number of wireless robots
starting on the boundary" of the family `evacuation`, as the survey records
them: `communication = wireless`, `domain = triangle-boundary`,
`faults = none`, `speeds = equal`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 0`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_triangle_boundary_many_wireless : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .triangleBoundary
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Triangle, any number
of wireless robots starting on the boundary" of the family `evacuation`: one
value file per assumption the assembler reads, the goal of the family, and the
fault budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_triangle_boundary_many_wireless : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.TriangleBoundary.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Triangle, any number of wireless robots
starting on the boundary" of the family `evacuation`: every robot of the team
reaches one of the exits ([Czyzowicz2014Evacuating]), scored by the
**evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2015Wireless] and their Lean reading** (hub
task 229; PDF pages): Thm 1 p. 5, Thm 3 p. 9.

Unit equilateral triangle, all robots start at one boundary point at distance
x from the nearest midpoint of an edge (`startOffsetOf`, Core.lean l. 762-763;
[C15] p. 9 "x = min{d(s, m) : m is a mid point of an edge}"); the deadline and
the measure are `alg.startBound w.start` (Goal/All.lean l. 36,
Family/Evacuation.lean l. 24); wireless, goal `all`, any team k ≥ 2. The bound
3/2 + x is tight for every k ("the lower bound of Theorem 1 ... does not
depend upon the number of robots", p. 9); the survey's y is the paper's x. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_triangle_boundary_many_wireless familyGoal` of
-- the old engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_triangle_boundary_many_wireless : Model :=
  Assemble.Search.Compose.assemble axes_triangle_boundary_many_wireless familyGoal parts_triangle_boundary_many_wireless

end MobilityMatters.Survey.Evacuation.Models
