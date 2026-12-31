module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundaryGeneral
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `triangle_two_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Triangle, two wireless robots starting on the
boundary" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = triangle-boundary`, `faults = none`,
`robots = two`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_triangle_two_wireless : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .triangleBoundary
  exits := .one
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Triangle, two wireless
robots starting on the boundary" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_triangle_two_wireless : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.TriangleBoundaryGeneral.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Triangle, two wireless robots starting on
the boundary" of the family `evacuation`: every robot of the team reaches one
of the exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2015Wireless] and [Georgiou2026Triangle] and
their Lean reading** (hub task 230; PDF pages): [C15] Thm 1 p. 5, Cor. 1 p. 6;
[GJ22] (arXiv 2209.08544) abstract p. 1, p. 2, Thm 1 p. 4.

The domain is the boundary of EVERY NON-OBTUSE TRIANGLE with sides a ≥ b ≥ c
(hub task 389, `Family/Domain/TriangleBoundaryGeneral.lean` ), in the
canonical placement `canonTriangle a b c` (`Search/TriangleSides.lean`: the
shortest side on the first axis); the sides are
`realParam .sideA/.sideB/.sideC`. Two robots start together at a point of the
boundary; the deadline and the measure are `alg.shapeBound w.domain w.start`
(two triangles of different perimeters can have the same start); wireless,
goal `all`. The [C15] row (Thm 1: 3/2 + y, y the distance to the nearest
midpoint of an edge) is stated at the sides 1, 1, 1.

The [GJ22] rows ((a+b+c)/2, when the algorithm chooses the starting edge and
point): the upper bound is stated at the best start, the point of the shortest
side that halves the perimeter with the opposite vertex (Lemmas 15 and 18, pp.
19-20; `perimeterSplitPoint`, `realParam .startSplitOffset` = 0); the lower
bound is stated for each value of the sides and of `startSplitOffset`:
`RNeedsAt` groups the starts by this offset, so it is a statement per offset,
not per start point (two starts at the same distance from the splitting point
are not separated). Both rows are STATED ONLY; the instance a = b = c = 1 is
proved in `EvacuationRows/TriangleEquilateral.lean`. Obtuse triangles are
outside the model (an open question of the paper). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- its domain file is its own (`SEARCH_DOMAIN_FILES`), so it is not the model of
-- the old engine.
noncomputable def model_triangle_two_wireless : Model :=
  Assemble.Search.Compose.assemble axes_triangle_two_wireless familyGoal parts_triangle_two_wireless

end MobilityMatters.Survey.Evacuation.Models
