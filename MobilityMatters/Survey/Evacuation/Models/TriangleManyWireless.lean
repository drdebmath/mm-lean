module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Triangle
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `triangle_many_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Triangle, any number of wireless robots at
the centroid" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = triangle`, `faults = none`,
`speeds = equal`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_triangle_many_wireless : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .triangle
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Triangle, any number
of wireless robots at the centroid" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_triangle_many_wireless : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Triangle.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Triangle, any number of wireless robots at
the centroid" of the family `evacuation`: every robot of the team reaches one
of the exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2015Wireless] and [Bagheri2019Triangles] and
their Lean reading** (hub task 230, ruling of 19 Nov 2026; PDF pages): [C15]
§2.3, Thm 5 p. 10; [BNO19] (arXiv 1908.07315) abstract p. 1, §1 p. 2, Thm 5.2
p. 24.

Unit equilateral triangle, k robots at the centroid
(`Family/Domain/Triangle.lean` l. 22-24), one exit on the boundary, absolute
time `alg.T` (EF2), wireless, goal `all`. Upper row 1 + √3/3 + 3/k for every k
≥ 2 ([C15] Thm 5); lower row 1 + √3/3 for every k ([C15] Thm 5).

[BNO19] Thm 5.2: for 0 < r < 1, k = 6 + 2⌈1/r − 1⌉ agents of communication
range r evacuate in the optimal time 1 + √3/3; wireless is the case r = 1 (p.
2) and can do everything range-r agents can, so any r ∈ (1/2, 1) gives k = 8
and the row is read for k ≥ 8. Thm 5.2 gives only the even teams 8, 10, 12, …;
odd k ≥ 9 follow because an extra wireless robot can shadow another and exit
with it (the audit's argument, not stated in [BNO19]; in Lean, robot i runs
explorer i mod 6, `EvacuationRows/TriangleSix.lean` l. 190). The survey's "6
suffice at range 1" (extended [C15]) is text only; k = 3..7 is the open
question. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_triangle_many_wireless familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_triangle_many_wireless : Model :=
  Assemble.Search.Compose.assemble axes_triangle_many_wireless familyGoal parts_triangle_many_wireless

end MobilityMatters.Survey.Evacuation.Models
