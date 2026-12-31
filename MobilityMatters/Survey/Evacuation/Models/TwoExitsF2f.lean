module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `two_exits_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Two robots, two exits, face-to-face" of the
family `evacuation`, as the survey records them: `domain = disk`,
`exits = two`, `faults = none`, `robots = two`, `speeds = equal`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_two_exits_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .two
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Two robots, two exits,
face-to-face" of the family `evacuation`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_two_exits_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.Two.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Two robots, two exits, face-to-face" of the
family `evacuation`: every robot of the team reaches one of the exits
([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Pattanayak2018TwoExits] (arXiv 1708.03792v1, ICDCN 2018)
and their Lean reading** (hub task 231, ruling of 19 Nov 2026; PDF pages).

Unit disk, both robots at the centre ("initially located at the center of a
unit disk", abstract p. 1), speed 1 (§2.1 p. 2), two unlabeled exits on the
perimeter (`Exits/Two.lean` l. 22: `∀ x ∈ w.exits, exitOn w x` ), goal `all`,
measure the absolute evacuation time `alg.T` ("the time needed for the last
robot to exit", p. 1; EF2). The separation is known ("The distance between two
exits along the perimeter d is given", abstract p. 1; EF1). The paper's d is
the smaller ARC; the model's `sep` is the CHORD (`Exits/Two.lean` l. 23, sep =
2 sin(d/2)), and the rows read the supremum over every d (the paper's bounds
are per d, Thm 4 p. 8).

Face to face; two robots, so SE-f2f-hop does not bind. The source has no f2f
upper bound (Thms 2-3 pp. 6-7 assert agreement; §5.2 simulates; §6: not close
to optimal), so the result and the time optimality are NOT STATED. The lower
row 1 + π/2 is PROVED in the model (antipodal exits, sep = 2) but is not the
source's: Thm 4 p. 8 gives 1 + sin d, 1 + √3 or 3 per d (survey data:
re-attribute; drop "oblivious robots", the robots compute, §2.1). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_two_exits_f2f familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_two_exits_f2f : Model :=
  Assemble.Search.Compose.assemble axes_two_exits_f2f familyGoal parts_two_exits_f2f

end MobilityMatters.Survey.Evacuation.Models
