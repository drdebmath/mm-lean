module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_two_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Two face-to-face robots, disk" of the family
`evacuation`, as the survey records them: `domain = disk`, `faults = none`,
`robots = two`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_disk_two_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Two face-to-face
robots, disk" of the family `evacuation`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_disk_two_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Two face-to-face robots, disk" of the family
`evacuation`: every robot of the team reaches one of the exits
([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2014Evacuating], [Czyzowicz2020FaceToFace],
[Brandt2017Collaboration] and [Disser2019Second] and their Lean reading** (hub
task 223, ruling of 19 Nov 2026): [Czyzowicz2014Evacuating] Thm 1 p. 5 (1 +
arccos(-1/3) + 2√2 ≈ 5.739), Thm 2 p. 5; [Czyzowicz2020FaceToFace] abstract p.
1, p. 3 (at most 5.628; at least 3 + π/6 + √3 ≈ 5.255);
[Brandt2017Collaboration] abstract p. 1 (5.625); [Disser2019Second] abstract
p. 1, p. 4 (5.6234). The [Brandt2017Collaboration] and [Disser2019Second]
bounds rest on numerical solutions ([Disser2019Second] p. 4), so their proofs
need certified numerics.

Unit disk, every robot starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ): "k
mobile robots inside a circular disk of unit radius ... the same (unit)
maximal speed and starting at the centre" ([Czyzowicz2014Evacuating] abstract
p. 1). Speed 1 for every robot (`Speeds/Equal.lean`), deterministic. Team: two
robots (`robots := .two`), labelled robots that may run different algorithms
([Czyzowicz2014Evacuating] p. 3), one trajectory per robot index, the team
size known (EF1); no family-only field is read (EF3: none).

Goal `all` (`Family/Evacuation/Goal/All.lean` l. 28-29): every robot visits
the exit at some time <= `alg.T`, the sources' evacuation time ("the time when
both robots reach the exit", [Czyzowicz2020FaceToFace] abstract p. 1); the
score is the absolute time `alg.T` (EF2). Sanity: walking to the circle and
once around it meets the goal with T = 1 + 2π; staying at the centre never
does.

Faults: none (`faults := .none`, `Faults/None.lean` l. 22-28; budget 0), as in
the sources (fault-free).

Communication face to face (`Communication/F2f.lean` l. 22-23,
`Search.FaceToFace`: same point, same time; [Czyzowicz2014Evacuating] p. 2,
"communication is possible between robots which arrive at the same point ...
at the same moment"). Engine finding SE-f2f-hop (D3; `CommOk`, `Compose.lean`
l. 93-98: no relay through a third robot) does not bind here. The survey
records no `communication` assumption for this variant: f2f is the family
default (`Core.lean` l. 427-433), so the model reads f2f already (cosmetic
survey-data note, batched with hub task 220). With two robots relay never
arises; f2f lower bounds hold a fortiori. The open question (close 5.255
against 5.6234; [Disser2019Second] p. 1, [Czyzowicz2020FaceToFace] p. 3) is
text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_two_f2f familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_two_f2f : Model :=
  Assemble.Search.Compose.assemble axes_disk_two_f2f familyGoal parts_disk_two_f2f

end MobilityMatters.Survey.Evacuation.Models
