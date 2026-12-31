module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Three
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_three_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Three face-to-face robots, disk" of the
family `evacuation`, as the survey records them: `domain = disk`,
`faults = none`, `robots = three`, `speeds = equal`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_disk_three_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .three
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Three face-to-face
robots, disk" of the family `evacuation`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_disk_three_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Three.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Three face-to-face robots, disk" of the
family `evacuation`: every robot of the team reaches one of the exits
([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2014Evacuating] and their Lean reading** (hub
task 223, ruling of 19 Nov 2026): p. 1-3, Table 1 p. 3, Lemma 1 p. 6, Thm 5 p.
8 (lower bound 4.519; the printed α = 1.408 is a misprint for the root α ≈
1.4508 of απ/3 = 2 sin(απ/2), which gives 4.5192; the bound is correct), Thm 8
p. 9 (Alg. A4: 3 + 2π/k).

Unit disk, every robot starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ): "k
mobile robots inside a circular disk of unit radius ... the same (unit)
maximal speed and starting at the centre" ([Czyzowicz2014Evacuating] abstract
p. 1). Speed 1 for every robot (`Speeds/Equal.lean`), deterministic. Team:
three robots (`robots := .three`), labelled robots that may run different
algorithms ([Czyzowicz2014Evacuating] p. 3), one trajectory per robot index,
the team size known (EF1); no family-only field is read (EF3: none).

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
survey-data note, batched with hub task 220). Alg. A4 gathers every robot at
the centre at time 2 + 2π/k, so the finder meets every robot directly; f2f
lower bounds hold a fortiori. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_three_f2f familyGoal` of the old engine,
-- by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_three_f2f : Model :=
  Assemble.Search.Compose.assemble axes_disk_three_f2f familyGoal parts_disk_three_f2f

end MobilityMatters.Survey.Evacuation.Models
