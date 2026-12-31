module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_many_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Many face-to-face robots, disk" of the family
`evacuation`, as the survey records them: `domain = disk`, `faults = none`,
`speeds = equal`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_disk_many_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Many face-to-face
robots, disk" of the family `evacuation`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_disk_many_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Many face-to-face robots, disk" of the
family `evacuation`: every robot of the team reaches one of the exits
([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2014Evacuating] and their Lean reading** (hub
task 220, ruling of 19 Nov 2026): p. 1, Thm 8 p. 8 (Alg. A4: 3 + 2π/k, every k
>= 1), Thm 9 p. 8 (the abstract's lower bound 3 + 2π/k - O(k^-2); Thm 9 is
misprinted "three robots ... + O(k^-2)").

Unit disk, every robot starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ), as in
the sources ([Czyzowicz2014Evacuating] p. 1; [Leonardos2023Symmetric] p. 2).
Speed 1 for every robot (`Speeds/Equal.lean`), deterministic. Team: any k
(`robots := .any`), known to the strategy (EF1); no family-only field is read
(EF3: none).

Goal `all` (`Family/Evacuation/Goal/All.lean` l. 28-29): every non-faulty
robot is at the exit by `alg.T`, the sources' evacuation time (the time the
last (non-faulty) robot reaches the exit); the score is the absolute time
`alg.T` (EF2).

Faults: none (`faults := .none`, `Faults/None.lean` l. 22-28; budget 0), as in
[Czyzowicz2014Evacuating] (fault-free, p. 1).

Communication face to face (`Communication/F2f.lean` l. 22-23,
`Search.FaceToFace`: same point, same time), as in the sources. Under it
(engine finding SE-f2f-hop, D3; `CommOk`, `Compose.lean` l. 93-98) news
reaches a robot only from a robot that found the exit and which it meets
afterwards; nothing is relayed through a third robot. The f2f algorithms used
([Leonardos2023Symmetric] Alg. 2 p. 11; [Czyzowicz2014Evacuating] Alg. A4, Thm
8 p. 8) gather every robot at the centre at one time and need no relay; f2f
lower bounds hold a fortiori. The survey records no `communication` assumption
for this variant: f2f is the family default (`Core.lean` l. 427-433), so the
model reads f2f already (cosmetic survey-data note, batched with hub task
223). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_many_f2f familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_many_f2f : Model :=
  Assemble.Search.Compose.assemble axes_disk_many_f2f familyGoal parts_disk_many_f2f

end MobilityMatters.Survey.Evacuation.Models
