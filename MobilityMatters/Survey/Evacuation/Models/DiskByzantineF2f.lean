module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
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
# The model of the variant `disk_byzantine_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk, $k$ face-to-face robots, $f$ Byzantine"
of the family `evacuation`, as the survey records them: `communication = f2f`,
`domain = disk`, `faults = byzantine`, `speeds = equal`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 1`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_disk_byzantine_f2f : SearchAxes where
  communication := .f2f
  faults := .byzantine
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide
  written := ["communication", "faults"]

/-- The **meanings of the assumptions** of the variant "Disk, $k$ face-to-face
robots, $f$ Byzantine" of the family `evacuation`: one value file per
assumption the assembler reads, the goal of the family, and the fault budget
(the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_byzantine_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Byzantine.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 1

/-- The **model** of the variant "Disk, $k$ face-to-face robots, $f$
Byzantine" of the family `evacuation`: every robot of the team reaches one of
the exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Leonardos2023Symmetric], [Behrouz2025Byzantine],
[Georgiou2023OptimalCircle] and [Czyzowicz2014Evacuating] and their Lean
reading** (hub task 219, ruling of 19 Nov 2026): [Leonardos2023Symmetric] §1.1
p. 2, Thm 3 p. 4, Thm 6 p. 12; [Behrouz2025Byzantine] p. 2, Thm 1 p. 8, Thm 2
pp. 10-11; [Georgiou2023OptimalCircle] §1.1.2-1.1.3 p. 2, Thm 1 and Cor. 1 p.
3; [Czyzowicz2014Evacuating] p. 1.

Unit disk, every robot starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ), as in
the sources ("starting position ... the center of a unit radius disk. The exit
is located at the perimeter", [Leonardos2023Symmetric] p. 2). Speed 1 for
every robot (`Speeds/Equal.lean`), deterministic. Team: any k (`robots :=
.any`), known to the strategy (EF1; [Behrouz2025Byzantine] p. 2: the robots
know n and f); the rows quantify k >= 2 ([Leonardos2023Symmetric] p. 4, n >
1). Which robots are faulty and their claims are hidden by
`SameShapeUpToFaults` (`Core.lean` l. 730; EF1: no shape leak); no family-only
field is read (EF3: none).

Goal `all` (`Family/Evacuation/Goal/All.lean` l. 28-29): every non-faulty
robot is at the exit by `alg.T`, the sources' time until all non-faulty robots
reach the exit ([Leonardos2023Symmetric] p. 2); the score is the absolute time
`alg.T` (EF2).

Faults (engine finding SE-fault-motion): a Byzantine robot follows the
strategy's trajectory `alg.γ` and lies only in its messages (`message`,
`Faults/Byzantine.lean` l. 25-29; news = a difference of messages, l. 34-35).
A RESTRICTION of the sources' adversary (a Byzantine robot "can alter its
trajectory", [Leonardos2023Symmetric] p. 2; [Georgiou2023OptimalCircle] §1.1.3
p. 2): upper rows certify only the weaker adversary; the lower rows
([Georgiou2023OptimalCircle] Thm 1 crash bound, [Czyzowicz2014Evacuating]
fault-free bound) use robots that are silent or absent, which the model
admits, so they transfer. Budget f = 1 (SE-budget, `faultsBudget := 1`,
`WellFormed` `w.faulty.card ≤ P.budget`, `Compose.lean` l. 85-87): the f = 2
bounds of [Leonardos2023Symmetric] and the general-f rows of
[Behrouz2025Byzantine] are not stated (`RESULT_NOT_STATED`, hub task 219).

Communication face to face (`Communication/F2f.lean` l. 22-23,
`Search.FaceToFace`: same point, same time), as in the sources. Under it
(engine finding SE-f2f-hop, `CommOk`, `Compose.lean` l. 93-98) news reaches a
robot only from a robot whose own message differs and which it meets
afterwards; nothing is relayed through a third robot. The f2f algorithms of
[Leonardos2023Symmetric] Alg. 3 (p. 12) and [Behrouz2025Byzantine] Alg. 2 (p.
10) gather every robot at the centre at one time and need no relay; f2f lower
bounds hold a fortiori. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_byzantine_f2f familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_byzantine_f2f : Model :=
  Assemble.Search.Compose.assemble axes_disk_byzantine_f2f familyGoal parts_disk_byzantine_f2f

end MobilityMatters.Survey.Evacuation.Models
