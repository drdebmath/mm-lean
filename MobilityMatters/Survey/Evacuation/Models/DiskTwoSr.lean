module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr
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
# The model of the variant `disk_two_sr` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Two robots with asymmetric communication,
disk" of the family `evacuation`, as the survey records them:
`communication = sr`, `domain = disk`, `faults = none`, `robots = two`,
`speeds = equal`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_disk_two_sr : SearchAxes where
  communication := .sr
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

/-- The **meanings of the assumptions** of the variant "Two robots with
asymmetric communication, disk" of the family `evacuation`: one value file per
assumption the assembler reads, the goal of the family, and the fault budget
(the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_two_sr : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Sr.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Two robots with asymmetric communication,
disk" of the family `evacuation`: every robot of the team reaches one of the
exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Georgiou2022Asymmetric] and their Lean reading** (hub
task 224, ruling of 19 Nov 2026; PDF pages): abstract p. 1, §1.4 p. 4, Thm 4
p. 4 (time 2 + π), Algorithm 1 p. 6, Thm 12 pp. 12-15 (proof pp. 13-15), §4 p.
15.

Unit disk, both robots starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ),
deterministic, two labelled robots (`robots := .two`), one trajectory per
robot index, the team size known (EF1); no family-only field is read (EF3:
none).

Speed 1 for every robot (`Speeds/Equal.lean`: `EqualSpeeds`, every robot moves
at most at speed 1), as in the source; Algorithm 1 moves the Sender slower
than 1, which `SpeedBounded 1` admits.

Goal `all` (`Family/Evacuation/Goal/All.lean` l. 28-29): every robot visits
the exit at some time <= `alg.T`, the sources' evacuation time ("the time when
both robots reach the exit", [Czyzowicz2020FaceToFace] abstract p. 1); the
score is the absolute time `alg.T` (EF2). Sanity: walking to the circle and
once around it meets the goal with T = 1 + 2π; staying at the centre never
does.

Faults: none (`faults := .none`, `Faults/None.lean` l. 22-28; budget 0), as in
the sources (fault-free).

Communication sender/receiver (`Communication/Sr.lean` l. 23-24,
`Search.SenderReceiver`
`S γ j i s t := FaceToFace γ j i s t ∨ (j ∈ S ∧ i ∉ S ∧ s ≤ t)`,
`Search/Domains.lean` l. 51-52): "one of the robots is a Sender and can only
send wirelessly at any distance, while the other is a Receiver ... both robots
can exchange messages when they are co-located" (abstract p. 1). The set of
the senders `S = alg.senders` belongs to the strategy (`Core.lean` l.
655-668). With two robots `S = ∅` or `S` = both reduce to face to face, and
`S = {0}` or `{1}` is exactly the paper's model, so every choice is at most as
strong as SR: FAITHFUL for two robots (not for larger teams, not used here).
`FaceToFace.senderReceiver` and `SenderReceiver.wireless`
(`Search/Domains.lean` l. 58-62) place SR between f2f and wireless.

Lower row: Thm 12 is strict for every algorithm ("there is no evacuation
algorithm in the SR model whose evacuation time is equal to the optimal
evacuation time in the WiFi model", §1.4 p. 4); the non-strict
`RNeeds M (1 + 2π/3 + √3)` follows from the wireless bound of
[Czyzowicz2014Evacuating] Thm 4 by `SenderReceiver.wireless`. Since hub task
386 (25 Nov 2026) the row states the strictness,
`RNeeds.strict M (1 + 2π/3 + √3)` (`Framework/RealStrict.lean`), and is STATED
ONLY: the non-strict transfer stays as the lemma
`EvacuationRows.DiskLower.Georgiou2022Asymmetric_disk_two_sr_lower`. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_two_sr familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_two_sr : Model :=
  Assemble.Search.Compose.assemble axes_disk_two_sr familyGoal parts_disk_two_sr

end MobilityMatters.Survey.Evacuation.Models
