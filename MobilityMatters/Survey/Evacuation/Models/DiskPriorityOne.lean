module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_priority_one` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk, priority evacuation, queen and one
servant" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = disk`, `faults = none`, `goal = queen`,
`robots = two`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_disk_priority_one : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .queen
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Disk, priority
evacuation, queen and one servant" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_priority_one : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen.meaning
  budget := 0

/-- The **model** of the variant "Disk, priority evacuation, queen and one
servant" of the family `evacuation`: the queen, one distinguished robot,
reaches one of the exits (the other robots need not;
[Czyzowicz2018GodSaveQueen]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2018GodSaveQueen] and
[Georgiou2025WeightedDisk] and their Lean reading** (hub task 221, ruling of
19 Nov 2026): [Czyzowicz2018GodSaveQueen] (arXiv 1804.06011) abstract pp. 1-2,
§1.1 p. 2, Thms 3.1 and 4.1 (the survey's Thms 8 and 17 are the journal
numbering); [Georgiou2025WeightedDisk] abstract p. 1, Thm 1.

Unit disk, every robot starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24; `Exits.One` ), as in the sources
([Czyzowicz2018Priority] §1.1 p. 2; [Czyzowicz2018GodSaveQueen] §1.1 p. 2).
Deterministic, wireless communication (`Communication/Wireless.lean` l.
21-24). The score is the absolute time `alg.T` (EF2). No family-only field is
read (EF3: none).

Goal `queen` (`Family/Evacuation/Goal/Queen.lean` l. 26-29): the robot with
index `w.queen` is on the exit by `alg.T`; `everyRobot := false`, the servants
need not reach the exit, as in the sources ("The goal is for a distinguished
robot (the queen) to reach and evacuate from an exit ... The remaining n
robots (servants) ... are not required to reach the hidden exit",
[Czyzowicz2018Priority] abstract p. 1; [Czyzowicz2018GodSaveQueen] §1.1 p. 2).
The queen's index is shape (EF1), known to the strategy, as in the sources
([Czyzowicz2018Priority] p. 2, "a leader, known in advance";
[Czyzowicz2018GodSaveQueen] p. 2, "All servants are known to the queen by
their identities").

Speeds (N1): the survey records no `speeds`, so the family default `distinct`
is read (`Speeds/Distinct.lean` l. 24-25, `DistinctSpeeds` over `w.speeds` );
with goal `queen` the disk's speed range is `∀ i, v i = 1`
(`Family/Domain/Disk.lean` l. 26-27, `everyRobot` false), so every speed is 1,
as in the source ([Czyzowicz2018GodSaveQueen] p. 2, "have maximum speed 1").
Equivalent to `Speeds.Equal` by argument, not definitionally; the survey-data
correction `speeds: equal` is proposed (hub task 221).

Team: the queen and one servant (`robots := .two`).

Reception (N2): "Only the queen is required to be able to receive messages"
([Czyzowicz2018GodSaveQueen] p. 2); the engine's wireless lets every robot
receive. Upper rows of [Czyzowicz2018GodSaveQueen] are implied; its lower rows
transfer only if the argument does not use servants that cannot receive: not
checked.

[Georgiou2025WeightedDisk] is wireless with every agent informed, so its lower
row transfers without the reception caveat. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_priority_one familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_priority_one : Model :=
  Assemble.Search.Compose.assemble axes_disk_priority_one familyGoal parts_disk_priority_one

end MobilityMatters.Survey.Evacuation.Models
