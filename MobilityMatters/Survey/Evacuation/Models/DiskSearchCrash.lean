module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Search
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_search_crash` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk search, $k$ wireless robots, $f$ crash
faults" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = disk`, `faults = crash`,
`goal = search`, `speeds = equal`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 1`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_disk_search_crash : SearchAxes where
  communication := .wireless
  faults := .crash
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .search
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Disk search, $k$
wireless robots, $f$ crash faults" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_search_crash : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Crash.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Search.meaning
  budget := 1

/-- The **model** of the variant "Disk search, $k$ wireless robots, $f$ crash
faults" of the family `evacuation`: a robot that is not faulty reaches the
exit ([Georgiou2023OptimalCircle]), scored by the **search time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Georgiou2023OptimalCircle] and their Lean reading** (hub
task 222, ruling of 19 Nov 2026): §1.1.3-1.1.4 p. 2, Thms 1-2 p. 3.

Unit disk, every robot starting at the centre (`Goal.commonStart`), speed 1,
deterministic, wireless communication (instant messages); one exit on the
boundary, unknown. The score is the absolute time `alg.T` (engine finding
EF2). The faulty set and the lies are hidden from the strategy by
`SameShapeUpToFaults` (EF1: no shape leak); no family-only field is read (EF3:
none).

Goal `search` (`Family/Evacuation/Goal/Search.lean` l. 25-26): some non-faulty
robot is at the exit by `alg.T`. The other robots need not reach it. The
certification clause of [Georgiou2023OptimalCircle] §1.1.4 p. 2 ("the rest of
the agents ... can be convinced (provably) of the (correct) location of the
exit") is NOT MODELLED (engine finding SE-search-cert): equivalent under crash
faults with wireless messages ([G23] Thm 2 proof p. 3), strictly weaker under
Byzantine faults.

Faults (engine finding SE-fault-motion): a faulty robot follows the strategy's
trajectory `alg.γ`; a Byzantine robot lies only in its messages (`w.lies`,
`Faults/Byzantine.lean` l. 25-29), a crash-faulty robot never reports, from
time 0, while still moving (`Faults/Crash.lean`). EXACT for
[Czyzowicz2017Faulty] (p. 159-160: a crash robot "moves like a non-faulty
robot"; a Byzantine robot fails to report or makes malicious claims). A
RESTRICTION of the [Georgiou2023OptimalCircle] adversary (§1.1.3 p. 2: a
Byzantine robot "may alter its trajectory", a crashed robot may stop at any
time): upper rows certify only the weaker adversary; the lower rows use robots
silent from the start (Thm 1 p. 3), which the model admits. Budget f = 1
(SE-budget, `faultsBudget := 1` ): rows for general f are stated at f = 1
only.

The variant's title says "$f$ crash faults", but the budget is 1: the rows are
Thm 2 (upper, 1 + 2π(f+1)/k) and Thm 1 (lower) at f = 1, team k >= 2; the goal
is faithful here (crash plus wireless). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_search_crash familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_search_crash : Model :=
  Assemble.Search.Compose.assemble axes_disk_search_crash familyGoal parts_disk_search_crash

end MobilityMatters.Survey.Evacuation.Models
