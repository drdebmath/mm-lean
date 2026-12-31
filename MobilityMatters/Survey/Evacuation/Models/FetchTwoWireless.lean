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
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Fetch
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `fetch_two_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk, search-and-fetch, two wireless robots"
of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = disk`, `faults = none`, `goal = fetch`,
`robots = two`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_fetch_two_wireless : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .fetch
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Disk,
search-and-fetch, two wireless robots" of the family `evacuation`: one value
file per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fetch_two_wireless : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Fetch.meaning
  budget := 0

/-- The **model** of the variant "Disk, search-and-fetch, two wireless robots"
of the family `evacuation`: one robot reaches the treasure and then one of the
exits ([Georgiou2019SearchFetch]), scored by the time at which it reaches the
exit.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_fetch_two_wireless familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_fetch_two_wireless : Model :=
  Assemble.Search.Compose.assemble axes_fetch_two_wireless familyGoal parts_fetch_two_wireless

end MobilityMatters.Survey.Evacuation.Models
