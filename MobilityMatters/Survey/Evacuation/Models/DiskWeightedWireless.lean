module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_weighted_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk, weighted evacuation of two wireless
robots" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = disk`, `faults = none`,
`goal = weighted`, `robots = two`, `speeds = equal`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_disk_weighted_wireless : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .weighted
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Disk, weighted
evacuation of two wireless robots" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_weighted_wireless : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted.meaning
  budget := 0

/-- The **model** of the variant "Disk, weighted evacuation of two wireless
robots" of the family `evacuation`: the light and the heavy robot both reach
an exit and stay there ([Georgiou2023WeightedLine],
[Georgiou2025WeightedDisk]), scored by the **weighted average of their two
times**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Georgiou2025WeightedDisk] and their Lean reading** (hub
task 225, ruling of 19 Nov 2026; PDF pages): §2.1-2.2 pp. 5-6, Lemmas 5-8, Thm
2 pp. 12-17.

Cost (p·T0 + T1)/(p+1), p ∈ [0,1], A1 heavier; the model reads W = 1/p ≥ 1
(`weightOk`, `Goal/Weighted.lean` l. 31), robot 1 heavy, weighted time (t0 +
W·t1)/(1+W) (`Search/DomainsExtra.lean` l. 66); p = 0 (priority) is its own
variant. W is known (EF1; the source's cost function is known, p. 4).

Rows in W are read one value at a time (SE-per-slice): on the disk the measure
is the strategy's constant `alg.T`. The upper row is the (π,0)-Detour bound of
Lemma 6, which holds for every W ≥ 1 and is the best known only for W ≤ 1/w0 ≈
21.8861 (Lemma 5).

The lower rows RNeeds / RNeedsAt bound the worst W, true but weaker than
[Georgiou2025WeightedDisk]'s per-weight bounds (follow-up hub task 387). Thm 2
/ Lemma 8 are computer-assisted (LP on a grid of step 0.001 in w; the closed
form equals the minimum only for w ≤ 0.8, p. 17). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_weighted_wireless familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_weighted_wireless : Model :=
  Assemble.Search.Compose.assemble axes_disk_weighted_wireless familyGoal parts_disk_weighted_wireless

end MobilityMatters.Survey.Evacuation.Models
