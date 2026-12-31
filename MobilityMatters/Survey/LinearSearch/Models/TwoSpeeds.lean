module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `two_speeds` of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Two robots of different speeds, both must
reach the target" of the family `linear-search`, as the survey records them:
`domain = line`, `emergence = present`, `faults = none`, `robots = two`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_two_speeds : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .evacuation
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["emergence"]

/-- The **meanings of the assumptions** of the variant "Two robots of
different speeds, both must reach the target" of the family `linear-search`:
one value file per assumption the assembler reads, the goal of the family, and
the fault budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two_speeds : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation.meaning
  budget := 0

/-- The **model** of the variant "Two robots of different speeds, both must
reach the target" of the family `linear-search`: a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bampas2019Speeds] and [Chrobak2015GroupSearch] and their
Lean reading** (hub task 279, 23 Nov 2026): FAITHFUL, one declared reading,
one row restated.

Robots: speeds 1 and 0 < v ≤ 1 (`speedRange` and the positive profile of the
distinct speeds), known (the speeds are in `SameShape`; `A*` uses v), the same
start, communication by meeting ([Bampas2019Speeds] p. 1-3; the model's f2f).

Goal and measure: CR = sup over |p| ≥ 1 of v·t/|p|, t the first time both
robots are at the target ([Bampas2019Speeds] p. 3-5): the model's goal asks
every robot to visit the target by `speedBound/v·|x|`, not simultaneously; the
optimum is the same, since the lower row proved under the weaker goal equals
CR(A*).

[Chrobak2015GroupSearch]'s bounds are raw times (Theorem 4, p. 11: 9d for s ≥
1/3), i.e. the ratio 9v here: its row is stated as 9v (hub task 279). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_two_speeds familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_two_speeds : Model :=
  Assemble.Search.Compose.assemble axes_two_speeds familyGoal parts_two_speeds

end MobilityMatters.Survey.LinearSearch.Models
