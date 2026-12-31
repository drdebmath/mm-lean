module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_randomized` of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "One randomized robot on a line" of the family
`linear-search`, as the survey records them: `algorithm = randomized`,
`domain = line`, `emergence = present`, `faults = none`, `goal = search`,
`robots = one`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_line_randomized : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .randomized
  domain := .line
  exits := .one
  goal := .search
  robots := .one
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["emergence"]

/-- The **meanings of the assumptions** of the variant "One randomized robot
on a line" of the family `linear-search`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_line_randomized : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Randomized.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.One.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search.meaning
  budget := 0

/-- The **model** of the variant "One randomized robot on a line" of the
family `linear-search`: a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Kao1996Randomized] and their Lean reading** (hub task
278, 20 Nov 2026): FAITHFUL, two declared readings.

Ratio: E[cost(R, g)] ≤ c·dist(g) + d for every goal g fixed before the coins
(§2, eq. (1), p. 4; oblivious adversary): the model has d = 0 (upper row
stronger, lower row a fortiori).

Randomisation: a random permutation and a continuous random initial distance
(p. 6): the model's randomised strategies are finite mixtures
(`SearchDistribution.support` is a list); SmartCow on 2N grid outcomes meets ≤
4.591127 < 4.5912, and the lower row (Thm 4.1, Yao's principle, p. 10)
quantifies over fewer strategies (a fortiori). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_randomized familyGoal` of the old engine,
-- by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_randomized : Model :=
  Assemble.Search.Compose.assemble axes_line_randomized familyGoal parts_line_randomized

end MobilityMatters.Survey.LinearSearch.Models
