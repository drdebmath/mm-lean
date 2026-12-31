module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `line_weighted_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Line, weighted evacuation of two face-to-face
robots" of the family `evacuation`, as the survey records them:
`communication = f2f`, `domain = line`, `faults = none`, `goal = weighted`,
`robots = two`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_line_weighted_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .weighted
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["communication"]

/-- The **meanings of the assumptions** of the variant "Line, weighted
evacuation of two face-to-face robots" of the family `evacuation`: one value
file per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_line_weighted_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted.meaning
  budget := 0

/-- The **model** of the variant "Line, weighted evacuation of two
face-to-face robots" of the family `evacuation`: the light and the heavy robot
both reach an exit and stay there ([Georgiou2023WeightedLine],
[Georgiou2025WeightedDisk]), scored by the **weighted average of their two
times**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Georgiou2023WeightedLine] and their Lean reading** (hub
task 227, ruling of 19 Nov 2026; PDF pages): Def. 2.1 and (1) pp. 3-4, Lemma
4.9, Thm 4.10 pp. 12-13, Thm 3.6.

Cost sup (t₁ + w·t₂)/((1+w)|I|), weight 1 for the light and w ≥ 1 for the
heavy robot, t_i the time from which robot i stays at I; the model's
`Goal/Weighted.lean` l. 27-30 ((t₁ + W·t₂)/(1+W) ≤ T·|x|, robot 1 heavy, W ≥
1, both stay) is the same. Identities and w known (p. 4; EF1). Face to face,
two robots (SE-f2f-hop does not bind).

The upper row is the uniform 4+2√2 (Lemma 4.9 with b = √2+1, Thm 4.10); the
w-dependent values down to 6.60258 (Thms 4.12-4.14, numerical) are NOT STATED.
The lower row RNeedsAt bounds the worst W only, weaker than the per-weight Thm
3.6 (follow-up hub task 387). Side note: Thm 4.13's 6.82843 at b₀ = 2.48417 is
R(1, √2+1); R(1, 2.48417) ≈ 6.8317. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_weighted_f2f familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_weighted_f2f : Model :=
  Assemble.Search.Compose.assemble axes_line_weighted_f2f familyGoal parts_line_weighted_f2f

end MobilityMatters.Survey.Evacuation.Models
