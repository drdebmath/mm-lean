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
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `line_two_speeds_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Line, two face-to-face robots of different
speeds" of the family `evacuation`, as the survey records them:
`domain = line`, `faults = none`, `robots = two`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_line_two_speeds_f2f : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Line, two face-to-face
robots of different speeds" of the family `evacuation`: one value file per
assumption the assembler reads, the goal of the family, and the fault budget
(the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_line_two_speeds_f2f : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Line, two face-to-face robots of different
speeds" of the family `evacuation`: every robot of the team reaches one of the
exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bampas2019Speeds] and their Lean reading** (hub task
226, ruling of 19 Nov 2026; PDF pages): §1.2 pp. 3-4, §2 p. 5, Prop. 3.10, Thm
3.11, Cor. 3.2.

Line as above (start 0, |x| ≥ 1). Speeds distinct (`Family/Domain/Line.lean`
l. 27: `v 0 = 1 ∧ v 1 ≤ 1` ): "the speed of the faster robot is 1 and the
slower one is 0 < v ≤ 1" (§1.2 p. 3); robot 1 is the slow robot, v =
`M.realParam (.speedOf 1)`, known (EF1). The third conjunct (v ≤ 1/3 ∨ v ≥
1/3) is a tautology.

Measure: the deadline is `speedBound · |x| / min(v₀, v₁)` (`Goal/All.lean` l.
33-34, `Family/Evacuation.lean` l. 21-24), i.e. the measure is v·t/|x|,
exactly [Bampas2019Speeds]'s CR = sup v·t(A,p)/|p| (§2 p. 5). On the line the
cost is `alg.speedBound w.speeds`, so the per-v rows are per slice and do not
share the disk defect of hub tasks 224/225.

Goal `all`, communication face to face, as in the source (both robots must
reach the exit). The survey records neither `communication: f2f` nor
`speeds: distinct` for this variant (deferred: it would change the claims'
assumptions list). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_two_speeds_f2f familyGoal` of the old
-- engine, by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_two_speeds_f2f : Model :=
  Assemble.Search.Compose.assemble axes_line_two_speeds_f2f familyGoal parts_line_two_speeds_f2f

end MobilityMatters.Survey.Evacuation.Models
