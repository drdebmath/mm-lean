module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Chauffeuring.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Chauffeuring.Models.Common

@[expose] public section

/-!
# The model of the variant `two` of the family `chauffeuring`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Chauffeuring.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Two exits" of the family `chauffeuring`, as
the survey records them: `exits = two`, `speeds = distinct`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 1`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_two : SearchAxes where
  communication := .f2f
  faults := .byzantine
  speeds := .distinct
  randomness := .deterministic
  domain := .any
  exits := .two
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Two exits" of the
family `chauffeuring`: one value file per assumption the assembler reads, the
goal of the family, and the fault budget (the split of the engine by
assumption, `scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Byzantine.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Any.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.Two.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Chauffeuring.Goal.meaning
  budget := 1

/-- The **model** of the variant "Two exits" of the family `chauffeuring`: a
robot carries the crashed robot to one of the exits
([Pattanayak2019Chauffeuring]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the record and of [Pattanayak2019Chauffeuring], and their
Lean reading** (hub task 130, coordinator ruling of 18 Nov 2026).

SOURCE: the record's formulation (one active robot, a crashed robot at an
unknown point of the unit disk, e >= 1 exits on the boundary, carrying speed
v' < v, competitive ratio) and its bounds 5 / 6.6 / 4 + 2π were supplied by
the catalogue owner; they are not in [Pattanayak2019Chauffeuring] (arXiv
1906.03024v1: two robots, wireless, one hidden exit, one crash at time w,
absolute evacuation time in (w, α), abstract p. 1, §2 pp. 2-3). The variant's
row is NOT STATED (reviewed table `RESULT_NOT_STATED` of
`scripts/formalize.py` ).

KNOWN DEFECTS of this model against the record (contract F1-F9; search-engine
findings EF1-EF3): F1/EF2 the score is the absolute time `alg.T`
(`Family/Chauffeuring/Goal.lean` l. 22-29), the label `competitiveRatio` is
not read; F2/EF1 the crashed robot's position is in the shape (`Core.lean` l.
720-734), so the strategy knows it from time 0; F3/EF3 nothing keeps the
crashed robot in the domain (`Family/Domain/Any.lean` l. 23-24), so rows are
false as generated; F4 `carrySpeed` is never read by the goal and 0 < v' < v
is not required; F5 the domain is any bounded convex set, not the unit disk;
F6 exits other than the hidden one need not be on the boundary (one, any), and
for two the separation `sep` is known; F7 the team is any k >= 1 robots with
one Byzantine fault and face-to-face communication (record: one active robot;
paper: two robots, wireless, one crash); F8 the robot is not made to learn the
exits at the boundary; F9 `movement := .oneWay` is inert.

The hand-written reading of the record, `Survey/Chauffeuring/Goal.lean`, is
not imported by this model. A faithful model waits for the source (planned hub
task 148). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_two familyGoal` of the old engine, by `rfl`
-- (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_two : Model :=
  Assemble.Search.Compose.assemble axes_two familyGoal parts_two

end MobilityMatters.Survey.Chauffeuring.Models
