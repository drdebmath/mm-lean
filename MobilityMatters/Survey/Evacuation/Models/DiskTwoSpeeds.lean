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
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `disk_two_speeds` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Disk, two wireless robots of different
speeds" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = disk`, `faults = none`, `robots = two`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_disk_two_speeds : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .two
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Disk, two wireless
robots of different speeds" of the family `evacuation`: one value file per
assumption the assembler reads, the goal of the family, and the fault budget
(the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_disk_two_speeds : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Disk.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "Disk, two wireless robots of different
speeds" of the family `evacuation`: every robot of the team reaches one of the
exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Lamprou2020Fast] and their Lean reading** (hub task 224,
ruling of 19 Nov 2026; printed pages, PDF = printed + 1): Def. 1 p. 2, Thm 5
p. 4 (Half-Chord, `s ≥ 2` ), Lemma 15 p. 11 (FES), Lemma 17 p. 13 (BES), §4.3
pp. 13-14 (Improved BES, Matlab), §5.1 p. 15, §5.3 and §6 p. 16.

Unit disk, both robots starting at the centre, one exit on the boundary,
unknown (`Family/Domain/Disk.lean` l. 24:
`DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0`; `Exits.One` ),
deterministic, two labelled robots (`robots := .two`), one trajectory per
robot index, the team size known (EF1); no family-only field is read (EF3:
none).

Speeds: "two robots starting at its center (the former with maximum speed s ≥
1 and the latter with maximum speed 1) ... communicate wirelessly" (Def. 1 p.
2): `speeds := .distinct` (`Speeds/Distinct.lean` l. 24, robot i moves at most
at the instance's `w.speeds i` ); with goal `all` the disk's speed range is
`v 0 = 1 ∧ 1 ≤ v 1 ∧ ∀ i ≥ 2, v i = 1` (`Family/Domain/Disk.lean` l. 26), so
robot 0 is the slow robot (speed 1) and robot 1 the fast robot,
`v = M.realParam (.speedOf 1)` (`Assemble/Search/Core.lean` l. 781). The
speeds are a datum of the instance, known to the strategy (EF1), as the source
assumes ("both known"). The survey records no `speeds` for this variant:
distinct is the axis default (`Core.lean` l. 243-246), so the model reads it
already (cosmetic survey-data note: `speeds: distinct` ).

Goal `all` (`Family/Evacuation/Goal/All.lean` l. 28-29): every robot visits
the exit at some time <= `alg.T`, the sources' evacuation time ("the time when
both robots reach the exit", [Czyzowicz2020FaceToFace] abstract p. 1); the
score is the absolute time `alg.T` (EF2). Sanity: walking to the circle and
once around it meets the goal with T = 1 + 2π; staying at the centre never
does.

Faults: none (`faults := .none`, `Faults/None.lean` l. 22-28; budget 0), as in
the sources (fault-free).

Communication wireless (`Communication/Wireless.lean` l. 21-24: instant
messages at any distance), as in Def. 1 p. 2.

Per-parameter rows are per slice: on the disk the score is the strategy's
constant `alg.T` (EF2) and `admits` fixes only the team, so a row in the speed
`v` is stated one value `v = V` at a time (`∀ V, … → RClaimAt … (fun w =>
M.realParam (.speedOf 1) w = V) …`; the lower row `RNeedsOn` of
`Framework/RealPerValue.lean` on the slice `v = V` ): one strategy for every
`v ≥ 2` would need `T ≤ HC(v)` for every `v`, while `HC(v) → 1`.

Numerical ranges: Half-Chord (Thm 5) is the upper row for `v ≥ 2`; for
`1 ≤ v < 2` the survey's best is BSP or Fast-Chord, whose bounds are computed
numerically ("we hereby provide bounds computed numerically", p. 10; Thm 13 p.
11), and is NOT STATED. The lower row (`v ≥ c`, `c ∈ [2.745, 2.755)` ) is the
FES bound of Lemma 15; it is analytic only from `c4.97 ≈ 4.9699` (Lemmas 15
and 17); on `[c2.75, c4.97)` it rests on the Improved BES bound computed in
Matlab on a grid of step 0.1 in `s` (§4.3), so the window for `c2.75` is the
paper's assertion, not a computed precision. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_disk_two_speeds familyGoal` of the old engine,
-- by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_disk_two_speeds : Model :=
  Assemble.Search.Compose.assemble axes_disk_two_speeds familyGoal parts_disk_two_speeds

end MobilityMatters.Survey.Evacuation.Models
