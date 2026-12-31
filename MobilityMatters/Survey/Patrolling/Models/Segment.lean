module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Segment
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.TwoWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Patrolling.Models.Common

@[expose] public section

/-!
# The model of the variant `segment` of the family `patrolling`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Patrolling.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Open fence, distinct speeds" of the family
`patrolling`, as the survey records them: `domain = segment`, `faults = none`,
`movement = two-way`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_segment : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .distinct
  randomness := .deterministic
  domain := .segment
  exits := .one
  goal := .all
  robots := .any
  movement := .twoWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Open fence, distinct
speeds" of the family `patrolling`: one value file per assumption the
assembler reads, the goal of the family, and the fault budget (the split of
the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_segment : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Distinct.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Segment.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.TwoWay.meaning
  goal := Assemble.Search.Assumptions.Family.Patrolling.Goal.meaning
  budget := 0

/-- The **model** of the variant "Open fence, distinct speeds" of the family
`patrolling`: the robots patrol the fence ([Czyzowicz2011Patrolling]), scored
by the **idle time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2011Patrolling], [Kawamura2015Fence] and
[Haeupler2019Optimal] and their Lean reading** (hub task 304, contract of 19
Nov 2026, approved; FAITHFUL, no model change).

Domain: a segment [0, L] that is the fence ([Czyzowicz2011Patrolling] Def. 1
p.702): `Domain/Segment` (domain = fence = segmentPlane L).

Robots: k robots with known distinct maximum speeds v_i > 0, |a_i(t+e) -
a_i(t)| <= v_i e (eq. (1) p.702; [Kawamura2015Fence] p.2): `Speeds/Distinct`,
SpeedBounded in the Euclidean distance; two-way movement (`Movement/TwoWay`).

Start and schedule: each robot starts anywhere on the fence chosen by the
strategy (A1 step 2 p.705: "any point of s_i"; `Goal.startOk` ), and the
schedule is fixed in advance from L, k and the speeds (the sources' offline
setting; shape fields).

Goal: idle time T, every point visited in every window [s, s+T]
([Czyzowicz2011Patrolling] Def. 2 pp.702-3; [Kawamura2015Fence] "covers" p.2):
`Idle` (Search/Domains.lean l.201) with T = the strategy's declared
`fenceBound(L, k, v)` (Goal.lean l.28-29, Compose.lean l.124), so the real
cost is the verified idle time. Closed vs half-open windows give the same
infimum.

Communication, faults, randomness: none in the sources; the engine's labels
(f2f, no faults, deterministic) are inert.

Sanity (scratch, hub task 304): the partition strategy solves the unit segment
(S1); the partition declaring idle 0 does not (S2, by Theorem 2.1,
`HaeuplerLower.idle_ge` ).

Rows: Czyzowicz2011Patrolling_segment_0 (Prop. 1) and
lb_Haeupler2019Optimal_segment_1 / optimal_time_segment (Thm 2.1, lower half)
PROVED; Kawamura2015Fence_segment_1 (Thms 3-4, k = 2, 3) restated as RNeedsAt,
STATED ONLY; results 2-4 and the open question NOT STATED. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemblePatrol axes_segment familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_segment : Model :=
  Assemble.Search.Compose.assemble axes_segment familyGoal parts_segment

end MobilityMatters.Survey.Patrolling.Models
