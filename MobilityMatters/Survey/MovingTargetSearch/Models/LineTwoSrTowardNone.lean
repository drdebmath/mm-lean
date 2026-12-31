module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_two_sr_toward_none` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "Line, a sender and a receiver, toward,
nothing known" of the family `moving-target-search`, as the survey records
them: `communication = sr`, `direction = toward`, `domain = line`,
`faults = none`, `knowledge = none`, `robots = two`, `speeds = equal`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_line_two_sr_toward_none : MTAxes where
  randomness := .deterministic
  communication := .sr
  direction := .toward
  domain := .line
  faults := .none
  knowledge := .none
  robots := .two
  speeds := .equal

/-- The **model** of the variant "Line, a sender and a receiver, toward,
nothing known" of the family `moving-target-search`: every robot stands on the
moving target ([Coleman2022Line]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Jawhar2025Linear] and their Lean reading** (hub task
287, 23 Nov 2026).

Domain and start: two robots start at the origin of the line
([Jawhar2025Linear] §1.1): `Admissible` (`Assemble/MovingTarget.lean`). The
target starts at distance d and moves at a constant speed u in a fixed
direction ([Jawhar2025Linear] §1.1): `targetDist`; toward the origin with u ≥
0, passing it and going on. The model also requires d ≥ 1 (`WellFormed`),
which §1.1 does not state; the rows read ratios that do not depend on the
scale.

Capture: the target is captured "only when both robots are co-located with it"
([Jawhar2025Linear], abstract): `Captured`, every robot on the target at one
time. Measure: the competitive ratio, the capture time divided by d/(1+u)
(`optTime`).

Communication: one robot, the sender S, also sends wirelessly to the receiver
R, and "S and R can't switch roles" ([Jawhar2025Linear] §1.1):
`communication := .sr`, `Search.SenderReceiver` with the sender set
`MTStrategy.senders` fixed per strategy, not per instance. For two robots S =
{0} or {1} is the paper's model; S = ∅ or both robots give plain face-to-face
communication (weaker), so no admitted strategy communicates more than the
paper's.

Knowledge: `knowledge := .none`: neither d nor u known ("NoKnowledge");
`SameKnown .none` equates neither; the direction of the target is known in
every variant ([Jawhar2025Linear] §1). After a robot has met the target, or
learned of a meeting through the communication model, `CommOk` no longer
constrains its trajectory, so it may use the whole instance; harmless here:
the rows of the variant use waiting at the origin or the reviewed reading in
which the adversary chooses u (the reading `adversary` of
`REAL_PARAM_VARIANTS` ).

Faults: none; deterministic robots. The number of turns, which
[Jawhar2025Linear] counts, is read by no row and is not modelled. -/
noncomputable def model_line_two_sr_toward_none : Model :=
  assemble axes_line_two_sr_toward_none familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
