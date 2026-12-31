module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `rays_two_sr_away_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "$m$ rays, a sender and a receiver, away, $d$
known" of the family `moving-target-search`, as the survey records them:
`communication = sr`, `direction = away`, `faults = none`,
`knowledge = distance`, `robots = two`, `speeds = equal`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_rays_two_sr_away_distance : MTAxes where
  randomness := .deterministic
  communication := .sr
  direction := .away
  domain := .rays
  faults := .none
  knowledge := .distance
  robots := .two
  speeds := .equal

/-- The **model** of the variant "$m$ rays, a sender and a receiver, away, $d$
known" of the family `moving-target-search`: both robots stand on the moving
target ([Jawhar2026Capturing]), scored by competitive ratio.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Jawhar2026Capturing] and their Lean reading** (hub task
288).

Domain and start (§1.3): two deterministic unit-speed robots start at the
common origin of a star of m ≥ 2 infinite rays. Time is continuous, with no
faults. The model fixes the team of two, gives it m (`SameKnown`), and
constrains the trajectories to `starPlane m`, with speed at most 1 and start
at the origin (`Admissible`).

Target (§1.3): the adversary chooses the ray and the initial distance d; the
target moves away at constant speed 0 ≤ u < 1, including a stationary target.
The model's u is the paper's v. `WellFormed` requires d ≥ 1; equation (1)
ranges over d > 0. The audited upper bounds use this normalisation: with fixed
exploration depths the ratio need not stay bounded as d tends to zero
(Algorithm 1), and the estimate in Theorem 2.3 contains a factor 1/d. The
Lemma 4.1 lower bound can use d = 1.

Knowledge (§1.3): NoSpeed: d known, u unknown (`knowledge := .distance`). The
ray is unknown; the direction away from the origin is fixed by the model.

Communication (§1.3): the sender can transmit wirelessly to the receiver, who
can communicate back only at co-location (`Search.SenderReceiver`). As in hub
task 286, the singleton `MTStrategy.senders` is fixed per strategy. Empty and
full sender sets reduce to face-to-face for two robots.

Information at a rendezvous: some source algorithms infer a meeting with the
target from the partner's absence (Algorithms 2–4). `CommOk` does not admit
this inference. For the paired-excursion strategies, the finder can finish the
scheduled return and inform the partner at the rendezvous; both leave to catch
the target at the time the later robot would have left alone.

Capture (§1.3, Theorem 2.1): both robots must be on the target at one time
(`Captured`), with no separate stopping condition. The ratio uses the deadline
`T w * optTime w`, where `optTime w = d/(1-u)` and `cost` reads the real
`T w`. -/
noncomputable def model_rays_two_sr_away_distance : Model :=
  assemble axes_rays_two_sr_away_distance familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
