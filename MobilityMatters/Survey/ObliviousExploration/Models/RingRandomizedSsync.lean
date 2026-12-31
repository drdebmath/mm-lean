module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_randomized_ssync` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, probabilistic, SSYNC, terminating" of
the family `oblivious-exploration`, as the survey records them:
`algorithm = randomized`, `direction = undirected`, `dynamics = static`,
`goal = terminating`, `scheduler = ssync`, `topology = ring`. The axes the
variant does not record are the defaults of the family. The **crash budget**
of the variant is `f = 0`: the number of robots that may crash is a parameter
of the variant and not of the instance. The **start policy** is `towerFree`
(S5). -/
def axes_ring_randomized_ssync : GraphRobotAxes where
  scheduler := .ssync
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .terminating
  topology := .ring
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, probabilistic, SSYNC, terminating" of
the family `oblivious-exploration`: the robots flip coins, and from every
start without towers, against every adaptive SSYNC strategy, the fair runs
visit every node and stop for good with probability 1
([Devismes2013Probabilistic], [Devismes2010Small]). -/
def goal_ring_randomized_ssync : GraphRobotGoal where
  family := .obliviousExploration
  goal := .terminating
  measure := .robotsAndMoves

/-- The **model** of the variant "Rings, probabilistic, SSYNC, terminating" of
the family `oblivious-exploration`: the robots flip coins, and from every
start without towers, against every adaptive SSYNC strategy, the fair runs
visit every node and stop for good with probability 1
([Devismes2013Probabilistic], [Devismes2010Small]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Devismes2013Probabilistic] and [Devismes2010Small] and
their Lean reading** (hub task 829; engine
`Assemble/GraphRobots/RingRandomized.lean`, accepted in the ruling of 8 Dec
2026). The value `algorithm = randomized` is implemented by the routed engine
of `VARIANT_MODELS`, listed in `ROUTED_IMPLEMENTS`.

Atomic Look-Compute-Move cycles of anonymous oblivious robots without a common
orientation; the view reads the exact multiplicity of every node of the ring
in the orientation the adversary chooses (RR-6838 §2 p. 5). The weak
multiplicity of [Devismes2010Small] is not a separate model: its programs are
programs of this one, so its upper bound holds here and the lower bound over
exact counts implies the weak one.

Coins: each activation reads a fresh independent stream of fair bits (`compute
: RingView n → Bits → RingStep`, measurable in the bits); the law of the coins
is `Measure.infinitePi` over the activations. The adversary is an adaptive
strategy that chooses the activated set and the orientations from the
configurations so far, before the bits of the round (non-clairvoyant).

Goal: for every start without towers and every strategy, the event "the run is
SSYNC-fair implies every node is visited and the configuration is eventually
constant" has probability 1 (fairness inside the event, as the source's
predicate on computations, RR-6838 p. 6). Admitted on the rings with
`0 < k < n`. -/
noncomputable def model_ring_randomized_ssync : Model :=
  Assemble.GraphRobots.RingRandomized.assemble axes_ring_randomized_ssync goal_ring_randomized_ssync

end MobilityMatters.Survey.ObliviousExploration.Models
