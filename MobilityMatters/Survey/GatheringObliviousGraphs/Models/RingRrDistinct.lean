module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam
public import MobilityMatters.Assemble.ObliviousCompleteGathering
public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `ring_rr_distinct` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The class of Theorem V.1 (DISTINCT GATHERING)**: the start is not three robots on
three consecutive nodes (Theorem III.2 ii), nor the full ring of four or of five nodes
(Lemmas III.2, III.3). -/
def solvableStart_ring_rr_distinct (w : TeamRingInstance) : Prop :=
  ¬ onThreeConsecutive w.start ∧
    ¬ ((w.ring.n = 4 ∨ w.ring.n = 5) ∧ everyNodeOccupied w.start)

/-- **The unsolvable starts of DISTINCT GATHERING** under round robin (hub task 269): three
robots on three consecutive nodes, for every `n` ([Navarra2025Oblivious] Theorem III.2 ii
p.3), or the full ring of four or of five nodes (Lemmas III.2, III.3 p.6); by Definition III.3
p.3, for any algorithm some round-robin order makes the gathering impossible from such a
start.  The complement of `solvableStart_ring_rr_distinct`.  Inhabited: the 3-ring with robot
`j` on node `j` (`RingRRDistinct.ring3`). -/
def unsolvableStart_ring_rr_distinct (w : TeamRingInstance) : Prop :=
  onThreeConsecutive w.start ∨ ((w.ring.n = 4 ∨ w.ring.n = 5) ∧ everyNodeOccupied w.start)

/-- The **axes** of the variant "Rings, round robin, one robot per node at the
start" of the family `gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = dispersed`, `multiplicity = none`, `network = ring`,
`order = round-robin`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_ring_rr_distinct : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .dispersed
  multiplicity := .none
  network := .ring
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Rings, round robin, one robot per node at
the start" of the family `gathering-oblivious-graphs`: from some round on,
every robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2025Oblivious] and their Lean reading** (hub task
269, coordinator ruling of 23 Nov 2026). The model is KEPT. Graph: an
anonymous ring without orientation of `n ≥ 3` nodes (p.2), `ZMod n` with the
frames `z ↦ p ± z`, the orientation chosen by the adversary at each activation
(the frame `orient` of an execution). Robots: anonymous, oblivious, silent,
disoriented, no multiplicity detection (`multiplicity := .none`); one rule for
every team, the team `k` in the instance (`TeamRingInstance`). A move is to
the robot's node or to a neighbour (p.2: "at one hop distance").

Start: DISTINCT GATHERING, "k ≤ n, where each vertex is occupied by at most
one robot" (Definition III.2 p.3): `initial := .dispersed`, an injective
start; a gathered start (`k = 1`) is not an instance (`startNotGathered`).

Scheduler: round robin, "a predetermined order which repeats forever" (p.2):
`scheduler := .sequential`, `order := .roundRobin`, one cyclic order chosen by
the adversary (Definition III.3 p.3, "there exists a sequence of
activations"). Time: the complete epochs before the first round from which the
robots stay gathered (an epoch: every robot activated at least once, p.2).

Goal: `Gathers` of `Goal.lean`, from some round on, every robot stands on one
node, for good (Definition III.1 p.3).

Classes: the result (Theorem V.1 p.12, at most `n − 3` epochs) and the `Ω(n)`
and `Θ(n)` rows are on `solvableStart_ring_rr_distinct`; the impossibility row
(Theorem III.2 ii p.3, Lemmas III.2, III.3 p.6) is per start on its complement
`unsolvableStart_ring_rr_distinct`. -/
-- The instances the sources exclude are removed (`Model.excluding
-- startNotGathered`): a start that is already gathered is not an instance
-- ([Navarra2025Oblivious] Theorems III.1-III.2 argue from non-gathered starts;
-- the idle program solves a gathered one).
noncomputable def model_ring_rr_distinct : Model :=
  (assembleT axes_ring_rr_distinct familyGoal).excluding startNotGathered

/-- The team belongs to the instance. -/
theorem model_ring_rr_distinct_teamAt (u : model_ring_rr_distinct.Algo) (w : model_ring_rr_distinct.World) :
    model_ring_rr_distinct.teamAt u w = model_ring_rr_distinct.team w := by
  exact assembleT_teamAt axes_ring_rr_distinct familyGoal u w

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
