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
# The model of the variant `ring_rr` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The unsolvable starts of GATHERING** under round robin, the set UC of
[Navarra2025Oblivious] (hub task 268): `k ≥ 3` robots on exactly two adjacent nodes (Theorem
III.2 i p.3), robots on exactly three consecutive nodes (Theorem III.2 ii), every node occupied
with a multiplicity (`k > n`, Theorem III.2 iii, whose proof treats `k = n + 1` and extends to
`k > n + 1`, p.4) or on the 4- and 5-node rings (Lemmas III.2, III.3 p.6, for DISTINCT
GATHERING and so for GATHERING), and the exceptions of the 5-node ring (`fiveRingException`,
Theorem III.3, Corollary III.1).  The fully occupied ring of `n ≥ 6` nodes with one robot per
node is not in UC: it is a DISTINCT GATHERING start outside its UC (p.6), solved by Theorem V.1
(p.12).  By Definition III.3 p.3, for any algorithm some round-robin order makes the gathering
impossible from each such start.  Inhabited: four robots on the 4-ring on two adjacent nodes
(`RingRR.start4`). -/
def unsolvableStart_ring_rr (w : TeamRingInstance) : Prop :=
  (3 ≤ w.k ∧ onTwoAdjacent w.start) ∨ onThreeConsecutive w.start ∨
    (everyNodeOccupied w.start ∧ (w.ring.n < w.k ∨ w.ring.n ≤ 5)) ∨ fiveRingException w.start

/-- **The class of Theorem V.1 (GATHERING)**: the start is not in UC, the complement of
`unsolvableStart_ring_rr`. -/
def solvableStart_ring_rr (w : TeamRingInstance) : Prop :=
  ¬ unsolvableStart_ring_rr w

/-- The **axes** of the variant "Rings, round robin, no multiplicity
detection" of the family `gathering-oblivious-graphs`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`, `network = ring`,
`order = round-robin`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_ring_rr : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .ring
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Rings, round robin, no multiplicity
detection" of the family `gathering-oblivious-graphs`: from some round on,
every robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2025Oblivious] and their Lean reading** (hub task
268, coordinator ruling of 23 Nov 2026). The model is KEPT; the class of the
rows is corrected (finding F1). Graph: an anonymous ring without orientation
of `n ≥ 3` nodes (p.2), `ZMod n` with the frames `z ↦ p ± z`, the orientation
chosen by the adversary at each activation (the proofs of the paper use it,
p.3: "since r2 does not distinguish the two neighbors, the adversary makes r2
move toward ..."). Robots: anonymous, oblivious, silent, homogeneous ("the
same deterministic algorithm", p.2), no multiplicity detection (`multiplicity
:= .none`); one rule for every team, the team `k` in the instance
(`TeamRingInstance`). A move is to the robot's node or to a neighbour (p.2).

Start: GATHERING, "arbitrarily placed" robots, towers allowed (Definition
III.1 p.3; p.2 "occupied by more than one robot (i.e., a multiplicity)"):
`initial := .arbitrary`; a gathered start is not an instance
(`startNotGathered`).

Scheduler: round robin, "activated one at a time in a predetermined order
which repeats forever" (p.3): `scheduler := .sequential`,
`order := .roundRobin`, one cyclic order chosen by the adversary (Definition
III.3 p.3, "there exists a sequence of activations"). Time: the complete
epochs (an epoch equals `k` rounds, p.3) before the first round from which the
robots stay gathered.

Goal: `Gathers` of `Goal.lean`, from some round on every robot stands on one
node, for good ("exactly one vertex is occupied and from thereon no robot
moves", Definition III.1 p.3).

Classes: gatherability is per placement (Definition III.3 p.3; the note to
Theorem III.3 p.5). The result (Theorem V.1 p.12, at most `n − 3` epochs) and
the `Ω(n)` and `Θ(n)` rows are on `solvableStart_ring_rr`; the impossibility
row (Theorems III.2, III.3, Corollary III.1) is per start on its complement
`unsolvableStart_ring_rr`. Before hub task 268 UC contained every fully
occupied ring, also the ring of `n ≥ 6` nodes with one robot per node, which
Theorem V.1 solves (the UC of DISTINCT GATHERING, p.6, and Section V p.12). -/
-- The instances the sources exclude are removed (`Model.excluding
-- startNotGathered`): a start that is already gathered is not an instance
-- ([Navarra2025Oblivious] Theorems III.1-III.2 argue from non-gathered starts;
-- the idle program solves a gathered one).
noncomputable def model_ring_rr : Model :=
  (assembleT axes_ring_rr familyGoal).excluding startNotGathered

/-- The team belongs to the instance. -/
theorem model_ring_rr_teamAt (u : model_ring_rr.Algo) (w : model_ring_rr.World) :
    model_ring_rr.teamAt u w = model_ring_rr.team w := by
  exact assembleT_teamAt axes_ring_rr familyGoal u w

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
