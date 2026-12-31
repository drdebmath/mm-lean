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
# The model of the variant `hypercube_rr` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The class of [Cicerone2025Gathering] Theorem 4**: the dimension is at least `3`
(algorithm `A_H`, "Input: a configuration C = (Q_d, λ), b ≥ 3, such that C ∉ U_H") and the
start is not in `U_H`. -/
def solvableStart_hypercube_rr (w : HInstance) : Prop :=
  3 ≤ w.d ∧ ¬ hypercubeRRUnsolvable w.start

/-- **The placements of one unsolvable occupancy on `Q_d`, [Cicerone2025Gathering] §3 p.4,
Theorem 1 p.6 and Corollary 1 p.8** (hub task 267): for the index `⟨d, S⟩`, the instances on
`Q_d` whose occupied words are exactly `S`, with the start in `U_H` (which reads the occupied
words only); the team and the towers are free ("If there exists a gathering algorithm for all
the placements of robots corresponding to C, we say that C is gatherable", §3 p.4).
Inhabited: `⟨3, {000, 100}⟩`, two robots on the two words. -/
def occClass_hypercube_rr (i : Σ d : ℕ, Finset (Fin d → Bool)) (w : HInstance) : Prop :=
  hypercubeRRUnsolvable w.start ∧ ∃ h : w.d = i.1,
    Finset.univ.image (fun j => fun b : Fin i.1 => w.start j (Fin.cast h.symm b)) = i.2

/-- The **axes** of the variant "Hypercubes, round robin" of the family
`gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`, `network = hypercube`,
`order = round-robin`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_hypercube_rr : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .hypercube
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Hypercubes, round robin" of the family
`gathering-oblivious-graphs`: from some round on, every robot stands on one
node, for good ([Klasing2008Ring], [Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cicerone2025Gathering] and their Lean reading** (hub
task 267, coordinator ruling of 23 Nov 2026). The model is KEPT. Graph: the
hypercube `Q_d` on the words `Fin d → Bool`, `d ≥ 1`, `n = 2^d` nodes, so
`Nat.log2 n = d = diam(Q_d)` (§5.1 p.8); the frames `z ↦ p ⊕ π z` are exactly
the automorphisms of `Q_d` that send `0` to the robot's node.

Robots ([Cicerone2025Gathering] §2 pp.2-3; [Cicerone2025NonVertexTransitive]
§2 p.3): anonymous, disoriented, oblivious, silent, homogeneous and
deterministic, no multiplicity detection. Lean: one rule for the whole team,
the team in the instance, the view capped by `cap .none`; the frame is an
automorphism chosen by the adversary.

Scheduler: RR, "Robots are activated one at time ... In the subsequent k
rounds, all the robots are again activated in the same order. Each of those
intervals of k rounds is said to be an epoch" ([Cicerone2025Gathering] p.3);
Lean `RoundRobin`, a fixed cyclic order chosen by the adversary, and the time
counts the epochs before the first round from which the robots stay gathered.
A move is along one edge, or none.

Goal (`Goal.lean`, `Gathers` ): from some round on, every robot stands on one
node, for good; [Cicerone2025Gathering] p.4: "there exists a time instant t >
0 such that C(t) is final and no robots move after t".

Starts: the sources assume "at least two robots occupying at least two
vertices (otherwise, the problem is trivially solved)"
([Cicerone2025Gathering] p.4); the engine admits `k ≥ 1` and gathered starts.
This is harmless for every row: a gathered start is solved by staying, and the
lower bounds are per start or worst case, with nothing to prove there.

Gatherability ([Cicerone2025Gathering] §3 p.4): "If there exists a gathering
algorithm for all the placements of robots corresponding to C, we say that C
is gatherable": the impossibility rows quantify over the placements of one
occupancy (the `occClass_*` classes, shape (i) of the hub task 266 R6 ruling),
since a single placement can be gatherable.

Rows: the result (Theorem 4 p.18, algorithm `A_H` for `d ≥ 3`, `O(d)` epochs)
and the `Ω(log n)` and `Θ(log n)` rows are on `solvableStart_hypercube_rr`;
the impossibility row (Theorem 1 p.6, Corollary 1 p.8) is on
`occClass_hypercube_rr`, one class per unsolvable occupancy (`U_H`: a `P₂`, a
`P₃`, or every node). -/
noncomputable def model_hypercube_rr : Model :=
  assembleHypercubeT axes_hypercube_rr familyGoal

/-- The team belongs to the instance. -/
theorem model_hypercube_rr_teamAt (u : model_hypercube_rr.Algo) (w : model_hypercube_rr.World) :
    model_hypercube_rr.teamAt u w = model_hypercube_rr.team w := by
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
