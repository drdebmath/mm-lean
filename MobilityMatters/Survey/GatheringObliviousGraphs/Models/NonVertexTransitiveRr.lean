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
# The model of the variant `non_vertex_transitive_rr` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The **orbit** of the node `v`: the nodes an automorphism sends `v` to
([Cicerone2025NonVertexTransitive] §3.1 p.4). -/
def orbit_non_vertex_transitive_rr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Set (Fin n) :=
  {u | ∃ φ : G ≃g G, φ v = u}

/-- A **terminal** orbit ([Cicerone2025NonVertexTransitive] Definition 1 p.6: "O is terminal
if ∀u ∈ V(G) \ O, ∀v ∈ O, ∃u,v-path P such that P ∩ O = {v}"); a walk that meets `O` only at
its end contains such a path. -/
def isTerminalOrbit_non_vertex_transitive_rr {n : ℕ} (G : SimpleGraph (Fin n)) (O : Set (Fin n)) : Prop :=
  ∀ u ∉ O, ∀ v ∈ O, ∃ p : G.Walk u v, ∀ y ∈ p.support, y ∈ O → y = v

/-- **The class of [Cicerone2025NonVertexTransitive] Theorem 5 p.13** (hub task 267): the graph
has no terminal orbit.  No Lean inhabitant yet (the butterfly `B(d)` and `H_{A,B}` of Theorem 4
p.9 are the source's examples): a row on this class is not booked before a witness exists. -/
def noTerminalOrbit_non_vertex_transitive_rr (w : NInstance) : Prop :=
  ∀ v, ¬ isTerminalOrbit_non_vertex_transitive_rr w.G (orbit_non_vertex_transitive_rr w.G v)

/-- **`occ(C)`, the number of occupied start nodes** ([Cicerone2025NonVertexTransitive] p.3;
the survey's `ℓ`): the binding of the parameter `occ` of the result row (`MEASURE_PARAMS` of
`scripts/formalize.py`, hub task 267). -/
def occ_non_vertex_transitive_rr (w : NInstance) : ℕ :=
  (Finset.univ.image w.start).card

/-- The **axes** of the variant "Graphs that are not vertex-transitive, round
robin" of the family `gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`,
`network = non-vertex-transitive`, `order = round-robin`,
`scheduler = sequential`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_non_vertex_transitive_rr : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  -- the network `non-vertex-transitive` is the engine's (`OBLGATHER_ENGINE_NETWORKS`): the engine
  -- writes it into the assumptions and does not read this field
  network := .ring
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Graphs that are not vertex-transitive, round
robin" of the family `gathering-oblivious-graphs`: from some round on, every
robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cicerone2025NonVertexTransitive] and their Lean
reading** (hub task 267, coordinator ruling of 23 Nov 2026, option A: the
variant is routed to the engine `assembleNVT` of hub task 51). Graph: a
connected simple graph on `Fin n` that is not vertex-transitive (more than one
orbit; §3.1 p.4, "when G contains only one orbit, then it is
vertex-transitive"); the frame is any automorphism, and the rule also reads
its own node in the frame. Unbounded local computation (§3.2, canonical
labelling): the rule is an arbitrary function. The engine does not read the
field `network` of the axes and writes `non-vertex-transitive` into the
assumptions itself. `startDistance` is `∆(C)` (p.3), `size` is `|V(G)|`.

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

Rows: the result (Theorem 5 p.13, `O(occ(C) · ∆(C) + |V(G)|)` epochs) and the
open question (§7 p.14, `O(∆(C))` ) are on
`noTerminalOrbit_non_vertex_transitive_rr` (Definition 1 p.6); the result
reads the parameter `occ`, bound to `occ_non_vertex_transitive_rr`. That class
is inhabited (`noTerminalOrbit_inhabited`,
`Survey/GatheringObliviousGraphs/NvtWitness.lean`, hub task 715); neither row
is proved, and each is booked only bound to this class. The `Ω(d)` row (Lemma
1 p.4) is on each start. Theorem 1 p.6 (a terminal orbit: `Θ(diam(G))` ) is
the survey's side remark and is not a row. -/
noncomputable def model_non_vertex_transitive_rr : Model :=
  assembleNVT nvtRrAxes familyGoal

/-- The team belongs to the instance. -/
theorem model_non_vertex_transitive_rr_teamAt (u : model_non_vertex_transitive_rr.Algo) (w : model_non_vertex_transitive_rr.World) :
    model_non_vertex_transitive_rr.teamAt u w = model_non_vertex_transitive_rr.team w := by
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
