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
# The model of the variant `infinite_grid_rr` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The unsolvable occupancies on the infinite grid, [Cicerone2025Gathering] Theorem 1 p.6
and Corollary 1 p.8** (hub task 267): for the index `some S`, the placements of one occupancy
`S` of two adjacent nodes (a `P₂`, Theorem 1); for the index `none`, every placement whose
occupied nodes form a three-node path, of **both** kinds (a corner of a unit square, or three
nodes of a row or column; Corollary 1, second bullet, and p.20).  The class `none` says that
no single rule gathers every placement of both kinds, not that one such occupancy is
ungatherable.  The team and the towers are free.  Inhabited: `some {(0,0),(1,0)}` and `none`
with the start `(0,0),(1,0),(2,0)`. -/
def occClass_infinite_grid_rr : Option (Finset (ℤ × ℤ)) → GInstance → Prop
  | some S, w => occupied w.start = S ∧ ∃ p q, gridGraph.Adj p q ∧ S = {p, q}
  | none, w => ∃ x y z, gridGraph.Adj x y ∧ gridGraph.Adj y z ∧ x ≠ z ∧
      occupied w.start = {x, y, z}

/-- The **axes** of the variant "Infinite grid, round robin" of the family
`gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`, `network = infinite-grid`,
`order = round-robin`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_infinite_grid_rr : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  -- the network `infinite-grid` is the engine's (`OBLGATHER_ENGINE_NETWORKS`): the engine
  -- writes it into the assumptions and does not read this field
  network := .ring
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Infinite grid, round robin" of the family
`gathering-oblivious-graphs`: from some round on, every robot stands on one
node, for good ([Klasing2008Ring], [Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cicerone2025Gathering] §6 and their Lean reading** (hub
task 267, coordinator ruling of 23 Nov 2026, option A: the variant is routed
to the engine `assembleInfiniteGrid` of hub task 51). Graph: the infinite
square grid on `ℤ × ℤ`, adjacency at `L¹` distance 1 (`gridGraph`; §6.1 p.19,
`G_S` ); the start is finite ("robots are confined within a finite portion of
the grid", p.19), towers allowed; the frames are the 8 symmetries of the grid
fixing the robot's node. The engine does not read the field `network` of the
axes and writes `infinite-grid` into the assumptions itself. `size` is `0` (no
finite size), `startDistance` is `∆(C)`, the largest `L¹` distance between two
occupied start nodes (`startSpread`), the survey's `d`.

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

Rows: the result and the `Θ(d)` row on `notUST` (Theorem 5 p.21; `O(n + m)`
epochs, p.23, and `m + n ≤ 2∆(C) + 2` ); the `Ω(d)` row on each start
(`NeedsOmegaTimeEachOn`; the proof of Lemma 1 p.4 is per start, and `diam(G)`
is infinite here); the impossibility row on `occClass_infinite_grid_rr`:
`some S` one `P₂` occupancy (Theorem 1), `none` every three-node path of both
kinds, which says that no single rule gathers every placement of both kinds,
not that one occupancy is ungatherable (Corollary 1 p.8, p.20). Theorem 6 p.23
(the other choice of excluded path) is only sketched and is not stated. -/
noncomputable def model_infinite_grid_rr : Model :=
  assembleInfiniteGrid infiniteGridRrAxes familyGoal

/-- The team belongs to the instance. -/
theorem model_infinite_grid_rr_teamAt (u : model_infinite_grid_rr.Algo) (w : model_infinite_grid_rr.World) :
    model_infinite_grid_rr.teamAt u w = model_infinite_grid_rr.team w := by
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
