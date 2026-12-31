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
# The model of the variant `complete_fsync_strong` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The class of [Cicerone2021Gathering] Theorems 10, 11**: `k ≥ 2`, `k < n`, and the
least prime factor of `k` exceeds the number `n − k` of empty nodes. -/
def solvableStart_complete_fsync_strong (w : CInstance) : Prop :=
  2 ≤ w.k ∧ w.k < w.n ∧ w.n - w.k < Nat.minFac w.k

/-- **The ungatherable starts of [Cicerone2021Gathering] Theorems 1 and 10** (hub task 266):
`k ≥ 2`, and either every node is occupied (`k = n`, Theorem 1 p.6) or the least prime factor
of `k` is at most the number `n − k` of empty nodes (Theorem 10 p.13, "C is gatherable if and
only if k is (n − k)–prime", Definition 4 p.9).  Inhabited: `K₄` with two robots
(`Complete.w4`). -/
def unsolvableStart_complete_fsync_strong (w : CInstance) : Prop :=
  2 ≤ w.k ∧ (w.k = w.n ∨ Nat.minFac w.k ≤ w.n - w.k)

/-- **The Fibonacci starts of [Cicerone2021Gathering] Theorem 16 and Corollary 17** (hub task
266): `k = F_ℓ` robots on the complete graph with `n = F_{ℓ+1}` nodes, `ℓ ≥ 4` (p.20-21; `F_0 =
0`, `F_1 = 1`, as `Nat.fib`).  On `K_n` every dispersed start of `F_ℓ` robots is the start
`C_ℓ` of the paper up to an automorphism.  Inhabited: `ℓ = 4`, three robots on `K₅`. -/
def fibStart_complete_fsync_strong (w : CInstance) : Prop :=
  ∃ ℓ : ℕ, 4 ≤ ℓ ∧ w.k = Nat.fib ℓ ∧ w.n = Nat.fib (ℓ + 1)

/-- The **axes** of the variant "Complete graphs, FSYNC, strong multiplicity
detection" of the family `gathering-oblivious-graphs`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`initial = dispersed`, `multiplicity = strong`, `network = complete`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_complete_fsync_strong : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .dispersed
  multiplicity := .strong
  network := .complete
  order := .arbitrary
  scheduler := .fsync

/-- The **model** of the variant "Complete graphs, FSYNC, strong multiplicity
detection" of the family `gathering-oblivious-graphs`: from some round on,
every robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cicerone2021Gathering] and their Lean reading** (hub
task 266, ruling of 20 Nov 2026): §2 pp.5-6, §4 pp.12-14, §5 pp.19-21.

Graph: the complete graph `K_n`, anonymous (p.5): `CInstance` with the nodes
`Fin n`, `n ≥ 3`; `K_2` is outside the model (engine finding E5). Robots:
`k ≥ 2`, anonymous, oblivious and disoriented (p.5): a rule is one frame index
read from `(n, view)`, run by the team of the instance; the engine also admits
`k = 1` (E5), which no class-bound row reads.

View: global strong multiplicity detection (§4.1 p.12):
`multiplicity := .strong`, the exact counts through a frame the adversary
chooses per robot and per round and which fixes the robot's node
(`CExecution.frame`, `frame_fix` ); the reachable targets of an answer are the
nodes equivalent to it (Property 1 p.12, engine finding E4). Scheduler: FSYNC
(§4.1 p.12): `scheduler := .fsync`, an epoch is a round (E3). Start: one robot
per node (p.5): `initial := .dispersed`, an injective start.

Goal: a round after which every robot is on one node and none moves (p.5):
`Gathers` (`Survey/GatheringObliviousGraphs/Goal.lean`). Time: the complete
epochs before the first round gathered for good, worst case (`cTime`, E3).
Classes: the gatherable starts `solvableStart_complete_fsync_strong` (Theorems
10, 11), the ungatherable starts `unsolvableStart_complete_fsync_strong`
(Theorems 1, 10) and the Fibonacci starts `fibStart_complete_fsync_strong`
(Theorem 16, Corollary 17) are the parameter `instances` of the claims. -/
noncomputable def model_complete_fsync_strong : Model :=
  assembleCompleteT axes_complete_fsync_strong familyGoal

/-- The team belongs to the instance. -/
theorem model_complete_fsync_strong_teamAt (u : model_complete_fsync_strong.Algo) (w : model_complete_fsync_strong.World) :
    model_complete_fsync_strong.teamAt u w = model_complete_fsync_strong.team w := by
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
