module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
# BFS tree by agents: the goal of the family, its measures and its defaults

The survey's family `bfs-agents` ("BFS tree by agents", model
`mobile-agents-on-graphs`) asks for `n` **agents** with **distinct identifiers**,
dispersed -- one agent on each node -- on an anonymous port-labelled **graph**, to
build a **breadth-first search tree** of the graph, from a **root they choose
themselves**: "The agents must build a BFS tree from a root they choose, each agent
knowing its parent and children" (`data/problems/bfs-agents.json`, `statement`).

The family has **one** variant, `dispersed` ("Dispersed start, root unknown"), and
**one** goal; the two measures of the family are the **time** (rounds) and the
**memory** (bits per agent).  This file gives the family its goal, its measures and
its defaults, **once**; it does not build the model of the variant, which is
generated in `MobilityMatters/Survey/BfsAgents/Models/Dispersed.lean` (`model_dispersed`;
see "The model" below).

## The goal, once

The goal of the family is the spec predicate of the family,
`MobilityMatters.Specs.IsBFSTree` (`MobilityMatters/Specs/Graphs.lean`, tagged
`-- problem: bfs-agents`): the root has no parent, and every other node has a
parent that is a neighbour **one step closer to the root**.  It is *reused* here,
not restated.

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| BFS tree, the root chosen by the agents | "The agents must build a BFS tree from a root they choose" | `BuildsBFSTree` (the spec predicate `Specs.IsBFSTree`) |
| BFS tree, the root given | "Grow the tree layer by layer from a known root" (the primer; the `O(DΔ)` algorithm of [Chand2025Trees], §5) | `BuildsBFSTreeFrom` |

The **agents' part of the output** -- "each agent knowing its parent and children",
and, in the paper, "each edge in the BFS tree is known to at least one of its
endpoint agents" ([Chand2025Trees], §2.1) -- is `AgentOutput`, and the goal read on
an execution of the Look–Compute–Move engine of `Common/Round.lean` is
`ExecutionBuildsBFSTree`.

**This is not the model's reading** (audit of hub task 168, G3).
`ExecutionBuildsBFSTree` asks every agent for node **indices**: the index of the root,
and of the parent and the children of its node.  That is the reading that the audit of
hub task 127 (F3, below) showed unsatisfiable on anonymous graphs: the view carries no
node index, and on the two-node graph no algorithm meets it.  It also asks for more than
the source, which asks only that "each edge in the BFS tree is known to at least one of
its endpoint agents" ([Chand2025Trees] §2.1 (3), PDF p. 4).  The generated model reads
the goal **by ports**, `BfsPortsAt` and `bfsAgentsHoldsAt`
(`Assemble/GraphAgents/Assumptions/Family/BfsAgents/Goal.lean`).  `AgentOutput` and
`ExecutionBuildsBFSTree` are kept as documentation of the survey's wording; no row reads
them.

## The measures

* **Time**: "rounds" (`bfs-agents.json`, `measures`).  It is the round at which the
  tree is first complete: `BuildTime`, the time of first success of
  `Common/Goals.lean`.
* **Memory**: "bits per agent".  It is `MemoryBits`, the general measure
  `MobilityMatters.Common.bits` of the shared layer.

These are the abstract measures.  The generated model reads them through the engine
(audit of hub task 168, G4):

* its **time** is a **stabilisation** time: the first round `r ≤ execDelay e + t` from
  which one fixed BFS tree is known by ports in every later round (`bfsAgentsHoldsAt`;
  `Parts.TimeBound`, `Assemble/GraphAgents/Compose.lean`).  [Chand2025Trees] bounds the
  rounds until the algorithm **terminates** (Alg. 2 l. 17, Alg. 8); stabilisation comes
  no later, so the paper's bound implies the row's;
* its **memory** is the used control and register bits (`Parts.instanceBits`,
  `Compose.lean`) plus the **identifier charge** of the label space `.powTeam 2`,
  `labelCharge' = ⌈log₂ (team + labelBound)⌉` (`Assemble/GraphAgents/Core.lean`,
  `composeTSpace` in `Compose.lean`).

## The defaults

`data/problems/bfs-agents.json` lists the axes `count`, `faults`, `node-memory`,
`node-ids` and `algorithm` among the axes the family **ignores**: the variant
records the other seven, and the ignored ones take the values of the model's
standard setting ("the standard setting of the literature (static undirected graph,
`k ≤ n`, synchronous rounds, local communication, unique identifiers, no faults)",
`data/models/mobile-agents-on-graphs.json`, §"Why the standard setting is where it
is").  They are `DefaultAssumptions` below, and each of them is the component of
the layer that already defines it -- nothing is redefined here.

| ignored axis | its standard value | the Lean component |
|---|---|---|
| `count` | `k ≤ n` | `Graphs.AtMostNodes` (`Graphs/Agents.lean`) |
| `faults` | none | `Graphs.NoFaults` (`Graphs/Agents.lean`) |
| `node-memory` | none (no whiteboards) | `Graphs.NoWhiteboard` (`Graphs/Agents.lean`) |
| `node-ids` | anonymous (port numbers only) | `Graphs.PortNumbering` (`Graphs/Agents.lean`) |
| `algorithm` | deterministic | `Graphs.DeterministicStep` (`Graphs/Agents.lean`) |

## The variant, its assumptions, and the Lean component of each

| variant | assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `dispersed` | `dynamics = static`; `direction = undirected`; `ids = unique`; `communication = local`; `timing = sync`; `initial = dispersed`; `knowledge = none` | goal `BuildsBFSTree` (the abstract goal; the generated model reads `bfsAgentsHoldsAt` / `BfsPortsAt`, see G3 above); assumptions `DispersedAssumptions` and `DispersedFullAssumptions`; `Graphs.Static`; `Graphs.Undirected`; `Graphs.UniqueIds`; `Graphs.localReadable`; `Schedule.AgentSync`; `Graphs.Dispersed`; `Problems.KnowsNothing`; measures `BuildTime`, `MemoryBits`; defaults `DefaultAssumptions` |

### The model, and the audit of hub task 127 (17 Nov 2026)

The variant has a generated model, `Survey/BfsAgents/Models/Dispersed.lean`
(`model_dispersed`, the graph-agent engine `Assemble/GraphAgents`), whose goal is read by
`Assemble/GraphAgents/Assumptions/Family/BfsAgents/Goal.lean`.  The audit (APPROVAL #127)
records:

| item | finding | status |
|---|---|---|
| F3, the output | the engine's old reading asked every agent for the **index** of the root and of the parent and children of its node; the view carries no node index, and on the two-node graph the swap of the nodes maps every run of one start to a run of the swapped start with the same outputs, so no algorithm met it (the row `obligation_Chand2025Trees_dispersed_0` was false in the model) | FIXED: the goal is read **by ports** (`BfsPortsAt`): the agents at the root, and only they, declare it; every port an agent claims is right; every tree edge is known by its port to an agent at one of its ends -- [Chand2025Trees] §2.1 (3), PDF p. 4: \"construct a BFS tree of G such that each edge in the BFS tree is known to at least one of its endpoint agents\".  The fields of `BFSOutput` are reused: `root ≠ 0` is the root flag, `parent` a port, `children` ports |
| F7, the time | the old `holdsAt` did not read the round, so the time was `0` for every algorithm that solves | FIXED: `bfsAgentsHoldsAt e t` fixes one BFS tree known by ports from round `t` on |
| F4, the knowledge | [Chand2025Trees] §2, PDF p. 4: \"We assume that the highest ID among the n agents is known to all agents, denoted by λ (λ ≤ n^c)\"; the model has `knowledge = none` | FINDING: the row asks more than the source (no λ) until a separate task adds the knowledge of λ |
| F5, the labels | the sources draw the identifiers from `[0, n^c]`; the model's label space is the provisional `.any` | APPLIED: the generator entry `labelSpace := .powTeam 2` (`Models/Dispersed.lean`; only `c = 2` is formalised) |
| F6, the degree | the programs receive the degree bound `D` of the instance, and `M.degree w = D ≥ Δ`: the row reads `D` where the source has `Δ` | NOTE: the bound can only grow, so the row becomes easier, not false |

### The audit of hub task 168 (18 Nov 2026)

The source-contract audit of the three survey records of `dispersed` (contract approved by
the coordinator, 18 Nov 2026) records:

| item | finding | status |
|---|---|---|
| R1, the row `obligation_Chand2025Trees_dispersed_0` | the time and memory bounds are those of [Chand2025Trees] Thm 5.4 (PDF p. 13), up to the declared deviations (a)-(c) below (λ not given, `D` for `Δ`, stabilisation for termination); `k = n`, dispersed start, anonymous nodes without memory, unique identifiers, local communication, synchronous rounds, deterministic, no faults all match §2 (PDF p. 4) | STATED ONLY; no restatement |
| R1 (a), λ | the source is ambiguous: §2, Thm 4.7 and Thm 5.4 give the agents "the maximum" identifier λ; Thm 4.6 "an upper bound of the ID"; the algorithms use λ only as an ID length (Alg. 1 l. 1).  The exact maximum would make the choice of the root free | input to hub task 141 (knowledge of the maximum label), which weighs the upper-bound reading `max id ≤ λ ≤ team + labelBound` |
| R1 (b), the degree | the engine finding of hub task 127 F6: the programs receive `D ≥ Δ`; the source gives the agents no graph parameter (PDF p. 1) | declared deviation (the row is easier on this axis) |
| R1 (c), the time | stabilisation (model) versus termination (source); see "The measures" | declared; the source's bound implies the row's |
| R1 (d), the termination axis | `termination := .return_` of the model is **inert** for this family: the goal's `holdsAt` ignores it, and the engine reads it only in the coverage of exploration families | NOTE (MODEL_NOTES line); no axis change |
| R1 (e), engine findings E2-E5 | no terminated status, one exchange per round, richer view, port access: none affects this upper-bound row | NOTE |
| R2, optimality of memory ("unknown") | the source's "memory usage is optimal" (PDF p. 1-2) cites the Ω(log n) lower bounds of dispersion (Kshemkalyani2019Fast, Augustine2018Tradeoffs), which do not apply from a dispersed start | FAITHFUL ("unknown"); WARNING: under `.powTeam 2` every algorithm is charged `⌈log₂ (team + labelBound)⌉ ≥ ⌈log₂ n⌉` bits, so an Ω(log n) memory lower bound holds by the identifier charge alone; a "tight" memory row must say so |
| R3, optimality of time ("unknown") | [Chand2025Trees] §6 (PDF p. 13-14) lists "round lower bounds for agent-based BFS" as future work | FAITHFUL ("unknown") |
| the survey's statement | "each agent knowing its parent and children" asks more than the source (§2.1 (3): one endpoint agent per tree edge); the model follows the source | survey-data correction for the coordinator |

## What is proved here

The goals are **not vacuous** and **not trivial**: the goal of the family is met on
the one-node graph, and on the path `0 — 1 — 2`, where the team builds the BFS tree
of the primer's layer-by-layer algorithm (`buildsBFSTree_path`); and it fails on the
two-node graph when the parent of the second node is missing
(`not_buildsBFSTree_of_noParent`) or is not a neighbour
(`not_buildsBFSTree_of_notAdjacent`).  The same for the goal read on an execution of
the engine, `ExecutionBuildsBFSTree` (documentation only: the generated model reads the
goal by ports, `bfsAgentsHoldsAt`, and these facts are not sanity facts of that model).  The two readings of the goal are comparable: a BFS tree from a given
root is a BFS tree (`buildsBFSTreeFrom_imp_buildsBFSTree`).  The two values of the
`knowledge` axis are comparable too: a program that solves the family on every
graph solves it in particular on the graphs of the `n-delta` class
(`solvesOnClass_none_imp_nDelta`).  The measures are measures: the build time is a
round at which the tree is complete (`BuildTime_spec`), and the memory measure is
the general one of the shared layer (`MobilityMatters.Common.bits`).

[Chand2025Trees]: https://arxiv.org/abs/2506.19365
-/

namespace MobilityMatters.Survey.BfsAgents

open Classical
open MobilityMatters.Goals
open MobilityMatters.Graphs
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The goal of the family -/

/-- The **output** of the team of agents: the node they chose as the **root** of the
tree, and the **parent** of every node of the graph.

The survey's statement: "The agents must build a BFS tree from a root they choose,
each agent knowing its parent and children: every agent (or node) learns its part of
the output" (`data/problems/bfs-agents.json`).  The root is chosen by the agents:
"here it is not given and the agents choose it" (the family's glossary). -/
structure BFSOutput (V : Type*) where
  /-- the node the agents chose as the root of the tree -/
  root : V
  /-- the parent of every node; `none` at the root -/
  parent : V → Option V

/-- **Building a BFS tree**: the goal of the family.  The agents choose the root and
output the parent of every node, and the output is a **breadth-first search tree**
of `G` rooted at that node: "a spanning tree in which the path from every node to
`s` is a shortest path of `G`" (the family's glossary).

This is the spec predicate of the family, `MobilityMatters.Specs.IsBFSTree`
(`MobilityMatters/Specs/Graphs.lean`, tagged `-- problem: bfs-agents`), which is
*reused* here and not restated. -/
def BuildsBFSTree (G : SimpleGraph V) (out : BFSOutput V) : Prop :=
  IsBFSTree G out.root out.parent

/-- **Building a BFS tree from a given root**: the reading of the layer-by-layer
algorithm of the family's primer ("Grow the tree layer by layer from a known root"),
which is the `O(DΔ)` algorithm of [Chand2025Trees], §5.  The root is the node `r`,
and the agents only have to name the parent of every other node. -/
def BuildsBFSTreeFrom (G : SimpleGraph V) (r : V) (parent : V → Option V) : Prop :=
  IsBFSTree G r parent

/-- **A BFS tree from a given root is a BFS tree**: the goal with the root given is
the stronger of the two readings, and it implies the goal of the family. -/
theorem buildsBFSTreeFrom_imp_buildsBFSTree {G : SimpleGraph V} {r : V}
    {parent : V → Option V} (h : BuildsBFSTreeFrom G r parent) :
    BuildsBFSTree G ⟨r, parent⟩ :=
  h

/-- **The root of a BFS tree is a node without a parent**: the goal of the family
pins the root down. -/
theorem root_of_buildsBFSTree {G : SimpleGraph V} {out : BFSOutput V}
    (h : BuildsBFSTree G out) : out.parent out.root = none :=
  h.1

/-- **Every other node has a parent**: the goal of the family gives every node but
the root one. -/
theorem parent_of_buildsBFSTree {G : SimpleGraph V} {out : BFSOutput V}
    (h : BuildsBFSTree G out) {v : V} (hv : v ≠ out.root) :
    ∃ u, out.parent v = some u ∧ G.Adj u v ∧ G.dist out.root u + 1 = G.dist out.root v :=
  h.2 v hv

/-- **The root is chosen by the agents**: the goal of the family is met exactly when
there are a root and a parent function that form a BFS tree of `G` -- the root is
"not given and the agents choose it" (the family's glossary). -/
theorem exists_buildsBFSTree_iff {G : SimpleGraph V} :
    (∃ out : BFSOutput V, BuildsBFSTree G out) ↔ ∃ r parent, IsBFSTree G r parent := by
  constructor
  · rintro ⟨out, h⟩
    exact ⟨out.root, out.parent, h⟩
  · rintro ⟨r, parent, h⟩
    exact ⟨⟨r, parent⟩, h⟩

/-! ## What one agent knows -/

/-- The **children** of a node `v` in a tree given by its parent function: the nodes
whose parent is `v`. -/
def childrenOf (parent : V → Option V) (v : V) : Set V := {u | parent u = some v}

/-- What **one agent** knows at the end of the run: the node it takes to be the root
of the tree, the **parent** of the node it is on (`none` at the root), and the
**children** of that node.

The survey's primer: "at the end every agent knows its parent and its children";
the paper's own wording: "each edge in the BFS tree is known to at least one of its
endpoint agents" ([Chand2025Trees], §2.1). -/
structure AgentOutput (V : Type*) where
  /-- the node the agent takes to be the root of the tree -/
  root : V
  /-- the parent of the node the agent is on; `none` if that node is the root -/
  parent : Option V
  /-- the children of the node the agent is on -/
  children : Set V

/-- The **goal of the family, read on an execution of the Look–Compute–Move engine**
of `Common/Round.lean`: in the round `t` the agents' outputs name one and the same
root, the parents they name form a BFS tree of `G`, and every agent knows the
parent and the children of the node it is on. -/
def ExecutionBuildsBFSTree {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg)
    (G : SimpleGraph sys.Pos) (out : ℕ → ι → AgentOutput sys.Pos) (t : ℕ) : Prop :=
  ∃ r parent,
    IsBFSTree G r parent ∧
    (∀ a, (out t a).root = r) ∧
    (∀ a, (out t a).parent = parent ((e.conf t a).1.1)) ∧
    (∀ a, (out t a).children = childrenOf parent ((e.conf t a).1.1))

/-- **The goal of the family on an execution**: there is a round in which the agents
have built the tree. -/
def ExecutionBuildsBFSTreeEventually {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg)
    (G : SimpleGraph sys.Pos) (out : ℕ → ι → AgentOutput sys.Pos) : Prop :=
  ∃ t, ExecutionBuildsBFSTree e G out t

/-! ## The measures of the family -/

/-- The **time** measure of the family: the round at which the tree is first
complete.  The survey counts "rounds" (`bfs-agents.json`, `measures`); this is the
time of first success of `Common/Goals.lean`. -/
noncomputable abbrev BuildTime (G : SimpleGraph V) (out : ℕ → BFSOutput V)
    (h : ∃ t, BuildsBFSTree G (out t)) : ℕ :=
  Measures.firstTime (P := BuildsBFSTree G) (c := out) h

/-- The **memory** measure of the family: the number of bits an agent needs for a
memory with `S` states.  It is the measure `MobilityMatters.Common.bits` of the
shared layer; the survey counts "bits per agent". -/
abbrev MemoryBits (S : Type*) [Fintype S] : ℕ := Common.bits (S := S)

/-- In the round of the build time the tree is complete. -/
theorem BuildTime_spec {G : SimpleGraph V} {out : ℕ → BFSOutput V}
    {h : ∃ t, BuildsBFSTree G (out t)} : BuildsBFSTree G (out (BuildTime G out h)) :=
  Measures.firstTime_spec (h := h)

/-- The build time is no later than any round in which the tree is complete. -/
theorem BuildTime_min {G : SimpleGraph V} {out : ℕ → BFSOutput V}
    {h : ∃ t, BuildsBFSTree G (out t)} {t : ℕ} (ht : BuildsBFSTree G (out t)) :
    BuildTime G out h ≤ t :=
  Measures.firstTime_le (h := h) ht

/-- **The bits of the memory are enough**: the states of the agent's memory are named
by `MemoryBits` bits, and fewer bits do not suffice. -/
theorem MemoryBits_le (S : Type*) [Fintype S] :
    Fintype.card S ≤ 2 ^ MemoryBits S :=
  (Common.bits_le_iff (S := S) (k := MemoryBits S)).mp le_rfl

/-- **Fewer bits do not suffice**: `b` bits name `2 ^ b` states, so the measure is at
most `b` exactly when there are at most `2 ^ b` states. -/
theorem MemoryBits_min {S : Type*} [Fintype S] {b : ℕ} (h : Fintype.card S ≤ 2 ^ b) :
    MemoryBits S ≤ b :=
  (Common.bits_le_iff (S := S) b).mpr h

/-! ## The defaults of the family

The axes the family ignores (`data/problems/bfs-agents.json`, `ignore_axes`) take
the values of the model's standard setting. -/

/-- The default value of the `node-memory` axis: **no whiteboards**.  It is the
component `Graphs.NoWhiteboard` of `Graphs/Agents.lean`, used here. -/
abbrev DefaultNodeMemory : Type := Graphs.NoWhiteboard

/-- The default value of the `algorithm` axis: a **deterministic** step.  It is the
component `Graphs.DeterministicStep` of `Graphs/Agents.lean`, used here. -/
abbrev DefaultAlgorithm : Type → Type → Type → Type := Graphs.DeterministicStep

/-- The **defaults** of the family: the values of the axes the family ignores.

* `count = k-le-n`: there are at most as many agents as nodes;
* `faults = none`: every agent follows the algorithm for ever;
* `node-ids = anonymous`: the nodes carry no names, only port numbers.

(The two remaining ignored axes, `node-memory` and `algorithm`, are types rather
than predicates: `DefaultNodeMemory` and `DefaultAlgorithm`.) -/
def DefaultAssumptions {k : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (Follows : ℕ → Fin k → Prop) : Prop :=
  -- count = k-le-n
  Graphs.AtMostNodes k (Fintype.card V) ∧
  -- faults = none
  Graphs.NoFaults Follows ∧
  -- node-ids = anonymous
  Nonempty (Graphs.PortNumbering G)

/-! ## The variant `dispersed`, and its assumptions -/

/-- The **graph parameters** the agents may know: the number of nodes `n`, the
number of edges `m`, the maximum degree `Δ` and the diameter `D` of the graph
([Chand2025Trees], §2). -/
structure GraphParameters where
  /-- the number of nodes of the graph -/
  n : ℕ
  /-- the number of edges of the graph -/
  m : ℕ
  /-- the maximum degree of the graph -/
  delta : ℕ
  /-- the diameter of the graph -/
  diameter : ℕ

/-- The assumptions of the variant `dispersed`, as the survey records them
(`data/problems/bfs-agents.json`, `variants[0].assumptions`):

* `dynamics = static`;
* `direction = undirected`;
* `ids = unique`: the agents have distinct identifiers;
* `communication = local`: an agent reads the memory of the agents on its own node;
* `timing = sync`: every agent acts in every round;
* `initial = dispersed`: one agent on each node;
* `knowledge = none`: the program does not depend on any graph parameter.

The axes the family ignores take their default values (`DefaultAssumptions`). -/
def DispersedAssumptions {k : ℕ} {V L : Type*} {Param Prog : Type*}
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k L) (pos₀ : Fin k → V)
    (readable : (Fin k → V) → V → Set (Fin k))
    (alg : Param → Prog) : Prop :=
  -- dynamics = static
  Graphs.Static G ∧
  -- direction = undirected
  Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
  -- ids = unique
  Graphs.UniqueIds id ∧
  -- communication = local
  (∀ pos v, readable pos v = Graphs.localReadable pos v) ∧
  -- timing = sync
  Schedule.AgentSync σ ∧
  -- initial = dispersed
  Graphs.Dispersed pos₀ ∧
  -- knowledge = none
  Problems.KnowsNothing alg

/-- The assumptions of the variant `dispersed` in full: the seven axes the survey
records for it, together with the defaults of the five axes it ignores.  The graph
at time `0` is the graph of the variant, because the graph is static. -/
def DispersedFullAssumptions {k : ℕ} {V L : Type*} {Param Prog : Type*}
    (G : Graphs.TemporalGraph V) [Fintype V] [(G 0).LocallyFinite]
    (σ : Schedule.RoundSchedule (Fin k)) (id : Graphs.Labelling k L)
    (pos₀ : Fin k → V) (readable : (Fin k → V) → V → Set (Fin k))
    (Follows : ℕ → Fin k → Prop) (alg : Param → Prog) : Prop :=
  DispersedAssumptions G σ id pos₀ readable alg ∧
    DefaultAssumptions (G 0) Follows

/-! ## The two values of the `knowledge` axis

The `knowledge` axis of the family has two values: `none` (level 0) and `n-delta`
(level 1).  The first says that the program is the same for every graph -- the
agents know neither `n`, `m`, `Δ` nor `D`; the second says that they may know `n`
and `Δ` ("upper bounds suffice where stated").  The class of graphs is the same in
both cases, but the class of programs the second one allows is larger. -/

/-- **Solving the family on a class of instances**: the program `alg` builds a BFS
tree of every graph of the class. -/
def SolvesOnClass (alg : SimpleGraph V → BFSOutput V) (Class : SimpleGraph V → Prop) : Prop :=
  ∀ G, Class G → BuildsBFSTree G (alg G)

/-- **The inclusion between the two values of the `knowledge` axis**: a program that
solves the family on *every* graph -- the value `none`, where the agents know no
graph parameter -- solves it in particular on every graph with at most `N` nodes and
maximum degree at most `D`, which is the class of the value `n-delta`.  This is the
direction of the atlas order `none < n-delta`: knowing more gives the agents fewer
instances to cope with, and the algorithm of the harder setting still works in the
easier one. -/
theorem solvesOnClass_none_imp_nDelta {V : Type*} [Fintype V]
    (alg : SimpleGraph V → BFSOutput V) (N D : ℕ)
    (h : SolvesOnClass alg (fun _ => True))
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Problems.KnowsNDelta G N D → BuildsBFSTree G (alg G) := by
  intro _
  exact h G trivial

/-- The `n-delta` value of the `knowledge` axis, read on an instance: the graph has
at most `N` nodes and maximum degree at most `D`.  It is the component
`Problems.KnowsNDelta` of `Problems/Exploration.lean`, used here. -/
theorem knowsNDelta_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N D : ℕ) :
    Problems.KnowsNDelta G N D ↔ Fintype.card V ≤ N ∧ G.maxDegree ≤ D :=
  Iff.rfl

/-! ## The trivial instances -/

/-- The one-node graph has a single node: the root. -/
theorem fin_one_eq_zero (v : Fin 1) : v = 0 := by
  apply Fin.ext
  have := v.isLt
  omega

/-- The two nodes of the two-node graph are different. -/
theorem one_ne_zero_of_Fin2 : ¬ ((1 : Fin 2) = (0 : Fin 2)) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- The **trivial instance** of the family: the graph with a single node. -/
def trivialGraph : SimpleGraph (Fin 1) := ⊥

/-- The output of the team on the trivial instance: the single node is the root,
and it has no parent. -/
def trivialOutput : BFSOutput (Fin 1) := ⟨0, fun _ => none⟩

/-- **The goal of the family is satisfiable**: on the one-node graph the agents have
built the BFS tree, which consists of that node alone. -/
theorem buildsBFSTree_trivial : BuildsBFSTree trivialGraph trivialOutput := by
  refine ⟨rfl, ?_⟩
  intro v hv
  exact absurd (fin_one_eq_zero v) hv

/-- **The goal of the family, with the root given, is satisfiable** on the same
trivial instance. -/
theorem buildsBFSTreeFrom_trivial :
    BuildsBFSTreeFrom trivialGraph 0 (fun _ => none) := by
  refine ⟨rfl, ?_⟩
  intro v hv
  exact absurd (fin_one_eq_zero v) hv

/-- The **two-node instance**: the graph `K_2`, the two nodes joined by an edge. -/
def twoNodeGraph : SimpleGraph (Fin 2) := ⊤

/-- The output of the team on the two-node graph when the second node is left
without a parent, although it is not the root. -/
def noParentOutput : BFSOutput (Fin 2) := ⟨0, fun _ => none⟩

/-- The output of the team on the two-node graph when the parent of the second node
is given, but the two nodes are **not** adjacent: the parent is then not a
neighbour, and the tree is not a BFS tree of the graph. -/
def notAdjacentOutput : BFSOutput (Fin 2) := ⟨0, fun v => if v = 1 then some 0 else none⟩

/-! ## A non-trivial instance: the path `0 — 1 — 2` -/

/-- The **path** `0 — 1 — 2`: three nodes in a line, the second one joined to the
other two. -/
def pathGraph : SimpleGraph (Fin 3) where
  Adj x y := (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
    (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)
  symm := ⟨fun x y h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;> omega⟩

/-- The output of the team on the path: the root is the first node, and every other
node has the node before it as its parent.  This is the tree the layer-by-layer
algorithm of the primer grows ("an agent gets depth `d` exactly when its distance to
`s` is `d`"). -/
def pathOutput : BFSOutput (Fin 3) :=
  { root := 0
  , parent := fun v => if v.val = 0 then none else if v.val = 1 then some 0 else some 1 }

/-- The distance between the first two nodes of the path is one. -/
theorem pathGraph_dist01 : pathGraph.dist 0 1 = 1 := by
  rw [pathGraph.dist_eq_one_iff_adj]
  simp [pathGraph]

/-- The distance between the two ends of the path is two. -/
theorem pathGraph_dist02 : pathGraph.dist 0 2 = 2 := by
  have h1 : pathGraph.Adj 0 1 := by simp [pathGraph]
  have h2 : pathGraph.Adj 1 2 := by simp [pathGraph]
  have hw : pathGraph.Walk 0 2 := .cons h1 (.cons h2 .nil)
  have hle : pathGraph.dist 0 2 ≤ 2 := by
    have h := pathGraph.dist_le (.cons h1 (.cons h2 .nil))
    simp at h
    exact h
  have hne1 : pathGraph.dist 0 2 ≠ 1 := by
    intro h
    have : pathGraph.Adj 0 2 := (pathGraph.dist_eq_one_iff_adj).mp h
    simp [pathGraph] at this
  have hne0 : pathGraph.dist 0 2 ≠ 0 := by
    intro h
    have hreach : pathGraph.Reachable 0 2 := ⟨hw⟩
    rcases (pathGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h with h | h
    · omega
    · exact h hreach
  omega

/-- **The goal of the family is satisfiable on a non-trivial instance**: on the path
`0 — 1 — 2` the team builds the BFS tree rooted at the first node. -/
theorem buildsBFSTree_path : BuildsBFSTree pathGraph pathOutput := by
  refine ⟨rfl, ?_⟩
  intro v hv
  fin_cases v
  · exact absurd rfl hv
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp [pathOutput]
    · simp [pathGraph]
    · show pathGraph.dist 0 0 + 1 = pathGraph.dist 0 1
      simp [pathGraph_dist01]
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp [pathOutput]
    · simp [pathGraph]
    · show pathGraph.dist 0 1 + 1 = pathGraph.dist 0 2
      simp [pathGraph_dist01, pathGraph_dist02]

/-! ## The goal of the family is not trivial -/

/-- **The goal of the family is not trivial**: the second node of the two-node graph
has no parent, although it is not the root. -/
theorem not_buildsBFSTree_of_noParent : ¬ BuildsBFSTree twoNodeGraph noParentOutput := by
  rintro ⟨hroot, hall⟩
  have hne : (1 : Fin 2) ≠ noParentOutput.root := by
    intro h
    exact one_ne_zero_of_Fin2 (h.trans (by rfl))
  have h1 := hall 1 hne
  rcases h1 with ⟨u, hu, _, _⟩
  simp [noParentOutput] at hu

/-- **The goal of the family is not trivial**: a parent that is not a neighbour of
its child does not make a BFS tree. -/
theorem not_buildsBFSTree_of_notAdjacent :
    ¬ BuildsBFSTree (⊥ : SimpleGraph (Fin 2)) notAdjacentOutput := by
  rintro ⟨hroot, hall⟩
  have hne : (1 : Fin 2) ≠ notAdjacentOutput.root := by
    intro h
    exact one_ne_zero_of_Fin2 (h.trans (by rfl))
  have h1 := hall 1 hne
  rcases h1 with ⟨u, hu, hadj, _⟩
  have hu0 : u = 0 := by
    have hparent : notAdjacentOutput.parent 1 = some 0 := by simp [notAdjacentOutput]
    rw [hparent] at hu
    exact (Option.some.inj hu).symm
  subst hu0
  exact absurd hadj (by simp)

/-! ## The trivial execution -/

/-- The **trivial system** of the family: one agent on the one-node graph, without
lights, which sees the node it is on and stays there. -/
def oneNodeSystem : Common.System (Fin 1) where
  Pos := Fin 1
  Light := Unit
  Snap := Fin 1
  Act := Unit
  Adv := Unit
  look := fun _ c _ => (c 0).1
  move := fun _ c _ _ => (c 0).1

/-- The trivial algorithm: the agent does nothing. -/
def oneNodeAlg : Common.Algorithm oneNodeSystem Unit where
  init := ()
  initLight := ()
  compute := fun s _ => (s, (), ())

/-- The trivial execution: no agent is ever activated, so the agent never moves and
the run does not change. -/
def oneNodeExec : Common.Execution oneNodeSystem oneNodeAlg where
  conf := fun _ _ => (((0 : Fin 1), ()), ())
  sched := fun _ => ∅
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [Common.step, oneNodeSystem, Set.mem_empty_iff_false]

/-- The output of the agent of the trivial execution: the only node is the root, it
has no parent and no children. -/
def oneNodeOutput : AgentOutput oneNodeSystem.Pos :=
  { root := (0 : Fin 1), parent := none, children := ∅ }

/-- **The goal of the family, read on an execution, is satisfiable**: in the trivial
execution the single agent has built the BFS tree of the one-node graph. -/
theorem executionBuildsBFSTree_trivial :
    ExecutionBuildsBFSTree oneNodeExec trivialGraph (fun _ _ => oneNodeOutput) 0 := by
  refine ⟨(0 : Fin 1), fun _ => none, ⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    exact absurd (fin_one_eq_zero v) hv
  · intro a
    rfl
  · intro a
    rfl
  · intro a
    ext u
    simp [childrenOf, oneNodeOutput, oneNodeExec]

/-- The output of an agent that claims a child it does not have: the one-node graph
has no child at all. -/
def wrongChildrenOutput : AgentOutput oneNodeSystem.Pos :=
  { root := (0 : Fin 1), parent := none, children := {(0 : Fin 1)} }

/-- **The goal of the family, read on an execution, is not trivial**: an agent that
claims a child it does not have does not build the tree. -/
theorem not_executionBuildsBFSTree_of_wrongChildren :
    ¬ ExecutionBuildsBFSTree oneNodeExec trivialGraph (fun _ _ => wrongChildrenOutput) 0 := by
  rintro ⟨r, parent, htree, hroot, hparent, hchildren⟩
  have hnone : parent ((oneNodeExec.conf 0 0).1.1) = none := by
    have h := hparent 0
    rw [show wrongChildrenOutput.parent = none from rfl] at h
    exact h.symm
  have hchild : parent ((oneNodeExec.conf 0 0).1.1) = some ((oneNodeExec.conf 0 0).1.1) := by
    have h := hchildren 0
    have hmem : ((oneNodeExec.conf 0 0).1.1) ∈ childrenOf parent ((oneNodeExec.conf 0 0).1.1) := by
      rw [← h]
      have heq : ((oneNodeExec.conf 0 0).1.1 : oneNodeSystem.Pos) = (0 : Fin 1) := rfl
      rw [heq]
      simp only [wrongChildrenOutput]
      rfl
    exact Set.mem_ofPred_eq.mp hmem
  exact absurd (hnone.symm.trans hchild) (by simp)

end MobilityMatters.Survey.BfsAgents
