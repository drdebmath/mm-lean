module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Decontamination/Models.lean`.
-/

/-!
# Network decontamination: the goal and the measures of the family

The survey's family `decontamination` ("Network decontamination", model
`mobile-agents-on-graphs`) has **four variants**.  A team of
**agents** must **clean** a network that starts entirely **contaminated**: a node is
cleaned when an agent stands on it, and it is **recontaminated** when it is joined to a
contaminated node by a path of **unguarded** nodes.  All the agents start at the **home
base** `s`, and the clean part of the network must stay **connected**.

The picture the survey draws is the one of [Ilcinkas2009Monotonicity], §1: "an
undirected connected graph can be seen as a system of tunnels contaminated by a toxic
gas.  In this latter setting, the searchers have to clear, i.e. to decontaminate, the
graph".  There, "a clear edge `e` is recontaminated as soon as there exists a path `P`
between `e` and a contaminated edge such that no searchers are occupying any vertex or
any edge of `P`"; the survey counts **nodes** rather than edges, and calls the agent
that stands on a clean node a **guard**.

The family is the one of [Barriere2002Capture], who introduced *contiguous search* by
mobile agents -- the agents cannot jump, and the clean part must stay connected -- and
who solved it on **trees** with a linear-time algorithm that computes the minimum team
and its strategy.  On **hypercubes**, [Flocchini2008Hypercubes] need
`Θ(n / √log n)` agents, the number that matches the pathwidth of the hypercube.  On
**unknown** graphs, [Ilcinkas2009Monotonicity] show that a **monotone** strategy -- no
clean node ever becomes contaminated again -- costs a factor `Θ(n / log n)` in agents
over the optimum.  On **dynamic** graphs (1-interval connected, the adversary removes and
restores edges), [Bar2026Monotone] clean monotonically with co-located agents, and there
the **edges** are contaminated as well as the nodes.

This file gives the family its **goal**, its **measures** and its **defaults**, once,
in the temporal vocabulary of `MobilityMatters.Common.Goals` and on top of the
Look–Compute–Move engine of `MobilityMatters.Common.Round`.  The spec predicate of the
family, `MobilityMatters.Specs.Decontaminates` (tagged `-- problem: decontamination`),
is *reused* here: the goal `Goal` is that predicate read over a run of the family, and
`goal_iff` splits it into the three parts it really has -- the initial contamination,
the rule of **recontamination**, and the fact that the network ends up clean.

## The variants, their assumptions, and their Lean components

Every assumption of every variant is defined **once**, in the layer it belongs to; the
table below says which definition each assumption of each variant uses, and which goal
the variant asks for.  The measures `Agents`, `MoveCost` and `DecontaminationTime` are those
of the three static variants; the dynamic variant has its own run type `DynRun`.

| variant | assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `trees` (the **standard** variant) | `dynamics=static`, `direction=undirected`, `knowledge=known`, `topology=tree`; `timing=async` (the default) | goal `TreesGoal`; `Graphs.Static`, `Graphs.Undirected`, `Problems.KnowsMap`, `Graphs.IsTreeTopology`; measures `Agents`, `MoveCost`, `DecontaminationTime` |
| `hypercube` | `dynamics=static`, `direction=undirected`, `knowledge=known`, `topology=hypercube`; `timing=async` (the default) | goal `HypercubeGoal` (connected and **monotone**, [Flocchini2008Hypercubes] p.169); `Graphs.Static`, `Graphs.Undirected`, `Problems.KnowsMap`, `Graphs.IsHypercube`; the same measures |
| `unknown-monotone` | `dynamics=static`, `direction=undirected`; `knowledge=unknown`, `topology=arbitrary`, `timing=async` (the defaults) | goal `UnknownMonotoneGoal`; `Graphs.Static`, `Graphs.Undirected`, `Problems.KnowsNothing`; the same measures |
| `dynamic-monotone` | `dynamics=1-interval`, `direction=undirected`, `knowledge=unknown`, `timing=sync` | two goals on the node-and-edge state `DynState`, read on the round graphs `G t`: `DynNodesGoal` (the upper bound, Theorem 5 of [Bar2026Monotone]) and `DynAllGoal` (Definition 5 and the lower bounds, Theorems 1 and 2); no model yet (hub task #194, follow-up FU-194) |

The components live in the layers of `DESIGN.md`: `Graphs.Static`, `Graphs.Undirected`,
`Graphs.IsTreeTopology` and `Graphs.IsHypercube` in
`MobilityMatters/Graphs/Dynamics.lean`; `Schedule.AgentAsync` in
`MobilityMatters/Common/Schedule.lean`; `Problems.KnowsMap` and `Problems.KnowsNothing`
in `MobilityMatters/Problems/Exploration.lean`.  The **defaults** of the family -- the
values the axes take in a variant that does not record them, and the axes the family
ignores -- are `defaultAssumptions` and `ignoredAxes` below.

**PENDING** -- the parts that do not exist yet:

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/Decontamination/<Variant>.lean`;
* the **agents' Look–Compute–Move system** with the **home base** -- the node at which
  all the agents start -- in `MobilityMatters/Graphs/AgentsRound.lean` (layer 1 of
  `DESIGN.md`); the system `decontaminationSystem` below is the part of it that the goal
  needs;
* the **search number** `mcs(G, v₀)`, the smallest team that clears a *known* graph in
  a monotone connected way, which is the optimum the competitive ratio of the variant
  `unknown-monotone` is measured against ([Ilcinkas2009Monotonicity], §1); it is the
  quantity the family needs for its *lower* bound, and it is PENDING in
  `MobilityMatters/Graphs/Topology.lean`.

## The goal variants

The family has no `goal` axis.  The three static variants ask for the same thing, with one
refinement; the dynamic variant asks for it on nodes and edges.  The decontamination itself is `Goal`; the **connectedness** of the clean
part, which the survey's statement of the family requires, is `CleanConnected`; and the
**monotonicity**, which is what the variant `unknown-monotone` adds, is `Monotone`.

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| decontamination | "All nodes are initially **contaminated** … the clean part must stay connected" | `Goal` (the spec predicate `Specs.Decontaminates`) together with `CleanConnected` |
| monotone decontamination | "a strategy is **monotone** if no clean node ever becomes contaminated again" | `Monotone` (in `HypercubeGoal` and `UnknownMonotoneGoal`) |
| dynamic, nodes | [Bar2026Monotone] Theorem 5 and Remark 5, p.17-18: every vertex is cleaned, monotonically | `DynNodesGoal` |
| dynamic, nodes and edges | [Bar2026Monotone] Definition 5, p.5: "Decontaminates all vertices and all existing edges" and "Ensures monotonicity by preventing any recontamination" | `DynAllGoal` (every **recurrent** edge, `Recurrent`, is clean) |

The **home base** at which all the agents start is `StartsAt`; it is a precondition of
the results of the family, not a part of its goal.

## The measures

* `Agents` is the **number of agents** of the team -- the primary measure of the family
  ("**Agents** is the number needed", the survey's statement);
* `MoveCost` is the number of **moves**, a move being the traversal of one edge by one
  agent;
* `DecontaminationTime` is the round at which the network is clean.

## What is proved here

The goals are not vacuous and they are not trivial.  `trivial_goal` shows that the goal
of the family is met on a trivial instance -- the two-node path, with one agent that
guards the home base and one that walks to the other node -- and `stuck_not_goal` shows
that it can fail: a single agent that never leaves the home base never cleans the other
node.  `walk_goal` and `walk_not_monotone` show that the monotone goal of the variant
`unknown-monotone` is *strictly* stronger than the goal of the family: a run that
cleans the network may recontaminate a node on the way.  `trivial_hypercubeGoal` and
`stuck_not_hypercubeGoal` are the two facts for the monotone goal of the variant
`hypercube`, which implies the goal of `trees` (`hypercubeGoal_treesGoal`).

For the variant `dynamic-monotone`, on the two-node path present in every round:
`trivialDyn_nodesGoal` and `trivialDyn_allGoal` (the goals are met), `stuckDyn_rules`
with `stuckDyn_not_nodesGoal` and `stuckDyn_not_allGoal` (a run that obeys the rules and
fails), and `guardedDyn_nodesGoal_not_allGoal` (the full goal is strictly stronger than
the node goal: two guards that never traverse the edge leave it contaminated).

| source | Lean name | status |
|---|---|---|
| [Flocchini2008Hypercubes] p.169, monotone connected node search | `HypercubeGoal`, `hypercubeGoal_treesGoal` | definition; implication and sanity facts PROVED |
| [Bar2026Monotone] p.4, node and edge contamination, recontamination on present edges | `DynState`, `DynRecontamination` | definition |
| [Bar2026Monotone] Theorem 5 / Remark 5 | `DynNodesGoal` | definition; sanity facts PROVED |
| [Bar2026Monotone] Definition 5 | `DynAllGoal`, `dynAllGoal_dynNodesGoal` | definition; sanity facts PROVED |
| the rows of `dynamic-monotone` and `hypercube` | `Claims.decontamination.*` | not proved here (hub task #194 is an audit) |

[Barriere2002Capture]: https://doi.org/10.1145/564870.564906
[Flocchini2008Hypercubes]: https://doi.org/10.1002/net.20240
[Ilcinkas2009Monotonicity]: https://doi.org/10.1007/s00446-009-0089-1
[Bar2026Monotone]: https://arxiv.org/abs/2511.18315
-/

namespace MobilityMatters.Survey.Decontamination

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The state of a decontamination -/

/-- The state of a decontamination in one round: the node of every agent, and the set of
the **contaminated** nodes.  A node that is not contaminated is **clean**; a node with an
agent on it is **guarded**. -/
structure State (V : Type*) (k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → V
  /-- the contaminated nodes -/
  contaminated : Set V

/-- A **run of a decontamination**: one state per round. -/
abbrev Run (V : Type*) (k : ℕ) := ℕ → State V k

/-- The agents of a run all start at the **home base** `s`.  This is part of the setting
of the family ("Agents move along edges from a home base `s`, the node where they all
start"), and a precondition of the results of the family rather than a part of its
goal. -/
def StartsAt (c : Run V k) (s : V) : Prop := ∀ a, (c 0).pos a = s

/-! ## The goal of the family -/

/-- **The goal of the family**: the network is decontaminated.  This is the spec predicate
`MobilityMatters.Specs.Decontaminates` read on a run of the family: the network starts
contaminated, except for the nodes the agents stand on; the contamination spreads along
the paths of unguarded nodes; and at some round no node is contaminated any more. -/
-- problem: decontamination
def Goal (G : SimpleGraph V) (c : Run V k) : Prop :=
  Decontaminates G (fun t a => (c t).pos a) (fun t => (c t).contaminated)

/-- The **initial contamination** of a run: every node but those the agents stand on is
contaminated.  This is the first part of the goal of the family. -/
def InitiallyContaminated (c : Run V k) : Prop :=
  (c 0).contaminated = (Set.range (c 0).pos)ᶜ

/-- The **rule of recontamination** of a run: in every round the contaminated nodes are
exactly the ones that the contamination reaches along the paths of unguarded nodes.  This
is the second part of the goal of the family. -/
def Recontamination (G : SimpleGraph V) (c : Run V k) : Prop :=
  ∀ t, (c (t + 1)).contaminated =
    recontaminate G (c t).contaminated (Set.range (c (t + 1)).pos)

/-- The network is **clean**: at some round no node is contaminated.  This is the third
part of the goal of the family. -/
def Clean (c : Run V k) : Prop := ∃ T, (c T).contaminated = ∅

/-- **The goal of the family is the three parts it really has**: the initial
contamination, the rule of recontamination, and the fact that the network ends up
clean. -/
theorem goal_iff (G : SimpleGraph V) (c : Run V k) :
    Goal G c ↔ InitiallyContaminated c ∧ Recontamination G c ∧ Clean c := by
  have h : Decontaminates G (fun t a => (c t).pos a) (fun t => (c t).contaminated) ↔
      (c 0).contaminated = (Set.range (c 0).pos)ᶜ ∧
        (∀ t, (c (t + 1)).contaminated =
          recontaminate G (c t).contaminated (Set.range (c (t + 1)).pos)) ∧
        (∃ T, (c T).contaminated = ∅) := by
    simp only [Decontaminates]
  rw [Goal, h]
  rfl

/-! ## Monotonicity and connectedness -/

/-- A run is **monotone** when the clean part only grows: a node that is clean stays
clean.  This is the extra requirement of the variant `unknown-monotone`
([Ilcinkas2009Monotonicity], §1: "a search strategy is monotone: the contaminated part
of the graph never grows"). -/
def Monotone (c : Run V k) : Prop :=
  ∀ t, (c (t + 1)).contaminated ⊆ (c t).contaminated

/-- The **clean part of the network is connected** when any two clean nodes are joined by
a path of clean nodes.  The survey's statement of the family requires this of every
strategy ("the clean part must stay connected"), and it is the second half of the
*connected* property of [Ilcinkas2009Monotonicity], §1: "at any step of the strategy,
the clear part of the graph induces a connected subgraph". -/
def CleanConnected (G : SimpleGraph V) (c : Run V k) : Prop :=
  ∀ t, ∀ u v, u ∉ (c t).contaminated → v ∉ (c t).contaminated →
    Relation.ReflTransGen
      (fun x y => G.Adj x y ∧ x ∉ (c t).contaminated ∧ y ∉ (c t).contaminated) u v

/-! ## The goal of each variant -/

/-- The goal of the variant `trees`: the network is decontaminated, and its clean part
stays connected.  The strategy of [Barriere2002Capture] is contiguous -- the agents
cannot jump -- and the clean part stays connected. -/
def TreesGoal (G : SimpleGraph V) (c : Run V k) : Prop :=
  Goal G c ∧ CleanConnected G c

/-- The goal of the variant `hypercube`: the network is decontaminated, its clean part
stays connected, and the strategy is **monotone**.  [Flocchini2008Hypercubes], §2 p.169:
"we use the term decontamination to refer to a connected monotone node search"; their
algorithm `Clean` is monotone (Theorem 2, p.172) and their lower bound is a bound on
connected monotone strategies (Theorem 1, p.169).  It implies the goal of the variant
`trees` (`hypercubeGoal_treesGoal`); the goal of `trees` is unchanged (hub task #194). -/
def HypercubeGoal (G : SimpleGraph V) (c : Run V k) : Prop :=
  Goal G c ∧ CleanConnected G c ∧ Monotone c

/-- The goal of the variant `unknown-monotone`: the network is decontaminated, its clean
part stays connected, and the strategy is **monotone** -- no clean node ever becomes
contaminated again ([Ilcinkas2009Monotonicity], §1). -/
def UnknownMonotoneGoal (G : SimpleGraph V) (c : Run V k) : Prop :=
  Goal G c ∧ CleanConnected G c ∧ Monotone c

/-- The monotone goal implies the goal of the family: monotonicity is an extra
requirement. -/
theorem unknownMonotoneGoal_goal {G : SimpleGraph V} {c : Run V k}
    (h : UnknownMonotoneGoal G c) : Goal G c := h.1

/-- The monotone goal implies the goal of the variant `trees`. -/
theorem unknownMonotoneGoal_treesGoal {G : SimpleGraph V} {c : Run V k}
    (h : UnknownMonotoneGoal G c) : TreesGoal G c := ⟨h.1, h.2.1⟩

/-- The monotone goal implies the goal of the variant `hypercube`. -/
theorem unknownMonotoneGoal_hypercubeGoal {G : SimpleGraph V} {c : Run V k}
    (h : UnknownMonotoneGoal G c) : HypercubeGoal G c := ⟨h.1, h.2.1, h.2.2⟩

/-- The goal of the variant `hypercube` implies the goal of the variant `trees`: it adds
monotonicity. -/
theorem hypercubeGoal_treesGoal {G : SimpleGraph V} {c : Run V k}
    (h : HypercubeGoal G c) : TreesGoal G c := ⟨h.1, h.2.1⟩

/-! ## The measures of the family -/

/-- The **number of agents** of the team: the primary measure of the family ("**Agents**
is the number needed", the survey's statement).  Every lower bound of the family is a
lower bound on this number: two agents are needed as soon as the network has a cycle,
`Θ(n / √log n)` on a hypercube, and a factor `Θ(n / log n)` more than the optimum on an
unknown graph. -/
def Agents (_c : Run V k) : ℕ := k

/-- The **cost** of a run up to round `T`: the number of times an agent changes node
between two consecutive rounds, a **move** being the traversal of one edge by one agent.
This is the secondary measure of the family. -/
noncomputable def MoveCost (c : Run V k) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, ∑ a : Fin k, if (c (t + 1)).pos a = (c t).pos a then 0 else 1

/-- The **time** of a decontamination: the first round at which the network is clean.
This is the round measure of the family; the survey also counts the **moves**, which is
`MoveCost`. -/
noncomputable abbrev DecontaminationTime (c : Run V k) (h : Clean c) : ℕ :=
  Measures.firstTime (P := fun s : State V k => s.contaminated = ∅) (c := c) h

/-- In the round of the decontamination time, the network is clean. -/
theorem decontaminationTime_spec {c : Run V k} (h : Clean c) :
    (c (DecontaminationTime c h)).contaminated = ∅ :=
  Measures.firstTime_spec (P := fun s : State V k => s.contaminated = ∅) (c := c) (h := h)

/-- The decontamination time is the least round at which the network is clean. -/
theorem decontaminationTime_le_iff {c : Run V k} (h : Clean c) (t : ℕ) :
    DecontaminationTime c h ≤ t ↔ ∃ s ≤ t, (c s).contaminated = ∅ :=
  Measures.firstTime_le_iff (P := fun s : State V k => s.contaminated = ∅) (c := c) (h := h) t

/-! ## The Look–Compute–Move system of the family -/

/-- The **system of a decontamination**: `k` agents on the graph `G`.  The position of an
agent is a node of `G`; the agents have no light (they are **oblivious**); the view of an
agent is the node it stands on; and an action is the node the agent moves to, which it
may only do along an edge. -/
noncomputable def decontaminationSystem (G : SimpleGraph V) (k : ℕ) : System (Fin k) where
  Pos := V
  Light := Unit
  Snap := V
  Act := V
  Adv := Unit
  look := fun _ c i => (c i).1
  move := fun _ c i a => if G.Adj (c i).1 a then a else (c i).1

/-- The **positions** of the agents in an execution of the system of the family. -/
def positions {G : SimpleGraph V} {k : ℕ} {S : Type*}
    {alg : Algorithm (decontaminationSystem G k) S}
    (e : Execution (decontaminationSystem G k) alg) : ℕ → Fin k → V :=
  fun t a => (e.conf t a).1.1

/-- The **run of a decontamination** read off an execution of the system of the family:
the node of every agent, and the contaminated set, which is a property of the
environment and not of the engine. -/
def runOf {G : SimpleGraph V} {k : ℕ} {S : Type*}
    {alg : Algorithm (decontaminationSystem G k) S}
    (C : ℕ → Set V) (e : Execution (decontaminationSystem G k) alg) : Run V k :=
  fun t =>
    { pos := fun a => (e.conf t a).1.1
      contaminated := C t }

/-! ## The defaults of the family -/

/-- The **standard setting** of the family: the assumptions of the variant `trees`, which
the survey marks as the standard one (`"standard": true` in
`data/problems/decontamination.json`). -/
def standardAssumptions : MobilityMatters.Formalization.Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "known"),
    ("topology", "tree")]

/-- The **default values** of the axes of the family: an axis that a variant does not
record takes the **level-0** value of the axis.  The variants of the family that leave
the `knowledge` and the `topology` axes out are the ones on an **unknown** graph, with
an **arbitrary** topology, and every variant of the family leaves the `timing` axis out,
so that the family is the **asynchronous** one. -/
def defaultAssumptions : MobilityMatters.Formalization.Assumptions :=
  [("knowledge", "unknown"), ("timing", "async"), ("topology", "arbitrary")]

/-- The axes the family **ignores**: the survey's `ignore_axes` for
`data/problems/decontamination.json`.  The model of the family says nothing about the
number of agents, their identifiers, the faults they may suffer, their communication,
their initial configuration, the memory of the nodes, the identifiers of the nodes, and
the randomness of the algorithm. -/
def ignoredAxes : List String :=
  ["count", "ids", "faults", "communication", "initial", "node-memory", "node-ids",
    "algorithm"]

/-- The **effective assumptions** of a variant: the assumptions the survey records for
it, together with the default value of every axis it leaves out. -/
def effectiveAssumptions (recorded : MobilityMatters.Formalization.Assumptions) :
    MobilityMatters.Formalization.Assumptions :=
  recorded ++ defaultAssumptions

/-! ## The assumptions of the variants, in the components of the layers -/

/-- The assumptions of the variant `trees`: a static undirected graph, a **tree**, and a
**map** of the tree for the agents. -/
def TreesAssumptions {V : Type*} (G : SimpleGraph V) (M : SimpleGraph V) : Prop :=
  Graphs.Static (fun _ => G) ∧ Graphs.Undirected (Graphs.toDigraph G) ∧
    Graphs.IsTreeTopology G ∧ Problems.KnowsMap G M

/-- The assumptions of the variant `hypercube`: the same, with a **hypercube**. -/
def HypercubeAssumptions {V : Type*} (G : SimpleGraph V) (M : SimpleGraph V) : Prop :=
  Graphs.Static (fun _ => G) ∧ Graphs.Undirected (Graphs.toDigraph G) ∧
    Graphs.IsHypercube G ∧ Problems.KnowsMap G M

/-- The assumptions of the variant `unknown-monotone`: a static undirected graph, and a
protocol that is the same for every graph -- the agents know nothing about the network
they are sent into. -/
def UnknownMonotoneAssumptions {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (alg : SimpleGraph V → Schedule.RoundSchedule (Fin k)) : Prop :=
  Graphs.Static (fun _ => G) ∧ Graphs.Undirected (Graphs.toDigraph G) ∧
    Problems.KnowsNothing alg

/-! ## Recontamination: the lemmas of the semantics -/

/-- **Recontamination does not spread from a guarded node**: when every contaminated node
is guarded, nothing is contaminated any more. -/
theorem recontaminate_eq_empty_of_guarded {G : SimpleGraph V} {C occ : Set V}
    (h : C ⊆ occ) : recontaminate G C occ = ∅ := by
  ext v
  simp only [recontaminate, Set.mem_ofPred_eq]
  constructor
  · intro hv
    obtain ⟨u, huC, huocc, -⟩ := hv.2
    exact absurd (h huC) huocc
  · intro hv
    simp at hv

/-- **Recontamination does not pass a guard**: when every neighbour of a contaminated node
is guarded, the contaminated nodes stay exactly the contaminated ones that are not
guarded.  (This is the rule of [Ilcinkas2009Monotonicity], §1: a clear node is
recontaminated only if there is a path to a contaminated node that no agent stands on.) -/
theorem recontaminate_eq_of_guarded_neighbours {G : SimpleGraph V} {C occ : Set V}
    (h : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ occ) :
    recontaminate G C occ = C \ occ := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, huC, huocc, hpath⟩ := hv.2
    have hkey : ∀ {b : V},
        Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∉ occ ∧ y ∉ occ) u b → b ∈ C := by
      intro b hab
      induction hab with
      | refl => exact huC
      | @tail m n _ hcb ih =>
          obtain ⟨hAdj, _, hcocc⟩ := hcb
          exact absurd (h m ih n hAdj) hcocc
    exact ⟨hkey hpath, hv.1⟩
  · intro hv
    obtain ⟨hvc, hvocc⟩ := hv
    exact ⟨hvocc, ⟨v, hvc, hvocc, Relation.ReflTransGen.refl⟩⟩

/-- **A guarded node is reached from nowhere**: if every neighbour of `u` is guarded, the
only node that `u` reaches through unguarded nodes is `u` itself. -/
theorem guarded_reaches_only_itself {G : SimpleGraph V} {occ : Set V} {u : V}
    (h : ∀ w, G.Adj u w → w ∈ occ) {v : V}
    (hp : Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∉ occ ∧ y ∉ occ) u v) :
    v = u := by
  induction hp with
  | refl => rfl
  | @tail m n _ hcb ih =>
      obtain ⟨hAdj, _, hcocc⟩ := hcb
      have hmu : m = u := ih
      subst hmu
      exact absurd (h n hAdj) hcocc

/-! ## The two networks of the instances -/

/-- The **two-node path** `0 - 1`: the smallest network of the family. -/
def path2 : SimpleGraph (Fin 2) where
  Adj x y := x ≠ y
  symm := ⟨fun x y h => Ne.symm h⟩
  loopless := ⟨fun (x : Fin 2) h => absurd h (by simp)⟩

/-- The **three-node path** `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj x y := x.val + y.val = 1 ∨ x.val + y.val = 3
  symm := ⟨fun _x _y h => by rcases h with h | h <;> omega⟩
  loopless := ⟨fun x h => by
    have h' : x.val + x.val = 1 ∨ x.val + x.val = 3 := h
    rcases h' with h' | h' <;> omega⟩

/-- The only edge of the two-node path joins the node `0` to the node `1`. -/
theorem path2_adj_of_one {w : Fin 2} (h : path2.Adj 1 w) : w = 0 := by
  have hw : w ≠ 1 := fun h' => h h'.symm
  fin_cases w
  · rfl
  · exact absurd rfl hw

/-- The only neighbour of the node `2` of the three-node path is the node `1`. -/
theorem path3_adj_of_two {w : Fin 3} (h : path3.Adj 2 w) : w = 1 := by
  fin_cases w <;> simp_all [path3]

/-- In the three-node path, the neighbour of the node `1` or of the node `2` that is not
the node `0` is again the node `1` or the node `2`. -/
theorem path3_adj_of_unguarded {b c : Fin 3} (h : path3.Adj b c)
    (hb : b = 1 ∨ b = 2) (hc : c ≠ 0) : c = 1 ∨ c = 2 := by
  rcases hb with rfl | rfl <;> fin_cases c <;> simp_all [path3]

/-- In the three-node path, the nodes that can be reached from the node `1` or the node
`2` without passing through the guarded node `0` are the nodes `1` and `2`. -/
theorem path3_reach {occ : Set (Fin 3)} (hocc : occ = {0}) {u v : Fin 3}
    (h : Relation.ReflTransGen (fun x y => path3.Adj x y ∧ x ∉ occ ∧ y ∉ occ) u v) :
    u = 1 ∨ u = 2 → v = 1 ∨ v = 2 := by
  induction h with
  | refl => intro hu; exact hu
  | @tail b c _ hcb ih =>
      intro hu
      obtain ⟨hAdj, _, hcocc⟩ := hcb
      have hcne : c ≠ 0 := by simpa [hocc] using hcocc
      exact path3_adj_of_unguarded hAdj (ih hu) hcne

/-- **Recontamination on the three-node path**: when the node `0` is guarded, the
contamination of the node `2` reaches the node `1`. -/
theorem recontaminate_path3_left :
    recontaminate path3 ({0, 2} : Set (Fin 3)) {0} = {1, 2} := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huocc, hpath⟩ := hv.2
    have hu2 : u = 2 := by
      rcases hu with rfl | rfl
      · exact absurd (by simp) huocc
      · rfl
    have hv' : v = 1 ∨ v = 2 :=
      path3_reach (occ := ({0} : Set (Fin 3))) rfl hpath (Or.inr hu2)
    rcases hv' with rfl | rfl
    · simp
    · simp
  · intro hv
    rcases hv with rfl | rfl
    · -- the node `1` is reached from the node `2`
      refine ⟨by simp, ⟨2, Or.inr rfl, by simp, ?_⟩⟩
      exact Relation.ReflTransGen.single ⟨by simp [path3], by simp, by simp⟩
    · -- the node `2` is contaminated already
      refine ⟨by simp, ⟨2, Or.inr rfl, by simp, ?_⟩⟩
      exact Relation.ReflTransGen.refl

/-- **Recontamination on the three-node path**: when the node `1` is guarded, the
contamination of the node `2` reaches nothing else. -/
theorem recontaminate_path3_middle :
    recontaminate path3 ({1, 2} : Set (Fin 3)) {1} = {2} := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huocc, hpath⟩ := hv.2
    have hu2 : u = 2 := by
      rcases hu with rfl | rfl
      · exact absurd (by simp) huocc
      · rfl
    subst hu2
    have hv' : v = 2 :=
      guarded_reaches_only_itself (G := path3) (occ := ({1} : Set (Fin 3))) (u := 2)
        (fun w hw => by rw [path3_adj_of_two hw]; simp) hpath
    rw [hv']
    simp
  · intro hv
    have hv' : v = 2 := Set.mem_singleton_iff.mp hv
    subst hv'
    refine ⟨by simp, ⟨2, Or.inr rfl, by simp, ?_⟩⟩
    exact Relation.ReflTransGen.refl

/-! ## The trivial instance -/

/-- The **trivial instance** of the family: the two-node path, and two agents.  The first
agent stands on the node `0` from the start; the second one stands there too in the
first round, and walks to the node `1` in the second round, where it stays.  The node
`1` is contaminated until then, and the network is clean from the second round on. -/
def trivialPos (t : ℕ) (a : Fin 2) : Fin 2 :=
  if a = 0 then 0 else if t = 0 then 0 else 1

/-- The contaminated nodes of the trivial instance: the node `1` in the first round, and
none after that. -/
def trivialContaminated (t : ℕ) : Set (Fin 2) := if t = 0 then {1} else ∅

/-- The **trivial run** of the family. -/
def trivialRun : Run (Fin 2) 2 :=
  fun t => { pos := trivialPos t, contaminated := trivialContaminated t }

/-- The first agent of the trivial instance never moves. -/
theorem trivialPos_zero (t : ℕ) : trivialPos t 0 = 0 := by
  simp [trivialPos]

/-- The second agent of the trivial instance walks to the node `1` in the second round. -/
theorem trivialPos_one {t : ℕ} (ht : t ≠ 0) : trivialPos t 1 = 1 := by
  simp [trivialPos, ht]

/-- In the first round the agents of the trivial instance are both on the node `0`. -/
theorem trivialPos_zero_round : trivialPos 0 = fun _ => 0 := by
  funext a
  simp [trivialPos]

/-- The complement of the node `0` among the two nodes. -/
theorem compl_singleton_fin2 : ({0} : Set (Fin 2))ᶜ = {1} := by
  ext v
  fin_cases v <;> simp

/-- The trivial instance starts with the node `1` contaminated and the node `0` clean. -/
theorem trivial_initiallyContaminated : InitiallyContaminated trivialRun := by
  have hrange : Set.range (trivialPos 0) = ({0} : Set (Fin 2)) := by
    rw [trivialPos_zero_round]
    exact Set.range_const
  have hcontaminated : trivialContaminated 0 = ({1} : Set (Fin 2)) := by
    simp [trivialContaminated]
  show trivialContaminated 0 = (Set.range (trivialPos 0))ᶜ
  rw [hcontaminated, hrange, compl_singleton_fin2]

/-- The trivial instance obeys the rule of recontamination. -/
theorem trivial_recontamination : Recontamination path2 trivialRun := by
  intro t
  by_cases ht : t = 0
  · -- in the second round both nodes are guarded
    subst ht
    have hrange : Set.range (trivialPos 1) = ({0, 1} : Set (Fin 2)) := by
      ext v
      constructor
      · intro hv
        rcases hv with ⟨a, ha⟩
        fin_cases a
        · simp [trivialPos] at ha
          subst ha
          simp
        · simp [trivialPos] at ha
          subst ha
          simp
      · intro hv
        have hv' : v = 0 ∨ v = 1 := by simpa using hv
        rcases hv' with rfl | rfl
        · exact ⟨0, trivialPos_zero 1⟩
        · exact ⟨1, trivialPos_one (by omega)⟩
    have hcontaminated0 : trivialContaminated 0 = ({1} : Set (Fin 2)) := by
      simp [trivialContaminated]
    have hcontaminated1 : trivialContaminated 1 = (∅ : Set (Fin 2)) := by
      simp [trivialContaminated]
    show trivialContaminated 1 =
      recontaminate path2 (trivialContaminated 0) (Set.range (trivialPos 1))
    rw [hcontaminated1, hcontaminated0, hrange]
    have hsub : ({1} : Set (Fin 2)) ⊆ ({0, 1} : Set (Fin 2)) := by
      intro u hu
      have hu' : u = 1 := Set.mem_singleton_iff.mp hu
      subst hu'
      simp
    exact (recontaminate_eq_empty_of_guarded (G := path2) (C := ({1} : Set (Fin 2)))
      (occ := ({0, 1} : Set (Fin 2))) hsub).symm
  · -- from the second round on nothing is contaminated
    have hcontaminated : trivialContaminated t = (∅ : Set (Fin 2)) := by
      simp [trivialContaminated, ht]
    have hcontaminated' : trivialContaminated (t + 1) = (∅ : Set (Fin 2)) := by
      simp [trivialContaminated]
    show trivialContaminated (t + 1) =
      recontaminate path2 (trivialContaminated t) (Set.range (trivialPos (t + 1)))
    rw [hcontaminated', hcontaminated]
    have hsub : (∅ : Set (Fin 2)) ⊆ Set.range (trivialPos (t + 1)) := by simp
    exact (recontaminate_eq_empty_of_guarded (G := path2) (C := (∅ : Set (Fin 2)))
      (occ := Set.range (trivialPos (t + 1))) hsub).symm

/-- The trivial instance cleans the network in the second round. -/
theorem trivial_clean : Clean trivialRun := by
  refine ⟨1, ?_⟩
  show trivialContaminated 1 = ∅
  simp [trivialContaminated]

/-- The clean part of the trivial instance is connected: it is the node `0` in the first
round, and the two nodes of the path afterwards. -/
theorem trivial_cleanConnected : CleanConnected path2 trivialRun := by
  intro t u v hu hv
  by_cases ht : t = 0
  · -- the clean part is the node `0`
    have hu1 : u ≠ (1 : Fin 2) := by
      intro h
      apply hu
      simp [trivialRun, trivialContaminated, ht, h]
    have hv1 : v ≠ (1 : Fin 2) := by
      intro h
      apply hv
      simp [trivialRun, trivialContaminated, ht, h]
    have hu0 : u = 0 := by
      fin_cases u
      · rfl
      · exact absurd rfl hu1
    have hv0 : v = 0 := by
      fin_cases v
      · rfl
      · exact absurd rfl hv1
    subst hu0
    subst hv0
    exact Relation.ReflTransGen.refl
  · -- the clean part is the whole path
    by_cases huv : u = v
    · subst huv
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨huv, by simp [trivialRun, trivialContaminated, ht],
        by simp [trivialRun, trivialContaminated, ht]⟩

/-- The trivial instance is monotone: the clean part only grows. -/
theorem trivial_monotone : Monotone trivialRun := by
  intro t
  show trivialContaminated (t + 1) ⊆ trivialContaminated t
  by_cases ht : t = 0
  · simp [trivialContaminated, ht]
  · simp [trivialContaminated, ht]

/-- The trivial instance meets the goal of the family. -/
theorem trivial_goal : Goal path2 trivialRun :=
  (goal_iff path2 trivialRun).2
    ⟨trivial_initiallyContaminated, trivial_recontamination, trivial_clean⟩

/-- The trivial instance meets the goal of the variant `trees`. -/
theorem trivial_treesGoal : TreesGoal path2 trivialRun :=
  ⟨trivial_goal, trivial_cleanConnected⟩

/-- The trivial instance meets the goal of the variant `hypercube`. -/
theorem trivial_hypercubeGoal : HypercubeGoal path2 trivialRun :=
  ⟨trivial_goal, trivial_cleanConnected, trivial_monotone⟩

/-- The trivial instance meets the goal of the variant `unknown-monotone`. -/
theorem trivial_unknownMonotoneGoal : UnknownMonotoneGoal path2 trivialRun :=
  ⟨trivial_goal, trivial_cleanConnected, trivial_monotone⟩

/-- The trivial instance uses two agents. -/
theorem trivial_agents : Agents trivialRun = 2 := rfl

/-- The agents of the trivial instance start at the home base `0`. -/
theorem trivial_startsAt : StartsAt trivialRun 0 := by
  intro a
  fin_cases a
  · exact trivialPos_zero 0
  · exact trivialPos_zero 0

/-- The trivial instance cleans the network in one move. -/
theorem trivial_moveCost : MoveCost trivialRun 2 = 1 := by
  simp [MoveCost, trivialRun, trivialContaminated, trivialPos]

/-! ## The goal is not trivial -/

/-- A run in which the single agent stands on the node `0` for ever: the node `1` stays
contaminated, and the network is never cleaned.  This is the survey's lower-bound
picture: "as soon as the agent steps to a neighbour, `s` is unguarded, and its other
neighbour is still contaminated, so `s` becomes contaminated again". -/
def stuckPos (_t : ℕ) (_a : Fin 1) : Fin 2 := 0

/-- The contaminated nodes of the stuck run: the node `1`, for ever. -/
def stuckContaminated (_t : ℕ) : Set (Fin 2) := {1}

/-- The **stuck run**: one agent, on the home base, for ever. -/
def stuckRun : Run (Fin 2) 1 :=
  fun t => { pos := stuckPos t, contaminated := stuckContaminated t }

/-- The stuck run starts with the node `1` contaminated and the node `0` clean. -/
theorem stuck_initiallyContaminated : InitiallyContaminated stuckRun := by
  have hrange : Set.range (stuckPos 0) = ({0} : Set (Fin 2)) := by
    rw [show stuckPos 0 = fun _ => 0 from rfl]
    exact Set.range_const
  show stuckContaminated 0 = (Set.range (stuckPos 0))ᶜ
  rw [show stuckContaminated 0 = ({1} : Set (Fin 2)) by rfl, hrange,
    compl_singleton_fin2]

/-- The stuck run obeys the rule of recontamination: the node `1` is contaminated for
ever, because the agent guards the node `0` and the only neighbour of the node `1` is
the node `0`. -/
theorem stuck_recontamination : Recontamination path2 stuckRun := by
  intro t
  have hneighbours : ∀ u ∈ ({1} : Set (Fin 2)),
      ∀ w, path2.Adj u w → w ∈ ({0} : Set (Fin 2)) := by
    intro u hu w hw
    simp only [Set.mem_singleton_iff] at hu
    subst hu
    have hw0 : w = 0 := path2_adj_of_one hw
    simp only [Set.mem_singleton_iff]
    exact hw0
  have hrange : Set.range (stuckPos (t + 1)) = ({0} : Set (Fin 2)) := by
    rw [show stuckPos (t + 1) = fun _ => 0 from rfl]
    exact Set.range_const
  show stuckContaminated (t + 1) =
    recontaminate path2 (stuckContaminated t) (Set.range (stuckPos (t + 1)))
  rw [show stuckContaminated (t + 1) = ({1} : Set (Fin 2)) by rfl,
    show stuckContaminated t = ({1} : Set (Fin 2)) by rfl, hrange]
  have hre := recontaminate_eq_of_guarded_neighbours (G := path2)
    (C := ({1} : Set (Fin 2))) (occ := ({0} : Set (Fin 2))) hneighbours
  rw [hre]
  simp

/-- The stuck run never cleans the network. -/
theorem stuck_not_clean : ¬ Clean stuckRun := by
  rintro ⟨T, hT⟩
  have hmem : (1 : Fin 2) ∈ (stuckRun T).contaminated := by
    simp [stuckRun, stuckContaminated]
  rw [hT] at hmem
  simp at hmem

/-- The stuck run does not meet the goal of the family. -/
theorem stuck_not_goal : ¬ Goal path2 stuckRun := by
  intro h
  exact stuck_not_clean ((goal_iff path2 stuckRun).1 h).2.2

/-- The stuck run does not meet the goal of the variant `trees`. -/
theorem stuck_not_treesGoal : ¬ TreesGoal path2 stuckRun := by
  intro h
  exact stuck_not_goal h.1

/-- The stuck run does not meet the goal of the variant `hypercube`. -/
theorem stuck_not_hypercubeGoal : ¬ HypercubeGoal path2 stuckRun := by
  intro h
  exact stuck_not_goal h.1

/-- The stuck run does not meet the goal of the variant `unknown-monotone`. -/
theorem stuck_not_unknownMonotoneGoal : ¬ UnknownMonotoneGoal path2 stuckRun := by
  intro h
  exact stuck_not_goal h.1

/-! ## Monotonicity is an extra requirement -/

/-- A run in which the single agent walks the three-node path `1`, `0`, `1`, `2`: the
node `1` is clean in the first round and contaminated again in the second one, and the
network is clean from the fourth round on. -/
def walkPos (t : ℕ) (_a : Fin 1) : Fin 3 :=
  if t = 0 then 1 else if t = 1 then 0 else if t = 2 then 1 else 2

/-- The contaminated nodes of the walking run. -/
def walkContaminated (t : ℕ) : Set (Fin 3) :=
  if t = 0 then {0, 2} else if t = 1 then {1, 2} else if t = 2 then {2} else ∅

/-- The **walking run**. -/
def walkRun : Run (Fin 3) 1 :=
  fun t => { pos := walkPos t, contaminated := walkContaminated t }

/-- The complement of the node `1` among the three nodes. -/
theorem compl_singleton_fin3 : ({1} : Set (Fin 3))ᶜ = {0, 2} := by
  ext v
  fin_cases v <;> simp

/-- The walking run cleans the network in the fourth round. -/
theorem walk_clean : Clean walkRun := by
  refine ⟨3, ?_⟩
  show walkContaminated 3 = ∅
  simp [walkContaminated]

/-- The walking run is not monotone: the node `1`, which is clean in the first round, is
contaminated again in the second one. -/
theorem walk_not_monotone : ¬ Monotone walkRun := by
  intro h
  have hsub := h 0
  have h1 : (1 : Fin 3) ∉ (walkRun 0).contaminated := by
    simp [walkRun, walkContaminated]
  have h2 : (1 : Fin 3) ∈ (walkRun 1).contaminated := by
    simp [walkRun, walkContaminated]
  exact h1 (hsub h2)

/-- The agents of the walking run all stand on the same node, so the nodes they occupy
are a singleton. -/
theorem walkRange_eq (t : ℕ) : Set.range (walkPos t) = ({walkPos t 0} : Set (Fin 3)) := by
  ext v
  constructor
  · rintro ⟨a, ha⟩
    have hpa : walkPos t a = walkPos t 0 := rfl
    rw [hpa] at ha
    simp [ha]
  · intro hv
    have hv' : v = walkPos t 0 := by simpa using hv
    subst hv'
    exact ⟨0, rfl⟩

/-- The walking run meets the goal of the family: it cleans the network, after having
recontaminated the node `1` on the way. -/
theorem walk_goal : Goal path3 walkRun := by
  refine (goal_iff path3 walkRun).2 ⟨?_, ?_, walk_clean⟩
  · -- the initial contamination
    have hrange : Set.range (walkPos 0) = ({1} : Set (Fin 3)) := by
      rw [show walkPos 0 = fun _ => 1 from rfl]
      exact Set.range_const
    show walkContaminated 0 = (Set.range (walkPos 0))ᶜ
    rw [show walkContaminated 0 = ({0, 2} : Set (Fin 3)) by simp [walkContaminated],
      hrange, compl_singleton_fin3]
  · -- the rule of recontamination
    intro t
    show walkContaminated (t + 1) =
      recontaminate path3 (walkContaminated t) (Set.range (walkPos (t + 1)))
    by_cases h0 : t = 0
    · -- the second round: the node `0` is guarded, and the node `2` contaminates `1`
      have hpos : walkPos (t + 1) 0 = 0 := by
        subst h0
        simp [walkPos]
      have hre : recontaminate path3 ({0, 2} : Set (Fin 3)) {0} = {1, 2} :=
        recontaminate_path3_left
      have hcontaminated : walkContaminated t = ({0, 2} : Set (Fin 3)) := by
        simp [walkContaminated, h0]
      have hcontaminated' : walkContaminated (t + 1) = ({1, 2} : Set (Fin 3)) := by
        simp [walkContaminated, h0]
      show walkContaminated (t + 1) =
        recontaminate path3 (walkContaminated t) (Set.range (walkPos (t + 1)))
      rw [hcontaminated', hcontaminated, walkRange_eq, hpos, hre]
    by_cases h1 : t = 1
    · -- the third round: the node `1` is guarded, and the node `2` is contaminated
      have hpos : walkPos (t + 1) 0 = 1 := by
        subst h1
        simp [walkPos]
      have hre : recontaminate path3 ({1, 2} : Set (Fin 3)) {1} = {2} :=
        recontaminate_path3_middle
      have hcontaminated : walkContaminated t = ({1, 2} : Set (Fin 3)) := by
        simp [walkContaminated, h1]
      have hcontaminated' : walkContaminated (t + 1) = ({2} : Set (Fin 3)) := by
        simp [walkContaminated, h1]
      show walkContaminated (t + 1) =
        recontaminate path3 (walkContaminated t) (Set.range (walkPos (t + 1)))
      rw [hcontaminated', hcontaminated, walkRange_eq, hpos, hre]
    by_cases h2 : t = 2
    · -- the fourth round: the agent walks onto the node `2`, which is guarded
      have hpos : walkPos (t + 1) 0 = 2 := by
        subst h2
        simp [walkPos]
      have hre : recontaminate path3 ({2} : Set (Fin 3)) {2} = ∅ := by
        have hsub : ({2} : Set (Fin 3)) ⊆ ({2} : Set (Fin 3)) := by
          intro u hu
          have hu' : u = 2 := Set.mem_singleton_iff.mp hu
          subst hu'
          simp
        exact recontaminate_eq_empty_of_guarded (G := path3) (C := ({2} : Set (Fin 3)))
          (occ := ({2} : Set (Fin 3))) hsub
      have hcontaminated : walkContaminated t = ({2} : Set (Fin 3)) := by
        simp [walkContaminated, h2]
      have hcontaminated' : walkContaminated (t + 1) = (∅ : Set (Fin 3)) := by
        simp [walkContaminated, h2]
      show walkContaminated (t + 1) =
        recontaminate path3 (walkContaminated t) (Set.range (walkPos (t + 1)))
      rw [hcontaminated', hcontaminated, walkRange_eq, hpos, hre]
    · -- from then on nothing is contaminated
      have hre : recontaminate path3 (∅ : Set (Fin 3)) (Set.range (walkPos (t + 1))) = ∅ := by
        have hsub : (∅ : Set (Fin 3)) ⊆ Set.range (walkPos (t + 1)) := by simp
        exact recontaminate_eq_empty_of_guarded (G := path3) (C := (∅ : Set (Fin 3)))
          (occ := Set.range (walkPos (t + 1))) hsub
      have hcontaminated : walkContaminated t = (∅ : Set (Fin 3)) := by
        simp [walkContaminated, h0, h1, h2]
      have hcontaminated' : walkContaminated (t + 1) = (∅ : Set (Fin 3)) := by
        simp [walkContaminated, h0, h1]
      show walkContaminated (t + 1) =
        recontaminate path3 (walkContaminated t) (Set.range (walkPos (t + 1)))
      rw [hcontaminated', hcontaminated, hre]

/-- The monotone goal of the variant `unknown-monotone` is strictly stronger than the
goal of the family: the walking run cleans the network but is not monotone. -/
theorem walk_not_unknownMonotoneGoal : ¬ UnknownMonotoneGoal path3 walkRun := by
  intro h
  exact walk_not_monotone h.2.2

/-! ## The variant `dynamic-monotone`: nodes and edges on a dynamic graph

[Bar2026Monotone], §2 p.4: "Initially, we define all the edges and vertices to be
contaminated.  Whenever an agent visits a node, or traverses through an edge, that specific
node or edge becomes decontaminated.  Recontamination can occur if there exists a path,
unguarded by agents, from a contaminated component to the decontaminated component."  The
graph is dynamic: the adversary removes and restores edges in every round, and the
contamination crosses an edge only in a round in which the edge is present (the proof of
Theorem 2, p.7-8).  The state of this variant therefore carries the contaminated **edges**
as well as the contaminated nodes, and every round is read on its **round graph** `G t`. -/

/-- The state of a decontamination of a dynamic graph in one round: the node of every
agent, the contaminated nodes, and the contaminated **edges** (unordered pairs). -/
structure DynState (V : Type*) (k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → V
  /-- the contaminated nodes -/
  contaminated : Set V
  /-- the contaminated edges -/
  contaminatedEdges : Set (Sym2 V)

/-- A **run of a decontamination of a dynamic graph**: one state per round. -/
abbrev DynRun (V : Type*) (k : ℕ) := ℕ → DynState V k

/-- The edges **traversed** in round `t`: an agent that moves from `u` to `v` along an edge
of the round graph `G t` cleans the edge `s(u, v)` ([Bar2026Monotone], p.4). -/
def traversed (G : ℕ → SimpleGraph V) (c : DynRun V k) (t : ℕ) : Set (Sym2 V) :=
  {e | ∃ a, (G t).Adj ((c t).pos a) ((c (t + 1)).pos a) ∧
    e = s((c t).pos a, (c (t + 1)).pos a)}

/-- The **endpoints of the present edges** of a set of edges: a contaminated edge that is
present in the round graph `H` contaminates its endpoints, unless they are guarded. -/
def presentEnds (H : SimpleGraph V) (E : Set (Sym2 V)) : Set V :=
  {v | ∃ e ∈ E, e ∈ H.edgeSet ∧ v ∈ e}

/-- The **initial contamination** of a dynamic run: every node but those the agents stand
on, and every edge, is contaminated ([Bar2026Monotone], p.4). -/
def DynInitiallyContaminated (c : DynRun V k) : Prop :=
  (c 0).contaminated = (Set.range (c 0).pos)ᶜ ∧
    (c 0).contaminatedEdges = {e | ¬ e.IsDiag}

/-- The **rule of recontamination** of a dynamic run, on the round graph `G t`.  The
traversed edges are cleaned and the occupied nodes are guarded; the contamination starts
from the contaminated nodes and from the endpoints of the contaminated present edges, and
spreads along the present edges through unguarded nodes (the rule `recontaminate` of the
static variants, read on `G t`); a present edge with a contaminated endpoint is
contaminated, and an absent edge keeps its state.  On a static graph and with no edge
contaminated, the node part is the rule `Recontamination` of the family. -/
def DynRecontamination (G : ℕ → SimpleGraph V) (c : DynRun V k) : Prop :=
  ∀ t,
    (c (t + 1)).contaminated =
        recontaminate (G t)
          ((c t).contaminated ∪ presentEnds (G t) ((c t).contaminatedEdges \ traversed G c t))
          (Set.range (c (t + 1)).pos) ∧
      (c (t + 1)).contaminatedEdges =
        ((c t).contaminatedEdges \ traversed G c t) ∪
          {e | e ∈ (G t).edgeSet ∧ ∃ v ∈ e, v ∈ (c (t + 1)).contaminated}

/-- A dynamic run is **monotone** when no clean node and no clean edge is ever
contaminated again ([Bar2026Monotone], Definition 5, p.5: "Ensures monotonicity by
preventing any recontamination"). -/
def DynMonotone (c : DynRun V k) : Prop :=
  ∀ t, (c (t + 1)).contaminated ⊆ (c t).contaminated ∧
    (c (t + 1)).contaminatedEdges ⊆ (c t).contaminatedEdges

/-- The **clean part of a dynamic network is connected**: in every round, any two clean
nodes are joined by a path of clean nodes along edges that have been present in some
round so far (the footprint seen up to then).  The agents of [Bar2026Monotone] move along
edges from the home base and the strategy is monotone, so their clean part is connected in
this sense; the survey's statement of the family requires it. -/
def DynCleanConnected (G : ℕ → SimpleGraph V) (c : DynRun V k) : Prop :=
  ∀ t, ∀ u v, u ∉ (c t).contaminated → v ∉ (c t).contaminated →
    Relation.ReflTransGen
      (fun x y => (∃ s ≤ t, (G s).Adj x y) ∧ x ∉ (c t).contaminated ∧
        y ∉ (c t).contaminated) u v

/-- An edge is **recurrent** in a dynamic graph when it is present infinitely often.  In
the finite-time edge reappearance model (FTEA) of [Bar2026Monotone] every edge of the
footprint is recurrent; an edge that disappears for ever cannot be cleaned and is not
asked for ("all existing edges", Definition 5, p.5). -/
def Recurrent (G : ℕ → SimpleGraph V) (e : Sym2 V) : Prop :=
  ∀ N, ∃ t ≥ N, e ∈ (G t).edgeSet

/-- **The node goal of the variant `dynamic-monotone`**: the run obeys the rules, it is
monotone, its clean part is connected, and at some round no node is contaminated.  This is
what Theorem 5 of [Bar2026Monotone] (p.17) guarantees: Remark 5, p.18, "all the vertices
are decontaminated, but it did not guarantee all the edges". -/
def DynNodesGoal (G : ℕ → SimpleGraph V) (c : DynRun V k) : Prop :=
  DynInitiallyContaminated c ∧ DynRecontamination G c ∧ DynMonotone c ∧
    DynCleanConnected G c ∧ ∃ T, (c T).contaminated = ∅

/-- **The full goal of the variant `dynamic-monotone`**: the node goal, and at the same
round every recurrent edge is clean as well ([Bar2026Monotone], Definition 5, p.5:
"Decontaminates all vertices and all existing edges"; the lower bounds, Theorems 1 and 2,
are about this goal: "A node is said to be clean, when all its adjacent edges have been
decontaminated", p.6). -/
def DynAllGoal (G : ℕ → SimpleGraph V) (c : DynRun V k) : Prop :=
  DynInitiallyContaminated c ∧ DynRecontamination G c ∧ DynMonotone c ∧
    DynCleanConnected G c ∧
    ∃ T, (c T).contaminated = ∅ ∧ ∀ e, Recurrent G e → e ∉ (c T).contaminatedEdges

/-- The full goal implies the node goal. -/
theorem dynAllGoal_dynNodesGoal {G : ℕ → SimpleGraph V} {c : DynRun V k}
    (h : DynAllGoal G c) : DynNodesGoal G c := by
  obtain ⟨h1, h2, h3, h4, T, hT, -⟩ := h
  exact ⟨h1, h2, h3, h4, T, hT⟩

/-! ### The sanity facts of the dynamic goals, on the two-node path -/

/-- The only edge between two distinct nodes of `Fin 2` is `s(0, 1)`. -/
theorem fin2_nondiag_eq {e : Sym2 (Fin 2)} (he : ¬ e.IsDiag) : e = s(0, 1) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mk_isDiag_iff] at he
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

/-- The **trivial dynamic run**: the two-node path for ever, the agent `0` guards the node
`0`, and the agent `1` walks from the node `0` to the node `1` in the first round, which
cleans the node `1` and the edge `s(0, 1)`. -/
def trivialDynRun : DynRun (Fin 2) 2 :=
  fun t => { pos := trivialPos t, contaminated := trivialContaminated t,
             contaminatedEdges := if t = 0 then {e | ¬ e.IsDiag} else ∅ }

/-- In every round after the first, both nodes of the trivial run are guarded. -/
theorem trivialPos_range_succ (t : ℕ) : Set.range (trivialPos (t + 1)) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro v
  fin_cases v
  · exact ⟨0, trivialPos_zero _⟩
  · exact ⟨1, trivialPos_one (by omega)⟩

/-- The trivial dynamic run obeys the rules of the dynamic variant. -/
theorem trivialDyn_rules :
    DynInitiallyContaminated trivialDynRun ∧
      DynRecontamination (fun _ => path2) trivialDynRun := by
  refine ⟨⟨trivial_initiallyContaminated, by simp [trivialDynRun]⟩, ?_⟩
  intro t
  have hnodes : (trivialDynRun (t + 1)).contaminated = ∅ := by
    simp [trivialDynRun, trivialContaminated]
  refine ⟨?_, ?_⟩
  · rw [hnodes]
    show (∅ : Set (Fin 2)) = recontaminate path2 _ (Set.range (trivialPos (t + 1)))
    rw [trivialPos_range_succ]
    exact (recontaminate_eq_empty_of_guarded (Set.subset_univ _)).symm
  · rw [hnodes]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      and_false, exists_false, or_false]
    by_cases ht : t = 0
    · subst ht
      simp only [trivialDynRun, ite_true, Set.mem_ofPred_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ite_false, Set.mem_empty_iff_false, false_iff, not_and,
        not_not]
      intro he
      rw [fin2_nondiag_eq he]
      refine ⟨1, ?_, ?_⟩
      · show path2.Adj (trivialPos 0 1) (trivialPos 1 1)
        simp [trivialPos, path2]
      · simp [trivialDynRun, trivialPos]
    · simp [trivialDynRun, ht]

/-- The trivial dynamic run is monotone. -/
theorem trivialDyn_monotone : DynMonotone trivialDynRun := by
  intro t
  refine ⟨trivial_monotone t, ?_⟩
  by_cases ht : t = 0
  · subst ht
    simp [trivialDynRun]
  · simp [trivialDynRun, ht]

/-- The clean part of the trivial dynamic run is connected. -/
theorem trivialDyn_cleanConnected : DynCleanConnected (fun _ => path2) trivialDynRun := by
  intro t u v hu hv
  have h := trivial_cleanConnected t u v hu hv
  clear hu hv
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail ⟨⟨t, le_rfl, hxy.1⟩, hxy.2.1, hxy.2.2⟩

/-- **The trivial dynamic run meets the full goal of the variant `dynamic-monotone`**: in
the second round no node and no edge is contaminated. -/
theorem trivialDyn_allGoal : DynAllGoal (fun _ => path2) trivialDynRun :=
  ⟨trivialDyn_rules.1, trivialDyn_rules.2, trivialDyn_monotone, trivialDyn_cleanConnected,
    1, by simp [trivialDynRun, trivialContaminated], fun _ _ => by simp [trivialDynRun]⟩

/-- **The trivial dynamic run meets the node goal of the variant `dynamic-monotone`.** -/
theorem trivialDyn_nodesGoal : DynNodesGoal (fun _ => path2) trivialDynRun :=
  dynAllGoal_dynNodesGoal trivialDyn_allGoal

/-- The **stuck dynamic run**: one agent on the node `0` of the two-node path for ever;
the node `1` and the edge `s(0, 1)` stay contaminated. -/
def stuckDynRun : DynRun (Fin 2) 1 :=
  fun t => { pos := stuckPos t, contaminated := stuckContaminated t,
             contaminatedEdges := {e | ¬ e.IsDiag} }

/-- The stuck dynamic run obeys the rules of the dynamic variant: it is a run, not an
arbitrary sequence of states. -/
theorem stuckDyn_rules :
    DynInitiallyContaminated stuckDynRun ∧
      DynRecontamination (fun _ => path2) stuckDynRun := by
  refine ⟨⟨stuck_initiallyContaminated, rfl⟩, ?_⟩
  intro t
  have hrange : Set.range (stuckDynRun (t + 1)).pos = ({0} : Set (Fin 2)) := by
    rw [show (stuckDynRun (t + 1)).pos = fun _ => 0 from rfl]
    exact Set.range_const
  have hnodes : (stuckDynRun (t + 1)).contaminated = ({1} : Set (Fin 2)) := rfl
  refine ⟨?_, ?_⟩
  · rw [hrange, hnodes]
    ext v
    fin_cases v
    · simp [recontaminate]
    · simp only [Fin.mk_one, Set.mem_singleton_iff, true_iff]
      refine ⟨by simp, 1, Or.inl rfl, by simp, Relation.ReflTransGen.refl⟩
  · have htr : traversed (fun _ => path2) stuckDynRun t = ∅ := by
      ext e
      simp [traversed, stuckDynRun, stuckPos, path2]
    rw [htr, Set.sdiff_empty]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro he
      exact Or.inl he
    · rintro (he | ⟨he, -⟩)
      · exact he
      · exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he

/-- **The stuck dynamic run does not meet the node goal**: the node `1` stays
contaminated. -/
theorem stuckDyn_not_nodesGoal : ¬ DynNodesGoal (fun _ => path2) stuckDynRun := by
  rintro ⟨-, -, -, -, T, hT⟩
  have hmem : (1 : Fin 2) ∈ (stuckDynRun T).contaminated := by
    simp [stuckDynRun, stuckContaminated]
  rw [hT] at hmem
  exact hmem

/-- **The stuck dynamic run does not meet the full goal.** -/
theorem stuckDyn_not_allGoal : ¬ DynAllGoal (fun _ => path2) stuckDynRun :=
  fun h => stuckDyn_not_nodesGoal (dynAllGoal_dynNodesGoal h)

/-- The **guarded dynamic run**: two agents stand on the two nodes of the two-node path for
ever and never traverse its edge.  No node is ever contaminated, and the edge `s(0, 1)`,
present in every round, stays contaminated. -/
def guardedDynRun : DynRun (Fin 2) 2 :=
  fun _ => { pos := fun a => a, contaminated := ∅, contaminatedEdges := {e | ¬ e.IsDiag} }

/-- **The full goal is strictly stronger than the node goal**: the guarded dynamic run
meets the node goal but leaves the recurrent edge `s(0, 1)` contaminated. -/
theorem guardedDyn_nodesGoal_not_allGoal :
    DynNodesGoal (fun _ => path2) guardedDynRun ∧
      ¬ DynAllGoal (fun _ => path2) guardedDynRun := by
  have hrange : Set.range (fun a : Fin 2 => a) = Set.univ := Set.range_id'
  have hrules : DynInitiallyContaminated guardedDynRun ∧
      DynRecontamination (fun _ => path2) guardedDynRun := by
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · show (∅ : Set (Fin 2)) = (Set.range (fun a : Fin 2 => a))ᶜ
      rw [hrange, Set.compl_univ]
    · intro t
      have htr : traversed (fun _ => path2) guardedDynRun t = ∅ := by
        ext e
        simp [traversed, guardedDynRun, path2]
      refine ⟨?_, ?_⟩
      · show (∅ : Set (Fin 2)) = recontaminate path2 _ (Set.range (fun a : Fin 2 => a))
        rw [hrange]
        exact (recontaminate_eq_empty_of_guarded (Set.subset_univ _)).symm
      · rw [htr, Set.sdiff_empty]
        ext e
        simp [guardedDynRun]
  refine ⟨⟨hrules.1, hrules.2, fun _ => ⟨le_rfl, le_rfl⟩, ?_, 0, rfl⟩, ?_⟩
  · intro t u v _ _
    by_cases huv : u = v
    · subst huv
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨⟨t, le_rfl, huv⟩, by simp [guardedDynRun],
        by simp [guardedDynRun]⟩
  · rintro ⟨-, -, -, -, T, -, hT⟩
    have hrec : Recurrent (fun _ => path2) s(0, 1) := fun N =>
      ⟨N, le_rfl, by simp [path2]⟩
    exact hT _ hrec (by simp [guardedDynRun])

end MobilityMatters.Survey.Decontamination
