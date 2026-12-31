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
# Minimal dominating set by agents: the goals and the measures of the family

The survey's family `mds-agents` ("Minimal dominating set by agents", model
`mobile-agents-on-graphs`) asks for **agents** that move on an anonymous
**port-labelled graph** to **mark a minimal dominating set** of the graph: "The
agents must mark a minimal dominating set of nodes: every agent (or node) learns
its part of the output."  There are `n` agents, with **distinct identifiers**, on
a graph with `n` nodes and `m` edges; the agents move in synchronous **rounds**,
talk only to the agents on their own node, and keep a bounded number of bits of
memory between rounds.  The two measures of the family are the **time** (rounds)
and the **memory** (bits per agent) ([Chand2023Cover], §2).

This file gives the family its **goals** and its **measures**, once; the model of
each variant -- the `Formalization.Model` that carries the assumptions the survey
records for it -- is generated, in
`MobilityMatters/Survey/MdsAgents/Models/<Variant>.lean` (`model_no_knowledge`,
`Models/NoKnowledge.lean`); see the audits of hub tasks 127 and 280 below.

## The variants, their assumptions and their Lean components

Every assumption of every variant is defined **once**, in the layer it belongs to;
the table below says which definition each assumption of each variant uses.  The
family has **one** variant, `no-knowledge`, and it is the survey's *standard* one.

| variant | assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `no-knowledge` | `dynamics=static`, `direction=undirected`, `ids=unique`, `communication=local`, `timing=sync` | `Graphs.Static`, `Graphs.Undirected`, `Graphs.UniqueIds`, `LocalCommunication` (the reading of `Graphs.localReadable`), `Schedule.AgentSync`; the goal is `Marks`; the measures are `MdsTime` and `MemoryBits` |

The **defaults** of the family are the values of the axes the survey does not
record for its only variant:

| axis | the default (the level-0 value) | the Lean component |
|---|---|---|
| `knowledge` | `none`: the agents know no parameter of the graph | `Problems.KnowsNothing` |
| `initial` | `arbitrary`: the agents start anywhere | `Graphs.ArbitraryStart` |
| `topology` | `arbitrary`: any connected graph | `Graphs.ArbitraryTopology` |

The family has one axis of its own, `knowledge`, with the two values `none` and
`n-delta`; the second one, `Problems.KnowsNDelta`, is the value the *other*
families of agents use, and the variant `no-knowledge` does not take it.

The axes the family **ignores** are `count` (there are always `n` agents on `n`
nodes), `faults` (no agent ever fails), `node-memory` (the nodes have no
whiteboards), `node-ids` (the nodes are anonymous) and `algorithm` (the agents
are deterministic).  These are the axes of the model `mobile-agents-on-graphs`
that the family does not vary.

The **rooted start** of [Chand2023Cover] (all the agents on one node) and the
**dispersed start** (one agent on each node) are *preconditions* of the results
that assume them, not parts of the model (`DESIGN.md`): the family covers the
rooted, the dispersed and the arbitrary start, and the goal below does not depend
on the start.  The `initial` axis is nevertheless not vacuous: `rooted_not_covered`
below shows that the rooted start cannot satisfy the extra requirement of
[Chand2023Cover] in the first round.

The components live in the layers of `DESIGN.md`: `Graphs.Static`,
`Graphs.Undirected`, `Graphs.ArbitraryTopology`, `Graphs.ArbitraryStart`,
`Graphs.UniqueIds` and `Graphs.localReadable` in `MobilityMatters/Graphs/`;
`Schedule.AgentSync` in `MobilityMatters/Common/Schedule.lean`;
`Problems.KnowsNothing` in `MobilityMatters/Problems/Exploration.lean`; and the
spec predicate of the family, `MobilityMatters.Specs.IsMinimalDominating`, in
`MobilityMatters/Specs/Graphs.lean` -- it is **reused** here, not restated.

### The model, and the audit of hub task 127 (17 Nov 2026)

The variant has a generated model, `Survey/MdsAgents/Models/NoKnowledge.lean`
(`model_no_knowledge`, the graph-agent engine `Assemble/GraphAgents`), whose goal is read by
`Assemble/GraphAgents/Assumptions/Family/MdsAgents/Goal.lean` (`mdsAgentsHoldsAt`, the
engine's reading of `MarksAndCovers`).  The toy system `mdsSystem` of this file has no ports
and is not the model.  The audit (APPROVAL #127) records:

| item | finding | status |
|---|---|---|
| the goal | **minimal**, not minimum: [Chand2023Cover] Definition 1 (PDF p. 5), [Chand2026MDS] Definition 2.2 \"no proper subset … is dominating\" | MATCHES |
| F2, the dispersion | [Chand2023Cover] Definition 1 (i) \"there is a robot at each node of G\"; the engine's old reading omitted it | FIXED: the engine's reading asks for an agent on every node (`MarksAndCovers`) |
| F7, the time | the old `holdsAt` did not read the round, so the time was `0` for every algorithm that solves | FIXED: `mdsAgentsHoldsAt e t` fixes one minimal dominating set and asks the goal from round `t` on |
| F1, the start | [Chand2023Cover] Theorem 1 (PDF p. 11), `O(m)` rounds, is for the **rooted** start only; the model's start is arbitrary | APPLIED: the row `obligation_Chand2023Cover_no_knowledge_0` takes a parameter `instances` (`INSTANCE_CLASS`), bound to the rooted starts when proved |
| F5, the labels | the sources draw the identifiers from `[0, n^c]` ([Chand2023Cover] §2 p. 4; [Chand2026MDS] §1.3 p. 3); the model's label space was the provisional `.any` | APPLIED: `labelSpace := .powTeam 2` (only `c = 2` is formalised) |
| F6, the degree | the programs receive the degree bound `D` of the instance, and `M.degree w = D ≥ Δ` | NOTE: no row of the variant reads `Δ` against the source |

### The audit of hub task 280 (18 Nov 2026)

APPROVED WITH CHANGES by the coordinator (ruling of 18 Nov 2026). The source of each record,
its Lean name and its status:

| record | source | Lean name | status |
|---|---|---|---|
| R1, result `O(m)` rounds, `O(log n)` bits | [Chand2023Cover] Theorem 1 (PDF p. 11), rooted start | `Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0` (class `instances`, `INSTANCE_CLASS`) | STATED ONLY; FAITHFUL modulo the engine findings below |
| R2, result `O(n)` rounds, `O(log n)` bits | [Chand2026MDS] Theorem 4.7 (PDF p. 11), arbitrary start, no knowledge (Table 1 p. 2; `λ` is not assumed) | `Claims.mds_agents.obligation_Chand2026MDS_no_knowledge_1` | STATED ONLY; FAITHFUL modulo the engine findings below |
| R3, optimality of the memory | none: no source states a memory lower bound | no declaration | unknown (honest) |
| R4, optimality of the time | no MDS-specific bound; the dispersion bound `Ω(D)` of [Augustine2018Tradeoffs] §3.1 p. 5 applies, since the goal puts an agent on every node ([Chand2023Cover] Definition 1 (i)): `Ω(n)` on a path from a rooted start | no declaration | unknown; with R2 the worst case is `Θ(n)`, a composition no source states |

Engine findings that R1 and R2 inherit, cited and not re-reported: the programs receive the
degree bound `D` (the rows read `m` and `n`, not `Δ`); the **time is stabilisation** time
(the goal is read in a round, `mdsAgentsHoldsAt`), while the sources bound termination
([Chand2026MDS] §1.1 p. 2), so the sources' bounds imply the rows'; the **termination axis
is inert** for this goal (`termination := .return_` is read by no part of the MDS reading);
and the **identifier charge** of `.powTeam 2` makes an `Ω(log n)` memory lower bound
automatic in the model (finding E7): if the survey ever records the memory as tight, the lower
bound is that charge, not a counting argument.  These three lines are posted as a
`MODEL_NOTES` patch for the generated model (coordinator step 2b).

Sanity of the model (scratch arguments, approved): on `K₂` rooted at one node, the agent with
the larger label moves through port `0` in round `0`, the other stays and is black: from round
`1` the goal holds with `S` the start node (so the class of R1 is inhabited); and
`not_mdsAgentsHoldsAt_of_no_flag` (the engine's MDS goal file) shows that an algorithm with no
black agent never meets the goal.

## The goal variants

The papers and the survey phrase the output of the agents in more than one way,
so there is one Lean definition for each reading:

| goal variant | the survey's / the paper's words | the Lean definition |
|---|---|---|
| **marking** a minimal dominating set | "The agents must mark a minimal dominating set of nodes: every agent (or node) learns its part of the output" | `Marks` |
| **marking and covering**: [Chand2023Cover], Definition 1 | "The robots ... rearrange and colour themselves in such a way that i) there is a robot at each node of G ii) there is a self-identified subset of robots, coloured black, on D ⊆ G which forms a minimal dominating set for G" | `MarksAndCovers` |
| **every agent knows the whole output** | the stronger reading of "every agent (or node) learns its part of the output": not only whether the node it stands on is in the set, but the set itself | `AllKnow` |

The two readings of the goal are compared at the end of the file: `AllKnow`
implies `Marks`, and `MarksAndCovers` implies `Marks`.

## The measures

* the **time** is the number of **rounds** until the agents have marked a minimal
  dominating set: `MdsTime`, built on `MobilityMatters.Goals.FirstTime`;
* the **memory** is the number of **bits per agent**: `MemoryBits`, the measure
  of the shared layer `MobilityMatters.Common.bits`.

## What is proved here

The goals are not vacuous and they are not trivial: `trivial_marks`,
`trivial_marksAndCovers` and `trivial_allKnow` show that each of the three goal
variants is met on the trivial instance -- one node, one agent, declaring itself
black -- and `silent_not_marks`, `silent_not_marksAndCovers`,
`bothBlack_not_marks` and `wrongBelief_not_allKnow` show that each of them can
fail: nothing is marked, the marked set is not minimal, or the agents believe the
wrong set.  The mathematical heart of the family is proved as well: an
independent dominating set is a minimal dominating set, and every maximal
independent set is one (`independent_dominating_isMinimalDominating`,
`maximalIndependent_isMinimalDominating`) -- this is the remark of
[Chand2023Cover] that "our produced dominating sets are also maximal independent
sets".  Finally, the measures are proved to be measures: the time of first
success is a round at which the agents have marked a minimal dominating set
(`MdsTime_spec`, `MdsTime_le_iff`), and the memory measure is the general one of
the shared layer (`MemoryBits_le`, `MemoryBits_min`, `memoryBits_fin`).

[Chand2023Cover]: https://arxiv.org/abs/2309.02200
[Chand2026MDS]: https://arxiv.org/abs/2511.19880
-/

namespace MobilityMatters.Survey.MdsAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The state of a run -/

/-- A **state of the minimal dominating set problem**: the node of every agent, and
what every agent declares.  The declaration is the agent's **colour**: `true` is
**black** -- "the node I stand on is in the dominating set" -- and `false` is
**white**.  ([Chand2023Cover], Definition 1: the agents "rearrange and colour
themselves in such a way that ... there is a self-identified subset of robots,
coloured black".) -/
structure State (V : Type*) (k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → V
  /-- the colour of every agent: is the node it stands on in the dominating set? -/
  marked : Fin k → Bool

/-- A **run** of the minimal dominating set problem: one state per round. -/
abbrev Run (V : Type*) (k : ℕ) := ℕ → State V k

/-! ## The output of the agents -/

/-- The **marked set** of a configuration: the nodes of the agents that declare
themselves black.  This is the set `D` of [Chand2023Cover], Definition 1: the
nodes on which the black agents stand. -/
def markedSet {k : ℕ} {V : Type*} (cfg : State V k) : Set V :=
  {v | ∃ a, cfg.marked a = true ∧ cfg.pos a = v}

/-- A node is **marked** in a configuration exactly when a black agent stands on
it. -/
theorem mem_markedSet {k : ℕ} {V : Type*} (cfg : State V k) (v : V) :
    v ∈ markedSet cfg ↔ ∃ a, cfg.marked a = true ∧ cfg.pos a = v := Iff.rfl

/-! ## The goal variants of the family -/

/-- **The agents mark a minimal dominating set**, read in one configuration: the
nodes of the black agents form a minimal dominating set of `G`, and every agent
declares correctly whether the node it stands on is in that set.  This is the
survey's statement of the family `mds-agents`: "The agents must mark a minimal
dominating set of nodes: every agent (or node) learns its part of the output." -/
def MarksAt {k : ℕ} {V : Type*} (G : SimpleGraph V) (cfg : State V k) : Prop :=
  IsMinimalDominating G (markedSet cfg) ∧
    ∀ a, cfg.marked a = true ↔ cfg.pos a ∈ markedSet cfg

/-- **The goal of the family**: in some round the agents mark a minimal dominating
set of the graph, and each of them knows whether the node it stands on is in it. -/
def Marks {k : ℕ} {V : Type*} (G : SimpleGraph V) (c : Run V k) : Prop :=
  ∃ T, MarksAt G (c T)

/-- **The goal of [Chand2023Cover], Definition 1**: the agents mark a minimal
dominating set *and* there is an agent at each node of the graph: "The robots,
irrespective of their initial placement, rearrange and colour themselves in such a
way that i) there is a robot at each node of G ii) there is a self-identified
subset of robots, coloured black, on `D ⊆ G` which forms a minimal dominating set
for G." -/
def MarksAndCovers {k : ℕ} {V : Type*} (G : SimpleGraph V) (c : Run V k) : Prop :=
  ∃ T, MarksAt G (c T) ∧ ∀ v, ∃ a, (c T).pos a = v

/-- **Every agent knows the whole output**: the stronger reading of the survey's
"every agent (or node) learns its part of the output" -- every agent knows the
whole set, and not only whether the node it stands on is in it.  `believes t a` is
the set that the agent `a` believes to be the output in the round `t`. -/
def AllKnow {k : ℕ} {V : Type*} (G : SimpleGraph V) (c : Run V k)
    (believes : ℕ → Fin k → Set V) : Prop :=
  ∃ T, MarksAt G (c T) ∧ ∀ a, believes T a = markedSet (c T)

/-! ## The inclusions between the goal variants -/

/-- **Every agent knowing the whole output implies the goal of the family**: the
agents know, in particular, whether their own node is in the set. -/
theorem AllKnow.marks {k : ℕ} {V : Type*} {G : SimpleGraph V} {c : Run V k}
    {believes : ℕ → Fin k → Set V} (h : AllKnow G c believes) : Marks G c := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.1⟩

/-- **The goal of [Chand2023Cover] implies the goal of the family**: the extra
requirement -- an agent at each node -- is additional information. -/
theorem MarksAndCovers.marks {k : ℕ} {V : Type*} {G : SimpleGraph V} {c : Run V k}
    (h : MarksAndCovers G c) : Marks G c := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.1⟩

/-- **The goal of the family implies that a minimal dominating set exists**: the
marked set is one. -/
theorem Marks.exists_minimalDominating {k : ℕ} {V : Type*} {G : SimpleGraph V}
    {c : Run V k} (h : Marks G c) : ∃ S : Set V, IsMinimalDominating G S := by
  obtain ⟨T, hT⟩ := h
  exact ⟨markedSet (c T), hT.1⟩

/-- The marked set of a configuration that marks a minimal dominating set
**dominates** the graph. -/
theorem MarksAt.dominating {k : ℕ} {V : Type*} {G : SimpleGraph V} {cfg : State V k}
    (h : MarksAt G cfg) : IsDominating G (markedSet cfg) := h.1.1

/-! ## Minimal dominating sets: the mathematics of the family -/

/-- **An independent dominating set is a minimal dominating set**: no node of it
can be dropped, for a node of an independent set has no neighbour in the set, so
dropping it leaves that node uncovered. -/
theorem independent_dominating_isMinimalDominating {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (hdom : IsDominating G S) :
    IsMinimalDominating G S := by
  refine ⟨hdom, ?_⟩
  intro x hx hdom'
  have hxnd : x ∉ S \ {x} := by
    intro hx'
    have hx' : x ∈ S ∧ x ∉ {x} := hx'
    exact hx'.2 (Set.mem_singleton_iff.mpr rfl)
  rcases hdom' x with h | ⟨y, hy, hadj⟩
  · exact hxnd h
  · have hy' : y ∈ S ∧ y ∉ {x} := hy
    exact hind x hx y hy'.1 hadj.symm

/-- **Every maximal independent set is a minimal dominating set** ([Chand2023Cover]:
"our produced dominating sets are also maximal independent sets", §1).  This is
the link between the family `mds-agents` and the family `mis-agents`: the black
nodes of the algorithm of [Chand2023Cover] form a maximal independent set, and
hence a minimal dominating set. -/
theorem maximalIndependent_isMinimalDominating {V : Type*} {G : SimpleGraph V}
    {S : Set V} (h : IsMaximalIndependent G S) : IsMinimalDominating G S := by
  have hdom : IsDominating G S := by
    intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · obtain ⟨u, hu, hadj⟩ := h.2 v hv
      exact Or.inr ⟨u, hu, hadj⟩
  exact independent_dominating_isMinimalDominating h.1 hdom

/-! ## The measures of the family -/

/-- The goal of the family is met in some round. -/
theorem marks_exists {k : ℕ} {V : Type*} {G : SimpleGraph V} {c : Run V k}
    (h : Marks G c) : ∃ t, MarksAt G (c t) := h

/-- The **time** measure of the family: the number of rounds until the agents have
marked a minimal dominating set.  ([Chand2023Cover], §2: "The time complexity of an
algorithm is the number of rounds required to achieve the goal.") -/
noncomputable abbrev MdsTime {k : ℕ} {V : Type*} (G : SimpleGraph V) (c : Run V k)
    (h : Marks G c) : ℕ :=
  Measures.firstTime (P := MarksAt G) (c := c) (marks_exists h)

/-- In the round of the time measure, the agents have marked a minimal dominating
set. -/
theorem MdsTime_spec {k : ℕ} {V : Type*} {G : SimpleGraph V} {c : Run V k}
    {h : Marks G c} : MarksAt G (c (MdsTime G c h)) :=
  Measures.firstTime_spec (P := MarksAt G) (c := c) (h := marks_exists h)

/-- The time measure is the least round in which the goal is met. -/
theorem MdsTime_le_iff {k : ℕ} {V : Type*} {G : SimpleGraph V} {c : Run V k}
    {h : Marks G c} (t : ℕ) :
    MdsTime G c h ≤ t ↔ ∃ s ≤ t, MarksAt G (c s) :=
  Measures.firstTime_le_iff (P := MarksAt G) (c := c) (h := marks_exists h) t

/-- The **memory** measure of the family: the number of bits of persistent memory
per agent.  ([Chand2023Cover], §2: "The memory complexity is the number of bits
required by each robot to execute the algorithm.")  It is the measure of the
shared layer, `MobilityMatters.Common.bits`: the least number of bits that tell
the states of the agent's memory apart. -/
abbrev MemoryBits (S : Type*) [Fintype S] : ℕ := Common.bits (S := S)

/-- **The bits of the memory are enough**: the states of the agent's memory are
named by `MemoryBits` bits, and fewer bits do not suffice. -/
theorem MemoryBits_le (S : Type*) [Fintype S] :
    Fintype.card S ≤ 2 ^ MemoryBits S :=
  (Common.bits_le_iff (S := S) (k := MemoryBits S)).mp le_rfl

/-- **Fewer bits do not suffice**: `k` bits name `2 ^ k` states, so the measure is
at most `k` exactly when there are at most `2 ^ k` states. -/
theorem MemoryBits_min {S : Type*} [Fintype S] {k : ℕ} (h : Fintype.card S ≤ 2 ^ k) :
    MemoryBits S ≤ k :=
  (Common.bits_le_iff (S := S) k).mpr h

/-- The memory of an agent that stores an **identifier** in `n` states costs
`⌈log₂ n⌉` bits -- this is the `O(log n)` memory of the family
([Chand2023Cover], §2: the agents keep "at most `O(log(n))` bits"). -/
theorem memoryBits_fin (n : ℕ) : MemoryBits (Fin n) = Nat.clog 2 n := by
  rw [MemoryBits, Common.bits_fin]

/-! ## The goal on the Look–Compute–Move engine -/

/-- The **system of the minimal dominating set problem**: `k` agents on the graph
`G`.  The position of an agent is a node of `G`; its *light* is its **colour**, the
declaration "the node I stand on is in the dominating set" (`true` is black,
`false` is white).  The view of an agent is its own node and the colours of the
agents on its own node -- the **local communication** of the family.  An action is
the node to move to, which the agent performs only when that node is adjacent to
the one it stands on. -/
noncomputable def mdsSystem {V : Type*} (G : SimpleGraph V) (k : ℕ) : System (Fin k) where
  Pos := V
  Light := Bool
  Snap := V × (Fin k → Bool)
  Act := V
  Adv := Unit
  look := fun _ c i => ((c i).1, fun j => if (c j).1 = (c i).1 then (c j).2 else false)
  move := fun _ c i a => if G.Adj (c i).1 a then a else (c i).1

/-- Under the **local communication** of the family, the view of the agent `i`
reads the colour of the agent `j` only when the two stand on the same node: this
is the reading of the atlas's `communication=local` value. -/
theorem mdsSystem_localCommunication {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (adv : Unit) (c : Fin k → V × Bool) (i j : Fin k) (hne : (c j).1 ≠ (c i).1) :
    ((mdsSystem G k).look adv c i).2 j = false := by
  simp [mdsSystem, hne]

/-- The **run** of the minimal dominating set problem read off an execution of the
system: in every round, the node of every agent and its colour. -/
def runOf {V : Type*} {k : ℕ} {G : SimpleGraph V} {S : Type*}
    {alg : Algorithm (mdsSystem G k) S} (e : Execution (mdsSystem G k) alg) : Run V k :=
  fun t => { pos := fun a => (e.conf t a).1.1, marked := fun a => (e.conf t a).1.2 }

/-- An execution of the system **marks a minimal dominating set**: the goal of the
family, read on the trajectory of an execution of the Look–Compute–Move engine. -/
def ExecutionMarks {V : Type*} {k : ℕ} {G : SimpleGraph V} {S : Type*}
    {alg : Algorithm (mdsSystem G k) S} (e : Execution (mdsSystem G k) alg) : Prop :=
  Marks G (runOf e)

/-! ## The assumptions of the variant, and the defaults of the family -/

/-- The **communication** of the family: an agent reads the memory of the agents on
its own node, and of no other agent -- the atlas's `communication=local` value.
`readable a b` says that the agent `a` may read the memory of the agent `b`. -/
def LocalCommunication {k : ℕ} {V : Type*} (pos : Fin k → V)
    (readable : Fin k → Fin k → Prop) : Prop :=
  ∀ a b, readable a b ↔ pos a = pos b

/-- The atlas's `communication=local` value, `MobilityMatters.Graphs.localReadable`,
is the local relation of the family: an agent reads the agents on its own node,
and no other agent. -/
theorem localCommunication_localReadable {k : ℕ} {V : Type*} (pos : Fin k → V) :
    LocalCommunication pos (fun a b => b ∈ Graphs.localReadable pos (pos a)) := by
  intro a b
  simp [Graphs.localReadable, eq_comm]

/-- The **assumptions** of the variant `no-knowledge`, read in the layers of
`DESIGN.md`: a static, undirected, connected graph; distinct identifiers; local
communication; synchronous rounds; no faults; an arbitrary start -- and the agents
know no parameter of the graph.  The *knowledge* is `Problems.KnowsNothing`, the
atlas's `knowledge=none` value; the *start* is `Graphs.ArbitraryStart`, the
level-0 value of the `initial` axis; and the *topology* is
`Graphs.ArbitraryTopology`, the level-0 value of the `topology` axis. -/
def NoKnowledgeAssumptions {k : ℕ} {V : Type*} {Prog : Type*}
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k ℕ) (Follows : ℕ → Fin k → Prop)
    (pos : Fin k → V) (readable : Fin k → Fin k → Prop)
    (alg : (ℕ × ℕ) → Prog) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Graphs.ArbitraryTopology (G 0) ∧ Graphs.UniqueIds id ∧ Schedule.AgentSync σ ∧
    Graphs.NoFaults Follows ∧ Graphs.ArbitraryStart pos ∧
    LocalCommunication pos readable ∧ Problems.KnowsNothing alg

/-- The one-node graph has a single node, so two of its nodes are the same. -/
private theorem fin1_subsingleton (a b : Fin 1) : a = b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- The **one-node graph** is connected: it is the graph of the trivial instance of
the family. -/
theorem oneNode_connected : (⊥ : SimpleGraph (Fin 1)).Connected := by
  refine ⟨?_⟩
  intro u v
  have huv : u = v := fin1_subsingleton u v
  subst huv
  exact ⟨SimpleGraph.Walk.nil⟩

/-- The reading of the assumptions of the variant `no-knowledge` is satisfiable:
the one-node graph is static, undirected and connected; the fully synchronous
schedule is synchronous; the identifiers are distinct; there are no faults; the
agents read the agents on their own node; and the algorithm is uniform, so it
knows no parameter of the graph. -/
theorem noKnowledgeAssumptions_satisfiable :
    ∃ (G : Graphs.TemporalGraph (Fin 1)) (σ : Schedule.RoundSchedule (Fin 1))
      (id : Graphs.Labelling 1 ℕ) (Follows : ℕ → Fin 1 → Prop)
      (pos : Fin 1 → Fin 1) (readable : Fin 1 → Fin 1 → Prop)
      (alg : (ℕ × ℕ) → Unit),
      NoKnowledgeAssumptions G σ id Follows pos readable alg := by
  refine ⟨fun _ => (⊥ : SimpleGraph (Fin 1)), fun _ => Set.univ, fun _ => 0,
    fun _ _ => True, fun _ => 0, fun _ _ => True, fun _ => (), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rfl
  · intro u v huv
    exact (SimpleGraph.bot_adj u v).mp huv
  · exact oneNode_connected
  · intro a b _
    exact fin1_subsingleton a b
  · intro t
    rfl
  · intro t a
    trivial
  · trivial
  · intro a b
    simp
  · intro p q
    rfl

/-! ## The trivial instance -/

/-- The **one-node graph**: the trivial instance of the family.  It is the graph
`⊥` on the single node `0`. -/
def oneNode : SimpleGraph (Fin 1) := ⊥

/-- The trivial configuration: one agent on the only node of the graph, declaring
itself black. -/
def trivialState : State (Fin 1) 1 := { pos := fun _ => 0, marked := fun _ => true }

/-- The trivial run: the agent never moves and keeps its declaration. -/
def trivialRun : Run (Fin 1) 1 := constRun trivialState

/-- The marked set of the trivial configuration is the only node of the graph. -/
theorem markedSet_trivialState : markedSet (trivialState : State (Fin 1) 1) = {0} := by
  ext v
  show (∃ a : Fin 1, (trivialState : State (Fin 1) 1).marked a = true ∧
      (trivialState : State (Fin 1) 1).pos a = v) ↔ v = 0
  constructor
  · rintro ⟨a, _, hpos⟩
    have hv : v = 0 := by simpa [trivialState] using hpos.symm
    exact hv
  · intro h
    subst h
    exact ⟨0, rfl, rfl⟩

/-- The only node of the one-node graph is a **minimal dominating set** of it: it
dominates, and dropping it leaves the graph undominated. -/
theorem oneNode_isMinimalDominating : IsMinimalDominating oneNode ({0} : Set (Fin 1)) := by
  refine ⟨?_, ?_⟩
  · intro v
    have hv : v = 0 := fin1_subsingleton v 0
    exact Or.inl (Set.mem_singleton_iff.mpr hv)
  · intro x hx hdom
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    have hxnd : x ∉ ({0} : Set (Fin 1)) \ {x} := by
      intro hx'
      have hx' : x ∈ ({0} : Set (Fin 1)) ∧ x ∉ {x} := hx'
      exact hx'.2 (Set.mem_singleton_iff.mpr rfl)
    rcases hdom x with h | ⟨u, hu, hadj⟩
    · exact hxnd h
    · exact (SimpleGraph.bot_adj u x).mp hadj

/-- On the trivial instance the agents mark a minimal dominating set. -/
theorem trivial_marksAt : MarksAt oneNode (trivialRun 0) := by
  have hstate : trivialRun 0 = trivialState := rfl
  rw [hstate]
  refine ⟨?_, ?_⟩
  · rw [markedSet_trivialState]
    exact oneNode_isMinimalDominating
  · intro a
    rw [markedSet_trivialState]
    simp [trivialState]

/-- **The goal of the family is satisfiable**: on the one-node graph, the single
agent declares itself black, and the node it stands on is a minimal dominating
set of the graph. -/
theorem trivial_marks : Marks oneNode trivialRun := ⟨0, trivial_marksAt⟩

/-- **The goal of [Chand2023Cover] is satisfiable**: on the one-node graph, the
single agent is at the only node of the graph. -/
theorem trivial_marksAndCovers : MarksAndCovers oneNode trivialRun := by
  refine ⟨0, trivial_marksAt, ?_⟩
  intro v
  have hv : v = 0 := fin1_subsingleton v 0
  refine ⟨0, ?_⟩
  simp [trivialRun, constRun, trivialState, hv]

/-- **Every agent knowing the whole output is satisfiable**: on the trivial
instance, the agent believes the marked set. -/
theorem trivial_allKnow :
    AllKnow oneNode trivialRun (fun _ _ => markedSet (trivialRun 0)) := by
  refine ⟨0, trivial_marksAt, ?_⟩
  intro a
  rfl

/-- The **time** measure of the trivial instance is `0`: the agents have already
marked the minimal dominating set in the first round. -/
theorem trivial_mdsTime : MdsTime oneNode trivialRun trivial_marks = 0 :=
  (Measures.firstTime_eq_zero_iff (P := MarksAt oneNode) (c := trivialRun)
    (h := marks_exists trivial_marks)).2 trivial_marksAt

/-! ## The goal is not trivial -/

/-- The run in which the single agent of the one-node graph declares itself white:
nothing is marked, and the empty set does not dominate the graph. -/
def silentRun : Run (Fin 1) 1 := constRun { pos := fun _ => 0, marked := fun _ => false }

/-- **The goal of the family is not trivial**: when no agent marks its node,
nothing is marked, and the empty set does not dominate the graph. -/
theorem silent_not_marks : ¬ Marks oneNode silentRun := by
  rintro ⟨T, h⟩
  have hset : markedSet (silentRun T) = (∅ : Set (Fin 1)) := by
    ext v
    constructor
    · intro h
      have h' : ∃ a : Fin 1, (silentRun T).marked a = true ∧ (silentRun T).pos a = v := h
      obtain ⟨a, ha, -⟩ := h'
      exact absurd ha (by simp [silentRun, constRun])
    · intro h
      exact absurd h (by simp)
  have hmin : IsMinimalDominating oneNode (markedSet (silentRun T)) := h.1
  rw [hset] at hmin
  have hdom : IsDominating oneNode (∅ : Set (Fin 1)) := hmin.1
  rcases hdom 0 with h | ⟨u, hu, -⟩
  · simp at h
  · simp at hu

/-- **The goal of [Chand2023Cover] is not trivial** either: when nothing is
marked, the agents do not mark a minimal dominating set either. -/
theorem silent_not_marksAndCovers : ¬ MarksAndCovers oneNode silentRun := by
  intro h
  exact silent_not_marks (MarksAndCovers.marks h)

/-- **Knowing the whole output is not trivial**: an agent that believes the wrong
set does not know the output. -/
theorem wrongBelief_not_allKnow :
    ¬ AllKnow oneNode trivialRun (fun _ _ => ∅) := by
  rintro ⟨T, _, h⟩
  have h0 := h 0
  have hset : markedSet (trivialRun T) = ({0} : Set (Fin 1)) := by
    simpa [trivialRun, constRun] using markedSet_trivialState
  rw [hset] at h0
  exact absurd h0.symm (Set.singleton_ne_empty 0)

/-- The **two-node path** `0 — 1`: the graph on which the minimality of the marked
set is not automatic. -/
def twoNodePath : SimpleGraph (Fin 2) where
  Adj x y := (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact absurd (h.1.symm.trans h.2) (by omega)
    · exact absurd (h.2.symm.trans h.1) (by omega)⟩

/-- A node of the two-node path is one of its two nodes. -/
private theorem fin2_zero_or_one (v : Fin 2) : v = 0 ∨ v = 1 := by
  have hv : v.val < 2 := v.isLt
  rcases Nat.eq_zero_or_pos v.val with h | h
  · exact Or.inl (Fin.ext h)
  · have h1 : v.val = 1 := by omega
    exact Or.inr (Fin.ext h1)

/-- Two agents, one on each node of the two-node path, both declaring themselves
black: the marked set is the whole graph. -/
def bothBlackRun : Run (Fin 2) 2 :=
  constRun { pos := fun a => a, marked := fun _ => true }

/-- The marked set of the run in which both agents are black is the whole graph. -/
theorem markedSet_bothBlackRun (t : ℕ) :
    markedSet (bothBlackRun t) = ({0, 1} : Set (Fin 2)) := by
  ext v
  show (∃ a : Fin 2, (bothBlackRun t).marked a = true ∧ (bothBlackRun t).pos a = v) ↔
    v = 0 ∨ v = 1
  constructor
  · rintro ⟨a, _, hpos⟩
    have hv : v = a := by simpa [bothBlackRun, constRun] using hpos.symm
    rcases fin2_zero_or_one a with ha | ha
    · exact Or.inl (hv.trans ha)
    · exact Or.inr (hv.trans ha)
  · intro h
    rcases h with h | h
    · subst h
      exact ⟨0, rfl, rfl⟩
    · subst h
      exact ⟨1, rfl, rfl⟩

/-- The whole graph is a **dominating** set of the two-node path. -/
theorem twoNodePath_isDominating : IsDominating twoNodePath ({0, 1} : Set (Fin 2)) := by
  intro v
  rcases fin2_zero_or_one v with hv | hv
  · simp [hv]
  · simp [hv]

/-- Dropping the node `0` from the whole graph still leaves a **dominating** set
of the two-node path -- which is why the whole graph is not a *minimal* dominating
set. -/
theorem twoNodePath_diff_zero_dominating :
    IsDominating twoNodePath (({0, 1} : Set (Fin 2)) \ {0}) := by
  intro v
  have hone : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
  have hne : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  rcases fin2_zero_or_one v with hv | hv
  · exact Or.inr ⟨1, ⟨hone, hne⟩, Or.inr ⟨rfl, by simp [hv]⟩⟩
  · exact Or.inl ⟨hv ▸ hone, hv ▸ hne⟩

/-- **The goal of the family is not trivial**: when every agent marks its node,
the marked set need not be minimal -- on the two-node path it is the whole
graph, and dropping one of its nodes still dominates the graph. -/
theorem bothBlack_not_marks : ¬ Marks twoNodePath bothBlackRun := by
  rintro ⟨T, h⟩
  have hmin : IsMinimalDominating twoNodePath (markedSet (bothBlackRun T)) := h.1
  rw [markedSet_bothBlackRun T] at hmin
  exact hmin.2 0 (Set.mem_insert_iff.mpr (Or.inl rfl)) twoNodePath_diff_zero_dominating

/-! ## The start of the agents -/

/-- **The rooted start is not a dispersed one**: with all the agents on one node,
the configuration of round `0` has no agent at each node of a two-node graph, so
the goal of [Chand2023Cover] -- "there is a robot at each node of G" -- cannot be
met in the first round.  This is why the family needs the `initial` axis at all:
the rooted and the dispersed start are the two alternatives of that axis, and its
level-0 value, `arbitrary`, admits both. -/
theorem rooted_not_covered {k : ℕ} (pos : Fin k → Fin 2)
    (h : Graphs.Rooted pos) : ¬ (∀ v, ∃ a, pos a = v) := by
  intro hcov
  obtain ⟨a0, ha0⟩ := hcov (0 : Fin 2)
  obtain ⟨a1, ha1⟩ := hcov (1 : Fin 2)
  have hne : pos a0 = pos a1 := h a0 a1
  have hzero : (0 : Fin 2) = 1 := ha0.symm.trans (hne.trans ha1)
  exact absurd hzero (by decide)

end MobilityMatters.Survey.MdsAgents
