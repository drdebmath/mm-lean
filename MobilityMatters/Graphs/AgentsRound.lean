module

public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Agents

@[expose] public section

/-!
# Mobile agents on a port-labelled graph: the Look–Compute–Move system

The model of the survey `mobile-agents-on-graphs` (see
`data/models/mobile-agents-on-graphs.json`): a team of `k` **agents** moves on a
**port-labelled graph**, one **round** at a time, in synchronous rounds.  This file
turns that model into an instance of the generic engine of
`MobilityMatters.Common.Round`:

* the **position** of an agent is a **node** of the graph;
* its **view** (the *Look* phase) is the **port view** of the node it is at -- the
  **port through which it entered**, the **degree** of the node, and the **states of
  the agents co-located with it** (the `local` value of the *communication* axis of
  `Graphs/Agents.lean`) -- together with the **content of the whiteboard** at the
  node, when the nodes have a memory (`node-memory` axis);
* its **action** (the *Compute* phase) is to **stay**, to **leave by a port**, or to
  **terminate** ([Augustine2018Tradeoffs], §"model"; [Molla2019Randomness], §2;
  [Das2021FiniteMemory], §2).

The **memory** of an agent -- its status, the tokens it carries, the port through
which it entered -- is the agent's **light**: the survey's `local` communication
model lets the agents at the same node read each other's memory, so the whole
memory is visible to them and the engine's private state is trivial.  The
**tokens** an agent carries are part of that memory, and so are seen by the agents
it meets.

## The port-labelled graph

The graph is **port-labelled**: the edges incident to a node `v` carry distinct
labels `1, …, deg v`, and *the two endpoints of an edge label it independently*
(`data/models/mobile-agents-on-graphs.json`, §"description"; [Molla2019Randomness],
§2; [Das2021MemoryOptimal], §2).  There is therefore no orientation and no
chirality in general.  `PortGraph` below is that structure: the ports of a node
are `Fin D`, where `D` bounds the degrees, the port `p` of `v` is **valid** when
`p.val < degree v`, and `rev v p` is the port of the neighbour `nbr v p` through
which `v` is reached.  (`Graphs/Topology.lean` holds the port labelling of a
*simple* graph; the structure below is the bounded-degree version used by the model
of mobile agents, and it is the one the model of the *dispersion* problem needs,
since there the ports are the two ports of a ring node.)

## The arrival ports

An agent that leaves a node `v` through the port `p` enters the neighbour
`nbr v p` **through the port of that neighbour through which `v` is reached**; this
is the port the agent sees on arrival ("after arriving through an edge, the port
through which it entered", `data/models/mobile-agents-on-graphs.json`).  The engine
of `Common/Round.lean` lets the agent's memory change only in the agent's own
`Compute`, so the port of the arrival has to be known *before* the move: the
**arrival ports** of the node -- `arrival p` is the port through which the agent
will enter the neighbour of the port `p` -- are part of the view.  They are exactly
the information the survey's model gives the agent on arrival, one round earlier.

## The whiteboards

The **whiteboard** of a node is the content of its memory (the `node-memory` axis
of `Graphs/Agents.lean`); it is part of the *environment* of the round, that is, of
the adversary's per-round choice, and the agents only **read** it: the engine's
*Move* phase moves entities and does not change the nodes.  A model in which the
agents write on the whiteboards needs a richer environment, and is not the one
formalised here.

## The output channel

The engine of `Common/Round.lean` has **no output channel**: an entity can say
its position and its light, and nothing else.  The families of the model
*mobile agents on graphs* whose goal asks the agents to **output** something -- a
BFS tree, a chosen set, a map, a count, a leader -- need one, and the last
section of this file gives it: an `OutputChannel` is a function from the internal
state of an entity and from its view to a value of the type `O` of the family, and
`outputs` reads the output of the entities of a run.

## The dispersion model, as an instance

The last section re-expresses the model `M_vis` of
`MobilityMatters.Theorems.DispersionRingVisible` (synchronous rounds, and the
**presence bit**: an agent can tell whether a terminated agent sits at its node) as
an instance of this system, and proves that **one round of the engine agrees with
one round of the model**, for a lone agent.
-/

namespace MobilityMatters.Graphs.AgentsRound

open MobilityMatters.Common

-- Classical decidability is used throughout: the *Look* phase of the model has to
-- compare the nodes and the agents, and no assumption of computability is made
-- about the agents' programs.
open Classical

/-! ## Port-labelled graphs -/

/-- A **port-labelled graph**: the nodes `V`, each of them with `degree v` **ports**
numbered `0, …, degree v - 1`; the port `p` of `v` leads to the neighbour `nbr v p`,
and the two ends of an edge number their ports independently, so that the graph has
no orientation in general ([Molla2019Randomness], §2; [Das2021FiniteMemory], §2).

The port type is `Fin D`, where `D` is an upper bound on the degrees; the port `p`
is **valid** at `v` when `p.val < degree v`, and the ports of `v` are then
`0, …, degree v - 1`. -/
structure PortGraph (V : Type*) (D : ℕ) where
  /-- The number of ports of each node. -/
  degree : V → ℕ
  /-- Every node has at most `D` ports. -/
  degree_le : ∀ v, degree v ≤ D
  /-- The neighbour of `v` reached through the port `p` of `v`. -/
  nbr : V → Fin D → V
  /-- Distinct ports of a node lead to distinct neighbours. -/
  nbr_inj : ∀ v p q, p.val < degree v → q.val < degree v → p ≠ q → nbr v p ≠ nbr v q
  /-- The port of the neighbour `nbr v p` through which `v` is reached. -/
  rev : V → Fin D → Fin D
  /-- That port is one of the ports of the neighbour. -/
  rev_valid : ∀ v p, p.val < degree v → (rev v p).val < degree (nbr v p)
  /-- The two ends of an edge are reached through each other. -/
  rev_spec : ∀ v p, p.val < degree v → nbr (nbr v p) (rev v p) = v

namespace PortGraph

/-- The port `p` is **valid** at the node `v`. -/
def Valid (G : PortGraph V D) (v : V) (p : Fin D) : Prop := p.val < G.degree v

/-- The number of ports of the node `v`. -/
def numPorts (G : PortGraph V D) (v : V) : ℕ := G.degree v

end PortGraph

/-! ## What an agent perceives, remembers and does -/

/-- The **memory** of a mobile agent: the port through which it entered its current
node (`none` before its first move), and the agent's own data -- its status, the
tokens it carries, the counters it keeps.

The whole memory is the agent's **light** of the engine of `Common/Round.lean`: the
survey's `local` communication model lets the agents at the same node read each
other's memory, and the engine's private state is therefore trivial. -/
structure AgentMemory (M P : Type*) where
  /-- The port through which the agent entered its current node; `none` before its
      first move. -/
  entry : Option P
  /-- The agent's own data. -/
  data : M
  deriving DecidableEq


/-- The **light** of an agent of the labelled system: its **memory** and the
**label** the adversary assigned to it.

The `ids` axis of the model has three values
(`data/models/mobile-agents-on-graphs.json`, §"Identifiers"):

* `anonymous`: "All agents run the same deterministic algorithm on the same input;
  **no agent has a label**" -- the label of every agent is `none`;
* `homonymous`: "Each agent `a` has a label `id(a) ∈ L` **known to itself (and
  revealed on meeting)**, but the labelling need not be injective";
* `unique`: "the label function `id : {1, …, k} → {1, …, L}` is injective".

The label is part of the **light**, and the light is what the agents at the same
node read of each other (the *local* communication model, [Molla2019Randomness], §2).
So the agent reads its **own** label off its own light, and the labels of the
agents it meets off theirs: an agent can tell two agents apart exactly when their
labels differ ([Delporte2013Homonyms]; [Devismes2026Homonymous]).

The label is the only thing that breaks the symmetry between two agents: the
symmetry argument of the literature ([Pelc2019Survey], §2; [Dieudonne2016Anonymous],
§1) applies to the agents that **share** a label -- the anonymous ones, whose
label is `none` -- and to no others.

**The register** (6 Nov 2026).  Besides its port register (`mem.entry`) and its data, the
light carries a **register** `reg` of a type `R` the program chooses: a value of unbounded size
(counters, port lists, identifiers), which a program of the model may need when its memory
grows with the instance ([Kshemkalyani2025Almost], [Augustine2018Tradeoffs] §3: `O(log n)`
bits per agent).  The register is part of the light, so the co-located agents read it as they
read the rest of the memory.  The default `R = Unit` is the constant-memory light of the
earlier engine: its register holds nothing. -/
structure AgentLight (M P L : Type*) (R : Type := Unit) where
  /-- the memory of the agent: the port it entered by, and its own data -/
  mem : AgentMemory M P
  /-- the label the adversary assigned to the agent -/
  label : L
  /-- the agent's register: unbounded data of the type the program chooses (`Unit`, holding
      nothing, by default) -/
  reg : R := by exact ()
  deriving DecidableEq

/-- The **view** of an agent: what it perceives in the *Look* phase of a round.

* `entry` is the **port through which the agent entered** its current node;
* `degree` is the **degree** of the node it is at;
* `arrival` holds the **arrival ports** of the node: `arrival p` is the port through
  which the agent enters the neighbour of the port `p` when it leaves through `p`;
* `own` is the agent's own memory;
* `others` holds the **states of the agents co-located with it** (the `local` value of
  the *communication* axis of `Graphs/Agents.lean`): `others a = some m` exactly when
  `a` is at the same node as the agent;
* `board` is the **content of the whiteboard** at the node (the `node-memory` axis);
* `extra` is whatever else the agent perceives. -/
structure AgentSnap (ι : Type*) (Mem P W E : Type*) where
  /-- The port through which the agent entered its current node. -/
  entry : Option P
  /-- The number of ports of the node the agent is at. -/
  degree : ℕ
  /-- The arrival ports of the node. -/
  arrival : P → P
  /-- The agent's own memory. -/
  own : Mem
  /-- The memories of the agents co-located with the agent. -/
  others : ι → Option Mem
  /-- The content of the whiteboard at the node. -/
  board : W
  /-- Whatever else the agent perceives. -/
  extra : E
  /-- The **label of the node** the agent is at, when the nodes are labelled and the label
  is readable at the node (the `labelled` value of the `node-ids` axis); `none` on
  anonymous nodes (12 Nov 2026, audit item 3). -/
  node : Option ℕ := none

/-- What an agent does in a round: it **stays**, it **leaves by a port**, or it
**terminates** (it stops for good) ([Augustine2018Tradeoffs], §"model"). -/
inductive AgentAct (P : Type*) where
  /-- Stay at the node. -/
  | stay
  /-- Leave the node through the port `p`. -/
  | leave (p : P)
  /-- Terminate: stop for good. -/
  | terminate
  deriving DecidableEq, Repr

/-- The **environment** of a round: what the adversary chooses, and what the nodes
hold.  The content of the nodes is the *whiteboard* of the `node-memory` axis of
`Graphs/Agents.lean`; `extra` is whatever else the environment tells the agents
(for instance, the outcome of a local leader election). -/
structure AgentEnv (V W X : Type*) where
  /-- The content of each node: the whiteboards. -/
  board : Whiteboards V W
  /-- Whatever else the environment chooses in this round. -/
  extra : X

/-! ## The system -/

/-- The **system of the mobile agents** on the port-labelled graph `G`.

* The **position** of an agent is a node of `G`.
* The **light** of an agent is its memory (`AgentMemory M (Fin D)`).
* The **view** is the port view of the node, the states of the co-located agents, the
  content of the whiteboard, and what `perceive` reads out of the environment.
* The **action** is to stay, to leave by a port, or to terminate.
* The **environment** of a round is `AgentEnv V W X`.

Only the ports `p` with `p.val < degree v` exist at a node `v` (`PortGraph.Valid`); the
type `Fin D` has more. Leaving through a port the node does not have is a **stay**, and
the arrival port shown at such a port is the port itself, so a run never reads `nbr` or
`rev` outside the valid ports (engine finding of hub task #2389, 4 Dec 2026).

`perceive` is the only part that depends on the problem: it reads out of the
environment's `extra` the information that the agents of this model perceive
besides the port view (the outcome of a local leader election, for instance). -/
noncomputable def agentSystem {V : Type*} {D : ℕ} {ι M W E X : Type*}
    (G : PortGraph V D) (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) :
    Common.System ι := by
  classical
  exact
    { Pos := V
    , Light := AgentMemory M (Fin D)
    , Snap := AgentSnap ι (AgentMemory M (Fin D)) (Fin D) W E
    , Act := AgentAct (Fin D)
    , Adv := AgentEnv V W X
    , look := fun env c i =>
        { entry := (c i).2.entry
        , degree := G.degree (c i).1
        , arrival := fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p
        , own := (c i).2
        , others := fun a =>
            if a = i then none
            else if (c a).1 = (c i).1 then some (c a).2
            else none
        , board := env.board (c i).1
        , extra := perceive env.extra c i }
    , move := fun _ c i a =>
        match a with
        | .stay => (c i).1
        | .leave p => if p.val < G.degree (c i).1 then G.nbr (c i).1 p else (c i).1
        | .terminate => (c i).1 }

/-! ### What the view says -/

/-- The agent reads its own memory. -/
theorem look_own {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).own = (c i).2 := rfl

/-- The agent reads the port through which it entered. -/
theorem look_entry {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).entry = (c i).2.entry := rfl

/-- The agent reads the degree of the node it is at. -/
theorem look_degree {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).degree = G.degree (c i).1 := rfl

/-- The agent reads the arrival ports of the node: at a valid port `p`, the port through
which it enters the neighbour of `p` when it leaves through `p`; at a port the node does
not have, the port itself. -/
theorem look_arrival {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).arrival
      = fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p := rfl

/-- At a valid port the arrival port is the port of the neighbour through which the
node is reached. -/
theorem look_arrival_valid {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) (p : Fin D) (hvalid : G.Valid (c i).1 p) :
    ((agentSystem G perceive).look env c i).arrival p = G.rev (c i).1 p := by simp [PortGraph.Valid] at hvalid; simp [agentSystem, hvalid]

/-- The agent reads whatever else the environment tells it. -/
theorem look_extra {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).extra = perceive env.extra c i := rfl

/-- **Local communication.** The agent reads the memory of an agent `a` at its node,
and of no other agent.  This is the `local` value of the *communication* axis of
`Graphs/Agents.lean`. -/
theorem look_others {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i a : ι) :
    ((agentSystem G perceive).look env c i).others a
      = if a = i then none
        else if (c a).1 = (c i).1 then some (c a).2
        else none := rfl

/-- The agents the agent reads are exactly the agents **co-located** with it: the
agents of `localReadable` (`Graphs/Agents.lean`), the agent itself excluded. -/
theorem look_others_iff_localReadable {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i a : ι) :
    (((agentSystem G perceive).look env c i).others a = some (c a).2) ↔
      a ≠ i ∧ (c a).1 = (c i).1 := by
  rw [look_others]
  by_cases ha : a = i
  · simp [ha]
  · by_cases hpos : (c a).1 = (c i).1
    · simp [ha, hpos]
    · simp [ha, hpos]

/-- The states the agent reads of the agent `a` are exactly the states of the
**co-located** agents: the agent reads the memory of an agent `a` at its node, and
of no other agent.  This is the `local` value of the *communication* axis of
`Graphs/Agents.lean`, in the form the *silent* model of the axis needs. -/
theorem look_others_ne_none_iff {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i a : ι) :
    (((agentSystem G perceive).look env c i).others a ≠ none) ↔
      a ≠ i ∧ (c a).1 = (c i).1 := by
  rw [look_others]
  by_cases ha : a = i
  · simp [ha]
  · by_cases hpos : (c a).1 = (c i).1
    · simp [ha, hpos]
    · simp [ha, hpos]

/-- The agent reads the content of the whiteboard at its node. -/
theorem look_board {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    ((agentSystem G perceive).look env c i).board = env.board (c i).1 := rfl

/-! ### What the action does -/

/-- Leaving through the port `p` takes the agent to the neighbour of that port. -/
theorem move_leave {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) (p : Fin D) (hvalid : G.Valid (c i).1 p) :
    (agentSystem G perceive).move env c i (.leave p) = G.nbr (c i).1 p := by simp [PortGraph.Valid] at hvalid; simp [agentSystem, hvalid]

/-- Leaving through a port the node does not have is a stay: the node has no such
edge (the port numbering of [Guilbault2011Asynchronous] and of every source model
has exactly `degree v` ports at `v`). -/
theorem move_leave_invalid {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) (p : Fin D) (hinv : ¬ G.Valid (c i).1 p) :
    (agentSystem G perceive).move env c i (.leave p) = (c i).1 := by simp [PortGraph.Valid] at hinv; simp [agentSystem, hinv]

/-- Staying leaves the agent where it is. -/
theorem move_stay {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    (agentSystem G perceive).move env c i .stay = (c i).1 := rfl

/-- Terminating leaves the agent where it is: a terminated agent never moves again,
which is the rule of the model of [Molla2019Randomness], §2. -/
theorem move_terminate {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    (agentSystem G perceive).move env c i .terminate = (c i).1 := rfl

/-- The port through which the agent enters the neighbour it moves to is the port
through which the node it leaves is reached: this is the consistency of the arrival
ports with the port numbering of the neighbour. -/
theorem arrival_is_entry {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) (p : Fin D)
    (hvalid : G.Valid (c i).1 p) :
    G.nbr (G.nbr (c i).1 p) (G.rev (c i).1 p) = (c i).1 := G.rev_spec _ _ hvalid

/-! ## The labelled system: the agents carry a label

The **light** of an agent of the labelled system carries the **label** the
adversary assigned to it, and the label is what the agent reads of itself and of
the agents it meets.  The system is the one of `agentSystem`, with the light
carrying the label; the labels themselves travel in the **configuration**, and the
assembler builds the initial configuration from the instance
(`Assemble/GraphAgents.lean`, `initialConf`). -/

/-- The **labelled system** of the mobile agents on the port-labelled graph `G`:
the system of `agentSystem`, in which every agent carries the **label** the
adversary assigned to it.

The label is part of the agent's light, so

* the agent reads its own label off its own light (`look_own_label`), and
* the agent reads the label of an agent it meets off that agent's light
  (`look_others_label`). -/
noncomputable def labelledAgentSystem {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E)
    (nodeLabel : V → Option ℕ := fun _ => none) :
    Common.System ι := by
  classical
  exact
    { Pos := V
    , Light := AgentLight M (Fin D) L R
    , Snap := AgentSnap ι (AgentLight M (Fin D) L R) (Fin D) W E
    , Act := AgentAct (Fin D)
    , Adv := AgentEnv V W X
    , look := fun env c i =>
        { entry := (c i).2.mem.entry
        , degree := G.degree (c i).1
        , arrival := fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p
        , own := (c i).2
        , others := fun a =>
            if a = i then none
            else if (c a).1 = (c i).1 then some (c a).2
            else none
        , board := env.board (c i).1
        , extra := perceive env.extra c i
        , node := nodeLabel (c i).1 }
    , move := fun _ c i a =>
        match a with
        | .stay => (c i).1
        | .leave p => if p.val < G.degree (c i).1 then G.nbr (c i).1 p else (c i).1
        | .terminate => (c i).1 }



/-- The **labelled system with a chosen view** (hub task 362, GA-global): `labelledAgentSystem`
whose view reads the co-located agents (`glob = false`) or **every other agent, wherever it is**
(`glob = true`: global communication, [Kshemkalyani2022GlobalJ] §2 p.4).  Every other field is
`labelledAgentSystem`'s; at `false` it is `labelledAgentSystem` itself (`labelledAgentSystemG_false`,
by `rfl`). -/
noncomputable def labelledAgentSystemG {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E)
    (nodeLabel : V → Option ℕ := fun _ => none) (glob : Bool) :
    Common.System ι := by
  classical
  exact
    { Pos := V
    , Light := AgentLight M (Fin D) L R
    , Snap := AgentSnap ι (AgentLight M (Fin D) L R) (Fin D) W E
    , Act := AgentAct (Fin D)
    , Adv := AgentEnv V W X
    , look := fun env c i =>
        { entry := (c i).2.mem.entry
        , degree := G.degree (c i).1
        , arrival := fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p
        , own := (c i).2
        , others := cond glob
            (fun a => if a = i then none else some (c a).2)
            (fun a =>
              if a = i then none
              else if (c a).1 = (c i).1 then some (c a).2
              else none)
        , board := env.board (c i).1
        , extra := perceive env.extra c i
        , node := nodeLabel (c i).1 }
    , move := fun _ c i a =>
        match a with
        | .stay => (c i).1
        | .leave p => if p.val < G.degree (c i).1 then G.nbr (c i).1 p else (c i).1
        | .terminate => (c i).1 }

/-- At `glob = false` the system with a chosen view is the labelled system (co-located view). -/
theorem labelledAgentSystemG_false {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E)
    (nodeLabel : V → Option ℕ) :
    labelledAgentSystemG (W := W) G perceive nodeLabel false =
      labelledAgentSystem (W := W) G perceive nodeLabel :=
  rfl

/-- **The global view sees every other agent**, wherever it is (hub task 362). -/
theorem look_others_global {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E) (nodeLabel : V → Option ℕ)
    (env : AgentEnv V W X) (c : ι → V × AgentLight M (Fin D) L R) (i a : ι) :
    ((labelledAgentSystemG G perceive nodeLabel true).look env c i).others a
      = if a = i then none else some (c a).2 := rfl

/-- The global view reads exactly the other agents. -/
theorem look_others_global_iff {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E) (nodeLabel : V → Option ℕ)
    (env : AgentEnv V W X) (c : ι → V × AgentLight M (Fin D) L R) (i a : ι) :
    (((labelledAgentSystemG G perceive nodeLabel true).look env c i).others a = some (c a).2) ↔
      a ≠ i := by
  rw [look_others_global]
  by_cases ha : a = i <;> simp [ha]

/-- **The agents the agent reads are exactly the co-located ones**, as in the
unlabelled system: the label does not widen the communication. -/
theorem look_others_iff_coLocated {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentLight M (Fin D) L R) (i a : ι) :
    (((labelledAgentSystem G perceive).look env c i).others a
      = some (c a).2) ↔ a ≠ i ∧ (c a).1 = (c i).1 := by
  have h' : ((labelledAgentSystem G perceive).look env c i).others a
      = if a = i then none
        else if (c a).1 = (c i).1 then some (c a).2
        else none := rfl
  rw [h']
  by_cases ha : a = i
  · simp [ha]
  · by_cases hpos : (c a).1 = (c i).1
    · simp [ha, hpos]
    · simp [ha, hpos]


/-- The agent reads **its own label**: the label is part of its own light, and the
light is what the agent carries.  This is the "known to itself" of the `ids` axis. -/
theorem look_own_label {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentLight M (Fin D) L R) (i : ι) :
    ((labelledAgentSystem G perceive).look env c i).own.label = (c i).2.label := rfl

/-- The agent reads the **label of an agent it meets**: the label is part of the
light of the co-located agents, which the *local* communication model lets it
read.  This is the "revealed on meeting" of the `ids` axis. -/
theorem look_others_label {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E) (env : AgentEnv V W X)
    (c : ι → V × AgentLight M (Fin D) L R) (i a : ι) (m : AgentLight M (Fin D) L R)
    (h : ((labelledAgentSystem G perceive).look env c i).others a = some m) :
    m.label = (c a).2.label := by
  have h' : ((labelledAgentSystem G perceive).look env c i).others a
      = if a = i then none
        else if (c a).1 = (c i).1 then some (c a).2
        else none := rfl
  rw [h'] at h
  by_cases ha : a = i
  · rw [ite_eq_left ha] at h
    simp at h
  · rw [ite_eq_right ha] at h
    by_cases hp : (c a).1 = (c i).1
    · rw [ite_eq_left hp] at h
      exact (congrArg AgentLight.label (Option.some.inj h)).symm
    · rw [ite_eq_right hp] at h
      simp at h

/-! ## The whiteboards and the tokens -/

/-- **No whiteboards**: the `node-memory` axis at its level 0.  The content of a node
is then the trivial word, and the whiteboard of the view carries no information. -/
abbrev NoBoard := NoWhiteboard

/-- **Local communication includes silent communication.** The *silent* model of
`Graphs/Agents.lean` lets an agent read the number of agents at its node; the
*local* model lets it read their memories, and the number is a function of what it
reads. -/
theorem silentView_eq_count_others {k : ℕ} {V Mem P W E : Type*} [DecidableEq V]
    (snap : AgentSnap (Fin k) Mem P W E) (i : Fin k) (pos : Fin k → V)
    (h : ∀ a, snap.others a ≠ none ↔ a ≠ i ∧ pos a = pos i) :
    silentView pos (pos i) = (Finset.univ.filter fun a => snap.others a ≠ none).card + 1 := by
  have hset : (Finset.univ.filter fun a => pos a = pos i)
      = {i} ∪ Finset.univ.filter fun a => snap.others a ≠ none := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    by_cases ha : a = i
    · subst ha
      simp [h a]
    · constructor
      · intro hpos
        exact Or.inr ((h a).2 ⟨ha, hpos⟩)
      · rintro (h' | h')
        · exact absurd h' ha
        · exact ((h a).1 h').2
  have hdisj : Disjoint ({i} : Finset (Fin k)) (Finset.univ.filter fun a => snap.others a ≠ none) := by
    refine Finset.disjoint_left.2 ?_
    intro a ha1 ha2
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact absurd ((h a).1 ha2) (by simp [ha1])
  rw [silentView, hset, Finset.card_union_of_disjoint hdisj]
  simp [Nat.add_comm]

/-- The count of the agents at the node, in the system of the file. -/
theorem silentView_of_look {V : Type*} {D : ℕ} {k : ℕ} {M W E X : Type*} [DecidableEq V]
    (G : PortGraph V D) (perceive : X → (Fin k → V × AgentMemory M (Fin D)) → Fin k → E)
    (env : AgentEnv V W X) (c : Fin k → V × AgentMemory M (Fin D)) (i : Fin k) :
    silentView (fun j => (c j).1) ((c i).1)
      = (Finset.univ.filter fun a => ((agentSystem G perceive).look env c i).others a ≠ none).card + 1 :=
  silentView_eq_count_others ((agentSystem G perceive).look env c i) i (fun j => (c j).1)
    (fun a => look_others_ne_none_iff G perceive env c i a)

/-! ## The output channel

The engine of `Common/Round.lean` has **no output channel**: an entity can say its
position and its light, and nothing else.  The families of the model *mobile
agents on graphs* whose goal asks the agents to **output** something -- a BFS
tree, a chosen set, a map, a count, a leader -- need one.

An **output channel** is a function from the internal state of an entity and from
its view to a value of the type `O` of the family: the output of the entity in a
round is what its *Compute* phase produced.  The type `O` does **not** depend on
the instance: an agent of the model knows neither the number of nodes of the
graph nor their names, so an output that names a node names it by its **index**,
and the goal of the family decodes the indices.

The output is **outside** the memory of the agent: the survey measures the memory
of an agent in bits ([Augustine2018Tradeoffs], §3), and the output is not part of
it. -/

/-- An **output channel**: the way the entities of a run *produce* their output.

* `produce` is the output an entity produces, from its internal state and from
  its view.

The channel is what the Look-Compute-Move engine of `Common/Round.lean` lacks:
there, the only things an entity can say are its position and its light. -/
structure OutputChannel (S View O : Type*) where
  /-- the output the entity produces, from its internal state and its view -/
  produce : S → View → O

/-- The **output** of the entities of a run: what they produce, round by round.
This is the output channel of the engine, read on an execution. -/
def outputs {ι : Type*} {sys : Common.System ι} {S O : Type*}
    (alg : Common.Algorithm sys S) (ch : OutputChannel S sys.Snap O)
    (e : Common.Execution sys alg) : ℕ → ι → O :=
  fun t i => ch.produce (e.conf t i).2 (sys.look (e.adv t) (fun j => (e.conf t j).1) i)

/-- The output of the entities of a run, read on the *positions* they see: the
output of an entity depends on its view, and the view is what the entity sees. -/
theorem outputs_eq_produce {ι : Type*} {sys : Common.System ι} {S O : Type*}
    (alg : Common.Algorithm sys S) (ch : OutputChannel S sys.Snap O)
    (e : Common.Execution sys alg) (t : ℕ) (i : ι) :
    outputs alg ch e t i
      = ch.produce (e.conf t i).2 (sys.look (e.adv t) (fun j => (e.conf t j).1) i) := rfl

end MobilityMatters.Graphs.AgentsRound
