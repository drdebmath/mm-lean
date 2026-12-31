module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Async
public import MobilityMatters.Common.Faults
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.BoundedKnowledge
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Graphs
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# The core of the model "mobile agents on graphs" (13 Nov 2026)

The split of the graph-agent engine by assumption (`ownscratch/assumption-split-agents/`).  The
**type layer** of the engine, moved verbatim from `Assemble/GraphAgents.lean` with full names kept:
the values of the axes and their ids, the axes record, the family and goal records, the
assumption strings (`axesToAssumptions`), the instance, the register and its size in bits
(`regSize`, `Nat.size`), the program, the system, the outputs, the algorithm, the executions, the
good team, the delay, the live schedule of the black hole, the epochs, the sizes and the bits of a
program, the label space (a routing field of the generator), and the index-free programs of the
team builder (`GraphUniformProgram`, from `Assemble/GraphAgentsTeam.lean`).  **It reads no axis** (but the
assumption strings): the meaning of each value is in its own file
(`Assemble/GraphAgents/Assumptions/`), and the old readings stay in `Assemble/GraphAgents.lean`.
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open AtlasAxis

/-- The **direction** of the edges of the graph: an agent moves along arcs only,
or every arc can be traversed in both directions ([Molla2019Randomness], §2).

| value | the component that models it |
|---|---|
| `directed` | `Graphs.StronglyConnected`: every node reaches every node along arcs |
| `undirected` | `Graphs.Undirected`: every arc can be traversed in both directions | -/
inductive Direction where
  /-- directed -/
  | directed
  /-- undirected -/
  | undirected
  deriving DecidableEq, Repr

instance : AtlasAxis Direction where
  level := fun c => match c with | .directed => 0 | .undirected => 1
  none := .directed
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the direction of the edges. -/
def Direction.id : Direction → String
  | .directed => "directed"
  | .undirected => "undirected"

/-- The **number of agents**: any number of agents, or at most as many agents as
nodes ([Augustine2018Tradeoffs], §1).

| value | the component that models it |
|---|---|
| `any` | `Graphs.AnyCount`: `k ≥ 1`, possibly `k > n` |
| `k-le-n` | `Graphs.AtMostNodes`: `k ≤ n` | -/
inductive Count where
  /-- any number of agents -/
  | any
  /-- at most as many agents as nodes -/
  | kLeN
  deriving DecidableEq, Repr

instance : AtlasAxis Count where
  level := fun c => match c with | .any => 0 | .kLeN => 1
  none := .any
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the number of agents. -/
def Count.id : Count → String
  | .any => "any"
  | .kLeN => "k-le-n"

/-- The **randomness** of the algorithm ([Molla2019Randomness], §3).

| value | the component that models it |
|---|---|
| `deterministic` | `Graphs.DeterministicStep`: the step is a function of the state and the observation |
| `randomized` | `Graphs.RandomizedStep`: the step may also read a fresh private coin | -/
inductive Randomness where
  /-- deterministic -/
  | deterministic
  /-- randomized -/
  | randomized
  deriving DecidableEq, Repr

instance : AtlasAxis Randomness where
  level := fun c => match c with | .deterministic => 0 | .randomized => 1
  none := .deterministic
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the randomness of the algorithm. -/
def Randomness.id : Randomness → String
  | .deterministic => "deterministic"
  | .randomized => "randomized"

/-- The **communication** model: what an agent learns from the other agents in a
round ([Pelc2019Survey], §2).

| value | the component that models it |
|---|---|
| `none` | `Graphs.silentView`: the agent observes only the number of agents at its node |
| `local` | `Graphs.localReadable`: the agents at the same node read each other's memory |
| `h-hop` | `Graphs.hopReadable`: the agent reads the memory of the agents at distance at most `h` |
| `global` | `Graphs.globalReadable`: every agent reads every other agent's memory | -/
inductive Communication where
  /-- no communication -/
  | none
  /-- local (face-to-face) communication -/
  | local
  /-- `h`-hop communication -/
  | hHop
  /-- global communication -/
  | global
  deriving DecidableEq, Repr

instance : AtlasAxis Communication where
  level := fun c => match c with
    | .none => 0 | .local => 1 | .hHop => 2 | .global => 3
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the communication model. -/
def Communication.id : Communication → String
  | .none => "none"
  | .local => "local"
  | .hHop => "h-hop"
  | .global => "global"

/-- The **timing** of the rounds ([Pelc2019Survey], §2).

| value | the component that models it |
|---|---|
| `async` | `Schedule.AgentAsync`: the rounds overlap |
| `sync` | `Schedule.AgentSync`: every agent acts in every round | -/
inductive Timing where
  /-- asynchronous -/
  | async
  /-- synchronous -/
  | sync
  deriving DecidableEq, Repr

instance : AtlasAxis Timing where
  level := fun c => match c with | .async => 0 | .sync => 1
  none := .async
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the timing. -/
def Timing.id : Timing → String
  | .async => "async"
  | .sync => "sync"

/-- The **memory of the nodes**: the nodes store nothing, or every node holds a
word that the agents at the node may read and write ([Bender2002Pebble];
[DiLuna2025DynamicBHS]).

| value | the component that models it |
|---|---|
| `none` | `Graphs.NoWhiteboard`: the content of a node is the trivial word |
| `whiteboard` | `Graphs.Whiteboards`: every node stores a word of a bounded alphabet | -/
inductive NodeMemory where
  /-- no memory at the nodes -/
  | none
  /-- whiteboards -/
  | whiteboard
  deriving DecidableEq, Repr

instance : AtlasAxis NodeMemory where
  level := fun c => match c with | .none => 0 | .whiteboard => 1
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the memory of the nodes. -/
def NodeMemory.id : NodeMemory → String
  | .none => "none"
  | .whiteboard => "whiteboard"

/-- The **identifiers of the nodes**: the nodes are anonymous (their ports are
numbered locally) or they carry a label the agent may read
([Fraigniaud2004Digraphs]; [Bender2002Pebble]).

| value | the component that models it |
|---|---|
| `anonymous` | `Graphs.PortNumbering`: the ports are numbered, the node is not named |
| `labelled` | `Graphs.LabelledNodes`: an injective labelling readable at the node | -/
inductive NodeIds where
  /-- anonymous nodes -/
  | anonymous
  /-- labelled nodes -/
  | labelled
  deriving DecidableEq, Repr

instance : AtlasAxis NodeIds where
  level := fun c => match c with | .anonymous => 0 | .labelled => 1
  none := .anonymous
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the identifiers of the nodes. -/
def NodeIds.id : NodeIds → String
  | .anonymous => "anonymous"
  | .labelled => "labelled"

/-- The **topology** of the graph the agents move in ([Pelc2019Survey], §2).

| value | the component that models it |
|---|---|
| `arbitrary` | `Graphs.ArbitraryTopology`: any connected graph |
| `ring` | `Graphs.IsRing`: connected, and every node has degree two |
| `tree` | `Graphs.IsTreeTopology`: connected and acyclic |
| `grid` | `Graphs.IsGrid`: isomorphic to a grid |
| `complete` | `Graphs.IsComplete`: every pair of distinct nodes is adjacent |
| `hypercube` | `Graphs.IsHypercube`: isomorphic to a hypercube |
| `bipartite` | `Graphs.IsBipartiteTopology`: the nodes split into two sides | -/
inductive Topology where
  /-- an arbitrary connected graph -/
  | arbitrary
  /-- a ring -/
  | ring
  /-- a tree -/
  | tree
  /-- a grid -/
  | grid
  /-- a complete graph -/
  | complete
  /-- a hypercube -/
  | hypercube
  /-- a bipartite graph -/
  | bipartite
  deriving DecidableEq, Repr

instance : AtlasAxis Topology where
  level := fun t => match t with
    | .arbitrary => 0
    | .ring => 1
    | .tree => 1
    | .grid => 1
    | .complete => 1
    | .hypercube => 1
    | .bipartite => 1
  none := .arbitrary
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the topology of the graph. -/
def Topology.id : Topology → String
  | .arbitrary => "arbitrary"
  | .ring => "ring"
  | .tree => "tree"
  | .grid => "grid"
  | .complete => "complete"
  | .hypercube => "hypercube"
  | .bipartite => "bipartite"

/-- The **initial configuration** of the agents ([Augustine2018Tradeoffs], §1).

| value | the component that models it |
|---|---|
| `arbitrary` | `Graphs.ArbitraryStart`: the agents start anywhere |
| `rooted` | `Graphs.Rooted`: all the agents start at the same node |
| `dispersed` | `Graphs.Dispersed`: every agent starts on a node of its own | -/
inductive Initial where
  /-- an arbitrary initial configuration -/
  | arbitrary
  /-- a rooted initial configuration -/
  | rooted
  /-- a dispersed initial configuration -/
  | dispersed
  deriving DecidableEq, Repr

instance : AtlasAxis Initial where
  level := fun c => match c with | .arbitrary => 0 | .rooted => 1 | .dispersed => 1
  none := .arbitrary
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the initial configuration. -/
def Initial.id : Initial → String
  | .arbitrary => "arbitrary"
  | .rooted => "rooted"
  | .dispersed => "dispersed"

/-- The **orientation of a grid** ([Banerjee2024UnorientedGrids];
[Banerjee2025OrientedGridsFT]).

| value | the meaning |
|---|---|
| `unoriented` | the port labels carry no global meaning: the ports of every node are numbered in an arbitrary order, independently of the other nodes |
| `oriented` | the ports carry a consistent compass: North, East, South, West | -/
inductive Orientation where
  /-- an unoriented grid -/
  | unoriented
  /-- an oriented grid -/
  | oriented
  deriving DecidableEq, Repr

instance : AtlasAxis Orientation where
  level := fun c => match c with | .unoriented => 0 | .oriented => 1
  none := .unoriented
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the orientation of a grid. -/
def Orientation.id : Orientation → String
  | .unoriented => "unoriented"
  | .oriented => "oriented"

/-- The **knowledge** the agent has of the graph before it starts
([Fraigniaud2005Automaton], §1; [Dobrev2006Searching], §1.2).

| value | the family it belongs to | the component that models it |
|---|---|---|
| `none` | `exploration`, `black-hole-search` | `Problems.KnowsNothing`: the algorithm is the same for every graph |
| `bound-n` | `exploration` | `Problems.KnowsBoundN`: an upper bound `N ≥ n` is given |
| `map` | `exploration`, `black-hole-search` | `Problems.KnowsMap`: a map of the graph is given |
| `sod` | `black-hole-search` | the "start of day": a node from which to start is given |
| `n-delta` | `bfs-agents` and the other *decision* families | `Problems.KnowsNDelta`: `n` and `Δ` are given |
| `unknown` | `decontamination` | the agent does not know how many nodes are contaminated |
| `known` | `decontamination` | the agent knows how many nodes are contaminated |

The axis has **two** values of level `0` -- `none` and `unknown`, which are the
same semantic value ("the agent is told nothing") in two different families -- so
it is not an `AtlasAxis`; `Knowledge.level` gives the level of each value. -/
inductive Knowledge where
  /-- nothing known -/
  | none
  /-- an upper bound on the number of nodes -/
  | boundN
  /-- a map of the graph -/
  | map
  /-- the start of day -/
  | sod
  /-- `n` and `Δ` known -/
  | nDelta
  /-- the number of contaminated nodes unknown -/
  | unknown
  /-- the number of contaminated nodes known -/
  | known
  deriving DecidableEq, Repr

/-- The level of a value of the `knowledge` axis, as the survey records it. -/
def Knowledge.level : Knowledge → ℕ
  | .none => 0
  | .boundN => 1
  | .map => 2
  | .sod => 1
  | .nDelta => 1
  | .unknown => 0
  | .known => 1

/-- The id the survey records for the knowledge of the agent. -/
def Knowledge.id : Knowledge → String
  | .none => "none"
  | .boundN => "bound-n"
  | .map => "map"
  | .sod => "sod"
  | .nDelta => "n-delta"
  | .unknown => "unknown"
  | .known => "known"

/-- The values of the `knowledge` axis that mean "the agent is told nothing":
`none` in the families `exploration` and `black-hole-search`, `unknown` in the
family `decontamination`. -/
def Knowledge.nothing : Knowledge → Bool
  | .none => true
  | .unknown => true
  | _ => false

/-- The **markers** the agent may leave on the nodes ([Bender2002Pebble];
[Dieudonne2012Tokens]).

| value | the component that models it |
|---|---|
| `none` | `Problems.NoMarks`: the state of a node is trivial |
| `one-pebble` | `Problems.OnePebble`: at most one node holds the pebble |
| `pebbles` | `Problems.Pebbles`: `p` identical markers on the nodes | -/
inductive Markers where
  /-- no markers -/
  | none
  /-- one pebble -/
  | onePebble
  /-- pebbles -/
  | pebbles
  deriving DecidableEq, Repr

instance : AtlasAxis Markers where
  level := fun m => match m with | .none => 0 | .onePebble => 1 | .pebbles => 2
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the markers. -/
def Markers.id : Markers → String
  | .none => "none"
  | .onePebble => "one-pebble"
  | .pebbles => "pebbles"

/-- The **marking** the agents may use to record what they have seen
([Dobrev2007Ring], §2; [Dieudonne2012Tokens]).

| value | the component that models it |
|---|---|
| `none` | `Problems.NoMarks`: the state of a node is trivial |
| `tokens` | `Problems.Pebbles`: the agents carry tokens |
| `whiteboards` | `Problems.WhiteboardsAt`: every node stores a word | -/
inductive Marking where
  /-- no marking -/
  | none
  /-- tokens carried by the agents -/
  | tokens
  /-- whiteboards on the nodes -/
  | whiteboards
  deriving DecidableEq, Repr

instance : AtlasAxis Marking where
  level := fun m => match m with | .none => 0 | .tokens => 1 | .whiteboards => 2
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the marking. -/
def Marking.id : Marking → String
  | .none => "none"
  | .tokens => "tokens"
  | .whiteboards => "whiteboards"

/-- The **advice** the designer gives the agent before it starts
([Ilcinkas2008Ports]; [Diks2004Tree]).

| value | the component that models it |
|---|---|
| `none` | the agent is given nothing |
| `ports` | `Problems.SomePortNumbering`: some port numbering works |
| `labels` | `Problems.SomeLabelling`: some labelling of the nodes works | -/
inductive Advice where
  /-- no advice -/
  | none
  /-- the designer's ports -/
  | ports
  /-- the designer's labels -/
  | labels
  deriving DecidableEq, Repr

instance : AtlasAxis Advice where
  level := fun a => match a with | .none => 0 | .ports => 1 | .labels => 1
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the advice. -/
def Advice.id : Advice → String
  | .none => "none"
  | .ports => "ports"
  | .labels => "labels"

/-- The id the survey records for the **termination** requirement of the family
`exploration`: the values of `Problems.Termination`. -/
def terminationId : Termination → String
  | .return_ => "return"
  | .stop => "stop"
  | .perpetual => "perpetual"

/-- The **size** of the graph ([Das2019Rendezvous], §1).

| value | the component that models it |
|---|---|
| `countable` | `Problems.CountableGraph` |
| `locally-finite` | `Problems.LocallyFiniteGraph` |
| `finite` | `Problems.FiniteGraph` | -/
inductive GraphSize where
  /-- a countable graph -/
  | countable
  /-- a locally finite graph -/
  | locallyFinite
  /-- a finite graph -/
  | finite
  deriving DecidableEq, Repr

instance : AtlasAxis GraphSize where
  level := fun s => match s with | .countable => 0 | .locallyFinite => 1 | .finite => 2
  none := .countable
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the size of the graph. -/
def GraphSize.id : GraphSize → String
  | .countable => "countable"
  | .locallyFinite => "locally-finite"
  | .finite => "finite"

/-- The **start** of the agents ([Das2019Rendezvous], §2).

| value | the component that models it |
|---|---|
| `delay` | `Problems.Delay`: the two agents may start at different times |
| `simultaneous` | `Problems.Simultaneous`: the two agents start at the same time | -/
inductive Start where
  /-- the agents may be delayed -/
  | delay
  /-- the agents start simultaneously -/
  | simultaneous
  deriving DecidableEq, Repr

instance : AtlasAxis Start where
  level := fun s => match s with | .delay => 0 | .simultaneous => 1
  none := .delay
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the start of the agents. -/
def Start.id : Start → String
  | .delay => "delay"
  | .simultaneous => "simultaneous"

/-- The **help** the agent is given in the treasure hunt ([Czyzowicz2011Treasure];
[Das2019Rendezvous], §3).

| value | the component that models it |
|---|---|
| `none` | `Problems.NoHelp`: the algorithm is the same for every instance |
| `advice` | `Problems.WithAdvice`: the agent is given a hint |
| `pebbles` | `Problems.WithPebbles`: the agent may leave pebbles | -/
inductive Help where
  /-- no help -/
  | none
  /-- advice -/
  | advice
  /-- pebbles -/
  | pebbles
  deriving DecidableEq, Repr

instance : AtlasAxis Help where
  level := fun h => match h with | .none => 0 | .advice => 1 | .pebbles => 1
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the help the agent is given. -/
def Help.id : Help → String
  | .none => "none"
  | .advice => "advice"
  | .pebbles => "pebbles"

/-- The **size of the team** in the collaborative exploration
([Czyzowicz2015Collaborative], §1).

| value | the meaning |
|---|---|
| `any` | any number of agents |
| `k-eq-n` | as many agents as nodes |
| `large` | at least as many agents as nodes | -/
inductive Team where
  /-- any number of agents -/
  | any
  /-- as many agents as nodes -/
  | kEqN
  /-- a large team -/
  | large
  deriving DecidableEq, Repr

instance : AtlasAxis Team where
  level := fun t => match t with | .any => 0 | .kEqN => 1 | .large => 1
  none := .any
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the size of the team. -/
def Team.id : Team → String
  | .any => "any"
  | .kEqN => "k-eq-n"
  | .large => "large"

/-- The **appearance of the black hole** (family `black-hole-search`, the survey's
version of 2 Nov 2026): it may appear at any time and at any node ([Bonnet2026Searching]),
or it is present from the start and the home base is safe.

| value | the component that models it |
|---|---|
| `eventual` | **not assembled**: the engine has no emerging black hole, so the generator gives the variants with this value no model |
| `initial` | the destructive semantics of `ExecOk`: the black hole of the instance destroys every agent on it from round 0 on | -/
inductive BlackHoleAppearance where
  /-- the black hole may appear at any time, at any node -/
  | eventual
  /-- the black hole is present from the start -/
  | initial
  deriving DecidableEq, Repr

instance : AtlasAxis BlackHoleAppearance where
  level := fun a => match a with | .eventual => 0 | .initial => 1
  none := .eventual
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the appearance of the black hole. -/
def BlackHoleAppearance.id : BlackHoleAppearance → String
  | .eventual => "eventual"
  | .initial => "initial"

/-- The **connectivity of the team** (family `collaborative-exploration`, the survey's
version of 2 Nov 2026): the nodes the agents occupy must induce a connected subgraph
in every round ([Mutzari2026Competitive]), or the agents may spread out.

| value | the component that models it |
|---|---|
| `connected` | **not assembled**: the engine does not restrict the positions of the team, so the generator gives the variants with this value no model |
| `free` | no restriction: the agents may be anywhere | -/
inductive TeamConnectivity where
  /-- the agents must stay connected -/
  | connected
  /-- the agents may spread out -/
  | free
  deriving DecidableEq, Repr

instance : AtlasAxis TeamConnectivity where
  level := fun c => match c with | .connected => 0 | .free => 1
  none := .connected
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the connectivity of the team. -/
def TeamConnectivity.id : TeamConnectivity → String
  | .connected => "connected"
  | .free => "free"

/-- The id the survey records for the **dynamics** of the graph: the values of
`Graphs.Dynamics`. -/
def dynamicsId : Graphs.Dynamics → String
  | .temporal => "temporal"
  | .oneInterval => "1-interval"
  | .static => "static"

/-- The id the survey records for the **identifiers** of the agents: the values of
`Graphs.Agents.Ids`. -/
def idsId : Graphs.Ids → String
  | .anonymous => "anonymous"
  | .homonymous => "homonymous"
  | .unique => "unique"

/-- The id the survey records for the **faults**: the values of `Common.Faults`
([Pelc2018Crash], §1.2; [Chand2023FaultTolerant], §2). -/
def faultsId : Faults → String
  | .strongByzantine => "strong-byzantine"
  | .weakByzantine => "weak-byzantine"
  | .crash => "crash"
  | .none => "none"

/-- **The label space of the agents** (12 Nov 2026, defect queue item 40). -/
inductive LabelSpace where
  /-- the labels are below the team (`{0, …, k - 1}`) -/
  | team
  /-- the labels are below `k + k^c`, and the identifier is counted in memory -/
  | powTeam (c : ℕ)
  /-- any distinct labels; the identifier is not counted -/
  | any
  deriving DecidableEq, Repr

/-- The **axes** of a variant of a family of mobile agents on graphs: one field
per axis.  The value of each field is one of the inductive types above (or one of
the axes defined in the layers below), and names the component of the repository
that models it. -/
structure GraphAgentAxes where
  /-- the dynamics of the graph -/
  dynamics : Graphs.Dynamics
  /-- the direction of the edges -/
  direction : Direction
  /-- the number of agents -/
  count : Count
  /-- the identifiers of the agents -/
  ids : Graphs.Ids
  /-- the randomness of the algorithm -/
  algorithm : Randomness
  /-- the faults of the team -/
  faults : Faults
  /-- the communication model -/
  communication : Communication
  /-- the timing of the rounds -/
  timing : Timing
  /-- the memory of the nodes -/
  nodeMemory : NodeMemory
  /-- the identifiers of the nodes -/
  nodeIds : NodeIds
  /-- the topology of the graph -/
  topology : Topology
  /-- the initial configuration -/
  initial : Initial
  /-- the orientation of a grid -/
  orientation : Orientation
  /-- the knowledge the agent has of the graph -/
  knowledge : Knowledge
  /-- the markers the agent may leave on the nodes -/
  markers : Markers
  /-- the marking the agents may use -/
  marking : Marking
  /-- the advice the designer gives the agent -/
  advice : Advice
  /-- the termination requirement of the exploration -/
  termination : Termination
  /-- the size of the graph -/
  graphSize : GraphSize
  /-- the start of the agents -/
  start : Start
  /-- the help the agent is given -/
  help : Help
  /-- the size of the team -/
  team : Team
  /-- the appearance of the black hole (recorded by `black-hole-search` only); only
      `initial`, the default, is assembled -/
  appearance : BlackHoleAppearance := .initial
  /-- the connectivity of the team (recorded by `collaborative-exploration` only); only
      `free`, the default, is assembled -/
  connectivity : TeamConnectivity := .free
  /-- the **fault budget** `f`: the number of agents that may misbehave.  This is
      the number the `faults` axis leaves open, and it is a parameter of the
      *variant*, not of the instance: the model of a variant fixes it, and the
      theorems of the library are for every `f`.

      A **fault-free** variant has budget `0`, and a **fault-tolerant** variant has
      the smallest budget that makes it meaningful, `1`: the survey's data does not
      record the number of the agents that may misbehave, so the model of such a
      variant takes `f = 1` and says so here. -/
  -- assembles: faults
  crashes : ℕ
  /-- The budget is **consistent with the faults axis**: a fault-free variant has
      budget `0`, so that the environment of such a variant is never empty (an
      empty environment would make every claim of the variant vacuously true). -/
  faultsConsistent : faults = .none → crashes = 0
  /-- **The label space of the agents** (12 Nov 2026, defect queue item 40): `team` (labels
      below the team, the default; dispersion and rendezvous bound or count them themselves),
      `powTeam c` (labels below `k + k^c`, counted in memory: the sources' `[1, k^{O(1)}]`), `any`
      (any distinct labels, not counted).  Set by the generator's reviewed table `LABEL_SPACES`,
      with the source's sentence. -/
  labelSpace : LabelSpace := .team

/-- The **families** the assembler serves. -/
inductive GraphAgentFamily where
  /-- dispersion: the agents spread over the nodes -/
  | dispersion
  /-- exploration by a lone agent -/
  | exploration
  /-- black hole search -/
  | blackHoleSearch
  /-- rendezvous of two agents -/
  | rendezvous
  /-- BFS tree by agents -/
  | bfsAgents
  /-- collective exploration by a team -/
  | collaborativeExploration
  /-- network decontamination -/
  | decontamination
  /-- exploration of a dynamic graph -/
  | dynamicExploration
  /-- gathering in a graph -/
  | gatheringGraphs
  /-- leader election by agents -/
  | leaderElectionAgents
  /-- minimal dominating set by agents -/
  | mdsAgents
  /-- maximal independent set by agents -/
  | misAgents
  /-- minimum spanning tree by agents -/
  | mstAgents
  /-- subgraph counting by agents -/
  | subgraphCountingAgents
  /-- treasure hunt -/
  | treasureHunt
  deriving DecidableEq, Repr

/-- The **measure** a family is scored by.

| measure | the family | the measures of the family |
|---|---|---|
| `timeAndMemory` | `dispersion` | the time (rounds) and the memory (bits) of `Survey/Dispersion/Goal.lean` |
| `movesAndMemory` | `exploration` | the number of moves and the memory of `Survey/Exploration/Goal.lean` |
| `agentsAndTime` | `black-hole-search` | the size of the team and the search time of `Survey/BlackHoleSearch/Goal.lean` | -/
inductive GraphAgentMeasure where
  /-- the time and the memory -/
  | timeAndMemory
  /-- the number of moves and the memory -/
  | movesAndMemory
  /-- the number of agents and the time -/
  | agentsAndTime
  deriving DecidableEq, Repr

/-- The **goal** of a family, with the measure the family is scored by. -/
structure GraphAgentGoal where
  /-- the family -/
  family : GraphAgentFamily
  /-- the measure -/
  measure : GraphAgentMeasure

/-- The assumption of an axis, when the variant departs from the default of the
family. -/
def assumptionOf (name value default : String) : Assumptions :=
  if value = default then [] else [(name, value)]

/-- The assumption of an axis, when the family **fixes** it in every variant: the
axis is written down whatever its value is. -/
def assumptionAlways (name value : String) : Assumptions :=
  [(name, value)]

/-- The assumptions of the family `dispersion`: the axes of the standard variant
("Arbitrary graph, arbitrary initial configuration") are written down in every
variant, and the others only when the variant departs from the weakest value of
the axis.  The `orientation` of a grid is written down in the grid variants of
the family, whether the grid is the unoriented one or not. -/
def dispersionAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "algorithm" (Randomness.id axes.algorithm) (Randomness.id .deterministic) ++
    assumptionAlways "communication" (Communication.id axes.communication) ++
    assumptionAlways "count" (Count.id axes.count) ++
    assumptionAlways "direction" (Direction.id axes.direction) ++
    assumptionAlways "dynamics" (dynamicsId axes.dynamics) ++
    assumptionAlways "faults" (faultsId axes.faults) ++
    assumptionAlways "ids" (idsId axes.ids) ++
    assumptionOf "initial" (Initial.id axes.initial) (Initial.id .arbitrary) ++
    assumptionOf "node-ids" (NodeIds.id axes.nodeIds) (NodeIds.id .anonymous) ++
    assumptionOf "node-memory" (NodeMemory.id axes.nodeMemory) (NodeMemory.id .none) ++
    (if axes.topology = .grid then [("orientation", Orientation.id axes.orientation)] else []) ++
    assumptionAlways "timing" (Timing.id axes.timing) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `exploration`: the direction of the edges and
the dynamics of the graph are written down in every variant, and the others only
when the variant departs from the weakest value of the axis.  The weakest
termination requirement is `return`. -/
def explorationAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "advice" (Advice.id axes.advice) (Advice.id .none) ++
    assumptionOf "algorithm" (Randomness.id axes.algorithm) (Randomness.id .deterministic) ++
    assumptionAlways "direction" (Direction.id axes.direction) ++
    assumptionAlways "dynamics" (dynamicsId axes.dynamics) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "markers" (Markers.id axes.markers) (Markers.id .none) ++
    assumptionOf "node-ids" (NodeIds.id axes.nodeIds) (NodeIds.id .anonymous) ++
    assumptionOf "termination" (terminationId axes.termination) (terminationId .return_) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `black-hole-search`: the direction of the
edges, the dynamics of the graph and the faults are written down in every variant,
and the others only when the variant departs from the weakest value of the axis. -/
def blackHoleSearchAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionAlways "appearance" (BlackHoleAppearance.id axes.appearance) ++
    assumptionAlways "direction" (Direction.id axes.direction) ++
    assumptionAlways "dynamics" (dynamicsId axes.dynamics) ++
    assumptionAlways "faults" (faultsId axes.faults) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "marking" (Marking.id axes.marking) (Marking.id .none) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `rendezvous`: the direction of the edges and
the dynamics of the graph are written down in every variant, and the others only
when the variant departs from the weakest value of the axis. -/
def rendezvousAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionAlways "direction" (Direction.id axes.direction) ++
    assumptionAlways "dynamics" (dynamicsId axes.dynamics) ++
    assumptionOf "graph-size" (GraphSize.id axes.graphSize) (GraphSize.id .countable) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "start" (Start.id axes.start) (Start.id .delay) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `bfs-agents`: the axes the survey records for
its variant, written down when the variant departs from the weakest value of the
axis.  The `knowledge` axis is written down in every variant of the family, the
value `none` included: the family records it. -/
def bfsAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "initial" (Initial.id axes.initial) (Initial.id .arbitrary) ++
    assumptionAlways "knowledge" (Knowledge.id axes.knowledge) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `collaborative-exploration`: the axes the survey
records for its variants.  The team size is the family's own axis, and the four
axes the family ignores (`count`, `ids`, `faults` and `initial`) are not written
down. -/
def collaborativeExplorationAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionAlways "connectivity" (TeamConnectivity.id axes.connectivity) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "node-ids" (NodeIds.id axes.nodeIds) (NodeIds.id .anonymous) ++
    assumptionOf "node-memory" (NodeMemory.id axes.nodeMemory) (NodeMemory.id .none) ++
    assumptionOf "team" (Team.id axes.team) (Team.id .any) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `decontamination`. -/
def decontaminationAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `dynamic-exploration`. -/
def dynamicExplorationAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `gathering-graphs`: the **faults** are written
down in every variant -- the family is about the gathering of a team in the
presence of Byzantine agents, and the value `none` is one of its values -- and the
other axes the survey records are written down when they depart from the weakest
value of the axis. -/
def gatheringGraphsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionAlways "faults" (faultsId axes.faults) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `leader-election-agents`. -/
def leaderElectionAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `mds-agents`. -/
def mdsAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `mis-agents`. -/
def misAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "initial" (Initial.id axes.initial) (Initial.id .arbitrary) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `mst-agents`. -/
def mstAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionAlways "initial" (Initial.id axes.initial) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- The assumptions of the family `subgraph-counting-agents`. -/
def subgraphCountingAgentsAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "communication" (Communication.id axes.communication) (Communication.id .none) ++
    assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "initial" (Initial.id axes.initial) (Initial.id .arbitrary) ++
    (if Knowledge.nothing axes.knowledge then [] else [("knowledge", Knowledge.id axes.knowledge)]) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- The assumptions of the family `treasure-hunt`. -/
def treasureHuntAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionOf "graph-size" (GraphSize.id axes.graphSize) (GraphSize.id .countable) ++
    assumptionOf "help" (Help.id axes.help) (Help.id .none) ++
    assumptionOf "node-ids" (NodeIds.id axes.nodeIds) (NodeIds.id .anonymous)

/-- The **assumptions** of a variant: the axes the variant fixes, written down in
the order the survey records them (the alphabetical order of the axis names). -/
def axesToAssumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) : Assumptions :=
  match goal.family with
  | .dispersion => dispersionAssumptions axes
  | .exploration => explorationAssumptions axes
  | .blackHoleSearch => blackHoleSearchAssumptions axes
  | .rendezvous => rendezvousAssumptions axes
  | .bfsAgents => bfsAgentsAssumptions axes
  | .collaborativeExploration => collaborativeExplorationAssumptions axes
  | .decontamination => decontaminationAssumptions axes
  | .dynamicExploration => dynamicExplorationAssumptions axes
  | .gatheringGraphs => gatheringGraphsAssumptions axes
  | .leaderElectionAgents => leaderElectionAgentsAssumptions axes
  | .mdsAgents => mdsAgentsAssumptions axes
  | .misAgents => misAgentsAssumptions axes
  | .mstAgents => mstAgentsAssumptions axes
  | .subgraphCountingAgents => subgraphCountingAgentsAssumptions axes
  | .treasureHunt => treasureHuntAssumptions axes

/-- An **instance** of a family of mobile agents on graphs: the port-labelled
graph the agents walk on, the data the family needs, the team of agents, their
labels and their **start** -- the adversary's choice (S5).

The number of agents an algorithm uses is a measure of the **algorithm**
(`Model.agents`); the model admits an algorithm on the well-formed instances of
its own team (`assemble.admits`), so a model in which no instance had the
algorithm's team would refute every claim of the survey for the shape of the
model alone (`assemble_has_an_instance_at_every_admissible_size`).

The graph is given twice: as the **port-labelled graph** `G` the engine moves the
agents on, and as the **underlying simple graph** `H` the topology axis is a
property of.  The two agree: two nodes are adjacent in `H` exactly when a port of
one of them leads to the other. -/
structure GraphAgentInstance where
  /-- the number of nodes -/
  n : ℕ
  /-- an upper bound on the degrees of the nodes -/
  D : ℕ
  /-- the port-labelled graph the agents walk on -/
  G : PortGraph (Fin n) D
  /-- the underlying simple graph -/
  H : SimpleGraph (Fin n)
  /-- the adjacency of the underlying graph is decidable -/
  hAdj : DecidableRel H.Adj
  /-- the two graphs agree: two nodes are adjacent exactly when a port of one of
      them leads to the other -/
  compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w
  /-- the **team** of agents the instance is about: the number of agents that walk
      on the graph.  The team of the *algorithm* is a measure of the algorithm
      (`Model.agents`), and the model admits the algorithm on the instances of its
      own team (`Model.admits`) -/
  team : ℕ
  /-- there is at least one agent -/
  hteam : 1 ≤ team
  /-- the **initial configuration**: the node every agent starts on.  The
      *adversary* chooses it, in every variant that does not designate it: the
      program has to cope with every start the instance admits (`InitialOk`).

      The variants that designate the start -- a **home base** (the family
      `decontamination`), a **root** (the family `collaborative-exploration`), a
      **dispersed** start (the families `bfs-agents` and `mst-agents`) -- say so
      on the `initial` axis, and the instance then says where the agents
      start. -/
  start : Fin team → Fin n
  /-- the **labels** of the agents: the identifiers the *adversary* assigns to
      them, as it assigns their starting positions.  The `ids` axis is a
      constraint on them: the value `unique` makes them pairwise distinct, the
      value `homonymous` lets them repeat, and the value `anonymous` means that
      the agents are given **no** label at all (`visibleLabel`).

      The labels are drawn from `{0, …, team - 1}` (`LabelsOk`), so that a label
      takes `⌈log₂ team⌉` bits ([Augustine2018Tradeoffs], §3). -/
  labels : Fin team → ℕ
  /-- the black hole (the family `black-hole-search`) -/
  blackHole : Fin n
  /-- the number of **good** agents of the team (the families with faults): the
      agents that must gather, and that the adversary may not corrupt.  The good
      agents are the first `goodCount` of them; the other agents of the team may
      be faulty.  The number of good agents is the team minus the agents the
      adversary may corrupt (`GoodCountOk`). -/
  goodCount : ℕ
  /-- the good agents are agents of the team -/
  hgoodCount : goodCount ≤ team
  /-- the **weight** of every edge of the graph (the family `mst-agents`): the
      minimum spanning tree is a spanning tree of minimum total weight -/
  weights : Sym2 (Fin n) → ℝ
  /-- the **treasure** the hunter looks for (the family `treasure-hunt`) -/
  treasure : Fin n
  /-- how far the adversary's labels may exceed the team: they are below `team + labelBound`
      (`InstanceOk`), and the variant's label space bounds `labelBound` (`LabelSpaceOk`;
      12 Nov 2026, item 40) -/
  labelBound : ℕ := 0
  /-- the **labels of the nodes** (the `labelled` value of the `node-ids` axis): an injective
      labelling, the adversary's choice; the index of the node unless the instance says
      otherwise (12 Nov 2026, audit item 3) -/
  nodeLabel : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  /-- whether an agent reads the label of the node it is at: exactly on the variants with
      `node-ids = labelled` (`NodeIdsOk`) -/
  labelsVisible : Bool := false

/-- The **memory** of an agent of the assembler: the port through which it entered
its node, its own data, and the **label** the adversary assigned to it.

The label is part of the agent's *light*, so the agent reads its own label off its
own light, and the labels of the agents it meets off theirs
(`Graphs/AgentsRound.lean`, `AgentLight`, `look_own_label`, `look_others_label`).

The light also carries the agent's **register** (6 Nov 2026), of the type `R`
(`RegType`): `Unit` for a program without a register (the constant-memory programs, the
default), a natural number for a program with one. -/
abbrev GraphAgentMem (dataStates D : ℕ) (R : Type := Unit) : Type :=
  AgentLight (Fin dataStates) (Fin D) (Option ℕ) R

/-- **The type of the register** (6 Nov 2026): nothing (`Unit`) for a program without a
register, a **natural number** for a program with one.  A natural number holds any finite
data -- counters, ports, identifiers, lists of them -- under a coding the program chooses, and
its size in bits is the length of its binary word (`regSize`). -/
abbrev RegType : Bool → Type
  | false => Unit
  | true => ℕ

/-- A program that does not say whether it keeps a register keeps none: when the light of
an agent is the constant-memory one (`RegType ?b = Unit`), the flag is `false`.  (This lets
the programs written before the register existed elaborate unchanged.) -/
unif_hint regType_unit (b : Bool) where
  b =?= false
  ⊢ RegType b =?= Unit

/-- A light whose register is a natural number belongs to a program with a register. -/
unif_hint regType_nat (b : Bool) where
  b =?= true
  ⊢ RegType b =?= ℕ

/-- The **number** a register stands for: `0` for the empty register, the register itself
otherwise. -/
def regCode : (b : Bool) → RegType b → ℕ
  | false, _ => 0
  | true, r => r

/-- **The size of a register in bits**: the length of the binary word of its number
(`Nat.size`); the empty register has size `0`. -/
def regSize (b : Bool) (r : RegType b) : ℕ := Nat.size (regCode b r)

/-- The register a number stands for (the inverse of `regCode`). -/
def regOf : (b : Bool) → ℕ → RegType b
  | false, _ => ()
  | true, n => n

@[simp] theorem regOf_regCode (b : Bool) (r : RegType b) : regOf b (regCode b r) = r := by
  cases b <;> rfl

/-- **A register of at most `B` bits stands for a number below `2 ^ B`.** -/
theorem regCode_lt_of_regSize_le {b : Bool} {r : RegType b} {B : ℕ} (h : regSize b r ≤ B) :
    regCode b r < 2 ^ B :=
  Nat.size_le.mp h

/-- Distinct registers stand for distinct numbers. -/
theorem regCode_injective (b : Bool) : Function.Injective (regCode b) := by
  cases b
  · intro x y _; rfl
  · intro x y h; exact h

/-- A **program** of the agents: the Look–Compute–Move program every agent runs,
for every port-labelled graph.  The program is **uniform**: it knows neither the
number of nodes nor the number of agents nor the degrees of the nodes
([Pelc2019Survey], §2).

* `agents` is the number of agents the program uses -- the measure `k`, which is a
  measure of the *algorithm* and not of the instance;
* `states` is the number of internal states of an agent -- its persistent memory,
  which the survey measures in bits ([Augustine2018Tradeoffs], §3);
* `dataStates` is the number of things an agent may carry besides the port it
  entered by;
* `initLight` is the memory an agent starts with, for every bound `D` on the
  degrees (the port it entered by is `none` before the first move);
* `compute` is the *Compute* phase: the new state, the new memory and the action,
  from the state and the view.  The view carries the port through which the agent
  entered its node, the degree of the node, the arrival ports, the agent's own
  memory -- **with the label the adversary assigned to it** --, the memories of
  the co-located agents -- with *their* labels --, the content of the whiteboard
  and the number of agents at the node.

The state and the data of the agents are the finite types `Fin states` and
`Fin dataStates`: every finite type is isomorphic to one of them, and the survey
counts the memory in bits and not in states ([Das2021MemoryOptimal], §3). -/

structure GraphAgentProgram where
  /-- the number of agents the program uses -- the measure `k` -/
  agents : ℕ
  /-- there is at least one agent -/
  hagents : 1 ≤ agents
  /-- the number of internal states of an agent -/
  states : ℕ
  /-- an agent has at least one state -/
  hstates : 1 ≤ states
  /-- the number of things an agent may carry -/
  dataStates : ℕ
  /-- an agent carries at least one thing -/
  hdata : 1 ≤ dataStates
  /-- whether the agent keeps a **register** (6 Nov 2026): unbounded data in its light, a
      natural number (`RegType`); `false` (no register: the constant-memory programs) by
      default -/
  usesReg : Bool := false
  /-- the state before the first round -/
  init : Fin states
  /-- the memory before the first round, for every bound on the degrees -/
  initLight : ∀ D, GraphAgentMem dataStates D (RegType usesReg)
  /-- the *Compute* phase, for every bound on the degrees -/
  compute : ∀ D, Fin states →
    AgentSnap (Fin agents) (GraphAgentMem dataStates D (RegType usesReg)) (Fin D) ℕ ℕ →
      Fin states × GraphAgentMem dataStates D (RegType usesReg) × AgentAct (Fin D)

/-- The **register type** of the program. -/
abbrev GraphAgentProgram.Reg (p : GraphAgentProgram) : Type := RegType p.usesReg

/-- The **light** of the agents of the program on a graph of degree bound `D`: its port
register, its data, its label and its register. -/
abbrev GraphAgentProgram.Mem (p : GraphAgentProgram) (D : ℕ) : Type :=
  GraphAgentMem p.dataStates D p.Reg

/-- The **size of a register in bits** (`regSize`). -/
def GraphAgentProgram.regBits (p : GraphAgentProgram) (r : p.Reg) : ℕ :=
  regSize p.usesReg r

/-- **A program without a register has registers of size `0`.** -/
theorem GraphAgentProgram.regBits_of_not_usesReg (p : GraphAgentProgram)
    (h : p.usesReg = false) (r : p.Reg) : p.regBits r = 0 := by
  unfold GraphAgentProgram.regBits
  have key : ∀ (b : Bool) (r : RegType b), b = false → regSize b r = 0 := by
    rintro b r rfl; rfl
  exact key _ r h

/-- The **type of the internal state** of the agents of the program. -/
def GraphAgentProgram.stateType (p : GraphAgentProgram) : Type := Fin p.states

/-- The **type of what the agents carry**. -/
def GraphAgentProgram.dataType (p : GraphAgentProgram) : Type := Fin p.dataStates

/-- The **zero state** of the agents of the program: the state they are in before
their first *Compute*. -/
def GraphAgentProgram.zeroState (p : GraphAgentProgram) : Fin p.states :=
  ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) p.hstates⟩

/-- The view with the memories of the co-located agents forgotten: the view of
the *silent* communication model. -/
def forgetOthers {ι Mem P W E : Type*}
    (snap : AgentSnap ι Mem P W E) : AgentSnap ι Mem P W E :=
  { snap with others := fun _ => none }

/-- The program does not read the memories of the co-located agents: it observes
only the **number** of agents at its node, which is the `none` value of the
*communication* axis ([Pelc2019Survey], §2). -/
def GraphAgentProgram.Silent (p : GraphAgentProgram) : Prop :=
  ∀ (D : ℕ) (s : Fin p.states)
    (snap : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ),
    p.compute D s snap = p.compute D s (forgetOthers snap)

/-- The **system** of the agents on the instance `w`: the Look–Compute–Move
system of `Graphs/AgentsRound.lean`, whose environment carries the whiteboards of
the nodes and whose view carries the number of agents at the node.  The graph of
the instance does not change from one round to the next: the value `static` of
the *dynamics* axis is the one the engine can express.

The system is the **labelled** one: the light of an agent carries the **label**
the adversary assigned to it, so that the agent reads its own label off its own
light and the labels of the agents it meets off theirs
(`Graphs/AgentsRound.lean`, `AgentLight`). -/
noncomputable def graphAgentSystem (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Common.System (Fin p.agents) := by
  classical
  exact
    @labelledAgentSystem (Fin w.n) w.D (Fin p.agents) (Fin p.dataStates) ℕ ℕ Unit (Option ℕ)
      p.Reg w.G
      (fun (_ : Unit) c i => (Finset.univ.filter fun a => (c a).1 = (c i).1).card)
      (fun v => if w.labelsVisible then some (w.nodeLabel v) else none)

/-- Normalize the program's output so the instance's identifier remains read-only.
The label is not counted as working memory and therefore cannot be overwritten by Compute. -/
@[simp] def GraphAgentProgram.computeFixed (p : GraphAgentProgram) (D : ℕ)
    (s : Fin p.states)
    (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) :=
  let out := p.compute D s v
  (out.1, { out.2.1 with label := v.own.label }, out.2.2)

@[simp] theorem GraphAgentProgram.computeFixed_label (p : GraphAgentProgram) (D : ℕ)
    (s : Fin p.states)
    (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) :
    (p.computeFixed D s v).2.1.label = v.own.label := rfl

/-- The **algorithm** a program gives on the instance `w`. -/
def GraphAgentProgram.toAlgorithm (p : GraphAgentProgram) (w : GraphAgentInstance) :
    Common.Algorithm (graphAgentSystem w p) p.stateType where
  init := p.init
  initLight := p.initLight w.D
  compute := fun s v => p.computeFixed w.D s v

/-- The **system of the instance with a chosen view** (hub task 362, GA-global): `graphAgentSystem`
whose agents read the co-located agents (`glob = false`, the system itself:
`graphAgentSystemG_false`, by `rfl`) or every other agent wherever it is (`glob = true`, global
communication, [Kshemkalyani2022GlobalJ] §2 p.4).  Positions, lights, snapshots, actions, the
adversary and the moves are `graphAgentSystem`'s. -/
noncomputable def graphAgentSystemG (glob : Bool) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Common.System (Fin p.agents) := by
  classical
  exact
    @labelledAgentSystemG (Fin w.n) w.D (Fin p.agents) (Fin p.dataStates) ℕ ℕ Unit (Option ℕ)
      p.Reg w.G
      (fun (_ : Unit) c i => (Finset.univ.filter fun a => (c a).1 = (c i).1).card)
      (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) glob

/-- At `glob = false` the system with a chosen view is the system of the instance. -/
theorem graphAgentSystemG_false (w : GraphAgentInstance) (p : GraphAgentProgram) :
    graphAgentSystemG false w p = graphAgentSystem w p := rfl

/-- The algorithm of the program on the system with a chosen view (the fields of `toAlgorithm`). -/
def GraphAgentProgram.toAlgorithmG (p : GraphAgentProgram) (w : GraphAgentInstance) (glob : Bool) :
    Common.Algorithm (graphAgentSystemG glob w p) p.stateType where
  init := p.init
  initLight := p.initLight w.D
  compute := fun s v => p.computeFixed w.D s v

/-- **A run read with a chosen view** (hub task 362): the same configurations, schedule and
adversary, as a run of `graphAgentSystemG glob`.  A run is pure data; the view enters only through
`FollowsStep`, so a run that must follow the global step satisfies `(e.viewAs true).FollowsStep`. -/
def _root_.MobilityMatters.Common.RelaxedExecution.viewAs (glob : Bool)
    {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    Common.RelaxedExecution (graphAgentSystemG glob w p) (p.toAlgorithmG w glob) :=
  ⟨e.conf, e.sched, e.adv⟩

/-- With the view `false` a run follows the step exactly when it follows the system's step. -/
theorem viewAs_false_followsStep_iff {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ)
    (i : Fin p.agents) : (e.viewAs false).FollowsStep t i ↔ e.FollowsStep t i := Iff.rfl

/-- The global view of the system of the instance sees every other agent, wherever it is. -/
theorem graphAgentSystemG_look_others_global (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystemG true w p).Adv)
    (c : Fin p.agents → (graphAgentSystemG true w p).Pos × (graphAgentSystemG true w p).Light)
    (i a : Fin p.agents) :
    ((graphAgentSystemG true w p).look env c i).others a = if a = i then none else some (c a).2 := by
  by_cases h : a = i <;> simp [graphAgentSystemG, labelledAgentSystemG, h]

/-- The **trajectory** of an execution: the node of every agent in every round. -/
def trajectory {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    ℕ → Fin p.agents → Fin w.n :=
  fun t i => (e.conf t i).1.1

/-- The **output** of the agents of the family `bfs-agents`: the **index** of the
root of the tree, the **index** of the parent of the node the agent is on (`none`
at the root), and the **indices** of the children of that node.

The output names the nodes by their index, because an agent of the model knows
neither the number of nodes of the graph nor their names; the goal of the family
decodes the indices. -/
structure BFSOutput where
  /-- the index of the root of the tree -/
  root : ℕ
  /-- the index of the parent of the node the agent is on -/
  parent : Option ℕ
  /-- the indices of the children of the node the agent is on -/
  children : Finset ℕ
  deriving DecidableEq

/-- The **output** of the agents of the family `mst-agents`: the edges of the
minimum spanning tree that the agent recognises, as pairs of **indices**. -/
structure MSTOutput where
  /-- the pairs of indices of the edges the agent recognises -/
  edges : Finset (ℕ × ℕ)
  deriving DecidableEq

/-- The **output** of the agents of a run: what they produce.

The families of the model ask the agents for different things -- a BFS tree, a
minimum spanning tree, a yes-or-no answer, a number -- and the output of a run
carries them all: the component of a family is the output of that family, and
the goal of the family reads the component it expects.  A component is `none`
when the agents produced no output of that kind, and the goal of the family then
fails. -/
structure AgentOutput where
  /-- the output of the family `bfs-agents` -/
  bfs : Option BFSOutput
  /-- the output of the family `mst-agents` -/
  mst : Option MSTOutput
  /-- the yes-or-no answer of the families `mds-agents`, `mis-agents`,
      `gathering-graphs` and `leader-election-agents` -/
  flag : Option Bool
  /-- the number of the family `subgraph-counting-agents` -/
  count : Option ℕ
  deriving DecidableEq

/-- The **output** of the family `mst-agents** that the agent produced: the
edges it recognises, and the empty set when it produced no output. -/
def mstEdges (o : AgentOutput) : Finset (ℕ × ℕ) :=
  o.mst.map MSTOutput.edges |>.getD ∅

/-- The **yes-or-no answer** the agent produced, and `false` when it produced
none. -/
def flagOf (o : AgentOutput) : Bool :=
  o.flag.getD false

/-- An **algorithm** of the families of the model: the Look–Compute–Move program
the agents run, together with the **output channel** through which they produce
the output the family asks for.

The output is *outside* the memory of the agents: the survey measures the memory
of an agent in bits ([Augustine2018Tradeoffs], §3), and the output is not part of
it.  The output does not depend on the instance either, because an agent of the
model knows neither the number of nodes of the graph nor their names. -/
structure GraphAgentAlgorithm where
  /-- the Look–Compute–Move program the agents run -/
  program : GraphAgentProgram
  /-- the **output channel**: what an agent produces, from its internal state and
      its view -/
  output : ∀ D, OutputChannel (Fin program.states)
    (AgentSnap (Fin program.agents) (program.Mem D)
      (Fin D) ℕ ℕ) AgentOutput

/-- A **run** of the agents of an algorithm of the assembler (S1): a *relaxed*
execution (`Common.RelaxedExecution`, the `Run` of `Common/Round.lean`), in which
only the agents that are not faulty are required to follow the algorithm.  Which
agents may deviate, and how, is the fault model of the variant (`ExecOk`): in a
fault-free variant every agent follows the algorithm, in a crash variant at most
`f` agents crash, in a Byzantine variant at most `f` agents behave arbitrarily.
An ordinary execution is a run (`Common.Execution.toRelaxed`). -/
abbrev GraphAgentExecution (a : GraphAgentAlgorithm) (w : GraphAgentInstance) :=
  Common.RelaxedExecution (graphAgentSystem w a.program) (a.program.toAlgorithm w)

/-- The **output** of the agents of an execution: what each agent produces in each
round, read through the output channel of the algorithm. -/
noncomputable def algorithmOutput {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : ℕ → Fin a.program.agents → AgentOutput :=
  fun t i =>
    (a.output w.D).produce (e.conf t i).2
      ((graphAgentSystem w a.program).look (e.adv t) (fun j => (e.conf t j).1) i)

/-- The node the agent `i` is on in the round `t`. -/
noncomputable def agentPosition {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (t : ℕ) (i : Fin p.agents) : Fin w.n :=
  (e.conf t i).1.1

/-- **The label space of the variant bounds the labels** (12 Nov 2026, item 40): with `team`
the labels are below the team, with `powTeam c` below `k + k^c`, with `any` unbounded. -/
def LabelSpaceOk : LabelSpace → GraphAgentInstance → Prop
  | .team, w => w.labelBound ≤ 0
  | .powTeam c, w => w.labelBound ≤ w.team ^ c
  | .any, _ => True

/-- An instance whose labels are below its team fits every label space. -/
theorem LabelSpaceOk.of_zero (ls : LabelSpace) (w : GraphAgentInstance) (h : w.labelBound = 0) :
    LabelSpaceOk ls w := by
  cases ls <;> simp [LabelSpaceOk, h]

/-- **The bits of an identifier**, counted in memory under the label space `powTeam c`:
`⌈log₂ (k + labelBound)⌉`. -/
def labelCharge' : LabelSpace → GraphAgentInstance → ℕ
  | .powTeam _, w => Nat.clog 2 (w.team + w.labelBound)
  | _, _ => 0

/-- **The underlying graph of a port-labelled graph is undirected**: every port
has a reverse, so a node that is reached from another one is adjacent to it
([Molla2019Randomness], §2). -/
theorem compat_undirected {w : GraphAgentInstance} {u v : Fin w.n}
    (h : w.H.Adj u v) : w.H.Adj v u := by
  obtain ⟨p, hp, hnbr⟩ := (w.compat u v).mp h
  have hrev : (w.G.rev u p).val < w.G.degree v := by
    rw [← hnbr]
    exact w.G.rev_valid u p hp
  refine (w.compat v u).mpr ⟨w.G.rev u p, hrev, ?_⟩
  have hspec : w.G.nbr (w.G.nbr u p) (w.G.rev u p) = u := w.G.rev_spec u p hp
  rwa [hnbr] at hspec

/-- The **good agents** of the team: the first `w.goodCount` of them.  The other
agents of the team may be faulty ([Dieudonne2014Mischief], §1.2: "We assume that
up to `f` agents can be Byzantine.  All other agents are called good").

The goal of the families with faults concerns the good agents only. -/
def goodTeamOf {p : GraphAgentProgram} {w : GraphAgentInstance} : Finset (Fin p.agents) :=
  Finset.univ.filter fun i => i.val < w.goodCount

/-- The **good agents** of the team, read on the algorithm: the first `w.goodCount`
of them. -/
def goodTeam {a : GraphAgentAlgorithm} {w : GraphAgentInstance} :
    Finset (Fin a.program.agents) :=
  goodTeamOf (p := a.program) (w := w)

/-- The **good agents** disperse: they are on pairwise distinct nodes, and they
stay there.

This is the goal of the family `dispersion` read on the good agents only: the
faulty agents are not asked to disperse ([Molla2021ByzantineGraphs]).  When every
agent is good, it is the goal `Specs.Disperses` of the family
(`GoodDisperses_univ`). -/
def GoodDisperses {k : ℕ} {V : Type*} (good : Finset (Fin k)) (pos : ℕ → Fin k → V) : Prop :=
  ∃ T, (∀ a b, a ∈ good → b ∈ good → a ≠ b → pos T a ≠ pos T b) ∧
    (∀ t ≥ T, ∀ a ∈ good, pos t a = pos T a)

/-- **When every agent is good, dispersing is the goal of the family**: the
predicate `Specs.Disperses` of the spec layer is the dispersion of the whole
team. -/
theorem GoodDisperses_univ {k : ℕ} {V : Type*} (pos : ℕ → Fin k → V) :
    GoodDisperses (Finset.univ : Finset (Fin k)) pos ↔ Specs.Disperses pos := by
  constructor
  · rintro ⟨T, hne, hstay⟩
    refine ⟨T, ?_, ?_⟩
    · intro a b hab
      by_contra hneab
      exact hne a b (Finset.mem_univ a) (Finset.mem_univ b) hneab hab
    · intro t ht
      funext a
      exact hstay t ht a (Finset.mem_univ a)
  · rintro ⟨T, hinj, hstay⟩
    refine ⟨T, ?_, ?_⟩
    · intro a b ha hb hab
      exact fun h => absurd (hinj h) hab
    · intro t ht a ha
      rw [hstay t ht]

/-- The **label** the agent `i` reports in the round `t`: the label of its light.

A **weakly Byzantine** agent "can do the same [as a strongly Byzantine one],
except changing its label" ([Dieudonne2014Mischief], §1.2), so the label it
reports is the true one; a strongly Byzantine one may forge it. -/
def reportedLabel {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (t : ℕ) (i : Fin p.agents) : Option ℕ :=
  (e.conf t i).1.2.label

/-- The **output** of the agents of the family `mds-agents`: the **colour** of the
agent -- does it believe that the node it stands on is in the dominating set?
([Chand2023Cover], Definition 1). -/
abbrev MDSOutput := Bool

/-- The **output** of the agents of the family `mis-agents`: the **decision** of the
agent -- does it believe that it stands on a node of the set? -/
abbrev MISOutput := Bool

/-- The **output** of the agents of the family `gathering-graphs`: does the agent
declare that the gathering is accomplished? ([Dieudonne2016Anonymous], §1). -/
abbrev GatheringOutput := Bool

/-- The **output** of the agents of the family `leader-election-agents`: does the
agent claim to be the leader? ([Kshemkalyani2024AgentLE], Abstract). -/
abbrev LeaderOutput := Bool

/-- The **output** of the agents of the family `subgraph-counting-agents`: the
number of subgraphs the agent reports for the node it is on. -/
abbrev CountingOutput := ℕ

/-- The **marked set** of a round: the nodes of the agents that declare themselves
black ([Chand2023Cover], Definition 1). -/
def markedSetOf {k : ℕ} {V : Type*} (out : ℕ → Fin k → Bool) (pos : ℕ → Fin k → V)
    (t : ℕ) : Set V :=
  {v | ∃ i, out t i = true ∧ pos t i = v}

/-- The **delay** of an execution: the number of rounds between the start of the
first agent and the start of the later one -- the first round at which every
agent of the team has been activated at least once.

This is the round the survey's rendezvous and gathering times are counted from
([Dieudonne2014Mischief], §1.2: "the number of rounds between the wake-up of the
first good agent and the stop of all good agents").  A fully synchronous
execution has delay `0`. -/
noncomputable def execDelay {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.RelaxedExecution sys alg) : ℕ := by
  classical
  exact
    if h : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ e.sched t' then Nat.find h else 0

/-- **A fully synchronous execution has no delay**: every agent acts from the
first round on, so the later agent starts at the same time as the first one. -/
theorem execDelay_of_FSync {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.RelaxedExecution sys alg)
    (h : IsFSync e.sched) : execDelay e = 0 := by
  classical
  unfold execDelay
  have hex : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ e.sched t' := by
    refine ⟨0, fun i => ⟨0, le_rfl, by rw [h 0]; exact Set.mem_univ i⟩⟩
  rw [dite_eq_left hex]
  exact (Nat.find_eq_zero _).2 (by
    intro i
    exact ⟨0, le_rfl, by rw [h 0]; exact Set.mem_univ i⟩)

/-- The **live schedule** of a run of the family `black-hole-search`: in the round `t`,
the agents the scheduler activates and the agents that stand on the black hole (they
are destroyed, and the scheduler owes them nothing). -/
def bhSchedule {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    RoundSchedule (Fin p.agents) :=
  fun t => e.sched t ∪ {a | (e.conf t a).1.1 = w.blackHole}

/-- The number of nodes of an instance. -/
def instanceSize (w : GraphAgentInstance) : ℕ := w.n

/-- The number of edges of an instance. -/
def instanceEdges (w : GraphAgentInstance) : ℕ :=
  letI := w.hAdj
  (w.H.edgeFinset).card

/-- The memory an algorithm uses, in bits: the bits of its internal state and the
bits of what it carries -- the memory of the **program**, and nothing else (S11).

The **label** the adversary assigns to an agent is part of the instance (it is in
the agent's light, `visibleLabel`), and it is **not** counted: counting it would
give every algorithm at least `⌈log₂ k⌉` bits by definition, so that the values
below an `Ω(log k)` memory bound would not exist and the bound would be vacuous.
An algorithm that needs to *remember* its label has to store it in its states, and
then the states pay for it, which is the convention of [Augustine2018Tradeoffs]
(§3) and [Kshemkalyani2019Efficient]. -/
def programBits (p : GraphAgentProgram) : ℕ :=
  Common.bits (S := Fin p.states) + Common.bits (S := Fin p.dataStates)

/-- **`j` epochs have ended by round `r`**: each ends once every agent has been activated since
the end of the previous one. -/
def EpochsBy {ι : Type*} (σ : RoundSchedule ι) : ℕ → ℕ → Prop
  | 0, _ => True
  | j + 1, r => ∃ s ≤ r, EpochsBy σ j s ∧ ∀ i, ∃ u, s ≤ u ∧ u < r ∧ i ∈ σ u

/-- On a fully synchronous schedule an epoch is a round. -/
theorem epochsBy_fsync {ι : Type*} [Nonempty ι] (σ : RoundSchedule ι) (hσ : ∀ t, σ t = Set.univ)
    (j r : ℕ) : EpochsBy σ j r ↔ j ≤ r := by
  induction j generalizing r with
  | zero => simp [EpochsBy]
  | succ j ih =>
    simp only [EpochsBy]
    constructor
    · rintro ⟨s, hs, hj, hall⟩
      obtain ⟨u, hu1, hu2, -⟩ := hall (Classical.arbitrary ι)
      have := (ih s).1 hj
      omega
    · intro h
      refine ⟨r - 1, by omega, (ih _).2 (by omega), fun i => ⟨r - 1, le_rfl, by omega, ?_⟩⟩
      rw [hσ]; trivial

/-! ## The index-free programs of the team builder

Moved verbatim from `Assemble/GraphAgentsTeam.lean` (full names kept): the view without indices, the
uniform programs, the program a team of `k` agents runs, and the bits of an identifier a program that
reads labels is charged.  They read no axis. -/
structure GraphUniformView (Mem P W E : Type) where
  entry : Option P
  degree : ℕ
  arrival : P → P
  own : Mem
  others : Multiset Mem
  board : W
  extra : E
  /-- the label of the node, on labelled nodes (12 Nov 2026) -/
  node : Option ℕ := none

noncomputable def collapseView {k : ℕ} {Mem P W E : Type}
    (v : AgentSnap (Fin k) Mem P W E) : GraphUniformView Mem P W E where
  entry := v.entry
  degree := v.degree
  arrival := v.arrival
  own := v.own
  others := (Finset.univ.val.map v.others).filterMap id
  board := v.board
  extra := v.extra
  node := v.node

/-- An **index-free program**: a finite control (`states`), the data of its light
(`dataStates` values), its port register (the `entry` of its light) and, since 6 Nov 2026, an
optional **register** of unbounded size in its light (`usesReg`, a natural number, `RegType`):
the memory of a program that grows with the instance, as the `O(log n)`- and `O(k log n)`-bit
algorithms of the literature need.  The constant-memory programs are the ones without a
register (`usesReg = false`, the default). -/
structure GraphUniformProgram where
  states : ℕ
  hstates : 1 ≤ states
  dataStates : ℕ
  hdata : 1 ≤ dataStates
  /-- whether the agent keeps a register (a natural number in its light) -/
  usesReg : Bool := false
  init : Fin states
  initLight : ∀ D, GraphAgentMem dataStates D (RegType usesReg)
  compute : ∀ D, Fin states →
    GraphUniformView (GraphAgentMem dataStates D (RegType usesReg)) (Fin D) ℕ ℕ →
    Fin states × GraphAgentMem dataStates D (RegType usesReg) × AgentAct (Fin D)
  output : ∀ D, OutputChannel (Fin states)
    (GraphUniformView (GraphAgentMem dataStates D (RegType usesReg)) (Fin D) ℕ ℕ) AgentOutput

/-- The light of the agents of a uniform program. -/
abbrev GraphUniformProgram.Mem (u : GraphUniformProgram) (D : ℕ) : Type :=
  GraphAgentMem u.dataStates D (RegType u.usesReg)

def GraphUniformProgram.Silent (u : GraphUniformProgram) : Prop :=
  ∀ D s v, u.compute D s v = u.compute D s {v with others := 0}

noncomputable def GraphUniformProgram.runProgram (u : GraphUniformProgram) (k : ℕ) :
    GraphAgentProgram where
  agents := max 1 k
  hagents := Nat.le_max_left 1 k
  states := u.states
  hstates := u.hstates
  dataStates := u.dataStates
  hdata := u.hdata
  usesReg := u.usesReg
  init := u.init
  initLight := u.initLight
  compute := fun D s v => u.compute D s (collapseView v)

noncomputable def GraphUniformProgram.runAlgorithm (u : GraphUniformProgram) (k : ℕ) :
    GraphAgentAlgorithm where
  program := u.runProgram k
  output := fun D => ⟨fun s v => (u.output D).produce s (collapseView v)⟩

@[simp] theorem collapseView_forgetOthers {k : ℕ} {Mem P W E : Type}
    (v : AgentSnap (Fin k) Mem P W E) :
    collapseView (forgetOthers v) = {collapseView v with others := 0} := by
  cases v
  simp [collapseView, forgetOthers]
  induction k with
  | zero => rfl
  | succ k ih => simpa [Multiset.replicate_succ] using ih (fun _ => none)

/-- A light with its label erased. -/
def eraseLabelLight {M P R : Type} (l : AgentLight M P (Option ℕ) R) :
    AgentLight M P (Option ℕ) R :=
  { l with label := none }

/-- A uniform view with every label erased (the agent's own and the co-located agents'). -/
def GraphUniformProgram.eraseView (u : GraphUniformProgram) (D : ℕ)
    (v : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ) : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ :=
  { v with own := eraseLabelLight v.own, others := v.others.map eraseLabelLight }

/-- **A label-blind program**: its Compute (up to the label of the new light, which the engine
resets anyway, `computeFixed`) and its output do not depend on the labels of the view. -/
def GraphUniformProgram.LabelBlind (u : GraphUniformProgram) : Prop :=
  (∀ D s v, (u.compute D s v).1 = (u.compute D s (u.eraseView D v)).1 ∧
      eraseLabelLight (u.compute D s v).2.1 = eraseLabelLight (u.compute D s (u.eraseView D v)).2.1 ∧
      (u.compute D s v).2.2 = (u.compute D s (u.eraseView D v)).2.2) ∧
    (∀ D s v, (u.output D).produce s v = (u.output D).produce s (u.eraseView D v))

open Classical in
/-- **The bits of an identifier**, charged to a program that reads labels: `⌈log₂ k⌉`. -/
noncomputable def labelCharge (u : GraphUniformProgram) (w : GraphAgentInstance) : ℕ :=
  if u.LabelBlind then 0 else Nat.clog 2 w.team

/-- **A label-blind program is charged no identifier bits**: if the Compute phase and the output of
the program ignore the labels of the view (`LabelBlind`), `labelCharge` is `0` on every instance. -/
theorem labelCharge_of_blind {u : GraphUniformProgram} (h : u.LabelBlind)
    (w : GraphAgentInstance) : labelCharge u w = 0 := by
  simp [labelCharge, h]

/-- **The identifier charge is at most `⌈log₂ k⌉`**: for every uniform program and instance,
`labelCharge u w ≤ Nat.clog 2 w.team`, since the charge is either `0` (label-blind) or exactly that
value.  It is used in `ComposeFacts.lean` to bound the counted memory `bits + labelCharge`. -/
theorem labelCharge_le (u : GraphUniformProgram) (w : GraphAgentInstance) :
    labelCharge u w ≤ Nat.clog 2 w.team := by
  unfold labelCharge
  split_ifs <;> simp

/-! ## The goals of the families (moved verbatim from `Assemble/GraphAgents.lean`, 13 Nov 2026,
Stage C1: the family files of the composed models name them) -/

/-- The goal of the family `dispersion`: the time of first success and the memory
in bits (`Survey/Dispersion/Goal.lean`). -/
def dispersionGoal : GraphAgentGoal where
  family := .dispersion
  measure := .timeAndMemory

/-- The goal of the family `exploration`: the number of moves and the memory
(`Survey/Exploration/Goal.lean`). -/
def explorationGoal : GraphAgentGoal where
  family := .exploration
  measure := .movesAndMemory

/-- The goal of the family `black-hole-search`: the size of the team and the
search time (`Survey/BlackHoleSearch/Goal.lean`). -/
def blackHoleSearchGoal : GraphAgentGoal where
  family := .blackHoleSearch
  measure := .agentsAndTime

/-- The goal of the family `rendezvous`: the meeting time and the memory
(`Survey/Rendezvous/Goal.lean`). -/
def rendezvousGoal : GraphAgentGoal where
  family := .rendezvous
  measure := .timeAndMemory

/-- The goal of the family `bfs-agents`: the build time and the memory
(`Survey/BfsAgents/Goal.lean`). -/
def bfsAgentsGoal : GraphAgentGoal where
  family := .bfsAgents
  measure := .timeAndMemory

/-- The goal of the family `collaborative-exploration`: the exploration time and
the memory (`Survey/CollaborativeExploration/Goal.lean`). -/
def collaborativeExplorationGoal : GraphAgentGoal where
  family := .collaborativeExploration
  measure := .timeAndMemory

/-- The goal of the family `decontamination`: the size of the team and the
decontamination time (`Survey/Decontamination/Goal.lean`). -/
def decontaminationGoal : GraphAgentGoal where
  family := .decontamination
  measure := .agentsAndTime

/-- The goal of the family `dynamic-exploration`: the size of the team and the
time (`Survey/DynamicExploration/Goal.lean`). -/
def dynamicExplorationGoal : GraphAgentGoal where
  family := .dynamicExploration
  measure := .agentsAndTime

/-- The goal of the family `gathering-graphs`: the gathering time and the size of
the team (`Survey/GatheringGraphs/Goal.lean`). -/
def gatheringGraphsGoal : GraphAgentGoal where
  family := .gatheringGraphs
  measure := .agentsAndTime

/-- The goal of the family `leader-election-agents`: the election time and the
memory (`Survey/LeaderElectionAgents/Goal.lean`). -/
def leaderElectionAgentsGoal : GraphAgentGoal where
  family := .leaderElectionAgents
  measure := .timeAndMemory

/-- The goal of the family `mds-agents`: the time and the memory
(`Survey/MdsAgents/Goal.lean`). -/
def mdsAgentsGoal : GraphAgentGoal where
  family := .mdsAgents
  measure := .timeAndMemory

/-- The goal of the family `mis-agents`: the settling time and the memory
(`Survey/MisAgents/Goal.lean`). -/
def misAgentsGoal : GraphAgentGoal where
  family := .misAgents
  measure := .timeAndMemory

/-- The goal of the family `mst-agents`: the build time and the memory
(`Survey/MstAgents/Goal.lean`). -/
def mstAgentsGoal : GraphAgentGoal where
  family := .mstAgents
  measure := .timeAndMemory

/-- The goal of the family `subgraph-counting-agents`: the counting time and the
memory (`Survey/SubgraphCountingAgents/Goal.lean`). -/
def subgraphCountingAgentsGoal : GraphAgentGoal where
  family := .subgraphCountingAgents
  measure := .timeAndMemory

/-- The goal of the family `treasure-hunt`: the cost of the hunt and the help the
agent is given (`Survey/TreasureHunt/Goal.lean`). -/
def treasureHuntGoal : GraphAgentGoal where
  family := .treasureHunt
  measure := .timeAndMemory

end MobilityMatters.Assemble.GraphAgents
