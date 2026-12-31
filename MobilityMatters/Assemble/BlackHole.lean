module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Papers.BlackHoleRingTwoAgents
public import MobilityMatters.Papers.BlackHoleSyncModel
public import MobilityMatters.Papers.BlackHoleEmerging

@[expose] public section

/-!
# The assembler of the family `black-hole-search`

The graph-agents engine (`Assemble/GraphAgents.lean`, `Graphs/AgentsRound.lean`) cannot
host black hole search: its whiteboards are **read-only** (they belong to the adversary's
environment), its rounds let co-located agents act at once (no mutual exclusion), it has no
home base and no output channel for the location, and its goal of the family was "an agent
stands on the black hole", which one agent meets by walking in.  This assembler gives the
family its own semantics: the **asynchronous whiteboard model** of the papers
([Dobrev2006Searching], §2.1; [Dobrev2007Ring], §2.1), formalised in
`Papers/BlackHoleModel.lean`:

* agents start at a **home base** `h`, a safe node, and see the degree of their node, its
  whiteboard and their entry port -- not the node's identity, not the other agents;
* a **whiteboard** is read and written in one atomic action, one agent at a time;
* **asynchrony**: every action and every traversal takes a finite, unpredictable time
  (a fair schedule of events; an agent in transit is delivered by its own event);
* the **black hole** destroys an agent arriving there and leaves no trace;
* **the goal**: some agent survives, and every survivor has terminated reporting a port path
  to the black hole (`BlackHoleModel.Solved`), in every fair execution, wherever the black
  hole is (`b ≠ h`) -- except where the agents are **asynchronous, know only `n`, and the
  graph is arbitrary** (`coverGoal`: the variants `async-whiteboards` and `tokens`), where every
  survivor must have terminated with a **covering walk**: a walk from its node that never
  enters the black hole and passes through every other node (`BlackHoleModel.SolvedCover`;
  10 Nov 2026, `proof/bhs-goal-repair.md`).  There no protocol can know a link of the black
  hole (`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`, Theorem U of
  `proof/bhs-ignorance-repair.md`; [Dobrev2013Tokens], §1.1: "in the case of asynchronous
  agents in an unknown network, termination with an exact complete map in finite time is
  actually impossible"), while the old goal is attained in every other assembled setting.

## The axes

The axis types below contain **only the values this semantics implements**; the generator
gives the variants with any other value no model, and says why.

| axis | values assembled | reading |
|---|---|---|
| `appearance` | `initial`, `eventual` | the black hole is there from the start; or it appears at a time and node of the adversary's choice, at the home base only from time `1` (synchronous timing only; [Bonnet2026Searching], `BlackHoleEmerging`) |
| `direction` | `undirected` | port-labelled undirected graphs |
| `dynamics` | `static` | the graph does not change |
| `faults` | `none` | no faulty agents |
| `knowledge` | `none`, `sod`, `map` | `none`: the agents know `n` (the survey: "no knowledge of the topology ($n$ is known)"), so an algorithm is a protocol for every size; `map`: they know the graph and the home base, so an algorithm is a protocol for every instance |
| `marking` | `whiteboards`, `tokens`, `none` | whiteboards of unbounded content; tokens (a node holds a number of identical tokens, changed only by agents dropping the tokens they carry or picking up tokens there; each agent starts with the algorithm's number of tokens); none (writes discarded) |
| `timing` | `async`, `sync` | fair schedules of atomic events; synchronous rounds, co-located agents seeing each other (`BlackHoleSyncModel`) |
| `topology` | `arbitrary`, `ring` | `arbitrary`: simple 2-connected graphs ([Dobrev2006Searching], §2.1: "Let `G` be a simple 2-connected graph"); `ring`: the `n`-cycle with **every** port labelling (`ringL n hn lab`) |

Not assembled: an `eventual` appearance with `async` timing, dynamic graphs, Byzantine faults; `sod` is assembled on
arbitrary graphs and on rings (an instance carries a coding, admitted when it is a weak sense of
direction, `WeakSoD`; on a ring it must also be consistently oriented, `OrientedOf`; the algorithm is told `n` and the coding).

## The measures

* `agents`: the team of the algorithm.  `size`: `n`.  `degree`: the maximum degree.
  `edges`: the number of edges.
* `time`: the **cost**, the survey's secondary measure for asynchronous agents: the number of
  moves (traversals of a link), as the least uniform bound, over the positions of the black
  hole and the fair schedules, on the moves made before the goal is met; `0` when there is
  no uniform bound (the convention of `GraphAgents.instanceTime`).
* `bits` (memory) and `colours` are not measured (`0`): no claim of the family bounds them
  in a way this file states.
-/

namespace MobilityMatters.Assemble.BlackHole

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel

/-! ## The axes -/

/-- The appearance of the black hole: present from the start (`initial`), or appearing at a
time and a node of the adversary's choice (`eventual`, [Bonnet2026Searching]; assembled with
synchronous timing, `BlackHoleEmerging.ESolves`; with asynchronous timing it is **not
assembled**, and the generator gives such a variant no model). -/
inductive Appearance where
  | eventual
  | initial
  deriving DecidableEq, Repr

/-- The direction of the links: only `undirected` is assembled. -/
inductive Direction where
  | undirected
  deriving DecidableEq, Repr

/-- The dynamics of the graph: only `static` is assembled by this engine.  `oneInterval`
(1-interval connected) is the value of the dynamic variants, whose models are routed to
`Assemble.BlackHoleDynamic` (hub task 340, 2b of 8 Dec 2026). -/
inductive Dynamics where
  | static
  | oneInterval
  deriving DecidableEq, Repr

/-- The faults of the team: only `none` is assembled. -/
inductive Faults where
  | none
  deriving DecidableEq, Repr

/-- What the agents know: `n` (`none`, the survey's level 0); `n` and a **sense of
direction** (`sod`); or the map. -/
inductive Knowledge where
  | none
  | sod
  | map
  deriving DecidableEq, Repr

/-- The marking of the nodes: whiteboards; tokens (a node holds a number of identical
tokens, which an agent changes only by dropping tokens it carries or picking up tokens lying
there); or none (every write is discarded, so the whiteboards carry no information). -/
inductive Marking where
  | none
  | tokens
  | whiteboards
  deriving DecidableEq, Repr

/-- The timing: asynchronous (fair schedules of atomic events, `BlackHoleModel`) or
synchronous (rounds in which every agent acts, a move takes one round, and co-located agents
see each other's states, `BlackHoleSyncModel`; [Czyzowicz2006Complexity]). -/
inductive Timing where
  | async
  | sync
  deriving DecidableEq, Repr

/-- The topology: simple 2-connected graphs, or rings. -/
inductive Topology where
  | arbitrary
  | ring
  deriving DecidableEq, Repr

/-- The **axes** of a variant of the family. -/
structure BlackHoleAxes where
  appearance : Appearance
  direction : Direction
  dynamics : Dynamics
  faults : Faults
  knowledge : Knowledge
  marking : Marking
  timing : Timing
  topology : Topology

/-- The **goal** of the family: some agent survives, and every survivor has terminated
reporting a path to the black hole (`BlackHoleModel.Solved`), or, for asynchronous agents that
know only `n` on arbitrary graphs (`coverGoal`), a walk through every safe node
(`BlackHoleModel.SolvedCover`).  The structure only names it: the semantics is fixed by
`SolvesWith` and `CostBoundWith`, from the axes. -/
structure BlackHoleGoal where
  /-- the goal is `BlackHoleModel.Solved`, against every fair schedule -/
  locates : Unit := ()

/-- The goal of the family. -/
def blackHoleGoal : BlackHoleGoal := {}

/-! ## The assumptions of a variant -/

/-- The **assumptions** of a variant, in the order the survey records them (alphabetical):
the appearance, the direction, the dynamics and the faults are written in every variant;
the knowledge, the marking, the timing and the topology when they depart from the level-0
value. -/
def axesToAssumptions (axes : BlackHoleAxes) : Assumptions :=
  (match axes.appearance with
    | .eventual => [("appearance", "eventual")] | .initial => [("appearance", "initial")]) ++
  [("direction", "undirected")] ++
  (match axes.dynamics with
    | .static => [("dynamics", "static")] | .oneInterval => [("dynamics", "1-interval")]) ++
  [("faults", "none")] ++
  (match axes.knowledge with
    | .none => [] | .sod => [("knowledge", "sod")] | .map => [("knowledge", "map")]) ++
  (match axes.marking with
    | .none => [] | .tokens => [("marking", "tokens")]
    | .whiteboards => [("marking", "whiteboards")]) ++
  (match axes.timing with | .async => [] | .sync => [("timing", "sync")]) ++
  (match axes.topology with | .arbitrary => [] | .ring => [("topology", "ring")])

/-! ## The instances -/

/-- An instance on a simple 2-connected graph: `n` nodes, ports `Fin D`, a home base. -/
structure GraphInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the bound on the number of ports -/
  D : ℕ
  /-- the graph -/
  G : PortGraph (Fin n) D
  /-- the home base -/
  h : Fin n
  /-- the graph is simple -/
  noLoops : NoLoops G
  /-- the graph is 2-connected -/
  twoConnected : TwoConnected G
  /-- a **coding** of the port sequences (read only by the variants with a sense of
      direction, which admit the instance only when the coding is one, `WeakSoD`) -/
  code : List (Fin D) → ℕ := fun _ => 0

/-- An instance on a ring: the `n`-cycle with a port labelling (`ringL`: at `x` the port
`lab x` leads to `x + 1`), and a home base.  These are all the labellings of the cycle. -/
structure RingInst where
  /-- the number of nodes -/
  n : ℕ
  hn : 3 ≤ n
  /-- the port labelling -/
  lab : ZMod n → Fin 2
  /-- the home base -/
  h : ZMod n
  /-- a coding of the port sequences (read only by the variants with a sense of direction) -/
  code : List (Fin 2) → ℕ := fun _ => 0

/-- **Weak sense of direction** ([Flocchini et al.], the reading of [Dobrev2006Searching],
§2.1): the coding `c` names the nodes consistently: from any node, two walks get the same
code exactly when they end at the same node. -/
def WeakSoD {V : Type*} {D : ℕ} (G : PortGraph V D) (c : List (Fin D) → ℕ) : Prop :=
  ∀ x (p q : List (Fin D)) y z, follow (net G) x p = some y → follow (net G) x q = some z →
    (c p = c q ↔ y = z)

/-- The instances of a topology. -/
def World : Topology → Type
  | .arbitrary => GraphInst
  | .ring => RingInst

/-- The nodes of an instance. -/
def Nodes : (t : Topology) → World t → Type
  | .arbitrary, w => Fin (w : GraphInst).n
  | .ring, w => ZMod (w : RingInst).n

/-- The nodes of an instance have a decidable equality. -/
instance nodesDecEq : (t : Topology) → (w : World t) → DecidableEq (Nodes t w)
  | .arbitrary, w => inferInstanceAs (DecidableEq (Fin (w : GraphInst).n))
  | .ring, w => inferInstanceAs (DecidableEq (ZMod (w : RingInst).n))

/-- The bound on the ports of an instance. -/
def Ports : (t : Topology) → World t → ℕ
  | .arbitrary, w => (w : GraphInst).D
  | .ring, _ => 2

/-- The coding of an instance. -/
def codeOf : (t : Topology) → (w : World t) → List (Fin (Ports t w)) → ℕ
  | .arbitrary, w => (w : GraphInst).code
  | .ring, w => (w : RingInst).code

/-- A ring with a sense of direction is **consistently oriented** ([Bonnet2026Searching], §2:
"all the agents agree on what is the neighbor in the clockwise orientation"): every node's
port `0` leads clockwise.  Every consistently oriented ring is this one up to the names of its
(anonymous) nodes.  Graphs carry no such condition. -/
def OrientedOf : (t : Topology) → World t → Prop
  | .arbitrary, _ => True
  | .ring, w => ∀ x, (w : RingInst).lab x = 0

/-- The graph of an instance. -/
def graph : (t : Topology) → (w : World t) → PortGraph (Nodes t w) (Ports t w)
  | .arbitrary, w => (w : GraphInst).G
  | .ring, w => Papers.BlackHoleRingTwoAgents.ringL (w : RingInst).n (w : RingInst).hn
      (w : RingInst).lab

/-- The home base of an instance. -/
def home : (t : Topology) → (w : World t) → Nodes t w
  | .arbitrary, w => (w : GraphInst).h
  | .ring, w => (w : RingInst).h

/-- The number of nodes of an instance. -/
def size : (t : Topology) → World t → ℕ
  | .arbitrary, w => (w : GraphInst).n
  | .ring, w => (w : RingInst).n

/-- The maximum degree of an instance. -/
def maxDegree : (t : Topology) → World t → ℕ
  | .arbitrary, w => Finset.univ.sup (w : GraphInst).G.degree
  | .ring, _ => 2

/-- The number of edges of an instance. -/
def edges : (t : Topology) → World t → ℕ
  | .arbitrary, w => (∑ x, (w : GraphInst).G.degree x) / 2
  | .ring, w => (w : RingInst).n

/-- The **diameter** of an instance (6 Nov 2026): the diameter of the simple graph under the
ports (two nodes are adjacent when a port of one of them leads to the other). -/
noncomputable def diameter (t : Topology) (w : World t) : ℕ :=
  graphDiameter (SimpleGraph.fromRel fun u v : Nodes t w =>
    ∃ p : Fin (Ports t w), p.val < (graph t w).degree u ∧ (graph t w).nbr u p = v)

/-! ## The algorithms -/

/-- The protocols of a timing: asynchronous protocols (`BlackHoleModel.Protocol`) or
synchronous ones (`BlackHoleSyncModel.SProtocol`), states and whiteboards coded by `ℕ`. -/
def ProtoT : Timing → ℕ → Type
  | .async, D => Protocol ℕ ℕ D
  | .sync, D => Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D

/-- An algorithm of agents that know `n`: a protocol for every size and every bound on the
ports, and a team. -/
structure KnownAlgo (tm : Timing) where
  /-- the protocol run on the instances of `n` nodes with ports `Fin D` -/
  P : ℕ → (D : ℕ) → ProtoT tm D
  /-- the number of agents -/
  k : ℕ
  /-- the number of tokens each agent carries at the start (read only when the variant's
      marking is `tokens`) -/
  tokens : ℕ := 0

/-- An algorithm of agents that have the map: a protocol for every instance, and a team. -/
structure MapAlgo (t : Topology) (tm : Timing) where
  /-- the protocol run on the instance -/
  P : (w : World t) → ProtoT tm (Ports t w)
  /-- the number of agents -/
  k : ℕ
  /-- the number of tokens each agent carries at the start (read only when the variant's
      marking is `tokens`) -/
  tokens : ℕ := 0

/-- An algorithm of agents with a sense of direction: a protocol for every size, every bound
on the ports and every coding (the agents know `n` and the coding), and a team. -/
structure SodAlgo (tm : Timing) where
  /-- the protocol run on the instances of `n` nodes, ports `Fin D`, coding `c` -/
  P : ℕ → (D : ℕ) → (List (Fin D) → ℕ) → ProtoT tm D
  /-- the number of agents -/
  k : ℕ
  /-- the number of tokens each agent carries at the start -/
  tokens : ℕ := 0

/-- The algorithms, for a knowledge, a topology and a timing. -/
def AlgoOf : Knowledge → Topology → Timing → Type
  | .none, _, tm => KnownAlgo tm
  | .sod, _, tm => SodAlgo tm
  | .map, t, tm => MapAlgo t tm

/-- The protocol an algorithm runs on an instance. -/
def protoOf : (k : Knowledge) → (t : Topology) → (tm : Timing) → AlgoOf k t tm →
    (w : World t) → ProtoT tm (Ports t w)
  | .none, t, tm, alg, w => (alg : KnownAlgo tm).P (size t w) (Ports t w)
  | .sod, t, tm, alg, w => (alg : SodAlgo tm).P (size t w) (Ports t w) (codeOf t w)
  | .map, _, tm, alg, w => (alg : MapAlgo _ tm).P w

/-- The team of an algorithm. -/
def teamOf : (k : Knowledge) → (t : Topology) → (tm : Timing) → AlgoOf k t tm → ℕ
  | .none, _, tm, alg => (alg : KnownAlgo tm).k
  | .sod, _, tm, alg => (alg : SodAlgo tm).k
  | .map, _, tm, alg => (alg : MapAlgo _ tm).k

/-- **No marking**: the protocol with every write discarded (it writes back the whiteboard it
read, so the whiteboards keep their initial content). -/
def unmark : (tm : Timing) → {D : ℕ} → ProtoT tm D → ProtoT tm D
  | .async, D, P =>
    let Q : Protocol ℕ ℕ D := P
    (Protocol.mk Q.init Q.board0 (fun s v => ((Q.act s v).1, v.board, (Q.act s v).2.2)) :
      Protocol ℕ ℕ D)
  | .sync, D, P =>
    let Q : Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D := P
    (Papers.BlackHoleSyncModel.SProtocol.mk Q.init Q.board0
      (fun s v => ((Q.act s v).1, v.board, (Q.act s v).2.2)) :
      Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D)

/-- **Tokens**: the count of tokens at the node after an action, from the count `x` the
agent finds, the count `want` the protocol asks for and the number `c` of tokens it carries:
it can drop at most `c` tokens, and pick up at most the `x` lying there. -/
def tokenCount (x want c : ℕ) : ℕ := if x ≤ want then x + min (want - x) c else want

/-- The tokens the agent carries afterwards: the total is conserved. -/
def tokenCarry (x want c : ℕ) : ℕ := c + x - tokenCount x want c

/-- **Tokens**: the protocol played with tokens.  The whiteboard of a node is the number of
tokens on it (`0` at the start); the agent's state also holds the number of tokens it
carries (`τ` at the start), coded with `Nat.pair`; the count the protocol writes is what it
asks for, and the move is clamped to the tokens available (`tokenCount`), so tokens are
neither created nor destroyed. -/
def tokenize : (tm : Timing) → {D : ℕ} → ℕ → ProtoT tm D → ProtoT tm D
  | .async, D, τ, P =>
    let Q : Protocol ℕ ℕ D := P
    (Protocol.mk (fun i => Nat.pair τ (Q.init i)) 0
      (fun s v =>
        let r := Q.act (Nat.unpair s).2 v
        (Nat.pair (tokenCarry v.board r.2.1 (Nat.unpair s).1) r.1,
          tokenCount v.board r.2.1 (Nat.unpair s).1, r.2.2)) : Protocol ℕ ℕ D)
  | .sync, D, τ, P =>
    let Q : Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D := P
    (Papers.BlackHoleSyncModel.SProtocol.mk (fun i => Nat.pair τ (Q.init i)) 0
      (fun s v =>
        let r := Q.act (Nat.unpair s).2 v
        (Nat.pair (tokenCarry v.board r.2.1 (Nat.unpair s).1) r.1,
          tokenCount v.board r.2.1 (Nat.unpair s).1, r.2.2)) :
      Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D)

/-- The protocol under the marking of the variant (`τ`: the tokens of each agent). -/
def marked : Marking → (tm : Timing) → {D : ℕ} → ℕ → ProtoT tm D → ProtoT tm D
  | .whiteboards, _, _, _, P => P
  | .tokens, tm, _, τ, P => tokenize tm τ P
  | .none, tm, _, _, P => unmark tm P

/-- The tokens of each agent of an algorithm. -/
def tokensOf : (k : Knowledge) → (t : Topology) → (tm : Timing) → AlgoOf k t tm → ℕ
  | .none, _, tm, alg => (alg : KnownAlgo tm).tokens
  | .sod, _, tm, alg => (alg : SodAlgo tm).tokens
  | .map, _, tm, alg => (alg : MapAlgo _ tm).tokens

/-- The algorithms of a variant. -/
abbrev Algo (axes : BlackHoleAxes) : Type := AlgoOf axes.knowledge axes.topology axes.timing

/-- The protocol an algorithm of the variant runs on an instance, under its marking. -/
abbrev proto (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology) :
    ProtoT axes.timing (Ports axes.topology w) :=
  marked axes.marking axes.timing (tokensOf axes.knowledge axes.topology axes.timing alg)
    (protoOf axes.knowledge axes.topology axes.timing alg w)

/-- The team of an algorithm of the variant. -/
abbrev team (axes : BlackHoleAxes) : Algo axes → ℕ :=
  teamOf axes.knowledge axes.topology axes.timing

/-! ## The goal and the cost -/

/-- **Which output the goal reads** (10 Nov 2026): `true` exactly where the agents are
asynchronous, know only `n`, and the graph is arbitrary (the variants `async-whiteboards` and
`tokens`).  There the goal is the **covering walk** (`BlackHoleModel.SolvedCover`), because no
protocol can certify a link of the black hole: the agents destroyed through two links of the
black hole look exactly like two slow agents crossing on a link between its two neighbours
(`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`; [Dobrev2013Tokens], §1.1 and §2;
[Balamohan2016Tokens], Lemma 2(3)).  Everywhere else (a ring, a sense of direction, a map,
synchronous agents) the goal is the port path (`BlackHoleModel.Solved`), as before. -/
def coverGoal (axes : BlackHoleAxes) : Bool :=
  match axes.timing, axes.knowledge, axes.topology with
  | .async, .none, .arbitrary => true
  | _, _, _ => false

/-- The algorithm **solves** the instance with the black hole at `b`, under the timing; for
asynchronous agents, the flag `cover` (`coverGoal`) selects the covering walk. -/
def SolvesWith : (tm : Timing) → Bool → {V : Type} → [DecidableEq V] → {D : ℕ} →
    PortGraph V D → V → V → ProtoT tm D → ℕ → Prop
  | .async, false, _, _, _, G, h, b, P, k => Solves G h b P k
  | .async, true, _, _, _, G, h, b, P, k => SolvesCover G h b P k
  | .sync, _, _, _, _, G, h, b, P, k => Papers.BlackHoleSyncModel.SSolves G h b P k

/-- The algorithm **solves** the instance with an **eventually-emerging** black hole: for
synchronous agents, wherever and whenever it appears (at the home base only from time `1`),
some agent survives and every survivor terminates reporting a path to it
(`BlackHoleEmerging.ESolves`, [Bonnet2026Searching]).  Asynchronous emergence is **not
assembled** (the generator refuses it); the reading below is then the initial black hole's. -/
def EventualSolves : (tm : Timing) → Bool → {V : Type} → [DecidableEq V] → {D : ℕ} →
    PortGraph V D → V → ProtoT tm D → ℕ → Prop
  | .sync, _, _, _, _, G, h, P, k => Papers.BlackHoleEmerging.ESolves G h P k
  | .async, false, _, _, _, G, h, P, k => ∀ b, b ≠ h → Solves G h b P k
  | .async, true, _, _, _, G, h, P, k => ∀ b, b ≠ h → SolvesCover G h b P k

/-- The algorithm **solves** the instance: wherever the black hole is (not on the home base),
its team, started at the home base, reaches a solved configuration (in every fair execution,
for asynchronous agents; in the execution, for synchronous ones). -/
def SolvesAt (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology) : Prop :=
  match axes.appearance with
  | .eventual =>
    EventualSolves axes.timing (coverGoal axes) (graph axes.topology w) (home axes.topology w)
      (proto axes alg w) (team axes alg)
  | .initial =>
    ∀ b, b ≠ home axes.topology w →
      SolvesWith axes.timing (coverGoal axes) (graph axes.topology w) (home axes.topology w) b
        (proto axes alg w) (team axes alg)

/-- A **move** at the instant `t`: the agent of the event leaves its node through a port
(it was at a node and is now in transit). -/
def IsMove {V : Type*} {D k : ℕ} {S W : Type*} (c c' : Config V S W D k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

/-- The number of moves made before the instant `T`. -/
noncomputable def movesBefore {V : Type*} {D k : ℕ} {S W : Type*} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t =>
    IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1)).card

/-- `m` bounds the **cost** of a protocol on a graph, whatever the position of the black hole:
for asynchronous agents the number of moves made before the goal is met (the port path, or,
with the flag `cover`, the covering walk), against every fair schedule (the survey's cost);
for synchronous agents the number of rounds (the survey's time). -/
def CostBoundWith : (tm : Timing) → Bool → {V : Type} → [DecidableEq V] → {D : ℕ} →
    PortGraph V D → V → ProtoT tm D → ℕ → ℕ → Prop
  | .async, false, _, _, _, G, h, P, k, m => ∀ b, b ≠ h → ∀ σ : ℕ → Fin k × Bool, Fair σ →
      ∃ T, Solved (net G) b (run (net G) b h P σ T) ∧ movesBefore (net G) b h P σ T ≤ m
  | .async, true, _, _, _, G, h, P, k, m => ∀ b, b ≠ h → ∀ σ : ℕ → Fin k × Bool, Fair σ →
      ∃ T, SolvedCover (net G) b (run (net G) b h P σ T) ∧ movesBefore (net G) b h P σ T ≤ m
  | .sync, _, _, _, _, G, h, P, k, m => ∀ b, b ≠ h → ∃ T, T ≤ m ∧
      Papers.BlackHoleSyncModel.SSolved (net G) b
        (Papers.BlackHoleSyncModel.srun (k := k) (net G) b h P T)

/-- `m` bounds the cost with an eventually-emerging black hole: the number of rounds **after
the appearance** ([Bonnet2026Searching]: "the time complexity is always computed starting from
the time at which the BH appears"), whatever the node and the time of the appearance. -/
def EventualCostBound : (tm : Timing) → Bool → {V : Type} → [DecidableEq V] → {D : ℕ} →
    PortGraph V D → V → ProtoT tm D → ℕ → ℕ → Prop
  | .sync, _, _, _, _, G, h, P, k, m => ∀ u t₀, (u = h → 1 ≤ t₀) → ∃ T, T ≤ t₀ + m ∧
      Papers.BlackHoleSyncModel.SSolved (net G) u
        (Papers.BlackHoleEmerging.erun (k := k) (net G) u t₀ h P T)
  | .async, cover, _, _, _, G, h, P, k, m => CostBoundWith .async cover G h P k m

/-- `m` is a **uniform bound on the cost** of the algorithm on the instance. -/
def CostBound (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology) (m : ℕ) :
    Prop :=
  match axes.appearance with
  | .eventual =>
    EventualCostBound axes.timing (coverGoal axes) (graph axes.topology w) (home axes.topology w)
      (proto axes alg w) (team axes alg) m
  | .initial =>
    CostBoundWith axes.timing (coverGoal axes) (graph axes.topology w) (home axes.topology w)
      (proto axes alg w) (team axes alg) m

/-- The instance is **admitted**: with a sense of direction, its coding is one and (on a ring)
it is consistently oriented; otherwise every instance is. -/
def Admitted (axes : BlackHoleAxes) (w : World axes.topology) : Prop :=
  axes.knowledge = .sod →
    WeakSoD (graph axes.topology w) (codeOf axes.topology w) ∧ OrientedOf axes.topology w

/-- The **cost**: the least uniform bound, `0` when there is none, and `0` on an instance the
variant does not admit (the convention of `GraphAgents.instanceTime`, which is `0` off the
algorithm's team: the measure is read on the admitted instances). -/
noncomputable def cost (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology) :
    ℕ := by
  classical
  exact if Admitted axes w then (if h : ∃ m, CostBound axes alg w m then Nat.find h else 0)
    else 0

/-- **The cost is at most any uniform bound** (on an admitted instance, and trivially off). -/
theorem cost_le (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology) (m : ℕ)
    (hm : CostBound axes alg w m) : cost axes alg w ≤ m := by
  classical
  unfold cost
  split_ifs with h1 h2
  · exact Nat.find_min' h2 hm
  · exact absurd ⟨m, hm⟩ h2
  · exact Nat.zero_le _

/-! ## The assembler -/

/-- **The model of a variant of the family `black-hole-search`.** -/
noncomputable def assemble (axes : BlackHoleAxes) (_goal : BlackHoleGoal) : Model where
  assumptions := axesToAssumptions axes
  World := World axes.topology
  Algo := Algo axes
  goal alg w := SolvesAt axes alg w
  Solves alg w := SolvesAt axes alg w
  admits _ w := Admitted axes w
  timeBounded alg w := ∃ m, CostBound axes alg w m
  team _ := 0
  size w := size axes.topology w
  edges w := edges axes.topology w
  degree w := maxDegree axes.topology w
  diameter w := diameter axes.topology w
  agents alg := team axes alg
  colours _ := 0
  bits _ _ := 0
  time alg w := cost axes alg w

/-- The assembled model carries the assumptions of the axes. -/
theorem assemble_assumptions (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

end MobilityMatters.Assemble.BlackHole
