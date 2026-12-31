module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Formalization.Claims.Rendezvous.Anonymous
public import MobilityMatters.Formalization.Claims.Rendezvous.AnonymousTreesSimultaneous
public import MobilityMatters.Formalization.Claims.Rendezvous.Async
public import MobilityMatters.Formalization.Claims.Rendezvous.AsyncAnonymous
public import MobilityMatters.Formalization.Claims.Rendezvous.InfiniteDegrees
public import MobilityMatters.Formalization.Claims.Rendezvous.Labelled
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledRingsSimultaneous
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledTrees

@[expose] public section

/-!
# Rendezvous: the models of the family, and the survey's claims about them

Two mobile agents, each running the same algorithm, start at **different nodes** of an unknown
**connected port-labelled graph** and must **meet**: in the synchronous model they have to be at
the same node in the same round; in the asynchronous model an adversary controls their speeds
and they may also meet inside an edge.  The agents are either **labelled** (distinct labels
from `{1, …, L}`; `λ` is the smaller label) or **anonymous**.  They may start at different times;
`τ` is the delay.  **Time** is the number of rounds from the start of the later agent
(synchronous) or the total number of moves, that is edge traversals (asynchronous).
**Memory** is bits per agent.

This file gives, for each of the eight variants of the survey's problem `rendezvous`, a
**concrete** model: the instances, the algorithms (with the paper's view, memory, coins and
communication), the scheduler, the goal and the measures, exactly as the paper behind the
variant counts them.  The models are then used to discharge the obligations that
`MobilityMatters.Formalization.Claims` states for the family.

## The sources

* A. Dessmark, P. Fraigniaud, D. R. Kowalski, A. Pelc, *Deterministic rendezvous in graphs*,
  Algorithmica 46(1):69–96 (ESA 2003).  Section 1.1 is the model (synchronous steps, ports
  numbered `1, …, d` at every node with no coherence between the two ends of an edge, the
  agent learns the entry port and the degree of the node, labels are distinct integers `> 1`
  and each agent knows only its own, the cost is the number of steps since the startup of the
  later agent, crossing inside an edge does not count); Theorem 2.1 is Procedure
  Extend-Labels (`2⌈log λ⌉ + 6` steps on `K₂`), Theorem 2.2 is the `O(n + log λ)` algorithm for
  trees, Theorem 2.3 the matching `Ω(n + log λ)` lower bound, Lemmas 3.1–3.2 and Theorem 3.1
  the `Θ(D log λ)` result for rings with simultaneous start, Proposition 3.1 the
  `Ω(n + D log λ)` bound for rings with arbitrary delay, Theorems 3.2–3.3 the ring algorithms,
  Theorem 4.1 the `O(D Δ^D log λ)` algorithm for simultaneous start, Theorem 4.3 the
  polynomial-time algorithm for arbitrary graphs and Theorem 4.4 the `Ω(n²)` lower bound.
* P. Fraigniaud, A. Pelc, *Delays induce an exponential memory gap for rendezvous in trees*,
  ACM Trans. Algorithms 9(2):17 (DISC 2008).  Definition 1.1 is "a pair of agents solves the
  rendezvous problem", Definition 1.2 "perfectly symmetrizable", Fact 1.1 the feasibility
  characterisation, Theorem 3.1 the `Ω(log n)` memory bound for the line with arbitrary delay
  and Theorem 4.1 the `O(log ν + log log n)` bound for trees with simultaneous start.  Memory
  is counted as the number of states of the automaton, equivalently `⌈log₂ K⌉` bits.
* J. Czyzowicz, A. Kosowski, A. Pelc, *How to meet when you forget: log-space rendezvous in
  arbitrary graphs*, Distributed Computing 25(2):165–178 (PODC 2010).  Two **anonymous** agents
  with `O(log n)` bits of memory meet whenever their starting nodes have different views.
* D. Pattanayak, A. Pelc, *Deterministic treasure hunt and rendezvous in arbitrary connected
  graphs*, Information Processing Letters 185:106455 (2024).  Section 1.2 is the model: graphs
  whose nodes have finite or countably infinite degree, ports numbered `1, …, d` at a finite
  node and by all positive integers at an infinite one, agents woken by an adversary,
  Theorem 3.1 the `O((W log L)³)` algorithm.
* G. De Marco, L. Gargano, E. Kranakis, D. Krizanc, A. Pelc, U. Vaccaro, *Asynchronous
  deterministic rendezvous in graphs*, Theoret. Comput. Sci. 355(3):315–326 (MFCS 2005).
* J. Czyzowicz, A. Pelc, A. Labourel, *How to meet asynchronously (almost) everywhere*,
  ACM Trans. Algorithms 8(4):37 (SODA 2010).
* Y. Dieudonné, A. Pelc, V. Villain, *How to meet asynchronously at polynomial cost*,
  SIAM J. Comput. 44(3):844–867 (PODC 2013).
* S. Guilbault, A. Pelc, *Asynchronous rendezvous of anonymous agents in arbitrary graphs*,
  OPODIS 2011:421–434.

## What is proved here

The generator of `Claims.lean` turned every measure the survey does not record (a "-") into
`Bound.exact 0`, so most of the obligations of this family ask for an algorithm with **no
memory at all** (labelled and asynchronous variants) or for an algorithm that **meets in zero
rounds** (anonymous variants).  Both readings are false in the concrete models below, and the
file proves the negations, together with the lower-bound statements that the survey's primer
records and that survive the translation.
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Formalization

/-! ## Port-labelled graphs -/

/-- A **port-labelled graph**, as the agents see it.

`degree v` is the number of ports at the node `v`; `none` means that `v` has countably
infinite degree (the model of [Pattanayak2024Treasure]).  `neighbour v i` is the node at the
other end of the port `i + 1` at `v`: the ports of a node are numbered `1, …, d` in the papers
of [Dessmark2006Deterministic] and [Fraigniaud2013Delays], and the two ends of an edge may
carry different numbers ("port labeling is local").  `finInj` says that, at a node of finite
degree, distinct ports lead to distinct nodes. -/
structure PortGraph (V : Type) where
  /-- the number of ports at each node; `none` for countably infinite degree -/
  degree : V → Option ℕ
  /-- the node at the other end of the port `i + 1` at `v` -/
  neighbour : V → ℕ → V
  /-- at a node of finite degree `d`, the ports `1, …, d` lead to distinct nodes -/
  finInj : ∀ (v : V) (d : ℕ) (_h : degree v = some d),
    Function.Injective (fun i : Fin d => neighbour v i.val)

/-- Whether the port `p` (numbered from `1`) exists at `v`. -/
def PortGraph.hasPort (G : PortGraph V) (v : V) (p : ℕ) : Bool :=
  match G.degree v with
  | none => 1 ≤ p
  | some d => 1 ≤ p ∧ p ≤ d

/-- A walk of ports from `u` to `v`. -/
inductive PWalk {V : Type} (G : PortGraph V) : V → V → Prop where
  | refl (v : V) : PWalk G v v
  | step {u v w : V} {i : ℕ} (hp : G.hasPort v (i + 1) = true) (hn : G.neighbour v i = w)
      (hw : PWalk G u v) : PWalk G u w

/-- The graph is **connected**: every two nodes are joined by a finite walk of ports. -/
def Connected {V : Type} (G : PortGraph V) : Prop := ∀ u v : V, Nonempty (PWalk G u v)

/-- The number of edges of a finite port-labelled graph. -/
noncomputable def PortGraph.edgeCount {V : Type} [Fintype V] (G : PortGraph V) : ℕ :=
  (∑ v : V, (G.degree v).getD 0) / 2

/-- The maximum degree of a finite port-labelled graph. -/
noncomputable def PortGraph.maxDegree {V : Type} [Fintype V] (G : PortGraph V) : ℕ :=
  Finset.univ.sup (fun v => (G.degree v).getD 0)

/-! ## The agents: views, memory, programs -/

/-- The **view** of an agent: the degree of the node it is at, and the port by which it
entered that node (`none` at its start node).  This is exactly what the agents of
[Dessmark2006Deterministic] learn: "During the execution of the algorithm, an agent learns the
local port number by which it enters a node and the degree of the node." -/
structure View where
  /-- the degree of the node; `none` for countably infinite degree -/
  degree : Option ℕ
  /-- the port by which the agent entered the node -/
  entry : Option ℕ
  deriving DecidableEq

/-- An **algorithm** for the agents.

`ι` is the agent's own input: its label for labelled agents, `unit` for anonymous ones (the
agents are then identical, "same algorithm, same initial memory").  `m` is the number of **bits
of memory** the agent uses; the agent has `2 ^ m` states, as in [Fraigniaud2013Delays] ("an
automaton with `K` states requires `Θ(log K)` bits of memory").  The step function is
deterministic, as in every paper of the family; the agent's label, its memory and its view
determine its next memory and the port it takes (`none` if it stays). -/
structure Program (ι : Type) (m : ℕ) where
  /-- the initial state -/
  init : Fin (2 ^ m)
  /-- the step function: the agent's input, its memory and its view -/
  step : ι → Fin (2 ^ m) → View → Fin (2 ^ m) × Option ℕ

/-- The state of an agent: its memory, its node, and the port by which it entered. -/
structure AState (ι : Type) (V : Type) (m : ℕ) where
  /-- the memory -/
  mem : Fin (2 ^ m)
  /-- the node the agent is at -/
  node : V
  /-- the port by which the agent entered the node -/
  entry : Option ℕ

/-- One step of an agent.  The agent chooses a port; if the port does not exist at the node the
agent stays where it is (and keeps its entry port). -/
def Program.stepState {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) : AState ι V m :=
  let view : View := ⟨G.degree s.node, s.entry⟩
  let (mem', mv) := P.step a s.mem view
  match mv with
  | none => ⟨mem', s.node, s.entry⟩
  | some p => if G.hasPort s.node p then ⟨mem', G.neighbour s.node (p - 1), some p⟩
              else ⟨mem', s.node, s.entry⟩

/-- The trajectory of an agent: after `t` of its own steps it is at
`(P.run G a start t).node`. -/
def Program.run {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (start : V) : ℕ → AState ι V m
  | 0 => ⟨P.init, start, none⟩
  | t + 1 => P.stepState G a (P.run G a start t)

/-- The **effective port** an agent takes at a view: the port it names, if that port exists at
the node (whose degree the view records), and `none` if the agent stays. -/
def effPort (view : View) (mv : Option ℕ) : Option ℕ :=
  match mv, view.degree with
  | none, _ => none
  | some p, none => if 1 ≤ p then some p else none
  | some p, some d => if 1 ≤ p ∧ p ≤ d then some p else none

/-! ## The instances -/

/-- An instance of the **labelled** rendezvous problem on a finite port-labelled graph: the
graph, the two distinct start nodes, the two distinct labels, and the delay `τ` between the
starts.  The delay is the survey's `start` axis at its level 0 ("an adversary wakes the agents
at times `t₁` and `t₂`"). -/
structure FLInstance (N : ℕ) where
  /-- the port-labelled graph -/
  G : PortGraph (Fin N)
  /-- the graph is connected -/
  conn : Connected G
  /-- every node has finite degree (the variants of this family are about finite graphs) -/
  finiteDeg : ∀ v : Fin N, G.degree v ≠ none
  /-- the two start nodes -/
  start : Fin 2 → Fin N
  /-- the agents start at different nodes -/
  start_ne : start 0 ≠ start 1
  /-- the two labels -/
  label : Fin 2 → ℕ
  /-- the labels are distinct -/
  label_ne : label 0 ≠ label 1
  /-- the delay: agent `1` starts `delay` rounds after agent `0` -/
  delay : ℕ

/-- An instance of the **anonymous** rendezvous problem on a finite port-labelled graph.  The
agents are identical, so the instance carries no labels. -/
structure FAInstance (N : ℕ) where
  /-- the port-labelled graph -/
  G : PortGraph (Fin N)
  /-- the graph is connected -/
  conn : Connected G
  /-- every node has finite degree -/
  finiteDeg : ∀ v : Fin N, G.degree v ≠ none
  /-- the two start nodes -/
  start : Fin 2 → Fin N
  /-- the agents start at different nodes -/
  start_ne : start 0 ≠ start 1
  /-- the delay -/
  delay : ℕ

/-- An instance of the labelled rendezvous problem on a **countable** port-labelled graph, whose
nodes may have countably infinite degree: the model of [Pattanayak2024Treasure].  The nodes
are the integers. -/
structure CLInstance where
  /-- the port-labelled graph -/
  G : PortGraph ℤ
  /-- the graph is connected -/
  conn : Connected G
  /-- the two start nodes -/
  start : Fin 2 → ℤ
  /-- the agents start at different nodes -/
  start_ne : start 0 ≠ start 1
  /-- the two labels -/
  label : Fin 2 → ℕ
  /-- the labels are distinct -/
  label_ne : label 0 ≠ label 1
  /-- the delay -/
  delay : ℕ

/-- A **tree**: the graph is connected and has `N - 1` edges.  (For a connected loopless graph
with distinct ports this is equivalent to being a tree.) -/
def IsTree {N : ℕ} (G : PortGraph (Fin N)) : Prop :=
  Connected G ∧ G.edgeCount = N - 1

/-- A **ring**: the graph is connected, has at least three nodes and every node has degree two.
(For a connected loopless graph with distinct ports this is a cycle.) -/
def IsRing {N : ℕ} (G : PortGraph (Fin N)) : Prop :=
  3 ≤ N ∧ Connected G ∧ ∀ v : Fin N, G.degree v = some 2

/-! ## Meeting, and the two schedulers -/

/-- The two agents **meet** in round `t` of the synchronous execution: agent `0`, which starts
at round `0`, and agent `1`, which starts at round `delay`, are at the same node.  Crossing
inside an edge does not count, as in [Dessmark2006Deterministic]. -/
def SyncMeet {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V)
    (a : Fin 2 → ι) (start : Fin 2 → V) (delay : ℕ) (t : ℕ) : Prop :=
  delay ≤ t ∧
    (P.run G (a 0) (start 0) t).node = (P.run G (a 1) (start 1) (t - delay)).node

/-- The **time** an algorithm takes in an instance: the number of rounds from the start of the
later agent until the two agents meet, as the survey counts it ("Time is the number of rounds
from the start of the later agent").  It is `0` if the agents never meet. -/
noncomputable def syncTime {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V)
    (a : Fin 2 → ι) (start : Fin 2 → V) (delay : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, SyncMeet P G a start delay t then Nat.find h - delay else 0

/-- The **goal** of the synchronous model: the two agents meet. -/
def syncGoal {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : Fin 2 → ι)
    (start : Fin 2 → V) (delay : ℕ) : Prop := ∃ t, SyncMeet P G a start delay t

/-- A **schedule** for asynchronous agents: `cnt t i` is the number of steps agent `i` has taken
by real time `t`.  The adversary chooses it: it is how the adversary controls the speeds of the
agents ([DeMarco2006Asynchronous], [Czyzowicz2012Everywhere], [Dieudonne2015Polynomial]).  The
agent `i` takes a step at time `t` exactly when `cnt (t + 1) i = cnt t i + 1`. -/
structure AsyncSched where
  /-- the number of steps taken by each agent -/
  cnt : ℕ → Fin 2 → ℕ
  /-- an agent never undoes a step -/
  mono : ∀ t i, cnt t i ≤ cnt (t + 1) i
  /-- an agent takes at most one step per unit of time -/
  step : ∀ t i, cnt (t + 1) i ≤ cnt t i + 1
  /-- every agent acts infinitely often -/
  fair : ∀ i T, ∃ t ≥ T, cnt (t + 1) i = cnt t i + 1

/-- The two agents **meet** in the asynchronous execution of the schedule `s` at time `t`: they
are at the same node, or they traverse the same edge in opposite directions and so meet inside
it (the survey: "in the asynchronous model an adversary controls their speeds and they may
also meet inside an edge"). -/
def AsyncMeet {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V)
    (a : Fin 2 → ι) (start : Fin 2 → V) (delay : ℕ) (s : AsyncSched) (t : ℕ) : Prop :=
  delay ≤ t ∧
    ((P.run G (a 0) (start 0) (s.cnt t 0)).node = (P.run G (a 1) (start 1) (s.cnt t 1)).node ∨
      (s.cnt (t + 1) 0 = s.cnt t 0 + 1 ∧ s.cnt (t + 1) 1 = s.cnt t 1 + 1 ∧
        (P.run G (a 0) (start 0) (s.cnt t 0)).node
          = (P.run G (a 1) (start 1) (s.cnt t 1 + 1)).node ∧
        (P.run G (a 1) (start 1) (s.cnt t 1)).node
          = (P.run G (a 0) (start 0) (s.cnt t 0 + 1)).node))

/-- The **time** an algorithm takes in an instance of the asynchronous model: the least number
of rounds in which some schedule of the adversary brings the two agents together.  The survey
counts the total number of moves (edge traversals) in the worst case; the measure here is the
corresponding best case, and so a lower bound on it. -/
noncomputable def asyncTime {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V)
    (a : Fin 2 → ι) (start : Fin 2 → V) (delay : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, ∃ s : AsyncSched, ∃ t ≤ n, AsyncMeet P G a start delay s t then
    Nat.find h
  else 0

/-- The **goal** of the asynchronous model: the two agents meet, whatever the schedule of the
adversary. -/
def asyncGoal {V : Type} {ι : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : Fin 2 → ι)
    (start : Fin 2 → V) (delay : ℕ) : Prop :=
  ∀ s : AsyncSched, ∃ t, AsyncMeet P G a start delay s t

/-! ## The models of the eight variants -/

/-- **The model of the variant "Labelled agents, arbitrary finite graphs"** of the survey's
problem `rendezvous`.

The instances are the finite connected port-labelled graphs of
[Dessmark2006Deterministic] §1.1 with two distinct start nodes, two distinct labels and an
arbitrary delay `τ`; the agent knows only its own label, and learns the entry port and the
degree of the node it is at; the two agents move in synchronous rounds and meet when they are
at the same node in the same round; the time is the number of rounds since the start of the
later agent, and the memory is the number of bits per agent.  The algorithm is deterministic;
there are no coins and no communication. -/
noncomputable def model_labelled : Model where
  assumptions := Claims.rendezvous.assumptions_labelled
  World := Σ (N : ℕ), FLInstance N
  Algo := Σ (m : ℕ), Program ℕ m
  goal alg w := syncGoal (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay
  Solves alg w := syncGoal (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay
  team _ := 2
  size w := w.1
  edges w := w.2.G.edgeCount
  degree w := w.2.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay

/-- **The model of the variant "Labelled agents in trees"** of the survey's problem
`rendezvous**.

As `model_labelled`, but the graph is a **tree**; the agents know that the graph is a tree but
not its size ([Dessmark2006Deterministic] Theorem 2.2). -/
noncomputable def model_labelled_trees : Model where
  assumptions := Claims.rendezvous.assumptions_labelled_trees
  World := Σ (N : ℕ), { i : FLInstance N // IsTree i.G }
  Algo := Σ (m : ℕ), Program ℕ m
  goal alg w := syncGoal (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay
  Solves alg w := syncGoal (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay
  team _ := 2
  size w := w.1
  edges w := w.2.1.G.edgeCount
  degree w := w.2.1.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay

/-- **The model of the variant "Labelled agents in rings, simultaneous start"** of the survey's
problem `rendezvous`.

As `model_labelled`, but the graph is a **ring** and the two agents start in the same round
(`τ = 0`), as in [Dessmark2006Deterministic] §3.1.  The agents know that the graph is a ring
but not its size. -/
noncomputable def model_labelled_rings_simultaneous : Model where
  assumptions := Claims.rendezvous.assumptions_labelled_rings_simultaneous
  World := Σ (N : ℕ), { i : FLInstance N // IsRing i.G ∧ i.delay = 0 }
  Algo := Σ (m : ℕ), Program ℕ m
  goal alg w := syncGoal (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay
  Solves alg w := syncGoal (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay
  team _ := 2
  size w := w.1
  edges w := w.2.1.G.edgeCount
  degree w := w.2.1.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.2.1.G (fun i => w.2.1.label i) w.2.1.start w.2.1.delay

/-- **The model of the variant "Labelled agents, graphs with infinite degrees"** of the survey's
problem `rendezvous`.

As in [Pattanayak2024Treasure] §1.2: the graph is an arbitrary connected graph whose nodes
have finite or countably infinite degree; at a node of finite degree `d` the ports are numbered
`1, …, d`, at a node of infinite degree they are numbered by all the positive integers; the
agents are woken up in possibly different rounds by an adversary, and the time of the algorithm
is the worst case number of rounds since the wake-up of the earlier agent.  The memory is
unbounded, as in every paper of the family. -/
noncomputable def model_infinite_degrees : Model where
  assumptions := Claims.rendezvous.assumptions_infinite_degrees
  World := CLInstance
  Algo := Σ (m : ℕ), Program ℕ m
  goal alg w := syncGoal (alg.2) w.G (fun i => w.label i) w.start w.delay
  Solves alg w := syncGoal (alg.2) w.G (fun i => w.label i) w.start w.delay
  team _ := 2
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.G (fun i => w.label i) w.start w.delay

/-- **The model of the variant "Anonymous agents: memory"** of the survey's problem
`rendezvous`.

The agents are identical: they run the same algorithm with the same initial memory, so the
algorithm has no label to read ([Fraigniaud2013Delays]; the survey's glossary: "anonymous: for
agents: without labels, with the same algorithm and the same initial memory").  The instances
are the finite connected port-labelled graphs with two distinct start nodes **of different
degrees** — the agents' initial *views* differ, which is the feasibility condition of
[Czyzowicz2012Forget] ("rendezvous is feasible exactly when the two starting nodes have
different views"); instances in which the views agree are excluded, because there rendezvous is
not always possible (see `no_anonymous_rendezvous_on_the_six_ring` below).  The delay is
arbitrary, and the memory is counted in bits per agent, as in [Fraigniaud2013Delays]. -/
noncomputable def model_anonymous : Model where
  assumptions := Claims.rendezvous.assumptions_anonymous
  World := Σ (N : ℕ), { i : FAInstance N // i.G.degree (i.start 0) ≠ i.G.degree (i.start 1) }
  Algo := Σ (m : ℕ), Program Unit m
  goal alg w := syncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  Solves alg w := syncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  team _ := 2
  size w := w.1
  edges w := w.2.1.G.edgeCount
  degree w := w.2.1.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay

/-- **The model of the variant "Anonymous agents in trees, simultaneous start"** of the survey's
problem `rendezvous`.

As `model_anonymous`, but the graph is a **tree** and the two agents start in the same round
(`τ = 0`); the memory bound of the survey, `O(log ν + log log n)`, depends on the number `ν` of
leaves of the tree ([Fraigniaud2013Delays] Theorem 4.1). -/
noncomputable def model_anonymous_trees_simultaneous : Model where
  assumptions := Claims.rendezvous.assumptions_anonymous_trees_simultaneous
  World := Σ (N : ℕ),
    { i : FAInstance N // IsTree i.G ∧ i.delay = 0 ∧ i.G.degree (i.start 0) ≠ i.G.degree (i.start 1) }
  Algo := Σ (m : ℕ), Program Unit m
  goal alg w := syncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  Solves alg w := syncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  team _ := 2
  size w := w.1
  edges w := w.2.1.G.edgeCount
  degree w := w.2.1.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := syncTime (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay

/-- **The model of the variant "Asynchronous labelled agents"** of the survey's problem
`rendezvous`.

The instances are as in `model_labelled`, but the adversary controls the **speeds** of the
agents: it chooses, at every unit of time, which agent takes a step
([DeMarco2006Asynchronous], [Czyzowicz2012Everywhere], [Dieudonne2015Polynomial]).  The agents
meet when they are at the same node at the same time, or when they traverse the same edge in
opposite directions (and so meet inside the edge).  The survey's asynchronous cost is the
total number of edge traversals; `time` below records the least number of rounds in which the
agents meet, which is a lower bound on it. -/
noncomputable def model_async : Model where
  assumptions := Claims.rendezvous.assumptions_async
  World := Σ (N : ℕ), FLInstance N
  Algo := Σ (m : ℕ), Program ℕ m
  goal alg w := asyncGoal (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay
  Solves alg w := asyncGoal (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay
  team _ := 2
  size w := w.1
  edges w := w.2.G.edgeCount
  degree w := w.2.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := asyncTime (alg.2) w.2.G (fun i => w.2.label i) w.2.start w.2.delay

/-- **The model of the variant "Asynchronous anonymous agents"** of the survey's problem
`rendezvous`.

As `model_anonymous`, but the adversary controls the speeds of the two identical agents
([Guilbault2011Asynchronous]): rendezvous is feasible exactly when the views of the two
starting nodes differ, or when the two nodes are joined by a path whose port sequence is a
palindrome. -/
noncomputable def model_async_anonymous : Model where
  assumptions := Claims.rendezvous.assumptions_async_anonymous
  World := Σ (N : ℕ), { i : FAInstance N // i.G.degree (i.start 0) ≠ i.G.degree (i.start 1) }
  Algo := Σ (m : ℕ), Program Unit m
  goal alg w := asyncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  Solves alg w := asyncGoal (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay
  team _ := 2
  size w := w.1
  edges w := w.2.1.G.edgeCount
  degree w := w.2.1.G.maxDegree
  agents _ := 2
  colours _ := 0
  bits alg _ := alg.1
  time alg w := asyncTime (alg.2) w.2.1.G (fun _ => ()) w.2.1.start w.2.1.delay

/-! ## Symmetric instances

An instance is **symmetric** when the port-labelled graph carries an involution `σ` of its nodes
which preserves the port structure and has no fixed node.  Two agents that start at `v` and
`σ v` and behave in the same way are then mirror images of each other, and never meet: this is
the mechanism behind the impossibility of the survey's primer ("Identical agents in symmetric
positions") and behind the counting argument for the length of the label. -/

/-- A **symmetric** port-labelled graph: an involution `σ` of the nodes which preserves the
port structure and has no fixed node. -/
structure SymPort {V : Type} (G : PortGraph V) where
  /-- the involution -/
  σ : V → V
  /-- it is an involution -/
  invol : ∀ v, σ (σ v) = v
  /-- it has no fixed node -/
  noFix : ∀ v, σ v ≠ v
  /-- it preserves the degrees -/
  degree_pres : ∀ v, G.degree (σ v) = G.degree v
  /-- it preserves the ports -/
  port_pres : ∀ v i, G.neighbour (σ v) i = σ (G.neighbour v i)

/-- The entry port of an agent on a `d`-regular graph: `none` before its first step, and
afterwards the port by which it entered. -/
def entryAt (d : ℕ) (i : Fin (d + 1)) : Option ℕ := if i.val = 0 then none else some i.val

/-- The entry port is `none`, or a port which exists at a node of degree `d`. -/
def EntryOk (d : ℕ) (e : Option ℕ) : Prop := e = none ∨ ∃ p, e = some p ∧ 1 ≤ p ∧ p ≤ d

/-- The index of the view with the given entry port. -/
def entryIndex (d : ℕ) : Option ℕ → Fin (d + 1)
  | none => ⟨0, by omega⟩
  | some p => ⟨min p d, by omega⟩

/-- Round-trip for the entry port of a node of degree `d`. If `e` satisfies `EntryOk d e` (so `e` is `none`, or `some p` with `1 ≤ p ≤ d`), then indexing the view by `entryIndex d e` and reading back its entry port with `entryAt` recovers `e`. The hypothesis is needed because `entryIndex` truncates a port with `min p d`. -/
lemma entryAt_entryIndex (d : ℕ) (e : Option ℕ) (he : EntryOk d e) :
    entryAt d (entryIndex d e) = e := by
  rcases he with rfl | ⟨p, rfl, hp, hpd⟩
  · simp [entryIndex, entryAt]
  · have hpd' : p ≤ d := hpd
    have hp0 : p ≠ 0 := by omega
    simp [entryIndex, entryAt, hpd', hp0]

/-- The index of an effective port: `none` (the agent stays) is `0`, and the port `p` is `p`. -/
def portIdx (d : ℕ) : Option ℕ → Fin (d + 1)
  | none => ⟨0, by omega⟩
  | some p => ⟨min p d, by omega⟩

/-- The index of an effective port is injective on valid ports. Both `x` and `y` are `none` or `some p` with `1 ≤ p ≤ d` (the bounds in `hx` and `hy`), so equality of `portIdx d x` and `portIdx d y` implies `x = y`. The bounds rule out the truncation `min p d` used by `portIdx`. -/
lemma portIdx_inj {d : ℕ} {x y : Option ℕ}
    (hx : x = none ∨ ∃ p, 1 ≤ p ∧ p ≤ d ∧ x = some p)
    (hy : y = none ∨ ∃ p, 1 ≤ p ∧ p ≤ d ∧ y = some p)
    (h : portIdx d x = portIdx d y) : x = y := by
  rcases hx with rfl | ⟨p, hp, hpd, rfl⟩
  · rcases hy with rfl | ⟨q, hq, hqd, rfl⟩
    · rfl
    · have h1 : (portIdx d none).val = 0 := rfl
      have h2 : (portIdx d (some q)).val = min q d := rfl
      have hz := congrArg Fin.val h
      have hz' : (0 : ℕ) = min q d := by simpa [h1, h2] using hz
      rw [Nat.min_eq_left hqd] at hz'
      omega
  · rcases hy with rfl | ⟨q, hq, hqd, rfl⟩
    · have h1 : (portIdx d none).val = 0 := rfl
      have h2 : (portIdx d (some p)).val = min p d := rfl
      have hz := congrArg Fin.val h
      have hz' : min p d = (0 : ℕ) := by simpa [h1, h2] using hz
      rw [Nat.min_eq_left hpd] at hz'
      omega
    · have h1 : (portIdx d (some p)).val = min p d := rfl
      have h2 : (portIdx d (some q)).val = min q d := rfl
      have hz := congrArg Fin.val h
      have hz' : min p d = min q d := by simpa [h1, h2] using hz
      rw [Nat.min_eq_left hpd, Nat.min_eq_left hqd] at hz'
      exact congrArg some hz' 

/-- The **class** of an input of a memoryless program on a `d`-regular graph: the effective
port the agent takes at each of the `d + 1` views it can have.  Two inputs of the same class
make the agents behave in the same way at every view they can see. -/
def classOf {ι : Type} (P : Program ι 0) (d : ℕ) (a : ι) : Fin (d + 1) → Fin (d + 1) :=
  fun i => portIdx d (effPort ⟨some d, entryAt d i⟩ (P.step a 0 ⟨some d, entryAt d i⟩).2)

/-- At a view whose degree is `some d`, the effective port of the named move `mv` is either `none` (the agent stays, or the named port is not `1, …, d`) or `some p` for a port `p` with `1 ≤ p ≤ d`. -/
lemma effPort_range {d : ℕ} (view : View) (mv : Option ℕ) (hd : view.degree = some d) :
    effPort view mv = none ∨ ∃ p, 1 ≤ p ∧ p ≤ d ∧ effPort view mv = some p := by
  cases mv with
  | none => exact Or.inl (by simp [effPort])
  | some p =>
    by_cases h : 1 ≤ p ∧ p ≤ d
    · exact Or.inr ⟨p, h.1, h.2, by simp [effPort, hd, h]⟩
    · exact Or.inl (by simp [effPort, hd, h])

/-- Two valid ports are determined by their values under `Option.getD 0`. Both `x` and `y` are `none` or `some p` with `1 ≤ p` (the bounds in `hx` and `hy`), so `x.getD 0 = y.getD 0` implies `x = y`: `none` defaults to `0`, below every valid port. -/
lemma effPort_inj {d : ℕ} {x y : Option ℕ}
    (hx : x = none ∨ ∃ p, 1 ≤ p ∧ p ≤ d ∧ x = some p)
    (hy : y = none ∨ ∃ p, 1 ≤ p ∧ p ≤ d ∧ y = some p)
    (h : x.getD 0 = y.getD 0) : x = y := by
  rcases hx with rfl | ⟨p, hp, _, rfl⟩
  · rcases hy with rfl | ⟨q, hq, _, rfl⟩
    · rfl
    · simp at h; omega
  · rcases hy with rfl | ⟨q, hq, _, rfl⟩
    · simp at h; omega
    · simp at h; subst h; rfl

/-- Memoryless agents with the same class take the same effective port at every admissible entry port. For a program `P` with memory `0`, inputs `a₁` and `a₂` with `classOf P d a₁ = classOf P d a₂`, and an entry port `e` satisfying `EntryOk d e`, the effective ports at the view `⟨some d, e⟩` (stepping from memory `0`) agree. -/
lemma effPort_of_class_eq {ι : Type} {d : ℕ} (P : Program ι 0) (a₁ a₂ : ι)
    (hcls : classOf P d a₁ = classOf P d a₂) (e : Option ℕ) (he : EntryOk d e) :
    effPort ⟨some d, e⟩ (P.step a₁ 0 ⟨some d, e⟩).2
      = effPort ⟨some d, e⟩ (P.step a₂ 0 ⟨some d, e⟩).2 := by
  have hidx : entryAt d (entryIndex d e) = e := entryAt_entryIndex d e he
  have hfun := congrArg (fun f : Fin (d + 1) → Fin (d + 1) => f (entryIndex d e)) hcls
  simp only [classOf] at hfun
  rw [hidx] at hfun
  exact portIdx_inj (effPort_range _ _ rfl) (effPort_range _ _ rfl) hfun

/-- A memoryless agent has no memory to vary: in an `AState` with `m = 0`, the memory lies in `Fin (2 ^ 0) = Fin 1`, so it is necessarily `0`. -/
lemma AState.mem_eq_zero {ι V : Type} (s : AState ι V 0) : s.mem = 0 := by
  apply Fin.ext
  have hlt : s.mem.val < 2 ^ 0 := s.mem.isLt
  simp at hlt
  omega

/-- An option that is not `none` is `some a` for some value `a`. -/
lemma Option_ne_none_exists {α : Type} {x : Option α} (h : x ≠ none) : ∃ a, x = some a := by
  cases x with
  | none => exact False.elim (h rfl)
  | some a => exact ⟨a, rfl⟩

/-- If the effective port of a named port `p` at a view of degree `d` (with entry port `none`) is `some q`, then the named port is valid and is the effective one: `p = q` and `1 ≤ p ≤ d`. -/
lemma effPort_some_inj {d : ℕ} {p q : ℕ}
    (h : effPort ⟨some d, none⟩ (some p) = some q) : p = q ∧ 1 ≤ p ∧ p ≤ d := by
  have h' : (if 1 ≤ p ∧ p ≤ d then some p else none) = some q := by simpa [effPort] using h
  by_cases hc : 1 ≤ p ∧ p ≤ d
  · have hpeq : p = q := by simpa [hc] using h'
    exact ⟨hpeq, hc.1, hc.2⟩
  · simp [hc] at h'

/-! ### The step of an agent -/

/-- If the program's step from `s.mem` at the view `⟨G.degree s.node, s.entry⟩` names no port (`none`), then one step leaves the agent at `s.node` with entry port `s.entry`. The new memory is not constrained by the conclusion. -/
lemma stepState_of_none {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) (h : (P.step a s.mem ⟨G.degree s.node, s.entry⟩).2 = none) :
    (P.stepState G a s).node = s.node ∧ (P.stepState G a s).entry = s.entry := by
  simp [Program.stepState, h]

/-- If the program's step names port `p` and `p` exists at `s.node` (`G.hasPort s.node p = true`), then one step moves the agent to `G.neighbour s.node (p - 1)` and records entry port `some p`. -/
lemma stepState_of_some {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) (p : ℕ) (h : (P.step a s.mem ⟨G.degree s.node, s.entry⟩).2 = some p)
    (hp : G.hasPort s.node p = true) :
    (P.stepState G a s).node = G.neighbour s.node (p - 1) ∧ (P.stepState G a s).entry = some p := by
  simp [Program.stepState, h, hp]

/-- If the program's step names port `p` but `p` does not exist at `s.node` (`G.hasPort s.node p = false`), then one step leaves the agent at `s.node` with entry port `s.entry`. The new memory is not constrained by the conclusion. -/
lemma stepState_of_invalid {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) (p : ℕ) (h : (P.step a s.mem ⟨G.degree s.node, s.entry⟩).2 = some p)
    (hp : G.hasPort s.node p = false) :
    (P.stepState G a s).node = s.node ∧ (P.stepState G a s).entry = s.entry := by
  simp [Program.stepState, h, hp]

/-- If the effective port of an agent at a node of degree `d` is `none`, the agent stays. -/
lemma stepState_stays {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) (d : ℕ) (hd : G.degree s.node = some d)
    (h : effPort ⟨G.degree s.node, s.entry⟩ (P.step a s.mem ⟨G.degree s.node, s.entry⟩).2 = none) :
    (P.stepState G a s).node = s.node ∧ (P.stepState G a s).entry = s.entry := by
  have h' : effPort ⟨some d, s.entry⟩ (P.step a s.mem ⟨some d, s.entry⟩).2 = none := by
    rw [hd] at h; exact h
  by_cases hm : (P.step a s.mem ⟨some d, s.entry⟩).2 = none
  · refine stepState_of_none P G a s ?_
    rw [hd]; exact hm
  · obtain ⟨p, hp⟩ := Option_ne_none_exists hm
    have hnp : ¬ (1 ≤ p ∧ p ≤ d) := by
      intro hcon
      rw [hp] at h'
      simp [effPort, hcon] at h'
    have hport : G.hasPort s.node p = false := by simp [PortGraph.hasPort, hd, hnp]
    refine stepState_of_invalid P G a s p ?_ hport
    rw [hd]; exact hp

/-- If the effective port of an agent at a node of degree `d` is `some p`, the agent takes the
port `p`. -/
lemma stepState_moves {ι V : Type} {m : ℕ} (P : Program ι m) (G : PortGraph V) (a : ι)
    (s : AState ι V m) (d : ℕ) (p : ℕ) (hd : G.degree s.node = some d)
    (h : effPort ⟨G.degree s.node, s.entry⟩ (P.step a s.mem ⟨G.degree s.node, s.entry⟩).2 = some p) :
    (P.stepState G a s).node = G.neighbour s.node (p - 1) ∧ (P.stepState G a s).entry = some p := by
  have h' : effPort ⟨some d, s.entry⟩ (P.step a s.mem ⟨some d, s.entry⟩).2 = some p := by
    rw [hd] at h; exact h
  have hp : 1 ≤ p ∧ p ≤ d := by
    rcases effPort_range ⟨some d, s.entry⟩ _ rfl with hn | ⟨q, hq, hqd, hqp⟩
    · rw [hn] at h'; simp at h'
    · have hqp' : some p = some q := h'.symm.trans hqp
      have hqeq : p = q := Option.some.inj hqp'
      subst hqeq
      exact ⟨hq, hqd⟩
  have hm : (P.step a s.mem ⟨some d, s.entry⟩).2 = some p := by
    by_cases hnone : (P.step a s.mem ⟨some d, s.entry⟩).2 = none
    · rw [hnone] at h'; simp [effPort] at h'
    · obtain ⟨r, hr⟩ := Option_ne_none_exists hnone
      have hr' : r = p := by
        have h'' : effPort ⟨some d, s.entry⟩ (some r) = some p := by
          rw [hr] at h'; exact h'
        obtain ⟨hpeq, _, _⟩ := effPort_some_inj h''
        exact hpeq
      rw [hr, hr']
  have hport : G.hasPort s.node p = true := by
    simp [PortGraph.hasPort, hd, hp.1, hp.2]
  refine stepState_of_some P G a s p ?_ hport
  rw [hd]; exact hm

/-! ### The symmetry lemma -/

/-- **The symmetry lemma.**  On a `d`-regular symmetric instance, two memoryless agents of the
same class are mirror images of each other: the second one is always at the mirror image of the
node of the first one, and has the same entry port. -/
lemma symmetric_mirror {V : Type} {ι : Type} (G : PortGraph V) (S : SymPort G) (P : Program ι 0)
    (d : ℕ) (hreg : ∀ v, G.degree v = some d) (a₁ a₂ : ι)
    (hcls : classOf P d a₁ = classOf P d a₂) (v : V) :
    ∀ t, (P.run G a₂ (S.σ v) t).node = S.σ (P.run G a₁ v t).node ∧
      (P.run G a₂ (S.σ v) t).entry = (P.run G a₁ v t).entry ∧
      EntryOk d (P.run G a₁ v t).entry := by
  intro t
  induction t generalizing v with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [Program.run]
      · simp [Program.run]
      · simp [EntryOk, Program.run]
  | succ t ih =>
      obtain ⟨hn, he, hok⟩ := ih v
      have hdeg₁ : G.degree (P.run G a₁ v t).node = some d := hreg _
      have hdeg₂ : G.degree (P.run G a₂ (S.σ v) t).node = some d := hreg _
      have hview₁ : (⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩ : View)
          = ⟨some d, (P.run G a₁ v t).entry⟩ := by rw [hdeg₁]
      have hview₂ : (⟨G.degree (P.run G a₂ (S.σ v) t).node, (P.run G a₂ (S.σ v) t).entry⟩ : View)
          = ⟨some d, (P.run G a₁ v t).entry⟩ := by rw [hdeg₂, he]
      have heff₀ : effPort ⟨some d, (P.run G a₁ v t).entry⟩
          (P.step a₁ 0 ⟨some d, (P.run G a₁ v t).entry⟩).2
          = effPort ⟨some d, (P.run G a₁ v t).entry⟩
          (P.step a₂ 0 ⟨some d, (P.run G a₁ v t).entry⟩).2 :=
        effPort_of_class_eq P a₁ a₂ hcls _ hok
      have hmem₁ : (P.run G a₁ v t).mem = 0 := AState.mem_eq_zero _
      have hmem₂ : (P.run G a₂ (S.σ v) t).mem = 0 := AState.mem_eq_zero _
      have heff : effPort ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩
          (P.step a₁ (P.run G a₁ v t).mem ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩).2
          = effPort ⟨G.degree (P.run G a₂ (S.σ v) t).node, (P.run G a₂ (S.σ v) t).entry⟩
          (P.step a₂ (P.run G a₂ (S.σ v) t).mem
            ⟨G.degree (P.run G a₂ (S.σ v) t).node, (P.run G a₂ (S.σ v) t).entry⟩).2 := by
        rw [hmem₁, hmem₂, hview₁, hview₂]; exact heff₀
      by_cases hnone : effPort ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩
          (P.step a₁ (P.run G a₁ v t).mem
            ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩).2 = none
      · have hstay₁ := stepState_stays P G a₁ (P.run G a₁ v t) d hdeg₁ hnone
        have hstay₂ := stepState_stays P G a₂ (P.run G a₂ (S.σ v) t) d hdeg₂
          (by rw [← heff]; exact hnone)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Program.run]
          rw [hstay₁.1, hstay₂.1]
          simp only [hn]
        · simp only [Program.run]
          rw [hstay₁.2, hstay₂.2]
          simp only [he]
        · simp only [Program.run]
          rw [hstay₁.2]
          exact hok
      · rcases effPort_range ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩
            (P.step a₁ (P.run G a₁ v t).mem
              ⟨G.degree (P.run G a₁ v t).node, (P.run G a₁ v t).entry⟩).2 hdeg₁ with
          hn | ⟨p, hp1, hp2, heqp⟩
        · exact False.elim (hnone hn)
        · have hmove₁ := stepState_moves P G a₁ (P.run G a₁ v t) d p hdeg₁ heqp
          have hmove₂ := stepState_moves P G a₂ (P.run G a₂ (S.σ v) t) d p hdeg₂
            (by rw [← heff]; exact heqp)
          refine ⟨?_, ?_, ?_⟩
          · simp only [Program.run]
            rw [hmove₁.1, hmove₂.1]
            simp only [hn]
            rw [S.port_pres]
          · simp only [Program.run]
            rw [hmove₁.2, hmove₂.2]
          · simp only [Program.run]
            rw [hmove₁.2]
            exact Or.inr ⟨p, rfl, hp1, hp2⟩

/-- **Two memoryless agents of the same class never meet on a symmetric instance.** -/
lemma symmetric_never_meet {V : Type} {ι : Type} (G : PortGraph V) (S : SymPort G)
    (P : Program ι 0) (d : ℕ) (hreg : ∀ v, G.degree v = some d) (a₁ a₂ : ι)
    (hcls : classOf P d a₁ = classOf P d a₂) (v : V) (t : ℕ) :
    (P.run G a₁ v t).node ≠ (P.run G a₂ (S.σ v) t).node := by
  obtain ⟨hn, _, _⟩ := symmetric_mirror G S P d hreg a₁ a₂ hcls v t
  intro hcon
  exact S.noFix _ (hcon.trans hn).symm

/-! ## The pigeonhole -/

/-- Pigeonhole principle for finite types. If `f : α → β` with `[Fintype α] [Fintype β]` and `Fintype.card β < Fintype.card α`, then two distinct elements `a ≠ b` of `α` have the same image: `f a = f b`. -/
lemma exists_pair_eq_of_card_lt {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (h : Fintype.card β < Fintype.card α) : ∃ a b : α, a ≠ b ∧ f a = f b := by
  by_contra hcon
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases h : a = b
    · exact h
    · exact False.elim (hcon ⟨a, b, h, hab⟩)
  have hle := Fintype.card_le_of_injective f hinj
  omega

/-- **Two labels of the same class.**  On a `d`-regular graph there are only `(d + 1)^(d + 1)`
classes, so among `K + 1` labels two have the same class. -/
lemma two_labels_same_class (P : Program ℕ 0) (d : ℕ) :
    ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ classOf P d ℓ₁ = classOf P d ℓ₂ := by
  have hcard : Fintype.card (Fin (d + 1) → Fin (d + 1)) = (d + 1) ^ (d + 1) := by
    simp [Fintype.card_fin]
  obtain ⟨i, j, hij, hclass⟩ := exists_pair_eq_of_card_lt
    (fun i : Fin ((d + 1) ^ (d + 1) + 1) => classOf P d i.val)
    (by rw [hcard]; simp [Fintype.card_fin])
  exact ⟨i.val, j.val, by omega, hclass⟩

/-! ## The two-node graph

The two-node graph is the smallest instance of the family: two nodes joined by one edge, whose
port is `1` at both ends.  It is the instance on which the survey's primer counts the length of
a label ("Two nodes and the length of a label"), and it is a tree. -/

/-- The other node of the two-node graph. -/
def fin2Other (v : Fin 2) : Fin 2 := ⟨1 - v.val, by omega⟩

/-- For every node `v : Fin 2`, `fin2Other v ≠ v`: the other node of the two-node graph is never the node itself. -/
lemma fin2Other_ne (v : Fin 2) : fin2Other v ≠ v := by
  intro h
  have hh := congrArg Fin.val h
  simp [fin2Other] at hh
  omega

/-- For every node `v : Fin 2`, applying `fin2Other` twice returns `v`: `fin2Other` is an involution on the two nodes. -/
lemma fin2Other_invol (v : Fin 2) : fin2Other (fin2Other v) = v := by
  apply Fin.ext
  simp [fin2Other]
  omega

/-- The neighbour of `v` in the two-node graph, through the port `i + 1`. -/
def twoNodeNeighbour (v : Fin 2) (i : ℕ) : Fin 2 := if i = 0 then fin2Other v else v

/-- **The two-node graph**: two nodes joined by one edge, whose port is `1` at both ends. -/
def twoNode : PortGraph (Fin 2) where
  degree _ := some 1
  neighbour := twoNodeNeighbour
  finInj v d h := by
    have hd : 1 = d := Option.some.inj h
    subst hd
    intro a b _
    exact Subsingleton.elim a b

/-- `Connected twoNode`: for every pair of nodes `u v : Fin 2` of the two-node graph, there is a `PWalk twoNode u v`, witnessed by the empty walk when `u = v` and by the single edge through port `1` otherwise. -/
lemma twoNodeConn : Connected twoNode := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact ⟨PWalk.refl _⟩
  · refine ⟨PWalk.step (i := 0) ?_ ?_ (PWalk.refl _)⟩
    · simp [twoNode, PortGraph.hasPort]
    · simp [twoNode, twoNodeNeighbour, fin2Other]
  · refine ⟨PWalk.step (i := 0) ?_ ?_ (PWalk.refl _)⟩
    · simp [twoNode, PortGraph.hasPort]
    · simp [twoNode, twoNodeNeighbour, fin2Other]
  · exact ⟨PWalk.refl _⟩

/-- The symmetry of the two-node graph: the exchange of the two nodes. -/
def twoNodeSym : SymPort twoNode where
  σ := fin2Other
  invol := fin2Other_invol
  noFix := fin2Other_ne
  degree_pres := by intro v; rfl
  port_pres := by
    intro v i
    by_cases hi : i = 0
    · have hinv : fin2Other (fin2Other v) = v := fin2Other_invol v
      simp [twoNode, twoNodeNeighbour, hi, hinv]
    · simp [twoNode, twoNodeNeighbour, hi]

/-- The two-node instance, with the two labels `ℓ₁` and `ℓ₂`. -/
def twoNodeInstance (ℓ₁ ℓ₂ : ℕ) (hne : ℓ₁ ≠ ℓ₂) : FLInstance 2 where
  G := twoNode
  conn := twoNodeConn
  finiteDeg := by intro v; simp [twoNode]
  start := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  start_ne := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  label := ![ℓ₁, ℓ₂]
  label_ne := hne
  delay := 0

/-- The two-node graph is a tree. -/
lemma twoNode_isTree : IsTree twoNode := by
  refine ⟨twoNodeConn, ?_⟩
  simp [PortGraph.edgeCount, twoNode]

/-- **A memoryless labelled algorithm never meets on the two-node graph.**  There are only four
classes of behaviour on the two-node graph, so two of the labels behave in the same way; those
two agents are mirror images of each other and never meet. -/
theorem memoryless_never_meets_two_node (alg : Σ m : ℕ, Program ℕ m) (hmem : alg.1 = 0) :
    ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ ∀ t,
      ((hmem ▸ alg.2).run twoNode ℓ₁ (⟨0, by omega⟩ : Fin 2) t).node
        ≠ ((hmem ▸ alg.2).run twoNode ℓ₂ (⟨1, by omega⟩ : Fin 2) t).node := by
  obtain ⟨P, hP⟩ : ∃ P : Program ℕ 0, P = hmem ▸ alg.2 := ⟨hmem ▸ alg.2, rfl⟩
  obtain ⟨ℓ₁, ℓ₂, hne, hcls⟩ := two_labels_same_class P 1
  refine ⟨ℓ₁, ℓ₂, hne, ?_⟩
  intro t
  rw [← hP]
  exact symmetric_never_meet twoNode twoNodeSym P 1 (by intro v; rfl) ℓ₁ ℓ₂ hcls _ t

/-! ## The six-node ring

The six-node ring, with the port `1` leading clockwise and the port `2` counterclockwise, is
the instance of the survey's primer ("Identical agents in symmetric positions"): two agents
three edges apart see exactly the same thing, and identical agents therefore never meet. -/

/-- The successor of a node of the six-node ring. -/
def ringSucc (v : Fin 6) : Fin 6 := ⟨if v.val = 5 then 0 else v.val + 1, by split <;> omega⟩

/-- The predecessor of a node of the six-node ring. -/
def ringPred (v : Fin 6) : Fin 6 := ⟨if v.val = 0 then 5 else v.val - 1, by split <;> omega⟩

/-- The rotation by three of the six-node ring. -/
def ringRot (v : Fin 6) : Fin 6 := ⟨if v.val < 3 then v.val + 3 else v.val - 3, by split <;> omega⟩

/-- The `k`-th successor of a node of the six-node ring. -/
def ringSuccN (v : Fin 6) : ℕ → Fin 6
  | 0 => v
  | k + 1 => ringSucc (ringSuccN v k)

/-- For every node `v : Fin 6` of the six-node ring, the successor `ringSucc v` differs from the predecessor `ringPred v`. -/
lemma ringSucc_ne_ringPred (v : Fin 6) : ringSucc v ≠ ringPred v := by
  fin_cases v <;> decide

/-- For every node `v : Fin 6`, applying the rotation by three `ringRot` twice returns `v`: `ringRot` is an involution. -/
lemma ringRot_invol (v : Fin 6) : ringRot (ringRot v) = v := by
  fin_cases v <;> decide

/-- For every node `v : Fin 6`, the rotation by three `ringRot v` differs from `v` itself; `ringRot` has no fixed point. -/
lemma ringRot_ne (v : Fin 6) : ringRot v ≠ v := by
  fin_cases v <;> decide

/-- For every node `v : Fin 6`, `ringRot` commutes with the successor: `ringRot (ringSucc v) = ringSucc (ringRot v)`. -/
lemma ringRot_succ (v : Fin 6) : ringRot (ringSucc v) = ringSucc (ringRot v) := by
  fin_cases v <;> decide

/-- For every node `v : Fin 6`, `ringRot` commutes with the predecessor: `ringRot (ringPred v) = ringPred (ringRot v)`. -/
lemma ringRot_pred (v : Fin 6) : ringRot (ringPred v) = ringPred (ringRot v) := by
  fin_cases v <;> decide

/-- The neighbour of `v` in the six-node ring: through the port `1` clockwise, through the port
`2` counterclockwise. -/
def sixRingNeighbour (v : Fin 6) (i : ℕ) : Fin 6 := if i = 0 then ringSucc v else ringPred v

/-- **The six-node ring**. -/
def sixRing : PortGraph (Fin 6) where
  degree _ := some 2
  neighbour := sixRingNeighbour
  finInj v d h := by
    have hd : 2 = d := Option.some.inj h
    subst hd
    intro a b hab
    have hne : sixRingNeighbour v 0 ≠ sixRingNeighbour v 1 := by
      fin_cases v <;> decide
    fin_cases a <;> fin_cases b
    · exact Fin.ext rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · exact Fin.ext rfl

/-- Transitivity of walks: given a walk `h₁ : PWalk G u v` and a walk `h₂ : PWalk G v w` in the same port graph `G`, there is a walk `PWalk G u w` obtained by concatenating them. -/
lemma PWalk.trans {V : Type} {G : PortGraph V} {u v w : V} (h₁ : PWalk G u v) (h₂ : PWalk G v w) :
    PWalk G u w := by
  induction h₂ generalizing u with
  | refl => exact h₁
  | step hp hn hw ih => exact PWalk.step hp hn (ih h₁)

/-- For every node `v : Fin 6`, there is a one-step walk in `sixRing` from `v` to its successor `ringSucc v`, using port `1`. -/
lemma sixRing_step_succ (v : Fin 6) : Nonempty (PWalk sixRing v (ringSucc v)) := by
  refine ⟨PWalk.step (i := 0) ?_ ?_ (PWalk.refl _)⟩
  · simp [sixRing, PortGraph.hasPort]
  · simp [sixRing, sixRingNeighbour, ringSucc]

/-- For every node `v : Fin 6`, there is a one-step walk in `sixRing` from `v` to its predecessor `ringPred v`, using port `2`. -/
lemma sixRing_step_pred (v : Fin 6) : Nonempty (PWalk sixRing v (ringPred v)) := by
  refine ⟨PWalk.step (i := 1) ?_ ?_ (PWalk.refl _)⟩
  · simp [sixRing, PortGraph.hasPort]
  · simp [sixRing, sixRingNeighbour, ringPred]

/-- For every node `v : Fin 6` and every `k : ℕ`, there is a walk in `sixRing` from `v` to the `k`-th successor `ringSuccN v k`, built by iterating the successor step `k` times. -/
lemma sixRing_walk (v : Fin 6) (k : ℕ) : Nonempty (PWalk sixRing v (ringSuccN v k)) := by
  induction k with
  | zero => exact ⟨PWalk.refl _⟩
  | succ k ih =>
      show Nonempty (PWalk sixRing v (ringSuccN v (k + 1)))
      rw [ringSuccN]
      obtain ⟨h₁⟩ := ih
      obtain ⟨h₂⟩ := sixRing_step_succ (ringSuccN v k)
      exact ⟨PWalk.trans h₁ h₂⟩

lemma sixRing_succN_cover (u v : Fin 6) : ∃ k : Fin 6, ringSuccN u k.val = v := by
  fin_cases u <;> fin_cases v <;> decide

lemma sixRingConn : Connected sixRing := by
  intro u v
  obtain ⟨k, hk⟩ := sixRing_succN_cover u v
  have hw := sixRing_walk u k.val
  rwa [hk] at hw

/-! ## The double ray

The double ray is the countable graph of the variant "Labelled agents, graphs with infinite
degrees": its nodes are the integers, and the numbering of the ports is the one of
[Pattanayak2024Treasure] §1.2 (the ports at a node are numbered `1, …, d`), chosen so that the
reflection `v ↦ 1 - v` preserves it. -/

def drNeighbour (v : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then (if v ≤ 0 then v + 1 else v - 1) else (if v ≤ 0 then v - 1 else v + 1)

/-- **The double ray**, a countable graph with two nodes of infinite degree at infinity. -/
def doubleRay : PortGraph ℤ where
  degree _ := some 2
  neighbour := drNeighbour
  finInj v d h := by
    have hd : 2 = d := Option.some.inj h
    subst hd
    intro a b hab
    have hne : drNeighbour v 0 ≠ drNeighbour v 1 := by
      intro hh
      simp [drNeighbour] at hh
      omega
    fin_cases a <;> fin_cases b
    · exact Fin.ext rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · exact Fin.ext rfl

/-- The symmetry of the six-node ring: the rotation by three. -/
def sixRingSym : SymPort sixRing where
  σ := ringRot
  invol := ringRot_invol
  noFix := ringRot_ne
  degree_pres := by intro v; rfl
  port_pres := by
    intro v i
    by_cases hi : i = 0
    · simp [sixRing, sixRingNeighbour, hi, ringRot_succ]
    · simp [sixRing, sixRingNeighbour, hi, ringRot_pred]

/-- The six-ring instance, with the two labels `ℓ₁` and `ℓ₂`; the agents start three edges
apart, as in the survey's primer. -/
def sixRingInstance (ℓ₁ ℓ₂ : ℕ) (hne : ℓ₁ ≠ ℓ₂) : FLInstance 6 where
  G := sixRing
  conn := sixRingConn
  finiteDeg := by intro v; simp [sixRing]
  start := ![⟨0, by omega⟩, ⟨3, by omega⟩]
  start_ne := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  label := ![ℓ₁, ℓ₂]
  label_ne := hne
  delay := 0

lemma sixRing_isRing : IsRing sixRing := by
  refine ⟨by omega, sixRingConn, ?_⟩
  intro v
  simp [sixRing]

/-- **A memoryless labelled algorithm never meets on the six-node ring.** -/
theorem memoryless_never_meets_six_ring (alg : Σ m : ℕ, Program ℕ m) (hmem : alg.1 = 0) :
    ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ ∀ t,
      ((hmem ▸ alg.2).run sixRing ℓ₁ (⟨0, by omega⟩ : Fin 6) t).node
        ≠ ((hmem ▸ alg.2).run sixRing ℓ₂ (⟨3, by omega⟩ : Fin 6) t).node := by
  obtain ⟨P, hP⟩ : ∃ P : Program ℕ 0, P = hmem ▸ alg.2 := ⟨hmem ▸ alg.2, rfl⟩
  obtain ⟨ℓ₁, ℓ₂, hne, hcls⟩ := two_labels_same_class P 2
  refine ⟨ℓ₁, ℓ₂, hne, ?_⟩
  intro t
  rw [← hP]
  exact symmetric_never_meet sixRing sixRingSym P 2 (by intro v; rfl) ℓ₁ ℓ₂ hcls _ t

/-! ## The symmetry and the connectivity of the double ray -/

/-- The symmetry of the double ray: the reflection `v ↦ 1 - v`. -/
def doubleRaySym : SymPort doubleRay where
  σ := fun v => 1 - v
  invol := by
    intro v
    apply congrArg (fun x : ℤ => x)
    ring
  noFix := by
    intro v h
    have hh := congrArg (fun x : ℤ => x) h
    omega
  degree_pres := by intro v; rfl
  port_pres := by
    intro v i
    by_cases hi : i = 0
    · by_cases hv : v ≤ 0
      · have h1 : 0 < 1 - v := by omega
        have h2 : ¬ (1 ≤ v) := by omega
        have h3 : (1 - v) - 1 = 1 - (v + 1) := by ring
        simp [doubleRay, drNeighbour, hi, hv, h1, h2, h3]
      · have h1 : 1 - v ≤ 0 := by omega
        have h2 : 1 ≤ v := by omega
        have h3 : (1 - v) + 1 = 1 - (v - 1) := by ring
        simp [doubleRay, drNeighbour, hi, hv, h1, h2, h3]
    · by_cases hv : v ≤ 0
      · have h1 : 0 < 1 - v := by omega
        have h2 : ¬ (1 ≤ v) := by omega
        have h3 : (1 - v) + 1 = 1 - (v - 1) := by ring
        simp [doubleRay, drNeighbour, hi, hv, h1, h2, h3]
      · have h1 : 1 - v ≤ 0 := by omega
        have h2 : 1 ≤ v := by omega
        have h3 : (1 - v) - 1 = 1 - (v + 1) := by ring
        simp [doubleRay, drNeighbour, hi, hv, h1, h2, h3]

lemma dr_step_right (w : ℤ) : Nonempty (PWalk doubleRay w (w + 1)) := by
  by_cases h : w ≤ 0
  · refine ⟨PWalk.step (i := 0) ?_ ?_ (PWalk.refl _)⟩
    · simp [doubleRay, PortGraph.hasPort]
    · simp [doubleRay, drNeighbour, h]
  · refine ⟨PWalk.step (i := 1) ?_ ?_ (PWalk.refl _)⟩
    · simp [doubleRay, PortGraph.hasPort]
    · simp [doubleRay, drNeighbour, h]

lemma dr_step_left (w : ℤ) : Nonempty (PWalk doubleRay w (w - 1)) := by
  by_cases h : w ≤ 0
  · refine ⟨PWalk.step (i := 1) ?_ ?_ (PWalk.refl _)⟩
    · simp [doubleRay, PortGraph.hasPort]
    · simp [doubleRay, drNeighbour, h]
  · refine ⟨PWalk.step (i := 0) ?_ ?_ (PWalk.refl _)⟩
    · simp [doubleRay, PortGraph.hasPort]
    · simp [doubleRay, drNeighbour, h]

lemma dr_walk_right : ∀ (v : ℤ) (k : ℕ), Nonempty (PWalk doubleRay v (v + (k : ℤ))) := by
  intro v k
  induction k with
  | zero =>
      simpa using (show Nonempty (PWalk doubleRay v v) from ⟨PWalk.refl v⟩)
  | succ k ih =>
      obtain ⟨h₁⟩ := ih
      obtain ⟨h₂⟩ := dr_step_right (v + (k : ℤ))
      have hstep : PWalk doubleRay v ((v + (k : ℤ)) + 1) := PWalk.trans h₁ h₂
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have heq : v + ((k : ℤ) + 1) = (v + (k : ℤ)) + 1 := by ring
      rw [heq]
      exact ⟨hstep⟩

lemma dr_walk_left : ∀ (v : ℤ) (k : ℕ), Nonempty (PWalk doubleRay v (v - (k : ℤ))) := by
  intro v k
  induction k with
  | zero =>
      simpa using (show Nonempty (PWalk doubleRay v v) from ⟨PWalk.refl v⟩)
  | succ k ih =>
      obtain ⟨h₁⟩ := ih
      obtain ⟨h₂⟩ := dr_step_left (v - (k : ℤ))
      have hstep : PWalk doubleRay v ((v - (k : ℤ)) - 1) := PWalk.trans h₁ h₂
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have heq : v - ((k : ℤ) + 1) = (v - (k : ℤ)) - 1 := by ring
      rw [heq]
      exact ⟨hstep⟩

lemma doubleRayConn : Connected doubleRay := by
  intro u v
  by_cases h : u ≤ v
  · have hnonneg : 0 ≤ v - u := by omega
    have hcast : ((v - u).natAbs : ℤ) = v - u := by
      rw [Int.natAbs_of_nonneg hnonneg]
    obtain ⟨h₁⟩ := dr_walk_right u (v - u).natAbs
    have h2 : u + ((v - u).natAbs : ℤ) = v := by rw [hcast, add_sub_cancel]
    rw [← h2]
    exact ⟨h₁⟩
  · have hnonneg : 0 ≤ u - v := by omega
    have hcast : ((u - v).natAbs : ℤ) = u - v := by
      rw [Int.natAbs_of_nonneg hnonneg]
    obtain ⟨h₁⟩ := dr_walk_left u (u - v).natAbs
    have h2 : u - ((u - v).natAbs : ℤ) = v := by rw [hcast, sub_sub_cancel]
    rw [← h2]
    exact ⟨h₁⟩

/-- The double-ray instance, with the two labels `ℓ₁` and `ℓ₂`. -/
def doubleRayInstance (ℓ₁ ℓ₂ : ℕ) (hne : ℓ₁ ≠ ℓ₂) : CLInstance where
  G := doubleRay
  conn := doubleRayConn
  start := ![0, 1]
  start_ne := by decide
  label := ![ℓ₁, ℓ₂]
  label_ne := hne
  delay := 0

/-- **A memoryless labelled algorithm never meets on the double ray.** -/
theorem memoryless_never_meets_double_ray (alg : Σ m : ℕ, Program ℕ m) (hmem : alg.1 = 0) :
    ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ ∀ t,
      ((hmem ▸ alg.2).run doubleRay ℓ₁ (0 : ℤ) t).node
        ≠ ((hmem ▸ alg.2).run doubleRay ℓ₂ (1 : ℤ) t).node := by
  obtain ⟨P, hP⟩ : ∃ P : Program ℕ 0, P = hmem ▸ alg.2 := ⟨hmem ▸ alg.2, rfl⟩
  obtain ⟨ℓ₁, ℓ₂, hne, hcls⟩ := two_labels_same_class P 2
  refine ⟨ℓ₁, ℓ₂, hne, ?_⟩
  intro t
  rw [← hP]
  exact symmetric_never_meet doubleRay doubleRaySym P 2 (by intro v; rfl) ℓ₁ ℓ₂ hcls _ t

end MobilityMatters.Survey.Rendezvous
