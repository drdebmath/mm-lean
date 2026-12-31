module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Papers.BlackHoleSyncModel
public import MobilityMatters.Papers.BlackHoleRingTwoAgents
public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# The synchronous dynamic black-hole engine (`black-hole-search`, dynamics `1-interval`)

A sibling assembler of `Assemble/BlackHole.lean` (which is not edited) for the variants
`dynamic-ring` ([DiLuna2025DynamicBHS]) and `dynamic-whiteboards` ([Kaur2026Dynamic]): a
synchronous team of agents searches for a black hole in a graph from which an adversary removes
at most `μ` edges in every round, while keeping every snapshot connected.  Task #340, Step-1
contract of 4 Dec 2026 (D1-D7, S1-S6) as approved by the coordinator ruling of 6 Dec 2026.

## Semantics (D1-D7)

* **D1 time.**  Synchronous rounds; every agent that is neither dead nor terminated acts in every
  round ("The agents operate in synchronous rounds, and they are all activated in each round",
  [DiLuna2025DynamicBHS] §2.1 p.4).  A move takes one round.  The time measure is the number of
  rounds.
* **D2 dynamics.**  An instance is a **footprint** port graph `G` with a home base `h`.  The
  adversary is a schedule `miss : ℕ → V → Fin D → Bool` (`miss t x p`: the port `p` of `x` is
  missing in round `t`).  It is `Admissible μ G miss` when only valid ports are missing, the two
  ends of an edge are missing together, at most `2 μ` port ends (that is, at most `μ` edges) are
  missing per round, and every snapshot `snap G (miss t)` is **connected**, black hole included
  (1-interval connectivity, [DiLuna2025DynamicBHS] §2.1 p.4: "a temporal graph G is 1-interval
  connected (or always connected) if ∀Gi ∈ G, Gi is connected").  **Adversary (ruling Q3):** the
  protocols are deterministic, so a schedule fixed in advance, quantified over every admissible
  schedule, is the adaptive adversary: the adversary may compute the whole run before choosing.
* **D3 sensing** (`Sensing`).  `seeing`: the view shows the ports present in this round (the set
  `E_r(v)`, [DiLuna2025DynamicBHS] §2.1 p.4: "an agent on node v at round r takes a local
  snapshot of v that contains the set Er(v) of edges incident on v at this round").  `blind`: the
  view does not show them (`avail` is constantly `true`); an agent learns that an edge is missing
  only when its move fails ([Kaur2026Dynamic] pp. 4-5).  In both modes a `go p` over a missing
  edge leaves the agent where it is, with its entry port unchanged, and sets the flag `failed`
  read in the next round.
* **D4 topology** (`Topology`).  `ring`: the oriented `n`-cycle, `n ≥ 3`, port `0` leading
  clockwise at every node (`oring`; [DiLuna2025DynamicBHS] §2.1 p.4: "each node vi has two
  ports, consistently labelled left and right").  `arbitrary`: any port graph without loops whose
  footprint is connected (not the static engine's 2-connected class: the black hole may be a cut
  vertex).
* **D5 knowledge** (`Knowledge`).  `size`: an algorithm is a protocol for every size `n` and port
  bound `D` ([DiLuna2025DynamicBHS]: `n` must be known).  `none`: a protocol for every port bound
  `D`, without `n` ([Kaur2026Dynamic]).  **E4 (ruling Q2):** the protocol still receives the port
  bound `D`; lower bounds then hold against agents that know `D`, which is stronger, and upper
  bounds use a knowledge the source does not grant only through `D` (recorded in MODEL_NOTES).
  The team `k` is constant per algorithm (E9); identifiers via `init i` (E3).  States and boards
  are unbounded `ℕ`; the `O(log n)` memory and board size of the sources are text only (E2,
  `bits = 0`).
* **D6 communication** (`Marking`).  Co-located active agents read each other's states
  (`mates`, as `BlackHoleSyncModel.sview`; terminated mates are invisible, E8).
  `whiteboards`: an unbounded `ℕ` board per node, last writer (in identifier order) wins, as in
  `BlackHoleSyncModel.round`.  `tokens` (**pebbles**, ruling Q1): [DiLuna2025DynamicBHS] §2.1
  p.5: "Pebble: each agent is endowed with a single pebble that can be placed on or taken from a
  node.  On each node, the concurrent actions of placing or taking pebbles are done in fair mutual
  exclusion."  So the board of a node is the **number of pebbles** lying there (initially `0`),
  each agent holds a number of pebbles (initially the per-agent budget `DynAxes.budget`, `1` in
  the source), a `drop` needs a held pebble and a `pick` needs a pebble on the node
  (`pebStep`); the operations at a node are applied one agent at a time in identifier order
  (`pebFold`).  **Departure** (coordinator ruling of 6 Dec 2026): the fixed identifier order of
  the pebble and whiteboard operations is not the sources' "fair mutual exclusion", whose order
  the adversary may choose; it favours upper bounds, and lower-bound rows must not rely on it.  The agent sees the count of its node and its own held count.
* **D7 goal: weak termination.**  `WSolved`: some agent has terminated with an output that leads
  from its node to the black hole; survivors that never terminate are allowed
  ([DiLuna2025DynamicBHS] Def. 1 p.5: "A solves the Bhs if at least one agent survives and
  terminates").  `Sound`: **every** agent that terminates, at any time, outputs a path to the
  black hole (Def. 1 p.5: "Each agent that terminates hast to know the footprint of R with the
  indication of the location of the backhole"; [Kaur2026Dynamic]: the agent terminates next to
  the black hole and outputs the port to it).  `SolvedBy … T` is both, `DSolves` asks for it
  wherever the black hole is (`b ≠ h`) against every admissible schedule.

## Measures

`time` = the least uniform bound on the round at which the goal is met (`RoundBound`), `0` when
there is none or off the admitted instances (the convention of `GraphAgents.instanceTime`, as
`BlackHole.cost`); `agents` = the team; `size`, `edges`, `degree`, `diameter` of the footprint;
`colours`, `bits`, `team` are `0`.

## Transfer directions

* blind → seeing: a blind protocol runs unchanged with seeing agents (`blindify`,
  `drun_blindify`, `solves_blindify`): upper bounds transfer from `blind` to `seeing`, lower
  bounds from `seeing` to `blind`.
* static synchronous → `μ = 0`: with nothing missing the engine is `BlackHoleSyncModel`
  (`static_agreement`), and its strong goal implies the weak one (`weak_of_strong`,
  `static_solves_transfer`).

## Table: source → Lean name → status

| source | Lean | status |
|---|---|---|
| DL §2.1 p.4 synchronous rounds, footprint, 1-interval connectivity | `dround`, `drun`, `snap`, `Admissible` | DEFINED |
| DL §2.1 p.4 `E_r(v)`; Kaur pp. 4-5 failed moves | `Sensing`, `DView.avail`, `DView.failed`, `dafter` | DEFINED |
| DL §2.1 p.5 Pebble / Whiteboard | `Marking`, `pebStep`, `pebFold`, `newBoard`, `newHeld` | DEFINED |
| DL Def. 1 p.5 (weak termination, terminating agents correct) | `WSolved`, `Sound`, `SolvedBy`, `DSolves` | DEFINED |
| the model of a variant | `assemble`, `assemble_assumptions` | DEFINED, PROVED (rfl) |
| S1 the empty schedule is admissible | `empty_admissible` | PROVED |
| S2 on the oriented ring every one-edge deletion per round is admissible (μ ≥ 1) | `ring_single_admissible`, `ring_cut_connected`, `ring_footprint_connected` | PROVED |
| S3 nothing missing: the engine is `BlackHoleSyncModel` | `static_agreement`, `failed_static`, `dround_static` | PROVED |
| S4 strong ⇒ weak; static sync solvers solve with `μ = 0` | `weak_of_strong`, `sound_of_strong`, `static_transfer`, `admissible_zero`, `static_solves_transfer` | PROVED |
| S5 blind ⇒ seeing | `drun_blindify`, `solves_blindify` | PROVED |
| S6 admissible schedules are 1-interval connected | `oneInterval_of_admissible` | PROVED |
| pebble rules (drop needs a pebble, pick needs a pebble on the node) | `pebStep_drop_empty`, `pebStep_pick_empty` | PROVED |

No survey row is stated here: the rows of task #171 are bound by the coordinator's step 2b.

[DiLuna2025DynamicBHS]: https://arxiv.org/abs/2005.07453
[Kaur2026Dynamic]: the survey record `black-hole-search/dynamic-whiteboards`
-/

namespace MobilityMatters.Assemble.BlackHoleDynamic

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel (Net net follow Action NoLoops zmod_natCast_ne_zero)
open MobilityMatters.Papers.BlackHoleSyncModel
  (SView SProtocol SStatus SConfig mateIds writers res moveOf afterS srun SSolved SSolves)

set_option linter.unusedSectionVars false

/-! ## The axes -/

/-- What an agent senses of the missing edges (D3). -/
inductive Sensing where
  | seeing
  | blind
  deriving DecidableEq, Repr

/-- The marking of the nodes (D6): whiteboards, or pebbles (the survey's `tokens`). -/
inductive Marking where
  | tokens
  | whiteboards
  deriving DecidableEq, Repr

/-- The footprint (D4): the oriented ring, or any port graph without loops with a connected
footprint. -/
inductive Topology where
  | arbitrary
  | ring
  deriving DecidableEq, Repr

/-- What the agents know (D5): the size `n`, or nothing (the port bound `D` only, E4). -/
inductive Knowledge where
  | none
  | size
  deriving DecidableEq, Repr

/-- The **axes** of a dynamic variant.  Appearance `initial`, direction `undirected`, faults
`none`, timing `sync` and dynamics `1-interval` are fixed. -/
structure DynAxes where
  knowledge : Knowledge
  marking : Marking
  sensing : Sensing
  topology : Topology
  /-- the bound `μ` on the edges missing in a round -/
  missing : ℕ := 1
  /-- the pebbles each agent holds at the start (read with `tokens` only; `1` in the source) -/
  budget : ℕ := 1

/-- The goal of the dynamic variants: weak termination (D7).  The structure only names it. -/
structure DynGoal where
  weak : Unit := ()

/-- The goal. -/
def dynGoal : DynGoal := {}

/-- The **assumptions** of a variant, in alphabetical order as the survey records them. -/
def axesToAssumptions (axes : DynAxes) : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "1-interval"),
    ("faults", "none")] ++
  (match axes.marking with
    | .tokens => [("marking", "tokens")] | .whiteboards => [("marking", "whiteboards")]) ++
  [("timing", "sync")] ++
  (match axes.topology with | .arbitrary => [] | .ring => [("topology", "ring")])

/-! ## Snapshots and the adversary (D2) -/

variable {V : Type*} {S : Type*} {D k : ℕ}

/-- The snapshot of a round: the footprint without the missing ports `m`. -/
def snap (G : PortGraph V D) (m : V → Fin D → Bool) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ p : Fin D, p.val < G.degree x ∧ m x p = false ∧ G.nbr x p = y

/-- The footprint, as a simple graph. -/
def footprint (G : PortGraph V D) : SimpleGraph V := snap G fun _ _ => false

/-- The missing port ends of a round. -/
def missingEnds (G : PortGraph V D) (m : V → Fin D → Bool) : Set (V × Fin D) :=
  {xp | xp.2.val < G.degree xp.1 ∧ m xp.1 xp.2 = true}

/-- An **admissible** schedule of missing edges, for at most `μ` missing edges per round. -/
structure Admissible (μ : ℕ) (G : PortGraph V D) (miss : ℕ → V → Fin D → Bool) : Prop where
  valid : ∀ t x p, miss t x p = true → p.val < G.degree x
  symm : ∀ t x p, p.val < G.degree x → miss t (G.nbr x p) (G.rev x p) = miss t x p
  count : ∀ t, (missingEnds G (miss t)).ncard ≤ 2 * μ
  connected : ∀ t, (snap G (miss t)).Connected

/-! ## Agents, views, configurations -/

/-- A pebble operation of a round. -/
inductive PebOp where
  | keep
  | drop
  | pick
  deriving DecidableEq, Repr

/-- What an agent sees at the start of a round. -/
structure DView (S : Type*) (D : ℕ) where
  /-- the number of ports of the node in the footprint -/
  deg : ℕ
  /-- the whiteboard of the node, or its number of pebbles -/
  board : ℕ
  /-- the port through which the agent entered the node -/
  entry : Option (Fin D)
  /-- the states of the other active agents at the node, by identifier -/
  mates : List S
  /-- the last move of the agent failed on a missing edge -/
  failed : Bool
  /-- the ports present in this round (seeing agents); constantly `true` for blind agents -/
  avail : Fin D → Bool
  /-- the pebbles the agent holds -/
  held : ℕ

/-- A dynamic protocol: initial states, initial whiteboard, and the rule of a round (new
state, whiteboard write, pebble operation, action). -/
structure DProtocol (S : Type*) (D : ℕ) where
  init : ℕ → S
  board0 : ℕ
  act : S → DView S D → S × ℕ × PebOp × Action D

/-- A configuration: the static synchronous configuration, the failure flags and the held
pebbles. -/
structure DConfig (V S : Type*) (D k : ℕ) where
  base : SConfig V S ℕ D k
  failed : Fin k → Bool
  held : Fin k → ℕ

/-- The initial board of a marking. -/
def board0Of : Marking → DProtocol S D → ℕ
  | .whiteboards, A => A.board0
  | .tokens, _ => 0

/-- The initial configuration: every agent at the home base with `bud` pebbles. -/
def dinit (A : DProtocol S D) (h : V) (mk : Marking) (bud : ℕ) : DConfig V S D k where
  base :=
    { pos := fun _ => h
      status := fun _ => .here
      entry := fun _ => none
      state := fun i => A.init i.val
      board := fun _ => board0Of mk A }
  failed := fun _ => false
  held := fun _ => bud

/-- The ports an agent sees present at `x`. -/
def availOf : Sensing → (V → Fin D → Bool) → V → Fin D → Bool
  | .seeing, m, x => fun p => !(m x p)
  | .blind, _, _ => fun _ => true

variable [DecidableEq V]

/-- The view of the agent `i` in a round with missing ports `m`. -/
def dview (G : PortGraph V D) (m : V → Fin D → Bool) (sn : Sensing) (c : DConfig V S D k)
    (i : Fin k) : DView S D :=
  ⟨G.degree (c.base.pos i), c.base.board (c.base.pos i), c.base.entry i,
    (mateIds c.base i).map c.base.state, c.failed i, availOf sn m (c.base.pos i), c.held i⟩

/-- The result of the rule of the agent `i`. -/
def dres (G : PortGraph V D) (m : V → Fin D → Bool) (sn : Sensing) (A : DProtocol S D)
    (c : DConfig V S D k) (i : Fin k) : S × ℕ × PebOp × Action D :=
  A.act (c.base.state i) (dview G m sn c i)

/-- The effect of an action at `x` entered through `e`, with the missing ports `blocked` of `x`:
node, entry, status, failure flag. -/
def dafter (G : PortGraph V D) (b x : V) (e : Option (Fin D)) (blocked : Fin D → Bool) :
    Action D → V × Option (Fin D) × SStatus D × Bool
  | .wait => (x, e, .here, false)
  | .go p =>
    if p.val < G.degree x then
      (if blocked p then (x, e, .here, true)
       else (G.nbr x p, some (G.rev x p), if G.nbr x p = b then .dead else .here, false))
    else (x, e, .here, false)
  | .stop out => (x, e, .done out, false)

/-- The move of the agent `i` in a round. -/
def dmoveOf (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (sn : Sensing)
    (A : DProtocol S D) (c : DConfig V S D k) (i : Fin k) :
    V × Option (Fin D) × SStatus D × Bool :=
  if c.base.status i = .here then
    dafter G b (c.base.pos i) (c.base.entry i) (m (c.base.pos i)) (dres G m sn A c i).2.2.2
  else (c.base.pos i, c.base.entry i, c.base.status i, c.failed i)

/-- One pebble operation: held count and node count after it. -/
def pebStep (hd cnt : ℕ) : PebOp → ℕ × ℕ
  | .keep => (hd, cnt)
  | .drop => if 0 < hd then (hd - 1, cnt + 1) else (hd, cnt)
  | .pick => if 0 < cnt then (hd + 1, cnt - 1) else (hd, cnt)

/-- The node count after the operations of the agents `js`, one at a time. -/
def pebFold (ops : Fin k → PebOp) (held : Fin k → ℕ) (cnt : ℕ) (js : List (Fin k)) : ℕ :=
  js.foldl (fun n j => (pebStep (held j) n (ops j)).2) cnt

/-- The new board of `x`: the last writer's whiteboard, or the pebble count. -/
def newBoard (mk : Marking) (c : DConfig V S D k) (ops : Fin k → PebOp) (wr : Fin k → ℕ)
    (x : V) : ℕ :=
  match mk with
  | .whiteboards =>
    match (writers c.base x).getLast? with
    | none => c.base.board x
    | some j => wr j
  | .tokens => pebFold ops c.held (c.base.board x) (writers c.base x)

/-- The new held count of the agent `i`: its operation is applied to the node count left by the
active agents of its node with smaller identifiers. -/
def newHeld (mk : Marking) (c : DConfig V S D k) (ops : Fin k → PebOp) (i : Fin k) : ℕ :=
  match mk with
  | .whiteboards => c.held i
  | .tokens =>
    if c.base.status i = .here then
      (pebStep (c.held i)
        (pebFold ops c.held (c.base.board (c.base.pos i))
          ((writers c.base (c.base.pos i)).filter (fun j => decide (j < i)))) (ops i)).1
    else c.held i

/-- **One synchronous round** with the missing ports `m`. -/
def dround (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (mk : Marking) (sn : Sensing)
    (A : DProtocol S D) (c : DConfig V S D k) : DConfig V S D k where
  base :=
    { pos := fun i => (dmoveOf G b m sn A c i).1
      entry := fun i => (dmoveOf G b m sn A c i).2.1
      status := fun i => (dmoveOf G b m sn A c i).2.2.1
      state := fun i => if c.base.status i = .here then (dres G m sn A c i).1 else c.base.state i
      board := fun x => newBoard mk c (fun j => (dres G m sn A c j).2.2.1)
        (fun j => (dres G m sn A c j).2.1) x }
  failed := fun i => (dmoveOf G b m sn A c i).2.2.2
  held := fun i => newHeld mk c (fun j => (dres G m sn A c j).2.2.1) i

/-- **The execution** against the schedule `miss` (round `t` uses `miss t`). -/
def drun (G : PortGraph V D) (b h : V) (miss : ℕ → V → Fin D → Bool) (mk : Marking) (bud : ℕ)
    (sn : Sensing) (A : DProtocol S D) : ℕ → DConfig V S D k
  | 0 => dinit A h mk bud
  | t + 1 => dround G b (miss t) mk sn A (drun G b h miss mk bud sn A t)

/-! ## The goal (D7) -/

/-- Weakly solved: some agent has terminated with an output leading to the black hole. -/
def WSolved (G : PortGraph V D) (b : V) (c : DConfig V S D k) : Prop :=
  ∃ i out, c.base.status i = .done out ∧ follow (net G) (c.base.pos i) out = some b

/-- Sound: every agent that terminates, at any time, outputs a path to the black hole. -/
def Sound (G : PortGraph V D) (b : V) (run : ℕ → DConfig V S D k) : Prop :=
  ∀ t i out, (run t).base.status i = .done out →
    follow (net G) ((run t).base.pos i) out = some b

/-- The run against `miss` is weakly solved at `T` and sound. -/
def SolvedBy (G : PortGraph V D) (b h : V) (miss : ℕ → V → Fin D → Bool) (mk : Marking)
    (bud : ℕ) (sn : Sensing) (A : DProtocol S D) (k : ℕ) (T : ℕ) : Prop :=
  WSolved G b (drun (k := k) G b h miss mk bud sn A T) ∧
    Sound G b (drun (k := k) G b h miss mk bud sn A)

/-- The protocol with `k` agents **solves** the footprint `G` from `h`: wherever the black hole
is, against every admissible schedule. -/
def DSolves (μ : ℕ) (G : PortGraph V D) (h : V) (mk : Marking) (bud : ℕ) (sn : Sensing)
    (A : DProtocol S D) (k : ℕ) : Prop :=
  ∀ b, b ≠ h → ∀ miss, Admissible μ G miss → ∃ T, SolvedBy G b h miss mk bud sn A k T

/-- `m` bounds the rounds the protocol needs, uniformly. -/
def RoundBound (μ : ℕ) (G : PortGraph V D) (h : V) (mk : Marking) (bud : ℕ) (sn : Sensing)
    (A : DProtocol S D) (k : ℕ) (m : ℕ) : Prop :=
  ∀ b, b ≠ h → ∀ miss, Admissible μ G miss → ∃ T, T ≤ m ∧ SolvedBy G b h miss mk bud sn A k T

/-! ## The instances and the model -/

/-- An instance on an arbitrary footprint: `n` nodes, ports `Fin D`, a home base. -/
structure DGraphInst where
  n : ℕ
  D : ℕ
  G : PortGraph (Fin n) D
  h : Fin n
  noLoops : NoLoops G

/-- An instance on the oriented ring of `n ≥ 3` nodes. -/
structure DRingInst where
  n : ℕ
  hn : 3 ≤ n
  h : ZMod n

/-- The oriented ring: at every node port `0` leads to `x + 1`, port `1` to `x - 1`. -/
def oring (n : ℕ) (hn : 3 ≤ n) : PortGraph (ZMod n) 2 :=
  Papers.BlackHoleRingTwoAgents.ringL n hn fun _ => 0

/-- The instances of a topology. -/
def World : Topology → Type
  | .arbitrary => DGraphInst
  | .ring => DRingInst

/-- The nodes of an instance. -/
def Nodes : (t : Topology) → World t → Type
  | .arbitrary, w => Fin (w : DGraphInst).n
  | .ring, w => ZMod (w : DRingInst).n

/-- The nodes of an instance have a decidable equality. -/
instance nodesDecEq : (t : Topology) → (w : World t) → DecidableEq (Nodes t w)
  | .arbitrary, w => inferInstanceAs (DecidableEq (Fin (w : DGraphInst).n))
  | .ring, w => inferInstanceAs (DecidableEq (ZMod (w : DRingInst).n))

/-- The port bound of an instance. -/
def Ports : (t : Topology) → World t → ℕ
  | .arbitrary, w => (w : DGraphInst).D
  | .ring, _ => 2

/-- The footprint of an instance. -/
def graph : (t : Topology) → (w : World t) → PortGraph (Nodes t w) (Ports t w)
  | .arbitrary, w => (w : DGraphInst).G
  | .ring, w => oring (w : DRingInst).n (w : DRingInst).hn

/-- The home base of an instance. -/
def home : (t : Topology) → (w : World t) → Nodes t w
  | .arbitrary, w => (w : DGraphInst).h
  | .ring, w => (w : DRingInst).h

/-- The number of nodes. -/
def size : (t : Topology) → World t → ℕ
  | .arbitrary, w => (w : DGraphInst).n
  | .ring, w => (w : DRingInst).n

/-- The maximum degree of the footprint. -/
def maxDegree : (t : Topology) → World t → ℕ
  | .arbitrary, w => Finset.univ.sup (w : DGraphInst).G.degree
  | .ring, _ => 2

/-- The number of edges of the footprint. -/
def edges : (t : Topology) → World t → ℕ
  | .arbitrary, w => (∑ x, (w : DGraphInst).G.degree x) / 2
  | .ring, w => (w : DRingInst).n

/-- The diameter of the footprint. -/
noncomputable def diameter (t : Topology) (w : World t) : ℕ :=
  graphDiameter (footprint (graph t w))

/-- An algorithm of agents that know `n`: a protocol for every size and port bound, a team. -/
structure SizeAlgo where
  P : ℕ → (D : ℕ) → DProtocol ℕ D
  k : ℕ

/-- An algorithm of agents that do not know `n`: a protocol for every port bound, a team. -/
structure NoneAlgo where
  P : (D : ℕ) → DProtocol ℕ D
  k : ℕ

/-- The algorithms of a knowledge level. -/
def AlgoOf : Knowledge → Type
  | .size => SizeAlgo
  | .none => NoneAlgo

/-- The protocol an algorithm runs on an instance. -/
def protoOf : (kn : Knowledge) → (t : Topology) → (w : World t) → AlgoOf kn →
    DProtocol ℕ (Ports t w)
  | .size, t, w, alg => (alg : SizeAlgo).P (size t w) (Ports t w)
  | .none, t, w, alg => (alg : NoneAlgo).P (Ports t w)

/-- The team of an algorithm. -/
def teamOf : (kn : Knowledge) → AlgoOf kn → ℕ
  | .size, alg => (alg : SizeAlgo).k
  | .none, alg => (alg : NoneAlgo).k

/-- The algorithm solves the instance. -/
def SolvesAt (axes : DynAxes) (alg : AlgoOf axes.knowledge) (w : World axes.topology) : Prop :=
  DSolves axes.missing (graph axes.topology w) (home axes.topology w) axes.marking axes.budget
    axes.sensing (protoOf axes.knowledge axes.topology w alg) (teamOf axes.knowledge alg)

/-- `m` bounds the rounds of the algorithm on the instance. -/
def CostBound (axes : DynAxes) (alg : AlgoOf axes.knowledge) (w : World axes.topology)
    (m : ℕ) : Prop :=
  RoundBound axes.missing (graph axes.topology w) (home axes.topology w) axes.marking
    axes.budget axes.sensing (protoOf axes.knowledge axes.topology w alg)
    (teamOf axes.knowledge alg) m

/-- The instance is admitted: its footprint is connected. -/
def Admitted (axes : DynAxes) (w : World axes.topology) : Prop :=
  (footprint (graph axes.topology w)).Connected

/-- The time: the least uniform round bound, `0` when there is none or off the admitted
instances. -/
noncomputable def cost (axes : DynAxes) (alg : AlgoOf axes.knowledge) (w : World axes.topology) :
    ℕ := by
  classical
  exact if Admitted axes w then (if h : ∃ m, CostBound axes alg w m then Nat.find h else 0)
    else 0

/-- The time is at most any uniform bound. -/
theorem cost_le (axes : DynAxes) (alg : AlgoOf axes.knowledge) (w : World axes.topology) (m : ℕ)
    (hm : CostBound axes alg w m) : cost axes alg w ≤ m := by
  classical
  unfold cost
  split_ifs with h1 h2
  · exact Nat.find_min' h2 hm
  · exact absurd ⟨m, hm⟩ h2
  · exact Nat.zero_le _

/-- **The model of a dynamic variant of `black-hole-search`.** -/
noncomputable def assemble (axes : DynAxes) (_goal : DynGoal) : Model where
  assumptions := axesToAssumptions axes
  World := World axes.topology
  Algo := AlgoOf axes.knowledge
  goal alg w := SolvesAt axes alg w
  Solves alg w := SolvesAt axes alg w
  admits _ w := Admitted axes w
  timeBounded alg w := ∃ m, CostBound axes alg w m
  team _ := 0
  size w := size axes.topology w
  edges w := edges axes.topology w
  degree w := maxDegree axes.topology w
  diameter w := diameter axes.topology w
  agents alg := teamOf axes.knowledge alg
  colours _ := 0
  bits _ _ := 0
  time alg w := cost axes alg w

/-- The assembled model carries the assumptions of the axes. -/
theorem assemble_assumptions (axes : DynAxes) (goal : DynGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

/-! ## Sanity: the adversary (S1, S2, S6) -/

/-- **S1**: on a connected footprint the empty schedule is admissible, for every `μ`. -/
theorem empty_admissible (μ : ℕ) (G : PortGraph V D) (hG : (footprint G).Connected) :
    Admissible μ G (fun _ _ _ => false) where
  valid := fun _ _ _ h => absurd h (by simp)
  symm := fun _ _ _ _ => rfl
  count := fun _ => by
    have : missingEnds G (fun _ _ => false) = ∅ := by ext xp; simp [missingEnds]
    rw [this, Set.ncard_empty]; exact Nat.zero_le _
  connected := fun _ => hG

/-- **S6**: an admissible schedule is a 1-interval connected temporal graph. -/
theorem oneInterval_of_admissible {μ : ℕ} {G : PortGraph V D} {miss : ℕ → V → Fin D → Bool}
    (h : Admissible μ G miss) :
    MobilityMatters.Graphs.OneIntervalConnected (fun t => snap G (miss t)) :=
  h.connected

/-- A snapshot is a subgraph of the footprint. -/
theorem snap_le_footprint (G : PortGraph V D) (m : V → Fin D → Bool) :
    snap G m ≤ footprint G := by
  intro x y hxy
  rw [snap, SimpleGraph.fromRel_adj] at hxy
  rw [footprint, snap, SimpleGraph.fromRel_adj]
  obtain ⟨hne, h⟩ := hxy
  exact ⟨hne, h.imp (fun ⟨p, hp, _, he⟩ => ⟨p, hp, rfl, he⟩)
    (fun ⟨p, hp, _, he⟩ => ⟨p, hp, rfl, he⟩)⟩

/-- The ring edge `{e0, e0 + 1}` is missing (both of its port ends). -/
def ringCut {n : ℕ} (e0 : ZMod n) : ZMod n → Fin 2 → Bool :=
  fun x p => decide ((x = e0 ∧ p = 0) ∨ (x = e0 + 1 ∧ p = 1))

/-- The schedule removing the ring edge `{e t, e t + 1}` in round `t`. -/
def ringMiss {n : ℕ} (e : ℕ → ZMod n) : ℕ → ZMod n → Fin 2 → Bool :=
  fun t => ringCut (e t)

/-- The helper `oth` of the two-agent ring development takes the value `1` at `0`; used to simplify the port-`0` symmetry case of `ring_single_admissible`. -/
theorem oth_zero : Papers.BlackHoleRingTwoAgents.oth 0 = 1 := rfl

/-- The oriented ring without one edge is connected: walk clockwise from `e0 + 1`. -/
theorem ring_cut_connected (n : ℕ) (hn : 3 ≤ n) (e0 : ZMod n) :
    (snap (oring n hn) (ringCut e0)).Connected := by
  have : NeZero n := ⟨by omega⟩
  have step : ∀ u : ZMod n, u ≠ e0 → (snap (oring n hn) (ringCut e0)).Adj u (u + 1) := by
    intro u hu
    rw [snap, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨0, by show (0 : ℕ) < 2; norm_num, ?_, ?_⟩⟩
    · intro h
      have h1 := zmod_natCast_ne_zero (n := n) (a := 1) (by norm_num) (by omega)
      apply h1; push_cast; linear_combination -h
    · simp [ringCut, hu]
    · simp [oring, Papers.BlackHoleRingTwoAgents.ringL]
  have reach : ∀ j : ℕ, j < n →
      (snap (oring n hn) (ringCut e0)).Reachable (e0 + 1) (e0 + 1 + (j : ZMod n)) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.cast_zero, add_zero]
    | succ j ih =>
      intro hj
      have hne : e0 + 1 + (j : ZMod n) ≠ e0 := by
        intro h
        have h1 := zmod_natCast_ne_zero (n := n) (a := j + 1) (by omega) hj
        apply h1; push_cast; linear_combination h
      have heq : e0 + 1 + ((j + 1 : ℕ) : ZMod n) = e0 + 1 + (j : ZMod n) + 1 := by
        push_cast; ring
      rw [heq]
      exact (ih (by omega)).trans (step _ hne).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨e0 + 1, fun v => ?_⟩
  have hv : v = e0 + 1 + (((v - (e0 + 1)).val : ℕ) : ZMod n) := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [hv]
  exact reach _ (ZMod.val_lt _)

/-- **S2**: on the oriented ring, removing any one edge in every round is admissible for every
`μ ≥ 1`: the adversary of [DiLuna2025DynamicBHS] is in the model. -/
theorem ring_single_admissible (n : ℕ) (hn : 3 ≤ n) (e : ℕ → ZMod n) (μ : ℕ) (hμ : 1 ≤ μ) :
    Admissible μ (oring n hn) (ringMiss e) where
  valid := fun _ _ p _ => p.isLt
  symm := by
    intro t x p _
    obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    · simp [ringMiss, ringCut, oring, Papers.BlackHoleRingTwoAgents.ringL, oth_zero]
    · simp [ringMiss, ringCut, oring, Papers.BlackHoleRingTwoAgents.ringL, sub_eq_iff_eq_add]
  count := by
    intro t
    have hsub : missingEnds (oring n hn) (ringMiss e t) ⊆ {(e t, 0), (e t + 1, 1)} := by
      rintro ⟨x, p⟩ ⟨-, hm⟩
      simp only [ringMiss, ringCut, decide_eq_true_eq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have h2 : ({(e t, 0), (e t + 1, 1)} : Set (ZMod n × Fin 2)).ncard ≤ 2 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      rw [Set.ncard_singleton]
    have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  connected := fun t => ring_cut_connected n hn (e t)

/-- The oriented ring's footprint is connected: every ring instance is admitted. -/
theorem ring_footprint_connected (n : ℕ) (hn : 3 ≤ n) : (footprint (oring n hn)).Connected :=
  SimpleGraph.Connected.mono (snap_le_footprint _ _) (ring_cut_connected n hn 0)

/-- With at most `0` missing edges on a finite footprint, nothing is ever missing. -/
theorem admissible_zero [Finite V] {G : PortGraph V D} {miss : ℕ → V → Fin D → Bool}
    (h : Admissible 0 G miss) : miss = fun _ _ _ => false := by
  funext t x p
  cases hm : miss t x p with
  | false => rfl
  | true =>
    exfalso
    have h0 : (missingEnds G (miss t)).ncard = 0 := by have := h.count t; omega
    rw [Set.ncard_eq_zero] at h0
    have hmem : (x, p) ∈ missingEnds G (miss t) :=
      show p.val < G.degree x ∧ miss t x p = true from ⟨h.valid t x p hm, hm⟩
    rw [h0] at hmem
    simp at hmem

/-! ## Pebbles -/

/-- A `drop` by an agent holding no pebble changes nothing: the held count stays `0` and the node count `cnt` is unchanged. -/
theorem pebStep_drop_empty (cnt : ℕ) : pebStep 0 cnt .drop = (0, cnt) := rfl

/-- A `pick` at a node with no pebble changes nothing: the held count `hd` and the node count `0` are unchanged. -/
theorem pebStep_pick_empty (hd : ℕ) : pebStep hd 0 .pick = (hd, 0) := rfl

/-! ## S3: with nothing missing, the engine is `BlackHoleSyncModel` -/

/-- A static synchronous protocol as a dynamic one (it ignores the new view fields and never
uses pebbles). -/
def liftS (P : SProtocol S ℕ D) : DProtocol S D where
  init := P.init
  board0 := P.board0
  act s v :=
    let r := P.act s ⟨v.deg, v.board, v.entry, v.mates⟩
    (r.1, r.2.1, .keep, r.2.2)

/-- The dynamic rule of a lifted static protocol is the static rule `res` of the same configuration: new state, whiteboard write and action, with the pebble operation `keep`. Holds for every missing-port set and both sensing modes. -/
theorem dres_liftS (G : PortGraph V D) (m : V → Fin D → Bool) (sn : Sensing)
    (P : SProtocol S ℕ D) (c : DConfig V S D k) (i : Fin k) :
    dres G m sn (liftS P) c i =
      ((res (net G) P c.base i).1, (res (net G) P c.base i).2.1, .keep,
        (res (net G) P c.base i).2.2) := rfl

/-- With nothing missing, the dynamic move of a lifted static protocol is the static move `moveOf` (node, entry, status), and the failure flag is `false` for active agents and unchanged for the others. -/
theorem dmoveOf_static (G : PortGraph V D) (b : V) (sn : Sensing) (P : SProtocol S ℕ D)
    (c : DConfig V S D k) (i : Fin k) :
    dmoveOf G b (fun _ _ => false) sn (liftS P) c i =
      ((moveOf (net G) b P c.base i).1, (moveOf (net G) b P c.base i).2.1,
        (moveOf (net G) b P c.base i).2.2,
        if c.base.status i = .here then false else c.failed i) := by
  unfold dmoveOf moveOf
  by_cases hi : c.base.status i = .here
  · simp only [hi, ↓reduceIte, dres_liftS]
    generalize (res (net G) P c.base i).2.2 = a
    cases a with
    | wait => rfl
    | stop out => rfl
    | go p =>
      by_cases hp : p.val < G.degree (c.base.pos i)
      · simp only [dafter, afterS, net, hp, ↓reduceIte, Bool.false_eq_true]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (if_congr Iff.rfl rfl rfl) rfl))
      · simp [dafter, afterS, net, hp]
  · simp [hi]

/-- With nothing missing and whiteboards, the base configuration after one dynamic round of a lifted static protocol is the static synchronous round `BlackHoleSyncModel.round`. -/
theorem dround_static (G : PortGraph V D) (b : V) (sn : Sensing) (P : SProtocol S ℕ D)
    (c : DConfig V S D k) :
    (dround G b (fun _ _ => false) .whiteboards sn (liftS P) c).base =
      Papers.BlackHoleSyncModel.round (net G) b P c.base := by
  have hm := dmoveOf_static G b sn P c
  unfold dround Papers.BlackHoleSyncModel.round
  dsimp only
  congr 1
  all_goals funext i
  all_goals first | rfl | rw [hm]

/-- **S3 (static agreement)**: with nothing missing and whiteboards, the dynamic run of a
lifted static protocol is the static synchronous run, for both sensing modes. -/
theorem static_agreement (G : PortGraph V D) (b h : V) (bud : ℕ) (sn : Sensing)
    (P : SProtocol S ℕ D) (t : ℕ) :
    (drun (k := k) G b h (fun _ _ _ => false) .whiteboards bud sn (liftS P) t).base =
      srun (k := k) (net G) b h P t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [drun]
    rw [dround_static, ih]
    rfl

/-- If no port of `x` is blocked, the failure flag of `dafter` is `false` for every action. -/
theorem dafter_noblock (G : PortGraph V D) (b x : V) (e : Option (Fin D)) (a : Action D) :
    (dafter G b x e (fun _ => false) a).2.2.2 = false := by
  cases a with
  | wait => rfl
  | stop out => rfl
  | go p => by_cases hp : p.val < G.degree x <;> simp [dafter, hp]

/-- **S3 (failure flag)**: with nothing missing, no move ever fails. -/
theorem failed_static (G : PortGraph V D) (b h : V) (mk : Marking) (bud : ℕ) (sn : Sensing)
    (A : DProtocol S D) : ∀ t i,
    (drun (k := k) G b h (fun _ _ _ => false) mk bud sn A t).failed i = false := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    simp only [drun, dround, dmoveOf]
    split_ifs
    · exact dafter_noblock _ _ _ _ _
    · exact ih i

/-! ## S4: strong ⇒ weak, static synchronous solvers solve with `μ = 0` -/

/-- **S4**: the static goal (some agent alive, every survivor terminated correctly) implies the
weak goal. -/
theorem weak_of_strong {G : PortGraph V D} {b : V} {c : DConfig V S D k}
    (h : SSolved (net G) b c.base) : WSolved G b c := by
  obtain ⟨⟨i, hi⟩, hall⟩ := h
  obtain ⟨out, h1, h2⟩ := hall i hi
  exact ⟨i, out, h1, h2⟩

/-- A static run solved at `T` is sound at every time. -/
theorem sound_of_strong {W : Type*} {N : Net V D} {b h : V} {P : SProtocol S W D} {T : ℕ}
    (hT : SSolved N b (srun (k := k) N b h P T)) :
    ∀ t i out, (srun (k := k) N b h P t).status i = .done out →
      follow N ((srun (k := k) N b h P t).pos i) out = some b := by
  intro t i out hd
  rcases le_total t T with htT | hTt
  · obtain ⟨hs, hp⟩ := Papers.BlackHoleSyncModel.done_stable N b P h htT i out hd
    obtain ⟨out', h1, h2⟩ := hT.2 i (by rw [hs]; simp)
    rw [hs] at h1
    cases h1
    rw [← hp]; exact h2
  · have hne : (srun (k := k) N b h P T).status i ≠ .dead := by
      intro hdead
      have := Papers.BlackHoleSyncModel.dead_stable N b P h hTt i hdead
      rw [hd] at this; cases this
    obtain ⟨out', h1, h2⟩ := hT.2 i hne
    obtain ⟨hs, hp⟩ := Papers.BlackHoleSyncModel.done_stable N b P h hTt i out' h1
    rw [hd] at hs
    cases hs
    rw [hp]; exact h2

/-- **S4 (transfer)**: a static synchronous solver of `(G, h, b)` solves it in the dynamic
engine against the empty schedule. -/
theorem static_transfer {G : PortGraph V D} {h b : V} {P : SProtocol S ℕ D} {k : ℕ} (bud : ℕ)
    (sn : Sensing) (hP : SSolves G h b P k) :
    ∃ T, SolvedBy G b h (fun _ _ _ => false) .whiteboards bud sn (liftS P) k T := by
  obtain ⟨-, T, hT⟩ := hP
  refine ⟨T, ?_⟩
  unfold SolvedBy
  refine ⟨?_, ?_⟩
  · unfold WSolved
    rw [static_agreement]
    obtain ⟨⟨i, hi⟩, hall⟩ := hT
    obtain ⟨out, h1, h2⟩ := hall i hi
    exact ⟨i, out, h1, h2⟩
  · intro t i out hd
    rw [static_agreement] at hd ⊢
    exact sound_of_strong hT t i out hd

/-- **S4 (`μ = 0`)**: on a finite footprint, a static synchronous solver for every position of
the black hole solves the dynamic problem with no missing edge. -/
theorem static_solves_transfer [Finite V] {G : PortGraph V D} {h : V} {P : SProtocol S ℕ D}
    {k : ℕ} (bud : ℕ) (sn : Sensing) (hP : ∀ b, b ≠ h → SSolves G h b P k) :
    DSolves 0 G h .whiteboards bud sn (liftS P) k := by
  intro b hb miss hmiss
  obtain rfl := admissible_zero hmiss
  exact static_transfer bud sn (hP b hb)

/-! ## S5: blind ⇒ seeing -/

/-- A protocol run by seeing agents that ignore what they see. -/
def blindify (A : DProtocol S D) : DProtocol S D where
  init := A.init
  board0 := A.board0
  act s v := A.act s { v with avail := fun _ => true }

/-- The rule of a seeing agent running `blindify A` equals the rule of a blind agent running `A`, in every configuration and for every missing-port set. -/
theorem dres_blindify (G : PortGraph V D) (m : V → Fin D → Bool) (A : DProtocol S D)
    (c : DConfig V S D k) (i : Fin k) :
    dres G m .seeing (blindify A) c i = dres G m .blind A c i := rfl

theorem dround_blindify (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (mk : Marking)
    (A : DProtocol S D) (c : DConfig V S D k) :
    dround G b m mk .seeing (blindify A) c = dround G b m mk .blind A c := by
  unfold dround dmoveOf
  simp only [dres_blindify]

/-- **S5**: a blind protocol runs unchanged with seeing agents. -/
theorem drun_blindify (G : PortGraph V D) (b h : V) (miss : ℕ → V → Fin D → Bool)
    (mk : Marking) (bud : ℕ) (A : DProtocol S D) :
    drun (k := k) G b h miss mk bud .seeing (blindify A) = drun G b h miss mk bud .blind A := by
  funext t
  induction t with
  | zero => cases mk <;> rfl
  | succ t ih =>
    simp only [drun]
    rw [ih, dround_blindify]

/-- **S5 (transfer)**: a blind solver gives a seeing solver (upper bounds go from `blind` to
`seeing`, lower bounds from `seeing` to `blind`). -/
theorem solves_blindify {μ : ℕ} {G : PortGraph V D} {h : V} {mk : Marking} {bud : ℕ}
    {A : DProtocol S D} {k : ℕ} (hA : DSolves μ G h mk bud .blind A k) :
    DSolves μ G h mk bud .seeing (blindify A) k := by
  intro b hb miss hm
  obtain ⟨T, hT⟩ := hA b hb miss hm
  refine ⟨T, ?_⟩
  unfold SolvedBy at hT ⊢
  rw [drun_blindify]
  exact hT

end MobilityMatters.Assemble.BlackHoleDynamic
