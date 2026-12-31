module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# The gray-hole engine (`gray-hole-exploration`): perpetual exploration with a gray hole

An additive leaf assembler (hub task #3290; engine findings E1-E6 of the audit #2491) for the
family `gray-hole-exploration` of [Goswami2025Perpetual] ([G]), [Bhattacharya2025Perpetual]
([B25]) and [Bhattacharya2026GrayHole] ([B26]).  `Assemble/BlackHoleByzantine.lean` (task #343)
is the precedent; `GraphAgents/Core.lean`, the framework and `Compose` are not edited.  Step-1
contract of 10 Dec 2026, approved with conditions by the coordinator ruling of 11 Dec 2026
(Q1 the hole is in the world; Q2 one unbounded append-only board; Q3 destruction at the start
of an active round or on entering the hole in it; Q4 Byzantine rows later).

## Semantics

* **G1 axes** (`GHAxes`): `topology ∈ {ring, tree, arbitrary}`, `hole ∈ {byzantine,
  grayErasing, blackHole}`, `faults ∈ {none, weakByzantine}`, `knowledge ∈ {size, unknown}`,
  `marking ∈ {none, tokens, whiteboards}`, `initial ∈ {rooted, arbitrary}`, `target : Option
  {home, any}` (`none` on rings), `pebbles ∈ {none, homeTotal p, perAgent p}`.  Timing `sync`,
  direction `undirected`, dynamics `static` are fixed.  `axesToAssumptions` renders the survey's
  sorted lists; the 15 variants are `axes_<variant>` with `axes_<variant>_assumptions` (rfl).
* **G2 instances** (`GHInst`, E6): a port graph `G` on `Fin n` with port bound `D`, no loops,
  connected; a home `h`; the **hole `g ≠ h` is in the world** (ruling Q1); the team `k` (Byzantine
  agents included); the Byzantine budget `f`; the starts `start i ≠ g` ([G] §2 p.5: "the starting
  positions of each agent must be a safe node").  `Fits axes w`: ring = `OrientedRing` (`n ≥ 3`,
  degree 2, port 0 to `x + 1`, port 1 to `x - 1`; [G] §2 p.4 "oriented ring … labeled
  consistently as left and right"); tree = `TreeShaped` (`∑ degree = 2 (n - 1)`: a connected
  simple graph with `n - 1` edges); faults `none` forces `f = 0`; `rooted` forces `start = h`.
* **G3 algorithms** (`GHAlgo`, E4): one deterministic protocol `P` (states and messages `ℕ`,
  ports read as numbers, so the protocol does not depend on the port bound) with the size `n`,
  team `k` and budget `f` it is written for.  `admits alg w := w.k = alg.k ∧ (knowledge = size →
  w.n = alg.n) ∧ (faults = weakByzantine → w.f = alg.f)`: with `knowledge = unknown` one protocol
  serves every size.  `team w := w.k`, `agents alg := alg.k`, `teamAt` the default: the
  CLAIM_ADMITTED_FAMILIES condition is `team_eq_agents_of_admits`.
* **G4 round** (`Env.round`, synchronous look-compute-move; [G] §2 p.5: "the snapshot contains two
  ports incident to v, already stored data …, the number of pebbles located at v …, contents from
  its local memory, and IDs of other agents on v").  An honest agent that survives the start of
  the round (`Env.up`) sees `View`: the degree, its entry port, `mates` (the `(id, message)` of the
  other surviving agents at its node; a Byzantine agent's message is chosen per recipient and may
  be absent), the board of its node (whiteboards only) and the pebbles there (tokens only), and
  its carried pebbles.  It returns a new state and an `Action`: a move (`none` stays, an invalid
  port stays), at most one board entry, and a pebble operation (drop one carried pebble, or pick
  one; concurrent picks at a node are served in identifier order while pebbles last).  Board
  entries are appended under the author's true identifier, in identifier order; nothing is
  overwritten (ruling Q2: one unbounded append-only board, "latest entry wins" simulates an
  overwrite).
* **E1 hole adversary** (`HoleAdv`, quantified inside `SolvesW`): activation rounds `act` and
  erasure rounds `erase`.  [G] §2 p.5: "if the adversary decides to activate the black hole nature
  …, it does so at the beginning of its corresponding round, and the node retains that nature
  until the end of this current round … our Byzantine black hole has the ability always to destroy
  any incoming agent during its black hole nature and also choose to destroy any information
  present on that node."  Hence (ruling Q3) in an active round every honest agent at `g` at the
  start of the round (`hole_kills`) or entering `g` (`hole_kills_entering`) is destroyed, with the
  pebbles it carries; if the round also erases, the board of `g` and the pebbles lying on `g` are
  cleared (`erase_clears_board`).  `byzantine`: erasure is `act ∧ erase`; `grayErasing` ([B26]):
  every activation erases (`grayErasing_erases`); `blackHole` ([B25] Thm 66, Rem 67): always
  active (`blackHole_always_active`).  An inactive hole is a safe node (`inactive_safe`).  The
  protocols are deterministic, so an adaptive hole adversary is reproduced by the oblivious
  sequences of its own run: quantifying over `act, erase : ℕ → Bool` loses nothing.
* **E3 Byzantine agents** (`ByzAdv`): the adversary picks `B` with `B.card ≤ f` and, per round and
  configuration, each Byzantine agent's per-recipient message, board entry and move (weak
  Byzantine: true identifiers); Byzantine agents are immune to the hole (`byz_immune`) and do not
  handle pebbles.  `f = 0` (faults `none`) forces `B = ∅`.
* **E2 goal** (`GoalMet`, `SolvesW`; [G] Def. 1 p.5 "each node of R, except vb, is visited by at
  least one agent infinitely often", [B26] §1.1, [B25] Def. 3 p.5): for every hole adversary,
  every `B` and every Byzantine adversary, every target node is visited infinitely often by an
  honest agent alive at the start of the round.  Target `home` (and every ring): the nodes reached
  from `h` in `G − g` (`Reach`); target `any`: all nodes of some component of `G − g`.  On an
  oriented ring the two coincide (`ring_reach`, `ring_target_home_iff_any`).
* **G5 measures**: size `n`, degree the largest degree, edges, agents `k`; `bits` = the least `b`
  with every honest state `< 2^b` in every round of every run (`0` if none, the `cost`
  convention).  The time is `0` and `timeBounded` is `True`: the task is perpetual and every
  survey time slot is `finite`/"-".

## Deviations and limits (for MODEL_NOTES)

The board is unbounded (ruling Q2): upper bounds that use a board are weaker than a
constant-size-board source, so [G] Thm 10 (constant-size board) is NOT STATED here and every row
using a board bound must be marked; lower bounds in this stronger model are stronger.  The
memory measure counts the agent's state only (not boards or messages).  Byzantine agents do not
move pebbles (no survey variant has both).  The four Byzantine rows (2f+3, 3f+5, 3f+3, 5f+5)
stay RESULT_NOT_STATED until the coordinator's 2b adds `Model.WithNat "f"` (ruling Q4).  No
survey row is stated in this file.

## Table: source → Lean name → status

| source | Lean | status |
|---|---|---|
| [G] §2 pp.4-5 oriented ring, safe starts; [B25] trees, graphs | `GHInst`, `OrientedRing`, `TreeShaped`, `Fits` | DEFINED |
| [G] §2 p.5 snapshot, F2F/pebble/whiteboard; [B26] §1.1 | `View`, `Action`, `Proto`, `Env.round`, `Env.run` | DEFINED |
| [G] §2 p.5 Byzantine black hole; [B26] gray erasing; [B25] black hole | `HoleAdv`, `Env.active`, `Env.erasing` | DEFINED |
| [B26] §1.1 weak Byzantine agents | `ByzAdv`, `Env.sayOf`, `Env.writeOf` | DEFINED |
| [G] Def. 1 p.5, [B25] Def. 3 p.5 perpetual exploration | `Reach`, `VisitedIO`, `GoalMet`, `SolvesW` | DEFINED |
| the model of a variant; the 15 survey variants | `assemble`, `assemble_assumptions`, `axes_*_assumptions` | DEFINED, PROVED (rfl) |
| W1 non-vacuity: one agent bouncing on a safe edge, every topology | `solves_inst3`, `nonvacuous` | PROVED |
| W2 the goal is not trivial | `no_solve_zero_agents`, `no_solve_of_k_le_f`, `no_solve_of_team_le` | PROVED |
| W3 hole and Byzantine sanity | `hole_kills`, `hole_kills_entering`, `inactive_safe`, `byz_immune`, `byz_alive_run`, `blackHole_always_active`, `grayErasing_erases`, `erase_clears_board` | PROVED |
| W4 team = agents on admitted instances | `team_eq_agents_of_admits`, `teamAt_eq_team_of_admits` | PROVED |
| W5 known size | `admits_size` | PROVED |
| W6 on rings target home = any | `ring_reach`, `ring_target_home_iff_any` | PROVED |
| [G] Thm 10 constant-size whiteboard | — | NOT STATED (ruling Q2) |
| Byzantine rows of [B26], [B25] | — | NOT STATED (ruling Q4) |

[Goswami2025Perpetual]: Goswami et al., Perpetual exploration of a ring in presence of a
Byzantine black hole, OPODIS 2024.
-/

namespace MobilityMatters.Assemble.GrayHole

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel (NoLoops)

set_option linter.unusedSectionVars false

/-! ## G1: the axes -/

/-- The topology. -/
inductive Topology where
  | ring
  | tree
  | arbitrary
  deriving DecidableEq, Repr

/-- The kind of hole. -/
inductive HoleKind where
  | byzantine
  | grayErasing
  | blackHole
  deriving DecidableEq, Repr

/-- The faults of the agents. -/
inductive FaultKind where
  | none
  | weakByzantine
  deriving DecidableEq, Repr

/-- What the agents know. -/
inductive KnowledgeKind where
  | size
  | unknown
  deriving DecidableEq, Repr

/-- The marking. -/
inductive MarkingKind where
  | none
  | tokens
  | whiteboards
  deriving DecidableEq, Repr

/-- The start. -/
inductive StartKind where
  | rooted
  | arbitrary
  deriving DecidableEq, Repr

/-- The target component. -/
inductive TargetKind where
  | home
  | any
  deriving DecidableEq, Repr

/-- The pebble supply (D4 of #2491). -/
inductive PebbleSupply where
  | none
  | homeTotal (p : ℕ)
  | perAgent (p : ℕ)
  deriving DecidableEq, Repr

/-- The **axes** of a variant. -/
structure GHAxes where
  topology : Topology
  hole : HoleKind
  faults : FaultKind
  knowledge : KnowledgeKind
  marking : MarkingKind
  initial : StartKind
  target : Option TargetKind
  pebbles : PebbleSupply

/-- The goal (perpetual exploration); the structure only names it. -/
structure GHGoal where
  perpetual : Unit := ()

/-- The goal. -/
def ghGoal : GHGoal := {}

def Topology.str : Topology → String
  | .ring => "ring"
  | .tree => "tree"
  | .arbitrary => "arbitrary"

def HoleKind.str : HoleKind → String
  | .byzantine => "byzantine"
  | .grayErasing => "gray-erasing"
  | .blackHole => "black-hole"

def FaultKind.str : FaultKind → String
  | .none => "none"
  | .weakByzantine => "weak-byzantine"

def KnowledgeKind.str : KnowledgeKind → String
  | .size => "n"
  | .unknown => "unknown"

def MarkingKind.str : MarkingKind → String
  | .none => "none"
  | .tokens => "tokens"
  | .whiteboards => "whiteboards"

def StartKind.str : StartKind → String
  | .rooted => "rooted"
  | .arbitrary => "arbitrary"

def TargetKind.str : TargetKind → String
  | .home => "home"
  | .any => "any"

/-- The **assumptions** of a variant, in alphabetical order as the survey records them. -/
def axesToAssumptions (a : GHAxes) : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", a.faults.str),
    ("hole", a.hole.str), ("initial", a.initial.str), ("knowledge", a.knowledge.str),
    ("marking", a.marking.str)] ++
  (match a.target with
    | none => []
    | some t => [("target", t.str)]) ++
  [("timing", "sync"), ("topology", a.topology.str)]

/-! ## G4: configurations, views, protocols, adversaries -/

/-- A configuration: positions, liveness, entry ports, states, carried pebbles, boards, pebbles
lying on the nodes. -/
structure Config (n k : ℕ) where
  pos : Fin k → Fin n
  alive : Fin k → Bool
  entry : Fin k → Option ℕ
  state : Fin k → ℕ
  carry : Fin k → ℕ
  board : Fin n → List (ℕ × ℕ)
  pebbles : Fin n → ℕ

/-- A pebble operation. -/
inductive PebOp where
  | keep
  | drop
  | pick
  deriving DecidableEq, Repr

/-- The action of an honest agent: a move (`none`: stay), a board entry, a pebble operation. -/
structure Action where
  move : Option ℕ
  write : Option ℕ
  peb : PebOp

/-- What an honest agent sees. -/
structure View where
  deg : ℕ
  entry : Option ℕ
  mates : List (ℕ × ℕ)
  board : List (ℕ × ℕ)
  pebbles : ℕ
  carry : ℕ

/-- A protocol of the honest agents: initial state from the identifier, the face-to-face message,
and the rule. -/
structure Proto where
  init : ℕ → ℕ
  say : ℕ → ℕ
  act : ℕ → View → ℕ × Action

/-- The adversary of the Byzantine agents (full information): per-recipient messages, board
entries and moves. -/
structure ByzAdv (n k : ℕ) where
  say : ℕ → Config n k → Fin k → Fin k → Option ℕ
  write : ℕ → Config n k → Fin k → Option ℕ
  move : ℕ → Config n k → Fin k → Option ℕ

/-- The hole adversary: activation rounds and erasure rounds (E1). -/
structure HoleAdv where
  act : ℕ → Bool
  erase : ℕ → Bool

/-- The environment of a run. -/
structure Env (n D k : ℕ) where
  G : PortGraph (Fin n) D
  g : Fin n
  hole : HoleKind
  marking : MarkingKind
  P : Proto
  B : Finset (Fin k)
  adv : ByzAdv n k
  ha : HoleAdv

variable {n D k : ℕ}

/-- Following the port `p` (if any and valid) from `x` entered through `e`. -/
def moveTo (G : PortGraph (Fin n) D) (x : Fin n) (e : Option ℕ) : Option ℕ → Fin n × Option ℕ
  | none => (x, e)
  | some p =>
    if hp : p < G.degree x then
      (G.nbr x ⟨p, lt_of_lt_of_le hp (G.degree_le x)⟩,
        some (G.rev x ⟨p, lt_of_lt_of_le hp (G.degree_le x)⟩).val)
    else (x, e)

namespace Env

variable (E : Env n D k)

/-- The hole is active in round `t`. -/
def active (t : ℕ) : Bool :=
  match E.hole with
  | .byzantine => E.ha.act t
  | .grayErasing => E.ha.act t
  | .blackHole => true

/-- The hole erases in round `t`. -/
def erasing (t : ℕ) : Bool :=
  match E.hole with
  | .byzantine => E.ha.act t && E.ha.erase t
  | .grayErasing => E.ha.act t
  | .blackHole => true

/-- The agent survives the start of round `t`: alive, and not an honest agent at an active hole. -/
def up (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  c.alive i && (decide (i ∈ E.B) || !E.active t || decide (c.pos i ≠ E.g))

/-- The message of `j` to the mate `i`. -/
def sayOf (t : ℕ) (c : Config n k) (j i : Fin k) : Option ℕ :=
  if j ∈ E.B then E.adv.say t c j i else some (E.P.say (c.state j))

/-- The `(id, message)` of the other surviving agents at the node of `i`. -/
def mates (t : ℕ) (c : Config n k) (i : Fin k) : List (ℕ × ℕ) :=
  (List.finRange k).filterMap fun j =>
    if j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i then
      (E.sayOf t c j i).map fun m => (j.val, m)
    else none

/-- The view of agent `i`. -/
def view (t : ℕ) (c : Config n k) (i : Fin k) : View where
  deg := E.G.degree (c.pos i)
  entry := c.entry i
  mates := E.mates t c i
  board := if E.marking = .whiteboards then c.board (c.pos i) else []
  pebbles := if E.marking = .tokens then c.pebbles (c.pos i) else 0
  carry := c.carry i

/-- The result of the honest rule. -/
def res (t : ℕ) (c : Config n k) (i : Fin k) : ℕ × Action :=
  E.P.act (c.state i) (E.view t c i)

/-- An honest agent that acts in round `t`. -/
def honestUp (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  E.up t c i && decide (i ∉ E.B)

/-- The agent drops a pebble. -/
def drops (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  decide (E.marking = .tokens) && E.honestUp t c i && decide ((E.res t c i).2.peb = .drop) &&
    decide (0 < c.carry i)

/-- The agent asks for a pebble. -/
def wantsPick (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  decide (E.marking = .tokens) && E.honestUp t c i && decide ((E.res t c i).2.peb = .pick)

/-- The agent gets a pebble: requests are served in identifier order while pebbles last. -/
def picks (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  E.wantsPick t c i &&
    decide ((Finset.univ.filter fun j => j < i ∧ E.wantsPick t c j = true ∧ c.pos j = c.pos i).card
      < c.pebbles (c.pos i))

/-- The board entry of an agent. -/
def writeOf (t : ℕ) (c : Config n k) (i : Fin k) : Option ℕ :=
  if i ∈ E.B then E.adv.write t c i else (E.res t c i).2.write

/-- The entries appended at `x` in round `t`, under true identifiers, in identifier order. -/
def entries (t : ℕ) (c : Config n k) (x : Fin n) : List (ℕ × ℕ) :=
  (List.finRange k).filterMap fun i =>
    if E.up t c i = true ∧ c.pos i = x then (E.writeOf t c i).map fun m => (i.val, m) else none

/-- The board of `x` after round `t` (append-only; cleared at an erasing hole). -/
def newBoard (t : ℕ) (c : Config n k) (x : Fin n) : List (ℕ × ℕ) :=
  if E.marking = .whiteboards then
    (if E.erasing t = true ∧ x = E.g then [] else c.board x ++ E.entries t c x)
  else c.board x

/-- The pebbles lying on `x` after round `t`. -/
def newPebbles (t : ℕ) (c : Config n k) (x : Fin n) : ℕ :=
  if E.erasing t = true ∧ x = E.g then 0 else
    c.pebbles x + (Finset.univ.filter fun i => E.drops t c i = true ∧ c.pos i = x).card
      - (Finset.univ.filter fun i => E.picks t c i = true ∧ c.pos i = x).card

/-- The destination of an agent's move. -/
def dest (t : ℕ) (c : Config n k) (i : Fin k) : Fin n × Option ℕ :=
  moveTo E.G (c.pos i) (c.entry i)
    (if i ∈ E.B then E.adv.move t c i else (E.res t c i).2.move)

/-- **One synchronous round.** -/
def round (t : ℕ) (c : Config n k) : Config n k where
  pos i := if E.up t c i = true then (E.dest t c i).1 else c.pos i
  alive i := E.up t c i &&
    (decide (i ∈ E.B) || !E.active t || decide ((E.dest t c i).1 ≠ E.g))
  entry i := if E.up t c i = true then (E.dest t c i).2 else c.entry i
  state i := if E.honestUp t c i = true then (E.res t c i).1 else c.state i
  carry i := c.carry i + (if E.picks t c i = true then 1 else 0) -
    (if E.drops t c i = true then 1 else 0)
  board := E.newBoard t c
  pebbles := E.newPebbles t c

/-- The synchronous run from `c0`. -/
def run (c0 : Config n k) : ℕ → Config n k
  | 0 => c0
  | t + 1 => E.round t (run c0 t)

theorem run_succ (c0 : Config n k) (t : ℕ) : E.run c0 (t + 1) = E.round t (E.run c0 t) := rfl

end Env

/-- The pebbles at home at round 0. -/
def PebbleSupply.home : PebbleSupply → ℕ
  | .homeTotal p => p
  | _ => 0

/-- The pebbles each agent carries at round 0. -/
def PebbleSupply.each : PebbleSupply → ℕ
  | .perAgent p => p
  | _ => 0

/-- The initial configuration. -/
def initConfig (mk : MarkingKind) (pb : PebbleSupply) (P : Proto) (h : Fin n)
    (start : Fin k → Fin n) : Config n k where
  pos := start
  alive _ := true
  entry _ := none
  state i := P.init i.val
  carry _ := if mk = .tokens then pb.each else 0
  board _ := []
  pebbles x := if mk = .tokens ∧ x = h then pb.home else 0

/-! ## G2: graphs and instances -/

/-- The graph is connected. -/
def PConnected (G : PortGraph (Fin n) D) : Prop :=
  ∀ x y, Relation.ReflTransGen (Papers.BlackHoleModel.Adj G) x y

/-- An **oriented ring**: `n ≥ 3`, every node of degree 2, port 0 to `x + 1`, port 1 to `x - 1`. -/
def OrientedRing (G : PortGraph (Fin n) D) : Prop :=
  3 ≤ n ∧ ∀ x : Fin n, G.degree x = 2 ∧ ∀ p : Fin D,
    (p.val = 0 → (G.nbr x p).val = (x.val + 1) % n) ∧
    (p.val = 1 → (G.nbr x p).val = (x.val + (n - 1)) % n)

/-- A tree: the (connected, simple) graph has `n - 1` edges. -/
def TreeShaped (G : PortGraph (Fin n) D) : Prop :=
  (∑ x, G.degree x) = 2 * (n - 1)

/-- The topology class. -/
def TopoFits : Topology → PortGraph (Fin n) D → Prop
  | .ring, G => OrientedRing G
  | .tree, G => TreeShaped G
  | .arbitrary, _ => True

/-- An **instance**: the graph, the home, the hole (in the world, ruling Q1), the team, the
Byzantine budget, safe starts. -/
structure GHInst where
  n : ℕ
  D : ℕ
  G : PortGraph (Fin n) D
  noLoops : NoLoops G
  connected : PConnected G
  h : Fin n
  g : Fin n
  hole_ne_home : g ≠ h
  k : ℕ
  f : ℕ
  start : Fin k → Fin n
  start_safe : ∀ i, start i ≠ g

/-- The instance belongs to the variant. -/
def Fits (axes : GHAxes) (w : GHInst) : Prop :=
  TopoFits axes.topology w.G ∧ (axes.faults = .none → w.f = 0) ∧
    (axes.initial = .rooted → ∀ i, w.start i = w.h)

/-! ## E2: the goal -/

/-- `y` is reached from `x` in `G − g`. -/
def Reach (G : PortGraph (Fin n) D) (g : Fin n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen fun a b => a ≠ g ∧ b ≠ g ∧ Papers.BlackHoleModel.Adj G a b

/-- `v` is visited infinitely often by an honest agent alive at the start of the round. -/
def VisitedIO (r : ℕ → Config n k) (B : Finset (Fin k)) (v : Fin n) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ ∃ i, i ∉ B ∧ (r t).alive i = true ∧ (r t).pos i = v

/-- The goal for a target: the component of `h` in `G − g` (`home`, and every ring), or some
component of `G − g` (`any`). -/
def GoalMet : Option TargetKind → PortGraph (Fin n) D → Fin n → Fin n → (Fin n → Prop) → Prop
  | some .any, G, g, _, V => ∃ u, u ≠ g ∧ ∀ v, Reach G g u v → V v
  | some .home, G, g, h, V => ∀ v, Reach G g h v → V v
  | none, G, g, h, V => ∀ v, Reach G g h v → V v

/-- The environment of a run on an instance. -/
def envOf (axes : GHAxes) (w : GHInst) (P : Proto) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k)
    (ha : HoleAdv) : Env w.n w.D w.k :=
  ⟨w.G, w.g, axes.hole, axes.marking, P, B, adv, ha⟩

/-- The run on an instance. -/
def runOf (axes : GHAxes) (w : GHInst) (P : Proto) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k)
    (ha : HoleAdv) : ℕ → Config w.n w.k :=
  (envOf axes w P B adv ha).run (initConfig axes.marking axes.pebbles P w.h w.start)

/-- **The protocol solves the instance**: against every hole adversary, every `B` with
`B.card ≤ f` and every Byzantine adversary, the target is explored perpetually. -/
def SolvesW (axes : GHAxes) (P : Proto) (w : GHInst) : Prop :=
  ∀ (ha : HoleAdv) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k), B.card ≤ w.f →
    GoalMet axes.target w.G w.g w.h (VisitedIO (runOf axes w P B adv ha) B)

/-! ## G5: memory, algorithms, the model -/

/-- `b` bits bound every honest state of every run. -/
def StateBound (axes : GHAxes) (P : Proto) (w : GHInst) (b : ℕ) : Prop :=
  ∀ (ha : HoleAdv) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k), B.card ≤ w.f →
    ∀ t (i : Fin w.k), i ∉ B → (runOf axes w P B adv ha t).state i < 2 ^ b

/-- The memory: the least state bound, `0` when there is none. -/
noncomputable def bitsOf (axes : GHAxes) (P : Proto) (w : GHInst) : ℕ := by
  classical
  exact if h : ∃ b, StateBound axes P w b then Nat.find h else 0

theorem bitsOf_le (axes : GHAxes) (P : Proto) (w : GHInst) (b : ℕ) (hb : StateBound axes P w b) :
    bitsOf axes P w ≤ b := by
  classical
  unfold bitsOf
  split_ifs with h1
  · exact Nat.find_min' h1 hb
  · exact absurd ⟨b, hb⟩ h1

/-- An algorithm: the protocol, and the size, team and budget it is written for. -/
structure GHAlgo where
  n : ℕ
  k : ℕ
  f : ℕ
  P : Proto

/-- **The model of a variant of `gray-hole-exploration`.** -/
noncomputable def assemble (axes : GHAxes) (_goal : GHGoal) : Model where
  assumptions := axesToAssumptions axes
  World := {w : GHInst // Fits axes w}
  Algo := GHAlgo
  goal alg w := SolvesW axes alg.P w.1
  Solves alg w := SolvesW axes alg.P w.1
  admits alg w := w.1.k = alg.k ∧ (axes.knowledge = .size → w.1.n = alg.n) ∧
    (axes.faults = .weakByzantine → w.1.f = alg.f)
  timeBounded _ _ := True
  team w := w.1.k
  size w := w.1.n
  edges w := (∑ x, w.1.G.degree x) / 2
  degree w := Finset.univ.sup w.1.G.degree
  diameter w := graphDiameter (SimpleGraph.fromRel (Papers.BlackHoleModel.Adj w.1.G))
  agents alg := alg.k
  colours _ := 0
  bits alg w := bitsOf axes alg.P w.1
  time _ _ := 0

/-- The assembled model carries the assumptions of the axes. -/
theorem assemble_assumptions (axes : GHAxes) (goal : GHGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

theorem admits_iff {axes : GHAxes} {goal : GHGoal} {alg : (assemble axes goal).Algo}
    {w : (assemble axes goal).World} :
    (assemble axes goal).admits alg w ↔ (w.1.k = (alg : GHAlgo).k ∧
      (axes.knowledge = .size → w.1.n = (alg : GHAlgo).n) ∧
      (axes.faults = .weakByzantine → w.1.f = (alg : GHAlgo).f)) := Iff.rfl

theorem solves_iff {axes : GHAxes} {goal : GHGoal} {alg : (assemble axes goal).Algo}
    {w : (assemble axes goal).World} :
    (assemble axes goal).Solves alg w ↔ SolvesW axes (alg : GHAlgo).P w.1 := Iff.rfl

/-! ## W4, W5: team and size -/

/-- **W4**: on an admitted instance the team of the instance is the team of the algorithm
(Byzantine agents included): the CLAIM_ADMITTED_FAMILIES condition. -/
theorem team_eq_agents_of_admits {axes : GHAxes} {goal : GHGoal} {alg : (assemble axes goal).Algo}
    {w : (assemble axes goal).World} (h : (assemble axes goal).admits alg w) :
    (assemble axes goal).team w = (assemble axes goal).agents alg :=
  (admits_iff.1 h).1

/-- **W4**: the team read by the `…T` shapes is the team of the instance. -/
theorem teamAt_eq_team_of_admits {axes : GHAxes} {goal : GHGoal}
    {alg : (assemble axes goal).Algo} {w : (assemble axes goal).World}
    (h : (assemble axes goal).admits alg w) :
    (assemble axes goal).teamAt alg w = (assemble axes goal).team w :=
  (team_eq_agents_of_admits h).symm

/-- **W5**: with known size an algorithm admits only instances of its size. -/
theorem admits_size {axes : GHAxes} {goal : GHGoal} {alg : (assemble axes goal).Algo}
    {w : (assemble axes goal).World} (hk : axes.knowledge = .size)
    (h : (assemble axes goal).admits alg w) : (assemble axes goal).size w = (alg : GHAlgo).n :=
  (admits_iff.1 h).2.1 hk

/-! ## W3: the hole and the Byzantine agents -/

section Sanity

variable {E : Env n D k} {t : ℕ} {c : Config n k} {i : Fin k}

/-- **W3**: an honest agent at the hole at the start of an active round is destroyed. -/
theorem hole_kills (hB : i ∉ E.B) (hact : E.active t = true) (hpos : c.pos i = E.g) :
    (E.round t c).alive i = false := by
  simp [Env.round, Env.up, hB, hact, hpos]

/-- **W3**: an honest agent entering the hole in an active round is destroyed. -/
theorem hole_kills_entering (hB : i ∉ E.B) (hact : E.active t = true)
    (hd : (E.dest t c i).1 = E.g) : (E.round t c).alive i = false := by
  simp [Env.round, hB, hact, hd]

/-- **W3**: in an inactive round the hole is a safe node. -/
theorem inactive_safe (ha : c.alive i = true) (hin : E.active t = false) :
    (E.round t c).alive i = true := by
  simp [Env.round, Env.up, ha, hin]

/-- **W3**: Byzantine agents are immune to the hole. -/
theorem byz_immune (hB : i ∈ E.B) (ha : c.alive i = true) : (E.round t c).alive i = true := by
  simp [Env.round, Env.up, hB, ha]

/-- Byzantine agents are alive in every round. -/
theorem byz_alive_run {c0 : Config n k} (hB : i ∈ E.B) (h0 : c0.alive i = true) :
    ∀ t, (E.run c0 t).alive i = true
  | 0 => h0
  | t + 1 => byz_immune hB (byz_alive_run hB h0 t)

/-- **W3**: a black hole is always active. -/
theorem blackHole_always_active (h : E.hole = .blackHole) : E.active t = true := by
  simp [Env.active, h]

/-- **W3**: a gray erasing hole erases at every activation. -/
theorem grayErasing_erases (h : E.hole = .grayErasing) (hact : E.active t = true) :
    E.erasing t = true := by
  simp only [Env.active, h] at hact
  simp [Env.erasing, h, hact]

/-- **W3**: an erasing round clears the board of the hole. -/
theorem erase_clears_board (hmk : E.marking = .whiteboards) (he : E.erasing t = true) :
    (E.round t c).board E.g = [] := by
  simp [Env.round, Env.newBoard, hmk, he]

end Sanity

/-! ## W2: the goal is not trivial -/

/-- The idle Byzantine adversary. -/
def advIdle : ByzAdv n k := ⟨fun _ _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none⟩

/-- The idle hole. -/
def holeIdle : HoleAdv := ⟨fun _ => false, fun _ => false⟩

theorem goalMet_exists {tg : Option TargetKind} {G : PortGraph (Fin n) D} {g h : Fin n}
    {V : Fin n → Prop} (hG : GoalMet tg G g h V) : ∃ v, V v := by
  rcases tg with _ | ⟨_ | _⟩
  · exact ⟨h, hG h .refl⟩
  · exact ⟨h, hG h .refl⟩
  · obtain ⟨u, -, hu⟩ := hG
    exact ⟨u, hu u .refl⟩

/-- A solving protocol needs an honest agent against every admissible `B`. -/
theorem solves_has_honest {axes : GHAxes} {P : Proto} {w : GHInst} (hS : SolvesW axes P w)
    (B : Finset (Fin w.k)) (hB : B.card ≤ w.f) : ∃ i, i ∉ B := by
  obtain ⟨v, hv⟩ := goalMet_exists (hS holeIdle B advIdle hB)
  obtain ⟨_, _, i, hi, -⟩ := hv 0
  exact ⟨i, hi⟩

/-- **W2**: no agents, no exploration. -/
theorem no_solve_zero_agents {axes : GHAxes} {P : Proto} {w : GHInst} (hk : w.k = 0) :
    ¬ SolvesW axes P w := by
  intro hS
  obtain ⟨i, -⟩ := solves_has_honest hS ∅ (by simp)
  exact absurd i.isLt (by omega)

/-- **W2**: if every agent may be Byzantine, nothing is explored. -/
theorem no_solve_of_k_le_f {axes : GHAxes} {P : Proto} {w : GHInst} (hk : w.k ≤ w.f) :
    ¬ SolvesW axes P w := by
  intro hS
  obtain ⟨i, hi⟩ := solves_has_honest hS Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  exact hi (Finset.mem_univ i)

/-- **W2** on the model. -/
theorem no_solve_of_team_le {axes : GHAxes} {goal : GHGoal} (alg : (assemble axes goal).Algo)
    (w : (assemble axes goal).World) (hk : (assemble axes goal).team w ≤ w.1.f) :
    ¬ (assemble axes goal).Solves alg w :=
  no_solve_of_k_le_f hk

/-! ## W6: on an oriented ring the targets coincide -/

theorem reach_ne {G : PortGraph (Fin n) D} {g x y : Fin n} (hr : Reach G g x y) (hx : x ≠ g) :
    y ≠ g := by
  induction hr with
  | refl => exact hx
  | tail _ hst _ => exact hst.2.1

theorem adj_symm {G : PortGraph (Fin n) D} {x y : Fin n} (h : Papers.BlackHoleModel.Adj G x y) :
    Papers.BlackHoleModel.Adj G y x := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨G.rev x p, G.rev_valid x p hp, G.rev_spec x p hp⟩

theorem reach_symm {G : PortGraph (Fin n) D} {g x y : Fin n} (h : Reach G g x y) :
    Reach G g y x := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, adj_symm hst.2.2⟩ ih

theorem mod_cases_two {a m : ℕ} (h : a < 2 * m) :
    (a < m ∧ a % m = a) ∨ (m ≤ a ∧ a % m = a - m) := by
  by_cases ha : a < m
  · exact .inl ⟨ha, Nat.mod_eq_of_lt ha⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Walking counter-clockwise from any safe node reaches the clockwise successor `s` of the hole
without crossing the hole. -/
theorem ring_reach_to {G : PortGraph (Fin n) D} (hr : OrientedRing G) {g : Fin n} {s : ℕ}
    (hsn : s < n) (hs : s = g.val + 1 ∨ (s = 0 ∧ g.val + 1 = n)) :
    ∀ d (x : Fin n), x ≠ g → ((s ≤ x.val ∧ x.val = s + d) ∨ (x.val < s ∧ x.val + n = s + d)) →
      Reach G g x ⟨s, hsn⟩ := by
  intro d
  induction d with
  | zero =>
    intro x _ hd
    have : x = ⟨s, hsn⟩ := Fin.ext (show x.val = s by omega)
    subst this
    exact .refl
  | succ d ih =>
    intro x hx hd
    have hn := hr.1
    have hxn := x.isLt
    have hgn := g.isLt
    obtain ⟨hdeg, hports⟩ := hr.2 x
    have hD : 1 < D := by have := G.degree_le x; omega
    have hyv : (G.nbr x ⟨1, hD⟩).val = (x.val + (n - 1)) % n := (hports ⟨1, hD⟩).2 rfl
    have hxg : x.val ≠ g.val := fun h => hx (Fin.ext h)
    have hy : G.nbr x ⟨1, hD⟩ ≠ g := by
      intro h
      rw [h] at hyv
      rcases mod_cases_two (a := x.val + (n - 1)) (m := n) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        omega
    have hadj : Papers.BlackHoleModel.Adj G x (G.nbr x ⟨1, hD⟩) :=
      ⟨⟨1, hD⟩, by rw [hdeg]; exact Nat.one_lt_two, rfl⟩
    refine Relation.ReflTransGen.head ⟨hx, hy, hadj⟩ (ih _ hy ?_)
    have hyn := (G.nbr x ⟨1, hD⟩).isLt
    rcases mod_cases_two (a := x.val + (n - 1)) (m := n) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      omega

/-- **W6**: on an oriented ring, `G − g` is connected. -/
theorem ring_reach {G : PortGraph (Fin n) D} (hr : OrientedRing G) {g x y : Fin n} (hx : x ≠ g)
    (hy : y ≠ g) : Reach G g x y := by
  have hn := hr.1
  have hgn := g.isLt
  obtain ⟨s, hsn, hs⟩ : ∃ s, s < n ∧ (s = g.val + 1 ∨ (s = 0 ∧ g.val + 1 = n)) := by
    by_cases h : g.val + 1 < n
    · exact ⟨g.val + 1, h, .inl rfl⟩
    · exact ⟨0, by omega, .inr ⟨rfl, by omega⟩⟩
  have key : ∀ z : Fin n, z ≠ g → Reach G g z ⟨s, hsn⟩ := by
    intro z hz
    have hzn := z.isLt
    by_cases hzs : s ≤ z.val
    · exact ring_reach_to hr hsn hs (z.val - s) z hz (.inl ⟨hzs, by omega⟩)
    · exact ring_reach_to hr hsn hs (z.val + n - s) z hz (.inr ⟨by omega, by omega⟩)
  exact Relation.ReflTransGen.trans (key x hx) (reach_symm (key y hy))

/-- **W6**: on an oriented ring the targets `home` and `any` coincide (and `none` is `home`). -/
theorem ring_target_home_iff_any {G : PortGraph (Fin n) D} (hr : OrientedRing G) {g h : Fin n}
    (hgh : h ≠ g) (V : Fin n → Prop) :
    GoalMet (some .home) G g h V ↔ GoalMet (some .any) G g h V := by
  show (∀ v, Reach G g h v → V v) ↔ ∃ u, u ≠ g ∧ ∀ v, Reach G g u v → V v
  constructor
  · intro H
    exact ⟨h, hgh, H⟩
  · rintro ⟨u, hu, H⟩ v hv
    exact H v (ring_reach hr hu (reach_ne hv hgh))

theorem goalMet_none_iff_home {G : PortGraph (Fin n) D} {g h : Fin n} (V : Fin n → Prop) :
    GoalMet none G g h V ↔ GoalMet (some .home) G g h V := Iff.rfl

/-! ## W1: non-vacuity -/

/-- The oriented ring on three nodes. -/
def ring3Nbr : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![2, 0], ![0, 1]]

/-- The path `0 - 1 - 2` (node 1: port 0 to 2, port 1 to 0). -/
def path3Nbr : Fin 3 → Fin 2 → Fin 3 := ![![1, 1], ![2, 0], ![1, 1]]
def path3Deg : Fin 3 → ℕ := ![1, 2, 1]
def path3Rev : Fin 3 → Fin 2 → Fin 2 := ![![1, 0], ![0, 0], ![0, 0]]

def ring3 : PortGraph (Fin 3) 2 where
  degree _ := 2
  degree_le _ := le_refl 2
  nbr := ring3Nbr
  nbr_inj := by unfold ring3Nbr; decide
  rev _ p := ![1, 0] p
  rev_valid _ _ _ := Fin.isLt _
  rev_spec := by unfold ring3Nbr; decide

def path3 : PortGraph (Fin 3) 2 where
  degree := path3Deg
  degree_le := by unfold path3Deg; decide
  nbr := path3Nbr
  nbr_inj := by unfold path3Nbr path3Deg; decide
  rev := path3Rev
  rev_valid := by unfold path3Nbr path3Deg path3Rev; decide
  rev_spec := by unfold path3Nbr path3Deg path3Rev; decide

theorem ring3_noLoops : NoLoops ring3 := by
  unfold NoLoops ring3 ring3Nbr; decide

theorem path3_noLoops : NoLoops path3 := by
  unfold NoLoops path3 path3Nbr path3Deg; decide

theorem ring3_oriented : OrientedRing ring3 := by
  unfold OrientedRing ring3 ring3Nbr; decide

theorem path3_tree : TreeShaped path3 := by
  unfold TreeShaped path3 path3Deg; decide

theorem ring3_connected : PConnected ring3 := by
  have a : ∀ x y : Fin 3, x ≠ y → Papers.BlackHoleModel.Adj ring3 x y := by
    unfold Papers.BlackHoleModel.Adj ring3 ring3Nbr; decide
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact .refl
  · exact .single (a x y hxy)

theorem path3_connected : PConnected path3 := by
  have a : ∀ x y : Fin 3, (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      Papers.BlackHoleModel.Adj path3 x y := by
    unfold Papers.BlackHoleModel.Adj path3 path3Nbr path3Deg; decide
  intro x y
  fin_cases x <;> fin_cases y
  all_goals first
    | exact .refl
    | exact .single (a _ _ (by decide))
    | exact .head (a _ 1 (by decide)) (.single (a 1 _ (by decide)))

/-- The instance on three nodes: home 0, hole 2, one agent, no Byzantine agent. -/
def inst3 (G : PortGraph (Fin 3) 2) (hl : NoLoops G) (hc : PConnected G) : GHInst where
  n := 3
  D := 2
  G := G
  noLoops := hl
  connected := hc
  h := 0
  g := 2
  hole_ne_home := by decide
  k := 1
  f := 0
  start _ := 0
  start_safe _ := by decide

/-- The bouncing protocol: port `s mod 2` in round `s` (port 0 from node 0, port 1 back). -/
def bounceP : Proto where
  init _ := 0
  say s := s
  act s _ := (s + 1, ⟨some (s % 2), none, .keep⟩)

/-- One honest move to a safe node. -/
theorem round_honest_go (E : Env n D k) {t : ℕ} {c : Config n k} {i : Fin k} {q : Fin D}
    {y : Fin n} (hB : i ∉ E.B) (ha : c.alive i = true) (hg : c.pos i ≠ E.g)
    (hmv : (E.res t c i).2.move = some q.val) (hp : q.val < E.G.degree (c.pos i))
    (hy : E.G.nbr (c.pos i) q = y) (hyg : y ≠ E.g) :
    (E.round t c).alive i = true ∧ (E.round t c).pos i = y ∧
      (E.round t c).state i = (E.res t c i).1 := by
  have hup : E.up t c i = true := by simp [Env.up, ha, hg]
  have hd : (E.dest t c i).1 = y := by
    simp [Env.dest, hB, hmv, moveTo, hp, hy]
  have hhu : E.honestUp t c i = true := by simp [Env.honestUp, hup, hB]
  refine ⟨?_, ?_, ?_⟩
  · simp [Env.round, hup, hd, hyg]
  · simp [Env.round, hup, hd]
  · simp [Env.round, hhu]

/-- The environment of the bouncing run. -/
def bE (G : PortGraph (Fin 3) 2) (hole : HoleKind) (mk : MarkingKind) (adv : ByzAdv 3 1)
    (ha : HoleAdv) : Env 3 2 1 :=
  ⟨G, 2, hole, mk, bounceP, ∅, adv, ha⟩

theorem bounce_run (G : PortGraph (Fin 3) 2) (hd0 : 1 ≤ G.degree 0) (hd1 : 2 ≤ G.degree 1)
    (e0 : G.nbr 0 0 = 1) (e1 : G.nbr 1 1 = 0) (hole : HoleKind) (mk : MarkingKind)
    (adv : ByzAdv 3 1) (ha : HoleAdv) (c0 : Config 3 1)
    (h0 : c0.alive 0 = true ∧ c0.pos 0 = 0 ∧ c0.state 0 = 0) :
    ∀ t, ((bE G hole mk adv ha).run c0 t).alive 0 = true ∧
      (((bE G hole mk adv ha).run c0 t).pos 0).val = t % 2 ∧
      ((bE G hole mk adv ha).run c0 t).state 0 = t
  | 0 => ⟨h0.1, by show (c0.pos 0).val = 0 % 2; rw [h0.2.1]; rfl, h0.2.2⟩
  | t + 1 => by
    obtain ⟨ha', hp', hs'⟩ := bounce_run G hd0 hd1 e0 e1 hole mk adv ha c0 h0 t
    have hres : (bE G hole mk adv ha).res t ((bE G hole mk adv ha).run c0 t) 0 =
        (t + 1, ⟨some (t % 2), none, .keep⟩) := by
      unfold Env.res
      rw [hs']
      rfl
    have hB : (0 : Fin 1) ∉ (bE G hole mk adv ha).B := by simp [bE]
    rw [Env.run_succ]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have hpos : ((bE G hole mk adv ha).run c0 t).pos 0 = 0 := Fin.ext (by rw [hp', h]; rfl)
      obtain ⟨r1, r2, r3⟩ := round_honest_go (bE G hole mk adv ha) (q := 0) (y := 1) hB ha'
        (by rw [hpos]; show (0 : Fin 3) ≠ 2; decide) (by rw [hres, h]; rfl)
        (by rw [hpos]; exact hd0) (by rw [hpos]; exact e0) (by show (1 : Fin 3) ≠ 2; decide)
      refine ⟨r1, ?_, ?_⟩
      · rw [r2]
        show 1 = (t + 1) % 2
        omega
      · rw [r3, hres]
    · have hpos : ((bE G hole mk adv ha).run c0 t).pos 0 = 1 := Fin.ext (by rw [hp', h]; rfl)
      obtain ⟨r1, r2, r3⟩ := round_honest_go (bE G hole mk adv ha) (q := 1) (y := 0) hB ha'
        (by rw [hpos]; show (1 : Fin 3) ≠ 2; decide) (by rw [hres, h]; rfl)
        (by rw [hpos]; exact hd1) (by rw [hpos]; exact e1) (by show (0 : Fin 3) ≠ 2; decide)
      refine ⟨r1, ?_, ?_⟩
      · rw [r2]
        show 0 = (t + 1) % 2
        omega
      · rw [r3, hres]

theorem bounce_visits (G : PortGraph (Fin 3) 2) (hd0 : 1 ≤ G.degree 0) (hd1 : 2 ≤ G.degree 1)
    (e0 : G.nbr 0 0 = 1) (e1 : G.nbr 1 1 = 0) (hole : HoleKind) (mk : MarkingKind)
    (adv : ByzAdv 3 1) (ha : HoleAdv) (c0 : Config 3 1)
    (h0 : c0.alive 0 = true ∧ c0.pos 0 = 0 ∧ c0.state 0 = 0) (v : Fin 3) (hv : v ≠ 2) :
    VisitedIO ((bE G hole mk adv ha).run c0) ∅ v := by
  intro T
  have R := bounce_run G hd0 hd1 e0 e1 hole mk adv ha c0 h0
  fin_cases v
  · refine ⟨2 * T, by omega, 0, by simp, (R (2 * T)).1, Fin.ext ?_⟩
    rw [(R (2 * T)).2.1]
    show 2 * T % 2 = 0
    omega
  · refine ⟨2 * T + 1, by omega, 0, by simp, (R (2 * T + 1)).1, Fin.ext ?_⟩
    rw [(R (2 * T + 1)).2.1]
    show (2 * T + 1) % 2 = 1
    omega
  · exact absurd rfl hv

theorem goalMet_of_all {tg : Option TargetKind} {G : PortGraph (Fin n) D} {g h : Fin n}
    {V : Fin n → Prop} (hgh : h ≠ g) (hV : ∀ v, v ≠ g → V v) : GoalMet tg G g h V := by
  rcases tg with _ | ⟨_ | _⟩
  · exact fun v hr => hV v (reach_ne hr hgh)
  · exact fun v hr => hV v (reach_ne hr hgh)
  · exact ⟨h, hgh, fun v hr => hV v (reach_ne hr hgh)⟩

/-- **W1**: on the three-node instance (hole 2, home 0), one agent bouncing on the safe edge
`{0, 1}` explores perpetually against every hole adversary, every marking, pebble supply and
target. -/
theorem solves_inst3 (axes : GHAxes) (G : PortGraph (Fin 3) 2) (hl : NoLoops G)
    (hc : PConnected G) (hd0 : 1 ≤ G.degree 0) (hd1 : 2 ≤ G.degree 1) (e0 : G.nbr 0 0 = 1)
    (e1 : G.nbr 1 1 = 0) : SolvesW axes bounceP (inst3 G hl hc) := by
  intro ha B adv hB
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hB)
  subst hB0
  refine goalMet_of_all (show (0 : Fin 3) ≠ 2 by decide) fun v hv => ?_
  exact bounce_visits G hd0 hd1 e0 e1 axes.hole axes.marking adv ha
    (initConfig axes.marking axes.pebbles bounceP 0 fun _ => 0) ⟨rfl, rfl, rfl⟩ v hv

theorem topoFits_ring3 (tp : Topology) (h : tp ≠ .tree) : TopoFits tp ring3 := by
  cases tp
  · exact ring3_oriented
  · exact absurd rfl h
  · trivial

/-- **W1 on the model**: every variant has an algorithm with one agent that solves an admitted
instance (the model is not vacuous, and the goal is reachable). -/
theorem nonvacuous (axes : GHAxes) (goal : GHGoal) :
    ∃ alg w, (assemble axes goal).admits alg w ∧ (assemble axes goal).Solves alg w ∧
      (assemble axes goal).agents alg = 1 := by
  by_cases ht : axes.topology = .tree
  · refine ⟨(⟨3, 1, 0, bounceP⟩ : GHAlgo),
      (⟨inst3 path3 path3_noLoops path3_connected, ?_⟩ : {w : GHInst // Fits axes w}),
      admits_iff.2 ⟨rfl, fun _ => rfl, fun _ => rfl⟩, solves_iff.2 ?_, rfl⟩
    · exact ⟨by rw [ht]; exact path3_tree, fun _ => rfl, fun _ _ => rfl⟩
    · exact solves_inst3 axes path3 _ _ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨(⟨3, 1, 0, bounceP⟩ : GHAlgo),
      (⟨inst3 ring3 ring3_noLoops ring3_connected, ?_⟩ : {w : GHInst // Fits axes w}),
      admits_iff.2 ⟨rfl, fun _ => rfl, fun _ => rfl⟩, solves_iff.2 ?_, rfl⟩
    · exact ⟨topoFits_ring3 _ ht, fun _ => rfl, fun _ _ => rfl⟩
    · exact solves_inst3 axes ring3 _ _ (by decide) (by decide) (by decide) (by decide)

/-! ## The 15 survey variants (the generator route, for the coordinator's 2b) -/

def axes_ring_whiteboards : GHAxes :=
  ⟨.ring, .byzantine, .none, .size, .whiteboards, .rooted, none, .none⟩
def axes_ring_whiteboards_scattered : GHAxes :=
  ⟨.ring, .byzantine, .none, .size, .whiteboards, .arbitrary, none, .none⟩
def axes_ring_pebbles : GHAxes :=
  ⟨.ring, .byzantine, .none, .size, .tokens, .rooted, none, .homeTotal 2⟩
def axes_ring_pebbles_scattered : GHAxes :=
  ⟨.ring, .byzantine, .none, .size, .tokens, .arbitrary, none, .perAgent 1⟩
def axes_ring_f2f : GHAxes :=
  ⟨.ring, .byzantine, .none, .size, .none, .rooted, none, .none⟩
def axes_ring_f2f_unknown : GHAxes :=
  ⟨.ring, .byzantine, .none, .unknown, .none, .rooted, none, .none⟩
def axes_ring_whiteboards_unknown : GHAxes :=
  ⟨.ring, .grayErasing, .none, .unknown, .whiteboards, .rooted, none, .none⟩
def axes_ring_byzantine_whiteboards : GHAxes :=
  ⟨.ring, .grayErasing, .weakByzantine, .size, .whiteboards, .rooted, none, .none⟩
def axes_ring_byzantine_whiteboards_unknown : GHAxes :=
  ⟨.ring, .grayErasing, .weakByzantine, .unknown, .whiteboards, .rooted, none, .none⟩
def axes_ring_byzantine_f2f : GHAxes :=
  ⟨.ring, .byzantine, .weakByzantine, .size, .none, .rooted, none, .none⟩
def axes_ring_byzantine_f2f_unknown : GHAxes :=
  ⟨.ring, .byzantine, .weakByzantine, .unknown, .none, .rooted, none, .none⟩
def axes_tree_any : GHAxes :=
  ⟨.tree, .byzantine, .none, .unknown, .none, .rooted, some .any, .none⟩
def axes_tree_home : GHAxes :=
  ⟨.tree, .byzantine, .none, .unknown, .none, .rooted, some .home, .none⟩
def axes_graph_home : GHAxes :=
  ⟨.arbitrary, .byzantine, .none, .unknown, .none, .rooted, some .home, .none⟩
def axes_graph_black_hole : GHAxes :=
  ⟨.arbitrary, .blackHole, .none, .unknown, .none, .rooted, some .home, .none⟩

theorem axes_ring_whiteboards_assumptions : axesToAssumptions axes_ring_whiteboards =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_whiteboards_scattered_assumptions :
    axesToAssumptions axes_ring_whiteboards_scattered =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "arbitrary"), ("knowledge", "n"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_pebbles_assumptions : axesToAssumptions axes_ring_pebbles =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "tokens"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_pebbles_scattered_assumptions : axesToAssumptions axes_ring_pebbles_scattered =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "arbitrary"), ("knowledge", "n"), ("marking", "tokens"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_f2f_assumptions : axesToAssumptions axes_ring_f2f =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_f2f_unknown_assumptions : axesToAssumptions axes_ring_f2f_unknown =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_whiteboards_unknown_assumptions :
    axesToAssumptions axes_ring_whiteboards_unknown =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_byzantine_whiteboards_assumptions :
    axesToAssumptions axes_ring_byzantine_whiteboards =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_byzantine_whiteboards_unknown_assumptions :
    axesToAssumptions axes_ring_byzantine_whiteboards_unknown =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_byzantine_f2f_assumptions : axesToAssumptions axes_ring_byzantine_f2f =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_ring_byzantine_f2f_unknown_assumptions :
    axesToAssumptions axes_ring_byzantine_f2f_unknown =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")] := rfl
theorem axes_tree_any_assumptions : axesToAssumptions axes_tree_any =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "any"), ("timing", "sync"), ("topology", "tree")] := rfl
theorem axes_tree_home_assumptions : axesToAssumptions axes_tree_home =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "tree")] := rfl
theorem axes_graph_home_assumptions : axesToAssumptions axes_graph_home =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "arbitrary")] := rfl
theorem axes_graph_black_hole_assumptions : axesToAssumptions axes_graph_black_hole =
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "black-hole"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "arbitrary")] := rfl

end MobilityMatters.Assemble.GrayHole
