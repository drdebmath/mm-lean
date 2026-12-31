module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# The synchronous black-hole engine with weakly Byzantine agents (`black-hole-search`, faults `weak-byzantine`)

A sibling assembler of `Assemble/BlackHole.lean` (which is not edited) for the variants
`byzantine` (map, face-to-face) and `byzantine-whiteboards` (no map, whiteboards) of
[DiLuna2025Byzantine] (DL25).  Task #343, Step-1 contract of 4 Dec 2026 (M1-M7, S1-S4) as approved
by the coordinator ruling of 6 Dec 2026 (Q1 adversary-ordered serialisation, Q2 Byzantine agents
may hide, Q3 `f` in the instance, Q4 no result row here).  Where the source is silent the reading
that favours the adversary is taken (ruling): both survey rows are upper bounds.

## Semantics

* **M1 instances** (`ByzInst`).  A port-labelled undirected simple graph `G` on `Fin n` with port
  bound `D` (DL25 §II.A p.354: "undirected, anonymous, port-labeled graph"), a home base `h`,
  connected (`PConnected`), and the adversary's budget `f`.  The black hole `b ≠ h` is quantified
  in the goal together with `ConnectedAvoiding G b` (DL25 §II.E p.355: G − {BH} needs to be
  connected); 2-connectivity (engine finding E7) is **not** assumed.  Every instance is admitted.
* **M2 algorithms.**  `map` (`MapAlgo`): a protocol for every instance (the agents know `G`, `h`,
  `f`).  `none` (`NoneAlgo`): a protocol for every `n`, port bound `D` and `f` (E4: the port bound
  is known; lower bounds then hold against agents that know `D`).  The team `k` is constant per
  algorithm (E9: rows are stated per class `f`).  States and messages are unbounded `ℕ` (E2).
* **M3 agents and the adversary.**  `k` agents with identifiers `0, …, k-1` (E3) start at `h`
  (DL25 §II.B p.354: "All k agents are initially located at the same node").  The adversary picks
  `B : Finset (Fin k)` with `B.card ≤ f` and an `Adversary`: for every round and configuration
  (full information), each Byzantine agent's message to each of its mates (`say`, indexed by
  sender and recipient, so a Byzantine agent may tell different mates different things), whiteboard entry
  (`write`) and move (`move`), and the serialisation order of every board (`order`).  Byzantine
  agents move along edges only, never terminate, and are **immune** to the black hole (DL25 §II.C
  p.354: "Byzantine agents can safely enter and exit the black hole without being eliminated").
  **Weak** Byzantine: every message and every board entry carries the author's true identifier
  (§II.D.1 p.354: "a Byzantine agent cannot change its unique ID"; §II.D.2: "a Byzantine agent
  cannot falsify its ID while writing on the whiteboard"); only the content is chosen.
* **M4 round** (`bround`, Write-Read-Move, DL25 §II.D.2 p.354).  (W) every active agent at `x`
  appends at most one entry `(id, msg)` (good agents: `BProto.write`, Byzantine: `adv.write`);
  the round's entries at `x` are serialised in the order `adv.order t c x` (**ruling Q1**: the
  source says only "These messages are then serialized by the whiteboard, which assigns them a
  total order"); nothing is erased ("cannot erase or modify messages left by other agents").
  (R) a good agent reads the degree, its entry port, the whole board after this round's writes,
  and `mates`, the `(id, message)` of the other active agents at its node, in identifier order.
  **Ruling Q2**: §II.D.1 p.354 says only "agents can directly communicate with each other only
  when they are co-located at the same node"; it does not say that the presence of a co-located
  agent is physically visible, so a Byzantine agent with `adv.say … = none` is silent **and**
  absent from `mates` (`byz_hidden`); good active agents always appear (`good_in_mates`).
  **Equivocation** (ruling of 6 Dec 2026): §II.D.1 does not say that a face-to-face message is
  heard by every agent at the node, so the adversary chooses the Byzantine message per recipient,
  `adv.say t c j i` (sender `j`, recipient `i`); a Byzantine agent may show itself to some mates
  only and tell different mates different things.  Good agents keep the single broadcast
  `BProto.say`: every co-located good mate hears the same message.
  Terminated agents are not shown (E8 analogue).  (M) a good agent acts with `BProto.act`:
  `wait`, `go p` (an invalid port stays), or `stop out`; a good agent entering `b` is dead.
  With marking `none` the boards stay empty (communication through `mates` only).
* **M5 goal** (`BSolved`, DL25 §II.E p.355: "at least one good agent survives and all surviving
  good agents are aware of the location of the black hole", locating = identifying every link
  incident to the black hole, §I p.353).  Some good agent is not dead, and every good agent that
  is not dead has terminated with an output `out`, a list of port paths from its node, such that
  (`Locates`) every path ends at `b` and its proper prefixes avoid `b`, and every edge `(u, p)`
  into `b` is named: some `q' ++ [p] ∈ out` with `q'` leading to `u`.  `BSolves`: for every `B`
  with `B.card ≤ f` and every adversary, some round is solved.
* **M6 time** = rounds: `RoundBound … m` (every admissible `b`, `B`, adversary solved by round
  `m`), `cost` = the least such `m`, `0` when there is none (the convention of `BlackHole.cost`).
* **M7 model** `assemble axes goal`, axes `knowledge ∈ {none, map}`, `marking ∈ {none,
  whiteboards}`; timing `sync`, topology `arbitrary`, faults `weak-byzantine`, appearance
  `initial`, direction `undirected`, dynamics `static` are fixed.

## Deviations and limits (for MODEL_NOTES)

The adversary is full-information and adaptive; the protocols are deterministic.  `none` agents
know `n`, `D` and `f` (E4; the source's algorithms use `f`).  Memory and message size are not
counted (E2).  The goal is per edge (M5), for both variants.  Byzantine agents may equivocate face
to face (per-recipient messages; good agents broadcast).  `SolvesAt` quantifies over the
admissible black holes `b ≠ h` with `G − b` connected, so it holds vacuously on an instance with
no admissible black hole (for example `n = 1`).

## Table: source → Lean name → status

| source | Lean | status |
|---|---|---|
| DL25 §II.A p.354 graph; §II.E p.355 G − {BH} connected | `ByzInst`, `PConnected`, `ConnectedAvoiding` | DEFINED |
| DL25 §II.B-C p.354 agents, Byzantine immunity | `Adversary`, `bmove`, `afterB` | DEFINED |
| DL25 §II.D p.354 local communication, authenticated Write-Read-Move boards | `mates`, `entriesAt`, `newBoard`, `bview`, `bround`, `brun` | DEFINED |
| DL25 §II.E p.355 goal | `Locates`, `BSolved`, `BSolves`, `RoundBound` | DEFINED |
| the model of a variant | `assemble`, `assemble_assumptions` | DEFINED, PROVED (rfl) |
| S1 Byzantine agents survive the black hole and never stop | `byz_immune`, `byz_here`, `byz_here_run`; contrast `good_enters_bh` | PROVED |
| S2 the budget bites: `k ≤ f` agents solve nothing | `no_good_no_solve`, `no_solve_of_team_le` | PROVED |
| S3 non-vacuity: on the two-node instance `f + 1` agents solve, for every `f`, both knowledge levels | `stop_solves`, `solvesAt_nonvacuous`, `twoG_avoid` | PROVED |
| S4 Byzantine entries are written under their own id; entries and mates are authenticated; Byzantine agents may hide from (and equivocate to) chosen mates | `byz_write_mem`, `board_auth`, `board_prefix`, `mates_auth`, `good_in_mates`, `byz_hidden`, `byz_shown` | PROVED |

No survey row is stated here (ruling Q4): the rows (DL25 Thm 2-4) are follow-up tasks and the
generator routing is the coordinator's step 2b.

[DiLuna2025Byzantine]: G. A. Di Luna, P. Flocchini, N. Santoro et al., Black hole search with
Byzantine agents, 2025, pp. 353-360.
-/

namespace MobilityMatters.Assemble.BlackHoleByzantine

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel (Net net follow NoLoops)

set_option linter.unusedSectionVars false

/-! ## The axes -/

/-- What the agents know: nothing but `n`, `D`, `f` (`none`), or the map. -/
inductive Knowledge where
  | none
  | map
  deriving DecidableEq, Repr

/-- The marking: none (face-to-face only) or authenticated whiteboards. -/
inductive Marking where
  | none
  | whiteboards
  deriving DecidableEq, Repr

/-- The **axes** of a weak-Byzantine variant. -/
structure ByzAxes where
  knowledge : Knowledge
  marking : Marking

/-- The goal of the Byzantine variants (M5).  The structure only names it. -/
structure ByzGoal where
  locatesEdges : Unit := ()

/-- The goal. -/
def byzGoal : ByzGoal := {}

/-- The **assumptions** of a variant, in alphabetical order as the survey records them. -/
def axesToAssumptions (axes : ByzAxes) : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"),
    ("faults", "weak-byzantine")] ++
  (match axes.knowledge with | .none => [] | .map => [("knowledge", "map")]) ++
  (match axes.marking with | .none => [] | .whiteboards => [("marking", "whiteboards")]) ++
  [("timing", "sync")]

/-! ## Agents, views, configurations -/

/-- The status of an agent: active, destroyed, or terminated with a list of port paths. -/
inductive BStatus (D : ℕ) where
  | here
  | dead
  | done (out : List (List (Fin D)))
  deriving DecidableEq

/-- The action of a good agent. -/
inductive BAction (D : ℕ) where
  | wait
  | go (p : Fin D)
  | stop (out : List (List (Fin D)))

/-- What a good agent reads in a round. -/
structure BView (M : Type*) (D : ℕ) where
  /-- the degree of the node -/
  deg : ℕ
  /-- the entry port -/
  entry : Option (Fin D)
  /-- the whiteboard after this round's writes: `(author id, message)`, in serialisation order -/
  board : List (ℕ × M)
  /-- the `(id, message)` of the other present agents at the node, by identifier -/
  mates : List (ℕ × M)

/-- A protocol of the good agents.  `say` and `write` see the degree and the entry port. -/
structure BProto (S M : Type*) (D : ℕ) where
  init : ℕ → S
  say : S → ℕ → Option (Fin D) → M
  write : S → ℕ → Option (Fin D) → Option M
  act : S → BView M D → S × BAction D

/-- A configuration. -/
structure BConfig (V S M : Type*) (D k : ℕ) where
  pos : Fin k → V
  status : Fin k → BStatus D
  entry : Fin k → Option (Fin D)
  state : Fin k → S
  board : V → List (ℕ × M)

/-- The adversary's strategy for the Byzantine agents, full information. -/
structure Adversary (V S M : Type*) (D k : ℕ) where
  /-- the message of the Byzantine agent `j` (sender) to the mate `i` (recipient), `say t c j i`;
  `none`: silent and absent for that recipient (equivocation allowed) -/
  say : ℕ → BConfig V S M D k → Fin k → Fin k → Option M
  /-- the whiteboard entry of a Byzantine agent -/
  write : ℕ → BConfig V S M D k → Fin k → Option M
  /-- the move of a Byzantine agent (`none`: wait) -/
  move : ℕ → BConfig V S M D k → Fin k → Option (Fin D)
  /-- the serialisation order of the round's entries at each node (ruling Q1) -/
  order : ℕ → BConfig V S M D k → V → Equiv.Perm (Fin k)

variable {V : Type*} [DecidableEq V] {S M : Type*} {D k : ℕ}

/-- The idle adversary. -/
def advIdle : Adversary V S M D k :=
  ⟨fun _ _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ => Equiv.refl _⟩

/-- The initial configuration: everybody at `h`, empty boards. -/
def binit (P : BProto S M D) (h : V) : BConfig V S M D k where
  pos := fun _ => h
  status := fun _ => .here
  entry := fun _ => none
  state := fun i => P.init i.val
  board := fun _ => []

/-- The message of agent `i` to the mate `r`.  A Byzantine agent chooses it per recipient; a good
agent broadcasts the same `BProto.say` message to every mate. -/
def sayOf (G : PortGraph V D) (P : BProto S M D) (B : Finset (Fin k)) (adv : Adversary V S M D k)
    (t : ℕ) (c : BConfig V S M D k) (i r : Fin k) : Option M :=
  if i ∈ B then adv.say t c i r else some (P.say (c.state i) (G.degree (c.pos i)) (c.entry i))

/-- The whiteboard entry of an agent. -/
def writeOf (G : PortGraph V D) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (i : Fin k) : Option M :=
  if i ∈ B then adv.write t c i else P.write (c.state i) (G.degree (c.pos i)) (c.entry i)

/-- The entries appended at `x` in this round, in the adversary's order, under true ids. -/
def entriesAt (G : PortGraph V D) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (x : V) : List (ℕ × M) :=
  ((List.finRange k).map (adv.order t c x)).filterMap fun i =>
    if c.status i = .here ∧ c.pos i = x then
      (writeOf G P B adv t c i).map fun m => (i.val, m)
    else none

/-- The board of `x` after the writes of the round (append-only). -/
def newBoard (G : PortGraph V D) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (x : V) : List (ℕ × M) :=
  if mk = .whiteboards then c.board x ++ entriesAt G P B adv t c x else c.board x

/-- The `(id, message)` of the other present agents at the node of `i`. -/
def mates (G : PortGraph V D) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (i : Fin k) : List (ℕ × M) :=
  (List.finRange k).filterMap fun j =>
    if j ≠ i ∧ c.status j = .here ∧ c.pos j = c.pos i then
      (sayOf G P B adv t c j i).map fun m => (j.val, m)
    else none

/-- The view of a good agent. -/
def bview (G : PortGraph V D) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (i : Fin k) : BView M D :=
  ⟨G.degree (c.pos i), c.entry i, newBoard G mk P B adv t c (c.pos i), mates G P B adv t c i⟩

/-- The result of a good agent's rule. -/
def gres (G : PortGraph V D) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (i : Fin k) : S × BAction D :=
  P.act (c.state i) (bview G mk P B adv t c i)

/-- The effect of a good agent's action at `x` entered through `e`. -/
def afterG (G : PortGraph V D) (b x : V) (e : Option (Fin D)) :
    BAction D → V × Option (Fin D) × BStatus D
  | .wait => (x, e, .here)
  | .go p =>
    if p.val < G.degree x then
      (G.nbr x p, some (G.rev x p), if G.nbr x p = b then .dead else .here)
    else (x, e, .here)
  | .stop out => (x, e, .done out)

/-- The effect of a Byzantine move (never destroyed). -/
def afterB (G : PortGraph V D) (x : V) (e : Option (Fin D)) : Option (Fin D) → V × Option (Fin D)
  | none => (x, e)
  | some p => if p.val < G.degree x then (G.nbr x p, some (G.rev x p)) else (x, e)

/-- The move of every agent in a round. -/
def bmove (G : PortGraph V D) (b : V) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) (i : Fin k) :
    V × Option (Fin D) × BStatus D :=
  if c.status i = .here then
    if i ∈ B then
      ((afterB G (c.pos i) (c.entry i) (adv.move t c i)).1,
        (afterB G (c.pos i) (c.entry i) (adv.move t c i)).2, .here)
    else afterG G b (c.pos i) (c.entry i) (gres G mk P B adv t c i).2
  else (c.pos i, c.entry i, c.status i)

/-- One synchronous round (Write-Read-Move). -/
def bround (G : PortGraph V D) (b : V) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) (t : ℕ) (c : BConfig V S M D k) : BConfig V S M D k where
  pos := fun i => (bmove G b mk P B adv t c i).1
  entry := fun i => (bmove G b mk P B adv t c i).2.1
  status := fun i => (bmove G b mk P B adv t c i).2.2
  state := fun i =>
    if c.status i = .here ∧ i ∉ B then (gres G mk P B adv t c i).1 else c.state i
  board := newBoard G mk P B adv t c

/-- The synchronous execution against `B` and `adv`. -/
def brun (G : PortGraph V D) (b h : V) (mk : Marking) (P : BProto S M D) (B : Finset (Fin k))
    (adv : Adversary V S M D k) : ℕ → BConfig V S M D k
  | 0 => binit P h
  | t + 1 => bround G b mk P B adv t (brun G b h mk P B adv t)

/-! ## The goal (M5) and time (M6) -/

/-- The graph is connected. -/
def PConnected (G : PortGraph V D) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (Papers.BlackHoleModel.Adj G) x y

/-- The graph without `b` is connected. -/
def ConnectedAvoiding (G : PortGraph V D) (b : V) : Prop :=
  ∀ x y : V, x ≠ b → y ≠ b →
    Relation.ReflTransGen (fun a c => a ≠ b ∧ c ≠ b ∧ Papers.BlackHoleModel.Adj G a c) x y

/-- The output `out` at `x` locates the black hole `b`: every path ends at `b` and avoids it
before, and every edge into `b` is named. -/
def Locates (G : PortGraph V D) (b x : V) (out : List (List (Fin D))) : Prop :=
  (∀ q ∈ out, follow (net G) x q = some b ∧ ∀ j < q.length, follow (net G) x (q.take j) ≠ some b) ∧
  ∀ (u : V) (p : Fin D), p.val < G.degree u → u ≠ b → G.nbr u p = b →
    ∃ q', q' ++ [p] ∈ out ∧ follow (net G) x q' = some u

/-- Solved: some good agent is not dead, and every good agent that is not dead has terminated
with an output locating the black hole. -/
def BSolved (G : PortGraph V D) (b : V) (B : Finset (Fin k)) (c : BConfig V S M D k) : Prop :=
  (∃ i, i ∉ B ∧ c.status i ≠ .dead) ∧
  ∀ i, i ∉ B → c.status i ≠ .dead → ∃ out, c.status i = .done out ∧ Locates G b (c.pos i) out

/-- The protocol with `k` agents solves `(G, h, b)` against at most `f` Byzantine agents. -/
def BSolves (G : PortGraph V D) (h b : V) (mk : Marking) (P : BProto S M D) (k f : ℕ) : Prop :=
  0 < k ∧ ∀ (B : Finset (Fin k)) (adv : Adversary V S M D k), B.card ≤ f →
    ∃ T, BSolved G b B (brun G b h mk P B adv T)

/-- `m` bounds the rounds, uniformly in the black hole, the Byzantine set and the adversary. -/
def RoundBound (G : PortGraph V D) (h : V) (mk : Marking) (P : BProto S M D) (k f m : ℕ) :
    Prop :=
  ∀ b, b ≠ h → ConnectedAvoiding G b → ∀ (B : Finset (Fin k)) (adv : Adversary V S M D k),
    B.card ≤ f → ∃ T, T ≤ m ∧ BSolved G b B (brun G b h mk P B adv T)

/-! ## Instances, algorithms and the model (M1, M2, M7) -/

/-- An instance: a connected simple port graph, a home base, the Byzantine budget `f`. -/
structure ByzInst where
  n : ℕ
  D : ℕ
  G : PortGraph (Fin n) D
  h : Fin n
  noLoops : NoLoops G
  connected : PConnected G
  f : ℕ

/-- An algorithm with a map: a protocol for every instance, a team. -/
structure MapAlgo where
  P : (w : ByzInst) → BProto ℕ ℕ w.D
  k : ℕ

/-- An algorithm without a map: a protocol for every `n`, port bound `D` and `f`, a team. -/
structure NoneAlgo where
  P : ℕ → (D : ℕ) → ℕ → BProto ℕ ℕ D
  k : ℕ

/-- The algorithms of a knowledge level. -/
def AlgoOf : Knowledge → Type
  | .none => NoneAlgo
  | .map => MapAlgo

/-- The protocol an algorithm runs on an instance. -/
def protoOf : (kn : Knowledge) → AlgoOf kn → (w : ByzInst) → BProto ℕ ℕ w.D
  | .none, alg, w => (alg : NoneAlgo).P w.n w.D w.f
  | .map, alg, w => (alg : MapAlgo).P w

/-- The team of an algorithm. -/
def teamOf : (kn : Knowledge) → AlgoOf kn → ℕ
  | .none, alg => (alg : NoneAlgo).k
  | .map, alg => (alg : MapAlgo).k

/-- The algorithm solves the instance: wherever the black hole is (`b ≠ h`, `G − b`
connected).  Vacuous on an instance with no admissible black hole (for example `n = 1`). -/
def SolvesAt (axes : ByzAxes) (alg : AlgoOf axes.knowledge) (w : ByzInst) : Prop :=
  ∀ b, b ≠ w.h → ConnectedAvoiding w.G b →
    BSolves w.G w.h b axes.marking (protoOf axes.knowledge alg w) (teamOf axes.knowledge alg) w.f

/-- `m` bounds the rounds of the algorithm on the instance. -/
def CostBound (axes : ByzAxes) (alg : AlgoOf axes.knowledge) (w : ByzInst) (m : ℕ) : Prop :=
  RoundBound w.G w.h axes.marking (protoOf axes.knowledge alg w) (teamOf axes.knowledge alg) w.f m

/-- The time: the least uniform round bound, `0` when there is none. -/
noncomputable def cost (axes : ByzAxes) (alg : AlgoOf axes.knowledge) (w : ByzInst) : ℕ := by
  classical
  exact if h : ∃ m, CostBound axes alg w m then Nat.find h else 0

/-- The time is at most any uniform bound. -/
theorem cost_le (axes : ByzAxes) (alg : AlgoOf axes.knowledge) (w : ByzInst) (m : ℕ)
    (hm : CostBound axes alg w m) : cost axes alg w ≤ m := by
  classical
  unfold cost
  split_ifs with h1
  · exact Nat.find_min' h1 hm
  · exact absurd ⟨m, hm⟩ h1

/-- **The model of a weak-Byzantine variant of `black-hole-search`.** -/
noncomputable def assemble (axes : ByzAxes) (_goal : ByzGoal) : Model where
  assumptions := axesToAssumptions axes
  World := ByzInst
  Algo := AlgoOf axes.knowledge
  goal alg w := SolvesAt axes alg w
  Solves alg w := SolvesAt axes alg w
  admits _ _ := True
  timeBounded alg w := ∃ m, CostBound axes alg w m
  team _ := 0
  size w := w.n
  edges w := (∑ x, w.G.degree x) / 2
  degree w := Finset.univ.sup w.G.degree
  diameter w := graphDiameter (SimpleGraph.fromRel (Papers.BlackHoleModel.Adj w.G))
  agents alg := teamOf axes.knowledge alg
  colours _ := 0
  bits _ _ := 0
  time alg w := cost axes alg w

/-- The assembled model carries the assumptions of the axes. -/
theorem assemble_assumptions (axes : ByzAxes) (goal : ByzGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

/-! ## S1: Byzantine agents are immune and never stop -/

section Sanity

variable {G : PortGraph V D} {b : V} {mk : Marking} {P : BProto S M D} {B : Finset (Fin k)}
  {adv : Adversary V S M D k} {t : ℕ} {c : BConfig V S M D k} {i : Fin k}

/-- A Byzantine agent stays active. -/
theorem byz_here (hB : i ∈ B) (hi : c.status i = .here) :
    (bround G b mk P B adv t c).status i = .here := by
  simp [bround, bmove, hi, hB]

/-- **S1**: a Byzantine agent that moves into the black hole is not destroyed. -/
theorem byz_immune {p : Fin D} (hB : i ∈ B) (hi : c.status i = .here)
    (hmv : adv.move t c i = some p) (hp : p.val < G.degree (c.pos i))
    (hb : G.nbr (c.pos i) p = b) :
    (bround G b mk P B adv t c).status i = .here ∧ (bround G b mk P B adv t c).pos i = b := by
  simp [bround, bmove, hi, hB, afterB, hmv, hp, hb]

/-- In contrast, a good agent that moves into the black hole is destroyed. -/
theorem good_enters_bh {p : Fin D} (hB : i ∉ B) (hi : c.status i = .here)
    (hact : (gres G mk P B adv t c i).2 = .go p) (hp : p.val < G.degree (c.pos i))
    (hb : G.nbr (c.pos i) p = b) : (bround G b mk P B adv t c).status i = .dead := by
  simp [bround, bmove, hi, hB, hact, afterG, hp, hb]

/-- Byzantine agents are active in every round of every run. -/
theorem byz_here_run {h : V} (hB : i ∈ B) :
    ∀ t, (brun G b h mk P B adv t).status i = .here
  | 0 => rfl
  | t + 1 => byz_here hB (byz_here_run hB t)

/-! ## S4: authenticated boards and mates -/

/-- **S4**: a Byzantine entry is appended to the board under the author's true id. -/
theorem byz_write_mem {m : M} (hmk : mk = .whiteboards) (hB : i ∈ B)
    (hi : c.status i = .here) (hw : adv.write t c i = some m) :
    (i.val, m) ∈ (bround G b mk P B adv t c).board (c.pos i) := by
  have hb : (bround G b mk P B adv t c).board (c.pos i) =
      c.board (c.pos i) ++ entriesAt G P B adv t c (c.pos i) := by
    simp [bround, newBoard, hmk]
  rw [hb]
  refine List.mem_append.2 (Or.inr ?_)
  unfold entriesAt
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_map.2 ⟨(adv.order t c (c.pos i)).symm i, List.mem_finRange _, by simp⟩, ?_⟩
  simp [hi, writeOf, hB, hw]

/-- The boards are append-only. -/
theorem board_prefix (x : V) : c.board x <+: (bround G b mk P B adv t c).board x := by
  simp only [bround, newBoard]
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

/-- **S4**: every board entry is old, or was written in this round under its author's true id
by an active agent at the node. -/
theorem board_auth {x : V} {j : ℕ} {m : M} (hm : (j, m) ∈ (bround G b mk P B adv t c).board x) :
    (j, m) ∈ c.board x ∨ ∃ i : Fin k, i.val = j ∧ c.status i = .here ∧ c.pos i = x ∧
      writeOf G P B adv t c i = some m := by
  by_cases hmk : mk = .whiteboards
  · have hb : (bround G b mk P B adv t c).board x = c.board x ++ entriesAt G P B adv t c x := by
      simp [bround, newBoard, hmk]
    rw [hb, List.mem_append] at hm
    rcases hm with hm | hm
    · exact .inl hm
    · right
      unfold entriesAt at hm
      obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hm
      by_cases hc : c.status i = .here ∧ c.pos i = x
      · simp only [hc, and_self, ite_true] at hi
        cases hw : writeOf G P B adv t c i with
        | none => rw [hw] at hi; cases hi
        | some m' =>
          rw [hw] at hi
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨i, rfl, hc.1, hc.2, hw⟩
      · simp only [hc, ite_false] at hi
        cases hi
  · have hb : (bround G b mk P B adv t c).board x = c.board x := by
      simp [bround, newBoard, hmk]
    rw [hb] at hm
    exact .inl hm

/-- **S4**: every mate entry comes from another active agent at the node, under its true id. -/
theorem mates_auth {j : ℕ} {m : M} (hm : (j, m) ∈ mates G P B adv t c i) :
    ∃ i' : Fin k, i'.val = j ∧ i' ≠ i ∧ c.status i' = .here ∧ c.pos i' = c.pos i ∧
      sayOf G P B adv t c i' i = some m := by
  unfold mates at hm
  obtain ⟨i', -, hi'⟩ := List.mem_filterMap.1 hm
  by_cases hc : i' ≠ i ∧ c.status i' = .here ∧ c.pos i' = c.pos i
  · obtain ⟨hc1, hc2, hc3⟩ := hc
    simp only [ne_eq, hc1, hc2, hc3, not_false_eq_true, and_self, ite_true] at hi'
    cases hs : sayOf G P B adv t c i' i with
    | none => rw [hs] at hi'; cases hi'
    | some m' =>
      rw [hs] at hi'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      exact ⟨i', rfl, hc1, hc2, hc3, hs⟩
  · simp only [hc, ite_false] at hi'
    cases hi'

/-- Good active agents are always seen by their mates, with their protocol message. -/
theorem good_in_mates {j : Fin k} (hj : j ∉ B) (hji : j ≠ i) (hh : c.status j = .here)
    (hp : c.pos j = c.pos i) :
    (j.val, P.say (c.state j) (G.degree (c.pos j)) (c.entry j)) ∈ mates G P B adv t c i := by
  unfold mates
  rw [List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by simp [hji, hh, hp, sayOf, hj]⟩

/-- **Ruling Q2** (per recipient): a Byzantine agent silent towards `i` is absent from the mates
of `i`; it may still show itself to other mates. -/
theorem byz_hidden {j : Fin k} (hjB : j ∈ B) (hs : adv.say t c j i = none) (m : M) :
    (j.val, m) ∉ mates G P B adv t c i := by
  intro hm
  obtain ⟨i', hv, -, -, -, hsay⟩ := mates_auth hm
  have : i' = j := Fin.ext hv
  subst this
  simp [sayOf, hjB, hs] at hsay

/-- **Equivocation**: a Byzantine agent's per-recipient message is what that mate sees, so two
mates of the same node may receive different messages from it (or one may not see it at all). -/
theorem byz_shown {j : Fin k} (hjB : j ∈ B) (hji : j ≠ i) (hh : c.status j = .here)
    (hp : c.pos j = c.pos i) {m : M} (hs : adv.say t c j i = some m) :
    (j.val, m) ∈ mates G P B adv t c i := by
  unfold mates
  rw [List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by simp [hji, hh, hp, sayOf, hjB, hs]⟩

end Sanity

/-! ## S2: with at most `f` agents nothing is solved -/

/-- **S2**: `k ≤ f` agents solve nothing: the adversary makes them all Byzantine. -/
theorem no_good_no_solve {G : PortGraph V D} {h b : V} {mk : Marking} {P : BProto S M D}
    {k f : ℕ} (hk : k ≤ f) : ¬ BSolves G h b mk P k f := by
  rintro ⟨_, hS⟩
  obtain ⟨T, ⟨i, hi, _⟩, _⟩ :=
    hS Finset.univ advIdle (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  exact hi (Finset.mem_univ i)

/-- **S2** on the model: no algorithm with team `≤ f` solves an instance with a possible black
hole. -/
theorem no_solve_of_team_le (axes : ByzAxes) (alg : AlgoOf axes.knowledge) (w : ByzInst)
    (hk : teamOf axes.knowledge alg ≤ w.f) (b : Fin w.n) (hb : b ≠ w.h)
    (hc : ConnectedAvoiding w.G b) : ¬ SolvesAt axes alg w :=
  fun hS => no_good_no_solve hk (hS b hb hc)

/-! ## S3: non-vacuity on the two-node instance -/

/-- The two-node graph: one port at each node. -/
def twoG : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_refl 1
  nbr := fun x _ => Fin.rev x
  nbr_inj := fun _ p q _ _ hpq => absurd (Subsingleton.elim p q) hpq
  rev := fun _ _ => 0
  rev_valid := fun _ _ _ => Nat.zero_lt_one
  rev_spec := fun v _ _ => Fin.rev_rev v

/-- The two-node graph `twoG` has no loops: for every node `x` and valid port `p`, the neighbour `Fin.rev x` differs from `x`. -/
theorem twoG_noLoops : NoLoops twoG := by
  intro x p hp
  clear hp
  show Fin.rev x ≠ x
  revert x
  decide

/-- The two-node graph `twoG` is connected: equal nodes are related by `refl`, and distinct nodes are joined by the single edge through port `0`. -/
theorem twoG_connected : PConnected twoG := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact .refl
  · refine .single ?_
    unfold Papers.BlackHoleModel.Adj
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    revert hxy
    fin_cases x <;> fin_cases y <;> decide

/-- Without the black hole `1` the graph is connected (so `b = 1` is a possible black hole). -/
theorem twoG_avoid : ConnectedAvoiding twoG 1 := by
  intro x y hx hy
  have hx0 : x = 0 := by revert hx; fin_cases x <;> decide
  have hy0 : y = 0 := by revert hy; fin_cases y <;> decide
  subst hx0
  subst hy0
  exact .refl

/-- The two-node instance with budget `f`. -/
def twoInst (f : ℕ) : ByzInst :=
  ⟨2, 1, twoG, 0, twoG_noLoops, twoG_connected, f⟩

/-- The output of the stopping protocol: port `0`, if there is one. -/
def stopOut (D : ℕ) : List (List (Fin D)) := if hD : 0 < D then [[⟨0, hD⟩]] else []

/-- The protocol that stops at once with `stopOut D`. -/
def stopP (D : ℕ) : BProto ℕ ℕ D where
  init := fun _ => 0
  say := fun _ _ _ => 0
  write := fun _ _ _ => none
  act := fun s _ => (s, .stop (stopOut D))

/-- With port bound `D = 1` the stopping output `stopOut 1` is the single path `[[0]]` (holds by `rfl`). -/
theorem stopOut_one : stopOut 1 = [[0]] := rfl

/-- On `twoG`, the output `[[0]]` read at node `0` locates the black hole `1`: the only path ends at `1` with its proper prefix avoiding it, and the only edge into `1`, port `0` at node `0`, is named. -/
theorem twoLocates : Locates twoG 1 0 [[0]] := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨by decide, ?_⟩
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    decide
  · intro u p _ hu _
    have hu0 : u = 0 := by revert hu; fin_cases u <;> decide
    subst hu0
    have hp : p = 0 := Subsingleton.elim _ _
    subst hp
    exact ⟨[], by simp, rfl⟩

/-- A good agent running `stopP` terminates in the round. -/
theorem round_stop {G : PortGraph V D} {b : V} {mk : Marking} {B : Finset (Fin k)}
    {adv : Adversary V ℕ ℕ D k} {t : ℕ} {c : BConfig V ℕ ℕ D k} {i : Fin k} (hB : i ∉ B)
    (hi : c.status i = .here) :
    (bround G b mk (stopP D) B adv t c).status i = .done (stopOut D) ∧
      (bround G b mk (stopP D) B adv t c).pos i = c.pos i := by
  simp [bround, bmove, hi, hB, gres, stopP, afterG]

/-- On `twoG` with black hole `1` and home `0`, after one round of `stopP 1` every good agent `i ∉ B` has status `done (stopOut 1)` and is still at node `0`, for every marking, Byzantine set `B` and adversary. -/
theorem stop_run1 {mk : Marking} {B : Finset (Fin k)} {adv : Adversary (Fin 2) ℕ ℕ 1 k}
    {i : Fin k} (hi : i ∉ B) :
    (brun twoG 1 0 mk (stopP 1) B adv 1).status i = .done (stopOut 1) ∧
      (brun twoG 1 0 mk (stopP 1) B adv 1).pos i = 0 :=
  round_stop (G := twoG) (b := 1) (mk := mk) (B := B) (adv := adv) (t := 0)
    (c := brun twoG 1 0 mk (stopP 1) B adv 0) hi rfl

/-- Among `f + 1` agents, any set `B` with `B.card ≤ f` misses some agent, i.e. there is a good agent `i ∉ B`. -/
theorem exists_good_of_card {f : ℕ} {B : Finset (Fin (f + 1))} (hB : B.card ≤ f) :
    ∃ i, i ∉ B := by
  by_contra hne
  have hall : B = Finset.univ := Finset.eq_univ_of_forall fun i => by
    by_contra hi
    exact hne ⟨i, hi⟩
  rw [hall, Finset.card_univ, Fintype.card_fin] at hB
  omega

/-- **S3**: on the two-node instance, `f + 1` agents that stop at once solve against every
`B` with `B.card ≤ f` and every adversary. -/
theorem stop_solves (f : ℕ) (mk : Marking) (b : Fin 2) (hb : b ≠ 0) :
    BSolves twoG 0 b mk (stopP 1) (f + 1) f := by
  have hb1 : b = 1 := by revert hb; fin_cases b <;> decide
  subst hb1
  refine ⟨Nat.succ_pos f, fun B adv hB => ⟨1, ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := exists_good_of_card hB
    refine ⟨i, hi, ?_⟩
    rw [(stop_run1 hi).1]
    simp
  · intro i hi _
    refine ⟨stopOut 1, (stop_run1 hi).1, ?_⟩
    rw [(stop_run1 hi).2, stopOut_one]
    exact twoLocates

/-- **S3** on the model: for every `f` and both knowledge levels and markings, some algorithm
with `f + 1` agents solves the two-node instance (where `b = 1` is possible, `twoG_avoid`). -/
theorem solvesAt_nonvacuous (axes : ByzAxes) (f : ℕ) :
    ∃ alg, teamOf axes.knowledge alg = f + 1 ∧ SolvesAt axes alg (twoInst f) := by
  obtain ⟨kn, mk⟩ := axes
  cases kn
  · exact ⟨(⟨fun _ D _ => stopP D, f + 1⟩ : NoneAlgo), rfl, fun b hb _ => stop_solves f mk b hb⟩
  · exact ⟨(⟨fun w => stopP w.D, f + 1⟩ : MapAlgo), rfl, fun b hb _ => stop_solves f mk b hb⟩

end MobilityMatters.Assemble.BlackHoleByzantine
