module

public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# The model of black hole search: asynchronous agents with whiteboards

The shared model of the survey family `black-hole-search`, as the papers state it
([Dobrev2006Searching], §2.1; [Dobrev2007Ring], §2.1).  The paper files
`Papers/Dobrev2006Searching.lean` and `Papers/Dobrev2007Ring.lean` import it.

## The model, in the papers' words, and its Lean form

* **The network.**  "Let `G = (V, E)` be a simple 2-connected graph ... The nodes of `G` can
  be anonymous ... At each node `x` there is a distinct label (called port number) associated
  to each of its incident links" ([Dobrev2006Searching], §2.1).  Lean: a `PortGraph V D` of
  the library (`Graphs/AgentsRound.lean`): the ports of `x` are `0, …, degree x - 1`, the
  port `p` of `x` leads to `nbr x p`, and `rev x p` is the label of the same link at the other
  end.  Simplicity (`NoLoops`; `PortGraph.nbr_inj` already forbids parallel links) and
  2-connectivity (`TwoConnected`) are separate predicates, used as the class of instances
  of a statement requires.
* **What an agent sees.**  "When an agent is at a node, we assume it can 'see' the port
  numbers associated to the incident links, as well as the information on the whiteboard.
  Moreover, when an agent moves on a link `{x, y}`, it can 'see' the labels `λx({x,y})` and
  `λy({y,x})`" (§2.1).  Lean: `View` = the degree of the node, the content of its whiteboard,
  and the port through which the agent entered it.  **The agent never sees a node's identity**
  (the nodes are anonymous) and never sees the other agents: they communicate only through
  the whiteboards.
* **The agents.**  They "obey the same set of behavioral rules (the 'protocol')"; they have
  "computing capabilities and computational storage" (unbounded: the state type `S` is
  arbitrary); "we assume the agents have distinct Ids" (§2.1): the initial state
  `Protocol.init i` of the agent `i` may depend on its identifier.  "Initially, all agents are
  at the same node `h`, called home base" (`init`).
* **Whiteboards.**  "Agents communicate by reading from and writing on the whiteboards;
  access to a whiteboard is gained fairly in mutual exclusion" (§2.1).  Lean: one atomic
  action of an agent reads the whiteboard of its node and writes it back (`actStep`).  The
  whiteboard content type `W` is arbitrary (the lower bounds hold for any size).
* **Asynchrony.**  "Every action they perform (computing, moving, etc) takes a finite but
  otherwise unpredictable amount of time" (§2.1).  Lean: an execution is driven by a
  **schedule** `σ : ℕ → Fin k × Bool` chosen by the adversary: at the instant `t` the agent
  `(σ t).1` completes its current action if `(σ t).2 = true` (it acts at its node, or it
  arrives at the end of the link it is traversing), and nothing happens otherwise.  An agent
  that leaves a node is **in transit** (`Status.transit p`) until a later instant of the
  schedule delivers it; the adversary's delays are exactly the choice of these instants.
  "Finite but unpredictable" is **fairness** (`Fair`): every agent completes an action
  infinitely often.  So an agent in transit is always delivered after a finite time, and an
  agent at a node always gets to act again (an agent that waits keeps re-reading the
  whiteboard).
* **The black hole.**  "A node where resides a stationary process that destroys any agent
  arriving at that node; no observable trace of such a destruction is evident to the other
  agents" (§2.1).  Lean: the node `b`; an agent delivered to `b` becomes `dead` and nothing
  else changes (`arriveStep`).
* **The goal.**  "Bhs is solved if at least one agent survives, and all surviving agents
  know, for each edge, whether it leads to the Bh" (§2.1), within finite time with explicit
  termination ([Dobrev2007Ring], §2.1).  Lean: an agent *terminates* with an output
  (`Action.stop out`, after which it never acts again); the output is a sequence of port
  labels, the agent's description of a path from the node where it stopped to the black hole
  (the nodes are anonymous, so a location can only be described by such a path).  A
  configuration is `Solved` when some agent is alive and every alive agent has terminated with
  an output that leads to `b`.  A protocol **solves** an instance when every fair execution
  reaches a solved configuration (`Solves`).
  **The covering goal** (10 Nov 2026): where the agents are asynchronous, know only `n` and the
  graph is arbitrary, no protocol can know a link of the black hole
  (`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`), and the family's goal is instead
  `SolvedCover`: every survivor has terminated with a **covering walk**, a walk from its node
  that never enters `b` and passes through every other node (`CoversSafe`; `SolvesCover`).  The
  lemmas that read the output are stated for any uniquely decoding criterion (`SolvedBy`,
  `Decodes`) and hold for both goals.
* **Knowledge of `n`, `Δ`, the class of graphs.**  A protocol is one object (`Protocol S W D`)
  that is run on every instance of a class; knowledge of `n` and of `Δ` is the fact that the
  protocol may be chosen once the class (all graphs of `n` nodes, maximum degree `Δ`) is
  fixed.  Lower bounds are stated *for every protocol*, so they hold whatever the agents
  know about the class.

### Remarks on the faithfulness of the goal

* The paper's agents must know "for each edge, whether it leads to the Bh".  Here they must
  only output *one* path to the black hole.  This is a weaker requirement, so every
  impossibility proved here is at least as strong as the paper's.
* An agent that is in transit at the end counts as surviving, so it must not be in transit:
  this is the paper's requirement that the surviving agents know the answer (an agent in
  transit has not terminated).

## The lemmas of this file

* `step_congr`, `run_congr` (same nodes) and `simRel_step`, `run_sim` (nodes related by a map
  `f`): an execution depends on the network only through the degrees of the nodes where agents
  act and the links they traverse, and on the black hole only through the deliveries into it.
  This is the formal content of "the adversary can choose the graph as long as it is
  consistent with what the agents have seen" ([Dobrev2006Searching], §3.1.1).
* `dead_stable`, `done_stable`: death and termination are permanent;
  `not_solved_of_wrong_done`: an agent that terminates with a wrong report spoils the
  execution for ever (`not_solvedBy_of_wrong_done`: for any output criterion).
* `SolvedBy`, `Decodes`, `Reaches`, `CoversSafe`, `trace`, `SolvedCover`, `SolvesCover`: the goal
  read through an output criterion, the port path and the covering walk; `reaches_decodes`,
  `coversSafe_decodes`: both decode uniquely.
* `lemma2_1`: [Dobrev2006Searching], Lemma 2.1 (two unexplored nodes: Bhs is not solved), in
  its exact form: a solved configuration of an execution with the black hole at `u` in which a
  node `v` is still unexplored yields a fair execution with the black hole at `v` that is never
  solved.  `transfer` is the same argument across two networks.  `lemma2_1_by`,
  `transfer_by`: the same for any uniquely decoding output criterion; `lemma2_1_cover`: for
  the covering goal.
* `one_agent_fails`: a single agent never suffices, on any simple graph with at least three
  nodes ([Dobrev2006Searching], §2.2.2; [Dobrev2007Ring], Lemma 1).
* `rings_size_unknown`: without knowing the size, no protocol works on both the 3-node and the
  5-node ring ([Dobrev2007Ring], Lemma 2; [Dobrev2006Searching], Corollary 2.4).
* `triangle_solves`: **the model is not degenerate**: two agents (`triangleProtocol`) solve the
  black hole search on the triangle, for every port labelling, every home base and every
  position of the black hole, against every fair schedule.  `triangleCover_solves`: the same
  for the covering goal (`triangleCoverProtocol`: the survivor reports the walk back home).
* `ring`, `ring_noLoops`, `ring_twoConnected`: the rings, simple and 2-connected;
  `roundRobin`, `roundRobin_fair`: a fair schedule; `pos_ne_black`, `transit_valid`.

## What is not modelled

* The cost measures (number of moves, ideal time): no lower or upper bound on the cost is
  stated.
* Sense of direction and complete topological knowledge are not separate settings of the
  model: a protocol is an arbitrary object chosen for a class of instances, so a protocol that
  knows the graph (a map) is the special case of a class with one graph; the impossibilities
  proved for every protocol on a fixed graph (`one_agent_fails`) hold in these settings too.
* Tokens instead of whiteboards: a token protocol is a special whiteboard protocol (a token is
  a mark on a whiteboard), so the impossibilities proved here hold with tokens; no positive
  statement about tokens is made.
* Dispersed agents (several home bases) and synchronous agents are not modelled.

[Dobrev2006Searching]: https://doi.org/10.1007/s00446-006-0154-y
[Dobrev2007Ring]: https://doi.org/10.1007/s00453-006-1232-z
-/

namespace MobilityMatters.Papers.BlackHoleModel

open MobilityMatters.Graphs.AgentsRound
open Classical

variable {V : Type*} {S W : Type*} {D k : ℕ}

/-! ## The network -/

/-- The local structure of a network that an execution reads: the degree of each node, the
neighbour behind each port, and the label of the same link at the neighbour.  A
`PortGraph` gives one (`PortGraph.net`); the lower-bound proofs also use networks that are
built while the adversary plays. -/
structure Net (V : Type*) (D : ℕ) where
  /-- the number of ports of each node -/
  degree : V → ℕ
  /-- the neighbour reached through each port -/
  nbr : V → Fin D → V
  /-- the label, at the neighbour, of the link through each port -/
  rev : V → Fin D → Fin D

/-- The network of a port-labelled graph. -/
def net (G : PortGraph V D) : Net V D := ⟨G.degree, G.nbr, G.rev⟩

/-- The graph is **simple**: no port leads back to its own node (parallel links are already
excluded by `PortGraph.nbr_inj`). -/
def NoLoops (G : PortGraph V D) : Prop := ∀ x (p : Fin D), p.val < G.degree x → G.nbr x p ≠ x

/-- Two nodes are **adjacent**. -/
def Adj (G : PortGraph V D) (x y : V) : Prop := ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y

/-- The graph is **2-connected**: it has at least three nodes, and removing any one node
leaves the other nodes connected ([Dobrev2006Searching], §2.1). -/
def TwoConnected [Fintype V] (G : PortGraph V D) : Prop :=
  3 ≤ Fintype.card V ∧
  ∀ z x y : V, x ≠ z → y ≠ z →
    Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) x y

/-- The **maximum degree** is at most `Δ`. -/
def MaxDegreeLE (G : PortGraph V D) (Δ : ℕ) : Prop := ∀ x, G.degree x ≤ Δ

/-- Following a sequence of ports from a node: the node reached, or `none` if some port of
the sequence does not exist. -/
def follow (N : Net V D) : V → List (Fin D) → Option V
  | x, [] => some x
  | x, p :: ps => if p.val < N.degree x then follow N (N.nbr x p) ps else none

/-! ## The agents -/

/-- What an agent sees at a node: the number of ports, the whiteboard, and the port through
which it entered the node (`none` at the home base before its first move). -/
structure View (W : Type*) (D : ℕ) where
  /-- the number of ports of the node -/
  deg : ℕ
  /-- the content of the whiteboard of the node -/
  board : W
  /-- the label, at this node, of the link through which the agent arrived -/
  entry : Option (Fin D)

/-- The action an agent chooses at a node. -/
inductive Action (D : ℕ) where
  /-- stay at the node (and act again later) -/
  | wait
  /-- leave through the port `p` -/
  | go (p : Fin D)
  /-- terminate, reporting the path `out` (a sequence of ports from the current node) to the
  black hole -/
  | stop (out : List (Fin D))

/-- A **protocol**: the initial state of the agent with each identifier, the initial content
of the whiteboards, and the rule of an atomic action: from the agent's state and its view, the
new state, the new content of the whiteboard, and the action. -/
structure Protocol (S W : Type*) (D : ℕ) where
  /-- the initial state of the agent with a given identifier -/
  init : ℕ → S
  /-- the initial content of every whiteboard -/
  board0 : W
  /-- one atomic action -/
  act : S → View W D → S × W × Action D

/-- The **status** of an agent. -/
inductive Status (D : ℕ) where
  /-- at a node, ready to act -/
  | here
  /-- in transit on the link of the port `p` of its node -/
  | transit (p : Fin D)
  /-- destroyed by the black hole -/
  | dead
  /-- terminated with the output `out` -/
  | done (out : List (Fin D))
  deriving DecidableEq

/-- A **configuration**. -/
structure Config (V S W : Type*) (D k : ℕ) where
  /-- the node of every agent (for an agent in transit: the node it left) -/
  pos : Fin k → V
  /-- the status of every agent -/
  status : Fin k → Status D
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option (Fin D)
  /-- the state of every agent -/
  state : Fin k → S
  /-- the whiteboard of every node -/
  board : V → W

/-- The **initial configuration**: every agent at the home base `h`, in its initial state; the
whiteboards hold `board0`. -/
def init (P : Protocol S W D) (h : V) : Config V S W D k where
  pos := fun _ => h
  status := fun _ => .here
  entry := fun _ => none
  state := fun i => P.init i.val
  board := fun _ => P.board0

/-- The status after an action at the node `x`. A port that does not exist is ignored. -/
def afterAct (N : Net V D) (x : V) : Action D → Status D
  | .wait => .here
  | .go p => if p.val < N.degree x then .transit p else .here
  | .stop out => .done out

/-- The view of the agent `i`. -/
def viewOf (N : Net V D) (c : Config V S W D k) (i : Fin k) : View W D :=
  ⟨N.degree (c.pos i), c.board (c.pos i), c.entry i⟩

/-- The agent `i`, at its node, performs one atomic action: it reads the whiteboard, writes
it, and chooses its action. -/
noncomputable def actStep (N : Net V D) (P : Protocol S W D) (c : Config V S W D k)
    (i : Fin k) : Config V S W D k :=
  let r := P.act (c.state i) (viewOf N c i)
  { c with
    state := Function.update c.state i r.1
    board := Function.update c.board (c.pos i) r.2.1
    status := Function.update c.status i (afterAct N (c.pos i) r.2.2) }

/-- The agent `i`, in transit on the port `p`, arrives: at the black hole `b` it is destroyed,
leaving no trace; elsewhere it enters the neighbour and sees the label of the link there. -/
noncomputable def arriveStep (N : Net V D) (b : V) (c : Config V S W D k) (i : Fin k)
    (p : Fin D) : Config V S W D k :=
  if N.nbr (c.pos i) p = b then { c with status := Function.update c.status i .dead }
  else
    { c with
      pos := Function.update c.pos i (N.nbr (c.pos i) p)
      entry := Function.update c.entry i (some (N.rev (c.pos i) p))
      status := Function.update c.status i .here }

/-- One instant of the schedule: the event `(i, true)` lets the agent `i` complete its current
action; `(i, false)` delays everything. -/
noncomputable def step (N : Net V D) (b : V) (P : Protocol S W D) (c : Config V S W D k)
    (e : Fin k × Bool) : Config V S W D k :=
  if e.2 = true then
    match c.status e.1 with
    | .here => actStep N P c e.1
    | .transit p => arriveStep N b c e.1 p
    | .dead => c
    | .done _ => c
  else c

/-- The **execution** of the protocol `P` on the network `N`, with the black hole at `b`, the
home base `h`, and the schedule `σ`. -/
noncomputable def run (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool) :
    ℕ → Config V S W D k
  | 0 => init P h
  | t + 1 => step N b P (run N b h P σ t) (σ t)

/-- A schedule is **fair**: every agent completes an action infinitely often.  This is the
asynchrony of the papers: every action takes a finite, unpredictable time. -/
def Fair (σ : ℕ → Fin k × Bool) : Prop := ∀ i t, ∃ t', t ≤ t' ∧ σ t' = (i, true)

/-- The agent `i` is **alive** (it may be at a node, in transit, or terminated). -/
def Alive (c : Config V S W D k) (i : Fin k) : Prop := c.status i ≠ .dead

/-- A configuration is **solved**: some agent is alive, and every alive agent has terminated
reporting a path that leads to the black hole `b`. -/
def Solved (N : Net V D) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧
  ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ follow N (c.pos i) out = some b

/-- The protocol `P` with a team of `k` agents **solves** the instance `(G, h, b)`: the team is
not empty, and every fair execution reaches a solved configuration.  (The team must not be
empty: with no agent there is no schedule at all, and the second clause would hold
vacuously.) -/
def Solves (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∃ T, Solved (net G) b (run (net G) b h P σ T)

/-- The protocol `P` with `k` agents **fails** on the instance `(G, h, b)`: some fair execution
never reaches a solved configuration. -/
def Fails (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) : Prop :=
  ∃ σ : ℕ → Fin k × Bool, Fair σ ∧ ∀ T, ¬ Solved (net G) b (run (net G) b h P σ T)

lemma not_solves_of_fails {G : PortGraph V D} {h b : V} {P : Protocol S W D} {k : ℕ}
    (hf : Fails G h b P k) : ¬ Solves G h b P k := by
  rintro ⟨-, hs⟩
  obtain ⟨σ, hσ, hn⟩ := hf
  obtain ⟨T, hT⟩ := hs σ hσ
  exact hn T hT

lemma not_solves_zero (G : PortGraph V D) (h b : V) (P : Protocol S W D) :
    ¬ Solves G h b P 0 := fun h => absurd h.1 (lt_irrefl 0)

/-! ## The goal read through an output criterion; the covering walk (10 Nov 2026)

Every lower bound of the family reads the output of a survivor in one way only: an output
that is correct for the black hole at `u` is wrong for the black hole at `v ≠ u`, from the
same node (**unique decoding**, `Decodes`).  So the lemmas that read the output are stated
once for any **output criterion** `Ok b x out` ("the output `out` of an agent stopped at `x`
locates the black hole `b`": `SolvedBy`, `SolvesBy`, `not_solvedBy_of_wrong_done`,
`lemma2_1_by`, `transfer_by`), and hold for the two goals of the family:

* the **port path** (`Reaches`): the ports `out` lead from `x` to `b`.  This is `Solved`, the
  goal of every variant except the two below;
* the **covering walk** (`CoversSafe`): the walk that follows the ports `out` from `x` exists, never
  enters `b`, and passes through every other node.  This is `SolvedCover`, the goal of the
  variants in which the agents are asynchronous, know only `n`, and the graph is arbitrary
  (`Assemble.BlackHole.coverGoal`: `async-whiteboards` and `tokens`).  There no protocol can
  certify a link of the black hole (`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`:
  Theorem U of `proof/bhs-ignorance-repair.md`, §1.4; [Dobrev2013Tokens], §1.1 and §2;
  [Balamohan2016Tokens], Lemma 2(3)), but a survivor can know which nodes are safe: the black
  hole is then the one node its walk misses.  The goal is the necessary condition of every
  asynchronous source ([Dobrev2006Searching], Lemma 2.1: all `n − 1` safe nodes explored) and
  the node part of the map of [Dobrev2013Tokens], §2; it is weaker than the 2006 goal (every
  link of the black hole) and incomparable with `Solved`.

Both criteria decode uniquely (`reaches_decodes`, `coversSafe_decodes`).  A disjunction of the two
would not (`proof/bhs-goal-repair-audit.md`, §3.5), and is not used. -/

/-- A configuration is **solved for the output criterion `Ok`**: some agent is alive, and
every alive agent has terminated with an output that `Ok` accepts for the black hole `b`
from the node where it stopped. -/
def SolvedBy (Ok : V → V → List (Fin D) → Prop) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ Ok b (c.pos i) out

/-- **Unique decoding**: one output, from one node, does not locate two different black
holes. -/
def Decodes (Ok : V → V → List (Fin D) → Prop) : Prop :=
  ∀ u v x out, Ok u x out → Ok v x out → u = v

/-- The criterion of `Solved`: the ports `out` lead from `x` to the black hole `b`. -/
def Reaches (N : Net V D) (b x : V) (out : List (Fin D)) : Prop := follow N x out = some b

lemma solved_iff_solvedBy (N : Net V D) (b : V) (c : Config V S W D k) :
    Solved N b c ↔ SolvedBy (Reaches N) b c := Iff.rfl

/-- A port path leads to one node only. -/
lemma reaches_decodes (N : Net V D) : Decodes (Reaches N) := by
  intro u v x out hu hv
  unfold Reaches at hu hv
  rw [hu] at hv
  exact Option.some.inj hv

/-- The nodes passed by the walk that follows the ports `ps` from `x` (`x` first, then the
node after each port), or `none` if some port of the sequence does not exist. -/
def trace (N : Net V D) : V → List (Fin D) → Option (List V)
  | x, [] => some [x]
  | x, p :: ps => if p.val < N.degree x then (trace N (N.nbr x p) ps).map (List.cons x) else none

/-- The output `out` of an agent at `x` **covers the safe nodes**: the walk that follows it
exists, never enters the black hole `b`, and passes through every other node. -/
def CoversSafe (N : Net V D) (b x : V) (out : List (Fin D)) : Prop :=
  ∃ w, trace N x out = some w ∧ b ∉ w ∧ ∀ y, y ≠ b → y ∈ w

/-- **A covering walk names the black hole**: it is the one node the walk misses. -/
lemma coversSafe_decodes (N : Net V D) : Decodes (CoversSafe N) := by
  rintro u v x out ⟨w₁, h₁, -, hall₁⟩ ⟨w₂, h₂, hv₂, -⟩
  by_contra huv
  rw [h₁, Option.some.injEq] at h₂
  subst h₂
  exact hv₂ (hall₁ v (Ne.symm huv))

/-- A configuration is **solved for the covering goal**: some agent is alive, and every alive
agent has terminated with a walk from its node that avoids the black hole `b` and passes
through every other node. -/
def SolvedCover (N : Net V D) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ CoversSafe N b (c.pos i) out

lemma solvedCover_iff_solvedBy (N : Net V D) (b : V) (c : Config V S W D k) :
    SolvedCover N b c ↔ SolvedBy (CoversSafe N) b c := Iff.rfl

/-- The protocol `P` with `k` agents **solves** the instance `(G, h, b)` **for the output
criterion `Ok`** (read on the network of `G`). -/
def SolvesBy (Ok : Net V D → V → V → List (Fin D) → Prop) (G : PortGraph V D) (h b : V)
    (P : Protocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∃ T, SolvedBy (Ok (net G)) b (run (net G) b h P σ T)

/-- Some fair execution never reaches a configuration solved for `Ok`. -/
def FailsBy (Ok : Net V D → V → V → List (Fin D) → Prop) (G : PortGraph V D) (h b : V)
    (P : Protocol S W D) (k : ℕ) : Prop :=
  ∃ σ : ℕ → Fin k × Bool, Fair σ ∧ ∀ T, ¬ SolvedBy (Ok (net G)) b (run (net G) b h P σ T)

lemma not_solvesBy_of_failsBy {Ok : Net V D → V → V → List (Fin D) → Prop} {G : PortGraph V D}
    {h b : V} {P : Protocol S W D} {k : ℕ} (hf : FailsBy Ok G h b P k) :
    ¬ SolvesBy Ok G h b P k := by
  rintro ⟨-, hs⟩
  obtain ⟨σ, hσ, hn⟩ := hf
  obtain ⟨T, hT⟩ := hs σ hσ
  exact hn T hT

lemma not_solvesBy_zero (Ok : Net V D → V → V → List (Fin D) → Prop) (G : PortGraph V D)
    (h b : V) (P : Protocol S W D) : ¬ SolvesBy Ok G h b P 0 := fun h => absurd h.1 (lt_irrefl 0)

lemma solves_iff_solvesBy (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) :
    Solves G h b P k ↔ SolvesBy Reaches G h b P k := Iff.rfl

/-- The protocol `P` with a team of `k` agents **solves** the instance `(G, h, b)` **for the
covering goal**: the team is not empty, and every fair execution reaches a configuration in
which some agent is alive and every alive agent has terminated with a covering walk. -/
def SolvesCover (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∃ T, SolvedCover (net G) b (run (net G) b h P σ T)

/-- Some fair execution never reaches a configuration solved for the covering goal. -/
def FailsCover (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) : Prop :=
  ∃ σ : ℕ → Fin k × Bool, Fair σ ∧ ∀ T, ¬ SolvedCover (net G) b (run (net G) b h P σ T)

lemma solvesCover_iff_solvesBy (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) :
    SolvesCover G h b P k ↔ SolvesBy CoversSafe G h b P k := Iff.rfl

lemma not_solvesCover_of_fails {G : PortGraph V D} {h b : V} {P : Protocol S W D} {k : ℕ}
    (hf : FailsCover G h b P k) : ¬ SolvesCover G h b P k :=
  not_solvesBy_of_failsBy (Ok := CoversSafe) hf

lemma not_solvesCover_zero (G : PortGraph V D) (h b : V) (P : Protocol S W D) :
    ¬ SolvesCover G h b P 0 := not_solvesBy_zero CoversSafe G h b P

/-! ## Basic facts about one step -/

section Basic

variable (N : Net V D) (b : V) (P : Protocol S W D)

@[simp] lemma step_false (c : Config V S W D k) (i : Fin k) :
    step N b P c (i, false) = c := by simp [step]

lemma step_here (c : Config V S W D k) (i : Fin k) (h : c.status i = .here) :
    step N b P c (i, true) = actStep N P c i := by simp [step, h]

lemma step_transit (c : Config V S W D k) (i : Fin k) (p : Fin D)
    (h : c.status i = .transit p) :
    step N b P c (i, true) = arriveStep N b c i p := by simp [step, h]

lemma step_dead (c : Config V S W D k) (i : Fin k) (h : c.status i = .dead) :
    step N b P c (i, true) = c := by simp [step, h]

lemma step_done (c : Config V S W D k) (i : Fin k) (out : List (Fin D))
    (h : c.status i = .done out) :
    step N b P c (i, true) = c := by simp [step, h]

/-- The other agents are untouched by a step of the agent `i` (except for the whiteboard). -/
lemma step_other (c : Config V S W D k) (e : Fin k × Bool) (j : Fin k) (hj : j ≠ e.1) :
    (step N b P c e).pos j = c.pos j ∧ (step N b P c e).status j = c.status j ∧
    (step N b P c e).entry j = c.entry j ∧ (step N b P c e).state j = c.state j := by
  obtain ⟨i, x⟩ := e
  simp only at hj
  cases x with
  | false => simp
  | true =>
    cases hs : c.status i with
    | here => simp [step_here N b P c i hs, actStep, Function.update_of_ne hj]
    | transit p =>
      rw [step_transit N b P c i p hs]
      unfold arriveStep
      split_ifs <;> simp [Function.update_of_ne hj]
    | dead => simp [step_dead N b P c i hs]
    | done o => simp [step_done N b P c i o hs]

/-- A dead agent stays dead. -/
lemma step_dead_stable (c : Config V S W D k) (e : Fin k × Bool) (j : Fin k)
    (h : c.status j = .dead) : (step N b P c e).status j = .dead := by
  by_cases hj : j = e.1
  · obtain ⟨i, x⟩ := e
    simp only at hj
    subst hj
    cases x with
    | false => simpa using h
    | true => simp [step_dead N b P c j h, h]
  · rw [(step_other N b P c e j hj).2.1, h]

/-- A terminated agent stays terminated, with the same output, at the same node. -/
lemma step_done_stable (c : Config V S W D k) (e : Fin k × Bool) (j : Fin k)
    (out : List (Fin D)) (h : c.status j = .done out) :
    (step N b P c e).status j = .done out ∧ (step N b P c e).pos j = c.pos j := by
  by_cases hj : j = e.1
  · obtain ⟨i, x⟩ := e
    simp only at hj
    subst hj
    cases x with
    | false => simpa using h
    | true => simp [step_done N b P c j out h, h]
  · exact ⟨by rw [(step_other N b P c e j hj).2.1, h], (step_other N b P c e j hj).1⟩

variable (h : V) (σ : ℕ → Fin k × Bool)

lemma dead_stable {t t' : ℕ} (htt : t ≤ t') (j : Fin k)
    (hd : (run N b h P σ t).status j = .dead) : (run N b h P σ t').status j = .dead := by
  induction htt with
  | refl => exact hd
  | step _ ih => exact step_dead_stable N b P _ _ j ih

lemma done_stable {t t' : ℕ} (htt : t ≤ t') (j : Fin k) (out : List (Fin D))
    (hd : (run N b h P σ t).status j = .done out) :
    (run N b h P σ t').status j = .done out ∧
      (run N b h P σ t').pos j = (run N b h P σ t).pos j := by
  induction htt with
  | refl => exact ⟨hd, rfl⟩
  | step _ ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := step_done_stable N b P _ (σ _) j out h1
    exact ⟨h3, h4.trans h2⟩

/-- **A wrong terminated agent spoils the execution for ever**, for any output criterion
`Ok`.  If at some instant an alive agent has terminated with an output that `Ok` rejects,
then no instant of the execution, before or after, is solved for `Ok`. -/
theorem not_solvedBy_of_wrong_done (Ok : V → V → List (Fin D) → Prop) (T : ℕ) (i : Fin k)
    (out : List (Fin D)) (hd : (run N b h P σ T).status i = .done out)
    (hwrong : ¬ Ok b ((run N b h P σ T).pos i) out) (t : ℕ) :
    ¬ SolvedBy Ok b (run N b h P σ t) := by
  rintro ⟨-, hall⟩
  rcases le_total T t with hTt | htT
  · obtain ⟨h1, h2⟩ := done_stable N b P h σ hTt i out hd
    obtain ⟨o, ho, hf⟩ := hall i (by rw [Alive, h1]; simp)
    rw [h1] at ho
    cases ho
    rw [h2] at hf
    exact hwrong hf
  · have halive : Alive (run N b h P σ t) i := by
      intro hdead
      have := dead_stable N b P h σ htT i hdead
      rw [hd] at this
      cases this
    obtain ⟨o, ho, hf⟩ := hall i halive
    obtain ⟨h1, h2⟩ := done_stable N b P h σ htT i o ho
    rw [hd] at h1
    cases h1
    rw [← h2] at hf
    exact hwrong hf

/-- **A wrong terminated agent spoils the execution for ever.**  If at some instant an alive
agent has terminated with an output that does not lead to the black hole, then no instant
of the execution, before or after, is solved. -/
theorem not_solved_of_wrong_done (T : ℕ) (i : Fin k) (out : List (Fin D))
    (hd : (run N b h P σ T).status i = .done out)
    (hwrong : follow N ((run N b h P σ T).pos i) out ≠ some b) (t : ℕ) :
    ¬ Solved N b (run N b h P σ t) :=
  not_solvedBy_of_wrong_done N b P h σ (Reaches N) T i out hd hwrong t

/-- The same for the covering goal. -/
theorem not_solvedCover_of_wrong_done (T : ℕ) (i : Fin k) (out : List (Fin D))
    (hd : (run N b h P σ T).status i = .done out)
    (hwrong : ¬ CoversSafe N b ((run N b h P σ T).pos i) out) (t : ℕ) :
    ¬ SolvedCover N b (run N b h P σ t) :=
  not_solvedBy_of_wrong_done N b P h σ (CoversSafe N) T i out hd hwrong t

end Basic

/-! ## An execution reads the network only where the agents are -/

/-- **Two steps agree** when the two networks agree where the step reads them: the degree of
the node of an agent that acts, and the link (and its being the black hole) that an
arriving agent traverses. -/
lemma step_congr (N₁ N₂ : Net V D) (b₁ b₂ : V) (P : Protocol S W D) (c : Config V S W D k)
    (e : Fin k × Bool)
    (hdeg : e.2 = true → c.status e.1 = .here → N₁.degree (c.pos e.1) = N₂.degree (c.pos e.1))
    (hlink : ∀ p, e.2 = true → c.status e.1 = .transit p →
      N₁.nbr (c.pos e.1) p = N₂.nbr (c.pos e.1) p ∧ N₁.rev (c.pos e.1) p = N₂.rev (c.pos e.1) p ∧
      (N₁.nbr (c.pos e.1) p = b₁ ↔ N₂.nbr (c.pos e.1) p = b₂)) :
    step N₁ b₁ P c e = step N₂ b₂ P c e := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp
  | true =>
    simp only at hdeg hlink
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ c i hs, step_here _ _ _ c i hs]
      have hd := hdeg trivial hs
      simp [actStep, viewOf, afterAct, hd]
    | transit p =>
      rw [step_transit _ _ _ c i p hs, step_transit _ _ _ c i p hs]
      obtain ⟨h1, h2, h3⟩ := hlink p trivial hs
      unfold arriveStep
      by_cases hb : N₁.nbr (c.pos i) p = b₁
      · simp only [hb, h3.mp hb, ite_true]
      · have hb2 : ¬ N₂.nbr (c.pos i) p = b₂ := fun hc => hb (h3.mpr hc)
        simp only [hb, hb2, ite_false]; rw [h1, h2]
    | dead => rw [step_dead _ _ _ c i hs, step_dead _ _ _ c i hs]
    | done o => rw [step_done _ _ _ c i o hs, step_done _ _ _ c i o hs]

/-- **Two executions agree** up to the instant `T` when every step before `T` agrees. -/
lemma run_congr (N₁ N₂ : Net V D) (b₁ b₂ h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (T : ℕ)
    (hstep : ∀ t < T, step N₁ b₁ P (run N₁ b₁ h P σ t) (σ t) =
      step N₂ b₂ P (run N₁ b₁ h P σ t) (σ t)) :
    ∀ t ≤ T, run N₁ b₁ h P σ t = run N₂ b₂ h P σ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    show step N₁ b₁ P (run N₁ b₁ h P σ t) (σ t) = step N₂ b₂ P (run N₂ b₂ h P σ t) (σ t)
    rw [← ih (by omega)]
    exact hstep t (by omega)

/-! ## Lemma 2.1 of [Dobrev2006Searching]: two unexplored nodes -/

section Lemma21

variable (N : Net V D) (P : Protocol S W D) (h u v : V)

/-- The configurations `c` (black hole at `u`) and `c'` (black hole elsewhere) are the same,
except that the agents destroyed at `u` in `c` are still travelling towards `u` in `c'`: "the
scenario where `u` is the Bh ... is indistinguishable from the scenario where `v` is the Bh
and any agent travelling towards `u` is very slow". -/
def SwapRel (c c' : Config V S W D k) : Prop :=
  c'.pos = c.pos ∧ c'.entry = c.entry ∧ c'.state = c.state ∧ c'.board = c.board ∧
  ∀ j, c'.status j = c.status j ∨
    (c.status j = .dead ∧ ∃ p, c'.status j = .transit p ∧ N.nbr (c.pos j) p = u)

/-- The event of the slowed-down execution: an event that destroys an agent at `u`, or that
concerns an agent already destroyed, is replaced by a delay. -/
noncomputable def slowEvent (c : Config V S W D k) (e : Fin k × Bool) : Fin k × Bool :=
  if (∃ p, c.status e.1 = .transit p ∧ N.nbr (c.pos e.1) p = u) ∨ c.status e.1 = .dead
  then (e.1, false) else e

lemma swapRel_step (c c' : Config V S W D k) (e : Fin k × Bool) (hR : SwapRel N u c c')
    (hv : ∀ p, e.2 = true → c.status e.1 = .transit p → N.nbr (c.pos e.1) p ≠ u →
      N.nbr (c.pos e.1) p ≠ v) :
    SwapRel N u (step N u P c e) (step N v P c' (slowEvent N u c e)) := by
  obtain ⟨hpos, hent, hst, hbd, hstat⟩ := hR
  obtain ⟨i, x⟩ := e
  cases x with
  | false =>
    have : slowEvent N u c (i, false) = (i, false) := by unfold slowEvent; split_ifs <;> rfl
    rw [this, step_false, step_false]
    exact ⟨hpos, hent, hst, hbd, hstat⟩
  | true =>
    simp only at hv
    cases hs : c.status i with
    | here =>
      have hse : slowEvent N u c (i, true) = (i, true) := by
        unfold slowEvent; rw [if_neg]; simp [hs]
      have hs' : c'.status i = .here := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      rw [hse, step_here _ _ _ c i hs, step_here _ _ _ c' i hs']
      have hview : viewOf N c' i = viewOf N c i := by simp [viewOf, hpos, hbd, hent]
      refine ⟨by simp [actStep, hpos], by simp [actStep, hent], ?_, ?_, ?_⟩
      · simp [actStep, hst, hview]
      · simp [actStep, hst, hview, hpos, hbd]
      · intro j
        by_cases hj : j = i
        · subst hj; left; simp [actStep, hst, hview, hpos]
        · simp only [actStep, Function.update_of_ne hj]
          rcases hstat j with h1 | ⟨h1, p, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, p, h2, h3⟩
    | transit p =>
      have hs' : c'.status i = .transit p := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      by_cases hu : N.nbr (c.pos i) p = u
      · -- the agent is destroyed at `u`; in the slow execution it is still travelling
        have hse : slowEvent N u c (i, true) = (i, false) := by
          unfold slowEvent; rw [if_pos]; exact Or.inl ⟨p, hs, hu⟩
        rw [hse, step_false, step_transit _ _ _ c i p hs]
        unfold arriveStep
        rw [if_pos hu]
        refine ⟨hpos, hent, hst, hbd, ?_⟩
        intro j
        by_cases hj : j = i
        · subst hj
          right
          exact ⟨by simp, p, hs', hu⟩
        · simp only [Function.update_of_ne hj]
          exact hstat j
      · have hse : slowEvent N u c (i, true) = (i, true) := by
          unfold slowEvent; rw [if_neg]; simp [hs, hu]
        have hnv := hv p trivial hs hu
        rw [hse, step_transit _ _ _ c i p hs, step_transit _ _ _ c' i p hs']
        unfold arriveStep
        rw [if_neg hu, hpos, if_neg hnv]
        refine ⟨rfl, by rw [hent], hst, hbd, ?_⟩
        intro j
        by_cases hj : j = i
        · subst hj; left; simp
        · simp only [Function.update_of_ne hj]
          rcases hstat j with h1 | ⟨h1, q, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, q, h2, by simpa [Function.update_of_ne hj] using h3⟩
    | dead =>
      have hse : slowEvent N u c (i, true) = (i, false) := by
        unfold slowEvent; rw [if_pos]; exact Or.inr hs
      rw [hse, step_false, step_dead _ _ _ c i hs]
      exact ⟨hpos, hent, hst, hbd, hstat⟩
    | done o =>
      have hse : slowEvent N u c (i, true) = (i, true) := by
        unfold slowEvent; rw [if_neg]; simp [hs]
      have hs' : c'.status i = .done o := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      rw [hse, step_done _ _ _ c i o hs, step_done _ _ _ c' i o hs']
      exact ⟨hpos, hent, hst, hbd, hstat⟩

/-- The slowed-down schedule: before `T`, the events of the execution `σ` (black hole at `u`)
with the destructions at `u` delayed; from `T` on, the agents act in turn (round robin). -/
noncomputable def slowSched (σ : ℕ → Fin k × Bool) (T : ℕ) (hk : 0 < k) : ℕ → Fin k × Bool :=
  fun t => if t < T then slowEvent N u (run N u h P σ t) (σ t)
    else (⟨(t - T) % k, Nat.mod_lt _ hk⟩, true)

lemma slowSched_fair (σ : ℕ → Fin k × Bool) (T : ℕ) (hk : 0 < k) :
    Fair (slowSched N P h u σ T hk) := by
  intro i t
  refine ⟨T + k * t + i.val, by nlinarith [i.isLt], ?_⟩
  unfold slowSched
  rw [if_neg (by omega)]
  have : (T + k * t + i.val - T) % k = i.val := by
    rw [show T + k * t + i.val - T = i.val + k * t by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.isLt]
  ext <;> simp [this]

/-- **Lemma 2.1 of [Dobrev2006Searching]**: "If there are two or more unexplored nodes, the
Bhs problem is not solved."

Precisely: let an execution with the black hole at `u` be solved at the instant `T`, and let
the node `v ≠ u` be unexplored up to `T` (no agent has stood at `v`).  Then there is a fair
execution with the black hole at `v` that is never solved.  The paper's proof: "the scenario
where `u` is the Bh and every agent travelling towards `v` is very slow is indistinguishable
from the scenario where `v` is the Bh and any agent travelling towards `u` is very slow.
Hence no protocol terminating with both `u` and `v` unexplored can correctly report the
location of the Bh."  In the second execution the agents destroyed at `u` are delayed until
`T`; the agents see exactly the same things, so an agent that reports `u` at `T` reports it
in the second execution as well, and it is wrong for ever.

Stated for any output criterion `Ok` that decodes uniquely (`Decodes`): the agents' output at
`T` is the same in the two executions, and it cannot locate both `u` and `v`. -/
theorem lemma2_1_by (Ok : V → V → List (Fin D) → Prop) (hOk : Decodes Ok) (huv : u ≠ v)
    (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : SolvedBy Ok u (run N u h P σ T))
    (hv : ∀ t ≤ T, ∀ i, (run N u h P σ t).pos i ≠ v) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ SolvedBy Ok v (run N v h P σ' t) := by
  obtain ⟨⟨i, hi⟩, hall⟩ := hsol
  have hk : 0 < k := Fin.pos i
  refine ⟨slowSched N P h u σ T hk, slowSched_fair N P h u σ T hk, ?_⟩
  set σ' := slowSched N P h u σ T hk
  -- the two executions are related up to `T`
  have hrel : ∀ t ≤ T, SwapRel N u (run N u h P σ t) (run N v h P σ' t) := by
    intro t ht
    induction t with
    | zero => exact ⟨rfl, rfl, rfl, rfl, fun j => Or.inl rfl⟩
    | succ t ih =>
      have hσ' : σ' t = slowEvent N u (run N u h P σ t) (σ t) := by
        simp [σ', slowSched, show t < T by omega]
      show SwapRel N u (step N u P (run N u h P σ t) (σ t)) (step N v P (run N v h P σ' t) (σ' t))
      rw [hσ']
      apply swapRel_step N P u v _ _ _ (ih (by omega))
      intro p htrue hs hu hcon
      apply hv (t + 1) ht (σ t).1
      show (step N u P (run N u h P σ t) (σ t)).pos (σ t).1 = v
      generalize σ t = E at htrue hs hu hcon ⊢
      obtain ⟨j, x⟩ := E
      simp only at htrue hs hu hcon ⊢
      subst htrue
      rw [step_transit _ _ _ _ j p hs]
      unfold arriveStep
      rw [if_neg hu]
      simpa using hcon
  obtain ⟨hpos, -, -, -, hstat⟩ := hrel T le_rfl
  obtain ⟨out, hd, hf⟩ := hall i hi
  have hd' : (run N v h P σ' T).status i = .done out := by
    rcases hstat i with h1 | ⟨h1, -⟩
    · rw [h1, hd]
    · exact absurd h1 hi
  apply not_solvedBy_of_wrong_done N v P h σ' Ok T i out hd'
  rw [hpos]
  exact fun hv' => huv (hOk u v _ out hf hv')

/-- **Lemma 2.1 of [Dobrev2006Searching]** for the goal `Solved` (a port path to the black
hole): the instance of `lemma2_1_by` for the criterion `Reaches`. -/
theorem lemma2_1 (huv : u ≠ v) (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : Solved N u (run N u h P σ T))
    (hv : ∀ t ≤ T, ∀ i, (run N u h P σ t).pos i ≠ v) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ Solved N v (run N v h P σ' t) :=
  lemma2_1_by N P h u v (Reaches N) (reaches_decodes N) huv σ T hsol hv

/-- **Lemma 2.1 of [Dobrev2006Searching]** for the covering goal: an unexplored safe node is
not on any walk the agents can know to be safe. -/
theorem lemma2_1_cover (huv : u ≠ v) (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : SolvedCover N u (run N u h P σ T))
    (hv : ∀ t ≤ T, ∀ i, (run N u h P σ t).pos i ≠ v) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ SolvedCover N v (run N v h P σ' t) :=
  lemma2_1_by N P h u v (CoversSafe N) (coversSafe_decodes N) huv σ T hsol hv

end Lemma21

/-- **Moving the black hole changes nothing before the first delivery.**  If no agent is
delivered before the instant `T`, the executions with the black hole at `b₁` and at `b₂`
agree up to `T`. -/
lemma run_eq_of_no_delivery (N : Net V D) (b₁ b₂ h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hq : ∀ t < T, ∀ p, (σ t).2 = true → (run N b₁ h P σ t).status (σ t).1 ≠ .transit p) :
    ∀ t ≤ T, run N b₁ h P σ t = run N b₂ h P σ t :=
  run_congr N N b₁ b₂ h P σ T fun t ht =>
    step_congr N N b₁ b₂ P _ _ (fun _ _ => rfl) fun p htrue hs => absurd hs (hq t ht p htrue)

/-- An agent that is not in transit does not change its node. -/
lemma step_pos_of_not_transit (N : Net V D) (b : V) (P : Protocol S W D)
    (c : Config V S W D k) (e : Fin k × Bool) (j : Fin k)
    (hj : ∀ p, c.status j ≠ .transit p) : (step N b P c e).pos j = c.pos j := by
  by_cases hje : j = e.1
  · obtain ⟨i, x⟩ := e
    simp only at hje
    subst hje
    cases x with
    | false => simp
    | true =>
      cases hs : c.status j with
      | here => simp [step_here N b P c j hs, actStep]
      | transit p => exact absurd hs (hj p)
      | dead => simp [step_dead N b P c j hs]
      | done o => simp [step_done N b P c j o hs]
  · exact (step_other N b P c e j hje).1

/-- An agent is in transit only on a port that exists. -/
lemma transit_valid (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (t : ℕ) (j : Fin k) (p : Fin D) (hs : (run N b h P σ t).status j = .transit p) :
    p.val < N.degree ((run N b h P σ t).pos j) := by
  induction t generalizing p with
  | zero => simp [run, init] at hs
  | succ t ih =>
    change (step N b P (run N b h P σ t) (σ t)).status j = .transit p at hs
    change p.val < N.degree ((step N b P (run N b h P σ t) (σ t)).pos j)
    set c := run N b h P σ t
    by_cases hje : j = (σ t).1
    · generalize σ t = E at hje hs ⊢
      obtain ⟨i, x⟩ := E
      simp only at hje
      subst hje
      cases x with
      | false => simp only [step_false] at hs ⊢; exact ih p hs
      | true =>
        cases hc : c.status j with
        | here =>
          rw [step_here N b P c j hc] at hs ⊢
          simp only [actStep, Function.update_self] at hs ⊢
          unfold afterAct at hs
          split at hs
          · cases hs
          · split_ifs at hs with hp
            · cases hs; exact hp
          · cases hs
        | transit q =>
          rw [step_transit N b P c j q hc] at hs
          unfold arriveStep at hs
          split_ifs at hs <;> simp at hs
        | dead => rw [step_dead N b P c j hc] at hs ⊢; exact ih p hs
        | done o => rw [step_done N b P c j o hc] at hs ⊢; exact ih p hs
    · rw [(step_other N b P c (σ t) j hje).2.1] at hs
      rw [(step_other N b P c (σ t) j hje).1]
      exact ih p hs

/-! ## Executions on two networks whose nodes correspond -/

section Sim

variable {V₁ V₂ : Type*}

/-- The configuration `c₂` (on the network `N₂`) is the image of `c₁` (on `N₁`) under the
correspondence of nodes `f`, with `g` a section of `f` (`f ∘ g = id`) used to read the
whiteboards. -/
def SimRel (f : V₁ → V₂) (g : V₂ → V₁) (c₁ : Config V₁ S W D k) (c₂ : Config V₂ S W D k) :
    Prop :=
  c₂.pos = f ∘ c₁.pos ∧ c₂.status = c₁.status ∧ c₂.entry = c₁.entry ∧ c₂.state = c₁.state ∧
    c₂.board = c₁.board ∘ g

lemma simRel_init (P : Protocol S W D) (f : V₁ → V₂) (g : V₂ → V₁) (h₁ : V₁) (h₂ : V₂)
    (hh : f h₁ = h₂) : SimRel f g (init (k := k) P h₁) (init P h₂) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext i; simp [init, hh]

/-- **One step of the two executions corresponds**, when the networks agree, under `f`,
where the step reads them. -/
lemma simRel_step (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ : V₁) (b₂ : V₂) (P : Protocol S W D)
    (f : V₁ → V₂) (g : V₂ → V₁) (hfg : ∀ y, f (g y) = y)
    (c₁ : Config V₁ S W D k) (c₂ : Config V₂ S W D k) (e : Fin k × Bool)
    (hR : SimRel f g c₁ c₂)
    (hact : e.2 = true → c₁.status e.1 = .here →
      g (f (c₁.pos e.1)) = c₁.pos e.1 ∧ N₂.degree (f (c₁.pos e.1)) = N₁.degree (c₁.pos e.1))
    (harr : ∀ p, e.2 = true → c₁.status e.1 = .transit p →
      (N₁.nbr (c₁.pos e.1) p = b₁ ↔ N₂.nbr (f (c₁.pos e.1)) p = b₂) ∧
      (N₁.nbr (c₁.pos e.1) p ≠ b₁ →
        N₂.nbr (f (c₁.pos e.1)) p = f (N₁.nbr (c₁.pos e.1) p) ∧
        N₂.rev (f (c₁.pos e.1)) p = N₁.rev (c₁.pos e.1) p)) :
    SimRel f g (step N₁ b₁ P c₁ e) (step N₂ b₂ P c₂ e) := by
  obtain ⟨hpos, hst, hent, hstate, hbd⟩ := hR
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simpa using ⟨hpos, hst, hent, hstate, hbd⟩
  | true =>
    simp only at hact harr
    have hpi : c₂.pos i = f (c₁.pos i) := by rw [hpos]; rfl
    cases hs : c₁.status i with
    | here =>
      have hs2 : c₂.status i = .here := by rw [hst, hs]
      obtain ⟨hgf, hdeg⟩ := hact trivial hs
      rw [step_here _ _ _ c₁ i hs, step_here _ _ _ c₂ i hs2]
      have hview : viewOf N₂ c₂ i = viewOf N₁ c₁ i := by
        simp only [viewOf, hpi, hdeg, hbd, Function.comp, hgf, hent]
      have hsi : c₂.state i = c₁.state i := by rw [hstate]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [actStep, hpos]
      · simp only [actStep, hview, hpi, hst, hsi]
        congr 1
        unfold afterAct
        split <;> simp [hdeg]
      · simp [actStep, hent]
      · simp [actStep, hview, hstate]
      · funext y
        simp only [actStep, hview, Function.comp, hpi, hsi]
        by_cases hy : y = f (c₁.pos i)
        · subst hy; simp [hgf]
        · have hgy : g y ≠ c₁.pos i := fun hc => hy (by rw [← hc, hfg])
          rw [Function.update_of_ne hy, Function.update_of_ne hgy, hbd]
          rfl
    | transit p =>
      have hs2 : c₂.status i = .transit p := by rw [hst, hs]
      obtain ⟨hiff, hlink⟩ := harr p trivial hs
      rw [step_transit _ _ _ c₁ i p hs, step_transit _ _ _ c₂ i p hs2]
      unfold arriveStep
      rw [hpi]
      by_cases hb : N₁.nbr (c₁.pos i) p = b₁
      · rw [if_pos hb, if_pos (hiff.mp hb)]
        exact ⟨hpos, by rw [hst], hent, hstate, hbd⟩
      · have hb2 : ¬ N₂.nbr (f (c₁.pos i)) p = b₂ := fun hc => hb (hiff.mpr hc)
        rw [if_neg hb, if_neg hb2]
        obtain ⟨h1, h2⟩ := hlink hb
        refine ⟨?_, by simp [hst], ?_, hstate, hbd⟩
        · funext j
          by_cases hj : j = i
          · subst hj; simp [h1]
          · simp [Function.update_of_ne hj, hpos]
        · funext j
          by_cases hj : j = i
          · subst hj; simp [h2]
          · simp [Function.update_of_ne hj, hent]
    | dead =>
      have hs2 : c₂.status i = .dead := by rw [hst, hs]
      rw [step_dead _ _ _ c₁ i hs, step_dead _ _ _ c₂ i hs2]
      exact ⟨hpos, hst, hent, hstate, hbd⟩
    | done o =>
      have hs2 : c₂.status i = .done o := by rw [hst, hs]
      rw [step_done _ _ _ c₁ i o hs, step_done _ _ _ c₂ i o hs2]
      exact ⟨hpos, hst, hent, hstate, hbd⟩

/-- **Two executions correspond** under the map of nodes `f` up to the instant `T`, when the
networks agree where each step before `T` reads them. -/
lemma run_sim (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ h₁ : V₁) (b₂ h₂ : V₂) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (f : V₁ → V₂) (g : V₂ → V₁) (hfg : ∀ y, f (g y) = y)
    (hh : f h₁ = h₂) (T : ℕ)
    (hact : ∀ t < T, (σ t).2 = true → (run N₁ b₁ h₁ P σ t).status (σ t).1 = .here →
      g (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) = (run N₁ b₁ h₁ P σ t).pos (σ t).1 ∧
      N₂.degree (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) =
        N₁.degree ((run N₁ b₁ h₁ P σ t).pos (σ t).1))
    (harr : ∀ t < T, ∀ p, (σ t).2 = true →
      (run N₁ b₁ h₁ P σ t).status (σ t).1 = .transit p →
      (N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p = b₁ ↔
        N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p = b₂) ∧
      (N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p ≠ b₁ →
        N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
          f (N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p) ∧
        N₂.rev (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
          N₁.rev ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p)) :
    ∀ t ≤ T, SimRel f g (run N₁ b₁ h₁ P σ t) (run N₂ b₂ h₂ P σ t) := by
  intro t ht
  induction t with
  | zero => exact simRel_init P f g h₁ h₂ hh
  | succ t ih =>
    exact simRel_step N₁ N₂ b₁ b₂ P f g hfg _ _ (σ t) (ih (by omega))
      (hact t (by omega)) (harr t (by omega))

end Sim

/-! ## Lemma 2.1 across two networks -/

section Transfer

variable {V₁ V₂ : Type*}

/-- The configuration `c₂` (on `N₂`) is the image of `c₁` (on `N₁`, black hole at `b₁`) under
the map of nodes `f`, except that the agents destroyed at `b₁` in `c₁` are still travelling in
`c₂`; `g` reads the whiteboards back. -/
def SlowSimRel (N₁ : Net V₁ D) (b₁ : V₁) (f : V₁ → V₂) (g : V₂ → V₁)
    (c₁ : Config V₁ S W D k) (c₂ : Config V₂ S W D k) : Prop :=
  c₂.pos = f ∘ c₁.pos ∧ c₂.entry = c₁.entry ∧ c₂.state = c₁.state ∧ c₂.board = c₁.board ∘ g ∧
  ∀ j, c₂.status j = c₁.status j ∨
    (c₁.status j = .dead ∧ ∃ p, c₂.status j = .transit p ∧ N₁.nbr (c₁.pos j) p = b₁)

lemma slowSimRel_step (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ : V₁) (b₂ : V₂) (P : Protocol S W D)
    (f : V₁ → V₂) (g : V₂ → V₁) (c₁ : Config V₁ S W D k) (c₂ : Config V₂ S W D k)
    (e : Fin k × Bool) (hR : SlowSimRel N₁ b₁ f g c₁ c₂)
    (hact : e.2 = true → c₁.status e.1 = .here →
      (∀ y, g y = c₁.pos e.1 → y = f (c₁.pos e.1)) ∧ g (f (c₁.pos e.1)) = c₁.pos e.1 ∧
      N₂.degree (f (c₁.pos e.1)) = N₁.degree (c₁.pos e.1))
    (harr : ∀ p, e.2 = true → c₁.status e.1 = .transit p → N₁.nbr (c₁.pos e.1) p ≠ b₁ →
      N₂.nbr (f (c₁.pos e.1)) p = f (N₁.nbr (c₁.pos e.1) p) ∧
      N₂.rev (f (c₁.pos e.1)) p = N₁.rev (c₁.pos e.1) p ∧ N₂.nbr (f (c₁.pos e.1)) p ≠ b₂) :
    SlowSimRel N₁ b₁ f g (step N₁ b₁ P c₁ e) (step N₂ b₂ P c₂ (slowEvent N₁ b₁ c₁ e)) := by
  obtain ⟨hpos, hent, hstate, hbd, hstat⟩ := hR
  obtain ⟨i, x⟩ := e
  have hpi : c₂.pos i = f (c₁.pos i) := by rw [hpos]; rfl
  cases x with
  | false =>
    have : slowEvent N₁ b₁ c₁ (i, false) = (i, false) := by unfold slowEvent; split_ifs <;> rfl
    rw [this, step_false, step_false]
    exact ⟨hpos, hent, hstate, hbd, hstat⟩
  | true =>
    simp only at hact harr
    cases hs : c₁.status i with
    | here =>
      have hse : slowEvent N₁ b₁ c₁ (i, true) = (i, true) := by
        unfold slowEvent; rw [if_neg]; simp [hs]
      have hs2 : c₂.status i = .here := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      obtain ⟨hgx, hgf, hdeg⟩ := hact trivial hs
      rw [hse, step_here _ _ _ c₁ i hs, step_here _ _ _ c₂ i hs2]
      have hview : viewOf N₂ c₂ i = viewOf N₁ c₁ i := by
        simp only [viewOf, hpi, hdeg, hbd, Function.comp, hgf, hent]
      have hsi : c₂.state i = c₁.state i := by rw [hstate]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [actStep, hpos]
      · simp [actStep, hent]
      · simp [actStep, hview, hstate]
      · funext y
        simp only [actStep, hview, Function.comp, hpi, hsi]
        by_cases hy : y = f (c₁.pos i)
        · subst hy; simp [hgf]
        · have hgy : g y ≠ c₁.pos i := fun hc => hy (hgx y hc)
          rw [Function.update_of_ne hy, Function.update_of_ne hgy, hbd]
          rfl
      · intro j
        by_cases hj : j = i
        · subst hj; left
          simp only [actStep, hview, hpi, hsi, Function.update_self]
          unfold afterAct; split <;> simp [hdeg]
        · simp only [actStep, Function.update_of_ne hj]
          exact hstat j
    | transit p =>
      have hs2 : c₂.status i = .transit p := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      by_cases hb : N₁.nbr (c₁.pos i) p = b₁
      · have hse : slowEvent N₁ b₁ c₁ (i, true) = (i, false) := by
          unfold slowEvent; rw [if_pos]; exact Or.inl ⟨p, hs, hb⟩
        rw [hse, step_false, step_transit _ _ _ c₁ i p hs]
        unfold arriveStep
        rw [if_pos hb]
        refine ⟨hpos, hent, hstate, hbd, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; right; exact ⟨by simp, p, hs2, hb⟩
        · simp only [Function.update_of_ne hj]; exact hstat j
      · have hse : slowEvent N₁ b₁ c₁ (i, true) = (i, true) := by
          unfold slowEvent; rw [if_neg]; simp [hs, hb]
        obtain ⟨h1, h2, h3⟩ := harr p trivial hs hb
        rw [hse, step_transit _ _ _ c₁ i p hs, step_transit _ _ _ c₂ i p hs2]
        unfold arriveStep
        rw [if_neg hb, hpi, if_neg h3]
        refine ⟨?_, ?_, hstate, hbd, fun j => ?_⟩
        · funext j
          by_cases hj : j = i
          · subst hj; simp [h1]
          · simp [Function.update_of_ne hj, hpos]
        · funext j
          by_cases hj : j = i
          · subst hj; simp [h2]
          · simp [Function.update_of_ne hj, hent]
        · by_cases hj : j = i
          · subst hj; left; simp
          · simp only [Function.update_of_ne hj]
            rcases hstat j with h | ⟨h4, q, h5, h6⟩
            · exact Or.inl h
            · exact Or.inr ⟨h4, q, h5, h6⟩
    | dead =>
      have hse : slowEvent N₁ b₁ c₁ (i, true) = (i, false) := by
        unfold slowEvent; rw [if_pos]; exact Or.inr hs
      rw [hse, step_false, step_dead _ _ _ c₁ i hs]
      exact ⟨hpos, hent, hstate, hbd, hstat⟩
    | done o =>
      have hse : slowEvent N₁ b₁ c₁ (i, true) = (i, true) := by
        unfold slowEvent; rw [if_neg]; simp [hs]
      have hs2 : c₂.status i = .done o := by
        rcases hstat i with h1 | ⟨h1, -⟩
        · rw [h1, hs]
        · rw [hs] at h1; cases h1
      rw [hse, step_done _ _ _ c₁ i o hs, step_done _ _ _ c₂ i o hs2]
      exact ⟨hpos, hent, hstate, hbd, hstat⟩

/-- **Lemma 2.1 across two networks** (the argument of [Dobrev2006Searching], Corollary 2.4, and
of [Dobrev2007Ring], Lemma 2).  Let an execution on `N₁` (black hole at `b₁`) be solved at `T`,
and let a second network `N₂` look the same to the agents, through the map of nodes `f`, at
every step before `T` that does not deliver an agent to `b₁` (and let no such step deliver an
agent to `b₂`).  Delaying the agents destroyed at `b₁` gives an execution on `N₂` in which the
agents see exactly what they saw on `N₁`; if a terminated agent's report is wrong on `N₂`, this
fair execution is never solved.  Stated for any output criteria `Ok₁` (on `N₁`; only its
having a survivor is read) and `Ok₂` (on `N₂`). -/
theorem transfer_by (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ h₁ : V₁) (b₂ h₂ : V₂)
    (P : Protocol S W D) (Ok₁ : V₁ → V₁ → List (Fin D) → Prop)
    (Ok₂ : V₂ → V₂ → List (Fin D) → Prop) (f : V₁ → V₂) (g : V₂ → V₁) (hh : f h₁ = h₂)
    (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hact : ∀ t < T, (σ t).2 = true → (run N₁ b₁ h₁ P σ t).status (σ t).1 = .here →
      (∀ y, g y = (run N₁ b₁ h₁ P σ t).pos (σ t).1 → y = f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) ∧
      g (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) = (run N₁ b₁ h₁ P σ t).pos (σ t).1 ∧
      N₂.degree (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) =
        N₁.degree ((run N₁ b₁ h₁ P σ t).pos (σ t).1))
    (harr : ∀ t < T, ∀ p, (σ t).2 = true → (run N₁ b₁ h₁ P σ t).status (σ t).1 = .transit p →
      N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p ≠ b₁ →
      N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
        f (N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p) ∧
      N₂.rev (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
        N₁.rev ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p ∧
      N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p ≠ b₂)
    (hsol : SolvedBy Ok₁ b₁ (run N₁ b₁ h₁ P σ T))
    (hwrong : ∃ i out, (run N₁ b₁ h₁ P σ T).status i = .done out ∧
      ¬ Ok₂ b₂ (f ((run N₁ b₁ h₁ P σ T).pos i)) out) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ SolvedBy Ok₂ b₂ (run N₂ b₂ h₂ P σ' t) := by
  obtain ⟨⟨i₀, -⟩, -⟩ := hsol
  have hk : 0 < k := Fin.pos i₀
  refine ⟨slowSched N₁ P h₁ b₁ σ T hk, slowSched_fair N₁ P h₁ b₁ σ T hk, ?_⟩
  set σ' := slowSched N₁ P h₁ b₁ σ T hk
  have hrel : ∀ t ≤ T, SlowSimRel N₁ b₁ f g (run N₁ b₁ h₁ P σ t) (run N₂ b₂ h₂ P σ' t) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨?_, rfl, rfl, rfl, fun j => Or.inl rfl⟩
      funext j; simp [run, init, hh]
    | succ t ih =>
      have hσ' : σ' t = slowEvent N₁ b₁ (run N₁ b₁ h₁ P σ t) (σ t) := by
        simp [σ', slowSched, show t < T by omega]
      show SlowSimRel N₁ b₁ f g (step N₁ b₁ P (run N₁ b₁ h₁ P σ t) (σ t))
        (step N₂ b₂ P (run N₂ b₂ h₂ P σ' t) (σ' t))
      rw [hσ']
      exact slowSimRel_step N₁ N₂ b₁ b₂ P f g _ _ _ (ih (by omega)) (hact t (by omega))
        (harr t (by omega))
  obtain ⟨hpos, -, -, -, hstat⟩ := hrel T le_rfl
  obtain ⟨i, out, hd, hw⟩ := hwrong
  have hd' : (run N₂ b₂ h₂ P σ' T).status i = .done out := by
    rcases hstat i with h1 | ⟨h1, -⟩
    · rw [h1, hd]
    · rw [hd] at h1; cases h1
  apply not_solvedBy_of_wrong_done N₂ b₂ P h₂ σ' Ok₂ T i out hd'
  rw [hpos]
  exact hw

/-- **Lemma 2.1 across two networks**, for the goal `Solved`: the instance of `transfer_by`
for the criterion `Reaches` on both networks. -/
theorem transfer (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ h₁ : V₁) (b₂ h₂ : V₂)
    (P : Protocol S W D) (f : V₁ → V₂) (g : V₂ → V₁) (hh : f h₁ = h₂)
    (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hact : ∀ t < T, (σ t).2 = true → (run N₁ b₁ h₁ P σ t).status (σ t).1 = .here →
      (∀ y, g y = (run N₁ b₁ h₁ P σ t).pos (σ t).1 → y = f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) ∧
      g (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) = (run N₁ b₁ h₁ P σ t).pos (σ t).1 ∧
      N₂.degree (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) =
        N₁.degree ((run N₁ b₁ h₁ P σ t).pos (σ t).1))
    (harr : ∀ t < T, ∀ p, (σ t).2 = true → (run N₁ b₁ h₁ P σ t).status (σ t).1 = .transit p →
      N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p ≠ b₁ →
      N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
        f (N₁.nbr ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p) ∧
      N₂.rev (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p =
        N₁.rev ((run N₁ b₁ h₁ P σ t).pos (σ t).1) p ∧
      N₂.nbr (f ((run N₁ b₁ h₁ P σ t).pos (σ t).1)) p ≠ b₂)
    (hsol : Solved N₁ b₁ (run N₁ b₁ h₁ P σ T))
    (hwrong : ∃ i out, (run N₁ b₁ h₁ P σ T).status i = .done out ∧
      follow N₂ (f ((run N₁ b₁ h₁ P σ T).pos i)) out ≠ some b₂) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ Solved N₂ b₂ (run N₂ b₂ h₂ P σ' t) :=
  transfer_by N₁ N₂ b₁ h₁ b₂ h₂ P (Reaches N₁) (Reaches N₂) f g hh σ T hact harr hsol hwrong

end Transfer

/-! ## Two useful facts -/

/-- The round-robin schedule: the agents complete their actions in turn. -/
def roundRobin (k : ℕ) (hk : 0 < k) : ℕ → Fin k × Bool := fun t => (⟨t % k, Nat.mod_lt _ hk⟩, true)

lemma roundRobin_fair (k : ℕ) (hk : 0 < k) : Fair (roundRobin k hk) := by
  intro i t
  refine ⟨k * t + i.val, by nlinarith [i.isLt], ?_⟩
  have : (k * t + i.val) % k = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  simp [roundRobin, this]

/-- No agent ever stands at the black hole. -/
lemma pos_ne_black (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (hhb : h ≠ b) (t : ℕ) (i : Fin k) : (run N b h P σ t).pos i ≠ b := by
  induction t with
  | zero => exact hhb
  | succ t ih =>
    change (step N b P (run N b h P σ t) (σ t)).pos i ≠ b
    set C := run N b h P σ t
    by_cases hi : i = (σ t).1
    · generalize σ t = E at hi
      obtain ⟨j, x⟩ := E
      simp only at hi
      subst hi
      cases x with
      | false => simpa using ih
      | true =>
        cases hs : C.status i with
        | here => rw [step_here _ _ _ C i hs]; exact ih
        | dead => rw [step_dead _ _ _ C i hs]; exact ih
        | done o => rw [step_done _ _ _ C i o hs]; exact ih
        | transit p =>
          rw [step_transit _ _ _ C i p hs]
          unfold arriveStep
          by_cases hb : N.nbr (C.pos i) p = b
          · rw [if_pos hb]; exact ih
          · rw [if_neg hb]; simpa using hb
    · rw [(step_other _ _ _ C (σ t) i hi).1]; exact ih

/-! ## Rings -/

section Ring

lemma zmod_natCast_ne_zero {n a : ℕ} (ha : 0 < a) (han : a < n) : ((a : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd ha h) (by omega)

/-- The (oriented) **ring** of `n ≥ 3` nodes, with ports `Fin D` (`D ≥ 2`): the port `0` of `x`
leads to `x + 1`, the port `1` to `x - 1`. -/
def ring (n : ℕ) (hn : 3 ≤ n) (D : ℕ) (hD : 2 ≤ D) : PortGraph (ZMod n) D where
  degree := fun _ => 2
  degree_le := fun _ => hD
  nbr := fun x p => if p.val = 0 then x + 1 else x - 1
  nbr_inj := by
    intro x p q hp hq hpq
    have h2 : ((2 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
    have hp' : p.val = 0 ∨ p.val = 1 := by omega
    have hq' : q.val = 0 ∨ q.val = 1 := by omega
    rcases hp' with h1 | h1 <;> rcases hq' with h3 | h3
    · exact absurd (Fin.ext (h1.trans h3.symm)) hpq
    · simp only [h1, h3, if_true, one_ne_zero, if_false]
      intro h; apply h2; push_cast; linear_combination h
    · simp only [h1, h3, if_true, one_ne_zero, if_false]
      intro h; apply h2; push_cast; linear_combination -h
    · exact absurd (Fin.ext (h1.trans h3.symm)) hpq
  rev := fun _ p => if p.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  rev_valid := by intro x p _; split_ifs <;> simp
  rev_spec := by
    intro x p hp
    by_cases h : p.val = 0
    · simp [h]
    · simp [h]

variable {n : ℕ} (hn : 3 ≤ n) {D : ℕ} (hD : 2 ≤ D)

lemma ring_nbr (x : ZMod n) (p : Fin D) :
    (net (ring n hn D hD)).nbr x p = if p.val = 0 then x + 1 else x - 1 := rfl

lemma ring_rev (x : ZMod n) (p : Fin D) :
    (net (ring n hn D hD)).rev x p = if p.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := rfl

lemma ring_noLoops : NoLoops (ring n hn D hD) := by
  intro x p _
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  show (if p.val = 0 then x + 1 else x - 1) ≠ x
  split_ifs
  · intro h; apply h1; push_cast; linear_combination h
  · intro h; apply h1; push_cast; linear_combination -h

/-- **The ring is 2-connected**: removing a node `z`, every other node reaches `z + 1` by
walking backwards. -/
lemma ring_twoConnected [NeZero n] : TwoConnected (ring n hn D hD) := by
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨by rw [ZMod.card]; exact hn, ?_⟩
  intro z x y hx hy
  set R : ZMod n → ZMod n → Prop := fun a c => a ≠ z ∧ c ≠ z ∧ Adj (ring n hn D hD) a c
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  have hz1 : z + 1 ≠ z := by intro h; apply h1; push_cast; linear_combination h
  have adj_back : ∀ a, Adj (ring n hn D hD) a (a - 1) := fun a =>
    ⟨⟨1, by omega⟩, show (1 : ℕ) < 2 by norm_num,
      show (if (1 : ℕ) = 0 then a + 1 else a - 1) = a - 1 by simp⟩
  -- every node other than `z` walks backwards to `z + 1`
  have walk : ∀ d : ℕ, ∀ a, a ≠ z → (a - (z + 1)).val = d → Relation.ReflTransGen R a (z + 1) := by
    intro d
    induction d with
    | zero =>
      intro a _ hd
      rw [ZMod.val_eq_zero, sub_eq_zero] at hd
      rw [hd]
    | succ d ih =>
      intro a ha hd
      have ha1 : a - 1 ≠ z := by
        intro h
        have : a - (z + 1) = 0 := by rw [← h]; ring
        rw [this, ZMod.val_zero] at hd; omega
      have hv : (a - 1 - (z + 1)).val = d := by
        have : a - 1 - (z + 1) = (a - (z + 1)) - 1 := by ring
        rw [this, ZMod.val_sub (by rw [ZMod.val_one, hd]; omega), ZMod.val_one, hd]; rfl
      exact Relation.ReflTransGen.head ⟨ha, ha1, adj_back a⟩ (ih (a - 1) ha1 hv)
  have back : ∀ a c, Relation.ReflTransGen R a c → Relation.ReflTransGen R c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc, p, hp, rfl⟩ := hbc
      exact Relation.ReflTransGen.head ⟨hc, hb, (ring n hn D hD).rev _ p,
        (ring n hn D hD).rev_valid _ p hp, (ring n hn D hD).rev_spec _ p hp⟩ ih
  exact (walk _ x hx rfl).trans (back _ _ (walk _ y hy rfl))

end Ring

/-! ## The size of the network must be known -/

/-- The nodes of the 3-node ring other than the black hole `1`, sent to the 5-node ring in which
`1` has been replaced by the three nodes `1, 2, 3`. -/
def f35 (x : ZMod 3) : ZMod 5 := if x = 0 then 0 else if x = 2 then 4 else 2

/-- Reading back: the three new nodes are read as the black hole `1`. -/
def g53 (y : ZMod 5) : ZMod 3 := if y = 0 then 0 else if y = 4 then 2 else 1

/-- **Without knowing the size of the network, the black hole cannot be located**
([Dobrev2007Ring], Lemma 2; [Dobrev2006Searching], Corollary 2.4).  No protocol, with any
number of agents, locates the black hole both on the ring of 3 nodes (black hole at `1`) and
on the ring of 5 nodes (black hole anywhere): the agents cannot tell the slow links of the
larger ring from the black hole of the smaller one. -/
theorem rings_size_unknown {S W : Type*} (D : ℕ) (hD : 2 ≤ D) (P : Protocol S W D) (k : ℕ) :
    ¬ Solves (ring 3 le_rfl D hD) 0 1 P k ∨
      ∃ b : ZMod 5, b ≠ 0 ∧ ¬ Solves (ring 5 (by norm_num) D hD) 0 b P k := by
  by_cases hk : k = 0
  · subst hk; exact Or.inl (not_solves_zero _ _ _ _)
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  set σ := roundRobin k hkpos
  set N₁ := net (ring 3 le_rfl D hD)
  set N₂ := net (ring 5 (by norm_num) D hD)
  by_cases hsol : ∃ T, Solved N₁ 1 (run N₁ 1 0 P σ T)
  · obtain ⟨T, hT⟩ := hsol
    right
    obtain ⟨⟨i, hi⟩, hall⟩ := hT
    obtain ⟨out, hd, -⟩ := hall i hi
    -- the node of the 5-node ring the report of `i` leads to; the black hole goes elsewhere
    set w := follow N₂ (f35 ((run N₁ 1 0 P σ T).pos i)) out
    obtain ⟨b₂, hb₂, hb₂0, hb₂w⟩ : ∃ b₂ : ZMod 5, (b₂ = 1 ∨ b₂ = 2) ∧ b₂ ≠ 0 ∧ w ≠ some b₂ := by
      by_cases hw : w = some 1
      · exact ⟨2, Or.inr rfl, by decide, by rw [hw]; decide⟩
      · exact ⟨1, Or.inl rfl, by decide, hw⟩
    refine ⟨b₂, hb₂0, not_solves_of_fails ?_⟩
    have hpos : ∀ t j, (run N₁ 1 0 P σ t).pos j = 0 ∨ (run N₁ 1 0 P σ t).pos j = 2 := by
      intro t j
      have := pos_ne_black N₁ 1 0 P σ (by decide) t j
      generalize (run N₁ 1 0 P σ t).pos j = x at this
      revert x; decide
    refine transfer N₁ N₂ 1 0 b₂ 0 P f35 g53 (by decide) σ T ?_ ?_ ⟨⟨i, hi⟩, hall⟩
      ⟨i, out, hd, hb₂w⟩
    · intro t _ _ _
      refine ⟨?_, ?_, rfl⟩ <;> rcases hpos t (σ t).1 with h | h <;> rw [h] <;> decide
    · intro t _ p _ hst hne
      have hp2 : p.val < 2 := transit_valid N₁ 1 0 P σ t _ p hst
      clear hst
      rw [ring_nbr] at hne ⊢
      rw [ring_nbr, ring_rev, ring_rev]
      refine ⟨?_, rfl, ?_⟩
      · have : p.val = 0 ∨ p.val = 1 := by omega
        rcases this with hp | hp <;> simp only [hp] at hne ⊢ <;>
          rcases hpos t (σ t).1 with h | h <;> rw [h] at hne ⊢ <;> revert hne <;> decide
      · have : p.val = 0 ∨ p.val = 1 := by omega
        rcases this with hp | hp <;> simp only [hp] at hne ⊢ <;>
          rcases hb₂ with hb | hb <;> subst hb <;>
          rcases hpos t (σ t).1 with h | h <;> rw [h] at hne ⊢ <;> revert hne <;> decide
  · push Not at hsol
    exact Or.inl (not_solves_of_fails ⟨σ, roundRobin_fair k hkpos, hsol⟩)

/-! ## One agent never suffices -/

/-- **A single agent cannot locate the black hole** ([Dobrev2006Searching], §2.2.2: "As the
first move of the single agent might lead to the Bh, it follows that at least two agents are
needed to locate the Bh"; [Dobrev2007Ring], Lemma 1).

On every simple graph with at least two nodes besides the home base, for every protocol run
by one agent, there is a position of the black hole and a fair execution that is never
solved.  The proof is the paper's: before its first move the agent sees the same thing
wherever the black hole is; the adversary puts the black hole behind the port of its first
move.  If the agent never moves, it cannot tell the two other nodes apart (Lemma 2.1). -/
theorem one_agent_fails (G : PortGraph V D) (hG : NoLoops G) (P : Protocol S W D)
    (h u v : V) (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v) :
    ∃ b, b ≠ h ∧ Fails G h b P 1 := by
  set σ : ℕ → Fin 1 × Bool := fun _ => (0, true) with hσ
  have hfair : Fair σ := fun i t => ⟨t, le_rfl, by ext <;> simp [hσ, Fin.fin_one_eq_zero i]⟩
  set N := net G
  -- does the agent ever leave the home base (in the execution with the black hole at `u`)?
  by_cases hmove : ∃ t p, (run N u h P σ t).status 0 = .transit p
  · classical
    let t₀ := Nat.find hmove
    obtain ⟨p, hp⟩ := Nat.find_spec hmove
    have hbefore : ∀ t < t₀, ∀ p, (run N u h P σ t).status 0 ≠ .transit p :=
      fun t ht p hp' => Nat.find_min hmove ht ⟨p, hp'⟩
    -- the agent is at the home base until `t₀`
    have hpos : ∀ t ≤ t₀, (run N u h P σ t).pos 0 = h := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        change (step N u P (run N u h P σ t) (σ t)).pos 0 = h
        rw [step_pos_of_not_transit N u P _ _ 0 (hbefore t (by omega))]
        exact ih (by omega)
    set b := G.nbr h p
    have hpv : p.val < G.degree h := by
      have := transit_valid N u h P σ t₀ 0 p hp
      rwa [hpos t₀ le_rfl] at this
    have hbh : b ≠ h := hG h p hpv
    refine ⟨b, hbh, σ, hfair, ?_⟩
    have heq : ∀ t ≤ t₀, run N u h P σ t = run N b h P σ t :=
      run_eq_of_no_delivery N u b h P σ t₀ fun t ht q _ => by
        have : (σ t).1 = 0 := Fin.fin_one_eq_zero _
        rw [this]; exact hbefore t ht q
    -- the agent is destroyed at the instant `t₀ + 1`
    have hdead : (run N b h P σ (t₀ + 1)).status 0 = .dead := by
      change (step N b P (run N b h P σ t₀) (0, true)).status 0 = .dead
      have hs : (run N b h P σ t₀).status 0 = .transit p := by rw [← heq t₀ le_rfl]; exact hp
      have hp0 : (run N b h P σ t₀).pos 0 = h := by rw [← heq t₀ le_rfl]; exact hpos t₀ le_rfl
      rw [step_transit N b P _ 0 p hs]
      unfold arriveStep
      rw [if_pos (by rw [hp0]; rfl)]
      simp
    intro T ⟨⟨i, hi⟩, hall⟩
    rw [Fin.fin_one_eq_zero i] at hi
    rcases le_or_gt T t₀ with hT | hT
    · obtain ⟨o, ho, -⟩ := hall 0 hi
      have := (done_stable N b P h σ hT 0 o ho).1
      rw [← heq t₀ le_rfl, hp] at this
      cases this
    · exact hi (dead_stable N b P h σ (by omega) 0 hdead)
  · -- the agent never leaves: the executions with the black hole at `u` and at `v` agree
    push Not at hmove
    have heq : ∀ t, run N u h P σ t = run N v h P σ t := fun t =>
      run_eq_of_no_delivery N u v h P σ t (fun t' _ q _ => by
        have : (σ t').1 = 0 := Fin.fin_one_eq_zero _
        rw [this]; exact hmove t' q) t le_rfl
    by_cases hsol : ∃ T, Solved N u (run N u h P σ T)
    · obtain ⟨T, ⟨i, hi⟩, hall⟩ := hsol
      obtain ⟨o, ho, hf⟩ := hall i hi
      refine ⟨v, hv, σ, hfair, ?_⟩
      apply not_solved_of_wrong_done N v P h σ T i o (by rw [← heq]; exact ho)
      rw [← heq, hf]
      simpa using huv
    · push Not at hsol
      exact ⟨u, hu, σ, hfair, hsol⟩

/-! ## The model is not degenerate: two agents solve the triangle -/

section Triangle

/-- The other port of a node of degree two. -/
def flip (e : Fin 2) : Fin 2 := ⟨1 - e.val, by omega⟩

/-- **The two-agent protocol of the triangle.**  The agent with identifier `i` leaves the
home base through the port `i`; on arrival it terminates and reports the other port of the
node it reached. -/
noncomputable def triangleProtocol : Protocol (Fin 2) Unit 2 where
  init := fun n => ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := ()
  act := fun s v => match v.entry with
    | none => (s, (), .go s)
    | some e => (s, (), .stop [flip e])

@[simp] lemma triangleProtocol_act_fst (s : Fin 2) (v : View Unit 2) :
    (triangleProtocol.act s v).1 = s := by
  obtain ⟨d, w, e⟩ := v; cases e <;> rfl

/-- The number of instants before `t` at which the agent `i` completes an action. -/
def count (σ : ℕ → Fin k × Bool) (i : Fin k) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun t' => σ t' = (i, true))).card

lemma count_succ (σ : ℕ → Fin k × Bool) (i : Fin k) (t : ℕ) :
    count σ i (t + 1) = count σ i t + if σ t = (i, true) then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma count_mono (σ : ℕ → Fin k × Bool) (i : Fin k) {t t' : ℕ} (h : t ≤ t') :
    count σ i t ≤ count σ i t' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

lemma count_unbounded (σ : ℕ → Fin k × Bool) (hσ : Fair σ) (i : Fin k) (n : ℕ) :
    ∃ t, n ≤ count σ i t := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', htt, he⟩ := hσ i t
    refine ⟨t' + 1, ?_⟩
    rw [count_succ, if_pos he]
    have := count_mono σ i htt
    omega

variable {V : Type*} (G : PortGraph V 2) (h b : V)

/-- The phase of the agent `i` after `n` actions: its node, its status and its entry port. -/
noncomputable def triPhase (i : Fin 2) : ℕ → V × Status 2 × Option (Fin 2)
  | 0 => (h, .here, none)
  | 1 => (h, .transit i, none)
  | n + 2 =>
    if G.nbr h i = b then (h, .dead, none)
    else if n = 0 then (G.nbr h i, .here, some (G.rev h i))
    else (G.nbr h i, .done [flip (G.rev h i)], some (G.rev h i))

lemma triangle_phase (hdeg : ∀ x, G.degree x = 2) (σ : ℕ → Fin 2 × Bool) (t : ℕ) (i : Fin 2) :
    ((run (net G) b h triangleProtocol σ t).pos i, (run (net G) b h triangleProtocol σ t).status i,
      (run (net G) b h triangleProtocol σ t).entry i) = triPhase G h b i (count σ i t) ∧
    (run (net G) b h triangleProtocol σ t).state i = i := by
  induction t generalizing i with
  | zero =>
    refine ⟨by simp [run, init, count, triPhase], ?_⟩
    simp only [run, init, triangleProtocol]
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [count_succ]
    change ((step (net G) b triangleProtocol (run (net G) b h triangleProtocol σ t) (σ t)).pos i,
      (step (net G) b triangleProtocol (run (net G) b h triangleProtocol σ t) (σ t)).status i,
      (step (net G) b triangleProtocol (run (net G) b h triangleProtocol σ t) (σ t)).entry i) = _ ∧
      (step (net G) b triangleProtocol (run (net G) b h triangleProtocol σ t) (σ t)).state i = i
    set c := run (net G) b h triangleProtocol σ t
    obtain ⟨hph, hst⟩ := ih i
    by_cases he : σ t = (i, true)
    · rw [he, if_pos rfl]
      set n := count σ i t
      match hn : n, hph with
      | 0, hph =>
        simp only [triPhase, Prod.mk.injEq] at hph
        obtain ⟨hp, hs, hen⟩ := hph
        rw [step_here _ _ _ c i hs]
        refine ⟨?_, by simp [actStep, hst]⟩
        simp [actStep, viewOf, triangleProtocol, hen, hst, afterAct, triPhase, hp, net, hdeg,
          Fin.is_le]
      | 1, hph =>
        simp only [triPhase, Prod.mk.injEq] at hph
        obtain ⟨hp, hs, hen⟩ := hph
        rw [step_transit _ _ _ c i i hs]
        unfold arriveStep
        by_cases hb : G.nbr h i = b
        · rw [if_pos (by rw [hp]; exact hb)]
          simp [triPhase, hb, hp, hen, hst]
        · rw [if_neg (by rw [hp]; exact hb)]
          simp [triPhase, hb, hp, hst, net]
      | m + 2, hph =>
        by_cases hb : G.nbr h i = b
        · simp only [triPhase, hb, if_true, Prod.mk.injEq] at hph
          obtain ⟨hp, hs, hen⟩ := hph
          rw [step_dead _ _ _ c i hs]
          simp [triPhase, hb, hp, hs, hen, hst]
        · by_cases hm : m = 0
          · subst hm
            simp only [triPhase, hb, if_false, if_true, Prod.mk.injEq] at hph
            obtain ⟨hp, hs, hen⟩ := hph
            rw [step_here _ _ _ c i hs]
            refine ⟨?_, by simp [actStep, hst]⟩
            simp [actStep, viewOf, triangleProtocol, hen, hst, afterAct, triPhase, hp, hb]
          · simp only [triPhase, hb, hm, if_false, Prod.mk.injEq] at hph
            obtain ⟨hp, hs, hen⟩ := hph
            rw [step_done _ _ _ c i _ hs]
            refine ⟨?_, hst⟩
            simp [triPhase, hb, hp, hs, hen]
    · rw [if_neg he, add_zero]
      by_cases hi : i = (σ t).1
      · have hf : σ t = (i, false) := by
          rcases hσt : σ t with ⟨j, x⟩
          rw [hσt] at hi he
          simp only at hi
          subst hi
          cases x
          · rfl
          · exact absurd rfl he
        rw [hf, step_false]
        exact ⟨hph, hst⟩
      · obtain ⟨h1, h2, h3, h4⟩ := step_other _ _ _ c (σ t) i hi
        rw [h1, h2, h3, h4]
        exact ⟨hph, hst⟩

/-- Three distinct nodes of a three-node graph are all its nodes. -/
lemma eq_of_card_three [Fintype V] (hcard : Fintype.card V = 3) {a₁ a₂ a₃ x : V} (h12 : a₁ ≠ a₂)
    (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) : x = a₁ ∨ x = a₂ ∨ x = a₃ := by
  by_contra hx
  push Not at hx
  have hsub : ({x, a₁, a₂, a₃} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx.1, hx.2.1, hx.2.2]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have := Finset.card_le_univ ({x, a₁, a₂, a₃} : Finset V)
  omega

/-- **Two agents solve the black hole search on the triangle**, whatever its port labelling
and wherever the black hole: the model is not degenerate (some protocol meets the goal), and
the bound "two agents" of [Dobrev2006Searching], §2.2.2, is attained on this class. -/
theorem triangle_solves [Fintype V] (hcard : Fintype.card V = 3) (hdeg : ∀ x, G.degree x = 2)
    (hG : NoLoops G) (hbh : b ≠ h) : Solves G h b triangleProtocol 2 := by
  refine ⟨by norm_num, ?_⟩
  intro σ hσ
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 3
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 3
  refine ⟨max t₀ t₁, ?_⟩
  set T := max t₀ t₁
  have hc : ∀ i : Fin 2, 3 ≤ count σ i T := by
    intro i
    fin_cases i
    · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
    · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
  have hv : ∀ q : Fin 2, q.val < G.degree h := fun q => by rw [hdeg]; exact q.isLt
  -- the two neighbours of the home base
  have hy01 : G.nbr h 0 ≠ G.nbr h 1 := G.nbr_inj h 0 1 (hv 0) (hv 1) (by decide)
  have hy0 : G.nbr h 0 ≠ h := hG h 0 (hv 0)
  have hy1 : G.nbr h 1 ≠ h := hG h 1 (hv 1)
  -- the phase of each agent at `T`
  have hph : ∀ i : Fin 2, ∃ m, count σ i T = m + 3 := fun i => ⟨count σ i T - 3, by
    have := hc i; omega⟩
  -- the agent `i` that is not destroyed reports the black hole
  have hreport : ∀ i : Fin 2, G.nbr h i ≠ b →
      (run (net G) b h triangleProtocol σ T).status i = .done [flip (G.rev h i)] ∧
      (run (net G) b h triangleProtocol σ T).pos i = G.nbr h i := by
    intro i hib
    obtain ⟨m, hm⟩ := hph i
    have := (triangle_phase G h b hdeg σ T i).1
    rw [hm] at this
    simp only [triPhase, hib, if_false, show m + 1 ≠ 0 by omega, Prod.mk.injEq] at this
    exact ⟨this.2.1, this.1⟩
  have hdeadi : ∀ i : Fin 2, G.nbr h i = b →
      (run (net G) b h triangleProtocol σ T).status i = .dead := by
    intro i hib
    obtain ⟨m, hm⟩ := hph i
    have := (triangle_phase G h b hdeg σ T i).1
    rw [hm] at this
    simp only [triPhase, hib, if_true, Prod.mk.injEq] at this
    exact this.2.1
  -- the output of a surviving agent leads to the black hole
  have hcorrect : ∀ i : Fin 2, G.nbr h i ≠ b →
      follow (net G) (G.nbr h i) [flip (G.rev h i)] = some b := by
    intro i hib
    set y := G.nbr h i
    set e := G.rev h i
    have hyh : y ≠ h := hG h i (hv i)
    have hback : G.nbr y e = h := G.rev_spec h i (hv i)
    have hfe : flip e ≠ e := by
      unfold flip; intro hc; have := congrArg Fin.val hc; simp at this; omega
    have hfv : (flip e).val < G.degree y := by rw [hdeg]; exact (flip e).isLt
    have hev : e.val < G.degree y := by rw [hdeg]; exact e.isLt
    have hz1 : G.nbr y (flip e) ≠ y := hG y (flip e) hfv
    have hz2 : G.nbr y (flip e) ≠ h := by
      rw [← hback]; exact G.nbr_inj y (flip e) e hfv hev hfe
    simp only [follow, net, hfv, if_true]
    rcases eq_of_card_three hcard hyh.symm hbh.symm hib (x := G.nbr y (flip e)) with
      h1 | h1 | h1
    · exact absurd h1 hz2
    · exact absurd h1 hz1
    · rw [h1]
  -- the black hole is one of the two neighbours of the home base
  have hb01 : b = G.nbr h 0 ∨ b = G.nbr h 1 := by
    rcases eq_of_card_three hcard hy0.symm hy1.symm hy01 (x := b) with h1 | h1 | h1
    · exact absurd h1 hbh
    · exact Or.inl h1
    · exact Or.inr h1
  -- the survivor
  have hsurv : ∃ i : Fin 2, G.nbr h i ≠ b ∧ ∀ j, j ≠ i → G.nbr h j = b := by
    rcases hb01 with h1 | h1
    · exact ⟨1, fun hc => hy01 (h1.symm.trans hc.symm), fun j hj => by
        fin_cases j
        · exact h1.symm
        · exact absurd rfl hj⟩
    · exact ⟨0, fun hc => hy01 (hc.trans h1), fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · exact h1.symm⟩
  obtain ⟨i, hib, hother⟩ := hsurv
  refine ⟨⟨i, by rw [Alive, (hreport i hib).1]; simp⟩, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    obtain ⟨h1, h2⟩ := hreport j hib
    exact ⟨_, h1, by rw [h2]; exact hcorrect j hib⟩
  · exact absurd (hdeadi j (hother j hji)) hj

/-! ### The triangle with the covering output (10 Nov 2026)

The non-vacuity witness of the covering goal: the protocol of `triangleProtocol`, except that
the agent that arrives reports the walk back to the home base (`[e]`, the port it entered by)
instead of the path onwards to the black hole (`[flip e]`). -/

/-- **The two-agent protocol of the triangle, covering output.**  The agent with identifier
`i` leaves the home base through the port `i`; on arrival it terminates and reports the walk
back through the port it entered by. -/
noncomputable def triangleCoverProtocol : Protocol (Fin 2) Unit 2 where
  init := fun n => ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := ()
  act := fun s v => match v.entry with
    | none => (s, (), .go s)
    | some e => (s, (), .stop [e])

@[simp] lemma triangleCoverProtocol_act_fst (s : Fin 2) (v : View Unit 2) :
    (triangleCoverProtocol.act s v).1 = s := by
  obtain ⟨d, w, e⟩ := v; cases e <;> rfl

/-- The phase of the agent `i` of `triangleCoverProtocol` after `n` actions. -/
noncomputable def triCoverPhase (i : Fin 2) : ℕ → V × Status 2 × Option (Fin 2)
  | 0 => (h, .here, none)
  | 1 => (h, .transit i, none)
  | n + 2 =>
    if G.nbr h i = b then (h, .dead, none)
    else if n = 0 then (G.nbr h i, .here, some (G.rev h i))
    else (G.nbr h i, .done [G.rev h i], some (G.rev h i))

lemma triangleCover_phase (hdeg : ∀ x, G.degree x = 2) (σ : ℕ → Fin 2 × Bool) (t : ℕ) (i : Fin 2) :
    ((run (net G) b h triangleCoverProtocol σ t).pos i, (run (net G) b h triangleCoverProtocol σ t).status i,
      (run (net G) b h triangleCoverProtocol σ t).entry i) = triCoverPhase G h b i (count σ i t) ∧
    (run (net G) b h triangleCoverProtocol σ t).state i = i := by
  induction t generalizing i with
  | zero =>
    refine ⟨by simp [run, init, count, triCoverPhase], ?_⟩
    simp only [run, init, triangleCoverProtocol]
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [count_succ]
    change ((step (net G) b triangleCoverProtocol (run (net G) b h triangleCoverProtocol σ t) (σ t)).pos i,
      (step (net G) b triangleCoverProtocol (run (net G) b h triangleCoverProtocol σ t) (σ t)).status i,
      (step (net G) b triangleCoverProtocol (run (net G) b h triangleCoverProtocol σ t) (σ t)).entry i) = _ ∧
      (step (net G) b triangleCoverProtocol (run (net G) b h triangleCoverProtocol σ t) (σ t)).state i = i
    set c := run (net G) b h triangleCoverProtocol σ t
    obtain ⟨hph, hst⟩ := ih i
    by_cases he : σ t = (i, true)
    · rw [he, if_pos rfl]
      set n := count σ i t
      match hn : n, hph with
      | 0, hph =>
        simp only [triCoverPhase, Prod.mk.injEq] at hph
        obtain ⟨hp, hs, hen⟩ := hph
        rw [step_here _ _ _ c i hs]
        refine ⟨?_, by simp [actStep, hst]⟩
        simp [actStep, viewOf, triangleCoverProtocol, hen, hst, afterAct, triCoverPhase, hp, net, hdeg,
          Fin.is_le]
      | 1, hph =>
        simp only [triCoverPhase, Prod.mk.injEq] at hph
        obtain ⟨hp, hs, hen⟩ := hph
        rw [step_transit _ _ _ c i i hs]
        unfold arriveStep
        by_cases hb : G.nbr h i = b
        · rw [if_pos (by rw [hp]; exact hb)]
          simp [triCoverPhase, hb, hp, hen, hst]
        · rw [if_neg (by rw [hp]; exact hb)]
          simp [triCoverPhase, hb, hp, hst, net]
      | m + 2, hph =>
        by_cases hb : G.nbr h i = b
        · simp only [triCoverPhase, hb, if_true, Prod.mk.injEq] at hph
          obtain ⟨hp, hs, hen⟩ := hph
          rw [step_dead _ _ _ c i hs]
          simp [triCoverPhase, hb, hp, hs, hen, hst]
        · by_cases hm : m = 0
          · subst hm
            simp only [triCoverPhase, hb, if_false, if_true, Prod.mk.injEq] at hph
            obtain ⟨hp, hs, hen⟩ := hph
            rw [step_here _ _ _ c i hs]
            refine ⟨?_, by simp [actStep, hst]⟩
            simp [actStep, viewOf, triangleCoverProtocol, hen, hst, afterAct, triCoverPhase, hp, hb]
          · simp only [triCoverPhase, hb, hm, if_false, Prod.mk.injEq] at hph
            obtain ⟨hp, hs, hen⟩ := hph
            rw [step_done _ _ _ c i _ hs]
            refine ⟨?_, hst⟩
            simp [triCoverPhase, hb, hp, hs, hen]
    · rw [if_neg he, add_zero]
      by_cases hi : i = (σ t).1
      · have hf : σ t = (i, false) := by
          rcases hσt : σ t with ⟨j, x⟩
          rw [hσt] at hi he
          simp only at hi
          subst hi
          cases x
          · rfl
          · exact absurd rfl he
        rw [hf, step_false]
        exact ⟨hph, hst⟩
      · obtain ⟨h1, h2, h3, h4⟩ := step_other _ _ _ c (σ t) i hi
        rw [h1, h2, h3, h4]
        exact ⟨hph, hst⟩

/-- **Two agents solve the triangle for the covering goal**, whatever its port labelling and
wherever the black hole: the survivor stops at its neighbour of the home base with the walk
back to the home base, which avoids the black hole and passes through the two safe nodes. -/
theorem triangleCover_solves [Fintype V] (hcard : Fintype.card V = 3)
    (hdeg : ∀ x, G.degree x = 2)
    (hG : NoLoops G) (hbh : b ≠ h) : SolvesCover G h b triangleCoverProtocol 2 := by
  refine ⟨by norm_num, ?_⟩
  intro σ hσ
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 3
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 3
  refine ⟨max t₀ t₁, ?_⟩
  set T := max t₀ t₁
  have hc : ∀ i : Fin 2, 3 ≤ count σ i T := by
    intro i
    fin_cases i
    · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
    · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
  have hv : ∀ q : Fin 2, q.val < G.degree h := fun q => by rw [hdeg]; exact q.isLt
  -- the two neighbours of the home base
  have hy01 : G.nbr h 0 ≠ G.nbr h 1 := G.nbr_inj h 0 1 (hv 0) (hv 1) (by decide)
  have hy0 : G.nbr h 0 ≠ h := hG h 0 (hv 0)
  have hy1 : G.nbr h 1 ≠ h := hG h 1 (hv 1)
  -- the phase of each agent at `T`
  have hph : ∀ i : Fin 2, ∃ m, count σ i T = m + 3 := fun i => ⟨count σ i T - 3, by
    have := hc i; omega⟩
  -- the agent `i` that is not destroyed reports the black hole
  have hreport : ∀ i : Fin 2, G.nbr h i ≠ b →
      (run (net G) b h triangleCoverProtocol σ T).status i = .done [G.rev h i] ∧
      (run (net G) b h triangleCoverProtocol σ T).pos i = G.nbr h i := by
    intro i hib
    obtain ⟨m, hm⟩ := hph i
    have := (triangleCover_phase G h b hdeg σ T i).1
    rw [hm] at this
    simp only [triCoverPhase, hib, if_false, show m + 1 ≠ 0 by omega, Prod.mk.injEq] at this
    exact ⟨this.2.1, this.1⟩
  have hdeadi : ∀ i : Fin 2, G.nbr h i = b →
      (run (net G) b h triangleCoverProtocol σ T).status i = .dead := by
    intro i hib
    obtain ⟨m, hm⟩ := hph i
    have := (triangleCover_phase G h b hdeg σ T i).1
    rw [hm] at this
    simp only [triCoverPhase, hib, if_true, Prod.mk.injEq] at this
    exact this.2.1
  -- the output of a surviving agent covers the two safe nodes
  have hcorrect : ∀ i : Fin 2, G.nbr h i ≠ b →
      CoversSafe (net G) b (G.nbr h i) [G.rev h i] := by
    intro i hib
    set y := G.nbr h i
    set e := G.rev h i
    have hyh : y ≠ h := hG h i (hv i)
    have hback : G.nbr y e = h := G.rev_spec h i (hv i)
    have hev : e.val < G.degree y := by rw [hdeg]; exact e.isLt
    refine ⟨[y, h], ?_, ?_, ?_⟩
    · simp [trace, net, hev, hback]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun hc => hib hc.symm, hbh⟩
    · intro z hz
      rcases eq_of_card_three hcard hyh hib (Ne.symm hbh) (x := z) with h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · exact absurd h1 hz
  -- the black hole is one of the two neighbours of the home base
  have hb01 : b = G.nbr h 0 ∨ b = G.nbr h 1 := by
    rcases eq_of_card_three hcard hy0.symm hy1.symm hy01 (x := b) with h1 | h1 | h1
    · exact absurd h1 hbh
    · exact Or.inl h1
    · exact Or.inr h1
  -- the survivor
  have hsurv : ∃ i : Fin 2, G.nbr h i ≠ b ∧ ∀ j, j ≠ i → G.nbr h j = b := by
    rcases hb01 with h1 | h1
    · exact ⟨1, fun hc => hy01 (h1.symm.trans hc.symm), fun j hj => by
        fin_cases j
        · exact h1.symm
        · exact absurd rfl hj⟩
    · exact ⟨0, fun hc => hy01 (hc.trans h1), fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · exact h1.symm⟩
  obtain ⟨i, hib, hother⟩ := hsurv
  refine ⟨⟨i, by rw [Alive, (hreport i hib).1]; simp⟩, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    obtain ⟨h1, h2⟩ := hreport j hib
    exact ⟨_, h1, by rw [h2]; exact hcorrect j hib⟩
  · exact absurd (hdeadi j (hother j hji)) hj

end Triangle

end MobilityMatters.Papers.BlackHoleModel
