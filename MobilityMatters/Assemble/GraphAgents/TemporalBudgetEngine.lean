module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.TemporalBudget

@[expose] public section

/-!
# An engine with writable whiteboards and ports, on a temporal graph (task #63, step 2a, 16 Nov 2026)

NOT GENERATED. New, additive module (APPROVAL #63, 16 Nov 2026, D1 and the engine contract).
The engine of `Graphs/AgentsRound.lean` reads the whiteboard as part of the environment
(l. 56-63: "the agents only read it"), and its Fsync step moves co-located anonymous agents as one.
The model of [Gotoh2021Dynamic] §2.3 (p. 4) needs **writable** whiteboards, **sequential**
Look-Compute at a node and **ports** an agent waits on. This file is that engine; nothing in the
existing engines changes.

## The model ([Gotoh2021Dynamic] §2.1-2.6, pp. 3-5)

* **Instance** (`TemporalBudgetInstance`): a `GraphAgentInstance` (the footprint `H`, its port
  graph `G` with the local port numbers `λ_v`, the team `k` and the adversary's start, "initially
  occupying arbitrary positions", p. 4, possibly shared) and the **budget** `eta` of transient
  edges: the adversary's runs are in `H(eta)` (`TemporalBudget.reading`). It is well formed
  (`InstanceOk`) when the footprint is connected (a temporally connected graph has a connected
  footprint, and then the constant snapshot `H` is an admissible run, so no instance is solved
  vacuously).
* **Program** (`TBProgram`): one deterministic program for every agent (anonymous agents, no
  knowledge of `n`, `m`, `k` or `eta`): an initial notebook, an initial whiteboard content, and
  the Compute map. Notebooks and whiteboards are natural numbers, hence unbounded ("unbounded
  whiteboards", p. 3); every finite history of views encodes into one.
* **View** (`TBView`, the Look phase, p. 4: "observes the content of its notebook and of the
  whiteboard … checks the node and its ports to determine if there are other agents at this node
  and where"): the notebook, the whiteboard of the node **as the previous agent left it**, the
  degree, the entry port, its own port, the ports held by the other agents at the node, and the
  number of agents at the node.
* **Round** (Fsync, p. 4): every agent does Look-Compute, **one at a time**, in an order the
  adversary chooses (a permutation of the team, `OrderOk`; at a node this is the mutual
  exclusion of p. 4). Compute writes the notebook and the whiteboard and requests a port (`none`:
  stay at the node, off the ports); a request for a valid port that no other agent at the node
  holds is granted, otherwise the agent keeps its port ("at most one at a time", p. 4; `grant`).
  Then **Move** for all at once (p. 4: "If ai is at a port, it tries to move; if the corresponding
  edge exists, ai reaches the other side, otherwise it stays on the port"): `movePhase`.
* **Adversary**: the snapshot sequence `G` in `H(eta)` and the orders. Both are fixed in advance;
  for a deterministic program this is the same as an adaptive adversary (the run is determined by
  them).
* **Goal** (`VisitedInfinitelyOften`, §2.6 p. 5: "A perpetual exploration algorithm is one where,
  in every execution, every node is visited at an infinite number of rounds"; "a node v is visited
  at round t if v contains an agent at the beginning of round t"). An agent on a port of `v` is at
  `v`. This is not `Problems.ExplorePerpetual` (one visit) and is the team version of
  `Problems.ExploreInfinitelyOften`.
* **Algorithm 1** (p. 6, rotor-router) is the program `algorithm1`. No property of it is proved
  here.

**Not modelled.** The semi-synchronous scheduler and eventual transport (§2.3, p. 4), the
`O(log δ_v)` bound on the whiteboards, node and agent identifiers, knowledge of `n`, `m`, `k`.

| source | Lean | status |
|---|---|---|
| instance and budget, §2.1, §3.1 | `TemporalBudgetInstance`, `InstanceOk` | DEFINED |
| Look, §2.3 p. 4 | `TBView`, `viewOf`, `occupiedBy` | DEFINED |
| Compute, sequential at a node, §2.3 p. 4 | `TBProgram`, `grant`, `lookCompute`, `lcPhase` | DEFINED |
| Move, §2.3 p. 4 | `crossing`, `moveAgent`, `movePhase` | DEFINED |
| configuration and execution, §2.4 p. 5 | `TBState`, `initState`, `run`, `OrderOk` | DEFINED |
| perpetual exploration, §2.6 p. 5 | `VisitedInfinitelyOften`, `TBSolves` | DEFINED |
| Algorithm 1, p. 6 | `rotorPort`, `algorithm1` | DEFINED (no proof) |
-/

namespace MobilityMatters.Assemble.GraphAgents.TemporalBudget

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-! ## Instances -/

/-- An **instance**: the graph, the team and the start (`inst`), and the adversary's **budget**
`eta` of transient edges ([Gotoh2021Dynamic] §3.1, p. 5: the class `H(η)`). The budget is not
read off a run: it restricts the temporal graphs the adversary may choose. -/
structure TemporalBudgetInstance where
  /-- the footprint, its port graph, the team and the start -/
  inst : GraphAgentInstance
  /-- the budget of transient edges -/
  eta : ℕ

/-- A **well-formed** instance: the footprint is connected. -/
def InstanceOk (w : TemporalBudgetInstance) : Prop := w.inst.H.Connected

/-! ## Programs, views and states -/

/-- What an agent sees in its Look phase ([Gotoh2021Dynamic] §2.3, p. 4). Ports are numbers
below `degree`. -/
structure TBView where
  /-- the agent's notebook -/
  notebook : ℕ
  /-- the whiteboard of the node, as the previous agent at the node left it -/
  board : ℕ
  /-- the degree of the node in the footprint -/
  degree : ℕ
  /-- the port through which the agent entered the node (`none` before its first move) -/
  entry : Option ℕ
  /-- the port the agent holds (`none`: it is at the node, off the ports) -/
  port : Option ℕ
  /-- the ports held by the other agents at the node -/
  occupied : Finset ℕ
  /-- the number of agents at the node, the agent included -/
  here : ℕ

/-- A **program**: one deterministic program run by every agent (the agents are anonymous). Its
Compute map returns the new notebook, the new whiteboard content of the node, and the requested
port (`none`: stay at the node, off the ports). -/
structure TBProgram where
  /-- the initial notebook of every agent -/
  notebook0 : ℕ
  /-- the initial content of every whiteboard -/
  board0 : ℕ
  /-- the Compute phase -/
  compute : TBView → ℕ × ℕ × Option ℕ

/-- A **configuration** ([Gotoh2021Dynamic] §2.4, p. 5): the location of the agents (node, and
port held), their entry ports, their notebooks and the whiteboards. -/
structure TBState (n k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → Fin n
  /-- the port every agent holds at its node -/
  port : Fin k → Option ℕ
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option ℕ
  /-- the notebooks -/
  notebook : Fin k → ℕ
  /-- the whiteboards -/
  board : Fin n → ℕ

/-- The **initial configuration**: the agents at their start nodes, off the ports, with the
program's initial notebook; every whiteboard holds the program's initial content. -/
def initState (u : TBProgram) {n k : ℕ} (start : Fin k → Fin n) : TBState n k :=
  ⟨start, fun _ => none, fun _ => none, fun _ => u.notebook0, fun _ => u.board0⟩

/-- The ports held by the agents other than `i` at the node of `i`. -/
def occupiedBy {n k : ℕ} (s : TBState n k) (i : Fin k) : Finset ℕ :=
  (Finset.univ.filter (fun j => j ≠ i ∧ s.pos j = s.pos i)).biUnion
    (fun j => (s.port j).toFinset)

/-- The **view** of the agent `i` in the configuration `s` (the Look phase). -/
def viewOf {n D k : ℕ} (P : PortGraph (Fin n) D) (s : TBState n k) (i : Fin k) : TBView where
  notebook := s.notebook i
  board := s.board (s.pos i)
  degree := P.degree (s.pos i)
  entry := s.entry i
  port := s.port i
  occupied := occupiedBy s i
  here := (Finset.univ.filter (fun j => s.pos j = s.pos i)).card

/-- **The port granted** on a request: none on `none`; the requested port if it is a port of the
node and no other agent holds it; otherwise the port the agent held (p. 4: "it places itself in
correspondence of the selected port (if it is not occupied by another agent)"). -/
def grant (deg : ℕ) (occ : Finset ℕ) (cur : Option ℕ) : Option ℕ → Option ℕ
  | none => none
  | some p => if p < deg ∧ p ∉ occ then some p else cur

/-- **Look-Compute of one agent** (atomic, p. 4): the agent reads its view, then writes its
notebook and the whiteboard of its node and takes the granted port. -/
def lookCompute (u : TBProgram) {n D k : ℕ} (P : PortGraph (Fin n) D) (s : TBState n k)
    (i : Fin k) : TBState n k :=
  let v := viewOf P s i
  let r := u.compute v
  { s with
    notebook := Function.update s.notebook i r.1
    board := Function.update s.board (s.pos i) r.2.1
    port := Function.update s.port i (grant v.degree v.occupied (s.port i) r.2.2) }

/-- **The Look-Compute phase of a round**: the agents one at a time, in the order `ord`. -/
def lcPhase (u : TBProgram) {n D k : ℕ} (P : PortGraph (Fin n) D) (ord : List (Fin k))
    (s : TBState n k) : TBState n k :=
  ord.foldl (lookCompute u P) s

/-- **Crossing the port `p` of `v`** in the snapshot `Gt`: the neighbour and the port of the
neighbour through which the agent enters, when `p` is a port number of the port graph and the
edge is present; `none` otherwise. -/
noncomputable def crossing {n D : ℕ} (P : PortGraph (Fin n) D) (Gt : SimpleGraph (Fin n))
    (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) := by
  classical
  exact if h : p < D then
      (if Gt.Adj v (P.nbr v ⟨p, h⟩) then some (P.nbr v ⟨p, h⟩, (P.rev v ⟨p, h⟩).val) else none)
    else none

/-- **The Move of one agent** (p. 4): an agent off the ports stays; an agent on a port crosses
if the edge is present (it arrives off the ports, with its entry port), and otherwise stays on
the port. -/
noncomputable def moveAgent {n D : ℕ} (P : PortGraph (Fin n) D) (Gt : SimpleGraph (Fin n))
    (v : Fin n) (port entry : Option ℕ) : Fin n × Option ℕ × Option ℕ :=
  match port with
  | none => (v, none, entry)
  | some p =>
    match crossing P Gt v p with
    | some (v', e') => (v', none, some e')
    | none => (v, some p, entry)

/-- **The Move phase**: all the agents at once, in the snapshot `Gt`. -/
noncomputable def movePhase {n D k : ℕ} (P : PortGraph (Fin n) D) (Gt : SimpleGraph (Fin n))
    (s : TBState n k) : TBState n k :=
  { s with
    pos := fun i => (moveAgent P Gt (s.pos i) (s.port i) (s.entry i)).1
    port := fun i => (moveAgent P Gt (s.pos i) (s.port i) (s.entry i)).2.1
    entry := fun i => (moveAgent P Gt (s.pos i) (s.port i) (s.entry i)).2.2 }

/-! ## Runs and the goal -/

/-- **The execution** ([Gotoh2021Dynamic] §2.4, p. 5) of the program on the instance, against
the snapshots `G` and the orders `ord`: round `t` is the Look-Compute phase in the order `ord t`,
then the Move phase in the snapshot `G t`. -/
noncomputable def run (u : TBProgram) (w : TemporalBudgetInstance)
    (G : ℕ → SimpleGraph (Fin w.inst.n)) (ord : ℕ → List (Fin w.inst.team)) :
    ℕ → TBState w.inst.n w.inst.team
  | 0 => initState u w.inst.start
  | t + 1 => movePhase w.inst.G (G t) (lcPhase u w.inst.G (ord t) (run u w G ord t))

/-- **The orders are admissible**: in every round every agent does Look-Compute exactly once. -/
def OrderOk {k : ℕ} (ord : ℕ → List (Fin k)) : Prop := ∀ t, (ord t).Perm (List.finRange k)

/-- **Perpetual exploration** ([Gotoh2021Dynamic] §2.6, p. 5): every node is visited (contains an
agent at the beginning of a round) at infinitely many rounds. -/
def VisitedInfinitelyOften {n k : ℕ} (r : ℕ → TBState n k) : Prop :=
  ∀ v : Fin n, ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ i, (r t).pos i = v

/-- **The program solves the instance**: the instance is well formed, and against every
temporal graph of `H(eta)` on the footprint and every admissible order the execution is a
perpetual exploration. -/
def TBSolves (u : TBProgram) (w : TemporalBudgetInstance) : Prop :=
  InstanceOk w ∧
    ∀ G : ℕ → SimpleGraph (Fin w.inst.n),
      Assumptions.Model.Dynamics.TemporalBudget.reading w.inst w.eta G →
      ∀ ord : ℕ → List (Fin w.inst.team), OrderOk ord → VisitedInfinitelyOften (run u w G ord)

/-! ## Algorithm 1 of [Gotoh2021Dynamic] (p. 6) -/

/-- The first port, from the pointer `ptr` on in ascending order modulo the degree, that no other
agent holds (Algorithm 1, lines 2-6); `none` when they are all held. -/
def rotorPort (deg : ℕ) (occ : Finset ℕ) (ptr : ℕ) : Option ℕ :=
  ((List.range deg).map (fun i => (ptr + i) % deg)).find? (fun p => decide (p ∉ occ))

/-- **Algorithm 1** ([Gotoh2021Dynamic] p. 6, the rotor-router): an agent on a port does
nothing; an agent off the ports takes the first free port `p` from `pointer_v` on and sets
`pointer_v ← (p + 1) mod δ_v` (lines 7-9). The whiteboard holds `pointer_v`, initially `0`; the
notebook is unused. No property of it is proved here. -/
def algorithm1 : TBProgram where
  notebook0 := 0
  board0 := 0
  compute v :=
    match v.port with
    | some _ => (v.notebook, v.board, v.port)
    | none =>
      match rotorPort v.degree v.occupied v.board with
      | some p => (v.notebook, (p + 1) % v.degree, some p)
      | none => (v.notebook, v.board, none)

end MobilityMatters.Assemble.GraphAgents.TemporalBudget
