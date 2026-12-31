module

public import MobilityMatters.Survey.MapConstruction.Goal
public import MobilityMatters.Formalization.Claims.MapConstruction.Team

@[expose] public section

/-!
# Map construction: the asynchronous whiteboard model of [Das2007Map] (hub task 94)

The concrete model of the variant `team` ("Identical agents with whiteboards") of the family
`map-construction`, from the paper's own definitions ([Das2007Map] §2.1 p.37, §2.2 p.38).  The
graphs, the maps and the goal (LMC) are `Survey/MapConstruction/Goal.lean`.  Contract: hub task
94, Step 1 (from APPROVAL #68 D2 and the FOLLOW-UP of 16 Nov 2026).

**Engine.** A new, additive semantics, not the graph-agents engine: that engine's whiteboards
are written by the adversary and read-only to the agents, and its rounds give no mutual
exclusion (engine finding GA-wb; the same reason as `Assemble/BlackHole.lean`).  The
asynchronous whiteboard semantics of `Papers/BlackHoleModel.lean` is the template, but it starts
every agent at one home base with a per-identifier state, so it is not reused.

## Source → Lean

| [Das2007Map] | Lean | status |
|---|---|---|
| p.37: "k agents and each agent starts from a distinct node of the graph, called its homebase" | `Inst`: `k > 0` agents, `home` injective | definition |
| p.37: "Initially, the homebases of the agents are marked" (fn 1: the marks are identical) | `initBoard`: `1` on a homebase, `0` elsewhere | definition |
| p.37: agents "anonymous … execute a protocol (the same for all agents)" | `Protocol`: one initial state `init`, one rule `act` | definition |
| p.37: an agent at `v` "knows the label … of the edge through which it arrived", "the number of agents present at node v", and the node's degree (ports `1..d(u)`) | `View`: `deg`, `board`, `entry`, `present` | definition |
| p.37: whiteboards "where agents can write and read (and erase) information; access … restricted by fair mutual exclusion" | `actStep`: one agent reads and writes the board of its node in one atomic event | definition |
| p.37: "asynchronous … every action they perform (computing, moving, etc.) takes a finite but otherwise unpredictable amount of time" | `run` along a schedule `σ`, `Fair σ` (every agent has infinitely many events); a move is two events (leave, arrive) | definition |
| p.37: knowledge: "either the size of the graph, n, or the total number of agents present, k (or both)" | `Knowledge`, `Uses`: the protocol may depend on `n`, `k` or both | definition |
| p.38: "an instance … is solvable if there exists a deterministic algorithm A such that every execution of algorithm A on that particular instance succeeds"; LMC solved when every agent has terminated with its map | `SolvesP`: every fair execution reaches a configuration where every agent is `done` and `LMC` holds | definition |
| p.35: the cost is "the total number of moves (or edge traversals) made by the agents" | `movesBefore`, `CostBound`, `cost` (the least uniform bound over the fair schedules, `0` if none) | definition |

**Not modelled** (readings): direct communication between agents at one node (p.37) is not a
separate channel; co-located agents talk through the board of their node, which they read and
write atomically, and they see how many agents are there.  Agents starting with *different*
knowledge (p.37, last sentence) are not modelled: one protocol family, given what the knowledge
axis gives.  The return to the homebase (p.35) is not asked (see `Goal.lean`).

## The models

* `model kn`: the instances `Inst`, the algorithms `Algo kn`, `Solves = SolvesAt`, `team = k`
  (the instance carries the team: `teamAt = k`), `size = n`, `edges = (∑ deg)/2`,
  `degree = max deg`, `time = cost` with `timeBounded` = a uniform move bound exists;
  `agents`, `colours`, `bits` are not measured (`0`); `diameter` is the default `0` (no row of
  the family reads `D`).  Every instance is admitted.
* `model_team := model .both`: the variant's model.  The lower-bound row
  `obligation_lb_Das2007Map_team_0` (Lemma 2.2, per instance) reads it: knowledge is irrelevant
  to a per-instance impossibility, and `.both` gives the most.
* `model_team_coprime kn := (model kn).excluding (gcd(n,k) = 1)`: the rows `_0` (MERGE-TREE,
  "solves the problem whenever gcd(n,k) = 1", knowledge of `n` or of `k`: `kn = .size`,
  `.team`) and `_1` (Explore-&-Capture, `n` and `k` known: `kn = .both`) are read on the
  instances with `gcd(n,k) = 1`.  On `model_team` itself they are false: Lemma 2.2 gives, for
  `n = k = 2`, an instance no algorithm solves.

## Results of this file

| statement | Lean | status |
|---|---|---|
| the assumptions are the survey's | `model_team_assumptions`, `model_team_coprime_assumptions` | PROVED (`rfl`) |
| some admitted instance with `gcd(n,k) = 1` is solved | `single_solved`, `model_team_met_coprime`, `model_team_coprime_met` | PROVED |
| for every `1 ≤ k ≤ n` (so for every pair with `gcd(n,k) > 1`) an admitted instance of size `n` with `k` agents | `exists_inst`, `lb_row_inhabited` | PROVED |
| rows `_0`, `_1`, `lb_0` at these models | (generator wiring, step 2b) | STATED ONLY |
-/

namespace MobilityMatters.Survey.MapConstruction

open MobilityMatters.Formalization

/-! ## Agents, protocols, executions -/

/-- What an agent sees at a node: the degree, the whiteboard, the port it entered by (`none`
at its homebase before its first move), and the number of agents at the node. -/
structure View where
  /-- the number of ports of the node -/
  deg : ℕ
  /-- the content of the whiteboard -/
  board : ℕ
  /-- the port of this node through which the agent arrived -/
  entry : Option ℕ
  /-- the number of agents at the node (itself included) -/
  present : ℕ

/-- The action an agent chooses. -/
inductive Action where
  /-- stay and act again later -/
  | wait
  /-- leave through the port `p` -/
  | go (p : ℕ)
  /-- terminate, with the map `m` -/
  | stop (m : LabelledMap)

/-- **A protocol** of anonymous agents: one initial state for all of them, and one atomic
action: from the state and the view, the new state, the new board content, the action. -/
structure Protocol where
  /-- the initial state, the same for every agent -/
  init : ℕ
  /-- one atomic action -/
  act : ℕ → View → ℕ × ℕ × Action

/-- The status of an agent. -/
inductive Status where
  /-- at a node, about to act -/
  | here
  /-- in transit through the port `p` of its node -/
  | transit (p : ℕ)
  /-- terminated, with the map `m` -/
  | done (m : LabelledMap)

/-- The agent is at a node (not in transit). -/
def Status.atNode : Status → Bool
  | .transit _ => false
  | _ => true

/-- The agent is at a node, not terminated. -/
def Status.isHere : Status → Bool
  | .here => true
  | _ => false

/-- The agent is in transit. -/
def Status.isTransit : Status → Bool
  | .transit _ => true
  | _ => false

/-- **A configuration**: positions (for an agent in transit, the node it left), statuses, entry
ports, states, and the whiteboards. -/
structure Config (n k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → Fin n
  /-- the status of every agent -/
  status : Fin k → Status
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option ℕ
  /-- the state of every agent -/
  state : Fin k → ℕ
  /-- the whiteboard of every node -/
  board : Fin n → ℕ

variable {n k : ℕ}

/-- The initial whiteboards: the homebases are marked (`1`), identically; the others are blank. -/
def initBoard (home : Fin k → Fin n) (v : Fin n) : ℕ :=
  if v ∈ Finset.univ.image home then 1 else 0

/-- The initial configuration: every agent at its homebase, in the protocol's initial state. -/
def init (P : Protocol) (home : Fin k → Fin n) : Config n k where
  pos := home
  status := fun _ => .here
  entry := fun _ => none
  state := fun _ => P.init
  board := initBoard home

/-- The number of agents at the node `x`. -/
def present (c : Config n k) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun j => c.pos j = x ∧ (c.status j).atNode = true).card

/-- The view of the agent `i`. -/
def viewOf (G : MapGraph n) (c : Config n k) (i : Fin k) : View :=
  ⟨G.deg (c.pos i), c.board (c.pos i), c.entry i, present c (c.pos i)⟩

/-- The status after an action at the node `x`; a port that does not exist is ignored. -/
def afterAct (G : MapGraph n) (x : Fin n) : Action → Status
  | .wait => .here
  | .go p => if p < G.deg x then .transit p else .here
  | .stop m => .done m

/-- The agent `i` performs one atomic action at its node: it reads and writes the whiteboard
(mutual exclusion: one agent per event) and chooses its action. -/
def actStep (G : MapGraph n) (P : Protocol) (c : Config n k) (i : Fin k) : Config n k :=
  let r := P.act (c.state i) (viewOf G c i)
  { c with
    state := Function.update c.state i r.1
    board := Function.update c.board (c.pos i) r.2.1
    status := Function.update c.status i (afterAct G (c.pos i) r.2.2) }

/-- The agent `i`, in transit through the port `p`, arrives at the neighbour and learns the
port of the edge there. -/
def arriveStep (G : MapGraph n) (c : Config n k) (i : Fin k) (p : ℕ) : Config n k :=
  match G.port (c.pos i) p with
  | some e =>
    { c with
      pos := Function.update c.pos i e.1
      entry := Function.update c.entry i (some e.2)
      status := Function.update c.status i .here }
  | none => { c with status := Function.update c.status i .here }

/-- One event of the schedule: the agent `i` completes its current action. -/
def step (G : MapGraph n) (P : Protocol) (c : Config n k) (i : Fin k) : Config n k :=
  match c.status i with
  | .here => actStep G P c i
  | .transit p => arriveStep G c i p
  | .done _ => c

/-- The **execution** of the protocol from the homebases `home` along the schedule `σ`. -/
def run (G : MapGraph n) (home : Fin k → Fin n) (P : Protocol) (σ : ℕ → Fin k) :
    ℕ → Config n k
  | 0 => init P home
  | t + 1 => step G P (run G home P σ t) (σ t)

/-- A schedule is **fair**: every agent has an event infinitely often (asynchrony: every action
takes a finite, unpredictable time). -/
def Fair (σ : ℕ → Fin k) : Prop := ∀ i t, ∃ t', t ≤ t' ∧ σ t' = i

/-- The configuration is **finished**: every agent has terminated, and their maps solve LMC. -/
def Finished (G : MapGraph n) (home : Fin k → Fin n) (c : Config n k) : Prop :=
  ∃ maps : Fin k → LabelledMap, (∀ i, c.status i = .done (maps i)) ∧ LMC G home maps

/-- The protocol **solves** the instance `(G, home)` ([Das2007Map] p.38): every execution (every
fair schedule) reaches a finished configuration. -/
def SolvesP (G : MapGraph n) (home : Fin k → Fin n) (P : Protocol) : Prop :=
  ∀ σ : ℕ → Fin k, Fair σ → ∃ T, Finished G home (run G home P σ T)

/-- The number of **moves** (departures through a port) before the instant `T`. -/
def movesBefore (G : MapGraph n) (home : Fin k → Fin n) (P : Protocol) (σ : ℕ → Fin k)
    (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t =>
    ((run G home P σ t).status (σ t)).isHere = true ∧
      ((run G home P σ (t + 1)).status (σ t)).isTransit = true).card

/-! ## Instances, algorithms, the model -/

/-- **An instance** `(G, λ, p)` ([Das2007Map] §2.2): a graph with its port labelling, and `k > 0`
agents at distinct homebases. -/
structure Inst where
  /-- the number of nodes -/
  n : ℕ
  /-- the graph with its port labels -/
  G : MapGraph n
  /-- the number of agents -/
  k : ℕ
  /-- there is an agent -/
  hk : 0 < k
  /-- the homebases -/
  home : Fin k → Fin n
  /-- the agents are dispersed: distinct homebases -/
  home_inj : Function.Injective home

/-- What the agents know a priori ([Das2007Map] p.37). -/
inductive Knowledge where
  /-- the size `n` -/
  | size
  /-- the number of agents `k` -/
  | team
  /-- both -/
  | both
  deriving DecidableEq

/-- The protocol family `P n k` uses only the knowledge `kn`. -/
def Uses : Knowledge → (ℕ → ℕ → Protocol) → Prop
  | .size, P => ∀ n k k', P n k = P n k'
  | .team, P => ∀ n n' k, P n k = P n' k
  | .both, _ => True

/-- **An algorithm**: a protocol for each `(n, k)`, depending only on what the agents know. -/
def Algo (kn : Knowledge) : Type := { P : ℕ → ℕ → Protocol // Uses kn P }

/-- The protocol the agents run on the instance. -/
def protoOf {kn : Knowledge} (alg : Algo kn) (w : Inst) : Protocol := alg.1 w.n w.k

/-- The algorithm **solves** the instance. -/
def SolvesAt {kn : Knowledge} (alg : Algo kn) (w : Inst) : Prop :=
  SolvesP w.G w.home (protoOf alg w)

/-- `m` is a **uniform bound on the moves**: in every fair execution, a finished configuration
is reached after at most `m` moves. -/
def CostBound {kn : Knowledge} (alg : Algo kn) (w : Inst) (m : ℕ) : Prop :=
  ∀ σ : ℕ → Fin w.k, Fair σ → ∃ T, Finished w.G w.home (run w.G w.home (protoOf alg w) σ T) ∧
    movesBefore w.G w.home (protoOf alg w) σ T ≤ m

/-- The **cost**: the least uniform bound on the moves, `0` when there is none. -/
noncomputable def cost {kn : Knowledge} (alg : Algo kn) (w : Inst) : ℕ := by
  classical
  exact if h : ∃ m, CostBound alg w m then Nat.find h else 0

/-- The cost is at most every uniform bound. -/
theorem cost_le {kn : Knowledge} (alg : Algo kn) (w : Inst) (m : ℕ) (hm : CostBound alg w m) :
    cost alg w ≤ m := by
  classical
  unfold cost
  split_ifs with h
  · exact Nat.find_min' h hm
  · exact absurd ⟨m, hm⟩ h

/-- The number of edges. -/
def edges (w : Inst) : ℕ := (∑ v, w.G.deg v) / 2

/-- The maximum degree. -/
def maxDeg (w : Inst) : ℕ := Finset.univ.sup w.G.deg

/-- The assumptions of the variant `team`, as the survey records them. -/
def mapAssumptions : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("marking", "whiteboards"),
    ("team", "many")]

/-- **The map-construction model** with the knowledge `kn`. -/
noncomputable def model (kn : Knowledge) : Model where
  assumptions := mapAssumptions
  World := Inst
  Algo := Algo kn
  goal alg w := SolvesAt alg w
  Solves alg w := SolvesAt alg w
  timeBounded alg w := ∃ m, CostBound alg w m
  team w := Inst.k w
  teamAt _ w := Inst.k w
  size w := Inst.n w
  edges w := edges w
  degree w := maxDeg w
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := cost alg w

/-- **The model of the variant `team`**: the agents know `n` and `k`. -/
noncomputable def model_team : Model := model .both

/-- **The model read on the instances with `gcd(n, k) = 1`**, for the upper-bound rows. -/
noncomputable def model_team_coprime (kn : Knowledge) : Model :=
  (model kn).excluding (fun _ w => Nat.gcd (Inst.n w) (Inst.k w) = 1)

/-- The assumptions of the model are the survey's. -/
theorem model_team_assumptions :
    model_team.assumptions = Claims.map_construction.assumptions_team := rfl

/-- The assumptions of the restricted models are the survey's. -/
theorem model_team_coprime_assumptions (kn : Knowledge) :
    (model_team_coprime kn).assumptions = Claims.map_construction.assumptions_team := rfl

/-! ## Non-vacuity -/

/-- The map of the one-node graph. -/
def oneMap : LabelledMap := ⟨{0}, fun _ => 0, fun _ _ => none, 0⟩

/-- The protocol that terminates at once with `oneMap`. -/
def stopProto : Protocol := ⟨0, fun s v => (s, v.board, .stop oneMap)⟩

/-- The algorithm that runs `stopProto` whatever it knows. -/
def stopAlgo (kn : Knowledge) : Algo kn :=
  ⟨fun _ _ => stopProto, by cases kn <;> first | exact fun _ _ _ => rfl | trivial⟩

/-- One agent on one node (`gcd(1, 1) = 1`). -/
def single : Inst where
  n := 1
  G := star 1
  k := 1
  hk := Nat.one_pos
  home := fun _ => 0
  home_inj := fun a b _ => Subsingleton.elim a b

/-- **A solved instance**: one agent on one node solves LMC in one event. -/
theorem single_solved (kn : Knowledge) : SolvesAt (stopAlgo kn) single := by
  intro σ _
  refine ⟨1, fun _ => oneMap, ?_, ?_⟩
  · intro i
    have hi : σ 0 = i := by
      apply Fin.ext
      have h1 := (σ 0).isLt
      have h2 := i.isLt
      change _ < 1 at h1 h2
      omega
    simp [run, step, init, actStep, afterAct, hi, protoOf, stopAlgo, stopProto]
  · refine ⟨fun v => v.val, Fin.val_injective, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
    · show oneMap.nodes = Finset.univ.image (fun v : Fin 1 => (v : ℕ))
      decide
    · intro v
      fin_cases v
      rfl
    · intro v p
      fin_cases v
      simp [single, star, starPort, oneMap]
    · rfl

/-- **Non-vacuity of the variant's model**: an admitted instance with `gcd(n, k) = 1` is solved. -/
theorem model_team_met_coprime :
    QuestionOn.Met model_team (fun w => Nat.gcd (Inst.n w) (Inst.k w) = 1) :=
  ⟨stopAlgo .both, single, trivial, rfl, single_solved .both⟩

/-- **Non-vacuity of the restricted models** (the upper-bound rows): an admitted instance is
solved. -/
theorem model_team_coprime_met (kn : Knowledge) :
    QuestionOn.Met (model_team_coprime kn) (fun _ => True) :=
  ⟨stopAlgo kn, single, ⟨trivial, rfl⟩, trivial, single_solved kn, rfl⟩

/-- **An instance for every size and team**: the star on `n` nodes with agents on the nodes
`0, …, k-1`. -/
theorem exists_inst (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : ∃ w : Inst, w.n = n ∧ w.k = k :=
  ⟨⟨n, star n, k, hk, fun i => ⟨i.val, by omega⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩, rfl, rfl⟩

/-- **The guard of the lower-bound row can be met** (Lemma 2.2, [Das2007Map] p.38): for every
`n`, `k` with `1 ≤ k ≤ n` and `gcd(n, k) > 1` there is an instance of size `n` with `k` agents
that some algorithm admits, the `QuestionOn.Inhabited` clause of
`obligation_lb_Das2007Map_team_0`.  (The impossibility itself, on a symmetric instance, is the
row's proof, not done here.) -/
theorem lb_row_inhabited (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (_hg : 1 < Nat.gcd n k) :
    ∃ w : model_team.World, model_team.size w = n ∧ model_team.team w = k ∧
      QuestionOn.Inhabited model_team (· = w) := by
  obtain ⟨w, hn, hk'⟩ := exists_inst n k hk hkn
  exact ⟨w, hn, hk', stopAlgo .both, w, trivial, rfl⟩

/-- The rows read at these models are well formed (the wiring of step 2b). -/
example : Prop :=
  Claims.map_construction.obligation_lb_Das2007Map_team_0 model_team model_team_assumptions ∧
  Claims.map_construction.obligation_Das2007Map_team_0 (model_team_coprime .size)
    (model_team_coprime_assumptions .size) ∧
  Claims.map_construction.obligation_Das2007Map_team_0 (model_team_coprime .team)
    (model_team_coprime_assumptions .team) ∧
  Claims.map_construction.obligation_Das2007Map_team_1 (model_team_coprime .both)
    (model_team_coprime_assumptions .both)

end MobilityMatters.Survey.MapConstruction
