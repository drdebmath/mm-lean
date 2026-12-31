module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# The assembler of the family `deciding-agents`

Following `DESIGN.md` (layer 2), the model of a variant is *assembled* from the values of its
axes:

```
assemble : DecideAxes → DecideGoal → Formalization.Model
```

The family (`data/problems/agent-computing/deciding-agents.json`, statement): `k ≥ 1` agents
start at nodes of a connected undirected **port-labelled** graph with anonymous nodes.  Each
agent has a distinct identifier and an input string; several agents may start at one node.
The agents move in synchronous rounds, at most one edge per round, and exchange everything they
know when they are at the same node.  A **configuration** is the graph with the agents' start
nodes and inputs; a **decision problem** `Π` is a set of configurations closed under the
port-preserving isomorphisms.  The agents **decide** `Π` if every agent eventually outputs yes
or no, all agents output yes when the configuration is in `Π`, and at least one outputs no
when it is not ([Fraigniaud2017Decidability], §2).

## What is assembled

* **Port graph** (`PGraph`): nodes `Fin n`, a degree, the neighbour through every port, and
  the port by which that neighbour is entered (`back`).  It is valid when the ports of every
  edge match (`PGraph.Valid`) and connected (`PGraph.Connected`).
* **Configuration** (`Config`): the graph, the number `k` of agents, their start nodes and
  their inputs.  The **identifiers** are not part of the configuration: they are the
  adversary's, and the decision must be right for every assignment (`DInstance.ids`).
* **Problem** (`Problem`): a property of configurations invariant under port-preserving
  isomorphisms (`Config.Iso`).  An isomorphism is a port-preserving isomorphism of the graphs
  together with a **permutation of the agents** (`Config.Iso.σ`) that carries start nodes and
  inputs: the sources treat the agents as a multiset ([Fraigniaud2017Decidability], §2).  Engine
  finding D5 (hub tasks 496, 510): with the agents kept at the same indices, `Problem` admitted
  order-dependent predicates such as "agent `0` has input `[true]`", which no algorithm decides,
  since a run is invariant under relabelling the agents together with their identifiers and
  inputs (the counterexample of hub task 496, fixed in the engine by hub task 510); such a
  predicate is no longer a `Problem` (`DecidingAgentsVerify.agent0_not_problem`).  The survey asks for problems that a *centralised* algorithm
  decides.  The agents of this model are arbitrary functions (unlimited memory and
  computation), and the matching idealisation of "centrally decidable" is every
  isomorphism-invariant property; an impossibility proved here with a witness problem that is
  Turing-decidable is the survey's impossibility.
* **Program** (`Program`): an initial state, from what the agent is told (`Know`: `n` for the
  value `size` of `knowledge`, the port graph for the value `map`, `k` for the value `known` of
  `team`), its identifier and its input; and a step, from the state and the **view** (the
  degree of the node, the port it entered by, the states of the other agents at the node, as a
  multiset), to the new state, the port to take (`none`: stay), and an output.  States are
  natural numbers: a natural number encodes any finite history, so this is unlimited memory.
  The **algorithm** is a program for every problem (`Problem → Program`).
* **Run** (`run`): all agents start at round `0` and act synchronously; a port that is not a
  port of the node means *stay*.  The **decision** of an agent is its first output, kept
  forever (`AState.dec`).
* **Solves**: the instance is well formed for the variant (`InstanceOk`), every agent decides
  in some round, all decide yes when the configuration is in `Π`, and some agent decides no
  when it is not.
* **Measures**: `time` is the first round by which every agent has decided (`0` when none,
  then `timeBounded` fails); `bits` is `⌈log₂⌉` of the number of distinct states the agents
  take in the run (`0` when infinite); `team` is the instance's `k`; `agents` and `colours` are
  not measures of the family and are `0`; `teamAt` reads the instance's `k` (6 Nov 2026: the
  family's claims are the team-from-instance shapes of `Formalization/TeamFromInstance.lean`).

Not assembled: the value `given` of `certificate` (verification), and the value `whiteboard`
of `node-memory` (whose memory bound of one bit needs a state-machine engine); their variants
get no model.
-/

namespace MobilityMatters.Assemble.DecidingAgents

open MobilityMatters.Formalization

/-! ## The axes -/

inductive Certificate where
  | none
  deriving DecidableEq, Repr

inductive Communication where
  | local_
  deriving DecidableEq, Repr

inductive Direction where
  | undirected
  deriving DecidableEq, Repr

inductive Dynamics where
  | static
  deriving DecidableEq, Repr

inductive Ids where
  | unique
  deriving DecidableEq, Repr

/-- The axis `knowledge`. -/
inductive Knowledge where
  | none
  | size
  | map
  deriving DecidableEq, Repr

inductive NodeMemory where
  | none
  deriving DecidableEq, Repr

/-- The axis `team`: any number unknown to the agents, a single agent, or `k ≥ 2` known. -/
inductive Team where
  | unknown
  | single
  | known
  deriving DecidableEq, Repr

inductive Timing where
  | sync
  deriving DecidableEq, Repr

def Knowledge.id : Knowledge → String
  | .none => "none"
  | .size => "size"
  | .map => "map"

def Team.id : Team → String
  | .unknown => "unknown"
  | .single => "single"
  | .known => "known"

/-- The **axes** of a variant of the family. -/
structure DecideAxes where
  certificate : Certificate := .none
  communication : Communication := .local_
  direction : Direction := .undirected
  dynamics : Dynamics := .static
  ids : Ids := .unique
  knowledge : Knowledge := .none
  nodeMemory : NodeMemory := .none
  team : Team := .unknown
  timing : Timing := .sync

/-- The goal of the family: deciding. -/
inductive DecideGoal where
  | decide
  deriving DecidableEq, Repr

/-- The goal of the family `deciding-agents`. -/
def decidingGoal : DecideGoal := .decide

/-- The **assumptions** of a variant, as the survey writes them: `communication`, `direction`,
`dynamics`, `ids` and `timing` always; `knowledge` and `team` when they depart from `none` and
`unknown`. -/
def axesToAssumptions (ax : DecideAxes) : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"),
    ("ids", "unique")] ++
    (if ax.knowledge = .none then [] else [("knowledge", ax.knowledge.id)]) ++
    (if ax.team = .unknown then [] else [("team", ax.team.id)]) ++
    [("timing", "sync")]

/-! ## Port graphs, configurations, problems -/

/-- A **port-labelled graph**. -/
structure PGraph where
  n : ℕ
  deg : Fin n → ℕ
  nbr : Fin n → ℕ → Fin n
  back : Fin n → ℕ → ℕ

/-- The ports of every edge match: the port `p` of `v` leads to a node whose port `back v p`
leads back to `v` through the port `p`. -/
def PGraph.Valid (g : PGraph) : Prop :=
  ∀ v p, p < g.deg v →
    g.back v p < g.deg (g.nbr v p) ∧ g.nbr (g.nbr v p) (g.back v p) = v ∧
      g.back (g.nbr v p) (g.back v p) = p

/-- Two nodes joined by a port. -/
def PGraph.Adj (g : PGraph) (v w : Fin g.n) : Prop := ∃ p, p < g.deg v ∧ g.nbr v p = w

/-- The graph is connected. -/
def PGraph.Connected (g : PGraph) : Prop :=
  0 < g.n ∧ ∀ v w, Relation.ReflTransGen g.Adj v w

/-- A **configuration**: the graph, the agents' start nodes and inputs. -/
structure Config where
  g : PGraph
  k : ℕ
  start : Fin k → Fin g.n
  inputs : Fin k → List Bool

/-- A **port-preserving isomorphism** of configurations: a port-preserving isomorphism `e` of
the graphs together with a permutation `σ` of the agents that carries every agent's start node
and input to its image (engine finding D5, hub task 510). -/
structure Config.Iso (c c' : Config) where
  e : Fin c.g.n ≃ Fin c'.g.n
  deg : ∀ v, c'.g.deg (e v) = c.g.deg v
  nbr : ∀ v p, p < c.g.deg v → c'.g.nbr (e v) p = e (c.g.nbr v p)
  back : ∀ v p, p < c.g.deg v → c'.g.back (e v) p = c.g.back v p
  σ : Fin c.k ≃ Fin c'.k
  start : ∀ i, c'.start (σ i) = e (c.start i)
  inputs : ∀ i, c'.inputs (σ i) = c.inputs i

/-- Isomorphic configurations have the same number of agents. -/
theorem Config.Iso.k_eq {c c' : Config} (h : Config.Iso c c') : c.k = c'.k := by
  simpa using Fintype.card_congr h.σ

/-- A **decision problem**: a property of configurations closed under the port-preserving
isomorphisms. -/
def Problem : Type :=
  { P : Config → Prop // ∀ c c', Nonempty (Config.Iso c c') → (P c ↔ P c') }

/-! ## Programs and runs -/

/-- What an agent is told before the start. -/
structure Know where
  size : Option ℕ
  map : Option PGraph
  team : Option ℕ

/-- The knowledge the axes give in the configuration. -/
def knowOf (ax : DecideAxes) (c : Config) : Know where
  size := if ax.knowledge = .size then some c.g.n else none
  map := if ax.knowledge = .map then some c.g else none
  team := if ax.team = .known then some c.k else none

/-- The **view** of an agent in a round. -/
structure View where
  deg : ℕ
  entry : Option ℕ
  others : Multiset ℕ

/-- A **program** of the agents. -/
structure Program where
  init : Know → ℕ → List Bool → ℕ
  step : ℕ → View → ℕ × Option ℕ × Option Bool

/-- The state of an agent in a run. -/
structure AState (n : ℕ) where
  st : ℕ
  node : Fin n
  entry : Option ℕ
  dec : Option Bool

/-- An **instance**: the problem, the configuration and the identifiers. -/
structure DInstance where
  prob : Problem
  c : Config
  ids : Fin c.k → ℕ

/-- The view of agent `i`. -/
def viewOf (c : Config) (s : Fin c.k → AState c.g.n) (i : Fin c.k) : View := by
  classical
  exact ⟨c.g.deg (s i).node, (s i).entry,
    ((Finset.univ.filter fun j => j ≠ i ∧ (s j).node = (s i).node).val.map fun j => (s j).st)⟩

/-- One agent's move: through the port `p` when it is a port of the node, else stay. -/
def moveAgent (g : PGraph) (a : AState g.n) (st : ℕ) (mv : Option ℕ) (out : Option Bool) :
    AState g.n :=
  let dec := match a.dec with
    | some b => some b
    | none => out
  match mv with
  | some p => if p < g.deg a.node then ⟨st, g.nbr a.node p, some (g.back a.node p), dec⟩
      else ⟨st, a.node, none, dec⟩
  | none => ⟨st, a.node, none, dec⟩

/-- **One round** of all agents. -/
def stepAll (prog : Program) (c : Config) (s : Fin c.k → AState c.g.n) :
    Fin c.k → AState c.g.n := fun i =>
  let r := prog.step (s i).st (viewOf c s i)
  moveAgent c.g (s i) r.1 r.2.1 r.2.2

/-- The **run** of the program on the configuration with the identifiers and the knowledge. -/
def run (prog : Program) (know : Know) (c : Config) (ids : Fin c.k → ℕ) :
    ℕ → Fin c.k → AState c.g.n
  | 0 => fun i => ⟨prog.init know (ids i) (c.inputs i), c.start i, none, none⟩
  | t + 1 => stepAll prog c (run prog know c ids t)

/-- The team the axis admits. -/
def Team.ok : Team → ℕ → Prop
  | .unknown, k => 1 ≤ k
  | .single, k => k = 1
  | .known, k => 2 ≤ k

/-- A **well-formed** instance of the variant. -/
def InstanceOk (ax : DecideAxes) (w : DInstance) : Prop :=
  w.c.g.Valid ∧ w.c.g.Connected ∧ ax.team.ok w.c.k ∧ Function.Injective w.ids

/-- The run of the algorithm on the instance. -/
def runOf (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) :
    ℕ → Fin w.c.k → AState w.c.g.n :=
  run (alg w.prob) (knowOf ax w.c) w.c w.ids

/-- **The agents decide the instance**: every agent decides, all say yes on a yes-instance,
some agent says no on a no-instance. -/
def Decides (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) : Prop :=
  (∀ i, ∃ t, (runOf ax alg w t i).dec ≠ none) ∧
    (w.prob.1 w.c → ∀ i t b, (runOf ax alg w t i).dec = some b → b = true) ∧
    (¬ w.prob.1 w.c → ∃ i t, (runOf ax alg w t i).dec = some false)

/-- **The algorithm solves the instance**: the instance is well formed and the agents decide
it. -/
def DSolves (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) : Prop :=
  InstanceOk ax w ∧ Decides ax alg w

/-- Every agent has decided by round `t`. -/
def AllDecided (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) (t : ℕ) : Prop :=
  ∀ i, (runOf ax alg w t i).dec ≠ none

/-- The time: the first round by which every agent has decided, `0` when there is none. -/
noncomputable def instanceTime (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) :
    ℕ := by
  classical
  exact if h : ∃ t, AllDecided ax alg w t then Nat.find h else 0

/-- The memory: `⌈log₂⌉` of the number of distinct states the agents take, `0` when it is
infinite. -/
noncomputable def instanceBits (ax : DecideAxes) (alg : Problem → Program) (w : DInstance) :
    ℕ :=
  Nat.clog 2 (Set.ncard {x : ℕ | ∃ t i, (runOf ax alg w t i).st = x})

/-- The **assembled model** of a variant. -/
noncomputable def assemble (ax : DecideAxes) (_goal : DecideGoal) : Model where
  assumptions := axesToAssumptions ax
  World := DInstance
  Algo := Problem → Program
  goal alg w := DSolves ax alg w
  Solves alg w := DSolves ax alg w
  team w := w.c.k
  size w := w.c.g.n
  edges w := (∑ v, w.c.g.deg v) / 2
  degree w := Finset.univ.sup w.c.g.deg
  -- the **diameter** of the graph under the ports (6 Nov 2026)
  diameter w := graphDiameter (SimpleGraph.fromRel w.c.g.Adj)
  agents _ := 0
  colours _ := 0
  bits alg w := instanceBits ax alg w
  time alg w := instanceTime ax alg w
  admits _ w := InstanceOk ax w
  timeBounded alg w := ∃ t, AllDecided ax alg w t
  teamAt _ w := w.c.k

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (ax : DecideAxes) (g : DecideGoal) :
    (assemble ax g).assumptions = axesToAssumptions ax := rfl

/-- **A decision is kept**: once an agent has decided, it keeps its decision. -/
theorem dec_succ_of_some (prog : Program) (know : Know) (c : Config) (ids : Fin c.k → ℕ)
    (t : ℕ) (i : Fin c.k) (b : Bool) (h : (run prog know c ids t i).dec = some b) :
    (run prog know c ids (t + 1) i).dec = some b := by
  show (stepAll prog c (run prog know c ids t) i).dec = some b
  unfold stepAll moveAgent
  simp only [h]
  split
  · split <;> rfl
  · rfl

/-- A decision is kept in every later round. -/
theorem dec_mono (prog : Program) (know : Know) (c : Config) (ids : Fin c.k → ℕ)
    (t : ℕ) (i : Fin c.k) (b : Bool) (h : (run prog know c ids t i).dec = some b) :
    ∀ d, (run prog know c ids (t + d) i).dec = some b
  | 0 => h
  | d + 1 => dec_succ_of_some prog know c ids (t + d) i b (dec_mono prog know c ids t i b h d)

end MobilityMatters.Assemble.DecidingAgents
