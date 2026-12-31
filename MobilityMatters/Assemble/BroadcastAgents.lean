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
# The assembler of the family `broadcast-agents`

Following `DESIGN.md` (layer 2), the model of a variant is *assembled* from the values of its
axes:

```
assemble : BroadcastAxes → BroadcastGoal → Formalization.Model
```

The family (`data/problems/exploration/broadcast-agents.json`, statement): `k ≥ 2` agents with
distinct identifiers stand on **distinct** nodes, chosen by an **adversary**, of a connected
undirected graph `G` with `n` nodes.  One agent, the **source agent**, holds a message; the
other `k - 1` are **ignorant agents**.  Time runs in synchronous rounds.  At the start of every
round the adversary chooses the **snapshot** `G_t`, a connected spanning subgraph of `G`; every
agent sees `G_t` and the position and status of every agent (**global visibility**), and moves
along one edge of `G_t` or stays.  An ignorant agent on the same node as a source agent
receives the message; no message travels in any other way.  **Broadcast** is solved when every
agent holds the message ([Das2026Broadcast], §2).

## What is assembled

* **Instance** (`BInstance`): the graph `G` on `Fin n`, the team `k` and the adversary's
  start `Fin k → Fin n`.  It is well formed (`InstanceOk`) when `G` is connected, belongs to
  the topology of the variant, `k ≥ 2`, and the start is **dispersed** (injective).  The
  source agent is agent `0`: the adversary chooses the start, so it chooses where the source
  stands.
* **Algorithm** (`BAlgorithm`): the team `agents ≥ 2` (the measure `k` of the survey, a
  measure of the algorithm as in the other assemblers) and a **centralised step**: from the
  underlying graph, the current observation (snapshot, positions, statuses) and the history of
  the earlier observations, the node every agent tries to reach.  The agents have global
  visibility, distinct identifiers and unlimited memory, and run the same deterministic
  algorithm, so they can all compute one centralised plan ([Das2026Broadcast], §2: "we shall
  describe the algorithms in a centralized manner").  A target that is not a neighbour in the
  snapshot means *stay* (`moveTo`).
* **Adversary** (`BAdversary`): a function of the whole state of the run (positions,
  statuses, history) to the snapshot of the round, so it is fully adaptive and knows the
  algorithm.  It is admissible (`AdvOk`) when every snapshot is a **connected spanning
  subgraph** of `G` (the value `1-interval`), and, for the value `static`, the snapshot is `G`
  itself.
* **Run** (`run`): in round `r` the adversary picks the snapshot, every agent moves (or
  stays), and every ignorant agent that ends the round on a node with an informed agent
  becomes informed (`BState.next`).  Agents that cross an edge in opposite directions do not
  meet.
* **Solves**: the instance is well formed, the algorithm's team is the instance's, and
  against **every** admissible adversary some round has every agent informed.  The
  well-formedness of the instance is part of `Solves`, so that the per-instance lower-bound
  shape `∀ alg w, … → ¬ Solves alg w` of the generated rows does not speak about non-instances
  (a disconnected graph has no admissible adversary at all).
* **Measures**: `agents` is the team; `time` is the least uniform bound on the round of
  broadcast over the admissible adversaries (`instanceTime`), with `timeBounded` saying that
  one exists; the survey records no memory and no colours for the family, so `bits` and
  `colours` are `0`.

The topology axis: `arbitrary` (every connected graph), `ring` (a cycle of `n ≥ 3` nodes),
`complete` (`G = ⊤`), `bipartite` (a proper 2-colouring), `hypercube` (`Q_j`), `grid` (an
`a × b` grid, `a, b ≥ 1`).
-/

namespace MobilityMatters.Assemble.BroadcastAgents

open MobilityMatters.Formalization

/-! ## The axes -/

/-- The axis `communication`: only the value `local` (co-located agents) is in the family. -/
inductive Communication where
  | local_
  deriving DecidableEq, Repr

/-- The axis `direction`: only `undirected`. -/
inductive Direction where
  | undirected
  deriving DecidableEq, Repr

/-- The axis `dynamics`: a static graph, or a 1-interval connected dynamic graph. -/
inductive Dynamics where
  | static
  | oneInterval
  deriving DecidableEq, Repr

/-- The axis `ids`: only `unique`. -/
inductive Ids where
  | unique
  deriving DecidableEq, Repr

/-- The axis `initial`: only `dispersed` (distinct nodes). -/
inductive Initial where
  | dispersed
  deriving DecidableEq, Repr

/-- The axis `timing`: only `sync`. -/
inductive Timing where
  | sync
  deriving DecidableEq, Repr

/-- The axis `topology`. -/
inductive Topology where
  | arbitrary
  | ring
  | complete
  | bipartite
  | hypercube
  | grid
  deriving DecidableEq, Repr

/-- The id of the value of `dynamics`, as the survey writes it. -/
def Dynamics.id : Dynamics → String
  | .static => "static"
  | .oneInterval => "1-interval"

/-- The id of the value of `topology`, as the survey writes it. -/
def Topology.id : Topology → String
  | .arbitrary => "arbitrary"
  | .ring => "ring"
  | .complete => "complete"
  | .bipartite => "bipartite"
  | .hypercube => "hypercube"
  | .grid => "grid"

/-- The **axes** of a variant of the family. -/
structure BroadcastAxes where
  communication : Communication := .local_
  direction : Direction := .undirected
  dynamics : Dynamics
  ids : Ids := .unique
  initial : Initial := .dispersed
  timing : Timing := .sync
  topology : Topology := .arbitrary

/-- The **goal** of the family: there is only one, broadcast. -/
inductive BroadcastGoal where
  | broadcast
  deriving DecidableEq, Repr

/-- The goal of the family `broadcast-agents`: every agent holds the message. -/
def broadcastGoal : BroadcastGoal := .broadcast

/-- The **assumptions** of a variant, as the survey writes them: every axis in alphabetical
order, the topology only when it is not `arbitrary`. -/
def axesToAssumptions (ax : BroadcastAxes) : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", ax.dynamics.id),
    ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync")] ++
    (if ax.topology = .arbitrary then [] else [("topology", ax.topology.id)])

/-! ## The topologies -/

/-- A **ring**: a cycle of `n ≥ 3` nodes, labelled by `ZMod n` so that `x` is adjacent to
`x ± 1`. -/
def IsRing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ ∃ f : Fin n ≃ ZMod n, ∀ u v, G.Adj u v ↔ (f v = f u + 1 ∨ f u = f v + 1)

/-- A **hypercube** `Q_j`: the nodes are the words of `j` bits, adjacent when they differ in
exactly one bit. -/
def IsHypercube {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ j : ℕ, ∃ f : Fin n ≃ (Fin j → Bool),
    ∀ u v, G.Adj u v ↔ (Finset.univ.filter fun i => f u i ≠ f v i).card = 1

/-- An `a × b` **grid**, `a, b ≥ 1`. -/
def IsGrid {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ∃ f : Fin n ≃ Fin a × Fin b, ∀ u v, G.Adj u v ↔
    (((f u).1 = (f v).1 ∧ ((f u).2.val + 1 = (f v).2.val ∨ (f v).2.val + 1 = (f u).2.val)) ∨
     ((f u).2 = (f v).2 ∧ ((f u).1.val + 1 = (f v).1.val ∨ (f v).1.val + 1 = (f u).1.val)))

/-- The side of a vertex in a labelled bipartition. -/
def bipartitionSide {a b : ℕ} : Fin a ⊕ Fin b → Bool
  | .inl _ => false
  | .inr _ => true

/-- The source lower bound uses a complete bipartite graph with both sides of
at least three vertices.  The equivalence records the actual side sizes. -/
def IsCompleteBipartiteLarge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ f : Fin n ≃ Fin a ⊕ Fin b,
    ∀ u v, G.Adj u v ↔ bipartitionSide (f u) ≠ bipartitionSide (f v)

/-- The square-grid specialization of the source lower bound. -/
def IsSquareGridLarge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a : ℕ, 2 ≤ a ∧ ∃ f : Fin n ≃ Fin a × Fin a, ∀ u v, G.Adj u v ↔
    (((f u).1 = (f v).1 ∧ ((f u).2.val + 1 = (f v).2.val ∨ (f v).2.val + 1 = (f u).2.val)) ∨
     ((f u).2 = (f v).2 ∧ ((f u).1.val + 1 = (f v).1.val ∨ (f v).1.val + 1 = (f u).1.val)))

theorem IsSquareGridLarge.isGrid {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsSquareGridLarge G) : IsGrid G := by
  obtain ⟨a, ha, f, hf⟩ := h
  exact ⟨a, a, by omega, by omega, f, hf⟩

theorem IsSquareGridLarge.size {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsSquareGridLarge G) : ∃ a : ℕ, 2 ≤ a ∧ n = a * a := by
  obtain ⟨a, ha, f, _⟩ := h
  refine ⟨a, ha, ?_⟩
  simpa using Fintype.card_congr f

theorem IsCompleteBipartiteLarge.isBipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCompleteBipartiteLarge G) :
    ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨_, _, _, _, f, hf⟩ := h
  exact ⟨fun u => bipartitionSide (f u), fun u v huv => (hf u v).mp huv⟩

theorem IsCompleteBipartiteLarge.size {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCompleteBipartiteLarge G) : 6 ≤ n := by
  obtain ⟨a, b, ha, hb, f, _⟩ := h
  have hcard : n = a + b := by simpa using Fintype.card_congr f
  omega

/-- The graph belongs to the topology of the axis. -/
def Topology.holds : Topology → {n : ℕ} → SimpleGraph (Fin n) → Prop
  | .arbitrary, _, _ => True
  | .ring, _, G => IsRing G
  | .complete, _, G => G = ⊤
  | .bipartite, _, G => ∃ c : Fin _ → Bool, ∀ u v, G.Adj u v → c u ≠ c v
  | .hypercube, _, G => IsHypercube G
  | .grid, _, G => IsGrid G

/-! ## Instances, algorithms, adversaries and runs -/

/-- An **instance**: the graph, the team and the adversary's start. -/
structure BInstance where
  n : ℕ
  G : SimpleGraph (Fin n)
  team : ℕ
  start : Fin team → Fin n

/-- A **well-formed** instance of the variant: `G` is connected and of the topology of the
variant, there are at least two agents, and they start on distinct nodes. -/
def InstanceOk (ax : BroadcastAxes) (w : BInstance) : Prop :=
  w.G.Connected ∧ ax.topology.holds w.G ∧ 2 ≤ w.team ∧ Function.Injective w.start

/-- What every agent sees in a round (global visibility): the snapshot, the position of
every agent and which agents are informed. -/
structure Obs (n k : ℕ) where
  snap : SimpleGraph (Fin n)
  pos : Fin k → Fin n
  informed : Fin k → Prop

/-- An **algorithm**: the team, at least two agents (one source and at least one ignorant
agent), and the centralised step: from the underlying graph, the current observation and the
earlier observations (most recent first), the node every agent tries to reach. -/
structure BAlgorithm where
  agents : ℕ
  two_le : 2 ≤ agents
  step : (n : ℕ) → SimpleGraph (Fin n) → Obs n agents → List (Obs n agents) →
    Fin agents → Fin n

/-- The **state** of a run: positions, statuses and the history of observations. -/
structure BState (n k : ℕ) where
  pos : Fin k → Fin n
  informed : Fin k → Prop
  hist : List (Obs n k)

/-- The move along the snapshot `H`: to `q` when it is a neighbour of `p` in `H`, else stay. -/
noncomputable def moveTo {n : ℕ} (H : SimpleGraph (Fin n)) (p q : Fin n) : Fin n := by
  classical
  exact if H.Adj p q then q else p

/-- **One round**: the snapshot `H`, every agent moves (or stays), and every agent that ends
the round on a node with an informed agent is informed. -/
noncomputable def BState.next (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n alg.agents) : BState n alg.agents :=
  let o : Obs n alg.agents := ⟨H, s.pos, s.informed⟩
  let pos' : Fin alg.agents → Fin n := fun i => moveTo H (s.pos i) (alg.step n G o s.hist i)
  { pos := pos'
    informed := fun i => s.informed i ∨ ∃ j, s.informed j ∧ pos' j = pos' i
    hist := o :: s.hist }

/-- An **adversary**: the snapshot of the round, from the whole state of the run. -/
def BAdversary (n k : ℕ) : Type := BState n k → SimpleGraph (Fin n)

/-- An **admissible** adversary: every snapshot is a connected spanning subgraph of `G`, and
the snapshot is `G` itself in a static graph. -/
def AdvOk (ax : BroadcastAxes) {n k : ℕ} (G : SimpleGraph (Fin n)) (adv : BAdversary n k) :
    Prop :=
  ∀ s, adv s ≤ G ∧ (adv s).Connected ∧ (ax.dynamics = .static → adv s = G)

/-- The **initial state**: the start, only the source agent `0` informed, no history. -/
def initState {n k : ℕ} (start : Fin k → Fin n) : BState n k :=
  ⟨start, fun i => i.val = 0, []⟩

/-- The **run** of the algorithm against the adversary. -/
noncomputable def run (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents) :
    ℕ → BState n alg.agents
  | 0 => initState start
  | r + 1 => (run alg G start adv r).next alg G (adv (run alg G start adv r))

/-- **Broadcast** holds in a state: every agent is informed. -/
def Broadcast {n k : ℕ} (s : BState n k) : Prop := ∀ i, s.informed i

/-- The start of the algorithm's team in the instance. -/
def startOf (alg : BAlgorithm) (w : BInstance) (h : alg.agents = w.team) :
    Fin alg.agents → Fin w.n :=
  w.start ∘ Fin.cast h

/-- **The algorithm solves the instance**: the instance is well formed, the teams agree, and
against every admissible adversary broadcast holds in some round. -/
def BSolves (ax : BroadcastAxes) (alg : BAlgorithm) (w : BInstance) : Prop :=
  InstanceOk ax w ∧ ∃ h : alg.agents = w.team, ∀ adv : BAdversary w.n alg.agents,
    AdvOk ax w.G adv → ∃ r, Broadcast (run alg w.G (startOf alg w h) adv r)

/-- A **uniform time bound**: against every admissible adversary broadcast holds by round
`T`. -/
def TimeBound (ax : BroadcastAxes) (alg : BAlgorithm) (w : BInstance)
    (h : alg.agents = w.team) (T : ℕ) : Prop :=
  ∀ adv : BAdversary w.n alg.agents, AdvOk ax w.G adv →
    ∃ r ≤ T, Broadcast (run alg w.G (startOf alg w h) adv r)

/-- The **time** of the algorithm on the instance: the least uniform bound, `0` when there is
none (then `timeBounded` fails). -/
noncomputable def instanceTime (ax : BroadcastAxes) (alg : BAlgorithm) (w : BInstance) : ℕ := by
  classical
  exact if h : alg.agents = w.team then
      if h2 : ∃ T, TimeBound ax alg w h T then Nat.find h2 else 0
    else 0

/-- The **assembled model** of a variant. -/
noncomputable def assemble (ax : BroadcastAxes) (_goal : BroadcastGoal) : Model where
  assumptions := axesToAssumptions ax
  World := BInstance
  Algo := BAlgorithm
  goal alg w := BSolves ax alg w
  Solves alg w := BSolves ax alg w
  team w := w.team
  size w := w.n
  edges w := Nat.card w.G.edgeSet
  degree w := w.n - 1
  -- the **diameter** of the graph `G` (6 Nov 2026); in the dynamic variants `G` is the
  -- underlying graph, and the generator reads `D` only in the static variant
  diameter w := graphDiameter w.G
  agents alg := alg.agents
  colours _ := 0
  bits _ _ := 0
  time alg w := instanceTime ax alg w
  admits alg w := w.team = alg.agents ∧ InstanceOk ax w
  timeBounded alg w := ∃ h : alg.agents = w.team, ∃ T, TimeBound ax alg w h T

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (ax : BroadcastAxes) (g : BroadcastGoal) :
    (assemble ax g).assumptions = axesToAssumptions ax := rfl

/-- A single broadcast program for input teams.  The global observation contains
the uniquely identified agents, so the program can inspect the team size. -/
structure BUniformProgram where
  step : (n k : ℕ) → SimpleGraph (Fin n) → Obs n k → List (Obs n k) → Fin k → Fin n

/-- Specialize the program to a legal team.  The maximum only supplies a legal
legacy algorithm on inputs with fewer than two agents; such instances are not admitted. -/
def BUniformProgram.runAlgorithm (u : BUniformProgram) (k : ℕ) : BAlgorithm where
  agents := max 2 k
  two_le := Nat.le_max_left 2 k
  step := fun n G obs hist i => u.step n (max 2 k) G obs hist i

/-- Input-team broadcast model, available for the migration of the generated rows. -/
noncomputable def assembleT (ax : BroadcastAxes) (goal : BroadcastGoal) : Model :=
  (assemble ax goal).teamFromInstance BUniformProgram
    (Knowledge.nothing _) (fun u _ k => u.runAlgorithm k)

theorem assembleT_assumptions (ax : BroadcastAxes) (goal : BroadcastGoal) :
    (assembleT ax goal).assumptions = axesToAssumptions ax := rfl

theorem assembleT_teamAt (ax : BroadcastAxes) (goal : BroadcastGoal)
    (u : (assembleT ax goal).Algo) (w : (assembleT ax goal).World) :
    (assembleT ax goal).teamAt u w = w.team := rfl

theorem assembleT_admits (ax : BroadcastAxes) (goal : BroadcastGoal)
    (u : BUniformProgram) (w : BInstance) :
    (assembleT ax goal).admits u w ↔ InstanceOk ax w := by
  change (w.team = max 2 w.team ∧ InstanceOk ax w) ↔ _
  constructor
  · exact And.right
  · intro h
    exact ⟨(Nat.max_eq_right h.2.2.1).symm, h⟩

/-! ## Basic facts about runs -/

/-- The move goes to the target or stays. -/
theorem moveTo_cases {n : ℕ} (H : SimpleGraph (Fin n)) (p q : Fin n) :
    (H.Adj p q ∧ moveTo H p q = q) ∨ moveTo H p q = p := by
  classical
  unfold moveTo
  by_cases h : H.Adj p q
  · left; exact ⟨h, by simp [h]⟩
  · right; simp [h]

/-- Moving to a neighbour in the snapshot succeeds. -/
theorem moveTo_of_adj {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Fin n} (h : H.Adj p q) :
    moveTo H p q = q := by
  classical
  unfold moveTo; simp [h]

/-- Moving to one's own node is staying. -/
@[simp] theorem moveTo_self {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n) :
    moveTo H p p = p := by
  classical
  unfold moveTo; simp

/-- **An informed agent stays informed.** -/
theorem informed_next {alg : BAlgorithm} {n : ℕ} {G H : SimpleGraph (Fin n)}
    {s : BState n alg.agents} {i : Fin alg.agents} (h : s.informed i) :
    (s.next alg G H).informed i :=
  Or.inl h

/-- **The source agent is always informed.** -/
theorem run_informed_zero (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents) (i : Fin alg.agents)
    (hi : i.val = 0) : ∀ r, (run alg G start adv r).informed i
  | 0 => hi
  | r + 1 => informed_next (run_informed_zero alg G start adv i hi r)

/-- The static adversary (`G` in every round) is admissible on a connected graph. -/
theorem advOk_const (ax : BroadcastAxes) {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) : AdvOk ax G (fun _ => G : BAdversary n k) :=
  fun _ => ⟨le_rfl, hG, fun _ => rfl⟩

end MobilityMatters.Assemble.BroadcastAgents
