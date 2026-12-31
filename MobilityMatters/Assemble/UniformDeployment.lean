module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# The assembler of the family `uniform-deployment-graphs`

Following `DESIGN.md` (layer 2), the model of a variant is *assembled* from the values of its
axes:

```
assemble : UDAxes → UDGoal → Formalization.Model
```

The family (`data/problems/exploration/uniform-deployment-graphs.json`, statement): `k ≤ n`
anonymous **agents** start on **distinct** nodes, chosen by the adversary, of a **ring** of `n`
nodes, and must reach a configuration in which they are **evenly spread** -- every two agents
that are consecutive along the ring at distance `⌊n/k⌋` or `⌈n/k⌉` -- and stop there.
**Almost uniform deployment** asks this of all agents but one ([Shibata2022Almost], §2.2,
Definition 1).

## What is assembled

The model of agents is the one of [Shibata2022Almost], §2.1 (and, as reported there, of
[Shibata2018Uniform]):

* **Instance** (`UInstance`): the size `n`, the team `k` and the adversary's start
  `Fin k → ZMod n`. It is well formed (`InstanceOk`) when `n ≥ 3`, `1 ≤ k ≤ n` and the start
  is **dispersed** (injective).
* **Agents** (`UAlgorithm`): anonymous, deterministic, with the same program. An agent has
  `states n k` memory states (it **knows `n` and `k`**: [Shibata2022Almost] gives one of them;
  on static rings the two are equivalent, as both papers note); `bits` is `⌈log₂ states⌉`, so
  the memory measure measures. In an activation an agent looks at its node only: whether a
  **token** lies there, the **number of agents** there (strong multiplicity detection), and
  whether it was **blocked** in its last activation ([Shibata2022Almost], §2.1: "agents can
  detect whether they are blocked"); it then changes its state and tries to move clockwise,
  counter-clockwise, or stays. The agents agree on the clockwise direction (chirality). There
  are no messages. A **halted** agent never acts again.
* **Tokens**: every agent's token lies on its start node (its *home*) from the start. Both
  papers' algorithms release the token there at once and never elsewhere
  ([Shibata2022Almost], fn. 2: "each agent releases its token only at its starting node"); the
  papers' agents may release it later or elsewhere, which this model does not offer.
* **Direction**: on a `directed` ring only the clockwise edges exist, so a counter-clockwise
  move is blocked; on an `undirected` ring both are allowed.
* **Dynamics**: in every step the adversary chooses at most one **missing edge** (the edge
  between `e` and `e + 1`), adaptively, from the configuration (`UAdversary`): a ring minus one
  edge is connected, so this is exactly the 1-interval connected ring. A `static` ring has no
  missing edge.
* **Timing**: a schedule says which agents are activated in each step (`USchedule`). Under
  `sync` every agent is activated in every step; under `async` the schedule is any **fair**
  one (every agent is activated infinitely often), and an activation is atomic (look, compute,
  move), as in [Shibata2022Almost], §2.1.
* **Goal**: `exact` -- the agents are on distinct nodes forming a uniform set (`UniformSet`),
  and every agent has halted; `almost` -- for some agent `i₀`, the other agents are on distinct
  nodes of a uniform set of `k` nodes, and every agent has halted (Definition 1 of
  [Shibata2022Almost], read as "ignoring `i₀`, the agents occupy all but one node of an
  evenly spread set").
* **Solves**: the instance is well formed and, for every admissible schedule and adversary,
  the run reaches a configuration that meets the goal (it stays there: every agent has halted).
* **Measures**: `bits` is the memory; `time` is the least `T` such that, for every admissible
  schedule and adversary, the goal holds once `T` asynchronous **rounds** have elapsed (a round
  ends when every agent has been activated at least once since it began; under `sync` a round
  is a step), and `timeBounded` says that such a `T` exists. **The moves** (6 Nov 2026) are a
  measure of their own: `moves` is the least bound on the edge traversals of all agents over
  the admissible runs (`MoveBound`), `movesBounded` that one exists; the generator states the
  survey's move rows on `Model.onMoves` (the model read on its moves). `team` is `k`, the instance's; the algorithm does not fix the team (`agents` is `0`,
  `teamAt` reads the instance). The memory and the time are read on the **instances of the
  family** (`InstanceOk`); on a malformed instance (no agent, a ring of fewer than three
  nodes, two agents on one node) they are `0`, so that a bound `O(f)` on them, which the
  framework quantifies over every value of `World`, speaks of the family's instances.
-/

namespace MobilityMatters.Assemble.UniformDeployment

open MobilityMatters.Formalization
open scoped BigOperators

/-! ## The axes -/

/-- The axis `direction`. -/
inductive Direction where
  | directed
  | undirected
  deriving DecidableEq, Repr

/-- The axis `dynamics`: a static ring, or a 1-interval connected one. -/
inductive Dynamics where
  | static
  | oneInterval
  deriving DecidableEq, Repr

/-- The axis `faults`: only `none`. -/
inductive Faults where
  | none
  deriving DecidableEq, Repr

/-- The axis `goal`: uniform deployment, or almost uniform deployment. -/
inductive GoalKind where
  | exact
  | almost
  deriving DecidableEq, Repr

/-- The axis `initial`: only `dispersed`. -/
inductive Initial where
  | dispersed
  deriving DecidableEq, Repr

/-- The axis `timing`. -/
inductive Timing where
  | async
  | sync
  deriving DecidableEq, Repr

/-- The axis `topology`: only `ring`. -/
inductive Topology where
  | ring
  deriving DecidableEq, Repr

/-- The id of the value of `direction`, as the survey writes it. -/
def Direction.id : Direction → String
  | .directed => "directed"
  | .undirected => "undirected"

/-- The id of the value of `dynamics`, as the survey writes it. -/
def Dynamics.id : Dynamics → String
  | .static => "static"
  | .oneInterval => "1-interval"

/-- The id of the value of `goal`, as the survey writes it. -/
def GoalKind.id : GoalKind → String
  | .exact => "exact"
  | .almost => "almost"

/-- The **axes** of a variant of the family. -/
structure UDAxes where
  direction : Direction
  dynamics : Dynamics
  faults : Faults := .none
  goal : GoalKind
  initial : Initial := .dispersed
  timing : Timing := .async
  topology : Topology := .ring

/-- The **goal** of the family: there is only one, deployment (its reading is the axis
`goal`). -/
inductive UDGoal where
  | deployment
  deriving DecidableEq, Repr

/-- The goal of the family `uniform-deployment-graphs`. -/
def deploymentGoal : UDGoal := .deployment

/-- The **assumptions** of a variant, as the survey writes them: every axis in alphabetical
order, the timing only when it is not `async` (its level-0 value). -/
def axesToAssumptions (ax : UDAxes) : Assumptions :=
  [("direction", ax.direction.id), ("dynamics", ax.dynamics.id), ("faults", "none"),
    ("goal", ax.goal.id), ("initial", "dispersed")] ++
    (if ax.timing = .sync then [("timing", "sync")] else []) ++ [("topology", "ring")]

/-! ## Instances, agents, runs -/

/-- An **instance**: the size of the ring, the team and the adversary's start. -/
structure UInstance where
  n : ℕ
  k : ℕ
  start : Fin k → ZMod n

/-- A **well-formed** instance: a ring of at least three nodes, `1 ≤ k ≤ n`, and a dispersed
start. -/
def InstanceOk (w : UInstance) : Prop :=
  3 ≤ w.n ∧ 1 ≤ w.k ∧ w.k ≤ w.n ∧ Function.Injective w.start

/-- A move: stay, one edge clockwise (`+1`), one edge counter-clockwise (`-1`). -/
inductive Move where
  | stay
  | cw
  | ccw
  deriving DecidableEq, Repr

/-- What an agent sees in an activation: whether a token lies on its node, the number of
agents on its node (itself included), and whether it was blocked in its last activation. -/
structure View where
  token : Bool
  agents : ℕ
  blocked : Bool

/-- An **algorithm**: the number of memory states for a ring of `n` nodes and `k` agents, the
initial state, which states are halted, and the step: from the state and the view, the new
state and the move. -/
structure UAlgorithm where
  states : ℕ → ℕ → ℕ
  init : (n k : ℕ) → Fin (states n k)
  halted : (n k : ℕ) → Fin (states n k) → Bool
  step : (n k : ℕ) → Fin (states n k) → View → Fin (states n k) × Move

/-- A **configuration**: the node of every agent, its state, and whether it was blocked in its
last activation. -/
structure Conf (n k : ℕ) (σ : Type) where
  pos : Fin k → ZMod n
  st : Fin k → σ
  blocked : Fin k → Bool

/-- The result of trying a move from `p`: on a directed ring a counter-clockwise move is
blocked; a move across the missing edge (`e – e+1`) is blocked. -/
def moveResult {n : ℕ} (dir : Direction) (missing : Option (ZMod n)) (p : ZMod n) :
    Move → ZMod n
  | .stay => p
  | .cw => if missing = some p then p else p + 1
  | .ccw => if dir = .directed ∨ missing = some (p - 1) then p else p - 1

/-- The view of agent `i` in a configuration, the tokens lying on the homes. -/
def viewOf {n k : ℕ} {σ : Type} (home : Fin k → ZMod n) (c : Conf n k σ) (i : Fin k) : View :=
  ⟨decide (∃ j, home j = c.pos i), (Finset.univ.filter fun j => c.pos j = c.pos i).card,
    c.blocked i⟩

/-- **One step**: the activated agents that have not halted look, compute and try to move;
the missing edge is `missing`. -/
def Conf.next (alg : UAlgorithm) (dir : Direction) (n k : ℕ) (home : Fin k → ZMod n)
    (act : Fin k → Bool) (missing : Option (ZMod n)) (c : Conf n k (Fin (alg.states n k))) :
    Conf n k (Fin (alg.states n k)) :=
  let live : Fin k → Bool := fun i => act i && !alg.halted n k (c.st i)
  let out : Fin k → Fin (alg.states n k) × Move := fun i => alg.step n k (c.st i) (viewOf home c i)
  { pos := fun i => if live i then moveResult dir missing (c.pos i) (out i).2 else c.pos i
    st := fun i => if live i then (out i).1 else c.st i
    blocked := fun i => if live i then
        decide ((out i).2 ≠ .stay ∧ moveResult dir missing (c.pos i) (out i).2 = c.pos i)
      else c.blocked i }

/-- A **schedule**: the agents activated in each step. -/
def USchedule (k : ℕ) : Type := ℕ → Fin k → Bool

/-- An **adversary**: the missing edge of each step, from the step and the configuration. -/
def UAdversary (alg : UAlgorithm) (n k : ℕ) : Type :=
  ℕ → Conf n k (Fin (alg.states n k)) → Option (ZMod n)

/-- The **initial configuration**: every agent on its home, in the initial state. -/
def initConf (alg : UAlgorithm) (w : UInstance) : Conf w.n w.k (Fin (alg.states w.n w.k)) :=
  ⟨w.start, fun _ => alg.init w.n w.k, fun _ => false⟩

/-- The **run** of the algorithm on the instance, under the schedule and the adversary. -/
def run (alg : UAlgorithm) (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary alg w.n w.k) : ℕ → Conf w.n w.k (Fin (alg.states w.n w.k))
  | 0 => initConf alg w
  | t + 1 => (run alg dir w sch adv t).next alg dir w.n w.k w.start (sch t)
      (adv t (run alg dir w sch adv t))

/-- An **admissible schedule**: every agent in every step (`sync`), or a fair one (`async`). -/
def SchedOk (ax : UDAxes) {k : ℕ} (sch : USchedule k) : Prop :=
  match ax.timing with
  | .sync => ∀ t i, sch t i = true
  | .async => ∀ i t, ∃ t' ≥ t, sch t' i = true

/-- An **admissible adversary**: no missing edge on a static ring; on a 1-interval connected
ring at most one edge is missing in each step, which the type already says. -/
def AdvOk (ax : UDAxes) {alg : UAlgorithm} {n k : ℕ} (adv : UAdversary alg n k) : Prop :=
  ax.dynamics = .static → ∀ t c, adv t c = none

/-! ## The goal -/

/-- A set of `k` nodes is **evenly spread** (uniform): it has `k` nodes, and the next node of
the set after any node of it is at distance at least `⌊n/k⌋` and at most `⌈n/k⌉`. -/
def UniformSet (n k : ℕ) (U : Finset (ZMod n)) : Prop :=
  U.card = k ∧ ∀ u ∈ U, (∀ d : ℕ, 1 ≤ d → d < n / k → u + (d : ZMod n) ∉ U) ∧
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ (n + k - 1) / k ∧ u + (d : ZMod n) ∈ U)

/-- The configuration is **deployed**: `exact` -- the agents are on distinct nodes, which are
evenly spread; `almost` -- ignoring one agent, the others are on distinct nodes of an evenly
spread set of `k` nodes. -/
def Deployed (g : GoalKind) {n k : ℕ} (pos : Fin k → ZMod n) : Prop :=
  match g with
  | .exact => Function.Injective pos ∧ UniformSet n k (Finset.univ.image pos)
  | .almost => ∃ i₀ : Fin k, ∃ U : Finset (ZMod n), UniformSet n k U ∧
      (∀ i, i ≠ i₀ → pos i ∈ U) ∧ ∀ i j, i ≠ i₀ → j ≠ i₀ → pos i = pos j → i = j

/-- The goal holds in a configuration: deployed, and every agent has halted. -/
def Done (ax : UDAxes) (alg : UAlgorithm) (w : UInstance)
    (c : Conf w.n w.k (Fin (alg.states w.n w.k))) : Prop :=
  Deployed ax.goal c.pos ∧ ∀ i, alg.halted w.n w.k (c.st i) = true

/-- **The algorithm solves the instance**: the instance is well formed, and every admissible
run reaches a configuration that meets the goal. -/
def USolves (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) : Prop :=
  InstanceOk w ∧ ∀ (sch : USchedule w.k) (adv : UAdversary alg w.n w.k),
    SchedOk ax sch → AdvOk ax adv → ∃ t, Done ax alg w (run alg ax.direction w sch adv t)

/-- **Rounds**: by step `t`, `j` rounds of the schedule have ended (a round ends when every
agent has been activated at least once since it began). -/
def RoundsBy {k : ℕ} (sch : USchedule k) : ℕ → ℕ → Prop
  | 0, _ => True
  | j + 1, t => ∃ s ≤ t, RoundsBy sch j s ∧ ∀ i, ∃ u, s ≤ u ∧ u < t ∧ sch u i = true

/-- A **time bound** `T`: in every admissible run the goal holds once `T` rounds have ended. -/
def TimeBound (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) (T : ℕ) : Prop :=
  ∀ (sch : USchedule w.k) (adv : UAdversary alg w.n w.k), SchedOk ax sch → AdvOk ax adv →
    ∀ t, RoundsBy sch T t → Done ax alg w (run alg ax.direction w sch adv t)

/-- The **time** of the algorithm on the instance: the least time bound, `0` when there is
none (then `timeBounded` fails). -/
noncomputable def instanceTime (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ T, TimeBound ax alg w T then Nat.find h else 0

/-- **The moves of a run by step `t`** (6 Nov 2026): the number of edge traversals, an agent
traversing an edge in a step when its node changes (a blocked move, or a stay, is not a
traversal; on a ring of at least three nodes a traversal always changes the node). -/
def movesBy (alg : UAlgorithm) (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary alg w.n w.k) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, ∑ i : Fin w.k,
    if (run alg dir w sch adv (s + 1)).pos i = (run alg dir w sch adv s).pos i then 0 else 1

/-- A **move bound** `m`: no admissible run makes more than `m` traversals, in all. -/
def MoveBound (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) (m : ℕ) : Prop :=
  ∀ (sch : USchedule w.k) (adv : UAdversary alg w.n w.k), SchedOk ax sch → AdvOk ax adv →
    ∀ t, movesBy alg ax.direction w sch adv t ≤ m

/-- The **moves** of the algorithm on the instance: the least move bound, `0` when there is
none (then `movesBounded` fails). -/
noncomputable def instanceMoves (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ m, MoveBound ax alg w m then Nat.find h else 0

/-- The least move bound is a move bound, and it is at most any move bound. -/
theorem instanceMoves_le (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) {m : ℕ}
    (h : MoveBound ax alg w m) : instanceMoves ax alg w ≤ m := by
  classical
  unfold instanceMoves
  split_ifs with hh
  · exact Nat.find_min' _ h
  · exact absurd ⟨m, h⟩ hh

/-- The **assembled model** of a variant. -/
noncomputable def assemble (ax : UDAxes) (_goal : UDGoal) : Model where
  assumptions := axesToAssumptions ax
  World := UInstance
  Algo := UAlgorithm
  goal alg w := USolves ax alg w
  Solves alg w := USolves ax alg w
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits alg w := by
    classical
    exact if InstanceOk w then Nat.clog 2 (alg.states w.n w.k) else 0
  time alg w := by
    classical
    exact if InstanceOk w then instanceTime ax alg w else 0
  admits _ w := InstanceOk w
  timeBounded alg w := ∃ T, TimeBound ax alg w T
  teamAt _ w := w.k
  -- the **moves** (6 Nov 2026): the edge traversals of all agents in a run, a measure of its
  -- own (the survey records `O(kn)` moves beside `O(n log k)` rounds), read as `time` by
  -- `Model.onMoves` in the generated move rows
  moves alg w := by
    classical
    exact if InstanceOk w then instanceMoves ax alg w else 0
  movesBounded alg w := ∃ m, MoveBound ax alg w m

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (ax : UDAxes) (g : UDGoal) :
    (assemble ax g).assumptions = axesToAssumptions ax := rfl

/-! ## Basic facts -/

/-- The synchronous schedule. -/
def syncSched (k : ℕ) : USchedule k := fun _ _ => true

/-- The synchronous schedule is admissible under every timing. -/
theorem syncSched_ok (ax : UDAxes) (k : ℕ) : SchedOk ax (syncSched k) := by
  unfold SchedOk
  cases ax.timing
  · exact fun i t => ⟨t, le_rfl, rfl⟩
  · exact fun _ _ => rfl

/-- Under the synchronous schedule, `j` rounds have ended by step `j`. -/
theorem roundsBy_sync {k : ℕ} (hk : 1 ≤ k) : ∀ j, RoundsBy (syncSched k) j j
  | 0 => trivial
  | j + 1 => ⟨j, Nat.le_succ j, roundsBy_sync hk j, fun _ => ⟨j, le_rfl, Nat.lt_succ_self j, rfl⟩⟩

/-- The adversary that never removes an edge. -/
def noAdv (alg : UAlgorithm) (n k : ℕ) : UAdversary alg n k := fun _ _ => none

/-- It is admissible on every ring. -/
theorem noAdv_ok (ax : UDAxes) (alg : UAlgorithm) (n k : ℕ) : AdvOk ax (noAdv alg n k) :=
  fun _ _ _ => rfl

/-- A move changes the node by `0`, `+1` or `-1`. -/
theorem moveResult_cases {n : ℕ} (dir : Direction) (missing : Option (ZMod n)) (p : ZMod n)
    (m : Move) : moveResult dir missing p m = p ∨ moveResult dir missing p m = p + 1 ∨
      moveResult dir missing p m = p - 1 := by
  cases m <;> simp only [moveResult] <;> (try split_ifs) <;> simp

/-- **The displacement**: after `t` steps an agent is within `t` edges of its home. -/
theorem run_displacement (alg : UAlgorithm) (dir : Direction) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (i : Fin w.k) :
    ∀ t : ℕ, ∃ z : ℤ, |z| ≤ (t : ℤ) ∧ (run alg dir w sch adv t).pos i = w.start i + (z : ZMod w.n)
  | 0 => ⟨0, by simp, by simp [run, initConf]⟩
  | t + 1 => by
    obtain ⟨z, hz, hp⟩ := run_displacement alg dir w sch adv i t
    simp only [run, Conf.next]
    split_ifs
    · rcases moveResult_cases dir (adv t (run alg dir w sch adv t))
          ((run alg dir w sch adv t).pos i) _ with h | h | h <;> rw [h, hp]
      · exact ⟨z, by push_cast; omega, rfl⟩
      · exact ⟨z + 1, by push_cast; rw [abs_le] at hz ⊢; constructor <;> linarith [hz.1, hz.2],
          by push_cast; ring⟩
      · exact ⟨z - 1, by push_cast; rw [abs_le] at hz ⊢; constructor <;> linarith [hz.1, hz.2],
          by push_cast; ring⟩
    · exact ⟨z, by push_cast; omega, hp⟩

/-- Two distinct nodes of a uniform set are at least `⌊n/k⌋` apart (clockwise). -/
theorem UniformSet.far {n k : ℕ} [NeZero n] {U : Finset (ZMod n)} (hU : UniformSet n k U)
    {u v : ZMod n} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) : n / k ≤ (v - u).val := by
  by_contra hlt
  rw [not_le] at hlt
  have h0 : (v - u).val ≠ 0 := by
    intro h; apply huv; rw [ZMod.val_eq_zero, sub_eq_zero] at h; exact h.symm
  apply (hU.2 u hu).1 (v - u).val (Nat.one_le_iff_ne_zero.mpr h0) hlt
  rw [ZMod.natCast_zmod_val]; simpa using hv

/-! ## What the agents know (6 Nov 2026)

[Shibata2022Almost] gives its agents **one** of `n` and `k` (§2.1: "(i) agents know `n`, and
(ii) agents know `k`"); on static rings the two are equivalent, on dynamic rings they are not
(Theorem 4 assumes `n`, Theorem 5 assumes `k`). The survey records the knowledge with the
result (`assumes`), not as an axis of the variant, so the knowledge is a **parameter of the
assembler** (`assembleK`), not a field of `UDAxes`; `assemble` is the model in which the agents
know both (`assembleK ax .both g = assemble ax g`).

* **What an agent does not know is replaced by `0`** (`UAlgorithm.knowing`): an agent that
  knows only `n` runs `alg.step n 0`, so its behaviour does not depend on `k`; one that knows
  only `k` runs `alg.step 0 k`.
* **The memory** of an agent that does not know both cannot be its number of states: that
  number is a function of what it knows only, so an agent that knows only `n` and stores the
  `k` token offsets of [Shibata2022Almost] would have `2^{Θ(n log n)}` states whatever `k` is,
  and the bound `O(k log n)` (of the bits it **uses**) could not be stated. The memory is then
  `⌈log₂⌉` of the number of states that **occur** on the instance (in some admissible run, at
  some agent and time: `usedStates`). This is the memory the agent uses up to `O(log n)` bits:
  numbering the states of each team `k' ≤ n` by the least team in whose runs they occur, a
  state that occurs with team `k` is written in `⌈log₂ (n+1)⌉ + ⌈log₂ usedStates⌉` bits.
* Everything else (instances, runs, goal, time) is the model of `assemble`, run by the masked
  algorithm.
-/

/-- What the agents know: both `n` and `k`, only the size `n`, or only the team `k`. -/
inductive Knowledge where
  | both
  | size
  | team
  deriving DecidableEq, Repr

/-- **The algorithm as agents with the knowledge `kn` run it**: what they do not know is
replaced by `0`. -/
def UAlgorithm.knowing (alg : UAlgorithm) : Knowledge → UAlgorithm
  | .both => alg
  | .size => ⟨fun n _ => alg.states n 0, fun n _ => alg.init n 0, fun n _ => alg.halted n 0,
      fun n _ => alg.step n 0⟩
  | .team => ⟨fun _ k => alg.states 0 k, fun _ k => alg.init 0 k, fun _ k => alg.halted 0 k,
      fun _ k => alg.step 0 k⟩

/-- A state **occurs** on the instance: some agent is in it at some time of some admissible
run. -/
def Occurs (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) (s : Fin (alg.states w.n w.k)) :
    Prop :=
  ∃ (sch : USchedule w.k) (adv : UAdversary alg w.n w.k), SchedOk ax sch ∧ AdvOk ax adv ∧
    ∃ t i, (run alg ax.direction w sch adv t).st i = s

/-- The number of states that occur on the instance. -/
noncomputable def usedStates (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact Fintype.card {s // Occurs ax alg w s}

/-- The number of states that occur is at most the number of states. -/
theorem usedStates_le (ax : UDAxes) (alg : UAlgorithm) (w : UInstance) :
    usedStates ax alg w ≤ alg.states w.n w.k := by
  classical
  unfold usedStates
  exact (Fintype.card_subtype_le _).trans (by simp)

/-- The model of agents that do not know both `n` and `k`: the instances, runs, goal and time
of `assemble`, for the masked algorithm (`UAlgorithm.knowing`), and the memory of the states
that occur (`usedStates`). -/
noncomputable def assembleMasked (ax : UDAxes) (kn : Knowledge) (_g : UDGoal) : Model :=
  { assemble ax _g with
    goal := fun alg w => USolves ax (alg.knowing kn) w
    Solves := fun alg w => USolves ax (alg.knowing kn) w
    bits := fun alg w => by
      classical
      exact if InstanceOk w then Nat.clog 2 (usedStates ax (alg.knowing kn) w) else 0
    time := fun alg w => by
      classical
      exact if InstanceOk w then instanceTime ax (alg.knowing kn) w else 0
    timeBounded := fun alg w => ∃ T, TimeBound ax (alg.knowing kn) w T
    moves := fun alg w => by
      classical
      exact if InstanceOk w then instanceMoves ax (alg.knowing kn) w else 0
    movesBounded := fun alg w => ∃ m, MoveBound ax (alg.knowing kn) w m }

/-- **The model of a variant whose agents know `kn`**: `assemble` when they know both,
`assembleMasked` otherwise. -/
noncomputable def assembleK (ax : UDAxes) (kn : Knowledge) (g : UDGoal) : Model :=
  match kn with
  | .both => assemble ax g
  | .size => assembleMasked ax .size g
  | .team => assembleMasked ax .team g

/-- The knowledge does not change the assumptions. -/
theorem assembleK_assumptions (ax : UDAxes) (kn : Knowledge) (g : UDGoal) :
    (assembleK ax kn g).assumptions = axesToAssumptions ax := by
  cases kn <;> rfl

/-- **The source exclusion of a team below `m`**: the instances with fewer than `m` agents are
not admitted (`Model.excluding`). [Shibata2022Almost], §2.2, takes the problem of
[Shibata2018Uniform] for "all `k (≥ 2)` agents" (Theorem 4), and Theorem 5 assumes `k ≥ 4`. -/
def teamAtLeast (m : ℕ) (_ : UAlgorithm) (w : UInstance) : Prop := m ≤ w.k

end MobilityMatters.Assemble.UniformDeployment
