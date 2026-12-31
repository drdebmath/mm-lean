module

public import MobilityMatters.Common.Schedule
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Survey.GatheringObliviousGraphs.Goal

@[expose] public section

/-!
# The assembler of the family `gathering-oblivious-graphs` (rings)

Following `DESIGN.md` (layer 2), the model of a variant is *assembled* from the values of
its axes:

```
assemble : GatherAxes → GatherGoal → Formalization.Model
```

The family `gathering-oblivious-graphs` of the survey puts `k` anonymous **oblivious**
robots on the nodes of a graph.  A robot takes a **snapshot of the whole graph** (Look),
computes, and either stays or moves to a neighbouring node (Move); it keeps nothing from one
cycle to the next.  The goal is that from some round on all robots stand on one node, for
good (`Survey/GatheringObliviousGraphs/Goal.lean`).

## What is assembled

Only the network **`ring`** is assembled.  The other values of the survey's `network` axis
(`non-vertex-transitive`, `hypercube`, `infinite-grid`, `finite-grid`, `tree`, `complete`)
have no value in `Network`, so the generator gives their variants **no** model, and says why.
The scheduler **`async`** is not assembled either: an asynchronous robot may move on a stale
snapshot, and the engine below is round based (atomic Look–Compute–Move cycles); its
variants get no model.

The ring of `n ≥ 3` nodes is `ZMod n`, node `x` being adjacent to `x + 1` and `x - 1`.

* **Snapshot and frame** ([Klasing2008Ring], §2: "the ring is not oriented ... robot `R`
  cannot distinguish between a configuration and its symmetric image").  The robot at node
  `p` sees the ring in a frame `z ↦ p + s z` with `s = ±1`; the **orientation** `s` is chosen
  by the adversary at every activation (`Execution.orient`), since the robots share no
  chirality.  A program can compute the reversed reading itself, so every algorithm of the
  papers -- which acts on the *pair* of readings -- is a program here, and when the robot
  stands on an axis of symmetry the adversary chooses the side, as in the papers.
* **Multiplicity** (`Common.Multiplicity`): the view gives at each node of the frame the
  number of robots there, capped at `1` (`none`: only the occupied nodes), at `2` (`weak`:
  one robot or more than one), or not capped (`strong`) -- `view`.
* **Program**: the team `robots` is a measure of the algorithm (`Model.agents`), as in the
  other assemblers; the move is a function of the size of the ring (which the robot sees in
  its snapshot) and of the view: stay, or one edge forward or backward in the robot's frame.
  The program is the same for every robot (anonymous robots).
* **Schedulers** (`Common.Schedule`): `fsync` (`IsFSync`), `ssync` (`IsSSync`: a non-empty
  set in every round, fair), `sequential` (`IsSequential`: one robot per round, fair), and
  the **order** `round-robin` of the sequential scheduler: one fixed cyclic order of the
  robots, chosen by the adversary, repeated in every epoch (`RoundRobin`;
  [Navarra2025Oblivious], §II).
* **Start** (`initial`): the start is part of the **instance** (the adversary's), for a
  team of every size (`RingInstance.start`); `arbitrary` admits every start, towers
  included, and `dispersed` admits the starts with one robot per node (`Initial.ok`).
* **Solves**: the instance is admitted (its start for the team of the program fits the
  variant) and *every* execution the variant admits from it gathers.  Putting the admission
  into `Solves` keeps the per-instance shape `∀ alg w, … → ¬ Solves alg w` of the generated
  lower bounds from speaking about the starts the variant excludes (a tower start in a
  `dispersed` variant).
* **Time**: the number of complete **epochs** (consecutive intervals in which every robot
  is activated) before the round from which the robots are gathered for good, the
  worst case over the admitted executions (`ringTime`); it is a uniform bound exactly when
  every admitted execution gathers within a common number of epochs (`ringTimeBounded`).
  Under FSYNC an epoch is a round.

## What is proved here

* the assumptions of the model are the ones the axes say (`assemble_assumptions`);
* **executions exist**: from every instance, every program has an execution under every
  scheduler of the assembler (`execution_exists`), so `Solves` is not vacuous;
* the one-robot idle program gathers from every start, under every scheduler
  (`idle_one_solves`): a **degenerate** solver, recorded as such.
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The axes -/

/-- The direction of the edges: the rings of the family are undirected. -/
inductive Direction where
  | undirected
  deriving DecidableEq, Repr

/-- The dynamics of the graph: static. -/
inductive Dynamics where
  | static
  deriving DecidableEq, Repr

/-- The faults: none. -/
inductive Faults where
  | none
  deriving DecidableEq, Repr

/-- Who may stand where at the start: any start (towers included), or one robot per node. -/
inductive Initial where
  | arbitrary
  | dispersed
  deriving DecidableEq, Repr

/-- The network: the ring (this engine) and, since 12 Nov 2026, the complete graph and the
hypercube (their own engines, `Assemble/ObliviousCompleteGathering.lean` and
`Assemble/ObliviousHypercubeGathering.lean`, routed per variant by the generator). -/
inductive Network where
  | ring
  | complete
  | hypercube
  deriving DecidableEq, Repr

/-- The order of a sequential scheduler: any fair order, or round robin. -/
inductive Order where
  | arbitrary
  | roundRobin
  deriving DecidableEq, Repr

/-- The scheduler (the asynchronous one is not assembled). -/
inductive Scheduler where
  | fsync
  | ssync
  | sequential
  deriving DecidableEq, Repr

def Direction.id : Direction → String
  | .undirected => "undirected"

def Dynamics.id : Dynamics → String
  | .static => "static"

def Faults.id : Faults → String
  | .none => "none"

def Initial.id : Initial → String
  | .arbitrary => "arbitrary"
  | .dispersed => "dispersed"

def Network.id : Network → String
  | .ring => "ring"
  | .complete => "complete"
  | .hypercube => "hypercube"

def Scheduler.id : Scheduler → String
  | .fsync => "fsync"
  | .ssync => "ssync"
  | .sequential => "sequential"

/-- The survey's id of a value of the multiplicity axis. -/
def multId : Common.Multiplicity → String
  | .none => "none"
  | .weak => "weak"
  | .strong => "strong"

/-- The **axes** of a variant of the family. -/
structure GatherAxes where
  direction : Direction
  dynamics : Dynamics
  faults : Faults
  initial : Initial
  multiplicity : Common.Multiplicity
  network : Network
  order : Order
  scheduler : Scheduler

/-- The goal of the family: gathering (`Survey/GatheringObliviousGraphs/Goal.lean`). -/
inductive GatherGoal where
  | gathering
  deriving DecidableEq, Repr

/-- The goal of the family, as the generator names it. -/
def gatheringGoal : GatherGoal := .gathering

/-- The **assumptions** of a variant, in the order of the survey (alphabetical): every axis,
the order only when it is round robin. -/
def axesToAssumptions (axes : GatherAxes) (_ : GatherGoal) : Assumptions :=
  [("direction", axes.direction.id), ("dynamics", axes.dynamics.id),
   ("faults", axes.faults.id), ("initial", axes.initial.id),
   ("multiplicity", multId axes.multiplicity), ("network", axes.network.id)] ++
  (match axes.order with
   | .roundRobin => [("order", "round-robin")]
   | .arbitrary => []) ++
  [("scheduler", axes.scheduler.id)]

/-! ## The ring engine -/

/-- A move, in the robot's frame. -/
inductive Move where
  | stay
  | fwd
  | bwd
  deriving DecidableEq, Repr

/-- The displacement of a move, in the robot's frame. -/
def Move.delta {n : ℕ} : Move → ZMod n
  | .stay => 0
  | .fwd => 1
  | .bwd => -1

/-- The orientation of a frame: `true` is `+1`, `false` is `-1`. -/
def sign {n : ℕ} (o : Bool) : ZMod n := if o then 1 else -1

theorem sign_not {n : ℕ} (o : Bool) : (sign (!o) : ZMod n) = - sign o := by
  cases o <;> simp [sign]

theorem sign_mul_self {n : ℕ} (o : Bool) : (sign o : ZMod n) * sign o = 1 := by
  cases o <;> simp [sign]

/-- What the view reports of a number of robots at a node. -/
def cap : Common.Multiplicity → ℕ → ℕ
  | .none, c => min c 1
  | .weak, c => min c 2
  | .strong, c => c

/-- The number of robots at node `x`. -/
def count {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The **view** of a robot at node `p` with orientation `o`: at the node `z` of its frame
(the node `p + s z` of the ring), the number of robots there, capped as the multiplicity
detection says. -/
def view (μ : Common.Multiplicity) {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) :
    ZMod n → ℕ :=
  fun z => cap μ (count c (p + sign o * z))

/-- An **instance**: a ring of `n ≥ 3` nodes, with the adversary's start for a team of every
size. -/
structure RingInstance where
  n : ℕ
  three_le : 3 ≤ n
  start : (k : ℕ) → Fin k → ZMod n

/-- A **program**: the team, and the move, a function of the size of the ring and of the
view (the same for every robot). -/
structure RingProgram where
  robots : ℕ
  move : (n : ℕ) → (ZMod n → ℕ) → Move

/-- Where robot `j` goes when it is activated with orientation `o` in the configuration `c`. -/
def dest (μ : Common.Multiplicity) (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (o : Bool) (j : Fin alg.robots) : ZMod n :=
  c j + sign o * (alg.move n (view μ c (c j) o)).delta

/-- **Round robin**: the robots are activated one at a time in a fixed cyclic order `π`. -/
def RoundRobin {k : ℕ} (σ : RoundSchedule (Fin k)) : Prop :=
  ∃ π : Equiv.Perm (Fin k), ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → σ t = {π j}

/-- The schedules a scheduler (and its order) admits. -/
def Scheduler.allows {k : ℕ} : Scheduler → Order → RoundSchedule (Fin k) → Prop
  | .fsync, _, σ => IsFSync σ
  | .ssync, _, σ => IsSSync σ
  | .sequential, .arbitrary, σ => IsSequential σ
  | .sequential, .roundRobin, σ => IsSequential σ ∧ RoundRobin σ

/-- The starts the variant admits. -/
def Initial.ok {k n : ℕ} : Initial → (Fin k → ZMod n) → Prop
  | .arbitrary, _ => True
  | .dispersed, s => Function.Injective s

/-- An **execution** of the program `alg` on the instance `w` under the axes: the positions,
the adversary's schedule and orientations, from the instance's start. -/
structure Execution (axes : GatherAxes) (w : RingInstance) (alg : RingProgram) where
  pos : ℕ → Fin alg.robots → ZMod w.n
  active : RoundSchedule (Fin alg.robots)
  orient : ℕ → Fin alg.robots → Bool
  start : pos 0 = w.start alg.robots
  step_active : ∀ t j, j ∈ active t → pos (t + 1) j = dest axes.multiplicity alg (pos t) (orient t j) j
  step_idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j
  sched : axes.scheduler.allows axes.order active

/-- The instance is one the program is meant for: its start for the team fits the variant. -/
def ringAdmits (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  axes.initial.ok (w.start alg.robots)

/-- The program **solves** the instance: the instance is admitted and every admitted
execution gathers. -/
def ringSolves (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  ringAdmits axes alg w ∧ ∀ e : Execution axes w alg, Gathers e.pos

/-! ## The time, in epochs -/

/-- Every robot is activated in the rounds `[s, e)`. -/
def Covers {k : ℕ} (σ : RoundSchedule (Fin k)) (s e : ℕ) : Prop :=
  ∀ a, ∃ t, s ≤ t ∧ t < e ∧ a ∈ σ t

/-- `m` consecutive epochs fit in the rounds `[0, T)`. -/
def EpochsFit {k : ℕ} (σ : RoundSchedule (Fin k)) (m T : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, b 0 = 0 ∧ (∀ i < m, b i < b (i + 1) ∧ Covers σ (b i) (b (i + 1))) ∧ b m ≤ T

/-- The number of complete epochs in the rounds `[0, T)`. -/
noncomputable def epochsWithin {k : ℕ} (σ : RoundSchedule (Fin k)) (T : ℕ) : ℕ :=
  sSup {m | EpochsFit σ m T}

/-- The first round from which the robots are gathered for good (`0` if there is none). -/
noncomputable def gatherRound {axes : GatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : Execution axes w alg) : ℕ :=
  sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, e.pos t j = x}

/-- The epochs an execution takes to gather. -/
noncomputable def epochTime {axes : GatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : Execution axes w alg) : ℕ :=
  epochsWithin e.active (gatherRound e)

/-- The time is a uniform bound: every admitted execution gathers within `B` epochs. -/
def ringTimeBounded (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  ∃ B, ∀ e : Execution axes w alg, Gathers e.pos ∧ epochTime e ≤ B

/-- The **time**: the least uniform bound on the epochs (`0`, the library's junk value, when
there is none; `ringTimeBounded` then fails). -/
noncomputable def ringTime (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) : ℕ :=
  sInf {B | ∀ e : Execution axes w alg, Gathers e.pos ∧ epochTime e ≤ B}

/-! ## The model -/

/-- The **assembled model** of a variant. -/
noncomputable def assemble (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := RingInstance
  Algo := RingProgram
  goal alg w := ringSolves axes alg w
  Solves alg w := ringSolves axes alg w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents alg := alg.robots
  colours _ := 0
  bits _ _ := 0
  time alg w := ringTime axes alg w
  admits alg w := ringAdmits axes alg w
  timeBounded alg w := ringTimeBounded axes alg w

theorem assemble_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes goal := rfl

/-! ## Executions exist -/

/-- The schedule that activates robot `t mod k` alone in round `t`. -/
def rrSchedule (k : ℕ) (hk : 0 < k) : RoundSchedule (Fin k) :=
  fun t => {⟨t % k, Nat.mod_lt t hk⟩}

theorem rrSchedule_fair (k : ℕ) (hk : 0 < k) : (rrSchedule k hk).Fair := by
  intro a t
  refine ⟨k * t + a.val, ?_, ?_⟩
  · have : t ≤ k * t := Nat.le_mul_of_pos_left t hk
    omega
  · simp only [rrSchedule, Set.mem_singleton_iff]
    ext
    simp [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

/-- The positions of the program under a schedule, with every orientation `+1`. -/
noncomputable def runPos (μ : Common.Multiplicity) (w : RingInstance) (alg : RingProgram)
    (σ : RoundSchedule (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod w.n
  | 0 => w.start alg.robots
  | t + 1 => fun j =>
      haveI := Classical.propDecidable (j ∈ σ t)
      if j ∈ σ t then dest μ alg (runPos μ w alg σ t) true j else runPos μ w alg σ t j

/-- The execution of a program under a given admitted schedule. -/
noncomputable def runOf (axes : GatherAxes) (w : RingInstance) (alg : RingProgram)
    (σ : RoundSchedule (Fin alg.robots)) (hσ : axes.scheduler.allows axes.order σ) :
    Execution axes w alg where
  pos := runPos axes.multiplicity w alg σ
  active := σ
  orient _ _ := true
  start := rfl
  step_active t j hj := by simp [runPos, hj]
  step_idle t j hj := by simp [runPos, hj]
  sched := hσ

/-- **Executions exist**: every scheduler of the assembler admits a schedule, so every
program has an execution from every instance (for a team of at least one robot). -/
theorem execution_exists (axes : GatherAxes) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) : Nonempty (Execution axes w alg) := by
  have hne : Nonempty (Fin alg.robots) := ⟨⟨0, hk⟩⟩
  have hrr : RoundRobin (rrSchedule alg.robots hk) :=
    ⟨Equiv.refl _, fun t j htj => by
      simp only [rrSchedule, Equiv.refl_apply]
      congr 1
      exact Fin.ext htj⟩
  have hseq : IsSequential (rrSchedule alg.robots hk) :=
    ⟨fun t => ⟨_, rfl⟩, rrSchedule_fair _ hk⟩
  have hf : IsFSync (fun _ : ℕ => (Set.univ : Set (Fin alg.robots))) := fun _ => rfl
  cases hs : axes.scheduler with
  | fsync => exact ⟨runOf axes w alg _ (by rw [hs]; exact hf)⟩
  | ssync => exact ⟨runOf axes w alg _ (by rw [hs]; exact hf.isSSync)⟩
  | sequential =>
    cases ho : axes.order with
    | arbitrary => exact ⟨runOf axes w alg _ (by rw [hs, ho]; exact hseq)⟩
    | roundRobin => exact ⟨runOf axes w alg _ (by rw [hs, ho]; exact ⟨hseq, hrr⟩)⟩

/-! ## The degenerate solver -/

/-- The program of one robot that never moves. -/
def idleOne : RingProgram where
  robots := 1
  move _ _ := .stay

/-- **The one-robot idle program solves every admitted instance** (a degenerate solver: one
robot is always gathered). -/
theorem idle_one_solves (axes : GatherAxes) (w : RingInstance)
    (hw : ringAdmits axes idleOne w) : ringSolves axes idleOne w := by
  let z : Fin idleOne.robots := ⟨0, Nat.one_pos⟩
  refine ⟨hw, fun e => ⟨0, e.pos 0 z, fun t ht j => ?_⟩⟩
  clear ht
  have hj : j = z := Fin.ext (by have := j.isLt; simp [idleOne] at this; simp [z, this])
  subst hj
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ha : z ∈ e.active t
    · rw [e.step_active t z ha, ← ih]
      simp [dest, idleOne, Move.delta]
    · rw [e.step_idle t z ha, ih]

end MobilityMatters.Assemble.ObliviousGraphGathering
