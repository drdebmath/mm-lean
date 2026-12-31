module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam

@[expose] public section

/-!
# The asynchronous ring engine of the family `gathering-oblivious-graphs`

The round-based engine of `Assemble/ObliviousGraphGathering.lean` executes atomic
Look–Compute–Move cycles (engine finding E1 of hub task 268: its `Scheduler` is `fsync`,
`ssync` or `sequential`), so a robot never moves on a stale snapshot there.  This file
assembles the scheduler **`async`** of [Klasing2008Ring], §1 p.28–29:

> "Cycles are performed asynchronously for each robot. This means that the time between
> Look, Compute, and Move operations is finite but unbounded, and is decided by the
> adversary for each robot. The only constraint is that moves are instantaneous, and hence
> any robot performing a Look operation sees all other robots at nodes of the ring and not
> on edges [...] robots may move based on significantly outdated perceptions."

## The executions

An `AsyncExecution` keeps, besides the positions, the **pending target** of every robot
(`pending t j : Option (ZMod n)`): `none` between a Move and the next Look, `some x` between
a Look (with its Compute) and the Move to `x`, which is the robot's node or a neighbour
computed from the snapshot of the Look.  At every step the adversary selects one robot
(`sel t`) and the orientation of its frame (`orient t`):

* a robot without a pending target **looks** and computes: its target is
  `dest μ alg (pos t) (orient t) j`, from the configuration of that step (`look`);
* a robot with a pending target `x` **moves** to `x`, instantaneously (`move`); the
  configuration may have changed since its Look.

The adversary is **fair**: every robot is selected infinitely often (`fair`), hence performs
infinitely many complete cycles.  One event per step loses no CORDA execution: Looks and
instantaneous Moves at the same instant are an interleaving of them, which the adversary
can choose; in particular the synchronous adversary of [Klasing2008Ring] Theorem 3.1 (all
robots look, then all move) is an execution here.  The robots start with no pending
target, one robot per node (`Initial.ok`, [Klasing2008Ring] p.29 "there is at most one
robot in each node").  The views (`view`, global weak multiplicity detection, p.28), the
programs (`RingProgram`, `UniformRingProgram`) and the instances (`RingInstance`,
`TeamRingInstance`) are those of the round-based engine.

## The model

`assembleAsyncT` is built as `assembleT`: one rule, run by the team of the instance, told
nothing; `Solves` = the start is admitted and every asynchronous execution gathers for good
(`Gathers`).  **Time** (not analysed by [Klasing2008Ring]): the number of complete
**epochs** before the robots are gathered for good, an epoch being an interval in which
every robot performs a Look and a later event of its own (its Move), the worst case over the
executions (`asyncTime`, `asyncTimeBounded`).

## The start classes ([Klasing2008Ring] §2 p.29, p.33)

* `RingPeriodic c`: the set of occupied nodes is invariant under a rotation by `r ≠ 0`
  (p.29: the sequence of gaps is a concatenation of at least two copies of a subsequence);
* `RingEdgeEdgeSymmetric c`: the set of occupied nodes is invariant under a reflection
  `x ↦ m - x` that fixes no node (p.33: the axis goes through the middles of two antipodal
  edges).

## What is proved here

| statement | Lean name | status |
|---|---|---|
| executions exist for every program of `k ≥ 1` robots on every instance | `asyncExecution_exists` | PROVED |
| the model's assumptions are the axes' | `assembleAsyncT_assumptions` | PROVED |
| demo: the start `0, 1, 2` of the 4-ring (odd team, not periodic: in the class of [Klasing2008Ring] Theorem 6.1) is admitted | `demoWorld_admitted`, `demo_not_periodic` | PROVED |
| demo: the rule `towardRule` gathers it under every asynchronous execution | `demo_toward_solves` | PROVED |
| demo: the idle rule fails on it | `demo_idle_fails` | PROVED |
| all of it at the model level, for weak multiplicity | `async_demo` | PROVED |
| a periodic dispersed start of an odd team (`0, 2, 4` on the 6-ring) | `hex_start_ok`, `hex_periodic` | PROVED |
| an edge–edge symmetric dispersed start (`0, 1` on the 4-ring) | `demo_two_start_ok`, `demo_two_edgeEdge` | PROVED |

The demo is an instance check of the model (a solver and a failing rule are told apart),
not a survey row.
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The axes -/

/-- The **axes** of an asynchronous variant: the axes of `GatherAxes` but the scheduler
(always `async`) and the order (the asynchronous adversary has none). -/
structure AsyncGatherAxes where
  direction : Direction
  dynamics : Dynamics
  faults : Faults
  initial : Initial
  multiplicity : Common.Multiplicity
  network : Network

/-- The **assumptions** of an asynchronous variant, in the order of the survey
(alphabetical), the scheduler being `async`. -/
def asyncAxesToAssumptions (axes : AsyncGatherAxes) (_ : GatherGoal) : Assumptions :=
  [("direction", axes.direction.id), ("dynamics", axes.dynamics.id),
   ("faults", axes.faults.id), ("initial", axes.initial.id),
   ("multiplicity", multId axes.multiplicity), ("network", axes.network.id),
   ("scheduler", "async")]

/-! ## The executions -/

/-- An **asynchronous execution** of the program `alg` on the instance `w`: positions,
pending targets, the robot of every step and the orientation of its frame. -/
structure AsyncExecution (axes : AsyncGatherAxes) (w : RingInstance) (alg : RingProgram) where
  pos : ℕ → Fin alg.robots → ZMod w.n
  pending : ℕ → Fin alg.robots → Option (ZMod w.n)
  sel : ℕ → Fin alg.robots
  orient : ℕ → Bool
  start : pos 0 = w.start alg.robots
  pending_start : ∀ j, pending 0 j = none
  look : ∀ t, pending t (sel t) = none →
    pos (t + 1) = pos t ∧
      pending (t + 1) = Function.update (pending t) (sel t)
        (some (dest axes.multiplicity alg (pos t) (orient t) (sel t)))
  move : ∀ t x, pending t (sel t) = some x →
    pos (t + 1) = Function.update (pos t) (sel t) x ∧
      pending (t + 1) = Function.update (pending t) (sel t) none
  fair : ∀ j t, ∃ t', t ≤ t' ∧ sel t' = j

/-- **The robots not selected keep their node and their pending target.** -/
theorem AsyncExecution.other {axes : AsyncGatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : AsyncExecution axes w alg) {t : ℕ} {j : Fin alg.robots} (h : j ≠ e.sel t) :
    e.pos (t + 1) j = e.pos t j ∧ e.pending (t + 1) j = e.pending t j := by
  cases hp : e.pending t (e.sel t) with
  | none =>
    obtain ⟨h1, h2⟩ := e.look t hp
    exact ⟨by rw [h1], by rw [h2, Function.update_of_ne h]⟩
  | some x =>
    obtain ⟨h1, h2⟩ := e.move t x hp
    exact ⟨by rw [h1, Function.update_of_ne h], by rw [h2, Function.update_of_ne h]⟩

/-- The instance is one the program is meant for: its start for the team fits the variant. -/
def asyncAdmits (axes : AsyncGatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  axes.initial.ok (w.start alg.robots)

/-- The program **solves** the instance: the instance is admitted and every asynchronous
execution gathers. -/
def asyncSolves (axes : AsyncGatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  asyncAdmits axes alg w ∧ ∀ e : AsyncExecution axes w alg, Gathers e.pos

/-! ## The time, in epochs -/

/-- In the steps `[s, u)` every robot looks and later has an event of its own (its move). -/
def AsyncExecution.CycleIn {axes : AsyncGatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : AsyncExecution axes w alg) (s u : ℕ) : Prop :=
  ∀ j, ∃ a b, s ≤ a ∧ a < b ∧ b < u ∧ e.sel a = j ∧ e.pending a j = none ∧ e.sel b = j

/-- `m` consecutive epochs fit in the steps `[0, T)`. -/
def AsyncExecution.CycleEpochsFit {axes : AsyncGatherAxes} {w : RingInstance}
    {alg : RingProgram} (e : AsyncExecution axes w alg) (m T : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, b 0 = 0 ∧ (∀ i < m, b i < b (i + 1) ∧ e.CycleIn (b i) (b (i + 1))) ∧ b m ≤ T

/-- The first step from which the robots are gathered for good (`0` if there is none). -/
noncomputable def AsyncExecution.gatherStep {axes : AsyncGatherAxes} {w : RingInstance}
    {alg : RingProgram} (e : AsyncExecution axes w alg) : ℕ :=
  sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, e.pos t j = x}

/-- The epochs an execution takes to gather. -/
noncomputable def AsyncExecution.epochTime {axes : AsyncGatherAxes} {w : RingInstance}
    {alg : RingProgram} (e : AsyncExecution axes w alg) : ℕ :=
  sSup {m | e.CycleEpochsFit m e.gatherStep}

/-- The time is a uniform bound: every execution gathers within `B` epochs. -/
def asyncTimeBounded (axes : AsyncGatherAxes) (alg : RingProgram) (w : RingInstance) : Prop :=
  ∃ B, ∀ e : AsyncExecution axes w alg, Gathers e.pos ∧ e.epochTime ≤ B

/-- The **time**: the least uniform bound on the epochs (`0`, the library's junk value, when
there is none; `asyncTimeBounded` then fails). -/
noncomputable def asyncTime (axes : AsyncGatherAxes) (alg : RingProgram) (w : RingInstance) :
    ℕ :=
  sInf {B | ∀ e : AsyncExecution axes w alg, Gathers e.pos ∧ e.epochTime ≤ B}

/-! ## The model -/

/-- **The per-team model**: a program is admitted on the instances of its own team. -/
noncomputable def assembleAsyncK (axes : AsyncGatherAxes) (goal : GatherGoal) : Model where
  assumptions := asyncAxesToAssumptions axes goal
  World := TeamRingInstance
  Algo := RingProgram
  goal alg w := w.k = alg.robots ∧ asyncSolves axes alg w.ring
  Solves alg w := w.k = alg.robots ∧ asyncSolves axes alg w.ring
  team w := w.k
  size w := w.ring.n
  edges w := w.ring.n
  degree _ := 2
  agents alg := alg.robots
  colours _ := 0
  bits _ _ := 0
  time alg w := asyncTime axes alg w.ring
  admits alg w := w.k = alg.robots ∧ asyncAdmits axes alg w.ring
  timeBounded alg w := asyncTimeBounded axes alg w.ring

/-- **The model of an asynchronous variant, with the team in the instance**: one rule, run by
the team of the instance, told nothing. -/
noncomputable def assembleAsyncT (axes : AsyncGatherAxes) (goal : GatherGoal) : Model :=
  (assembleAsyncK axes goal).teamFromInstance UniformRingProgram (Knowledge.nothing _)
    (fun u _ k => u.run k)

@[simp] theorem assembleAsyncT_assumptions (axes : AsyncGatherAxes) (goal : GatherGoal) :
    (assembleAsyncT axes goal).assumptions = asyncAxesToAssumptions axes goal := rfl

/-- **The shape fact**: the team of the run is the team of the instance. -/
theorem assembleAsyncT_teamAt (axes : AsyncGatherAxes) (goal : GatherGoal)
    (u : (assembleAsyncT axes goal).Algo) (w : (assembleAsyncT axes goal).World) :
    (assembleAsyncT axes goal).teamAt u w = (assembleAsyncT axes goal).team w := rfl

/-- **Admission does not depend on the rule**: the start of the team fits the variant. -/
theorem assembleAsyncT_admits (axes : AsyncGatherAxes) (goal : GatherGoal)
    (u : UniformRingProgram) (w : TeamRingInstance) :
    (assembleAsyncT axes goal).admits u w ↔ axes.initial.ok w.start :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The rule meets the goal on `w`**: its run by the team of `w` gathers from `w`'s start
under every asynchronous execution. -/
theorem assembleAsyncT_solves (axes : AsyncGatherAxes) (goal : GatherGoal)
    (u : UniformRingProgram) (w : TeamRingInstance) :
    (assembleAsyncT axes goal).Solves u w ↔ asyncSolves axes (u.run w.k) w.ring :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-! ## The start classes -/

/-- Node `x` is occupied in the configuration `c`. -/
def RingOccupied {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) : Prop := ∃ j, c j = x

/-- **Periodic** ([Klasing2008Ring] p.29): the occupied nodes are invariant under a
non-trivial rotation. -/
def RingPeriodic {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ r : ZMod n, r ≠ 0 ∧ ∀ x, RingOccupied c x ↔ RingOccupied c (x + r)

/-- **Edge–edge symmetric** ([Klasing2008Ring] p.33): the occupied nodes are invariant under
a reflection `x ↦ m - x` of the ring that fixes no node. -/
def RingEdgeEdgeSymmetric {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ m : ZMod n, (∀ x : ZMod n, x + x ≠ m) ∧ ∀ x, RingOccupied c x ↔ RingOccupied c (m - x)

/-! ## Executions exist -/

/-- One step of the fixed-order adversary: robot `j` looks (orientation `+1`) or moves. -/
def asyncNext (μ : Common.Multiplicity) (alg : RingProgram) {n : ℕ} (j : Fin alg.robots)
    (s : (Fin alg.robots → ZMod n) × (Fin alg.robots → Option (ZMod n))) :
    (Fin alg.robots → ZMod n) × (Fin alg.robots → Option (ZMod n)) :=
  match s.2 j with
  | none => (s.1, Function.update s.2 j (some (dest μ alg s.1 true j)))
  | some x => (Function.update s.1 j x, Function.update s.2 j none)

theorem asyncNext_none (μ : Common.Multiplicity) (alg : RingProgram) {n : ℕ}
    (j : Fin alg.robots) (s : (Fin alg.robots → ZMod n) × (Fin alg.robots → Option (ZMod n)))
    (h : s.2 j = none) :
    asyncNext μ alg j s = (s.1, Function.update s.2 j (some (dest μ alg s.1 true j))) := by
  unfold asyncNext
  rw [h]

theorem asyncNext_some (μ : Common.Multiplicity) (alg : RingProgram) {n : ℕ}
    (j : Fin alg.robots) (s : (Fin alg.robots → ZMod n) × (Fin alg.robots → Option (ZMod n)))
    (x : ZMod n) (h : s.2 j = some x) :
    asyncNext μ alg j s = (Function.update s.1 j x, Function.update s.2 j none) := by
  unfold asyncNext
  rw [h]

/-- The robot of step `t` in the fixed cyclic order. -/
def rrSel (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt t hk⟩

/-- The state of the fixed-order adversary. -/
def asyncRunState (μ : Common.Multiplicity) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) :
    ℕ → (Fin alg.robots → ZMod w.n) × (Fin alg.robots → Option (ZMod w.n))
  | 0 => (w.start alg.robots, fun _ => none)
  | t + 1 => asyncNext μ alg (rrSel alg.robots hk t) (asyncRunState μ w alg hk t)

/-- The execution of the fixed-order adversary. -/
def asyncRunOf (axes : AsyncGatherAxes) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) : AsyncExecution axes w alg where
  pos t := (asyncRunState axes.multiplicity w alg hk t).1
  pending t := (asyncRunState axes.multiplicity w alg hk t).2
  sel := rrSel alg.robots hk
  orient _ := true
  start := rfl
  pending_start _ := rfl
  look t h := by
    rw [show asyncRunState axes.multiplicity w alg hk (t + 1) =
      asyncNext axes.multiplicity alg (rrSel alg.robots hk t)
        (asyncRunState axes.multiplicity w alg hk t) from rfl,
      asyncNext_none _ _ _ _ h]
    exact ⟨rfl, rfl⟩
  move t x h := by
    rw [show asyncRunState axes.multiplicity w alg hk (t + 1) =
      asyncNext axes.multiplicity alg (rrSel alg.robots hk t)
        (asyncRunState axes.multiplicity w alg hk t) from rfl,
      asyncNext_some _ _ _ _ x h]
    exact ⟨rfl, rfl⟩
  fair j t := by
    refine ⟨alg.robots * t + j.val, ?_, ?_⟩
    · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk
      omega
    · ext
      simp [rrSel, Nat.mod_eq_of_lt j.isLt]

/-- **Executions exist**: every program of at least one robot has an asynchronous execution
from every instance, so `asyncSolves` is not vacuous. -/
theorem asyncExecution_exists (axes : AsyncGatherAxes) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) : Nonempty (AsyncExecution axes w alg) :=
  ⟨asyncRunOf axes w alg hk⟩

/-! ## A solver and a failing rule on one instance -/

/-- The ring of four nodes, the robots of a team of `k` on the nodes `0, 1, …`. -/
def demoRing : RingInstance where
  n := 4
  three_le := by norm_num
  start _ j := ((j.val : ℕ) : ZMod 4)

/-- Three robots on the nodes `0, 1, 2` of the 4-ring. -/
def demoWorld : TeamRingInstance := ⟨demoRing, 3, by norm_num⟩

/-- **Toward the occupied neighbour**: stay on a multiplicity; otherwise step to the single
occupied neighbour, if exactly one neighbour is occupied; otherwise stay. -/
def towardRule : UniformRingProgram where
  move _ v :=
    if 2 ≤ v 0 then .stay
    else if 1 ≤ v 1 ∧ v (-1) = 0 then .fwd
    else if 1 ≤ v (-1) ∧ v 1 = 0 then .bwd
    else .stay

/-- The rule that never moves. -/
def idleRule : UniformRingProgram where
  move _ _ := .stay

/-- The configurations the demo run visits: the outer robots at their start or on node `1`,
the middle robot on node `1`. -/
def DemoGood (c : Fin 3 → ZMod 4) : Prop :=
  (c 0 = 0 ∨ c 0 = 1) ∧ c 1 = 1 ∧ (c 2 = 2 ∨ c 2 = 1)

theorem demoGood_start : DemoGood (demoRing.start 3) := by
  refine ⟨Or.inl ?_, ?_, Or.inl ?_⟩ <;> rfl

theorem demoGood_update (c : Fin 3 → ZMod 4) (hc : DemoGood c) (s : Fin 3) :
    DemoGood (Function.update c s 1) := by
  obtain ⟨ha, hb, hc2⟩ := hc
  fin_cases s <;> refine ⟨?_, ?_, ?_⟩ <;> simp [ha, hb, hc2]

/-- **In every configuration of the demo run, every robot computes the target node `1`**,
whatever the orientation. -/
theorem demo_dest (c : Fin 3 → ZMod 4) (hc : DemoGood c) (o : Bool) (j : Fin 3) :
    dest .weak (towardRule.run 3) c o j = 1 := by
  obtain ⟨ha, hb, hc2⟩ := hc
  have hc' : c = ![c 0, c 1, c 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hc', hb]
  rcases ha with ha | ha <;> rcases hc2 with h2 | h2 <;> rw [ha, h2] <;> cases o <;>
    fin_cases j <;> decide

theorem demo_start_ok (i : Initial) : i.ok (demoRing.start 3) := by
  cases i
  · trivial
  · show Function.Injective (fun j : Fin 3 => ((j.val : ℕ) : ZMod 4))
    decide

/-- The demo start is not periodic (and the team is odd, `k = 3`): it is in the class of
[Klasing2008Ring] Theorem 6.1. -/
theorem demo_not_periodic : ¬ RingPeriodic (demoRing.start 3) := by
  show ¬ ∃ r : ZMod 4, r ≠ 0 ∧ ∀ x : ZMod 4,
    (∃ j : Fin 3, ((j.val : ℕ) : ZMod 4) = x) ↔ ∃ j : Fin 3, ((j.val : ℕ) : ZMod 4) = x + r
  decide

/-- **`towardRule` gathers the demo instance under every asynchronous execution** (weak
multiplicity detection). -/
theorem demo_toward_solves (axes : AsyncGatherAxes) (hμ : axes.multiplicity = .weak) :
    asyncSolves axes (towardRule.run 3) demoRing := by
  refine ⟨demo_start_ok axes.initial, fun e => ?_⟩
  have inv : ∀ t, DemoGood (e.pos t) ∧ ∀ j, e.pending t j = none ∨ e.pending t j = some 1 := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, fun j => Or.inl (e.pending_start j)⟩
      rw [e.start]
      exact demoGood_start
    | succ t ih =>
      obtain ⟨hg, hp⟩ := ih
      cases hs : e.pending t (e.sel t) with
      | none =>
        obtain ⟨h1, h2⟩ := e.look t hs
        rw [h1, h2]
        refine ⟨hg, fun j => ?_⟩
        by_cases hj : j = e.sel t
        · subst hj
          rw [Function.update_self, hμ]
          exact Or.inr (congrArg some (demo_dest _ hg _ _))
        · rw [Function.update_of_ne hj]
          exact hp j
      | some x =>
        have hx : x = 1 := by
          have := hp (e.sel t)
          rw [hs] at this
          rcases this with h | h
          · cases h
          · exact Option.some.inj h
        subst hx
        obtain ⟨h1, h2⟩ := e.move t 1 hs
        rw [h1, h2]
        refine ⟨demoGood_update _ hg _, fun j => ?_⟩
        by_cases hj : j = e.sel t
        · subst hj
          rw [Function.update_self]
          exact Or.inl rfl
        · rw [Function.update_of_ne hj]
          exact hp j
  have step : ∀ t (j : Fin (towardRule.run 3).robots),
      (e.pos t j = 1 → e.pos (t + 1) j = 1) ∧
      (e.sel t = j → e.pos (t + 1) j = 1 ∨ e.pending (t + 1) j = some 1) ∧
      (e.sel t = j → e.pending t j = some 1 → e.pos (t + 1) j = 1) ∧
      (e.pending t j = some 1 → e.pos (t + 1) j = 1 ∨ e.pending (t + 1) j = some 1) := by
    intro t j
    by_cases hj : j = e.sel t
    · subst hj
      cases hs : e.pending t (e.sel t) with
      | none =>
        obtain ⟨h1, h2⟩ := e.look t hs
        refine ⟨fun h => (congrFun h1 _).trans h, fun _ => Or.inr ?_,
          (fun _ h => by cases h), (fun h => by cases h)⟩
        rw [h2, Function.update_self, hμ]
        exact congrArg some (demo_dest _ (inv t).1 _ _)
      | some x =>
        have hx : x = 1 := by
          have := (inv t).2 (e.sel t)
          rw [hs] at this
          rcases this with h | h
          · cases h
          · exact Option.some.inj h
        subst hx
        obtain ⟨h1, -⟩ := e.move t 1 hs
        have hp : e.pos (t + 1) (e.sel t) = 1 := by rw [h1, Function.update_self]
        exact ⟨fun _ => hp, fun _ => Or.inl hp, fun _ _ => hp, fun _ => Or.inl hp⟩
    · obtain ⟨h1, h2⟩ := e.other hj
      refine ⟨fun h => h1.trans h, fun h => absurd h.symm hj, fun h => absurd h.symm hj,
        fun h => Or.inr (h2.trans h)⟩
  have reach : ∀ j, ∃ T, ∀ t, T ≤ t → e.pos t j = 1 := by
    intro j
    obtain ⟨t1, -, hs1⟩ := e.fair j 0
    have hP : ∀ t, t1 + 1 ≤ t → e.pos t j = 1 ∨ e.pending t j = some 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact (step t1 j).2.1 hs1
      | succ t _ ih =>
        rcases ih with h | h
        · exact Or.inl ((step t j).1 h)
        · exact (step t j).2.2.2 h
    obtain ⟨t2, ht2, hs2⟩ := e.fair j (t1 + 1)
    have hQ : e.pos (t2 + 1) j = 1 := by
      rcases hP t2 ht2 with h | h
      · exact (step t2 j).1 h
      · exact (step t2 j).2.2.1 hs2 h
    refine ⟨t2 + 1, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact hQ
    | succ t _ ih => exact (step t j).1 ih
  choose T hT using reach
  refine ⟨∑ j, T j, 1, fun t ht j => hT j t (le_trans ?_ ht)⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem idle_dest (μ : Common.Multiplicity) (k : ℕ) {n : ℕ} (c : Fin k → ZMod n) (o : Bool)
    (j : Fin k) : dest μ (idleRule.run k) c o j = c j := by
  simp [dest, idleRule, UniformRingProgram.run, Move.delta]

/-- **The idle rule fails on the demo instance**: the robots never move. -/
theorem demo_idle_fails (axes : AsyncGatherAxes) :
    ¬ asyncSolves axes (idleRule.run 3) demoRing := by
  rintro ⟨-, h⟩
  obtain ⟨e⟩ := asyncExecution_exists axes demoRing (idleRule.run 3) (by decide)
  have inv : ∀ t, e.pos t = demoRing.start 3 ∧
      ∀ j, e.pending t j = none ∨ e.pending t j = some (e.pos t j) := by
    intro t
    induction t with
    | zero => exact ⟨e.start, fun j => Or.inl (e.pending_start j)⟩
    | succ t ih =>
      obtain ⟨hg, hp⟩ := ih
      cases hs : e.pending t (e.sel t) with
      | none =>
        obtain ⟨h1, h2⟩ := e.look t hs
        rw [h1, h2]
        refine ⟨hg, fun j => ?_⟩
        by_cases hj : j = e.sel t
        · subst hj
          rw [Function.update_self]
          exact Or.inr (congrArg some (idle_dest _ _ _ _ _))
        · rw [Function.update_of_ne hj]
          exact hp j
      | some x =>
        have hx : x = e.pos t (e.sel t) := by
          have := hp (e.sel t)
          rw [hs] at this
          rcases this with h | h
          · cases h
          · exact Option.some.inj h
        obtain ⟨h1, h2⟩ := e.move t x hs
        have hpos : e.pos (t + 1) = e.pos t := by
          rw [h1, hx, Function.update_eq_self]
        rw [hpos, h2]
        refine ⟨hg, fun j => ?_⟩
        by_cases hj : j = e.sel t
        · subst hj
          rw [Function.update_self]
          exact Or.inl rfl
        · rw [Function.update_of_ne hj]
          exact hp j
  obtain ⟨T, x, hT⟩ := h e
  have h0 := hT T le_rfl ⟨0, by decide⟩
  have h1 := hT T le_rfl ⟨1, by decide⟩
  rw [(inv T).1] at h0 h1
  have h01 := h0.trans h1.symm
  revert h01
  decide

/-- **The model tells a solver from a failing rule** (weak multiplicity detection): on the
start `0, 1, 2` of the 4-ring (odd team, not periodic), `towardRule` is admitted and solves,
the idle rule is admitted and fails. -/
theorem async_demo (axes : AsyncGatherAxes) (goal : GatherGoal)
    (hμ : axes.multiplicity = .weak) :
    (assembleAsyncT axes goal).admits towardRule demoWorld ∧
      (assembleAsyncT axes goal).Solves towardRule demoWorld ∧
      (assembleAsyncT axes goal).admits idleRule demoWorld ∧
      ¬ (assembleAsyncT axes goal).Solves idleRule demoWorld :=
  ⟨(assembleAsyncT_admits axes goal _ _).2 (demo_start_ok _),
    (assembleAsyncT_solves axes goal _ _).2 (demo_toward_solves axes hμ),
    (assembleAsyncT_admits axes goal _ _).2 (demo_start_ok _),
    fun h => demo_idle_fails axes ((assembleAsyncT_solves axes goal _ _).1 h)⟩

/-! ## The start classes are inhabited -/

/-- The ring of six nodes, the robots of a team of `k` on the nodes `0, 2, 4, …`. -/
def hexRing : RingInstance where
  n := 6
  three_le := by norm_num
  start _ j := ((2 * j.val : ℕ) : ZMod 6)

/-- Three robots on the nodes `0, 2, 4` of the 6-ring: dispersed. -/
theorem hex_start_ok (i : Initial) : i.ok (hexRing.start 3) := by
  cases i
  · trivial
  · show Function.Injective (fun j : Fin 3 => ((2 * j.val : ℕ) : ZMod 6))
    decide

/-- **A periodic start of an odd team** ([Klasing2008Ring] Fig. 2 kind): `0, 2, 4` on the
6-ring is invariant under the rotation by `2`. -/
theorem hex_periodic : RingPeriodic (hexRing.start 3) := by
  show ∃ r : ZMod 6, r ≠ 0 ∧ ∀ x : ZMod 6,
    (∃ j : Fin 3, ((2 * j.val : ℕ) : ZMod 6) = x) ↔ ∃ j : Fin 3, ((2 * j.val : ℕ) : ZMod 6) = x + r
  decide

/-- Two robots on the nodes `0, 1` of the 4-ring: dispersed. -/
theorem demo_two_start_ok (i : Initial) : i.ok (demoRing.start 2) := by
  cases i
  · trivial
  · show Function.Injective (fun j : Fin 2 => ((j.val : ℕ) : ZMod 4))
    decide

/-- **An edge–edge symmetric start** ([Klasing2008Ring] p.33, `n`, `k` even): `0, 1` on the
4-ring is invariant under `x ↦ 1 - x`, which fixes no node. -/
theorem demo_two_edgeEdge : RingEdgeEdgeSymmetric (demoRing.start 2) := by
  show ∃ m : ZMod 4, (∀ x : ZMod 4, x + x ≠ m) ∧ ∀ x : ZMod 4,
    (∃ j : Fin 2, ((j.val : ℕ) : ZMod 4) = x) ↔ ∃ j : Fin 2, ((j.val : ℕ) : ZMod 4) = m - x
  decide

end MobilityMatters.Assemble.ObliviousGraphGathering
