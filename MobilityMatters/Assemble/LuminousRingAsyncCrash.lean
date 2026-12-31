module

public import MobilityMatters.Assemble.LuminousRingAsync
public import MobilityMatters.Assemble.LuminousRingPhi2

@[expose] public section

/-!
# ASYNC executions with at most `f` crashes on the paper's ring model (task #42, 15 Nov 2026)

The variants `ring-async-perpetual-crash` (`φ = 1`) and `ring-async-perpetual-crash-phi2`
(`φ ≥ 2`) of `exploration-luminous` have generated models on the graph-robots assembler, with
the budget fixed at one crash.  There a robot knows `n` and sees the ring in a frame of the ring
graph.  The survey's bounds ([Ooshita2024Crash] Cor 16 and 17, p.12:14; Thm 11, p.12:12) are in
the crash budget `f` and are proved on the paper's model, where a lone robot's view is
symmetric (Lemma 12, p.12:12).  This module builds that model, **additively** (APPROVAL #42,
R1 = (a)): the ASYNC executions of [Ooshita2022Ring] (`Papers/Ooshita2022RingAsync.lean`) and of
[Nagahama2023Ring] with `φ = 2` (`Papers/Nagahama2023Ring.lean`), with at most `f` crashes.

## Crashes ([Ooshita2024Crash] §2.1, p.12:4)

"During execution of an algorithm, at most `f` robots crash.  A robot can crash between two
consecutive phases in all of the FSYNC, SSYNC, and ASYNC models.  If a robot crashes, the robot
neither changes its color nor its position after it crashes.  Even after robot `r` crashes,
other robots still observe `r` and the color of `r`, however they cannot distinguish `r` from a
correct robot with the same color as `r`."  §2.2, p.12:5: "`γ_j` is obtained from `γ_{j-1}` after
every non-crashed robot activated in instant `j − 1` executes a Look, Compute, or Move phase".
The scheduler "activates a non-empty subset of robots at every instant" and "is fair, that is,
each robot is activated infinitely often" (p.12:4).

`CrashAsyncExec np c₀ f` is the ASYNC execution of `Papers/Ooshita2022RingAsync.lean` (stages,
plans, `0`–`3` phases per instant, Looks read the configuration of the instant, the colour
changes at the end of the Compute, a robot may move on an outdated snapshot), where the plan of
a Look is `np` (`newPos` of a `φ = 1` rule table, `newPos2` of a `φ = 2` one), with:

* a set `crashed` of at most `f` robots, and the instant `crashAt i` from which robot `i`
  executes no phase (`halted`).  Since phases are atomic, it crashes between two consecutive
  phases, keeps its node and its colour (including a colour set by a Compute whose Move never
  comes), and stays in every snapshot (the configuration still holds it);
* **fairness only for the robots that never crash** (`fair`);
* at every instant some robot executes a phase, or the activated robot is one that has crashed
  (`nonempty`: the paper's non-empty activated subset may consist of crashed robots, which do
  nothing).  Without crashes this is the `nonempty` of the fault-free model.

**The goal** (Definition 1, p.12:5, read as in the FSYNC crash model
`Assemble/LuminousRingCrash.lean`): every node is visited infinitely often by a robot that has
not crashed (`ExploresPerpLiveA`).

## The models

* `assembleAsyncF f`: `φ = 1`, the algorithms are `RingAlgo` (light only, a well-defined rule
  table on the paper's views, no knowledge of `n`, a designated start on every ring), every ring
  `C_n`, `n ≥ 3`.  Corollary 17 and Theorem 11 are stated for `φ = 1`: this is their model.
* `assemblePhi2F f`: `φ = 2`, the algorithms are `RingAlgo2` (rule tables on the views of radius
  two), every ring `C_n`, `n ≥ 3`.  Corollary 16 holds for every `φ` and Theorem 11 for every
  `φ ≥ 2` on rings with `n ≥ 5`.  `φ = 2` is a special case of both, as for the fault-free
  variant (`Assemble/LuminousRingPhi2.lean`).  The range `n ≥ 5` of Theorem 11 is put in the
  statements (the class `5 ≤ size`), not in the model (APPROVAL #42).

The assumption lists are those of the two existing variants.

| statement | Lean name | status |
|---|---|---|
| ASYNC execution with at most `f` crashes | `CrashAsyncExec` | DEFINED |
| the goal: every node visited infinitely often by a robot that has not crashed | `ExploresPerpLiveA` | DEFINED |
| the models, `φ = 1` and `φ = 2` | `assembleAsyncF`, `assemblePhi2F` | DEFINED |
| a larger budget is a stronger adversary | `solvesPerpAsyncCrash_mono`, `solvesPerpPhi2Crash_mono` | PROVED |
| with `f = 0` the goal is the fault-free ASYNC goal of the existing models | `solvesPerpAsyncCrash_zero`, `solvesPerpPhi2Crash_zero` | PROVED |
-/

namespace MobilityMatters.Assemble.LuminousRingAsyncCrash

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Papers.Nagahama2023Ring (AExec newPos2 ExploresPerpA)
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingPhi2 (RingAlgo2 phi2Model SolvesPerpPhi2)

section exec

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}

/-- **An ASYNC execution with at most `f` crashes** (see the module documentation).  `np c i d`
is the node and colour that the rule gives robot `i` on the snapshot `c` (the scheduler's
choice `d` for `← ∨ →`). -/
structure CrashAsyncExec (np : Config G Col k → Fin k → ℤ → G × Col) (c₀ : Config G Col k)
    (f : ℕ) where
  /-- the configuration at every instant -/
  conf : ℕ → Config G Col k
  /-- the stage of every robot in its cycle (`0`: before the Look, `1`: after the Look, `2`:
  after the Compute) -/
  stage : ℕ → Fin k → ℕ
  /-- the plan of every robot (node and colour computed at its last Look) -/
  plan : ℕ → Fin k → G × Col
  /-- the number of phases every robot executes at the instant (scheduler) -/
  phases : ℕ → Fin k → ℕ
  /-- the scheduler's choice for `← ∨ →` at a Look -/
  dir : ℕ → Fin k → ℤ
  /-- the robots that crash -/
  crashed : Finset (Fin k)
  /-- the instant from which a crashed robot executes no phase -/
  crashAt : Fin k → ℕ
  start : conf 0 = c₀
  stage_start : ∀ i, stage 0 i = 0
  phases_le : ∀ t i, stage t i + phases t i ≤ 3
  step_plan : ∀ t i, plan (t + 1) i =
    if stage t i = 0 ∧ 1 ≤ phases t i then np (conf t) i (dir t i) else plan t i
  step_conf : ∀ t i,
    conf (t + 1) i = asyncConf (conf t) i (stage t i) (phases t i) (plan (t + 1) i)
  step_stage : ∀ t i, stage (t + 1) i = asyncStage (stage t i) (phases t i)
  dir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1
  /-- at most `f` robots crash -/
  budget : crashed.card ≤ f
  /-- a crashed robot executes no phase from its crash on -/
  halted : ∀ i ∈ crashed, ∀ t, crashAt i ≤ t → phases t i = 0
  /-- the activated subset is non-empty; it may consist of crashed robots -/
  nonempty : ∀ t, (∃ i, 1 ≤ phases t i) ∨ ∃ i ∈ crashed, crashAt i ≤ t
  /-- fairness: every robot that never crashes Looks infinitely often -/
  fair : ∀ i, i ∉ crashed → ∀ t, ∃ t' ≥ t, stage t' i = 0 ∧ 1 ≤ phases t' i

variable {np : Config G Col k → Fin k → ℤ → G × Col} {c₀ : Config G Col k} {f : ℕ}

/-- Robot `i` has not crashed at instant `t`. -/
def CrashAsyncExec.Alive (e : CrashAsyncExec np c₀ f) (t : ℕ) (i : Fin k) : Prop :=
  i ∉ e.crashed ∨ t < e.crashAt i

/-- **Perpetual exploration with crashes** ([Ooshita2025Colors] Definition 1): every node is
visited infinitely often by a robot that has not crashed.  Definition 1 of [Ooshita2024Crash] asks
only that every node be visited infinitely often by some robot; the live-robot goal is the stronger
one. -/
def ExploresPerpLiveA (e : CrashAsyncExec np c₀ f) : Prop :=
  ∀ x : G, ∀ t, ∃ t' ≥ t, ∃ i, e.Alive t' i ∧ (e.conf t' i).1 = x

/-- An execution with at most `f` crashes is one with at most `g ≥ f` crashes. -/
def CrashAsyncExec.widen {g : ℕ} (h : f ≤ g) (e : CrashAsyncExec np c₀ f) :
    CrashAsyncExec np c₀ g :=
  { e with budget := e.budget.trans h }

end exec

/-- With budget `0`, no robot crashes. -/
theorem CrashAsyncExec.crashed_eq_empty {G : Type} [CommRing G] [DecidableEq G] {Col : Type}
    {k : ℕ} {np : Config G Col k → Fin k → ℤ → G × Col} {c₀ : Config G Col k}
    (e : CrashAsyncExec np c₀ 0) : e.crashed = ∅ :=
  Finset.card_eq_zero.mp (Nat.le_zero.mp e.budget)

/-! ## `φ = 1` -/

section phi1

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}
  {A : Algo Col} {c₀ : Config G Col k}

/-- A fault-free ASYNC execution of [Ooshita2022Ring] is a crash execution with no crash. -/
def ofAsync (e : AsyncExecution A c₀) : CrashAsyncExec (newPos A) c₀ 0 where
  conf := e.conf
  stage := e.stage
  plan := e.plan
  phases := e.phases
  dir := e.dir
  crashed := ∅
  crashAt := fun _ => 0
  start := e.start
  stage_start := e.stage_start
  phases_le := e.phases_le
  step_plan := e.step_plan
  step_conf := e.step_conf
  step_stage := e.step_stage
  dir_range := e.dir_range
  budget := by simp
  halted := by intro i hi; simp at hi
  nonempty := fun t => Or.inl (e.nonempty t)
  fair := fun i _ => e.fair i

/-- A crash execution with budget `0` is a fault-free ASYNC execution of [Ooshita2022Ring]. -/
def CrashAsyncExec.toAsync (e : CrashAsyncExec (newPos A) c₀ 0) : AsyncExecution A c₀ where
  conf := e.conf
  stage := e.stage
  plan := e.plan
  phases := e.phases
  dir := e.dir
  start := e.start
  stage_start := e.stage_start
  phases_le := e.phases_le
  step_plan := e.step_plan
  step_conf := e.step_conf
  step_stage := e.step_stage
  dir_range := e.dir_range
  nonempty := fun t => (e.nonempty t).resolve_right (by
    rintro ⟨i, hi, -⟩
    simp [e.crashed_eq_empty] at hi)
  fair := fun i => e.fair i (by simp [e.crashed_eq_empty])

end phi1

/-- The algorithm explores the ring of `n` nodes perpetually under every fair ASYNC scheduler
when at most `f` robots crash (`φ = 1`). -/
def SolvesPerpAsyncCrash (f : ℕ) (alg : RingAlgo) (n : ℕ) : Prop :=
  ∀ e : CrashAsyncExec (G := ZMod n) (newPos alg.rule) (alg.start n) f, ExploresPerpLiveA e

/-- A larger budget is a stronger adversary (`φ = 1`). -/
theorem solvesPerpAsyncCrash_mono {f g : ℕ} (h : f ≤ g) {alg : RingAlgo} {n : ℕ}
    (hs : SolvesPerpAsyncCrash g alg n) : SolvesPerpAsyncCrash f alg n :=
  fun e => hs (e.widen h)

/-- **With no crash** the goal is the fault-free ASYNC goal of the existing model
`LuminousRingAsync.assemble` (`φ = 1`). -/
theorem solvesPerpAsyncCrash_zero (alg : RingAlgo) (n : ℕ) :
    SolvesPerpAsyncCrash 0 alg n ↔ LuminousRingAsync.SolvesPerpAsync alg n := by
  constructor
  · intro h e x t
    obtain ⟨t', ht', i, -, hx⟩ := h (ofAsync e) x t
    exact ⟨t', ht', i, hx⟩
  · intro h e x t
    obtain ⟨t', ht', i, hx⟩ := h e.toAsync x t
    exact ⟨t', ht', i, Or.inl (by simp [e.crashed_eq_empty]), hx⟩

/-! ## `φ = 2` -/

section phi2

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}
  {A : MobilityMatters.Papers.Nagahama2023Ring.Algo2 Col} {c₀ : Config G Col k}

/-- A fault-free ASYNC execution of [Nagahama2023Ring] (`φ = 2`) is a crash execution with no
crash. -/
def ofAExec (e : AExec A c₀) : CrashAsyncExec (newPos2 A) c₀ 0 where
  conf := e.conf
  stage := e.stage
  plan := e.plan
  phases := e.phases
  dir := e.dir
  crashed := ∅
  crashAt := fun _ => 0
  start := e.start
  stage_start := e.stage_start
  phases_le := e.phases_le
  step_plan := e.step_plan
  step_conf := e.step_conf
  step_stage := e.step_stage
  dir_range := e.dir_range
  budget := by simp
  halted := by intro i hi; simp at hi
  nonempty := fun t => Or.inl (e.nonempty t)
  fair := fun i _ => e.fair i

/-- A crash execution with budget `0` is a fault-free ASYNC execution of [Nagahama2023Ring]. -/
def CrashAsyncExec.toAExec (e : CrashAsyncExec (newPos2 A) c₀ 0) : AExec A c₀ where
  conf := e.conf
  stage := e.stage
  plan := e.plan
  phases := e.phases
  dir := e.dir
  start := e.start
  stage_start := e.stage_start
  phases_le := e.phases_le
  step_plan := e.step_plan
  step_conf := e.step_conf
  step_stage := e.step_stage
  dir_range := e.dir_range
  nonempty := fun t => (e.nonempty t).resolve_right (by
    rintro ⟨i, hi, -⟩
    simp [e.crashed_eq_empty] at hi)
  fair := fun i => e.fair i (by simp [e.crashed_eq_empty])

end phi2

/-- The algorithm explores the ring of `n` nodes perpetually under every fair ASYNC scheduler
when at most `f` robots crash (`φ = 2`). -/
def SolvesPerpPhi2Crash (f : ℕ) (alg : RingAlgo2) (n : ℕ) : Prop :=
  ∀ e : CrashAsyncExec (G := ZMod n) (newPos2 alg.rule) (alg.start n) f, ExploresPerpLiveA e

/-- A larger budget is a stronger adversary (`φ = 2`). -/
theorem solvesPerpPhi2Crash_mono {f g : ℕ} (h : f ≤ g) {alg : RingAlgo2} {n : ℕ}
    (hs : SolvesPerpPhi2Crash g alg n) : SolvesPerpPhi2Crash f alg n :=
  fun e => hs (e.widen h)

/-- **With no crash** the goal is the fault-free ASYNC goal of the existing model
`LuminousRingPhi2.assemblePerpetual` (`φ = 2`). -/
theorem solvesPerpPhi2Crash_zero (alg : RingAlgo2) (n : ℕ) :
    SolvesPerpPhi2Crash 0 alg n ↔ SolvesPerpPhi2 alg n := by
  constructor
  · intro h e x t
    obtain ⟨t', ht', i, -, hx⟩ := h (ofAExec e) x t
    exact ⟨t', ht', i, hx⟩
  · intro h e x t
    obtain ⟨t', ht', i, hx⟩ := h e.toAExec x t
    exact ⟨t', ht', i, Or.inl (by simp [e.crashed_eq_empty]), hx⟩

/-! ## The models -/

/-- The **assumptions** of `ring-async-perpetual-crash`, in the survey's (alphabetical) order. -/
def assumptionsAsyncCrash : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"),
    ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- The **assumptions** of `ring-async-perpetual-crash-phi2`, in the survey's order. -/
def assumptionsPhi2Crash : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"),
    ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"),
    ("visibility", "phi-2")]

/-- **The model of `ring-async-perpetual-crash` with at most `f` crashes** (`φ = 1`): the
paper's model with its ASYNC executions, on every ring `C_n`, `n ≥ 3`. -/
def assembleAsyncF (f : ℕ) : Model :=
  paperRingModel assumptionsAsyncCrash (fun n => 3 ≤ n) (SolvesPerpAsyncCrash f)

/-- **The model of `ring-async-perpetual-crash-phi2` with at most `f` crashes** (`φ = 2`): the
model of [Nagahama2023Ring] with its ASYNC executions, on every ring `C_n`, `n ≥ 3`. -/
def assemblePhi2F (f : ℕ) : Model :=
  phi2Model assumptionsPhi2Crash (SolvesPerpPhi2Crash f) 3

theorem assembleAsyncF_assumptions (f : ℕ) :
    (assembleAsyncF f).assumptions = assumptionsAsyncCrash := rfl

theorem assemblePhi2F_assumptions (f : ℕ) :
    (assemblePhi2F f).assumptions = assumptionsPhi2Crash := rfl

end MobilityMatters.Assemble.LuminousRingAsyncCrash
