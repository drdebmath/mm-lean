module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# Dormant agents, woken by the adversary or by the first visitor (hub task #107, D1)

NOT GENERATED. An **additive** arm of the graph-agent assembler (Step 1 contract #107, approved by
the coordinator ruling of 9 Dec 2026 07:3x): no existing definition changes. It gives the
synchronous **dormant** reading of the wake-up:

* [Dieudonne2014Mischief] p.1:3: "Agents start from different nodes of the graph … The adversary
  wakes up some of the agents at possibly different times. A dormant agent is woken up by the
  first agent that visits its starting node. Every agent starts executing the algorithm in the
  round of its wake-up." p.1:3-4: "The adversary wakes up at least one good agent"; the time is
  "the number of rounds between the wake-up of the first good agent and the stop of all good
  agents".
* [Bouchard2016Byzantine] p.2: agents are "initially placed by an adversary at arbitrary but
  distinct nodes"; "A dormant agent may be woken up only in two different ways: either by the
  adversary that wakes some of the agents at possibly different rounds, or as soon as another
  agent enters the starting node of the dormant agent"; p.3: "the adversary wakes up at least one
  good agent".

**The wake run** replaces the timing reading `X.timing.predicate e.sched` of the old readings:

* (a) `IsWakeSchedule`: an awake agent is active in every later round; equivalently a wake-up
  round in `ℕ∞` per agent (`isWakeSchedule_iff`; an agent may never be woken);
* (b) `WokenByVisit`: an agent that shares its node with another agent in a round is active in that
  round. **The reading chosen** (coordinator's condition of 9 Dec 2026): co-location, not
  "arrival". Both papers place the agents at distinct nodes (quoted above), and the byzantine
  variants admit only dispersed starts (`Initial.Dispersed`, see `FaultBudgetWakeModels`,
  `weak_start_injective`, `strong_start_injective`), so no two agents share a node in round `0`
  (`not_colocated_zero`) and (b) forces no wake-up in round `0`. A dormant agent that follows the
  program does not move (`RelaxedExecution.inactive_unchanged`), so it is on its starting node, and
  any agent on that node visited it ("another agent enters"); every visitor counts, Byzantine
  agents included ("the first agent", "another agent"). The round of the visit is the round of
  the wake-up ("starts executing … in the round of its wake-up"). Forcing a Byzantine agent into
  the schedule constrains nothing: it does not follow the program.
* (c) `GoodWoken`: some good agent is woken; `firstGoodWake` is the first such round.

The readings `Parts.readingsW` mirror `Parts.readings` (task, registers, memory, time) with the
wake run in place of the timing, and the time counted from `firstGoodWake` (`TimeBoundW`); the
admissible programs, the well-formed instances, the team, the colours and the assumptions are
unchanged. `composeUW` / `composeTW` mirror `composeU` / `composeT`. Scope: the synchronous
dormant reading; it does not read `X.timing`, and the live (`bhTask`) branch is not supported. The
register bound is uniform over all wake runs (ruling of 9 Dec 2026, Q1). Views, faults
(`execOk`, walking Byzantine agents, tasks #355/#1411) and communication (#100) are unchanged. This
differs from `DelayCreatedAtStart` (#1851, [Dessmark2006Deterministic]: agents created at startup),
whose sources have no visit wake-up. Reusable by any graph-agent `Parts` (#1365).

| contract item | Lean name | status |
|---|---|---|
| (a) wake schedule, `ℕ∞` wake-up | `IsWakeSchedule`, `isWakeSchedule_iff` | PROVED |
| (b) woken by the first visitor | `WokenByVisitOn`, `WokenByVisit`, `not_colocated_zero` | PROVED (definition; round-0 check) |
| (c) a good agent is woken; first good wake | `GoodWoken`, `firstGoodWake` | definition |
| (d) readings and models | `Parts.readingsW`, `composeUW`, `composeTW`, `composeTW_assumptions` | definition; assumptions PROVED |
| F1 FSync runs are wake runs, delay 0 | `wakeRun_of_FSync` | PROVED |
| F2 new task → old task, same `admits` | `graphTask_of_graphTaskW`, `usedRegs_subset_usedRegsW`, `composeUW_solves_imp`, `composeUW_admits_iff` | PROVED (timing reads `IsFSync`, goal not live) |
| F3 claims new → old, impossibilities old → new | `claimTOn_composeU_of_composeUW`, `questionOnT_composeUW_of_composeU`, `claimTOn_bound_of_W`, `questionOnT_bound_W_of_old` | PROVED (bounds `.finite`) |
| F4 strictness | `wake_not_FSync`, `wake_trajectory_never_woken` | PROVED (trajectory witness); the engine witness (a program solving the old task and not the new) is NOT FORMALISED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents

noncomputable section

/-! ## (a) Wake schedules -/

/-- **A wake schedule** (contract #107, (a)): an awake agent is active in every later round
(synchronous rounds; an agent may never wake). -/
def IsWakeSchedule {ι : Type*} (σ : RoundSchedule ι) : Prop :=
  ∀ t i, i ∈ σ t → i ∈ σ (t + 1)

/-- An awake agent stays awake. -/
theorem IsWakeSchedule.mono {ι : Type*} {σ : RoundSchedule ι} (h : IsWakeSchedule σ) {i : ι}
    {s t : ℕ} (hst : s ≤ t) (hs : i ∈ σ s) : i ∈ σ t := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact h _ _ ih

/-- **A wake schedule is given by a wake-up round in `ℕ∞` per agent** (`⊤`: never woken). -/
theorem isWakeSchedule_iff {ι : Type*} (σ : RoundSchedule ι) :
    IsWakeSchedule σ ↔ ∃ wake : ι → ℕ∞, ∀ t i, i ∈ σ t ↔ wake i ≤ t := by
  classical
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ t, i ∈ σ t then ((Nat.find hi : ℕ) : ℕ∞) else ⊤, fun t i => ?_⟩
    by_cases hi : ∃ t, i ∈ σ t
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hi), Nat.cast_le]
      exact ⟨fun ht => Nat.find_min' hi ht, fun ht => h.mono ht (Nat.find_spec hi)⟩
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hi)]
      exact ⟨fun ht => (hi ⟨t, ht⟩).elim, fun ht => absurd ht (by simp)⟩
  · rintro ⟨wake, hw⟩ t i hi
    exact (hw (t + 1) i).2 (((hw t i).1 hi).trans (by exact_mod_cast Nat.le_succ t))

/-- **Every fully synchronous schedule is a wake schedule.** -/
theorem isWakeSchedule_of_FSync {ι : Type*} {σ : RoundSchedule ι} (h : IsFSync σ) :
    IsWakeSchedule σ := by
  intro t i _
  rw [h (t + 1)]
  exact Set.mem_univ i

/-! ## (b) Woken by the first visitor -/

/-- **Woken by a visit**, on a trajectory (contract #107, (b)): an agent that shares its node with
another agent in a round is active in that round. -/
def WokenByVisitOn {ι V : Type*} (pos : ℕ → ι → V) (σ : RoundSchedule ι) : Prop :=
  ∀ t i j, i ≠ j → pos t j = pos t i → i ∈ σ t

variable {p : GraphAgentProgram} {w : GraphAgentInstance}

/-- **Woken by a visit**, on a run of the engine. -/
def WokenByVisit (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  WokenByVisitOn (agentPosition e) e.sched

/-! ## (c) The first good wake-up -/

/-- **A good agent is woken** by the adversary at some round (contract #107, (c)). -/
def GoodWoken (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  ∃ t, ∃ i ∈ goodTeamOf (p := p) (w := w), i ∈ e.sched t

/-- **The round of the first good wake-up** (`0` if there is none): the papers' time is counted
from it. -/
def firstGoodWake (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : ℕ := by
  classical
  exact if h : GoodWoken e then Nat.find h else 0

/-- **A wake run** (contract #107, (d)): the schedule is a wake schedule, every visited agent is
woken, and a good agent is woken. -/
def WakeRun (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  IsWakeSchedule e.sched ∧ WokenByVisit e ∧ GoodWoken e

/-- **F1: every fully synchronous run of an instance with a good agent is a wake run**, and its
first good wake-up is round `0`. -/
theorem wakeRun_of_FSync (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hs : IsFSync e.sched) (hg : 1 ≤ w.goodCount) : WakeRun e ∧ firstGoodWake e = 0 := by
  classical
  have mem : ∀ t i, i ∈ e.sched t := fun t i => by rw [hs t]; exact Set.mem_univ i
  have h0 : 0 < p.agents := p.hagents
  have hgood : (⟨0, h0⟩ : Fin p.agents) ∈ goodTeamOf (p := p) (w := w) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, show 0 < w.goodCount by omega⟩
  have hgw : GoodWoken e := ⟨0, ⟨0, h0⟩, hgood, mem 0 _⟩
  refine ⟨⟨isWakeSchedule_of_FSync hs, fun t i _ _ _ => mem t i, hgw⟩, ?_⟩
  unfold firstGoodWake
  rw [dite_eq_left_of_eq_true (eq_true hgw)]
  exact (Nat.find_eq_zero hgw).2 ⟨⟨0, h0⟩, hgood, mem 0 _⟩

/-- **Dispersed starts: no two agents share a node in round `0`** (the coordinator's condition of
9 Dec 2026 on (b)). So `WokenByVisit` forces no wake-up in round `0` when the starts are
distinct. -/
theorem not_colocated_zero (X : Parts) (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (h0 : e.conf 0 = X.initialConf w p h) (hd : Function.Injective w.start) {i j : Fin p.agents}
    (hij : i ≠ j) : agentPosition e 0 j ≠ agentPosition e 0 i := by
  intro heq
  have hs : w.start (Fin.cast h j) = w.start (Fin.cast h i) := by
    simpa [agentPosition, h0, Parts.initialConf] using heq
  have h2 := congrArg Fin.val (hd hs)
  simp only [Fin.val_cast] at h2
  exact hij (Fin.ext h2.symm)

/-! ## (d) The readings over wake runs -/

variable (X : Parts) (axes : GraphAgentAxes)

/-- The registers the agents hold over the wake runs (the mirror of `Parts.usedRegs`). -/
def Parts.usedRegsW (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      WakeRun e ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded uniformly over all wake runs (ruling of 9 Dec 2026, Q1). -/
def Parts.RegBoundedOnW (w : GraphAgentInstance) (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.usedRegsW axes w p)

/-- **The task over wake runs** (the mirror of `Parts.graphTask`). -/
def Parts.graphTaskW (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOnW axes w a.program) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      WakeRun e →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        read e

/-- **A uniform time bound over wake runs, counted from the first good wake-up** (the papers'
time; the mirror of `Parts.TimeBound`). -/
def Parts.TimeBoundW (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    WakeRun e →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ firstGoodWake e + t, X.holdsAt e r

/-- The memory contents over wake runs (the mirror of `Parts.usedMemory`). -/
def Parts.usedMemoryW (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      WakeRun e ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits over wake runs. -/
def Parts.registerBitsW (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.usedRegsW axes w p)

/-- The memory in bits over wake runs (the mirror of `Parts.instanceBits`). -/
def Parts.instanceBitsW (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryW axes w p).card + X.registerBitsW axes w p

/-- **The readings over wake runs** (the synchronous dormant reading; it does not read
`X.timing`, and has no live/`bhTask` branch). -/
def Parts.readingsW : Readings where
  admissible p := X.communication.isNone → p.Silent
  instanceOk w := X.instanceOk axes w
  task a w := X.graphTaskW axes a w (fun e => X.read a w e)
  bits w p := X.instanceBitsW axes w p
  time a w := leastTime (X.TimeBoundW axes a w)
  timeBounded a w := ∃ h : a.program.agents = w.team, ∃ t, X.TimeBoundW axes a w h t

/-- **The composed model over wake runs, the team in the instance** (the mirror of `composeU`). -/
def composeUW (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  modelOfU axes goal (X.readingsW axes) X.uniformAdmissible
    (fun u k hu => runProgram_silent u hu k)

/-- **The composed model over wake runs of the team builder** (the mirror of `composeT`). -/
def composeTW (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  cond X.knowledge.knowsBound
    { withBoundFixed (composeUW axes goal X) with
      teamAt := fun _ w => w.1.team
      coloursAt := fun a w => (composeUW axes goal X).coloursAt (a.1 w.2) w.1 }
    (composeUW axes goal X)

/-- **The assumptions of `composeTW` are those of the axes and goal.** For any axes, goal and `Parts` `X`, the composed model over wake runs of the team builder has `assumptions` equal to `axesToAssumptions axes goal`, whichever branch of `X.knowledge.knowsBound` is taken (both branches leave the assumptions of `composeUW` unchanged). -/
theorem composeTW_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    (composeTW axes goal X).assumptions = axesToAssumptions axes goal := by
  unfold composeTW
  cases X.knowledge.knowsBound <;> rfl

/-! ## F2: the new task implies the old one -/

/-- The registers of the old runs are registers of wake runs. -/
theorem usedRegs_subset_usedRegsW (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ)
    (hlive : X.goal.live = false) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hg : 1 ≤ w.goodCount) : X.usedRegs axes w p ⊆ X.usedRegsW axes w p := by
  rintro r ⟨h, e, t, i, hpred, h0, hok, hfol, hmem, hr⟩
  have hs : IsFSync e.sched := by
    have h1 := hsync _ hpred
    simp only [Parts.schedule, hlive, Bool.cond_false] at h1
    exact h1
  exact ⟨h, e, t, i, (wakeRun_of_FSync e hs hg).1, h0, hok, hfol, hmem, hr⟩

/-- **F2: the task over wake runs implies the old task** (synchronous timing, no live goal,
a good agent). -/
theorem graphTask_of_graphTaskW (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ)
    (hlive : X.goal.live = false) {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {read : GraphAgentExecution a w → Prop} (hg : 1 ≤ w.goodCount)
    (hW : X.graphTaskW axes a w read) : X.graphTask axes a w read := by
  obtain ⟨hag, ⟨hsil, hreg⟩, hexp, hren, hall⟩ := hW
  refine ⟨hag, ⟨hsil, ?_⟩, hexp, hren, fun h e hs h0 hok => hall h e ?_ h0 hok⟩
  · exact hreg.mono (Set.image_mono (usedRegs_subset_usedRegsW X axes hsync hlive w a.program hg))
  · exact (wakeRun_of_FSync e (hsync _ hs) hg).1

/-- F2 on the readings. -/
theorem readings_task_of_readingsW (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (hg : 1 ≤ w.goodCount)
    (h : (X.readingsW axes).task a w) : (X.readings axes goal epochs).task a w := by
  show cond X.goal.live (X.bhTask axes a w (fun e => X.read a w e))
    (X.graphTask axes a w (fun e => X.read a w e))
  rw [hlive]
  exact graphTask_of_graphTaskW X axes hsync hlive hg h

/-- **F2 on the models**: an algorithm that solves an admitted instance over wake runs solves it
in the old model (same algorithms, same `admits`). -/
theorem composeUW_solves_imp (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (u : (composeU axes goal epochs X).Algo) (w : GraphAgentInstance)
    (hadm : (composeU axes goal epochs X).admits u w)
    (hs : (composeUW axes goal X).Solves u w) : (composeU axes goal epochs X).Solves u w := by
  have hok : X.instanceOk axes w := hadm.2
  obtain ⟨-, -, -, ⟨hg, -⟩, -⟩ := hok
  exact readings_task_of_readingsW X axes goal epochs hsync hlive _ w hg hs

/-- **`admits` is the same** in the old model and over wake runs. -/
theorem composeUW_admits_iff (goal : GraphAgentGoal) (epochs : Bool)
    (u : (composeU axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (composeUW axes goal X).admits u w ↔ (composeU axes goal epochs X).admits u w :=
  Iff.rfl

/-! ## F3: transfer of the claims and of the impossibilities -/

/-- **F3, team in the instance**: a claim over wake runs is a claim of the old model. -/
theorem claimTOn_composeU_of_composeUW (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (P : GraphAgentInstance → Prop) (a : Bound GraphAgentInstance)
    (h : ClaimTOn (composeUW axes goal X) P a .finite .finite .finite) :
    ClaimTOn (composeU axes goal epochs X) P a .finite .finite .finite := by
  obtain ⟨alg, C, hin, -, -, -, hs⟩ := h
  exact ⟨alg, C, hin, trivial, trivial, trivial,
    fun w hw => composeUW_solves_imp X axes goal epochs hsync hlive alg w hw.1.1 (hs w hw)⟩

/-- **F3, dually**: an impossibility of the old model holds over wake runs. -/
theorem questionOnT_composeUW_of_composeU (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (P : GraphAgentInstance → Prop) (a : Bound GraphAgentInstance)
    (h : QuestionOnT (composeU axes goal epochs X) P a .finite .finite .finite) :
    QuestionOnT (composeUW axes goal X) P a .finite .finite .finite :=
  fun hc => h (claimTOn_composeU_of_composeUW X axes goal epochs hsync hlive P a hc)

/-- **F3, known bound** (the `withBoundFixed` branch of `composeT` and `composeTW`). -/
theorem claimTOn_bound_of_W (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (P : GraphAgentInstance × ℕ → Prop) (a : Bound (GraphAgentInstance × ℕ))
    (h : ClaimTOn
      ({ withBoundFixed (composeUW axes goal X) with
          teamAt := fun _ w => w.1.team
          coloursAt := fun a w => (composeUW axes goal X).coloursAt (a.1 w.2) w.1 } : Model)
      P a .finite .finite .finite) :
    ClaimTOn
      ({ withBoundFixed (composeU axes goal epochs X) with
          teamAt := fun _ w => w.1.team
          coloursAt := fun a w => (composeU axes goal epochs X).coloursAt (a.1 w.2) w.1 } : Model)
      P a .finite .finite .finite := by
  obtain ⟨alg, C, hin, -, -, -, hs⟩ := h
  exact ⟨alg, C, hin, trivial, trivial, trivial,
    fun w hw => composeUW_solves_imp X axes goal epochs hsync hlive (alg.1 w.2) w.1 hw.1.1.2
      (hs w hw)⟩

/-- **F3, known bound, dually.** -/
theorem questionOnT_bound_W_of_old (goal : GraphAgentGoal) (epochs : Bool)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ) (hlive : X.goal.live = false)
    (P : GraphAgentInstance × ℕ → Prop) (a : Bound (GraphAgentInstance × ℕ))
    (h : QuestionOnT
      ({ withBoundFixed (composeU axes goal epochs X) with
          teamAt := fun _ w => w.1.team
          coloursAt := fun a w => (composeU axes goal epochs X).coloursAt (a.1 w.2) w.1 } : Model)
      P a .finite .finite .finite) :
    QuestionOnT
      ({ withBoundFixed (composeUW axes goal X) with
          teamAt := fun _ w => w.1.team
          coloursAt := fun a w => (composeUW axes goal X).coloursAt (a.1 w.2) w.1 } : Model)
      P a .finite .finite .finite :=
  fun hc => h (claimTOn_bound_of_W X axes goal epochs hsync hlive P a hc)

/-! ## F4: the wake runs are strictly more than the synchronous runs (trajectory witnesses) -/

/-- **F4, schedule**: "agent `0` alone in round `0`, then everyone" is a wake schedule and not
fully synchronous. -/
theorem wake_not_FSync :
    IsWakeSchedule (fun t => if t = 0 then ({0} : Set (Fin 2)) else Set.univ) ∧
      ¬ IsFSync (fun t => if t = 0 then ({0} : Set (Fin 2)) else Set.univ) := by
  refine ⟨fun t i _ => by simp, fun h => ?_⟩
  have h1 : (1 : Fin 2) ∈ (fun t : ℕ => if t = 0 then ({0} : Set (Fin 2)) else Set.univ) 0 := by
    rw [h 0]; exact Set.mem_univ _
  simp at h1

/-- **F4, trajectory**: two agents on distinct nodes that never move, the adversary wakes agent
`0` only. This meets (a), (b) and the waking of an agent, and agent `1` is never active: a program
whose agent `1` must move to gather (it gathers under the synchronous start) does not gather on
it. A trajectory witness (no program of the engine is run). -/
theorem wake_trajectory_never_woken :
    IsWakeSchedule (fun _ => ({0} : Set (Fin 2))) ∧
      WokenByVisitOn (fun (_ : ℕ) (i : Fin 2) => i) (fun _ => ({0} : Set (Fin 2))) ∧
      (∀ t : ℕ, (1 : Fin 2) ∉ (fun _ : ℕ => ({0} : Set (Fin 2))) t) ∧
      ¬ IsFSync (fun _ => ({0} : Set (Fin 2))) := by
  refine ⟨fun _ _ hi => hi, fun _ i j hij hpos => (hij hpos.symm).elim, fun _ => by simp,
    fun h => ?_⟩
  have h1 : (1 : Fin 2) ∈ (fun _ : ℕ => ({0} : Set (Fin 2))) 0 := by
    rw [h 0]; exact Set.mem_univ _
  simp at h1

end

end MobilityMatters.Assemble.GraphAgents.Compose
