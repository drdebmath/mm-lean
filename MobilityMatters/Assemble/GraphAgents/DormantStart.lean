module

public import MobilityMatters.Assemble.GraphAgents.DormantWakeUp
public import MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable

@[expose] public section

/-!
# Dormant start for the graph-agent variants with `start := .delay` (hub task #1643)

NOT GENERATED. An **additive** engine component (Step 1 contract #1643, approved by the
coordinator ruling of 9 Dec 2026): no existing definition changes, and there is **one** definition
of the wake-up, #107's `WakeRun` (`DormantWakeUp.lean`: `IsWakeSchedule` ∧ `WokenByVisit` ∧
`GoodWoken`, readings `Parts.readingsW`, model `composeTW`). This file selects it by the start axis
and proves the conventions and the equivalence the contract lists.

**The sources** (all three gathering-graphs variants use the adversarial wake-up with wake-on-visit;
the brief's statement that [Dieudonne2016Anonymous] and [Devismes2026Homonymous] start all agents
simultaneously is corrected by the ruling of 9 Dec 2026, Q2):

* [Dieudonne2016Anonymous] p.2 (variant `anonymous`): "The adversary wakes up some of the agents at
  possibly different times. A dormant agent, not woken up by the adversary, is woken up by the
  first agent that visits its starting node, if such an agent exists. Every agent starts executing
  the algorithm in the round of its wake-up."
* [Devismes2026Homonymous] p.2-3 (variant `homonymous`): "At the beginning, every agent is said to
  be dormant and while an agent is dormant, it does nothing. The adversary wakes up some of the
  agents at possibly different rounds. A dormant agent, not woken up by the adversary, is woken up
  by the first agent that visits its starting node"; the time is "the worst-case number of rounds
  since the wake-up of the earliest agent until all agents declare termination"; visibility: "a
  non-dormant agent sees the degree of v and the other agents located at that node".
* [Bouchard2023Chatter] p.2 l.80-98 (variant `labelled`): "The adversary wakes up some of the agents
  in possibly different rounds. A dormant agent … is woken up by the first agent that visits its
  starting node … Every agent starts executing the algorithm in the round of its wake-up"; Thm 4.1
  (p.46-47) is gathering with declaration under that adversary.

The simultaneous reading `composeT` stays for the rows of other sources ([Molla2023Fast]: "all
agents awake"; the [Pattanayak2026Rendezvous] lower-bound row): the selector `composeTStart` is the
old builder on every start value other than `.delay` (`composeTStart_of_ne`), and the generated
`model_X` keeps its body; the dormant models are the additive `model_X_dormant` of the generator
patch (contract part 3, option D).

**Conventions** (contract S2):

* *Time* is counted from the wake-up of the earliest (good) agent, `firstGoodWake` of #107
  (Devismes p.3; f = 0 here, so every agent is good).
* *Visibility*: a dormant agent is never co-located with another agent (`dormant_not_colocated`):
  an agent that shares its node with another is woken in that round (#107's co-location reading of
  "the first agent that visits its starting node"). So a dormant agent is in no occupancy count but
  its own (`dormant_occupancy`), and no awake agent ever sees it (Devismes p.3: only non-dormant
  agents see, and the visited agent is woken in the round of the visit).
* *Memory*: a dormant agent that follows the program keeps its initial configuration
  (`dormant_conf_eq_initial`), so it adds no memory content beyond the initial one.
* *Dispersed starts* (the three variants have `initial := .dispersed`): no two agents share a node
  in round `0` (`dispersed_not_colocated_zero`), so the visit rule forces no wake-up in round `0`.

| contract item | Lean name | status |
|---|---|---|
| S1 selector on `start` | `composeTStart`, `composeTStart_of_delay`, `composeTStart_of_ne`, `composeTStart_assumptions`, `composeTStart_teamAt` | PROVED |
| S1' selector, positive unbounded labels (`model_homonymous`) | `composeArbitraryTW`, `composeArbitraryTStart`, `composeArbitraryTStart_of_delay`, `composeArbitraryTStart_of_ne`, `composeArbitraryTStart_assumptions`, `composeArbitraryTStart_withAdvice_teamAt` | PROVED |
| S2 visibility | `dormant_not_colocated`, `dormant_occupancy` | PROVED |
| S2 memory | `dormant_conf_eq_initial` | PROVED |
| S2 dispersed starts | `dispersed_not_colocated_zero` | PROVED |
| (a) wake-up 0 is the simultaneous start | `AllAwake`, `wakeRun_allAwake_iff_FSync` | PROVED |
| (a) readings at wake-up 0 | `Parts.usedRegsWZ_eq`, `Parts.graphTaskWZ_iff_graphTask`, `Parts.timeBoundWZ_iff`, `Parts.usedMemoryWZ_eq`, `Parts.instanceBitsWZ_eq`, `Parts.graphTaskWZ_of_graphTaskW` | PROVED (timing reads `IsFSync`, goal not live, a good agent) |
| witness instance and idle program | `path3PortGraph`, `path3Graph`, `path3Instance`, `path3_instanceOk`, `path3_arbitraryInstanceOk`, `idleUniform`, `idleAlgoOf` | definitions; admission PROVED |
| twin witness for the label space `.team` (`model_anonymous`, restub ruling 9 Dec) | `path3InstanceL`, `path3Instance_eq_L`, `path3InstanceAnon`, `path3L_instanceOk`, `path3Anon_instanceOk` | definitions; admission PROVED (every label space, in particular `.team`) |
| (b) satisfiability | `DormantStart/Gathers.lean`: `path3_dormant_gathers`, `dormant_gathers_{anonymous,homonymous,labelled}` (anonymous over `path3InstanceAnon`) | PENDING (subtask of the split of #1643) |
| (c) non-triviality | `DormantStart/IdleFails.lean`: `path3_idle_not_dormant_gathers`, `dormant_idle_not_gathers_*` (anonymous over `path3InstanceAnon`) | PENDING (subtask) |
| (d) late agent | `DormantStart/LateAgent.lean`: `path3_late_agent`, `dormant_late_agent_*` (anonymous over `path3InstanceAnon`) | PENDING (subtask) |

The witness files import this file and the generated models (which, after the generator patch,
import this file), so this file does not import them.
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents

noncomputable section

/-! ## S1: the selector on the start axis -/

/-- **The team builder selected by the start axis** (contract S1): the dormant reading of #107
(`composeTW`) when the agents may be delayed (`start = .delay`), the old builder `composeT`
otherwise. -/
def composeTStart (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  if axes.start = .delay then composeTW axes goal X else composeT axes goal epochs X

/-- **On `start = .delay` the selector is the dormant builder**: if `axes.start = .delay`, then `composeTStart axes goal epochs X = composeTW axes goal X` (the `epochs` flag is ignored). -/
theorem composeTStart_of_delay {axes : GraphAgentAxes} (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (h : axes.start = .delay) :
    composeTStart axes goal epochs X = composeTW axes goal X :=
  by unfold composeTStart; simp [h]

/-- **Every other start value is unchanged**: the selector is the old builder. -/
theorem composeTStart_of_ne {axes : GraphAgentAxes} (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (h : axes.start ≠ .delay) :
    composeTStart axes goal epochs X = composeT axes goal epochs X :=
  by unfold composeTStart; simp [h]

/-- **The selector keeps the assumptions**: for every `axes`, `goal`, `epochs` and `X`, `(composeTStart axes goal epochs X).assumptions = axesToAssumptions axes goal`. Proved by cases on `axes.start = .delay`, using `composeTW_assumptions` or the unchanged `composeT`. -/
theorem composeTStart_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) : (composeTStart axes goal epochs X).assumptions = axesToAssumptions axes goal := by
  by_cases h : axes.start = .delay
  · rw [composeTStart_of_delay goal epochs X h]
    exact composeTW_assumptions axes goal X
  · rw [composeTStart_of_ne goal epochs X h]
    unfold composeT
    cases X.knowledge.knowsBound <;> rfl

/-- The team of `composeTW` belongs to the instance. -/
theorem composeTW_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    ∀ (u : (composeTW axes goal X).Algo) (w : (composeTW axes goal X).World),
      (composeTW axes goal X).teamAt u w = (composeTW axes goal X).team w := by
  let P : Model → Prop := fun M => ∀ u w, M.teamAt u w = M.team w
  change P (composeTW axes goal X)
  unfold composeTW
  generalize X.knowledge.knowsBound = b
  cases b <;> dsimp only [P, cond] <;> intros <;> rfl

/-- The team of the selected builder belongs to the instance (the generated `_teamAt`). -/
theorem composeTStart_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) :
    ∀ (u : (composeTStart axes goal epochs X).Algo) (w : (composeTStart axes goal epochs X).World),
      (composeTStart axes goal epochs X).teamAt u w = (composeTStart axes goal epochs X).team w := by
  by_cases h : axes.start = .delay
  · rw [composeTStart_of_delay goal epochs X h]
    exact composeTW_teamAt axes goal X
  · rw [composeTStart_of_ne goal epochs X h]
    exact composeT_teamAt axes goal epochs X

/-! ## S1': the selector for the builder with positive unbounded labels (`model_homonymous`) -/

/-- **The builder with positive unbounded labels over wake runs**: `composeArbitraryT` with
`composeUW` in place of `composeU` (the admission and the label measures unchanged). The generated
`model_homonymous` is `withAdvice (composeArbitraryT …)`, not `composeT …`, so its dormant twin is
`withAdvice (composeArbitraryTStart …)` (amendment to contract part 3, posted on #1643). -/
def composeArbitraryTW (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { composeUW axes goal X with
    admits := fun _ w => X.arbitraryInstanceOk axes w
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

/-- **The builder with positive unbounded labels selected by the start axis.** -/
def composeArbitraryTStart (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) : Model :=
  if axes.start = .delay then composeArbitraryTW axes goal X
  else AdviceLabelMeasure.composeArbitraryT axes goal epochs X

/-- **On `start = .delay` the selector is the wake-run builder with positive unbounded labels**: if `axes.start = .delay`, then `composeArbitraryTStart axes goal epochs X = composeArbitraryTW axes goal X`. -/
theorem composeArbitraryTStart_of_delay {axes : GraphAgentAxes} (goal : GraphAgentGoal)
    (epochs : Bool) (X : Parts) (h : axes.start = .delay) :
    composeArbitraryTStart axes goal epochs X = composeArbitraryTW axes goal X := by
  unfold composeArbitraryTStart; simp [h]

/-- **Every other start value is unchanged**: if `axes.start ≠ .delay`, then `composeArbitraryTStart axes goal epochs X = AdviceLabelMeasure.composeArbitraryT axes goal epochs X`. -/
theorem composeArbitraryTStart_of_ne {axes : GraphAgentAxes} (goal : GraphAgentGoal)
    (epochs : Bool) (X : Parts) (h : axes.start ≠ .delay) :
    composeArbitraryTStart axes goal epochs X = AdviceLabelMeasure.composeArbitraryT axes goal epochs X := by
  unfold composeArbitraryTStart; simp [h]

/-- **The selector keeps the assumptions**: `(composeArbitraryTStart axes goal epochs X).assumptions = axesToAssumptions axes goal`, whatever the start value (both branches are closed by `rfl` after the selection lemma). -/
theorem composeArbitraryTStart_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (X : Parts) :
    (composeArbitraryTStart axes goal epochs X).assumptions = axesToAssumptions axes goal := by
  by_cases h : axes.start = .delay
  · rw [composeArbitraryTStart_of_delay goal epochs X h]
    rfl
  · rw [composeArbitraryTStart_of_ne goal epochs X h]
    rfl

/-- The team of the selected builder belongs to the instance (with advice, as the generated
`model_homonymous_teamAt`). -/
theorem composeArbitraryTStart_withAdvice_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (X : Parts) :
    ∀ (u : (composeArbitraryTStart axes goal epochs X).withAdvice.Algo)
      (w : (composeArbitraryTStart axes goal epochs X).withAdvice.World),
      (composeArbitraryTStart axes goal epochs X).withAdvice.teamAt u w =
        (composeArbitraryTStart axes goal epochs X).withAdvice.team w := by
  by_cases h : axes.start = .delay
  · rw [composeArbitraryTStart_of_delay goal epochs X h]
    intro _ _
    rfl
  · rw [composeArbitraryTStart_of_ne goal epochs X h]
    intro _ _
    rfl

/-! ## S2: visibility and memory of a dormant agent -/

variable {p : GraphAgentProgram} {w : GraphAgentInstance}

/-- **A dormant agent is never co-located with another agent** (contract S2): on a run where every
visited agent is woken, an agent the schedule does not activate in round `t` is alone on its node in
that round. -/
theorem dormant_not_colocated
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (hv : WokenByVisit e)
    {t : ℕ} {i : Fin p.agents} (hi : i ∉ e.sched t) {j : Fin p.agents} (hij : i ≠ j) :
    agentPosition e t j ≠ agentPosition e t i :=
  fun heq => hi (hv t i j hij heq)

/-- **A dormant agent is in no occupancy count but its own**: the agents on its node are itself
alone (the count the engine shows, `graphAgentSystem`, is `1` there). -/
theorem dormant_occupancy
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (hv : WokenByVisit e)
    {t : ℕ} {i : Fin p.agents} (hi : i ∉ e.sched t) :
    (Finset.univ.filter fun a => agentPosition e t a = agentPosition e t i) = {i} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ha
    by_contra hne
    exact dormant_not_colocated e hv hi (Ne.symm hne) ha
  · rintro rfl
    rfl

/-- **A dormant agent keeps its initial configuration** (contract S2): on a wake schedule, an agent
that follows the program and is not yet woken in round `t` is in round `t` as in round `0` (its
node, its light and its state), so it costs no memory beyond the initial one. -/
theorem dormant_conf_eq_initial
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hw : IsWakeSchedule e.sched) {i : Fin p.agents} :
    ∀ {t : ℕ}, (∀ s < t, e.FollowsStep s i) → i ∉ e.sched t → e.conf t i = e.conf 0 i := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hfol hi
    have hit : i ∉ e.sched t := fun h => hi (hw t i h)
    rw [RelaxedExecution.inactive_unchanged (hfol t (Nat.lt_succ_self t)) hit]
    exact ih (fun s hs => hfol s (Nat.lt_succ_of_lt hs)) hit

/-- **Dispersed starts: no agent shares a node in round `0`** (the #107 condition, checked for the
variants with `initial := .dispersed`): the visit rule forces no wake-up in round `0`. -/
theorem dispersed_not_colocated_zero (X : Parts) (axes : GraphAgentAxes)
    (hinit : X.initial = Assumptions.Model.Initial.Dispersed.meaning) (hok : X.instanceOk axes w)
    (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (h0 : e.conf 0 = X.initialConf w p h) {i j : Fin p.agents} (hij : i ≠ j) :
    agentPosition e 0 j ≠ agentPosition e 0 i := by
  obtain ⟨-, -, -, -, hi, -⟩ := hok
  rw [hinit] at hi
  exact not_colocated_zero X h e h0 hi hij

/-! ## (a) Wake-up round `0` is the simultaneous start -/

/-- **Every agent is woken in round `0`** (every wake-up round is `0`). -/
def AllAwake (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  ∀ i, i ∈ e.sched 0

/-- **The wake runs with every wake-up round `0` are exactly the fully synchronous runs** (an
instance with a good agent). -/
theorem wakeRun_allAwake_iff_FSync
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hg : 1 ≤ w.goodCount) : (WakeRun e ∧ AllAwake e) ↔ IsFSync e.sched := by
  constructor
  · rintro ⟨⟨hw, -, -⟩, ha⟩ t
    exact Set.eq_univ_of_forall fun i => hw.mono (Nat.zero_le t) (ha i)
  · intro hs
    exact ⟨(wakeRun_of_FSync e hs hg).1, fun i => by rw [hs 0]; exact Set.mem_univ i⟩

variable (X : Parts) (axes : GraphAgentAxes)

/-- The registers over the wake runs with every wake-up round `0`. -/
def Parts.usedRegsWZ (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      (WakeRun e ∧ AllAwake e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- **The task over the wake runs with every wake-up round `0`.** -/
def Parts.graphTaskWZ (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧
      BddAbove (a.program.regBits '' X.usedRegsWZ axes w a.program)) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      WakeRun e → AllAwake e →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        read e

/-- **A time bound over the wake runs with every wake-up round `0`**, counted from the first good
wake-up. -/
def Parts.TimeBoundWZ (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    WakeRun e → AllAwake e →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ firstGoodWake e + t, X.holdsAt e r

/-- The memory contents over the wake runs with every wake-up round `0`. -/
def Parts.usedMemoryWZ (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      (WakeRun e ∧ AllAwake e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The memory in bits over the wake runs with every wake-up round `0`. -/
def Parts.instanceBitsWZ (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryWZ axes w p).card +
    sSup (p.regBits '' X.usedRegsWZ axes w p)

/-- **(a) registers**: at wake-up `0` the registers are the old ones. -/
theorem Parts.usedRegsWZ_eq
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ ↔ IsFSync σ)
    (hlive : X.goal.live = false) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hg : 1 ≤ w.goodCount) : X.usedRegsWZ axes w p = X.usedRegs axes w p := by
  have hsch : ∀ (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)),
      X.schedule e = e.sched := fun e => by
    simp only [Parts.schedule, hlive, Bool.cond_false]
  ext r
  constructor
  · rintro ⟨h, e, t, i, hr, h0, hok, hfol, hmem, hreg⟩
    refine ⟨h, e, t, i, ?_, h0, hok, hfol, hmem, hreg⟩
    rw [hsch e]
    exact (hsync _).2 ((wakeRun_allAwake_iff_FSync e hg).1 hr)
  · rintro ⟨h, e, t, i, hs, h0, hok, hfol, hmem, hreg⟩
    rw [hsch e] at hs
    exact ⟨h, e, t, i, (wakeRun_allAwake_iff_FSync e hg).2 ((hsync _).1 hs), h0, hok, hfol, hmem,
      hreg⟩

/-- **(a) task**: at wake-up `0` the task over wake runs is the old task (an equivalence lemma, not
an edit; timing reads `IsFSync`, goal not live, a good agent). -/
theorem Parts.graphTaskWZ_iff_graphTask
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ ↔ IsFSync σ)
    (hlive : X.goal.live = false) {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {read : GraphAgentExecution a w → Prop} (hg : 1 ≤ w.goodCount) :
    X.graphTaskWZ axes a w read ↔ X.graphTask axes a w read := by
  have hregs := X.usedRegsWZ_eq axes hsync hlive w a.program hg
  constructor
  · rintro ⟨hag, ⟨hsil, hreg⟩, hexp, hren, hall⟩
    refine ⟨hag, ⟨hsil, ?_⟩, hexp, hren, fun h e hs h0 hok => ?_⟩
    · unfold Parts.RegBoundedOn
      rw [← hregs]
      exact hreg
    · obtain ⟨hw, ha⟩ := (wakeRun_allAwake_iff_FSync e hg).2 ((hsync _).1 hs)
      exact hall h e hw ha h0 hok
  · rintro ⟨hag, ⟨hsil, hreg⟩, hexp, hren, hall⟩
    refine ⟨hag, ⟨hsil, ?_⟩, hexp, hren, fun h e hw ha h0 hok => ?_⟩
    · rw [hregs]
      exact hreg
    · exact hall h e ((hsync _).2 ((wakeRun_allAwake_iff_FSync e hg).1 ⟨hw, ha⟩)) h0 hok

/-- **(a) time**: at wake-up `0` a time bound counted from the first good wake-up is an old time
bound (counted from `execDelay`, which is `0` there). -/
theorem Parts.timeBoundWZ_iff
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ ↔ IsFSync σ)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (hg : 1 ≤ w.goodCount)
    (h : a.program.agents = w.team) (t : ℕ) :
    X.TimeBoundWZ axes a w h t ↔ X.TimeBound axes a w h t := by
  constructor
  · intro H e hs h0 hok
    have hf : IsFSync e.sched := (hsync _).1 hs
    obtain ⟨hw, ha⟩ := (wakeRun_allAwake_iff_FSync e hg).2 hf
    obtain ⟨r, hr, hh⟩ := H e hw ha h0 hok
    refine ⟨r, ?_, hh⟩
    rw [execDelay_of_FSync e hf]
    rw [(wakeRun_of_FSync e hf hg).2] at hr
    exact hr
  · intro H e hw ha h0 hok
    have hf : IsFSync e.sched := (wakeRun_allAwake_iff_FSync e hg).1 ⟨hw, ha⟩
    obtain ⟨r, hr, hh⟩ := H e ((hsync _).2 hf) h0 hok
    refine ⟨r, ?_, hh⟩
    rw [(wakeRun_of_FSync e hf hg).2]
    rw [execDelay_of_FSync e hf] at hr
    exact hr

/-- **(a) memory contents**: at wake-up `0` they are the old ones. -/
theorem Parts.usedMemoryWZ_eq
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ ↔ IsFSync σ)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (hg : 1 ≤ w.goodCount) :
    X.usedMemoryWZ axes w p = X.usedMemory axes w p := by
  classical
  ext x
  simp only [Parts.usedMemoryWZ, Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, e, t, i, hr, h0, hok, hm, hx⟩
    exact ⟨h, e, t, i, (hsync _).2 ((wakeRun_allAwake_iff_FSync e hg).1 hr), h0, hok, hm, hx⟩
  · rintro ⟨h, e, t, i, hs, h0, hok, hm, hx⟩
    exact ⟨h, e, t, i, (wakeRun_allAwake_iff_FSync e hg).2 ((hsync _).1 hs), h0, hok, hm, hx⟩

/-- **(a) memory in bits**: at wake-up `0` it is the old one. -/
theorem Parts.instanceBitsWZ_eq
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ ↔ IsFSync σ)
    (hlive : X.goal.live = false) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hg : 1 ≤ w.goodCount) : X.instanceBitsWZ axes w p = X.instanceBits axes w p := by
  unfold Parts.instanceBitsWZ
  rw [X.usedMemoryWZ_eq axes hsync w p hg, X.usedRegsWZ_eq axes hsync hlive w p hg]
  rfl

/-- **The task over all wake runs implies the task at wake-up `0`** (so, with
`graphTaskWZ_iff_graphTask`, the old task; this is #107's F2 through the restriction). -/
theorem Parts.graphTaskWZ_of_graphTaskW {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {read : GraphAgentExecution a w → Prop} (hW : X.graphTaskW axes a w read) :
    X.graphTaskWZ axes a w read := by
  obtain ⟨hag, ⟨hsil, hreg⟩, hexp, hren, hall⟩ := hW
  refine ⟨hag, ⟨hsil, hreg.mono (Set.image_mono ?_)⟩, hexp, hren,
    fun h e hw _ h0 hok => hall h e hw h0 hok⟩
  rintro r ⟨h, e, t, i, ⟨hr, -⟩, rest⟩
  exact ⟨h, e, t, i, hr, rest⟩

/-! ## The witness instance of (b)-(d): the path `0-1-2`, two agents at `0` and `1` -/

/-- **The path `0-1-2`** as a port graph: node `1` has port `0` to node `0` and port `1` to
node `2`; nodes `0` and `2` have their only port `0` to node `1`. -/
def path3PortGraph : PortGraph (Fin 3) 2 where
  degree := fun v => if v.val = 1 then 2 else 1
  degree_le := by decide
  nbr := fun v p => if v.val = 1 then (if p.val = 0 then 0 else 2) else 1
  nbr_inj := by decide
  rev := fun v _ => if v.val = 2 then 1 else 0
  rev_valid := by decide
  rev_spec := by decide

/-- The path `0-1-2` as a simple graph. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u (h : u.val + 1 = u.val ∨ u.val + 1 = u.val) => by omega⟩

instance path3Graph_decAdj : DecidableRel path3Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

/-- **The path `0-1-2` is connected**: every node is reachable from `0` (via the edges `0-1` and `1-2`), so any two nodes are reachable from each other. -/
theorem path3Graph_connected : path3Graph.Connected := by
  have h01 : path3Graph.Reachable 0 1 := SimpleGraph.Adj.reachable (Or.inl rfl)
  have h12 : path3Graph.Reachable 1 2 := SimpleGraph.Adj.reachable (Or.inl rfl)
  have h0 : ∀ v : Fin 3, path3Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01
    · exact h01.trans h12
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

/-- **The witness instance** (contract (b)-(d)): the path `0-1-2`, agent `0` (A) at node `0`,
agent `1` (B) at node `1`, labels `1, 2` (positive, so the instance is also admitted with
positive unbounded labels, `path3_arbitraryInstanceOk`; `labelBound := 1`), both agents good. -/
def path3Instance : GraphAgentInstance where
  n := 3
  D := 2
  G := path3PortGraph
  H := path3Graph
  hAdj := path3Graph_decAdj
  compat := by decide
  team := 2
  hteam := by decide
  start := fun i => ⟨i.val, by omega⟩
  labels := fun i => i.val + 1
  blackHole := 0
  goodCount := 2
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0
  labelBound := 1

/-- **The witness instance is admitted** by any parts with the shared axes of the three
gathering-graphs variants (any count and team, dispersed starts, arbitrary connected topology,
countable size, anonymous nodes, any label space) whose ids meaning admits the labels `1, 2`. -/
theorem path3_instanceOk (X : Parts) (axes : GraphAgentAxes)
    (hcount : X.count = Assumptions.Model.Count.Any.meaning)
    (hids : X.ids.admits path3Instance.labels)
    (hinit : X.initial = Assumptions.Model.Initial.Dispersed.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hteam : X.team = Assumptions.Family.Team.Any.meaning)
    (hsize : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hnode : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hls : axes.labelSpace = .any) : X.instanceOk axes path3Instance := by
  unfold Parts.instanceOk
  refine ⟨?_, hids, ?_, ⟨by decide, by decide, fun _ => rfl⟩, ?_, ?_, fun _ => ?_,
    fun _ _ _ h => SimpleGraph.Adj.symm h, ?_, ?_, ?_, ?_⟩
  · rw [hcount]
    show 1 ≤ 2
    decide
  · intro i
    have hi : i.val < 2 := i.isLt
    show i.val + 1 < 2 + 1
    omega
  · rw [hinit]
    intro i j h
    have h' : (path3Instance.start i).val = (path3Instance.start j).val := congrArg Fin.val h
    exact Fin.ext h'
  · rw [htop]
    exact path3Graph_connected
  · exact path3Graph_connected
  · rw [hteam]
    show 1 ≤ 2
    decide
  · rw [hsize]
    exact (inferInstance : Countable (Fin 3))
  · rw [hnode]
    rfl
  · rw [hls]
    trivial

/-- **The witness instance is admitted with positive unbounded labels** (`Parts.arbitraryInstanceOk`,
the admission of `composeArbitraryT`, which the generated `model_homonymous` uses). -/
theorem path3_arbitraryInstanceOk (X : Parts) (axes : GraphAgentAxes)
    (hcount : X.count = Assumptions.Model.Count.Any.meaning)
    (hids : X.ids.admits path3Instance.labels)
    (hinit : X.initial = Assumptions.Model.Initial.Dispersed.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hteam : X.team = Assumptions.Family.Team.Any.meaning)
    (hsize : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hnode : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hls : axes.labelSpace = .any) : X.arbitraryInstanceOk axes path3Instance := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    path3_instanceOk X axes hcount hids hinit htop hteam hsize hnode hls
  exact ⟨h1, h2, fun i => Nat.succ_pos i.val, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **The witness path with given labels** (restub ruling of 9 Dec 2026): the path `0-1-2`, agent
`0` at node `0`, agent `1` at node `1`, labels `lab`, label bound `lb`, both agents good. The runs of
the witness programs never read labels, so the run lemmas over `path3Instance` hold for every
`path3InstanceL lab lb`. -/
def path3InstanceL (lab : Fin 2 → ℕ) (lb : ℕ) : GraphAgentInstance where
  n := 3
  D := 2
  G := path3PortGraph
  H := path3Graph
  hAdj := path3Graph_decAdj
  compat := by decide
  team := 2
  hteam := by decide
  start := fun i => ⟨i.val, by omega⟩
  labels := lab
  blackHole := 0
  goodCount := 2
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0
  labelBound := lb

/-- `path3Instance` is the labelled witness path with labels `1, 2` and label bound `1`. -/
theorem path3Instance_eq_L : path3Instance = path3InstanceL (fun i => i.val + 1) 1 := rfl

/-- **The twin witness for the label space `.team`** (the default of `axes_anonymous`): the same
path and starts, labels `0, 1` (below the team) and `labelBound := 0`. -/
def path3InstanceAnon : GraphAgentInstance := path3InstanceL (fun i => i.val) 0

/-- **Admission of the witness path with any labels**: as `path3_instanceOk`, for labels `lab`
below `2 + lb`, admitted by the ids meaning, and fitting the label space. -/
theorem path3L_instanceOk (X : Parts) (axes : GraphAgentAxes) (lab : Fin 2 → ℕ) (lb : ℕ)
    (hcount : X.count = Assumptions.Model.Count.Any.meaning)
    (hids : X.ids.admits lab)
    (hlab : ∀ i, lab i < 2 + lb)
    (hinit : X.initial = Assumptions.Model.Initial.Dispersed.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hteam : X.team = Assumptions.Family.Team.Any.meaning)
    (hsize : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hnode : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hls : LabelSpaceOk axes.labelSpace (path3InstanceL lab lb)) :
    X.instanceOk axes (path3InstanceL lab lb) := by
  unfold Parts.instanceOk
  refine ⟨?_, hids, ?_, ⟨show 1 ≤ 2 by decide, show 2 ≤ 2 by decide, fun _ => rfl⟩, ?_, ?_, fun _ => ?_,
    fun _ _ _ h => SimpleGraph.Adj.symm h, ?_, ?_, ?_, ?_⟩
  · rw [hcount]
    show 1 ≤ 2
    decide
  · exact hlab
  · rw [hinit]
    intro i j h
    have h' : ((path3InstanceL lab lb).start i).val = ((path3InstanceL lab lb).start j).val :=
      congrArg Fin.val h
    exact Fin.ext h'
  · rw [htop]
    exact path3Graph_connected
  · exact path3Graph_connected
  · rw [hteam]
    show 1 ≤ 2
    decide
  · rw [hsize]
    exact (inferInstance : Countable (Fin 3))
  · rw [hnode]
    rfl
  · exact hls

/-- **The twin witness is admitted under the label space `.team`** (and, since its label bound is
`0`, under every label space: the hypothesis `axes.labelSpace = .team` of the ruling is not needed,
so the lemma is stated without it) by the parts of the shared axes whose ids meaning admits the
labels `0, 1` (the anonymous ids meaning admits every labelling). -/
theorem path3Anon_instanceOk (X : Parts) (axes : GraphAgentAxes)
    (hcount : X.count = Assumptions.Model.Count.Any.meaning)
    (hids : X.ids.admits path3InstanceAnon.labels)
    (hinit : X.initial = Assumptions.Model.Initial.Dispersed.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hteam : X.team = Assumptions.Family.Team.Any.meaning)
    (hsize : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hnode : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning) :
    X.instanceOk axes path3InstanceAnon :=
  path3L_instanceOk X axes (fun i => i.val) 0 hcount hids (fun i => by
      have hi : i.val < 2 := i.isLt
      show i.val < 2 + 0
      omega)
    hinit htop hteam hsize hnode (LabelSpaceOk.of_zero _ _ rfl)

/-- **The idle uniform program** (contract (c)): one state, every agent stays and keeps its
memory. -/
def idleUniform : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ v => (0, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- **The idle uniform program is silent** (`GraphUniformProgram.Silent`): it sends no communication, since its output function never writes a message; the proof is `rfl` for every argument. -/
theorem idleUniform_silent : idleUniform.Silent := fun _ _ _ => rfl

/-- The idle program as an algorithm of any composed model with the team in the instance (it is
silent, so it is admissible under every communication meaning). -/
def idleAlgoOf (X : Parts) : {u : GraphUniformProgram // X.uniformAdmissible u} :=
  ⟨idleUniform, fun _ => idleUniform_silent⟩

end

end MobilityMatters.Assemble.GraphAgents.Compose
