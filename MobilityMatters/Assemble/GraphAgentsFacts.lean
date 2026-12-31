module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Execution

@[expose] public section

/-!
# Building blocks of the engine of the mobile agents on graphs

Phase B of `docs/graph-agents-plan-2026-11-01.md`: facts about the executions of the
assembled model `Assemble/GraphAgents.lean` that every lower bound of the model uses.

* **B1, locality** (`round_pos`): in one round an agent stays on its node or moves to
  the node behind one of its ports (`G.nbr v q`).
* **B2, determinism** (`sync_exec_eq_run`): under `sync` timing, no faults and nodes
  without memory, every execution the axes admit from the initial configuration *is* the
  fully synchronous run `graphAgentRun`.
* **B5, the time measure** (`instanceTime_ge_of_sync`, `timeBound_of_sync`): for those
  axes, the time measure is at least `t` as soon as the goal does not hold in the
  synchronous run before round `t`, and a solving algorithm has a uniform bound.

**Over the parts** (task 90, 16 Nov 2026): the lemmas read the composed engine at the parts of
the axes, `Compose.partsOf axes goal` (`Assemble/GraphAgents/ComposeFacts.lean`), not the legacy
engine; `Assemble/GraphAgents/RestateCheck.lean` proves each restated lemma equivalent to its
legacy statement (`sync_exec_eq_run_restate`, `syncExecution_admitted_restate`,
`instanceTime_ge_of_sync_restate`) and derives the legacy statement (`*_old`).
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents.Compose

/-- **B1, locality.**  In a round of the engine an agent either stays on its node or
moves through one of the ports of its node. -/
theorem round_pos (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    (graphAgentRound w p c i).1.1 = (c i).1.1 ∨
      ∃ q, (graphAgentRound w p c i).1.1 = w.G.nbr (c i).1.1 q := by
  unfold graphAgentRound Common.step
  simp only [Set.mem_univ, ite_true]
  generalize ((p.toAlgorithm w).compute _ _).2.2 = act
  change AgentAct (Fin w.D) at act
  cases act with
  | stay => left; rfl
  | leave q =>
    show (if q.val < w.G.degree (c i).1.1 then w.G.nbr (c i).1.1 q else (c i).1.1) = _ ∨
      ∃ q', (if q.val < w.G.degree (c i).1.1 then w.G.nbr (c i).1.1 q else (c i).1.1)
        = w.G.nbr (c i).1.1 q'
    by_cases hq : q.val < w.G.degree (c i).1.1
    · exact Or.inr ⟨q, if_pos hq⟩
    · exact Or.inl (if_neg hq)
  | terminate => left; rfl

/-- The trivial environment: empty whiteboards. -/
theorem env_eq_trivial {w : GraphAgentInstance} {p : GraphAgentProgram}
    (env : (graphAgentSystem w p).Adv) (hb : ∀ v, env.board v = 0) :
    env = (⟨fun _ => 0, ()⟩ : AgentEnv (Fin w.n) ℕ Unit) := by
  change AgentEnv (Fin w.n) ℕ Unit at env
  obtain ⟨board, x⟩ := env
  have : board = fun _ => 0 := funext hb
  subst this
  rfl

/-- **A fault-free run of a silent program follows the step**, whatever the communication (hub
task 362: under `global` it follows the global step, which is the same for a silent program). -/
theorem execOk_noFaults_of_silent {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} (hp : p.Silent)
    (hf : axes.faults = .none) (hok : (partsOf axes goal).execOk axes w h e) :
    MobilityMatters.Common.NoFaults e := by
  cases hc : (communicationOf axes.communication).glob
  · exact execOk_noFaults hf hok hc
  · exact (noFaults_viewAs_of_silent hp true e).1 (execOk_noFaults_global hf hok hc)

/-- **B2, determinism.**  Under `sync` timing, without faults and with nodes without
memory, an execution the axes admit from the initial configuration is the fully
synchronous run of the program. -/
theorem sync_exec_eq_run (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hmem : axes.nodeMemory = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (e : GraphAgentExecution a w) (hT : (partsOf axes goal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes goal).initialConf w a.program h)
    (hok : (partsOf axes goal).execOk axes w h e) :
    ∀ t, e.conf t = graphAgentRun w a.program ((partsOf axes goal).initialConf w a.program h) t := by
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [hsync] at hT'; exact hT'
  have hnf : MobilityMatters.Common.NoFaults e := execOk_noFaults hfault hok hc
  have hboard : ∀ t v, (e.adv t).board v = 0 :=
    hok.2.1 (by
      show (nodeMemoryOf axes.nodeMemory).isNone
      rw [nodeMemoryOf_isNone]; exact hmem)
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    funext i
    have hstep := hnf t i
    unfold RelaxedExecution.FollowsStep at hstep
    rw [hstep, hfs t, env_eq_trivial (e.adv t) (hboard t), ih]
    rfl

/-- **B2 for a silent program, under every communication** (hub task 362). -/
theorem sync_exec_eq_run_silent (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hmem : axes.nodeMemory = .none)
    (hp : a.program.Silent)
    (e : GraphAgentExecution a w) (hT : (partsOf axes goal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes goal).initialConf w a.program h)
    (hok : (partsOf axes goal).execOk axes w h e) :
    ∀ t, e.conf t = graphAgentRun w a.program ((partsOf axes goal).initialConf w a.program h) t := by
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [hsync] at hT'; exact hT'
  have hnf : MobilityMatters.Common.NoFaults e := execOk_noFaults_of_silent hp hfault hok
  have hboard : ∀ t v, (e.adv t).board v = 0 :=
    hok.2.1 (by
      show (nodeMemoryOf axes.nodeMemory).isNone
      rw [nodeMemoryOf_isNone]; exact hmem)
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    funext i
    have hstep := hnf t i
    unfold RelaxedExecution.FollowsStep at hstep
    rw [hstep, hfs t, env_eq_trivial (e.adv t) (hboard t), ih]
    rfl

/-- The fully synchronous run, as an execution the axes admit (when they are `sync`,
fault-free and without node memory). -/
theorem syncExecution_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hc : (communicationOf axes.communication).glob = false := by decide) :
    let e := (graphAgentExecution w a.program
      ((partsOf axes goal).initialConf w a.program h)).toRelaxed
    (partsOf axes goal).timing.predicate e.sched ∧
      e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧
        (partsOf axes goal).execOk axes w h e := by
  intro e
  refine ⟨?_, rfl, ?_⟩
  · show (timingOf axes.timing).predicate e.sched
    rw [hsync]; intro t; rfl
  · refine (Parts.execOk_of_glob_false (partsOf axes goal) axes hc).2 ⟨?_, ?_, ?_, ?_⟩
    · show (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e
      rw [hfault]
      exact Execution.noFaults _
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb
      rw [partsOf_goal, goalOf_isBlackHole] at hb
      exact absurd hb hgoal

/-- The fully synchronous run of a **silent** program, as an execution the axes admit, under every
communication (hub task 362: a silent program takes the same step in the global view). -/
theorem syncExecution_admitted_silent (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hgoal : goal.family ≠ .blackHoleSearch) (hp : a.program.Silent) :
    let e := (graphAgentExecution w a.program
      ((partsOf axes goal).initialConf w a.program h)).toRelaxed
    (partsOf axes goal).timing.predicate e.sched ∧
      e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧
        (partsOf axes goal).execOk axes w h e := by
  cases hc : (communicationOf axes.communication).glob
  · exact syncExecution_admitted axes goal h hsync hfault hgoal hc
  intro e
  refine ⟨?_, rfl, ?_⟩
  · show (timingOf axes.timing).predicate e.sched
    rw [hsync]; intro t; rfl
  · refine (Parts.execOk_of_glob_true (partsOf axes goal) axes hc).2 ⟨?_, ?_, ?_, ?_⟩
    · show (faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible h e
      rw [hfault]
      exact (noFaults_viewAs_of_silent hp true e).2 (Execution.noFaults _)
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb
      rw [partsOf_goal, goalOf_isBlackHole] at hb
      exact absurd hb hgoal

/-- **B5, the time measure under `sync`.**  If the goal holds in the synchronous run in
some round, and in no round before `t₀`, then the time measure is at least `t₀`. -/
theorem instanceTime_ge_of_sync (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hmem : axes.nodeMemory = .none) (hgoal : goal.family ≠ .blackHoleSearch)
    (hcongr : ∀ (e e' : GraphAgentExecution a w) r,
      (∀ t, e.conf t = e'.conf t) → (partsOf axes goal).holdsAt e r →
        (partsOf axes goal).holdsAt e' r)
    (r₀ : ℕ)
    (hreach : (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed r₀)
    (t₀ : ℕ)
    (hlate : ∀ r < t₀, ¬ (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program
        ((partsOf axes goal).initialConf w a.program h)).toRelaxed r)
    (hc : (communicationOf axes.communication).glob = false := by decide) :
    t₀ ≤ leastTime ((partsOf axes goal).TimeBound axes a w) := by
  classical
  set E := (graphAgentExecution w a.program
    ((partsOf axes goal).initialConf w a.program h)).toRelaxed
  have hadm := syncExecution_admitted axes goal (a := a) h hsync hfault hgoal hc
  -- a uniform bound exists: `r₀`
  have hex : ∃ t : ℕ, (partsOf axes goal).TimeBound axes a w h t := by
    refine ⟨r₀, ?_⟩
    intro e hT h0 hok
    refine ⟨r₀, Nat.le_add_left _ _, ?_⟩
    apply hcongr E e r₀ _ hreach
    intro t
    rw [sync_exec_eq_run axes goal h hsync hfault hmem hc e hT h0 hok t]
    rfl
  -- every uniform bound is at least `t₀`
  have hge : ∀ t, (partsOf axes goal).TimeBound axes a w h t → t₀ ≤ t := by
    intro t ht
    obtain ⟨r, hr, hhold⟩ := ht E hadm.1 hadm.2.1 hadm.2.2
    have hd : execDelay E = 0 := execDelay_of_FSync E (by
      have : (timingOf axes.timing).predicate E.sched := hadm.1
      rw [hsync] at this; exact this)
    rw [hd, zero_add] at hr
    by_contra hlt
    exact hlate r (by omega) hhold
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hex]
  exact (Nat.le_find_iff hex t₀).mpr (fun m hm hbound => by
    have := hge m hbound; omega)

/-- **B5 for a silent program, under every communication** (hub task 362).  If the goal holds in the synchronous run in
some round, and in no round before `t₀`, then the time measure is at least `t₀`. -/
theorem instanceTime_ge_of_sync_silent (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (hsync : axes.timing = .sync) (hfault : axes.faults = .none)
    (hmem : axes.nodeMemory = .none) (hgoal : goal.family ≠ .blackHoleSearch)
    (hcongr : ∀ (e e' : GraphAgentExecution a w) r,
      (∀ t, e.conf t = e'.conf t) → (partsOf axes goal).holdsAt e r →
        (partsOf axes goal).holdsAt e' r)
    (r₀ : ℕ)
    (hreach : (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed r₀)
    (t₀ : ℕ)
    (hlate : ∀ r < t₀, ¬ (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program
        ((partsOf axes goal).initialConf w a.program h)).toRelaxed r)
    (hp : a.program.Silent) :
    t₀ ≤ leastTime ((partsOf axes goal).TimeBound axes a w) := by
  classical
  set E := (graphAgentExecution w a.program
    ((partsOf axes goal).initialConf w a.program h)).toRelaxed
  have hadm := syncExecution_admitted_silent axes goal (a := a) h hsync hfault hgoal hp
  -- a uniform bound exists: `r₀`
  have hex : ∃ t : ℕ, (partsOf axes goal).TimeBound axes a w h t := by
    refine ⟨r₀, ?_⟩
    intro e hT h0 hok
    refine ⟨r₀, Nat.le_add_left _ _, ?_⟩
    apply hcongr E e r₀ _ hreach
    intro t
    rw [sync_exec_eq_run_silent axes goal h hsync hfault hmem hp e hT h0 hok t]
    rfl
  -- every uniform bound is at least `t₀`
  have hge : ∀ t, (partsOf axes goal).TimeBound axes a w h t → t₀ ≤ t := by
    intro t ht
    obtain ⟨r, hr, hhold⟩ := ht E hadm.1 hadm.2.1 hadm.2.2
    have hd : execDelay E = 0 := execDelay_of_FSync E (by
      have : (timingOf axes.timing).predicate E.sched := hadm.1
      rw [hsync] at this; exact this)
    rw [hd, zero_add] at hr
    by_contra hlt
    exact hlate r (by omega) hhold
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hex]
  exact (Nat.le_find_iff hex t₀).mpr (fun m hm hbound => by
    have := hge m hbound; omega)

end MobilityMatters.Assemble.GraphAgents
