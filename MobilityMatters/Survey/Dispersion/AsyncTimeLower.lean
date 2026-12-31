module

public import MobilityMatters.Survey.Dispersion.RingTimeLowerLemmas
public import MobilityMatters.Survey.Dispersion.UniformTime
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Crash
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.StrongByzantine

@[expose] public section

/-!
# Dispersion needs `Ω(k)` rounds, under every timing (4 Nov 2026)

`RingTimeLower.time_lower` proves the bound for synchronous, fault-free variants, where the run
is unique.  Under the time convention of 4 Nov 2026 (`Framework.NeedsOmegaTime`: an algorithm
without a uniform time bound meets every time lower bound) the argument extends to
**asynchronous** timing: the fully synchronous execution is still one the axes admit (a fair
schedule), and any uniform bound on the time must cover it, so the time is at least the round
at which the synchronous run first disperses, `≥ k/2` on the rings of `RingTimeLower`.

| obligation | theorem |
|---|---|
| `lb_Kshemkalyani2019Efficient_async_0`: time `Ω(k)` | `obligation_lb_Kshemkalyani2019Efficient_async_0_generated` |
| `lb_Kshemkalyani2019Efficient_crash_0` (crash, budget 1) | `obligation_lb_Kshemkalyani2019Efficient_crash_0_generated` |
| `lb_Kshemkalyani2019Efficient_byzantine_0` (weakly Byzantine, budget 1) | `obligation_lb_Kshemkalyani2019Efficient_byzantine_0_generated` |
| `lb_Kshemkalyani2019Efficient_strong_byzantine_0` (strongly Byzantine, budget 1) | `obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_generated` |
| `lb_Italiano2022Directed_directed_0`, `_directed_hop_0` | moved 12 Nov 2026 to the directed engine: `DirectedModelRows` |

Every fault model: the run without a faulty agent is one the axes admit (`fullExecution_admitted`;
for weakly Byzantine agents it keeps every label, `round_label`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RingTimeLower
open Fin.CommRing

/-- A round keeps every agent's label (the label is read-only, `computeFixed`). -/
theorem round_label (w : GraphAgentInstance) (p : GraphAgentProgram) (c : GraphAgentConf w p)
    (i : Fin p.agents) : (graphAgentRound w p c i).1.2.label = (c i).1.2.label := by
  unfold graphAgentRound MobilityMatters.Common.step
  simp only [Set.mem_univ, ite_true]
  rfl

/-- **The fully synchronous run is admitted under every timing** (fault-free axes): it is
`FSYNC`, and its schedule is fair. -/
theorem fullExecution_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    let e := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
    (timingOf axes.timing).predicate e.sched ∧
      e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧ (partsOf axes goal).execOk axes w h e := by
  intro e
  have hnf : MobilityMatters.Common.NoFaults e := Execution.noFaults _
  have hsmall : MobilityMatters.Common.AtMostFaulty axes.crashes (∅ : Set (Fin a.program.agents)) :=
    ⟨Set.finite_empty, by simp⟩
  refine ⟨?_, rfl, ?_⟩
  · cases ht : axes.timing with
    | sync => intro t; rfl
    | async => intro i t; exact ⟨t, le_rfl, Set.mem_univ _⟩
  · refine (Parts.execOk_of_glob_false _ axes hcomm).2 ⟨?_, ?_, ?_, ?_⟩
    · show (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e
      cases hf : axes.faults with
      | none => exact hnf
      | crash =>
        exact ⟨⟨∅, fun _ => 0, fun t i _ => hnf t i, fun i hi => absurd hi (Set.notMem_empty i)⟩,
          hsmall, fun i hi => absurd hi (Set.notMem_empty i)⟩
      | weakByzantine =>
        refine ⟨∅, hsmall, fun t i _ => hnf t i, ?_, fun i hi => absurd hi (Set.notMem_empty i),
          fun _ i hi => absurd hi (Set.notMem_empty i)⟩
        intro t i
        induction t with
        | zero => rfl
        | succ t ih => exact (round_label w a.program _ i).trans ih
      | strongByzantine =>
        exact ⟨∅, hsmall, fun t i _ => hnf t i, fun i hi => absurd hi (Set.notMem_empty i),
          fun _ i hi => absurd hi (Set.notMem_empty i)⟩
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb
      rw [partsOf_goal, goalOf_isBlackHole] at hb
      exact absurd hb hgoal

/-- **Every uniform time bound covers the fully synchronous run**: if a bound exists and the
goal holds in that run in no round before `t₀`, the time is at least `t₀`. -/
theorem instanceTime_ge_of_full (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (hex : ∃ t : ℕ, (partsOf axes goal).TimeBound axes a w h t)
    (hadm : let e := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
      (timingOf axes.timing).predicate e.sched ∧
        e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧ (partsOf axes goal).execOk axes w h e)
    (t₀ : ℕ)
    (hlate : ∀ r < t₀, ¬ (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed r) :
    t₀ ≤ leastTime ((partsOf axes goal).TimeBound axes a w) := by
  classical
  set E := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
  have hge : ∀ t, (partsOf axes goal).TimeBound axes a w h t → t₀ ≤ t := by
    intro t ht
    obtain ⟨r, hr, hhold⟩ := ht E hadm.1 hadm.2.1 hadm.2.2
    have hd : execDelay E = 0 := execDelay_of_FSync E (fun _ => rfl)
    rw [hd, zero_add] at hr
    by_contra hlt
    exact hlate r (by omega) hhold
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hex]
  exact (Nat.le_find_iff hex t₀).mpr (fun m hm hbound => by
    have := hge m hbound; omega)


/-- **Every epoch bound covers the fully synchronous run** (12 Nov 2026, item 39): on that run an
epoch is a round (`epochsBy_fsync`), so the time in epochs is at least the round at which the
goal first holds there. -/
theorem epochInstanceTime_ge_of_full (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (hex : ∃ t : ℕ, (partsOf axes goal).EpochTimeBound axes a w h t)
    (hadm : let e := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
      (timingOf axes.timing).predicate e.sched ∧
        e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧ (partsOf axes goal).execOk axes w h e)
    (t₀ : ℕ)
    (hlate : ∀ r < t₀, ¬ (partsOf axes goal).holdsAt
      (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed r) :
    t₀ ≤ leastTime ((partsOf axes goal).EpochTimeBound axes a w) := by
  classical
  set E := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
  haveI : Nonempty (Fin a.program.agents) := ⟨⟨0, a.program.hagents⟩⟩
  have hge : ∀ t, (partsOf axes goal).EpochTimeBound axes a w h t → t₀ ≤ t := by
    intro t ht
    obtain ⟨r, hr, hhold⟩ := ht E hadm.1 hadm.2.1 hadm.2.2 t
      ((epochsBy_fsync E.sched (fun _ => rfl) t t).2 le_rfl)
    by_contra hlt
    exact hlate r (by omega) hhold
  exact hge _ (leastTime_spec h hex)
/-- The ring instance is well formed whatever the faults (all its agents are good). -/
theorem ringInst_ok' (axes : GraphAgentAxes) (m k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ m + 3)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (ringInst m k hk) := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := m + 2)
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all axes.graphSize _, by rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · rw [hc]; exact ⟨hk, hkn⟩
  · rw [hi]
    intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · refine ⟨hk, le_rfl, fun _ => rfl⟩
  · rcases hin with h | h <;> rw [h]
    · trivial
    · intro a b; rfl
  · rcases ht with h | h <;> rw [h]
    · exact hconn
    · refine ⟨hconn, ?_⟩
      intro v
      exact SimpleGraph.cycleGraph_degree_three_le
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · rw [hteam]; exact hk

/-- The dispersion lower bound for `compose axes familyGoal false (partsOf axes familyGoal)`, under every timing and every
fault model, in the time convention of `NeedsOmegaTime`: the
fault-free run is one of the executions the axes admit (no agent is faulty in it). -/
theorem time_lower_any_uniform (axes : GraphAgentAxes) {epochs : Bool}
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous)
    (hglob : (communicationOf axes.communication).glob = false) :
    ∀ alg : (compose axes familyGoal epochs (partsOf axes familyGoal)).Algo,
      (∀ w, (compose axes familyGoal epochs (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal epochs (partsOf axes familyGoal)).Solves alg w) →
      ∀ N : ℕ, ∃ w, (compose axes familyGoal epochs (partsOf axes familyGoal)).admits alg w ∧
        (compose axes familyGoal epochs (partsOf axes familyGoal)).size w ≥ N ∧
        (¬ (compose axes familyGoal epochs (partsOf axes familyGoal)).timeBounded alg w ∨
          (compose axes familyGoal epochs (partsOf axes familyGoal)).team w ≤ 2 * (compose axes familyGoal epochs (partsOf axes familyGoal)).time alg w + 2) := by
  classical
  intro alg hsol N
  set k := alg.1.program.agents with hkdef
  have hk : 1 ≤ k := alg.1.program.hagents
  let m := N + k
  let w := ringInst m k hk
  have hadm : (compose axes familyGoal epochs (partsOf axes familyGoal)).admits alg w :=
    ⟨rfl, ringInst_ok' axes m k hk (by omega) hc hi hin ht hteam hnode⟩
  refine ⟨w, hadm, ?_, ?_⟩
  · change m + 3 ≥ N; omega
  · by_cases hbd : (compose axes familyGoal epochs (partsOf axes familyGoal)).timeBounded alg w
    swap
    · exact Or.inl hbd
    refine Or.inr ?_
    have h : alg.1.program.agents = w.team := rfl
    have hS := hsol w hadm
    change (partsOf axes familyGoal).graphTask axes alg.1 w
      (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
    set E := (graphAgentExecution w alg.1.program ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
    have hadmE := fullExecution_admitted axes familyGoal (a := alg.1) h (by decide) hglob
    have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
    change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
    obtain ⟨T, hdT, hstay⟩ := hread
    have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
      intro a
      simp [goodTeam, goodTeamOf, w, ringInst]
      exact a.isLt
    -- the goal, read in a round
    have hholds_iff : ∀ (e : GraphAgentExecution alg.1 w) r,
        (partsOf axes familyGoal).holdsAt e r ↔
          ((∀ a b, a ≠ b → agentPosition e r a ≠ agentPosition e r b) ∧
            ∀ t' ≥ r, ∀ a, agentPosition e t' a = agentPosition e r a) := by
      intro e r
      change ((∀ a b, a ∈ goodTeamOf (p := alg.1.program) (w := w) →
          b ∈ goodTeamOf (p := alg.1.program) (w := w) → a ≠ b →
            agentPosition e r a ≠ agentPosition e r b) ∧
          ∀ t' ≥ r, ∀ a ∈ goodTeamOf (p := alg.1.program) (w := w),
            agentPosition e t' a = agentPosition e r a) ↔ _
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b hab => h1 a b (hgood a) (hgood b) hab,
          fun t' ht' a => h2 t' ht' a (hgood a)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b _ _ hab => h1 a b hab, fun t' ht' a _ => h2 t' ht' a⟩
    have hcongr : ∀ (e e' : GraphAgentExecution alg.1 w) r,
        (∀ t, e.conf t = e'.conf t) → (partsOf axes familyGoal).holdsAt e r →
          (partsOf axes familyGoal).holdsAt e' r := by
      intro e e' r hc he
      rw [hholds_iff] at he ⊢
      simpa only [agentPosition, hc] using he
    have hreach : (partsOf axes familyGoal).holdsAt E T := by
      rw [hholds_iff]
      exact ⟨fun a b hab => hdT a b (hgood a) (hgood b) hab,
        fun t' ht' a => hstay t' ht' a (hgood a)⟩
    have hlate : ∀ r < k / 2, ¬ (partsOf axes familyGoal).holdsAt E r := by
      intro r hr hhold
      rw [hholds_iff] at hhold
      have := card_le_of_dispersed axes alg.1.program m k hk h r hhold.1
      omega
    cases epochs with
    | false =>
      have hex : ∃ t, (partsOf axes familyGoal).TimeBound axes alg.1 w h t := by
        obtain ⟨h', t, ht⟩ := hbd
        exact ⟨t, ht⟩
      have hge := instanceTime_ge_of_full axes familyGoal alg.1 w h hex hadmE (k / 2) hlate
      change w.team ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
      change k ≤ _
      omega
    | true =>
      have hex : ∃ t, (partsOf axes familyGoal).EpochTimeBound axes alg.1 w h t := by
        obtain ⟨h', t, ht⟩ := hbd
        exact ⟨t, ht⟩
      have hge := epochInstanceTime_ge_of_full axes familyGoal alg.1 w h hex hadmE (k / 2) hlate
      change w.team ≤ 2 * leastTime ((partsOf axes familyGoal).EpochTimeBound axes alg.1 w) + 2
      change k ≤ _
      omega


/-- The dispersion lower bound for `compose axes familyGoal false (partsOf axes familyGoal)`, under every timing and every
fault model, in the shape `NeedsOmegaTime` (the constant `2` is the same for every algorithm:
`time_lower_any_uniform`). -/
theorem time_lower_any (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmegaTime (compose axes familyGoal false (partsOf axes familyGoal)) (fun w => (compose axes familyGoal false (partsOf axes familyGoal)).team w) :=
  fun alg hsol => ⟨2, by norm_num, time_lower_any_uniform axes hc hi hin ht hteam hnode hglob alg hsol⟩

/-- `time_lower_any_uniform` in the shape of `UniformTime`. -/
theorem any_uniformTimeLower (axes : GraphAgentAxes) {epochs : Bool}
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    UniformTime.UniformTimeLower axes familyGoal (fun w => (fun k : ℕ => k) w.team) epochs :=
  UniformTime.UniformTimeLower.of_sized_any 2 (by norm_num)
    (time_lower_any_uniform axes hc hi hin ht hteam hnode hglob)

/-- **Kshemkalyani–Ali 2019, the time lower bound, variant `async`, generated model** (one
program for every team, `NeedsOmegaTimeT` with the growth clause; 6 Nov 2026). -/
theorem obligation_lb_Kshemkalyani2019Efficient_async_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_async_0 model_async
      model_async_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_async_eq (fun k => k) UniformTime.grow_id
    (any_uniformTimeLower axes_async rfl rfl (Or.inl rfl) (Or.inl rfl) rfl)

/-- **Kshemkalyani–Ali 2019, the time lower bound, variant `crash`, generated model** (the
fault budget is `1`; the crash-free run is admitted). -/
theorem obligation_lb_Kshemkalyani2019Efficient_crash_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_crash_0 model_crash
      model_crash_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_crash_eq (fun k => k) UniformTime.grow_id
    (any_uniformTimeLower axes_crash rfl rfl (Or.inl rfl) (Or.inl rfl) rfl)

/-- **Kshemkalyani–Ali 2019, the time lower bound, variant `strong_byzantine`, generated
model** (the fault budget is `1`; the run without a Byzantine agent is admitted). -/
theorem obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0
      model_strong_byzantine model_strong_byzantine_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_strong_byzantine_eq (fun k => k)
    UniformTime.grow_id
    (any_uniformTimeLower axes_strong_byzantine rfl rfl (Or.inl rfl) (Or.inl rfl) rfl)

/-- **Kshemkalyani–Ali 2019, the time lower bound, variant `byzantine` (weakly Byzantine),
generated model** (the fault budget is `1`; the run without a Byzantine agent is admitted, and
it keeps every label). -/
theorem obligation_lb_Kshemkalyani2019Efficient_byzantine_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_byzantine_0 model_byzantine
      model_byzantine_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_byzantine_eq (fun k => k)
    UniformTime.grow_id
    (any_uniformTimeLower axes_byzantine rfl rfl (Or.inl rfl) (Or.inl rfl) rfl)

#print axioms obligation_lb_Kshemkalyani2019Efficient_async_0_generated
#print axioms obligation_lb_Kshemkalyani2019Efficient_byzantine_0_generated
#print axioms obligation_lb_Kshemkalyani2019Efficient_crash_0_generated
#print axioms obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_generated

end MobilityMatters.Survey.Dispersion.AsyncTimeLower
