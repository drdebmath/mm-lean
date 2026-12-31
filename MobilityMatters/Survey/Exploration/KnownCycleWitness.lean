module

public import MobilityMatters.Survey.Exploration.StopImpossibleParts
public import MobilityMatters.Assemble.GraphAgents.MemoryFacts

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# A nondegenerate instance for terminating exploration with known size

This module constructs the actual `GraphAgentProgram` and uses the assembled
Look--Compute--Move system and task.  On a cycle with `n` nodes, the agent has
`n` states, moves through port `0` on each activation until it has made `n - 1`
moves, and then terminates.  The proof is intended to cover every fair admitted
round execution, including schedules with arbitrary inactive rounds.
-/

namespace MobilityMatters.Survey.Exploration.KnownCycleWitness

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.StopImpossible
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open scoped Fin.CommRing

/-- The cycle-search program for a fixed cycle size `m + 3`. -/
def cycleProgram (m : ℕ) : GraphAgentProgram where
  agents := 1
  hagents := by omega
  states := m + 3
  hstates := by omega
  dataStates := 1
  hdata := by omega
  init := ⟨0, by omega⟩
  initLight := fun _ =>
    { mem := { entry := none, data := 0 }
      label := none }
  compute := fun D s snap =>
    if h : s.val < m + 2 then
      (⟨s.val + 1, by omega⟩, snap.own,
        if hD : 0 < D then .leave ⟨0, hD⟩ else .stay)
    else
      (s, snap.own, .terminate)

/-- The algorithm's output is unused by the exploration goal. -/
def cycleAlgorithm (m : ℕ) : GraphAgentAlgorithm where
  program := cycleProgram m
  output := fun _ => ⟨fun _ _ => { bfs := none, mst := none, flag := none, count := none }⟩

/-- The number of rounds in which the agent has been activated before round `t`. -/
noncomputable def activationCount {A : Type*} (i : A) (σ : RoundSchedule A) : ℕ → ℕ := by
  classical
  exact Nat.rec 0 (fun t c => c + if i ∈ σ t then 1 else 0)

@[simp] theorem activationCount_zero {A : Type*} (i : A) (σ : RoundSchedule A) :
    activationCount i σ 0 = 0 := rfl

@[simp] theorem activationCount_succ {A : Type*} (i : A) (σ : RoundSchedule A) (t : ℕ) :
    activationCount i σ (t + 1) = activationCount i σ t +
      if i ∈ σ t then 1 else 0 := by
  classical
  rfl

/-- `activationCount i σ` is monotone in the round: the activation count of `i` never decreases.
Proved by induction on `a ≤ b` using `activationCount_succ`.  Used in
`fair_activationCount_unbounded`, `cycle_run_explores_stop` and `cycle_run_selects_terminate`. -/
theorem activationCount_mono {A : Type*} (i : A) (σ : RoundSchedule A) :
    Monotone (activationCount i σ) := by
  classical
  intro a b hab
  induction hab with
  | refl => rfl
  | @step b hab ih =>
      rw [activationCount_succ]
      omega

/-- One round raises `activationCount i σ` by at most one: the count at `t + 1` is at most the count
at `t` plus `1`.  Used in `activationCount_reaches` to show no value is skipped. -/
theorem activationCount_le_succ {A : Type*} (i : A) (σ : RoundSchedule A) (t : ℕ) :
    activationCount i σ (t + 1) ≤ activationCount i σ t + 1 := by
  rw [activationCount_succ]
  split <;> omega

/-- Under a fair schedule `σ` (`hfair : σ.Fair`), the activation count of `i` is unbounded: for every
`k` there is a round `t` with `k ≤ activationCount i σ t`.  Proved by induction on `k`, using
fairness to find a later activation and `activationCount_mono`.  Used in
`cycle_run_explores_stop` and `cycle_run_selects_terminate`. -/
theorem fair_activationCount_unbounded {A : Type*} (i : A) (σ : RoundSchedule A)
    (hfair : σ.Fair) : ∀ k, ∃ t, k ≤ activationCount i σ t := by
  classical
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, htu, hu⟩ := hfair i t
      refine ⟨u + 1, ?_⟩
      have hm : activationCount i σ t ≤ activationCount i σ u :=
        activationCount_mono i σ htu
      simp only [activationCount_succ, hu, ↓reduceIte]
      omega

/-- Discrete intermediate value property: if `k ≤ activationCount i σ T`, then some round `t ≤ T`
has `activationCount i σ t = k` exactly.  Proved by induction on `T` with
`activationCount_le_succ`.  Used in `cycle_run_explores_stop` to find the round at which the
agent stands on a given node. -/
theorem activationCount_reaches {A : Type*} (i : A) (σ : RoundSchedule A) {T k : ℕ}
    (hk : k ≤ activationCount i σ T) : ∃ t ≤ T, activationCount i σ t = k := by
  classical
  induction T with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simp only [activationCount_zero] at hk ⊢
      omega
  | succ T ih =>
      by_cases hprev : k ≤ activationCount i σ T
      · obtain ⟨t, ht, hcount⟩ := ih hprev
        exact ⟨t, by omega, hcount⟩
      · have hlt : activationCount i σ T < k := by omega
        have hstep := activationCount_le_succ i σ T
        have htarget : activationCount i σ (T + 1) = k := by omega
        exact ⟨T + 1, le_rfl, htarget⟩

/-- An activation increments the state and moves through port `0` until the
last new node has been reached.  Once there, both state and node stay fixed. -/
theorem cycle_active_step (m : ℕ)
    (e : Common.RelaxedExecution
      (graphAgentSystem (cycInst m 1 le_rfl) (cycleProgram m))
      ((cycleProgram m).toAlgorithm (cycInst m 1 le_rfl)))
    (t : ℕ) (i : Fin (cycleProgram m).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t)
    (hpos : (e.conf t i).1.1 = (((e.conf t i).2.val : ℤ) : Fin (m + 3))) :
    (e.conf (t + 1) i).2.val = min ((e.conf t i).2.val + 1) (m + 2) ∧
      (e.conf (t + 1) i).1.1 = (((e.conf (t + 1) i).2.val : ℤ) : Fin (m + 3)) := by
  let p := cycleProgram m
  let w := cycInst m 1 le_rfl
  let c := e.conf t
  let s := (c i).2
  let view := (graphAgentSystem w p).look (e.adv t) (fun j => (c j).1) i
  have hsbound : s.val ≤ m + 2 := by
    have hslt : s.val < m + 3 := s.isLt
    omega
  by_cases h : s.val < m + 2
  · have hstate : (e.conf (t + 1) i).2.val = s.val + 1 := by
      calc
        (e.conf (t + 1) i).2.val =
            (Common.step (graphAgentSystem w p) (p.toAlgorithm w)
              (e.sched t) (e.adv t) c i).2.val := congrArg (fun x => x.2.val) hf
        _ = ((p.toAlgorithm w).compute s view).1.val :=
          congrArg Fin.val (Common.step_active (graphAgentSystem w p)
            (p.toAlgorithm w) (e.sched t) (e.adv t) c ha)
        _ = s.val + 1 := by
          simp [p, w, GraphAgentProgram.toAlgorithm,
            GraphAgentProgram.computeFixed, cycleProgram, cycInst, h]
    have hact : ((p.toAlgorithm w).compute s view).2.2 =
        .leave (0 : Fin 2) := by
      simp [p, w, GraphAgentProgram.toAlgorithm,
        GraphAgentProgram.computeFixed, cycleProgram, cycInst, h]
      rfl
    have hmove : (graphAgentSystem w p).move (e.adv t) (fun j => (c j).1) i
        (.leave (0 : Fin 2)) = (((s.val + 1 : ℕ) : ℤ) : Fin (m + 3)) := by
      calc
        _ = (((s.val : ℤ) + delta (.leave (0 : Fin 2)) : ℤ) : Fin (m + 3)) :=
          move_cyc m p (fun j => (c j).1) (e.adv t) i (s.val : ℤ)
            (by simpa [c, s, p, w, graphAgentSystem, labelledAgentSystem,
                cycleAlgorithm, cycInst] using hpos) _
        _ = (((s.val + 1 : ℕ) : ℤ) : Fin (m + 3)) := by simp [delta]
    have hposition : (e.conf (t + 1) i).1.1 = (((s.val + 1 : ℕ) : ℤ) : Fin (m + 3)) := by
      rw [hf]
      rw [Common.step_active_position (graphAgentSystem w p)
        (p.toAlgorithm w) (e.sched t) (e.adv t) c ha]
      rw [hact]
      exact hmove
    constructor
    · rw [hstate]
      change s.val + 1 = min (s.val + 1) (m + 2)
      omega
    · rw [hposition, hstate]
  · have hcap : s.val = m + 2 := by omega
    have hstate : (e.conf (t + 1) i).2.val = s.val := by
      calc
        (e.conf (t + 1) i).2.val =
            (Common.step (graphAgentSystem w p) (p.toAlgorithm w)
              (e.sched t) (e.adv t) c i).2.val := congrArg (fun x => x.2.val) hf
        _ = ((p.toAlgorithm w).compute s view).1.val :=
          congrArg Fin.val (Common.step_active (graphAgentSystem w p)
            (p.toAlgorithm w) (e.sched t) (e.adv t) c ha)
        _ = s.val := by
          simp [p, w, GraphAgentProgram.toAlgorithm,
            GraphAgentProgram.computeFixed, cycleProgram, cycInst, h]
    have hact : ((p.toAlgorithm w).compute s view).2.2 = .terminate := by
      simp [p, w, GraphAgentProgram.toAlgorithm,
        GraphAgentProgram.computeFixed, cycleProgram, cycInst, h]
      rfl
    have hposition : (e.conf (t + 1) i).1.1 = (c i).1.1 := by
      rw [hf]
      rw [Common.step_active_position (graphAgentSystem w p)
        (p.toAlgorithm w) (e.sched t) (e.adv t) c ha]
      rw [hact]
      rfl
    constructor
    · rw [hstate]
      change s.val = min (s.val + 1) (m + 2)
      omega
    · rw [hposition, hstate]
      exact hpos

/-- The state and node are determined by the number of activations, regardless of
the number and placement of inactive rounds. -/
theorem cycle_run_rank (m : ℕ)
    (e : Common.RelaxedExecution
      (graphAgentSystem (cycInst m 1 le_rfl) (cycleProgram m))
      ((cycleProgram m).toAlgorithm (cycInst m 1 le_rfl)))
    (h : (cycleProgram m).agents = (cycInst m 1 le_rfl).team)
    (h0 : e.conf 0 = parts_stop.initialConf (cycInst m 1 le_rfl) (cycleProgram m) h)
    (i : Fin (cycleProgram m).agents)
    (hf : ∀ t, e.FollowsStep t i) (t : ℕ) :
    (e.conf t i).2.val = min (activationCount i e.sched t) (m + 2) ∧
      (e.conf t i).1.1 = (((e.conf t i).2.val : ℤ) : Fin (m + 3)) := by
  induction t with
  | zero =>
      rw [h0]
      constructor
      · simp [Compose.Parts.initialConf, cycleProgram, activationCount]
      · simp [Compose.Parts.initialConf, cycleProgram, cycInst]
        rfl
  | succ t ih =>
      by_cases ha : i ∈ e.sched t
      · have hstep := cycle_active_step m e t i (hf t) ha ih.2
        have hnum : (e.conf (t + 1) i).2.val =
            min (activationCount i e.sched (t + 1)) (m + 2) := by
          rw [hstep.1, ih.1]
          simp only [activationCount_succ, ha, ↓reduceIte]
          omega
        exact ⟨hnum, hstep.2⟩
      · have hsame := Common.RelaxedExecution.inactive_unchanged (hf t) ha
        rw [hsame]
        simpa [activationCount_succ, ha] using ih

/-- Every fair execution of the cycle program covers the cycle and then stays at
its last new node. -/
theorem cycle_run_explores_stop (m : ℕ)
    (e : Common.RelaxedExecution
      (graphAgentSystem (cycInst m 1 le_rfl) (cycleProgram m))
      ((cycleProgram m).toAlgorithm (cycInst m 1 le_rfl)))
    (h : (cycleProgram m).agents = (cycInst m 1 le_rfl).team)
    (h0 : e.conf 0 = parts_stop.initialConf (cycInst m 1 le_rfl) (cycleProgram m) h)
    (hfair : e.sched.Fair)
    (i : Fin (cycleProgram m).agents)
    (hf : ∀ t, e.FollowsStep t i) :
    ExploreStop (fun t => (e.conf t i).1.1) := by
  obtain ⟨T, hT⟩ := fair_activationCount_unbounded i e.sched hfair (m + 2)
  refine ⟨T, ?_, ?_⟩
  · intro v
    have hv : v.val ≤ m + 2 := by
      have hlt : v.val < m + 3 := by simpa [cycInst] using v.isLt
      omega
    obtain ⟨t, ht, hcount⟩ :=
      activationCount_reaches i e.sched (T := T) (k := v.val) (by omega)
    have hpos := (cycle_run_rank m e h h0 i hf t).2
    have hnum := (cycle_run_rank m e h h0 i hf t).1
    have hrank : min (activationCount i e.sched t) (m + 2) = v.val := by
      rw [hcount]
      omega
    rw [hnum, hrank] at hpos
    have hcast : (((v.val : ℤ) : Fin (m + 3))) = v := by
      apply Fin.ext
      simp
      exact hv
    exact ⟨t, ht, hpos.trans hcast⟩
  · intro t ht
    have hcount : m + 2 ≤ activationCount i e.sched t :=
      le_trans hT (activationCount_mono i e.sched ht)
    have hposT := (cycle_run_rank m e h h0 i hf T).2
    have hnumT := (cycle_run_rank m e h h0 i hf T).1
    have hpost := (cycle_run_rank m e h h0 i hf t).2
    have hnumt := (cycle_run_rank m e h h0 i hf t).1
    have hminT : min (activationCount i e.sched T) (m + 2) = m + 2 := by omega
    have hmint : min (activationCount i e.sched t) (m + 2) = m + 2 := by omega
    rw [hnumT, hminT] at hposT
    rw [hnumt, hmint] at hpost
    exact hpost.trans hposT.symm

/-- For this fixed program, a fair initialized execution actually selects
`terminate` on an activation after coverage.  At every later round the computed
`terminate` action and the position remain unchanged.  This is not a persistent
halt flag: the assembled system still allows subsequent activations. -/
theorem cycle_run_selects_terminate (m : ℕ)
    (e : Common.RelaxedExecution
      (graphAgentSystem (cycInst m 1 le_rfl) (cycleProgram m))
      ((cycleProgram m).toAlgorithm (cycInst m 1 le_rfl)))
    (h : (cycleProgram m).agents = (cycInst m 1 le_rfl).team)
    (h0 : e.conf 0 = parts_stop.initialConf (cycInst m 1 le_rfl) (cycleProgram m) h)
    (hfair : e.sched.Fair)
    (i : Fin (cycleProgram m).agents)
    (hf : ∀ t, e.FollowsStep t i) :
    ∃ T, i ∈ e.sched T ∧
      (∀ v, ∃ t ≤ T, (e.conf t i).1.1 = v) ∧
      (∀ t, T ≤ t →
        (((cycleProgram m).toAlgorithm (cycInst m 1 le_rfl)).compute
          (e.conf t i).2
          ((graphAgentSystem (cycInst m 1 le_rfl) (cycleProgram m)).look
            (e.adv t) (fun j => (e.conf t j).1) i)).2.2 = .terminate) ∧
      (∀ t, T ≤ t → (e.conf t i).1.1 = (e.conf T i).1.1) := by
  obtain ⟨S, hcover, hstay⟩ := cycle_run_explores_stop m e h h0 hfair i hf
  obtain ⟨U, hU⟩ := fair_activationCount_unbounded i e.sched hfair (m + 2)
  obtain ⟨T, hT, ha⟩ := hfair i (max S U)
  have hST : S ≤ T := le_trans (le_max_left _ _) hT
  have hUT : U ≤ T := le_trans (le_max_right _ _) hT
  refine ⟨T, ha, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨t, ht, hv⟩ := hcover v
    exact ⟨t, le_trans ht hST, hv⟩
  · intro t ht
    have hc : m + 2 ≤ activationCount i e.sched t :=
      le_trans hU (activationCount_mono i e.sched (le_trans hUT ht))
    have hs := (cycle_run_rank m e h h0 i hf t).1
    have hs' : (e.conf t i).2.val = m + 2 := by omega
    simp [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed,
      cycleProgram, cycInst, hs']
    rfl
  · intro t ht
    exact (hstay t (le_trans hST ht)).trans (hstay T hST).symm

/-- The program reads only its own state and memory. -/
theorem cycleProgram_silent (m : ℕ) : (cycleProgram m).Silent := by
  intro D s snap
  rfl

/-- The raw program is admissible in the stopping model. -/
theorem cycleProgram_admissible (m : ℕ) :
    parts_stop.communication.isNone → (cycleProgram m).Silent :=
  fun _ => cycleProgram_silent m

/-- The assembled algorithm built from the cycle-search program. -/
noncomputable def cycleStopAlgorithm (m : ℕ) : model_stop.Algo :=
  ⟨cycleAlgorithm m, cycleProgram_admissible m⟩

/-- A concrete nondegenerate solved instance of the assembled stopping model.
The quantifier ranges over every admitted fair relaxed execution. -/
theorem cycleAlgorithm_solves_stop_instance (m : ℕ) :
    model_stop.Solves (cycleStopAlgorithm m) (cycInst m 1 le_rfl) := by
  change parts_stop.graphTask axes_stop (cycleAlgorithm m) (cycInst m 1 le_rfl)
    (fun e => parts_stop.read (cycleAlgorithm m)
      (cycInst m 1 le_rfl) e)
  refine ⟨rfl, ⟨cycleProgram_admissible m, ?_⟩, ?_, ?_, ?_⟩
  · exact Compose.Parts.regBoundedOn_of_regBits_zero parts_stop axes_stop _ _ (fun _ => rfl)
  · intro _
    rfl
  · intro h
    exact absurd h (by decide)
  · intro h e htiming h0 hok
    let i : Fin (cycleProgram m).agents := ⟨0, by simp [cycleProgram]⟩
    have hgood : i ∈ goodTeamOf (p := cycleProgram m)
        (w := cycInst m 1 le_rfl) := by
      change i ∈ Finset.univ.filter (fun j => j.val < (cycInst m 1 le_rfl).goodCount)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        by simpa [cycInst, cycleProgram] using i.isLt⟩
    have hf : ∀ t, e.FollowsStep t i :=
      by
        obtain ⟨F, _, hfol, hgoodF, -⟩ := hok.1
        exact fun t => hfol t i (fun hi => hgoodF i hi hgood)
    have hfair : e.sched.Fair := htiming
    have hstop := cycle_run_explores_stop m e h h0 hfair i hf
    change ExploreStop (fun t => (e.conf t i).1.1)
    exact hstop

end MobilityMatters.Survey.Exploration.KnownCycleWitness
