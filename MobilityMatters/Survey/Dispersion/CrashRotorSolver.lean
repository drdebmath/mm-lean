module

public import MobilityMatters.Survey.Dispersion.CrashRotorRun
public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Survey.Dispersion.GridFaultTimeLower
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# A uniform crash-tolerant dispersion program in the generated crash models (6 Nov 2026)

`CrashRotor.crashProgram` (the parity rotor-router of `CrashRotor.lean`) is **one index-free
program** (`UniformGraphAlgorithm`) that meets the goal of the family `dispersion` on **every
admitted instance of every team** of the generated model of each variant with unique labels,
`k ≤ n`, a connected topology, a communication model that lets the agents read each other,
**crash faults with a budget of at most one** and the **synchronous** scheduler
(`crash_meets`).  The goal read by the engine for a variant with faults is `GoodDisperses`:
the good agents (never crashed, `ExecOk`) end on pairwise distinct nodes and stay there; a good
agent may share its node with the crashed one.

The engine runs are runs of the abstract `CrashRun` (`toCrashRun`): the crash data of the
execution (`CrashData`: the crashed agent follows the program until its crash round and is
frozen afterwards) is the crash of the abstract run; `CrashRun.disperses` gives the dispersion
of the correct agents, hence of the good ones.

The per-variant theorems `solver_crash`, `solver_crash_grid`, `solver_crash_grid_oriented` are
the **non-vacuity witnesses** of the time lower bounds over the generated crash models
(`NeedsOmegaTimeT` speaks of the programs that meet the goal on every admitted instance);
`obligation_lb_…_nonvacuous` pairs each generated discharge with its witness.
-/

namespace MobilityMatters.Survey.Dispersion.CrashRotorSolver

open Classical
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CrashRotor
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj)
open MobilityMatters.Survey.Dispersion.EngineMask

/-! ## The engine run is a `CrashRun` -/

section bridge

variable {w : GraphAgentInstance} {k : ℕ}

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := crashProgram.runProgram k

/-- The position of an agent in an engine run. -/
def ePos (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1

/-- The memory of an agent in an engine run. -/
def eLt (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : CMem w.D := (e.conf t i).1.2

/-- The view of an agent in an engine run. -/
noncomputable def eView
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) :
    AgentSnap (Fin (P k).agents) (CMem w.D) (Fin w.D) ℕ ℕ :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i

/-- The memories of the co-located agents, as the uniform view shows them. -/
noncomputable def eO (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : Multiset (CMem w.D) :=
  (collapseView (eView e t i)).others

/-- A memory `m` is among the memories `eO e t i` seen by agent `i` at round `t` exactly when some
other agent `a ≠ i` sits on the same node as `i` and has memory `m`. It supplies the field `hO`
of the abstract `CrashRun` built in `toCrashRun`. -/
theorem mem_eO (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) (m : CMem w.D) :
    m ∈ eO e t i ↔ ∃ a, a ≠ i ∧ ePos e t a = ePos e t i ∧ eLt e t a = m := by
  unfold eO collapseView
  simp only [Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and, id]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, hx⟩
    rw [hx] at ha
    exact ⟨a, (GraphFacts.look_others_some (P k) _ _ i a m).1 ha⟩
  · rintro ⟨a, h⟩
    exact ⟨_, ⟨a, (GraphFacts.look_others_some (P k) _ _ i a m).2 h⟩, rfl⟩

/-- Overwriting the label of a memory `m` with its own label `l = m.label` changes nothing. Used in
`engine_step` to discard the label update of the engine step, since `crule` keeps the label. -/
theorem clight_with_label (m : CMem w.D) (l : Option ℕ) (h : m.label = l) :
    ({ m with label := l } : CMem w.D) = m := by
  cases m; cases h; rfl

/-- **One engine round of an agent that follows the program.** -/
theorem engine_step
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = moveTo (maskG w.G) (ePos e t i)
        (crule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i = (crule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).1 := by
  unfold RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (crule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).2,
        ({ (crule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).1 with
          label := (eLt e t i).label } : CMem w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = _
    rw [hs, UniformRotorSolver.sys_move]
    rfl
  · change (e.conf (t + 1) i).1.2 = _
    rw [hs]
    exact clight_with_label _ _ (crule_label _ _ _ _)

end bridge

/-- **The run of an admitted instance, under the synchronous scheduler and with at most one
crash, is a `CrashRun`.** -/
noncomputable def toCrashRun (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hconn : w.H.Connected) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (hsync : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (d : CrashData e) (hsub : d.crashed.Subsingleton) : CrashRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  lt := eLt e
  O := eO e
  hO := mem_eO e
  crashed := d.crashed
  hsub := hsub
  tc := d.crashAt
  hstep := by
    intro t i hf
    refine engine_step e t i ?_ (by rw [hsync t]; trivial)
    by_cases hi : i ∈ d.crashed
    · exact (d.crashes i hi).1 t (hf.resolve_left (not_not.2 hi))
    · exact d.correct t i hi
  hfrozen := by
    intro t i hi ht
    have := (d.crashes i hi).2 t ht
    exact ⟨congrArg (fun c => c.1.1) this, congrArg (fun c => c.1.2) this⟩
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := by
      have : (idsOf axes.ids).admits w.labels := hw.2.1
      rw [hids] at this; exact this
    exact Fin.cast_injective h (hu hab)
  hlab0 := by
    intro i
    unfold eLt; rw [h0]
    simp [Parts.initialConf, partsOf, hids, idsOf, Assumptions.Model.Ids.Unique.meaning]
  hinit := by
    intro i
    unfold eLt; rw [h0]
    rfl
  hkn := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  hconn := UniformRotorSolver.padj_of_connected_mask w hconn

/-- **The uniform crash-tolerant program solves every admitted instance** of the generated
model of a variant with unique labels, `k ≤ n`, a connected topology, readable co-located
agents, crash faults with a budget of at most one, and the synchronous scheduler. -/
theorem crash_meets (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .crash) (hbud : axes.crashes ≤ 1) (hsync : axes.timing = .sync)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ u : (composeT axes familyGoal false (partsOf axes familyGoal)).Algo,
      ∀ w, (composeT axes familyGoal false (partsOf axes familyGoal)).admits u w →
        (composeT axes familyGoal false (partsOf axes familyGoal)).Solves u w := by
  rw [UniformTime.assembleT_eq_uniform axes familyGoal hknow]
  have hadm : (partsOf axes familyGoal).uniformAdmissible crashProgram :=
    fun hc => crashProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)
  refine ⟨⟨crashProgram, hadm⟩, fun w hw => ?_⟩
  have hw' : (partsOf axes familyGoal).instanceOk axes w := (composeU_admits _ _ _ _ _ _).1 hw
  have hconn : w.H.Connected := hw'.2.2.2.2.2.2.1 htop
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      ⟨crashProgram, hadm⟩ () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent crashProgram hadm w.team,
    (partsOf axes familyGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsync] at htime'; exact htime'
  obtain ⟨d, hat, hgood⟩ : ∃ d : CrashData e, AtMostFaulty axes.crashes d.crashed ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := (P w.team)) (w := w) := by
    have hok1 : (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e :=
      ((Parts.execOk_of_glob_false _ axes hglob).1 hok).1
    rw [hf] at hok1; exact hok1
  have hsub : d.crashed.Subsingleton := by
    obtain ⟨hfin, hcard⟩ := hat
    have : d.crashed.ncard ≤ 1 := le_trans hcard hbud
    intro a ha b hb
    exact (Set.ncard_le_one hfin).1 this a ha b hb
  let R := toCrashRun axes w hids hcount hconn hw' h e hs h0 d hsub
  obtain ⟨T, hdist, hstay⟩ := R.disperses
  exact ⟨T, fun a b ha hb hab => hdist a b (fun hc => hgood a hc ha) (fun hc => hgood b hc hb) hab,
    fun t ht a ha => hstay t ht a (fun hc => hgood a hc ha)⟩

/-! ## The crash variants -/

/-- Witness for the generated model `model_crash`: some algorithm solves every instance it is admitted
on, obtained from `crash_meets` for `axes_crash`. It is the second component of
`obligation_lb_Kshemkalyani2019Efficient_crash_0_nonvacuous`. -/
theorem solver_crash :
    ∃ u : model_crash.Algo, ∀ w, model_crash.admits u w → model_crash.Solves u w :=
  crash_meets axes_crash (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

/-- Witness for the generated model `model_crash_grid`: some algorithm solves every instance it is
admitted on, obtained from `crash_meets` for `axes_crash_grid`. It is the second component of
`obligation_lb_Kshemkalyani2020Grids_crash_grid_0_nonvacuous`. -/
theorem solver_crash_grid :
    ∃ u : model_crash_grid.Algo, ∀ w, model_crash_grid.admits u w → model_crash_grid.Solves u w :=
  crash_meets axes_crash_grid (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

/-- Witness for the generated model `model_crash_grid_oriented`: some algorithm solves every instance
it is admitted on, obtained from `crash_meets` for `axes_crash_grid_oriented`. It is the second
component of `obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_nonvacuous`. -/
theorem solver_crash_grid_oriented :
    ∃ u : model_crash_grid_oriented.Algo,
      ∀ w, model_crash_grid_oriented.admits u w → model_crash_grid_oriented.Solves u w :=
  crash_meets axes_crash_grid_oriented (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

/-! ## The three crash rows, with their non-vacuity witnesses -/

/-- Row `crash_0` (`Ω(k)` rounds, [Kshemkalyani2019Efficient]), with its non-vacuity witness:
the parity rotor-router disperses every admitted instance of `model_crash`. -/
theorem obligation_lb_Kshemkalyani2019Efficient_crash_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_crash_0 model_crash
        model_crash_assumptions ∧
      ∃ u : model_crash.Algo, ∀ w, model_crash.admits u w → model_crash.Solves u w :=
  ⟨AsyncTimeLower.obligation_lb_Kshemkalyani2019Efficient_crash_0_generated, solver_crash⟩

/-- Row `crash_grid_0` (`Ω(√k)` rounds, [Kshemkalyani2020Grids]), with its non-vacuity
witness. -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_0 model_crash_grid
        model_crash_grid_assumptions ∧
      ∃ u : model_crash_grid.Algo, ∀ w, model_crash_grid.admits u w → model_crash_grid.Solves u w :=
  ⟨GridFaultTimeLower.obligation_lb_Kshemkalyani2020Grids_crash_grid_0_generated,
    solver_crash_grid⟩

/-- Row `crash_grid_oriented_0` (`Ω(√k)` rounds, [Kshemkalyani2020Grids]), with its
non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0
        model_crash_grid_oriented model_crash_grid_oriented_assumptions ∧
      ∃ u : model_crash_grid_oriented.Algo,
        ∀ w, model_crash_grid_oriented.admits u w → model_crash_grid_oriented.Solves u w :=
  ⟨GridFaultTimeLower.obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_generated,
    solver_crash_grid_oriented⟩

#print axioms solver_crash
#print axioms solver_crash_grid
#print axioms solver_crash_grid_oriented
#print axioms obligation_lb_Kshemkalyani2019Efficient_crash_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_nonvacuous

end MobilityMatters.Survey.Dispersion.CrashRotorSolver
