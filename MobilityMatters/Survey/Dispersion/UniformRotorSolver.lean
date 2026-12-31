module

public import MobilityMatters.Survey.Dispersion.UniformRotorRun
public import MobilityMatters.Survey.Dispersion.UniformTime
public import MobilityMatters.Survey.Dispersion.Models.Tree
public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Survey.Dispersion.Models.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# A uniform dispersion program in the generated models (6 Nov 2026)

`UniformRotor.rotorProgram` (the handshake rotor-router of `UniformRotor.lean`) is **one
index-free program** (`UniformGraphAlgorithm`) that meets the goal of the family `dispersion`
on **every admitted instance of every team** of the generated model of each variant with
unique labels, `k ≤ n`, a connected topology, a communication model that lets the agents
read each other through the co-located view (`local`, `h-hop`; not `global`, which the
`hglob` hypothesis excludes), no faults, and a synchronous or fair asynchronous scheduler
(`rotor_meets`).

The engine runs are runs of the abstract `RotorRun` (`toRotorRun`): the positions and
memories of the configuration, the schedule of the execution, and the memories of the
co-located agents that the uniform view (`collapseView`) shows; the abstract theorem
`RotorRun.disperses` gives the dispersion.

The per-variant theorems `solver_<variant>` are the **non-vacuity witnesses** of the time
lower bounds over the generated models (`NeedsOmegaTimeT` speaks of the programs that meet the
goal on every admitted instance): `base`, `rooted`, `async`, `ring`, `grid`,
`grid-oriented`, `tree`, `tree-rooted`.  `solver_global` (global view) is
`UniformRotorRows.solver_global`, proved in `UniformRotorGlobalSolver.lean` (hub task 1648).  The variants with crashes or Byzantine agents, the anonymous ones
(`more-agents`, `anonymous-randomized`), the silent ones and `dynamic`, `dynamic-ring` are
not covered (`verify/survey/dispersion.md`).
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorSolver

open MobilityMatters.Survey.Dispersion.EngineMask
open Classical
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.UniformRotor

/-! ## The engine run is a `RotorRun` -/

section bridge

variable {w : GraphAgentInstance} {k : ℕ}

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := rotorProgram.runProgram k

/-- The position of an agent in an engine run. -/
def ePos (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1

/-- The memory of an agent in an engine run. -/
def eLt (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : Mem w.D := (e.conf t i).1.2

/-- The view of an agent in an engine run. -/
noncomputable def eView
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) :
    AgentSnap (Fin (P k).agents) (Mem w.D) (Fin w.D) ℕ ℕ :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i

/-- The memories of the co-located agents, as the uniform view shows them. -/
noncomputable def eO (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : Multiset (Mem w.D) :=
  (collapseView (eView e t i)).others

theorem sys_move (p : GraphAgentProgram) (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act = moveTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

theorem mem_eO (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) (m : Mem w.D) :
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

theorem eView_degree
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : (eView e t i).degree = w.G.degree (ePos e t i) := rfl

theorem eView_own
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) : (eView e t i).own = eLt e t i := rfl

theorem light_with_label (m : Mem w.D) (l : Option ℕ) (h : m.label = l) :
    ({ m with label := l } : Mem w.D) = m := by
  cases m; cases h; rfl

/-- **One engine round of an agent that follows the program.** -/
theorem engine_step
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) :
    (i ∈ e.sched t →
      ePos e (t + 1) i = moveTo (maskG w.G) (ePos e t i)
        (rule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i = (rule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).1) ∧
    (i ∉ e.sched t → ePos e (t + 1) i = ePos e t i ∧ eLt e (t + 1) i = eLt e t i) := by
  unfold RelaxedExecution.FollowsStep at hf
  constructor
  · intro ha
    have hs : e.conf (t + 1) i =
        (((graphAgentSystem w (P k)).move (e.adv t) (fun j => (e.conf t j).1) i
          (rule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).2,
          ({ (rule w.D (w.G.degree (ePos e t i)) (eLt e t i) (eO e t i)).1 with
            label := (eLt e t i).label } : Mem w.D)), (e.conf t i).2) := by
      rw [hf, Common.step]
      simp only [ha, ↓reduceIte]
      rfl
    constructor
    · change (e.conf (t + 1) i).1.1 = _
      rw [hs, sys_move]
      rfl
    · change (e.conf (t + 1) i).1.2 = _
      rw [hs]
      exact light_with_label _ _ (rule_label _ _ _ _)
  · intro ha
    have hs := hf
    rw [Common.step] at hs
    simp only [ha, ↓reduceIte] at hs
    unfold ePos eLt
    rw [hs]
    exact ⟨rfl, rfl⟩

end bridge

/-- The schedules every timing allows are fair (read through the timing meaning,
`Compose.timingOf`). -/
theorem fair_of_timing {ι : Type} (tm : Timing) (σ : RoundSchedule ι)
    (h : (timingOf tm).predicate σ) : σ.Fair := by
  cases tm with
  | sync => intro a t; exact ⟨t, le_rfl, by rw [h t]; trivial⟩
  | async => exact h

/-- A connected underlying graph is connected through the ports. -/
theorem padj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PAdj w.G) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, hnbr⟩ ih

/-- The same through the ports of the masked graph `maskG w.G` the engine runs on. -/
theorem padj_of_connected_mask (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- **The run of an admitted instance is a `RotorRun`.** -/
noncomputable def toRotorRun (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hconn : w.H.Connected) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (hfair : (e.sched).Fair) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) : RotorRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  lt := eLt e
  act := e.sched
  O := eO e
  hO := mem_eO e
  hact := fun t i ha => (engine_step e t i (hnf t i)).1 ha
  hidle := fun t i ha => (engine_step e t i (hnf t i)).2 ha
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
  hfair := fun i t => by
    obtain ⟨s, hs, hi⟩ := hfair i t
    exact ⟨s, hs, hi⟩
  hkn := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  hconn := padj_of_connected_mask w hconn

/-- The rotor program is admissible for the parts of every variant whose agents read each other
(the composed reading of `UniformRotor.rotorProgram_admissible`). -/
theorem rotorProgram_uniformAdmissible (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : axes.communication ≠ .none) :
    (partsOf axes goal).uniformAdmissible rotorProgram :=
  fun hc => rotorProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)

/-- **The uniform program solves every admitted instance** of the generated model of a
variant with unique labels, `k ≤ n`, a connected topology, readable co-located agents, no
faults and any timing. -/
theorem rotor_meets (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ u : (composeT axes familyGoal false (partsOf axes familyGoal)).Algo,
      ∀ w, (composeT axes familyGoal false (partsOf axes familyGoal)).admits u w →
        (composeT axes familyGoal false (partsOf axes familyGoal)).Solves u w := by
  rw [UniformTime.assembleT_eq_uniform axes familyGoal hknow]
  have hadm := rotorProgram_uniformAdmissible axes familyGoal hcomm
  refine ⟨⟨rotorProgram, hadm⟩, fun w hw => ?_⟩
  have hw' : (partsOf axes familyGoal).instanceOk axes w := (composeU_admits _ _ _ _ _ _).1 hw
  have hconn : w.H.Connected := hw'.2.2.2.2.2.2.1 htop
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      ⟨rotorProgram, hadm⟩ () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent rotorProgram hadm w.team,
    (partsOf axes familyGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hnf : NoFaults e := execOk_noFaults hf hok hglob
  let R := toRotorRun axes w hids hcount hconn hw' h e (fair_of_timing _ _ htime) h0 hnf
  obtain ⟨T, hdist, hstay⟩ := R.disperses
  exact ⟨T, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-! ## The variants -/

theorem solver_base :
    ∃ u : model_base.Algo, ∀ w, model_base.admits u w → model_base.Solves u w :=
  rotor_meets axes_base (by decide) rfl rfl rfl trivial (by decide)

theorem solver_rooted :
    ∃ u : model_rooted.Algo, ∀ w, model_rooted.admits u w → model_rooted.Solves u w :=
  rotor_meets axes_rooted (by decide) rfl rfl rfl trivial (by decide)

theorem solver_async :
    ∃ u : model_async.Algo, ∀ w, model_async.admits u w → model_async.Solves u w :=
  rotor_meets axes_async (by decide) rfl rfl rfl trivial (by decide)

/- `solver_global` was withdrawn on 26 Nov 2026 (hub task 362, GA-global): `model_global` runs on
the global view (`Communication.Global.meaning.glob`), and the rotor program reads the other agents'
memories, so `rotor_meets` (proved for the co-located view) does not apply to it.  A global-view
solver is a follow-up. -/

theorem solver_ring :
    ∃ u : model_ring.Algo, ∀ w, model_ring.admits u w → model_ring.Solves u w :=
  rotor_meets axes_ring (by decide) rfl rfl rfl trivial (by decide)

theorem solver_tree :
    ∃ u : model_tree.Algo, ∀ w, model_tree.admits u w → model_tree.Solves u w :=
  rotor_meets axes_tree (by decide) rfl rfl rfl trivial (by decide)

theorem solver_tree_rooted :
    ∃ u : model_tree_rooted.Algo, ∀ w, model_tree_rooted.admits u w → model_tree_rooted.Solves u w :=
  rotor_meets axes_tree_rooted (by decide) rfl rfl rfl trivial (by decide)

theorem solver_grid :
    ∃ u : model_grid.Algo, ∀ w, model_grid.admits u w → model_grid.Solves u w :=
  rotor_meets axes_grid (by decide) rfl rfl rfl trivial (by decide)

theorem solver_grid_oriented :
    ∃ u : model_grid_oriented.Algo, ∀ w, model_grid_oriented.admits u w → model_grid_oriented.Solves u w :=
  rotor_meets axes_grid_oriented (by decide) rfl rfl rfl trivial (by decide)

/- `solver_dynamic_global_static_engine` (the rotor on the static engine at the axes of `dynamic-global`, not a solver of the generated model since 11 Nov 2026) was withdrawn on 26 Nov 2026 (hub task 362): at those axes the static engine now reads the global view, which `rotor_meets` does not cover. -/
#print axioms solver_base
#print axioms solver_rooted
#print axioms solver_async
#print axioms solver_ring
#print axioms solver_tree
#print axioms solver_tree_rooted
#print axioms solver_grid
#print axioms solver_grid_oriented

end MobilityMatters.Survey.Dispersion.UniformRotorSolver
