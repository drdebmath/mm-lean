module

public import MobilityMatters.Survey.Dispersion.UniformRotorGlobalPrephase
public import MobilityMatters.Survey.Dispersion.UniformRotorGlobalMacro
public import MobilityMatters.Survey.Dispersion.UniformRotorGlobalReg
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# The global-view dispersion solver of `model_global` (hub task 1648, #362 F2)

Glue between the engine and the abstract run of `UniformRotorGlobal`: every admitted run of
`model_global` (global view, synchronous, fault-free, `Parts.execOk_of_glob_true`) is a
`UniformRotorGlobal.GRun` (`toGRun`); sampled at the starts of the macro-steps it is a run of the
handshake rotor-router (`GRun.toRotor`), so it disperses (`GRun.disperses`, from
`RotorRun.disperses`), and the registers stay bounded (`regBounded`).  Hence `global_meets`: the
program `globalRotor` meets the goal of `dispersion` on **every** admitted instance and every
admitted run of the composition of `model_global` (not only a canonical run).

| Source | Lean | Status |
|---|---|---|
| the run of an admitted instance follows the global step | `toGRun`, `admitted_run`, `stepG_eq` | PROVED |
| sampled run = handshake rotor-router run ([Kshemkalyani2025Almost] rotor/DFS reading) | `GRun.toRotor` | PROVED from `GRun.prephase` (#3103), `GRun.macroStep` (#3104) |
| the global run disperses and stays dispersed | `GRun.disperses` | PROVED |
| bounded registers | `regBounded` | PROVED from `GRun.reg_le` (#3105) |
| a global-view solver of the composition of `model_global` | `global_meets`, `UniformRotorRows.solver_global` | PROVED |

The row `global_0` itself (lower bound paired with this solver) is in `UniformRotorRows.lean`.
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorGlobal

open MobilityMatters.Survey.Dispersion.EngineMask
open Classical
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models


namespace GRun
variable {n D k : ℕ} (R : GRun n D k)

/-- The run is `Good` at the start of every macro-step: at time `2 * k + 3 * s` the invariant `Good` holds with the active rank `s % k`. Induction on `s`: the base case is `GRun.prephase` (the first `2 * k` rounds), and each step applies `GRun.macroStep`, which advances three rounds and the rank modulo `k`. It feeds `toRotor` and `disperses`. -/
theorem good_all (s : ℕ) : R.Good (2 * k + 3 * s) (s % k) := by
  induction s with
  | zero => simpa using R.prephase.1
  | succ s ih =>
    have h := (R.macroStep (Nat.mod_lt _ R.hk) ih).1
    rw [show 2 * k + 3 * (s + 1) = 2 * k + 3 * s + 3 by ring, ← Nat.mod_add_mod s k 1]
    exact h

/-- Under `Good`, the other-agents view `Oview` of agent `i` in the global view is exactly the projected memories of the other agents at the same node: `x` belongs to it iff some agent `a ≠ i` has `R.pos t a = R.pos t i` and `proj (R.lt t a) = x`. The tag test of `Oview` is matched with node equality via `tagOf_eq_iff` and the labels. It supplies the field `hO` of `toRotor`. -/
theorem mem_Oview {t m : ℕ} (hG : R.Good t m) (i : Fin k) (x : Mem D) :
    x ∈ Oview (gview R.G (R.pos t) (R.lt t) i) ↔
      ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ proj (R.lt t a) = x := by
  unfold Oview
  simp only [Multiset.mem_map, Multiset.mem_filter, mem_gview_others]
  constructor
  · rintro ⟨l, ⟨⟨a, ha, rfl⟩, htag⟩, rfl⟩
    refine ⟨a, ha, ?_, rfl⟩
    exact (tagOf_eq_iff R.hlab a i).1 ((hG a).2.2.2.symm.trans (htag.trans (hG i).2.2.2))
  · rintro ⟨a, ha, hp, rfl⟩
    exact ⟨R.lt t a, ⟨⟨a, ha, rfl⟩, ((hG a).2.2.2.trans ((tagOf_eq_iff R.hlab a i).2 hp)).trans
      (hG i).2.2.2.symm⟩, rfl⟩

/-- The run, sampled at the starts of the macro-steps, is a run of the handshake rotor-router. -/
noncomputable def toRotor : RotorRun n D k where
  G := R.G
  pos := fun s => R.pos (2 * k + 3 * s)
  lt := fun s i => proj (R.lt (2 * k + 3 * s) i)
  act := fun s => {i | R.rankOf i = s % k}
  O := fun s i => Oview (gview R.G (R.pos (2 * k + 3 * s)) (R.lt (2 * k + 3 * s)) i)
  hO := fun s i x => R.mem_Oview (R.good_all s) i x
  hact := fun s i hi => by
    have h := ((R.macroStep (Nat.mod_lt _ R.hk) (R.good_all s)).2.2 i).1 hi
    rw [show 2 * k + 3 * (s + 1) = 2 * k + 3 * s + 3 by ring]
    exact h
  hidle := fun s i hi => by
    have h := ((R.macroStep (Nat.mod_lt _ R.hk) (R.good_all s)).2.2 i).2 hi
    rw [show 2 * k + 3 * (s + 1) = 2 * k + 3 * s + 3 by ring]
    exact h
  lab := R.lab
  hlab := R.hlab
  hlab0 := fun i => R.label_eq _ i
  hinit := fun i => by
    show roleOf (R.lt (2 * k + 3 * 0) i).mem.data = .fresh
    rw [Nat.mul_zero, Nat.add_zero, (R.prephase.2 i).2, R.hlt0]
    rfl
  hfair := fun i t => ⟨t * k + R.rankOf i, le_trans (Nat.le_mul_of_pos_right t R.hk) (Nat.le_add_right _ _), by
    show R.rankOf i = (t * k + R.rankOf i) % k
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (R.rankOf_lt i)]⟩
  hkn := R.hkn
  hconn := R.hconn

/-- **The global-view run disperses.** -/
theorem disperses : ∃ T, (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧
    ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a := by
  obtain ⟨T, hd, hs⟩ := R.toRotor.disperses
  refine ⟨2 * k + 3 * T, hd, fun t ht a => ?_⟩
  obtain ⟨s, j, hj, rfl⟩ : ∃ s j, j < 3 ∧ t = 2 * k + 3 * s + j :=
    ⟨(t - 2 * k) / 3, (t - 2 * k) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hsT : T ≤ s := by omega
  have hmac := (R.macroStep (Nat.mod_lt _ R.hk) (R.good_all s)).2.1 a
  have e1 : R.pos (2 * k + 3 * (s + 1)) a = R.pos (2 * k + 3 * T) a := hs (s + 1) (by omega) a
  have e0 : R.pos (2 * k + 3 * s) a = R.pos (2 * k + 3 * T) a := hs s hsT a
  rw [show 2 * k + 3 * (s + 1) = 2 * k + 3 * s + 3 by ring] at e1
  interval_cases j
  · simpa using e0
  · rw [hmac.1, e1]
  · rw [hmac.2, e1]

end GRun

/-- The global transition `gstep D` depends only on the five fields of a `GView` (`degree`, `arrival`, `own`, `others`, `extra`): two views equal field by field give equal results. It is proved by destructuring both views and substituting; `stepG_eq` uses it to replace the collapsed view of the engine by `gview`. -/
theorem gstep_congr {D : ℕ} {v v' : GView D} (h1 : v.degree = v'.degree)
    (h2 : v.arrival = v'.arrival) (h3 : v.own = v'.own) (h4 : v.others = v'.others)
    (h5 : v.extra = v'.extra) : gstep D v = gstep D v' := by
  cases v
  cases v'
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := globalRotor.runProgram k

/-- In the global-view system `graphAgentSystemG true w p`, the engine move of agent `i` with action `act` is `moveTo (maskG w.G) (c i).1 act`, i.e. the graph move from its current node. It holds by case analysis on `act`, each case being `rfl`. It is the movement half of `stepG_eq`. -/
theorem sysG_move (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystemG true w p).Adv)
    (c : Fin p.agents → (graphAgentSystemG true w p).Pos × (graphAgentSystemG true w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystemG true w p).move env c i act = moveTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

theorem stepG_eq (w : GraphAgentInstance) (k : ℕ)
    (c : Common.Configuration (graphAgentSystemG true w (P k)) (P k).stateType)
    (env : (graphAgentSystemG true w (P k)).Adv) (i : Fin (P k).agents) :
    Common.step (graphAgentSystemG true w (P k)) ((P k).toAlgorithmG w true) Set.univ env c i =
      ((moveTo (maskG w.G) (c i).1.1
          (gstep w.D (gview (maskG w.G) (fun j => (c j).1.1) (fun j => (c j).1.2) i)).2,
        (gstep w.D (gview (maskG w.G) (fun j => (c j).1.1) (fun j => (c j).1.2) i)).1), (c i).2) := by
  have hc : gstep w.D (collapseView ((graphAgentSystemG true w (P k)).look env
      (fun j => (c j).1) i)) = gstep w.D (gview (maskG w.G) (fun j => (c j).1.1) (fun j => (c j).1.2) i) :=
    gstep_congr rfl rfl rfl rfl rfl
  unfold Common.step
  simp only [Set.mem_univ, ↓reduceIte]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · dsimp only
    refine (sysG_move w (P k) env _ i _).trans ?_
    exact congrArg (moveTo (maskG w.G) _) (congrArg Prod.snd hc)
  · dsimp only
    exact (congrArg (fun x : GMem w.D × AgentAct (Fin w.D) =>
      ({ x.1 with label := (c i).1.2.label } : GMem w.D)) hc).trans rfl

/-- A connected instance is connected through its ports (the argument of
`UniformRotorSolver.padj_of_connected`, restated here so that this file does not import
`UniformTime` and the models of every variant). -/
theorem padj (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- **An admitted run of `model_global` is a `GRun`.** -/
noncomputable def toGRun (w : GraphAgentInstance)
    (hw : (partsOf axes_global familyGoal).instanceOk axes_global w) (hconn : w.H.Connected)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_global familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults (e.viewAs true)) : GRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := fun t i => (e.conf t i).1.1
  lt := fun t i => (e.conf t i).1.2
  hstep := by
    intro t i
    have hf := hnf t i
    change e.conf (t + 1) i = Common.step (graphAgentSystemG true w (P w.team))
      ((P w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i at hf
    rw [hf, hsync t]
    have hs := stepG_eq w w.team (e.conf t) (e.adv t) i
    exact ⟨congrArg (fun x => x.1.1) hs, congrArg (fun x => x.1.2) hs⟩
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlt0 := by
    intro i
    rw [h0]
    show (⟨⟨none, 0⟩, (partsOf axes_global familyGoal).ids.visible w (Fin.cast h i),
      GReg.init.enc⟩ : GMem w.D) = _
    congr 1
  hk := Nat.le_max_left 1 _
  hkn := by
    have : (countOf axes_global.count).ok w.team w.n := hw.1
    rw [h]; exact this.2
  hdeg := by
    intro v
    by_cases hd : 0 < w.G.degree v
    · exact Or.inr hd
    · left
      have hall : ∀ u, u = v := by
        intro u
        rcases Relation.ReflTransGen.cases_head (padj w hconn v u) with h1 | ⟨x, ⟨q, hq, -⟩, -⟩
        · exact h1.symm
        · simp only [maskG_degree] at hq
          omega
      have hn : w.n ≤ 1 := by
        have := Fintype.card_le_one_iff.2 (fun a b => (hall a).trans (hall b).symm)
        simpa using this
      have ht : w.team ≤ w.n := (show (countOf axes_global.count).ok w.team w.n from hw.1).2
      show max 1 w.team = 1
      omega
  hloop := fun v q hq heq => ((w.compat v _).2 ⟨q, hq, rfl⟩).ne
    (by rw [maskG_nbr w.G _ _ hq] at heq; exact heq.symm)
  hconn := padj w hconn


/-- The program reads the other agents; it is admissible for `global` (not silent communication). -/
theorem globalRotor_uniformAdmissible :
    (partsOf axes_global familyGoal).uniformAdmissible globalRotor :=
  fun hc => absurd (cast (communicationOf_isNone _) hc) (by decide)

/-- The facts of an admitted run that `toGRun` needs. -/
theorem admitted_run {w : GraphAgentInstance} {h : (P w.team).agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w)}
    (htime : (partsOf axes_global familyGoal).timing.predicate e.sched)
    (hok : (partsOf axes_global familyGoal).execOk axes_global w h e) :
    (∀ t, e.sched t = Set.univ) ∧ NoFaults (e.viewAs true) :=
  ⟨fun t => htime t, ((Parts.execOk_of_glob_true _ axes_global rfl).1 hok).1⟩

/-- The registers of the program stay bounded on every instance. -/
theorem regBounded (w : GraphAgentInstance)
    (hw : (partsOf axes_global familyGoal).instanceOk axes_global w) (hconn : w.H.Connected)
    (hag : (P w.team).agents = w.team) :
    (partsOf axes_global familyGoal).RegBoundedOn axes_global w (P w.team) := by
  refine ⟨Nat.size (GReg.enc ⟨5 * (P w.team).agents,
    Finset.univ.sup (fun i : Fin (P w.team).agents => w.labels (Fin.cast hag i)),
    (P w.team).agents, w.D, true, true⟩), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  obtain ⟨hsync, hnf⟩ := admitted_run htime hok
  exact Nat.size_le_size ((toGRun w hw hconn h e hsync h0 hnf).reg_le t i)

/-- **A global-view solver**: the program `globalRotor` meets the goal of `dispersion` on every
admitted instance of `model_global`'s composition (the run is the global synchronous run). -/
theorem global_meets :
    ∃ u : (composeT axes_global familyGoal false (partsOf axes_global familyGoal)).Algo,
      ∀ w, (composeT axes_global familyGoal false (partsOf axes_global familyGoal)).admits u w →
        (composeT axes_global familyGoal false (partsOf axes_global familyGoal)).Solves u w := by
  have heq : composeT axes_global familyGoal false (partsOf axes_global familyGoal) =
      composeU axes_global familyGoal false (partsOf axes_global familyGoal) := by
    show cond (knowledgeOf axes_global.knowledge).knowsBound _ _ = _
    rfl
  rw [heq]
  refine ⟨⟨globalRotor, globalRotor_uniformAdmissible⟩, fun w hw => ?_⟩
  have hw' : (partsOf axes_global familyGoal).instanceOk axes_global w :=
    (composeU_admits _ _ _ _ _ _).1 hw
  have hconn : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes_global familyGoal).graphTask axes_global
    ((partsOf axes_global familyGoal).uniformRun (axes := axes_global) (goal := familyGoal)
      (epochs := false) ⟨globalRotor, globalRotor_uniformAdmissible⟩ () w.team).1 w _
  refine ⟨hag, ⟨fun hc => absurd (cast (communicationOf_isNone _) hc) (by decide),
    regBounded w hw' hconn hag⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨hsync, hnf⟩ := admitted_run htime hok
  obtain ⟨T, hd, hs⟩ := (toGRun w hw' hconn h e hsync h0 hnf).disperses
  exact ⟨T, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩



end MobilityMatters.Survey.Dispersion.UniformRotorGlobal

namespace MobilityMatters.Survey.Dispersion.UniformRotorRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- **A global-view solver of `model_global`**: the program `UniformRotorGlobal.globalRotor` meets
the goal on every admitted instance, over the global synchronous run (hub task 1648). -/
theorem solver_global :
    ∃ u : model_global.Algo, ∀ w, model_global.admits u w → model_global.Solves u w :=
  UniformRotorGlobal.global_meets

#print axioms solver_global

end MobilityMatters.Survey.Dispersion.UniformRotorRows
