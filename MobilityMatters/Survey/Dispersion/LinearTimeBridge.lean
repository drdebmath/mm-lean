module

public import MobilityMatters.Survey.Dispersion.LinearTimeSpec
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16
public import MobilityMatters.Survey.Dispersion.Shared.ClogMemLe
public import MobilityMatters.Survey.Dispersion.Shared.EoEq
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# From a certified synchronous rule to the row `base_6` over `model_base` (hub task 497)

The engine bridge of the row `base_6` ([Kshemkalyani2025Almost] Thm 8.1 p. 21): the uniform
program of a rule (one control state, `ds` data values, a register; as
`AsyncLinearTimeBridge.toProgram`, copied, not imported) runs, on every admitted instance of
`model_base`, an `ARun` of the rule in which every agent is active in every round (sync timing,
no faults, arbitrary start, unique labels in `[0, k)`, `k ≤ n`, connected); so a rule with
`SyncLinearCert` gives the `ClaimT` of the row: time `O(k)` rounds, memory `O(log₂ (k + D))` bits.

| source | Lean name | status |
|---|---|---|
| engine bridge (no source): sync timing schedules every agent in every round | `sched_univ` | PROVED |
| engine bridge (no source): an engine run of `toProgram` is an `ARun` with `act t = univ` | `toARun` (with `engine_step`, `eO_eq`) | PROVED |
| engine bridge: registers, time, goal, memory | `reg_bound`, `time_bound`, `solves`, `time_le`, `bits_le` | PROVED (conditional on `SyncLinearCert`) |
| engine bridge: the covered class is inhabited (one node, one agent) | `oneInst_ok` | PROVED |
| [Kshemkalyani2025Almost] Thm 8.1 p. 21 (row `base_6`), given `SyncLinearCert` | `base_6_of_syncLinearCert` | PROVED (conditional on its hypothesis `SyncLinearCert`, the research half, `LinearTimeCore`, hub task 497) |

Constants: time `≤ C·k + C` rounds (`time_le`, the least round from which the agents are on
pairwise distinct nodes and no agent moves; the start delay of `model_base` only adds to the
allowed bound); memory
`≤ ⌈log₂ (ds·(D+1))⌉ + (C·log₂ (k + D) + C) + ⌈log₂ k⌉ ≤ (C + ⌈log₂ ds⌉ + 2)·(log₂ (k + D) + 1)`
(`bits_le`: the memory contents used, at most `ds·(D + 1)` values, the register bits, and the
identifier charge `labelCharge ≤ ⌈log₂ k⌉` of `composeTCounted`).

Readings used (audit #198): `timing = sync` is one Look-Compute-Move per round with every agent
active (`sched_univ`; `ARun.act t = Set.univ`, so the `ARun` fairness and idle clauses are
trivial); the goal is dispersion that stays from some round on (stabilisation time, not the
source's termination time); the program reads the instance's degree bound `D` for `Δ` (declared
deviation); co-located agents read one another's pre-compute lights only (finding N1:
`coLights` is exactly what `collapseView` shows, `eO_eq`); labels in `[0, k)`
(`labelSpace = team`, narrower than the source's poly(k)), and the program pays the identifier
charge `⌈log₂ k⌉` (finding "identifier charge"); arbitrary initial configuration; no faults.
-/

namespace MobilityMatters.Survey.Dispersion.LinearTimeBridge

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Survey.Dispersion.LinearTimeSpec

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The uniform program of a rule**: one control state, `ds` data values and a register; its
Compute applies the rule to the degree, the reverse ports (`arrival`), the own light and the
co-located lights of the view. -/
noncomputable def toProgram (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) :
    GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := ds
  hdata := hds
  usesReg := true
  init := 0
  initLight := init
  compute := fun D s v => (s, rule D v.degree v.arrival v.own v.others)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-! ## The engine run of the program -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The executions of the program run by a team of `k` agents on the instance `w`. -/
abbrev Exec (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D)
    (w : GraphAgentInstance) (k : ℕ) : Type :=
  Common.RelaxedExecution (graphAgentSystem w ((toProgram ds hds rule init).runProgram k))
    (((toProgram ds hds rule init).runProgram k).toAlgorithm w)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The position of an agent in an engine run. -/
def ePos {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : Fin w.n :=
  (e.conf t i).1.1

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The light of an agent in an engine run. -/
def eLt {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : AMem ds w.D :=
  (e.conf t i).1.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The lights of the co-located agents, as the uniform view (`collapseView`) shows them. -/
noncomputable def eO {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : Multiset (AMem ds w.D) :=
  (collapseView ((graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).look (e.adv t)
    (fun j => (e.conf t j).1) i)).others

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The uniform view shows the co-located lights** (`coLights`). -/
theorem eO_eq {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) :
    eO e t i = coLights (ePos e t) (eLt e t) i :=
  MobilityMatters.Survey.Dispersion.Shared.collapseView_look_others_eq_coLights _ (e.adv t)
    (fun j => (e.conf t j).1) i

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The move of the system of the program**: whatever the environment and configuration, agent
`i` performing the action `act` goes to `stepTo (maskG w.G) (c i).1 act` (stay and terminate keep the
node, `leave q` takes port `q`). Used by `engine_step`. -/
theorem sys_move {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (env : (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Adv)
    (c : Fin ((toProgram ds hds rule init).runProgram k).agents →
      (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Pos ×
        (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Light)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).move env c i act =
      stepTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **One engine round of an agent that follows the program.** -/
theorem engine_step {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) (hf : e.FollowsStep t i) :
    (i ∈ e.sched t →
      ePos e (t + 1) i = stepTo (maskG w.G) (ePos e t i)
        (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i = { (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i)
          (eO e t i)).1 with label := (eLt e t i).label }) ∧
    (i ∉ e.sched t → ePos e (t + 1) i = ePos e t i ∧ eLt e (t + 1) i = eLt e t i) := by
  unfold Common.RelaxedExecution.FollowsStep at hf
  constructor
  · intro ha
    have hs : e.conf (t + 1) i =
        (((graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).move (e.adv t)
          (fun j => (e.conf t j).1) i
          (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).2,
          ({ (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i)
              (eO e t i)).1 with label := (eLt e t i).label } : AMem ds w.D)), (e.conf t i).2) := by
      rw [hf, Common.step]
      simp only [ha, ↓reduceIte]
      rfl
    constructor
    · change (e.conf (t + 1) i).1.1 = _
      rw [hs, sys_move]
      rfl
    · change (e.conf (t + 1) i).1.2 = _
      rw [hs]
  · intro ha
    have hs := hf
    rw [Common.step] at hs
    simp only [ha, ↓reduceIte] at hs
    unfold ePos eLt
    rw [hs]
    exact ⟨rfl, rfl⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- A connected underlying graph is connected through the ports. -/
theorem portAdj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PortAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **Synchronous timing**: every agent is active in every round (`timing = sync`). -/
theorem sched_univ {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k)
    (htime : (Compose.partsOf axes_base familyGoal).timing.predicate e.sched) :
    ∀ t, e.sched t = Set.univ := htime

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The engine run of an admitted instance of `model_base` is an `ARun`.** -/
noncomputable def toARun (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D)
    (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init w w.team) (hs : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (Compose.partsOf axes_base familyGoal).initialConf w
      ((toProgram ds hds rule init).runProgram w.team) h)
    (hnf : Common.NoFaults e) :
    ARun ds rule init w.n w.D ((toProgram ds hds rule init).runProgram w.team).agents where
  G := maskG w.G
  pos := ePos e
  lt := eLt e
  act := e.sched
  hact := fun t i ha => by
    rw [← eO_eq]
    exact (engine_step e t i (hnf t i)).1 ha
  hidle := fun t i ha => (engine_step e t i (hnf t i)).2 ha
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlabk := by
    intro i
    have h1 := Compose.Parts.instanceOk_labels_lt_team hw rfl (Fin.cast h i)
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    omega
  hlt0 := by
    intro i
    unfold eLt
    rw [h0]
    rfl
  hfair := fun i t => ⟨t, le_rfl, by rw [hs]; trivial⟩
  hkn := by
    have h1 : Graphs.AtMostNodes w.team w.n := hw.1
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    have := h1.2
    omega
  hconn := portAdj_of_connected w (hw.2.2.2.2.2.2.1 trivial)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The uniform algorithm of the rule in the parts of `model_base` (communication `local`). -/
noncomputable def toAlg (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) :
    (Compose.partsOf axes_base familyGoal).UniformAlgo :=
  ⟨toProgram ds hds rule init,
    fun hc => absurd (cast (Compose.communicationOf_isNone _) hc) (by decide)⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The registers**: every register an agent holds has at most `C·log₂(k + D) + C` bits. -/
theorem reg_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : SyncLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w) :
    (Compose.partsOf axes_base familyGoal).RegBoundedOn axes_base w
        ((toProgram ds hds rule init).runProgram w.team) ∧
      (Compose.partsOf axes_base familyGoal).registerBits axes_base w
        ((toProgram ds hds rule init).runProgram w.team) ≤ C * Nat.log2 (w.team + w.D) + C := by
  have hb : ∀ z ∈ ((toProgram ds hds rule init).runProgram w.team).regBits ''
      (Compose.partsOf axes_base familyGoal).usedRegs axes_base w
        ((toProgram ds hds rule init).runProgram w.team),
      z ≤ C * Nat.log2 (w.team + w.D) + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
    have hs := sched_univ e htime
    let R := toARun ds hds rule init w hw h e hs h0 hnf
    have h1 : Nat.size (e.conf t i).1.2.reg ≤ C * Nat.log2
        (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C :=
      (hC _ _ _ R hs).1 t i
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    have h3 : C * Nat.log2 (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C =
        C * Nat.log2 (w.team + w.D) + C := by rw [h2]
    change Nat.size r ≤ _
    rw [← hr]
    omega
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The time**: the agents are dispersed and frozen from some round `≤ C·k + C` on. -/
theorem time_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : SyncLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team) :
    (Compose.partsOf axes_base familyGoal).TimeBound axes_base
      ((toProgram ds hds rule init).runAlgorithm w.team) w h (C * w.team + C) := by
  intro e htime h0 hok
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  have hs := sched_univ e htime
  let R := toARun ds hds rule init w hw h e hs h0 hnf
  have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
  obtain ⟨r, hr, hdist, hstay⟩ := (hC _ _ _ R hs).2
  have hr' : r ≤ C * w.team + C := by rw [← h2]; exact hr
  exact ⟨r, by omega, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The program meets the goal** on every admitted instance. -/
theorem solves (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : SyncLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w) :
    (Compose.composeU axes_base familyGoal false (Compose.partsOf axes_base familyGoal)).Solves
      (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change (Compose.partsOf axes_base familyGoal).graphTask axes_base
    ((Compose.partsOf axes_base familyGoal).uniformRun (axes := axes_base) (goal := familyGoal)
      (epochs := false) (toAlg ds hds rule init) () w.team).1 w _
  refine ⟨hag, ⟨Compose.runProgram_silent _ (toAlg ds hds rule init).2 w.team,
    (reg_bound ds hds rule init C hC w hw).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  have hs := sched_univ e htime
  let R := toARun ds hds rule init w hw h e hs h0 hnf
  obtain ⟨r, -, hdist, hstay⟩ := (hC _ _ _ R hs).2
  exact ⟨r, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The time** is at most `C·k + C` rounds, and is a uniform bound. -/
theorem time_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : SyncLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w) :
    (Compose.composeU axes_base familyGoal false (Compose.partsOf axes_base familyGoal)).time
        (toAlg ds hds rule init) w ≤ C * w.team + C ∧
      (Compose.composeU axes_base familyGoal false (Compose.partsOf axes_base familyGoal)).timeBounded
        (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound ds hds rule init C hC w hw hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- `⌈log₂ (ds·(D + 1))⌉ ≤ ⌈log₂ ds⌉ + log₂ (k + D) + 1` for `k ≥ 1`. -/
theorem clog_mem_le (ds k D : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (1 * (ds * (D + 1))) ≤ Nat.clog 2 ds + Nat.log2 (k + D) + 1 := by
  exact MobilityMatters.Survey.Dispersion.Shared.clog_mem_le ds k D hk

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The memory** in the counted measure: the memory contents used, the register and the
identifier charge, at most `(C + ⌈log₂ ds⌉ + 2)·(log₂ (k + D) + 1)`. -/
theorem bits_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : SyncLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_base familyGoal).instanceOk axes_base w) :
    (Compose.composeTCounted axes_base familyGoal false (Compose.partsOf axes_base familyGoal)).bits
        (toAlg ds hds rule init) w ≤
      (C + Nat.clog 2 ds + 2) * Nat.log2 (w.team + w.D) + (C + Nat.clog 2 ds + 2) := by
  have h1 := Compose.composeTCounted_bits_le axes_base familyGoal false
    (Compose.partsOf axes_base familyGoal) (toAlg ds hds rule init) w
  have h2 : (Compose.composeU axes_base familyGoal false (Compose.partsOf axes_base familyGoal)).bits
      (toAlg ds hds rule init) w ≤
      Nat.clog 2 (1 * (ds * (w.D + 1))) + (C * Nat.log2 (w.team + w.D) + C) := by
    change (Compose.partsOf axes_base familyGoal).instanceBits axes_base w
      ((toProgram ds hds rule init).runProgram w.team) ≤ _
    unfold Compose.Parts.instanceBits
    change Nat.clog 2 _ + _ ≤ _
    have h3 := (reg_bound ds hds rule init C hC w hw).2
    have h4 : ((Compose.partsOf axes_base familyGoal).usedMemory axes_base w
        ((toProgram ds hds rule init).runProgram w.team)).card ≤ 1 * (ds * (w.D + 1)) := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_option, Fintype.card_fin]
      exact le_rfl
    have h5 := Nat.clog_mono_right 2 h4
    omega
  have h6 := clog_mem_le ds w.team w.D w.hteam
  have h7 := Compose.clog_le_log2_add w.team w.D
  have h8 : (C + Nat.clog 2 ds + 2) * Nat.log2 (w.team + w.D) =
      C * Nat.log2 (w.team + w.D) + Nat.clog 2 ds * Nat.log2 (w.team + w.D) +
        2 * Nat.log2 (w.team + w.D) := by ring
  have h9 := Nat.zero_le (Nat.clog 2 ds * Nat.log2 (w.team + w.D))
  change (Compose.composeTCounted axes_base familyGoal false
    (Compose.partsOf axes_base familyGoal)).bits (toAlg ds hds rule init) w ≤ _ at h1
  omega

/-! ## An admitted instance: one node, one agent -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The one-node instance `GraphFacts.oneDispInst` is admitted by `model_base`. -/
theorem oneInst_ok :
    (Compose.partsOf axes_base familyGoal).instanceOk axes_base GraphFacts.oneDispInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial,
    GraphFacts.oneDispInst_connected, fun _ => GraphFacts.oneDispInst_connected,
    fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨Compose.partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Row `base_6` from a certified rule**: a rule with `SyncLinearCert` gives one uniform
program that disperses every admitted instance of `model_base` within `O(k)` rounds, with
`O(log (k + D))` bits. -/
theorem base_6_of_syncLinearCert (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds)
    (init : ∀ D, AMem ds D) (C : ℕ) (hC : SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_base_6 model_base
      model_base_assumptions := by
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_base_6
  rw [show model_base = MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_base familyGoal false
    (MobilityMatters.Assemble.GraphAgents.Compose.partsOf axes_base familyGoal) from rfl]
  have hadm : ∀ w, Covers (MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_base familyGoal false
      (MobilityMatters.Assemble.GraphAgents.Compose.partsOf axes_base familyGoal)) .finite 0 (toAlg ds hds rule init) w →
      (MobilityMatters.Assemble.GraphAgents.Compose.partsOf axes_base familyGoal).instanceOk axes_base w :=
    fun w hw => (MobilityMatters.Assemble.GraphAgents.Compose.composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨toAlg ds hds rule init, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨C + Nat.clog 2 ds + 2, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩,
    fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((MobilityMatters.Assemble.GraphAgents.Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · exact bits_le ds hds rule init C hC w (hadm w hw)
  · exact (time_le ds hds rule init C hC w (hadm w hw)).1
  · exact (time_le ds hds rule init C hC w (hadm w hw)).2
  · exact solves ds hds rule init C hC w (hadm w hw)

end MobilityMatters.Survey.Dispersion.LinearTimeBridge
