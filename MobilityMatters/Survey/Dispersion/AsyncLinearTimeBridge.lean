module

public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16
public import MobilityMatters.Survey.Dispersion.Shared.ClogMemLe
public import MobilityMatters.Survey.Dispersion.Shared.EoEq
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# From a certified rule to the row `async_3` over `model_async` (hub task 500)

The engine bridge of the row `async_3` ([Pattanayak2025OptimalAsync] Thm 2 p. 19): the uniform
program `toProgram` of a rule (one control state, `ds` data values, a register) runs, on every
admitted instance of `model_async`, an `ARun` of the rule (positions, lights, schedule of the
execution; fair by the async timing; arbitrary start; unique labels in `[0, k)`; `k ≤ n`;
connected); so a rule with `LinearCert` gives the `ClaimT` of the row: time `O(k)` epochs
(`Parts.EpochTimeBound`), memory `O(log₂ (k + D))` bits (`instanceBits`: `⌈log₂⌉` of the memory
contents used, at most `ds·(D + 1)`, plus the register bits, plus the identifier charge
`labelCharge ≤ ⌈log₂ k⌉` of `composeTCounted`).

| source | Lean name | status |
|---|---|---|
| engine bridge (no source): an engine run of `toProgram` is an `ARun` | `toARun` (with `engine_step`, `eO_eq`) | PROVED |
| fairness: every number of epochs ends | `epochsBy_exists` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (row `async_3`), given `LinearCert` | `async_3_of_linearCert` | PROVED (conditional on its hypothesis `LinearCert`, the research half, hub task 509) |

Constants: time `≤ C·k + C` epochs (`time_le`); memory
`≤ ⌈log₂ (ds·(D+1))⌉ + (C·log₂ (k + D) + C) + ⌈log₂ k⌉ ≤ (C + ⌈log₂ ds⌉ + 2)·(log₂ (k + D) + 1)`
(`bits_le`); the covered class is inhabited by the one-node, one-agent instance (`oneInst_ok`).

Readings used (audit #197): `timing = async` is a fair schedule with atomic Look-Compute-Move,
i.e. fair SSYNC (graph-agent finding A1: the bound certifies SSYNC only); time is counted in
epochs (`EpochsBy`, `composeTCounted … true`); the goal is dispersion that stays from some round
on (stabilisation); the program reads the instance's degree bound `D` for `Δ`; co-located agents
read one another's pre-compute lights only (finding N1: `coLights` is exactly what
`collapseView` shows, `eO_eq`); labels in `[0, k)` (`labelSpace = team`), and the program pays
the identifier charge `⌈log₂ k⌉` (`labelCharge_le`, finding "identifier charge").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.EngineMask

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

/-- The executions of the program run by a team of `k` agents on the instance `w`. -/
abbrev Exec (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D)
    (w : GraphAgentInstance) (k : ℕ) : Type :=
  Common.RelaxedExecution (graphAgentSystem w ((toProgram ds hds rule init).runProgram k))
    (((toProgram ds hds rule init).runProgram k).toAlgorithm w)

/-- The position of an agent in an engine run. -/
def ePos {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : Fin w.n :=
  (e.conf t i).1.1

/-- The light of an agent in an engine run. -/
def eLt {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : AMem ds w.D :=
  (e.conf t i).1.2

/-- The lights of the co-located agents, as the uniform view (`collapseView`) shows them. -/
noncomputable def eO {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) : Multiset (AMem ds w.D) :=
  (collapseView ((graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).look (e.adv t)
    (fun j => (e.conf t j).1) i)).others

/-- **The uniform view shows the co-located lights** (`coLights`). -/
theorem eO_eq {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) :
    eO e t i = coLights (ePos e t) (eLt e t) i :=
  MobilityMatters.Survey.Dispersion.Shared.collapseView_look_others_eq_coLights _ (e.adv t)
    (fun j => (e.conf t j).1) i

/-- **The engine move is `stepTo`**: in the system of the program run by `k` agents, whatever the adversary environment and configuration, an agent that chooses `act` goes to `stepTo (maskG w.G) (c i).1 act` (stay and terminate keep the node, `leave q` takes port `q`). Used by `engine_step`. -/
theorem sys_move {ds : ℕ} {hds : 1 ≤ ds} {rule : ARule ds} {init : ∀ D, AMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (env : (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Adv)
    (c : Fin ((toProgram ds hds rule init).runProgram k).agents →
      (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Pos ×
        (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).Light)
    (i : Fin ((toProgram ds hds rule init).runProgram k).agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w ((toProgram ds hds rule init).runProgram k)).move env c i act =
      stepTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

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

/-- A connected underlying graph is connected through the ports. -/
theorem portAdj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PortAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- **The engine run of an admitted instance of `model_async` is an `ARun`.** -/
noncomputable def toARun (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D)
    (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init w w.team) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (Compose.partsOf axes_async familyGoal).initialConf w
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
  hfair := fun i t => hfair i t
  hkn := by
    have h1 : Graphs.AtMostNodes w.team w.n := hw.1
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    have := h1.2
    omega
  hconn := portAdj_of_connected w (hw.2.2.2.2.2.2.1 trivial)

/-- **Every number of epochs ends** on a fair schedule of finitely many agents. -/
theorem epochsBy_exists {ι : Type*} [Fintype ι] (σ : Schedule.RoundSchedule ι) (hf : σ.Fair) :
    ∀ j, ∃ r, EpochsBy σ j r := by
  intro j
  induction j with
  | zero => exact ⟨0, trivial⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    choose u hu using fun i => hf i s
    refine ⟨s + Finset.univ.sup (fun i => u i + 1), s, by omega, hs, fun i => ⟨u i, (hu i).1, ?_,
      (hu i).2⟩⟩
    have : u i + 1 ≤ Finset.univ.sup (fun i => u i + 1) :=
      Finset.le_sup (f := fun i => u i + 1) (Finset.mem_univ i)
    omega

/-- The uniform algorithm of the rule in the parts of `model_async` (communication `local`). -/
noncomputable def toAlg (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) :
    (Compose.partsOf axes_async familyGoal).UniformAlgo :=
  ⟨toProgram ds hds rule init,
    fun hc => absurd (cast (Compose.communicationOf_isNone _) hc) (by decide)⟩

/-- **The registers**: every register an agent holds has at most `C·log₂(k + D) + C` bits. -/
theorem reg_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : LinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w) :
    (Compose.partsOf axes_async familyGoal).RegBoundedOn axes_async w
        ((toProgram ds hds rule init).runProgram w.team) ∧
      (Compose.partsOf axes_async familyGoal).registerBits axes_async w
        ((toProgram ds hds rule init).runProgram w.team) ≤ C * Nat.log2 (w.team + w.D) + C := by
  have hb : ∀ z ∈ ((toProgram ds hds rule init).runProgram w.team).regBits ''
      (Compose.partsOf axes_async familyGoal).usedRegs axes_async w
        ((toProgram ds hds rule init).runProgram w.team),
      z ≤ C * Nat.log2 (w.team + w.D) + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
    let R := toARun ds hds rule init w hw h e htime h0 hnf
    have h1 : Nat.size (e.conf t i).1.2.reg ≤ C * Nat.log2
        (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C := (hC _ _ _ R).1 t i
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    have h3 : C * Nat.log2 (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C =
        C * Nat.log2 (w.team + w.D) + C := by rw [h2]
    change Nat.size r ≤ _
    rw [← hr]
    omega
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

/-- **The time**: the goal holds after `C·k + C` epochs. -/
theorem time_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : LinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team) :
    (Compose.partsOf axes_async familyGoal).EpochTimeBound axes_async
      ((toProgram ds hds rule init).runAlgorithm w.team) w h (C * w.team + C) := by
  intro e htime h0 hok r hr
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  let R := toARun ds hds rule init w hw h e htime h0 hnf
  have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
  have hr' : EpochsBy R.act (C * ((toProgram ds hds rule init).runProgram w.team).agents + C) r := by
    have h3 : C * ((toProgram ds hds rule init).runProgram w.team).agents + C = C * w.team + C := by
      rw [h2]
    rw [h3]; exact hr
  obtain ⟨r', hr'r, hdist, hstay⟩ := (hC _ _ _ R).2 r hr'
  exact ⟨r', hr'r, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-- **The program meets the goal** on every admitted instance. -/
theorem solves (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : LinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w) :
    (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).Solves
      (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change (Compose.partsOf axes_async familyGoal).graphTask axes_async
    ((Compose.partsOf axes_async familyGoal).uniformRun (axes := axes_async) (goal := familyGoal)
      (epochs := true) (toAlg ds hds rule init) () w.team).1 w _
  refine ⟨hag, ⟨Compose.runProgram_silent _ (toAlg ds hds rule init).2 w.team,
    (reg_bound ds hds rule init C hC w hw).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  let R := toARun ds hds rule init w hw h e htime h0 hnf
  obtain ⟨r, hr⟩ := epochsBy_exists R.act R.hfair
    (C * ((toProgram ds hds rule init).runProgram w.team).agents + C)
  obtain ⟨r', -, hdist, hstay⟩ := (hC _ _ _ R).2 r hr
  exact ⟨r', fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-- **The time** is at most `C·k + C` epochs, and is a uniform bound. -/
theorem time_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : LinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w) :
    (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).time
        (toAlg ds hds rule init) w ≤ C * w.team + C ∧
      (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).timeBounded
        (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound ds hds rule init C hC w hw hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

/-- `⌈log₂ (ds·(D + 1))⌉ ≤ ⌈log₂ ds⌉ + log₂ (k + D) + 1` for `k ≥ 1`. -/
theorem clog_mem_le (ds k D : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (1 * (ds * (D + 1))) ≤ Nat.clog 2 ds + Nat.log2 (k + D) + 1 := by
  exact MobilityMatters.Survey.Dispersion.Shared.clog_mem_le ds k D hk

/-- **The memory** in the counted measure: the memory contents used, the register and the
identifier charge, at most `(C + ⌈log₂ ds⌉ + 2)·(log₂ (k + D) + 1)`. -/
theorem bits_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : LinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w) :
    (Compose.composeTCounted axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).bits
        (toAlg ds hds rule init) w ≤
      (C + Nat.clog 2 ds + 2) * Nat.log2 (w.team + w.D) + (C + Nat.clog 2 ds + 2) := by
  have h1 := Compose.composeTCounted_bits_le axes_async familyGoal true
    (Compose.partsOf axes_async familyGoal) (toAlg ds hds rule init) w
  have h2 : (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).bits
      (toAlg ds hds rule init) w ≤
      Nat.clog 2 (1 * (ds * (w.D + 1))) + (C * Nat.log2 (w.team + w.D) + C) := by
    change (Compose.partsOf axes_async familyGoal).instanceBits axes_async w
      ((toProgram ds hds rule init).runProgram w.team) ≤ _
    unfold Compose.Parts.instanceBits
    change Nat.clog 2 _ + _ ≤ _
    have h3 := (reg_bound ds hds rule init C hC w hw).2
    have h4 : ((Compose.partsOf axes_async familyGoal).usedMemory axes_async w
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
  change (Compose.composeTCounted axes_async familyGoal true
    (Compose.partsOf axes_async familyGoal)).bits (toAlg ds hds rule init) w ≤ _ at h1
  omega

/-! ## An admitted instance: one node, one agent -/

/-- The one-node instance `GraphFacts.oneDispInst` is admitted by `model_async`. -/
theorem oneInst_ok :
    (Compose.partsOf axes_async familyGoal).instanceOk axes_async GraphFacts.oneDispInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial,
    GraphFacts.oneDispInst_connected, fun _ => GraphFacts.oneDispInst_connected,
    fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨Compose.partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **The bridge**: a rule with a certificate proves the row `async_3` (its program is
`toProgram ds hds rule init`). -/
theorem async_3_of_linearCert (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds)
    (init : ∀ D, AMem ds D) (C : ℕ) (hC : LinearCert ds rule init C) :
    Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions := by
  unfold Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3
  rw [show model_async = Compose.composeTCounted axes_async familyGoal true
    (Compose.partsOf axes_async familyGoal) from rfl]
  have hadm : ∀ w, Covers (Compose.composeTCounted axes_async familyGoal true
      (Compose.partsOf axes_async familyGoal)) .finite 0 (toAlg ds hds rule init) w →
      (Compose.partsOf axes_async familyGoal).instanceOk axes_async w :=
    fun w hw => (Compose.composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨toAlg ds hds rule init, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨C + Nat.clog 2 ds + 2, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩,
    fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · exact bits_le ds hds rule init C hC w (hadm w hw)
  · exact (time_le ds hds rule init C hC w (hadm w hw)).1
  · exact (time_le ds hds rule init C hC w (hadm w hw)).2
  · exact solves ds hds rule init C hC w (hadm w hw)


end MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge
