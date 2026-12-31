module

public import MobilityMatters.Survey.Dispersion.TourWalkTree
public import MobilityMatters.Survey.Dispersion.Shared.EngineStep
public import MobilityMatters.Survey.Dispersion.GroupDFSRows
public import MobilityMatters.Survey.Dispersion.RingTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Tree
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# The tour walker in the generated models: rings and trees (11 Nov 2026)

`TourWalk.walkProgram` is one index-free program (`Parts.UniformAlgo`).  On every admitted
instance of the generated model of a variant with unique labels, `k ≤ n`, readable co-located
agents, no faults and the synchronous timing, its engine runs are runs of the abstract
`TourWalk.Run` (`toRun`).  Whenever every such run has every agent settled at a round `T`, the
program meets the goal within `T` rounds (`walk_time_le_of`).

On a ring `T = k` (`TourWalkRing.Run.all_settled_ring`), and the memory is at most
`⌈log₂ 6⌉ = 3` bits (two roles, and a register that is `none` or one of the two ports of the
node).  Rows: `obligation_Kshemkalyani2025Almost_ring_1` (memory `O(log k)`, time `O(k)`),
`obligation_Augustine2018Tradeoffs_ring_0` (memory `O(log n)`, time `O(n)`, with `k = n`) and
`obligation_optimal_time_ring` (the claim of `ring_1` and the lower bound `Ω(k)` of
`RingTimeLower`), all over `model_ring`, exactly as generated.

On a tree `T = 2 k` (`TourWalkTree.Run.all_settled_tree`), and the memory is at most
`⌈log₂ 2 (Δ + 1)⌉` bits.  Rows: `obligation_Kshemkalyani2025Almost_tree_1` (memory
`O(log (k + Δ))`, time `O(k)`) and `obligation_Augustine2018Tradeoffs_tree_0` (memory `O(log n)`,
time `O(n)`, with `k = n`), over `model_tree`, exactly as generated.
-/

namespace MobilityMatters.Survey.Dispersion.TourWalkRows

open Classical
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Survey.Dispersion.TourWalk

/-! ## The engine run is a `TourWalk.Run` -/

section bridge

variable {w : GraphAgentInstance} {k : ℕ}

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := walkProgram.runProgram k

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

theorem light_with_label (m : Mem w.D) (l : Option ℕ) (h : m.label = l) :
    ({ m with label := l } : Mem w.D) = m := by
  cases m; cases h; rfl

/-- **One engine round of an active agent that follows the program.** -/
theorem engine_step
    (e : Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w))
    (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = UniformRotor.moveTo (maskG w.G) (ePos e t i)
        (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i =
        (rule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).1 := by
  exact Shared.engine_step_gen walkProgram (fun D deg arr me O => rule D deg arr me O)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rule_label _ _ _ _ _) e t i hf ha

end bridge

/-- **The run of an admitted synchronous fault-free instance is a `TourWalk.Run`.** -/
noncomputable def toRun (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (hsync : IsFSync e.sched) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) : Run w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  lt := eLt e
  O := eO e
  hO := mem_eO e
  hstep := fun t i => engine_step e t i (hnf t i) (by rw [hsync t]; trivial)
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
    exact ⟨rfl, rfl⟩

/-! ## The solver and its time, from a settling round -/

section solver

variable (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
  (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
  (hsync : axes.timing = .sync) (hknow : axes.knowledge ≠ .boundN)

/-- The uniform algorithm of the tour walker, for axes whose communication is not `none`. -/
noncomputable def walkAlg : (partsOf axes familyGoal).UniformAlgo :=
  ⟨walkProgram, fun hc => walkProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)⟩

/-- A **settling round** of the instance: every run of the instance has every agent settled at
the round `T`. -/
def Settling (w : GraphAgentInstance) (T : ℕ) : Prop :=
  ∀ (R : Run w.n w.D (P w.team).agents), R.G = maskG w.G → (P w.team).agents ≤ w.n →
    ∀ i, R.IsSet T i

include hf hids hcount hsync in
/-- **Every admitted run is dispersed for ever from a settling round on.** -/
theorem walk_run_final (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h) (hok : (partsOf axes familyGoal).execOk axes w h e)
    (T : ℕ) (hT : Settling w T)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (∀ a b, a ≠ b → ePos e T a ≠ ePos e T b) ∧ ∀ t, T ≤ t → ∀ a, ePos e t a = ePos e T a := by
  have hnf : NoFaults e := by
    exact execOk_noFaults hf hok hglob
  have hfs : IsFSync e.sched := by
        change (timingOf axes.timing).predicate e.sched at htime
        rw [hsync] at htime; exact htime
  let R := toRun axes w hids hw h e hfs h0 hnf
  have hkn : (P w.team).agents ≤ w.n := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  exact R.final (hT R rfl hkn)

include hf hids hcount hsync in
/-- **The time bound** from a settling round. -/
theorem walk_timeBound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (T : ℕ) (hT : Settling w T)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).TimeBound axes ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (walkAlg axes hcomm) () w.team).1
      w h T := by
  intro e htime h0 hok
  obtain ⟨hd, hs⟩ := walk_run_final axes hf hids hcount hsync w hw h e htime h0 hok T hT hglob
  refine ⟨T, by omega, ?_⟩
  exact ⟨fun a b _ _ hab => hd a b hab, fun t' ht' a _ => hs t' ht' a⟩

include hf hids hcount hsync in
/-- **The tour walker meets the goal** on every admitted instance with a settling round. -/
theorem walk_solves (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w) (T : ℕ)
    (hT : Settling w T)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (walkAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (walkAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent walkProgram (walkAlg axes hcomm).2 w.team,
    (partsOf axes familyGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨hd, hs⟩ := walk_run_final axes hf hids hcount hsync w hw h e htime h0 hok T hT hglob
  exact ⟨T, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

include hf hids hcount hsync in
/-- The time of the tour walker is at most a settling round, and is a uniform bound. -/
theorem walk_time_le_of (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w) (T : ℕ)
    (hT : Settling w T)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (walkAlg axes hcomm) w ≤ T ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded (walkAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB := walk_timeBound axes hcomm hf hids hcount hsync w hw hag T hT hglob
  exact ⟨leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

/-! ## The memory -/

include hf hids hsync hknow in
/-- **The memory of the tour walker is at most `⌈log₂ (2 (B + 1))⌉` bits** whenever every node
has at most `B` ports: the register of an agent is `none` or a port of its node. -/
theorem walk_bits_le (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w) (B : ℕ)
    (hB : ∀ v, w.G.degree v ≤ B)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (walkAlg axes hcomm) w ≤
      Nat.clog 2 (2 * (B + 1)) := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes familyGoal).registerBits_of_not_usesReg axes w (P w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    let S := Finset.univ.filter (fun o : Option (Fin w.D) => ∀ q, o = some q → q.val < B)
    have hsub : (partsOf axes familyGoal).usedMemory axes w (P w.team) ⊆
        (Finset.univ : Finset (Fin (P w.team).states)) ×ˢ
          ((Finset.univ : Finset (Fin (P w.team).dataStates)) ×ˢ S) := by
      intro x hx
      simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h, e, t, i, htime, h0, hok, -, hx⟩ := hx
      have hnf : NoFaults e := by
        exact execOk_noFaults hf hok hglob
      have hfs : IsFSync e.sched := by
        change (timingOf axes.timing).predicate e.sched at htime
        rw [hsync] at htime; exact htime
      let R := toRun axes w hids hw h e hfs h0 hnf
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
      rw [← hx]
      intro q hq
      exact lt_of_lt_of_le (R.ent_valid t i q hq) (hB _)
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    have : S.card ≤ B + 1 := UniformRotorUpper.card_small_entries B w.D
    show 1 * (2 * S.card) ≤ 2 * (B + 1)
    omega

end solver

/-! ## Rings -/

/-- **On a ring the tour walker settles every agent within `k` rounds** (any axes whose topology
is `ring`). -/
theorem settling_ring {axes : GraphAgentAxes} (htop : axes.topology = .ring)
    (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w) : Settling w w.team := by
  intro R hG hkn i
  letI := w.hAdj
  have hring : Graphs.IsRing w.H := by
    have h : (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok w := hw.2.2.2.2.2.1
    exact (show (topologyOf .ring).ok w from by simpa [topologyOfAxes, htop] using h)
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hdeg : ∀ v, R.G.degree v = 2 := by
    intro v; rw [hG, maskG_degree, GraphFacts.degree_eq_H w v]; exact hring.2 v
  have := TourWalkRing.Run.all_settled_ring R w.H (by rw [hG]; exact (maskInst w).compat) hring.2 hring.1
    hdeg hkn i
  exact (R.settled_le this w.team hag.le).1

/-- The memory of the tour walker on a ring: at most `3` bits. -/
theorem ring_bits_of (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hsync : axes.timing = .sync)
    (hknow : axes.knowledge ≠ .boundN) (htop : axes.topology = .ring)
    (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (walkAlg axes hcomm) w ≤ 3 := by
  letI := w.hAdj
  have hring : Graphs.IsRing w.H := by
    have h : (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok w := hw.2.2.2.2.2.1
    exact (show (topologyOf .ring).ok w from by simpa [topologyOfAxes, htop] using h)
  have h := walk_bits_le axes hcomm hf hids hsync hknow w hw 2 (by
    intro v; rw [GraphFacts.degree_eq_H w v]; exact (hring.2 v).le) hglob
  have h6 : Nat.clog 2 (2 * (2 + 1)) = 3 := by decide
  omega

theorem ring_time (w : GraphAgentInstance) (hw : (partsOf axes_ring familyGoal).instanceOk axes_ring w) :
    (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).time (walkAlg axes_ring (by decide)) w ≤ w.team ∧
      (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).timeBounded (walkAlg axes_ring (by decide)) w :=
  walk_time_le_of axes_ring (by decide) rfl rfl rfl rfl w hw _ (settling_ring rfl w hw)

theorem ring_bits (w : GraphAgentInstance) (hw : (partsOf axes_ring familyGoal).instanceOk axes_ring w) :
    (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).bits (walkAlg axes_ring (by decide)) w ≤ 3 :=
  ring_bits_of axes_ring (by decide) rfl rfl rfl (by decide) rfl w hw

theorem ring_solves (w : GraphAgentInstance) (hw : (partsOf axes_ring familyGoal).instanceOk axes_ring w) :
    (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).Solves (walkAlg axes_ring (by decide)) w :=
  walk_solves axes_ring (by decide) rfl rfl rfl rfl w hw _ (settling_ring rfl w hw)

/-- The three-node ring with one agent is an admitted instance of `model_ring`. -/
theorem ringInst_ok_ring : (partsOf axes_ring familyGoal).instanceOk axes_ring (RingTimeLower.ringInst 0 1 le_rfl) :=
  RingTimeLower.ringInst_ok axes_ring 0 1 le_rfl (by omega) rfl rfl rfl (Or.inl rfl)
    (Or.inr rfl) rfl

/-- **Row `ring_1`** ([Kshemkalyani2025Almost]): memory `O(log k)`, time `O(k)`, every team,
every start, over `model_ring`, exactly as generated.  The tour walker uses at most `3` bits and
`k` rounds. -/
theorem obligation_Kshemkalyani2025Almost_ring_1_walk :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_ring_1 model_ring
      model_ring_assumptions := by
  have hknow : axes_ring.knowledge ≠ .boundN := by decide
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_ring_1
  rw [show model_ring = composeTCounted axes_ring familyGoal false (partsOf axes_ring familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)) .finite 0
      (walkAlg axes_ring (by decide)) w → (partsOf axes_ring familyGoal).instanceOk axes_ring w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkAlg axes_ring (by decide), 0, ⟨⟨RingTimeLower.ringInst 0 1 le_rfl, ?_⟩, trivial,
    ⟨4, fun w hw => ?_⟩, ⟨⟨1, fun w hw => ?_⟩, fun w hw => (ring_time w (hadm w hw)).2⟩,
    fun w hw => ring_solves w (hadm w hw)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 ringInst_ok_ring)
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`): `3 + ⌈log₂ k⌉` bits
    have h1 := ring_bits w (hadm w hw)
    have h2 := composeTCounted_bits_le axes_ring familyGoal false (partsOf axes_ring familyGoal)
      (walkAlg axes_ring (by decide)) w
    have h3 := clog_le_log2_succ w.team
    show (composeTCounted axes_ring familyGoal false (partsOf axes_ring familyGoal)).bits (walkAlg axes_ring (by decide)) w ≤
      4 * Nat.log2 w.team + 4
    omega
  · have := (ring_time w (hadm w hw)).1
    show (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).time (walkAlg axes_ring (by decide)) w ≤
      1 * w.team + 1
    omega

/-- **Row `ring_0`** ([Augustine2018Tradeoffs]): memory `O(log n)`, time `O(n)`, on the instances
with `k = n` (the source's precondition, an instance predicate of the generated obligation), over
`model_ring`, exactly as generated. -/
theorem obligation_Augustine2018Tradeoffs_ring_0_walk :
    Claims.dispersion.obligation_Augustine2018Tradeoffs_ring_0 model_ring
      model_ring_assumptions := by
  have hknow : axes_ring.knowledge ≠ .boundN := by decide
  unfold Claims.dispersion.obligation_Augustine2018Tradeoffs_ring_0
  rw [show model_ring = composeTCounted axes_ring familyGoal false (partsOf axes_ring familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)) .finite 0
      (walkAlg axes_ring (by decide)) w → (partsOf axes_ring familyGoal).instanceOk axes_ring w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkAlg axes_ring (by decide), 0, ⟨⟨RingTimeLower.ringInst 0 3 (by norm_num), ?_, rfl⟩,
    trivial, ⟨4, fun w hw => ?_⟩, ⟨⟨1, fun w hw => ?_⟩, fun w hw => (ring_time w (hadm w hw.1)).2⟩,
    fun w hw => ring_solves w (hadm w hw.1)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (RingTimeLower.ringInst_ok axes_ring 0 3 (by norm_num) le_rfl rfl rfl rfl (Or.inl rfl)
        (Or.inr rfl) rfl))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`); here `k = n`
    have h1 := ring_bits w (hadm w hw.1)
    have h2 := composeTCounted_bits_le axes_ring familyGoal false (partsOf axes_ring familyGoal)
      (walkAlg axes_ring (by decide)) w
    have h3 := clog_le_log2_succ w.n
    have hkn : w.team = w.n := hw.2
    have hd : Nat.clog 2 w.team = Nat.clog 2 w.n := by rw [hkn]
    show (composeTCounted axes_ring familyGoal false (partsOf axes_ring familyGoal)).bits (walkAlg axes_ring (by decide)) w ≤
      4 * Nat.log2 w.n + 4
    omega
  · have h1 := (ring_time w (hadm w hw.1)).1
    have h2 : w.team = w.n := hw.2
    show (composeU axes_ring familyGoal false (partsOf axes_ring familyGoal)).time (walkAlg axes_ring (by decide)) w ≤
      1 * w.n + 1
    omega

/-- **Row `optimal_time_ring`**: the claim of `ring_1` (memory `O(log k)`, time `O(k)`) and the
time lower bound `Ω(k)` (`RingTimeLower`), over `model_ring`, exactly as generated. -/
theorem obligation_optimal_time_ring_walk :
    Claims.dispersion.obligation_optimal_time_ring model_ring model_ring_assumptions :=
  ⟨obligation_Kshemkalyani2025Almost_ring_1_walk,
    RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_ring_0_generated⟩

#print axioms obligation_Kshemkalyani2025Almost_ring_1_walk
#print axioms obligation_Augustine2018Tradeoffs_ring_0_walk
#print axioms obligation_optimal_time_ring_walk

/-! ## Trees -/

/-- **On a tree the tour walker settles every agent within `2 k` rounds.** -/
theorem settling_tree (w : GraphAgentInstance) (hw : (partsOf axes_tree familyGoal).instanceOk axes_tree w) :
    Settling w (2 * w.team) := by
  intro R hG hkn i
  letI := w.hAdj
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hdeg : ∀ v, R.G.degree v = w.H.degree v := by
    intro v; rw [hG, maskG_degree]; exact GraphFacts.degree_eq_H w v
  have := TourWalkTree.Run.all_settled_tree R w.H (by rw [hG]; exact (maskInst w).compat) htree hdeg hkn i
  exact (R.settled_le this (2 * w.team) (by rw [hag])).1

theorem tree_time (w : GraphAgentInstance) (hw : (partsOf axes_tree familyGoal).instanceOk axes_tree w) :
    (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).time (walkAlg axes_tree (by decide)) w ≤
        2 * w.team ∧
      (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).timeBounded (walkAlg axes_tree (by decide)) w :=
  walk_time_le_of axes_tree (by decide) rfl rfl rfl rfl w hw _ (settling_tree w hw)

theorem tree_solves (w : GraphAgentInstance) (hw : (partsOf axes_tree familyGoal).instanceOk axes_tree w) :
    (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).Solves (walkAlg axes_tree (by decide)) w :=
  walk_solves axes_tree (by decide) rfl rfl rfl rfl w hw _ (settling_tree w hw)

theorem tree_bits_degree (w : GraphAgentInstance) (hw : (partsOf axes_tree familyGoal).instanceOk axes_tree w) :
    (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).bits (walkAlg axes_tree (by decide)) w ≤
      Nat.log2 w.D + 4 := by
  have h := walk_bits_le axes_tree (by decide) rfl rfl rfl (by decide) w hw w.D
    (fun v => w.G.degree_le v)
  exact h.trans ((Nat.clog_mono_right 2 (by omega)).trans (GroupDFSRows.clog_three_le w.D))

theorem tree_bits_size (w : GraphAgentInstance) (hw : (partsOf axes_tree familyGoal).instanceOk axes_tree w) :
    (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).bits (walkAlg axes_tree (by decide)) w ≤
      Nat.log2 w.n + 4 := by
  have h := walk_bits_le axes_tree (by decide) rfl rfl rfl (by decide) w hw w.n
    (fun v => Shared.portGraph_degree_le_n w.G v)
  exact h.trans ((Nat.clog_mono_right 2 (by omega)).trans (GroupDFSRows.clog_three_le w.n))

/-- **Row `tree_1`** ([Kshemkalyani2025Almost]): memory `O(log (k + Δ))`, time `O(k)`, every
team, every start, over `model_tree`, exactly as generated.  The tour walker uses at most
`log₂ Δ + 4` bits and `2 k` rounds. -/
theorem obligation_Kshemkalyani2025Almost_tree_1_walk :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_1 model_tree
      model_tree_assumptions := by
  have hknow : axes_tree.knowledge ≠ .boundN := by decide
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_1
  rw [show model_tree = composeTCounted axes_tree familyGoal false (partsOf axes_tree familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)) .finite 0
      (walkAlg axes_tree (by decide)) w → (partsOf axes_tree familyGoal).instanceOk axes_tree w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkAlg axes_tree (by decide), 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨5, fun w hw => ?_⟩, ⟨⟨2, fun w hw => ?_⟩, fun w hw => (tree_time w (hadm w hw)).2⟩,
    fun w hw => tree_solves w (hadm w hw)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_tree rfl (Or.inr rfl)))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`)
    have h1 := tree_bits_degree w (hadm w hw)
    have h2 : Nat.log2 w.D ≤ Nat.log2 (w.team + w.D) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    have h4 := composeTCounted_bits_le axes_tree familyGoal false (partsOf axes_tree familyGoal)
      (walkAlg axes_tree (by decide)) w
    have h3 := clog_le_log2_add w.team w.D
    show (composeTCounted axes_tree familyGoal false (partsOf axes_tree familyGoal)).bits (walkAlg axes_tree (by decide)) w ≤
      5 * Nat.log2 (w.team + w.D) + 5
    omega
  · have := (tree_time w (hadm w hw)).1
    show (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).time (walkAlg axes_tree (by decide)) w ≤
      2 * w.team + 2
    omega

/-- **Row `tree_0`** ([Augustine2018Tradeoffs]): memory `O(log n)`, time `O(n)`, on the instances
with `k = n` (the source's precondition, an instance predicate of the generated obligation), over
`model_tree`, exactly as generated. -/
theorem obligation_Augustine2018Tradeoffs_tree_0_walk :
    Claims.dispersion.obligation_Augustine2018Tradeoffs_tree_0 model_tree
      model_tree_assumptions := by
  have hknow : axes_tree.knowledge ≠ .boundN := by decide
  unfold Claims.dispersion.obligation_Augustine2018Tradeoffs_tree_0
  rw [show model_tree = composeTCounted axes_tree familyGoal false (partsOf axes_tree familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)) .finite 0
      (walkAlg axes_tree (by decide)) w → (partsOf axes_tree familyGoal).instanceOk axes_tree w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkAlg axes_tree (by decide), 0, ⟨⟨GraphFacts.oneDispInst, ?_, rfl⟩, trivial,
    ⟨5, fun w hw => ?_⟩, ⟨⟨2, fun w hw => ?_⟩, fun w hw => (tree_time w (hadm w hw.1)).2⟩,
    fun w hw => tree_solves w (hadm w hw.1)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_tree rfl (Or.inr rfl)))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`); here `k = n`
    have := tree_bits_size w (hadm w hw.1)
    have h2 := composeTCounted_bits_le axes_tree familyGoal false (partsOf axes_tree familyGoal)
      (walkAlg axes_tree (by decide)) w
    have h3 := clog_le_log2_succ w.n
    have hkn : w.team = w.n := hw.2
    have hd : Nat.clog 2 w.team = Nat.clog 2 w.n := by rw [hkn]
    show (composeTCounted axes_tree familyGoal false (partsOf axes_tree familyGoal)).bits (walkAlg axes_tree (by decide)) w ≤
      5 * Nat.log2 w.n + 5
    omega
  · have h1 := (tree_time w (hadm w hw.1)).1
    have h2 : w.team = w.n := hw.2
    show (composeU axes_tree familyGoal false (partsOf axes_tree familyGoal)).time (walkAlg axes_tree (by decide)) w ≤
      2 * w.n + 2
    omega

#print axioms obligation_Kshemkalyani2025Almost_tree_1_walk
#print axioms obligation_Augustine2018Tradeoffs_tree_0_walk

end MobilityMatters.Survey.Dispersion.TourWalkRows
