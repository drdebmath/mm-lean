module

public import MobilityMatters.Survey.Dispersion.GroupDFSRun
public import MobilityMatters.Survey.Dispersion.UniformRotorUpper
public import MobilityMatters.Survey.Dispersion.Shared.EngineStep
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Dispersion.Rooted
public import MobilityMatters.Formalization.Claims.Dispersion.TreeRooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.TreeRooted
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# The group DFS in the generated models of rooted dispersion (6 Nov 2026)

`GroupDFS.dfsProgram` (`GroupDFS.lean`) is **one index-free program** (`Parts.UniformAlgo`).
On every admitted instance of the generated model of a variant with unique labels, `k ≤ n`, a
connected topology, a **rooted** start, readable co-located agents, no faults and the
**synchronous** timing, its engine runs are runs of the abstract `GroupDFS.Run` (`toRun`), so:

* it **disperses** within `2 ∑ deg + 3 = 4 m + 3` rounds, `m` the number of edges
  (`dfs_timeBound`, from `Run.disperses_deg` and the degree sum `sum_degree_le`);
* on a **tree** it disperses within `4 k + 3` rounds, `k` the team (`dfs_timeBound_tree`): the
  total scan count is at most the number of ordered pairs of adjacent settled nodes, which is
  `2 (|S| - 1)` on a tree (`EInv.sum_le_pairs`, `pairs_le_tree`);
* its memory (`instanceBits`, the memory contents the agents take on the instance; the label is
  not counted) is at most `⌈log₂ 3 (n + 1)⌉ ≤ log₂ n + 4` bits, since the register of an agent is
  always a port of its node (`Run.ent_valid`), and at most `⌈log₂ 3 (D + 1)⌉ ≤ log₂ D + 4` bits.

The rows: `obligation_Augustine2018Tradeoffs_rooted_0` (memory `O(log n)`, time `O(m)`, with the
source's precondition `k = n` as the instance predicate) and
`obligation_Kshemkalyani2025Almost_tree_rooted_1` (memory `O(log (k + Δ))`, time `O(k)`), both
over the generated models, exactly as generated.
-/

namespace MobilityMatters.Survey.Dispersion.GroupDFSRows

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
open MobilityMatters.Survey.Dispersion.GroupDFS

/-! ## The engine run is a `GroupDFS.Run` -/

section bridge

variable {w : GraphAgentInstance} {k : ℕ}

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := dfsProgram.runProgram k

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

/-- A memory `m` is among the memories `eO e t i` that agent `i` sees at round `t` exactly when some
other agent `a ≠ i` is at the same node as `i` and holds `m`. It is the membership
characterisation of the uniform view, and is supplied as the field `hO` of `toRun`. -/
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

/-- Overwriting the label of a memory `m` with its own label `l` leaves `m` unchanged. It is used in
`engine_step` to remove the label update from the memory written by the engine. -/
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
  exact Shared.engine_step_gen dfsProgram (fun D deg arr me O => rule D deg arr me O)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rule_label _ _ _ _ _) e t i hf ha

end bridge

/-- **The run of an admitted synchronous instance with a rooted start is a `GroupDFS.Run`.** -/
noncomputable def toRun (axes : GraphAgentAxes) (w : GraphAgentInstance)
    {goal : GraphAgentGoal}
    (hids : axes.ids = .unique) (hinit : axes.initial = .rooted)
    (hconn : w.H.Connected) (hw : (partsOf axes goal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (hsync : IsFSync e.sched) (h0 : e.conf 0 = (partsOf axes goal).initialConf w (P w.team) h)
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
  root := w.start ⟨0, w.hteam⟩
  hroot := by
    intro i
    unfold ePos; rw [h0]
    have hr : (initialOf axes.initial).ok w.start := hw.2.2.2.2.1
    rw [hinit] at hr
    exact hr _ _
  hk := by rw [h]; exact w.hteam
  hconn := UniformRotorSolver.padj_of_connected_mask w hconn

/-! ## The solver and its time -/

section solver

variable (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
  (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
  (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
  (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)

/-- The uniform algorithm of the group DFS, for axes whose communication is not `none`. -/
noncomputable def dfsAlg : (partsOf axes familyGoal).UniformAlgo :=
  ⟨dfsProgram, fun hc => dfsProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)⟩

include hf hids hcount hinit hsync htop in
/-- **Every admitted run ends with every agent settled**, within `2 B + 3` rounds whenever `B`
bounds the total scan count of the invariant rounds of the run. -/
theorem dfs_run_final (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (P w.team)) ((P w.team).toAlgorithm w))
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h) (hok : (partsOf axes familyGoal).execOk axes w h e)
    (B : ℕ) (hB : ∀ (R : Run w.n w.D (P w.team).agents), R.G = maskG w.G →
      ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ T, T ≤ 2 * B + 3 ∧
      (∀ a b, a ≠ b → ePos e T a ≠ ePos e T b) ∧ ∀ t, T ≤ t → ∀ a, ePos e t a = ePos e T a := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  have hnf : NoFaults e := execOk_noFaults hf hok hglob
  have hfs : IsFSync e.sched := by rw [hsync] at htime; exact htime
  let R := toRun axes w hids hinit hconn hw h e hfs h0 hnf
  have hkn : (P w.team).agents ≤ w.n := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  obtain ⟨T, hT, hF⟩ := R.reach hkn B (hB R rfl)
  exact ⟨T, hT, hF.disperses⟩


include hf hids hcount hinit hsync htop in
/-- **The time bound**: `4 m + 3` rounds, `m` the number of edges, is a uniform bound on the
time of the goal over the admitted runs. -/
theorem dfs_timeBound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (B : ℕ)
    (hB : ∀ (R : Run w.n w.D (P w.team).agents), R.G = maskG w.G →
      ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).TimeBound axes ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (dfsAlg axes hcomm) () w.team).1
      w h (2 * B + 3) := by
  intro e htime h0 hok
  obtain ⟨T, hT, hd, hs⟩ :=
    dfs_run_final axes hf hids hcount hinit hsync htop w hw h e htime h0 hok B hB hglob
  refine ⟨T, by omega, ?_⟩
  exact ⟨fun a b _ _ hab => hd a b hab, fun t' ht' a _ => hs t' ht' a⟩

/-- The total scan count of a run on the instance is at most twice the number of edges. -/
theorem scan_le_edges (w : GraphAgentInstance) {k : ℕ} :
    ∀ (R : Run w.n w.D k), R.G = maskG w.G →
      ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ 2 * instanceEdges w := by
  intro R hG t g e rest c par hI
  exact hI.sum_le_deg.trans (by rw [hG]; exact GraphFacts.sum_degree_le w)

include hf hids hcount hinit hsync htop in
/-- **The group DFS meets the goal on every admitted instance.** -/
theorem dfs_solves (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (dfsAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (dfsAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent dfsProgram (dfsAlg axes hcomm).2 w.team,
    (partsOf axes familyGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, -, hd, hs⟩ := dfs_run_final axes hf hids hcount hinit hsync htop w hw h e htime h0
    hok _ (scan_le_edges w) hglob
  exact ⟨T, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

include hf hids hcount hinit hsync htop in
/-- The time of the group DFS is at most `2 B + 3` and is a uniform bound, whenever `B` bounds
the total scan count of the runs on the instance. -/
theorem dfs_time_le_of (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w) (B : ℕ)
    (hB : ∀ (R : Run w.n w.D (P w.team).agents), R.G = maskG w.G →
      ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (dfsAlg axes hcomm) w ≤ 2 * B + 3 ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded (dfsAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT := dfs_timeBound axes hcomm hf hids hcount hinit hsync htop w hw hag B hB hglob
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

include hf hids hcount hinit hsync htop in
/-- **`4 m + 3` rounds**, `m` the number of edges. -/
theorem dfs_time_le_edges (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (dfsAlg axes hcomm) w ≤ 4 * instanceEdges w + 3 ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded (dfsAlg axes hcomm) w := by
  have := dfs_time_le_of axes hcomm hf hids hcount hinit hsync htop w hw _ (scan_le_edges w) hglob
  exact ⟨this.1.trans (by omega), this.2⟩

/-! ## The memory -/

include hknow in
/-- The memory of the group DFS is at most `⌈log₂ (3 (D + 1))⌉` bits: one state, three data
values and the port register. -/
theorem dfs_bits_le_degree (w : GraphAgentInstance) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (dfsAlg axes hcomm) w ≤ Nat.clog 2 (3 * (w.D + 1)) := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes familyGoal).registerBits_of_not_usesReg axes w (P w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    show 1 * (3 * (w.D + 1)) ≤ 3 * (w.D + 1)
    omega

include hf hids hinit hsync htop hknow in
/-- **The memory of the group DFS is at most `⌈log₂ (3 (n + 1))⌉` bits** on every admitted
instance: the register of an agent is a port of its node, below `n`. -/
theorem dfs_bits_le_size (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (dfsAlg axes hcomm) w ≤
      Nat.clog 2 (3 * (w.n + 1)) := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes familyGoal).registerBits_of_not_usesReg axes w (P w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    let S := Finset.univ.filter (fun o : Option (Fin w.D) => ∀ q, o = some q → q.val < w.n)
    have hsub : (partsOf axes familyGoal).usedMemory axes w (P w.team) ⊆
        (Finset.univ : Finset (Fin (P w.team).states)) ×ˢ
          ((Finset.univ : Finset (Fin (P w.team).dataStates)) ×ˢ S) := by
      intro x hx
      simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h, e, t, i, htime, h0, hok, -, hx⟩ := hx
      have hnf : NoFaults e := execOk_noFaults hf hok hglob
      have hfs : IsFSync e.sched := by
        change (timingOf axes.timing).predicate e.sched at htime
        rw [hsync] at htime; exact htime
      let R := toRun axes w hids hinit hconn hw h e hfs h0 hnf
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
      rw [← hx]
      intro q hq
      have hb := R.ent_valid t i q hq
      exact lt_of_lt_of_le hb (Shared.portGraph_degree_le_n _ _)
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    have : S.card ≤ w.n + 1 := UniformRotorUpper.card_small_entries w.n w.D
    show 1 * (3 * S.card) ≤ 3 * (w.n + 1)
    omega

end solver

/-- `⌈log₂ (3 (x + 1))⌉ ≤ log₂ x + 4`. -/
theorem clog_three_le (x : ℕ) : Nat.clog 2 (3 * (x + 1)) ≤ Nat.log2 x + 4 :=
  (Nat.clog_mono_right 2 (by omega)).trans (GraphFacts.clog_five_le x)

/-! ## Rooted dispersion on arbitrary graphs: `rooted_0` -/

/-- Row `rooted_0` ([Augustine2018Tradeoffs]): memory `O(log n)`, time `O(m)`, on the instances
with `k = n` (the source's precondition, an instance predicate of the generated obligation).
The group DFS meets it on every admitted instance, `k = n` or not. -/
theorem obligation_Augustine2018Tradeoffs_rooted_0_dfs :
    Claims.dispersion.obligation_Augustine2018Tradeoffs_rooted_0 model_rooted
      model_rooted_assumptions := by
  have hknow : axes_rooted.knowledge ≠ .boundN := by decide
  have hcomm : axes_rooted.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Augustine2018Tradeoffs_rooted_0
  rw [show model_rooted = composeTCounted axes_rooted familyGoal false (partsOf axes_rooted familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal)) .finite 0
      (dfsAlg axes_rooted hcomm) w → (partsOf axes_rooted familyGoal).instanceOk axes_rooted w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨dfsAlg axes_rooted hcomm, 0, ⟨GraphFacts.oneDispInst, ?_, rfl⟩, trivial, ?_,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => ?_⟩, ?_⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_rooted rfl (Or.inl rfl)))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`); here `k = n`
    refine ⟨5, fun w hw => ?_⟩
    have := (dfs_bits_le_size axes_rooted hcomm rfl rfl rfl rfl trivial hknow w
      (hadm w hw.1)).trans (clog_three_le w.n)
    have h1 := composeTCounted_bits_le axes_rooted familyGoal false
      (partsOf axes_rooted familyGoal) (dfsAlg axes_rooted hcomm) w
    have h3 := clog_le_log2_succ w.n
    have hkn : w.team = w.n := hw.2
    have hd : Nat.clog 2 w.team = Nat.clog 2 w.n := by rw [hkn]
    show (composeTCounted axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).bits (dfsAlg axes_rooted hcomm) w ≤
      5 * Nat.log2 w.n + 5
    omega
  · have := (dfs_time_le_edges axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw.1)).1
    show (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).time (dfsAlg axes_rooted hcomm) w ≤
      4 * instanceEdges w + 4
    omega
  · exact (dfs_time_le_edges axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw.1)).2
  · intro w hw
    exact dfs_solves axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw.1)

#print axioms obligation_Augustine2018Tradeoffs_rooted_0_dfs

end MobilityMatters.Survey.Dispersion.GroupDFSRows

/-! ## Rooted dispersion on trees: `tree_rooted_1` -/

namespace MobilityMatters.Survey.Dispersion.GroupDFSRows

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Survey.Dispersion.GroupDFS
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

/-- **In an acyclic graph, a set of nodes connected within itself has at most `2 |S|` ordered
pairs of adjacent nodes**: the graph it induces is a tree, with `|S| - 1` edges. -/
theorem pairs_le_tree (w : GraphAgentInstance) (hacyc : w.H.IsAcyclic) (S : Finset (Fin w.n))
    (r : Fin w.n) (hr : r ∈ S)
    (hconnS : ∀ v ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ w.H.Adj x y) r v) :
    (Finset.univ.filter
      (fun x : Fin w.n × Fin w.n => x.1 ∈ S ∧ x.2 ∈ S ∧ w.H.Adj x.1 x.2)).card ≤ 2 * S.card := by
  let G' := w.H.induce (S : Set (Fin w.n))
  have hreach : ∀ v, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ w.H.Adj x y) r v →
      ∀ hv : v ∈ S, G'.Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro v hrv
    induction hrv with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hc
      obtain ⟨hb, -, hadj⟩ := hbc
      exact (ih hb).trans (SimpleGraph.Adj.reachable (G := G') (u := ⟨_, hb⟩) (v := ⟨_, hc⟩) hadj)
  have hconn : G'.Connected := by
    have : Nonempty (S : Set (Fin w.n)) := ⟨⟨r, hr⟩⟩
    exact ⟨fun a b => (hreach a.1 (hconnS a.1 a.2) a.2).symm.trans
      (hreach b.1 (hconnS b.1 b.2) b.2)⟩
  have htree : G'.IsTree := ⟨hconn, hacyc.induce _⟩
  have h1 := htree.card_edgeFinset
  have h2 := G'.two_mul_card_edgeFinset
  have h3 : (Finset.univ.filter
      (fun x : Fin w.n × Fin w.n => x.1 ∈ S ∧ x.2 ∈ S ∧ w.H.Adj x.1 x.2)) =
      (Finset.univ.filter (fun x : ↥(S : Set (Fin w.n)) × ↥(S : Set (Fin w.n)) =>
        G'.Adj x.1 x.2)).image (fun x => (x.1.1, x.2.1)) := by
    ext ⟨a, b⟩
    constructor
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Finset.mem_image.2 ⟨(⟨a, h.1⟩, ⟨b, h.2.1⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.2⟩, rfl⟩
    · intro h
      obtain ⟨⟨⟨a', ha⟩, ⟨b', hb⟩⟩, hx, he⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨ha, hb, hx⟩
  rw [h3]
  refine Finset.card_image_le.trans ?_
  have hS : Fintype.card (S : Set (Fin w.n)) = S.card := by simp
  have : (Finset.univ.filter (fun x : ↥(S : Set (Fin w.n)) × ↥(S : Set (Fin w.n)) =>
      G'.Adj x.1 x.2)).card = 2 * G'.edgeFinset.card := by
    rw [h2]
  rw [this]
  have h1' : G'.edgeFinset.card + 1 = S.card := by rw [← hS]; convert h1
  omega

/-- **On an acyclic graph the total scan count is at most `2 k`.** -/
theorem scan_le_team_tree (w : GraphAgentInstance) (hacyc : w.H.IsAcyclic) {k : ℕ} :
    ∀ (R : GroupDFS.Run w.n w.D k), R.G = maskG w.G →
      ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ 2 * k := by
  intro R hG t g e rest c par hI
  let S := Finset.univ.filter (fun v => R.Occ t v)
  have hpadj : ∀ x y, PAdj R.G x y → w.H.Adj x y := by
    intro x y h
    rw [hG] at h
    exact ((maskInst w).compat x y).2 h
  have hsub : Finset.univ.filter
      (fun x : Fin w.n × Fin w.n => R.Occ t x.1 ∧ R.Occ t x.2 ∧ PAdj R.G x.1 x.2) ⊆
      Finset.univ.filter (fun x : Fin w.n × Fin w.n => x.1 ∈ S ∧ x.2 ∈ S ∧ w.H.Adj x.1 x.2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    exact ⟨hx.1, hx.2.1, hpadj _ _ hx.2.2⟩
  refine hI.sum_le_pairs.trans ((Finset.card_le_card hsub).trans ?_)
  have hr : R.root ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hI.occRoot
  refine (pairs_le_tree w hacyc S R.root hr ?_).trans ?_
  · intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine Relation.ReflTransGen.mono ?_ _ _ (hI.conn v hv)
    intro a b ⟨h1, h2, h3⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2, hpadj _ _ h3⟩
  · exact Nat.mul_le_mul_left 2 (R.card_occ_le t)

/-- Row `tree_rooted_1` ([Kshemkalyani2025Almost]): memory `O(log (k + Δ))`, time `O(k)`.  On a
tree the group DFS never probes a settled node through a port other than the parent port's
twin, so it takes `4 k + 3` rounds; its memory is `⌈log₂ 3 (D + 1)⌉` bits. -/
theorem obligation_Kshemkalyani2025Almost_tree_rooted_1_dfs :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_rooted_1 model_tree_rooted
      model_tree_rooted_assumptions := by
  have hknow : axes_tree_rooted.knowledge ≠ .boundN := by decide
  have hcomm : axes_tree_rooted.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_rooted_1
  rw [show model_tree_rooted = composeTCounted axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)) .finite 0
      (dfsAlg axes_tree_rooted hcomm) w → (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  have htime : ∀ w, (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w →
      (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).time (dfsAlg axes_tree_rooted hcomm) w ≤
        4 * w.team + 3 ∧
      (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).timeBounded
        (dfsAlg axes_tree_rooted hcomm) w := by
    intro w hw
    have htree : w.H.IsTree := hw.2.2.2.2.2.1
    have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
    have := dfs_time_le_of axes_tree_rooted hcomm rfl rfl rfl rfl rfl trivial w hw _
      (scan_le_team_tree w htree.isAcyclic)
    rw [hag] at this
    exact ⟨this.1.trans (by omega), this.2⟩
  refine ⟨dfsAlg axes_tree_rooted hcomm, 0, ⟨GraphFacts.oneDispInst, ?_⟩, trivial, ?_,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => (htime w (hadm w hw)).2⟩, ?_⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_tree_rooted rfl (Or.inr rfl)))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`)
    refine ⟨5, fun w hw => ?_⟩
    have h1 := (dfs_bits_le_degree axes_tree_rooted hcomm hknow w).trans (clog_three_le w.D)
    have h2 : Nat.log2 w.D ≤ Nat.log2 (w.team + w.D) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    have h4 := composeTCounted_bits_le axes_tree_rooted familyGoal false
      (partsOf axes_tree_rooted familyGoal) (dfsAlg axes_tree_rooted hcomm) w
    have h3 := clog_le_log2_add w.team w.D
    show (composeTCounted axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).bits (dfsAlg axes_tree_rooted hcomm) w ≤
      5 * Nat.log2 (w.team + w.D) + 5
    omega
  · have := (htime w (hadm w hw)).1
    show (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).time (dfsAlg axes_tree_rooted hcomm) w ≤
      4 * w.team + 4
    omega
  · intro w hw
    exact dfs_solves axes_tree_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)

#print axioms obligation_Kshemkalyani2025Almost_tree_rooted_1_dfs

end MobilityMatters.Survey.Dispersion.GroupDFSRows
