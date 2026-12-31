module

public import MobilityMatters.Survey.Dispersion.GroupDFSRows
public import MobilityMatters.Survey.Dispersion.RingTimeLower
public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeLocal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.AnonymousNAgents

@[expose] public section

/-!
# `n` agents explore by dispersing: the variant `anonymous-n-agents` (6 Nov 2026)

The generated model of the variant "Anonymous graphs with `k = n` agents" of the family
`collaborative-exploration` (`model_anonymous_n_agents`) runs the **same** graph-agent engine
as the generated models of rooted dispersion (`Assemble.GraphAgentsTeam.assembleT`), with the
goal `Explores`: the team visits every node.  Its axes are those of the dispersion variant
`rooted`, except the instance condition: `team = k-eq-n` instead of `count = k-le-n`.

The survey records the transfer ([Augustine2018Tradeoffs]: "any dispersion algorithm with
`k = n` solves `n`-agent exploration"): `n` agents on pairwise distinct nodes of an `n`-node
graph occupy every node.  So the rooted **group DFS** of `Survey/Dispersion/GroupDFS.lean`
(one index-free program) meets the goal of the variant:

* `obligation_Augustine2018Tradeoffs_anonymous_n_agents_0_dfs` — memory `O(log n)` bits
  (`⌈log₂ 3 (n + 1)⌉`), time `O(m)` rounds (`4 m + 3`), on every admitted instance, exactly the
  generated `ClaimT` (team class `k ≥ 1`);
* `obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0_ring` — the `Ω(n)` time lower
  bound (the **distance** bottleneck, Kshemkalyani–Ali 2019, Theorem 2.1): on the ring of `n`
  nodes with the `n` agents rooted at node `0`, after `r` synchronous rounds every agent is
  within distance `r` of node `0` (`RingTimeLower.run_pos_near`), so the team has visited at
  most `2 r + 1` nodes, and `n ≤ 2 · time + 2` for every program that meets the goal.  **Not
  vacuous**: the group DFS meets the goal on every admitted instance (the row above).

How the dispersion lemmas are reused: they are stated for axes with `count = k-le-n`; the
axes `axD` are the axes of this variant with `count = k-le-n` and `team = any`, which differ
from them only in the instance condition.  An instance admitted here (`k = n`) is admitted
there (`instanceOk_D`), and the initial configuration, the timing predicate and the execution
condition (`execOk_D`: the goal is read only for the black hole) are the same, so every
admitted run here is an admitted run there, in which the group DFS disperses.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.Dispersion.GroupDFS
open MobilityMatters.Survey.Dispersion.GroupDFSRows
open Fin.CommRing

/-- The axes of the variant `anonymous-n-agents`. -/
abbrev axC : GraphAgentAxes := axes_anonymous_n_agents

/-- The same axes with the instance condition of rooted dispersion (`k ≤ n`, any team). -/
def axD : GraphAgentAxes := { axes_anonymous_n_agents with count := .kLeN, team := .any }

/-- An instance of `anonymous-n-agents` has as many agents as nodes. -/
theorem team_eq_n {w : GraphAgentInstance} (hw : (partsOf axC familyGoal).instanceOk axC w) : w.team = w.n :=
  hw.2.2.2.2.2.2.2.2.1

/-- `⌈log₂ (n + n²)⌉` is at most `2 log₂ n + 3`. -/
theorem clog_add_sq_le (n : ℕ) :
    Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 := by
  set L := Nat.log2 n
  have h1 : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have hp : 2 ^ (2 * L + 3) = 2 * (2 ^ (L + 1)) ^ 2 := by
    rw [← pow_mul, show 2 * L + 3 = (L + 1) * 2 + 1 by ring, pow_succ]; ring
  have h2 : n + n ^ 2 < 2 ^ (2 * L + 3) := by
    rw [hp]
    have : n ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    nlinarith
  exact Nat.clog_le_of_le_pow (le_of_lt h2)

/-- **The identifier of an agent of `anonymous-n-agents`** (label space `[0, k + k²)`, counted
since 12 Nov 2026, defect queue item 40) costs at most `2 log₂ n + 3` bits. -/
theorem labelCharge_C {w : GraphAgentInstance} (hw : (partsOf axC familyGoal).instanceOk axC w) :
    labelCharge' axC.labelSpace w ≤ 2 * Nat.log2 w.n + 3 := by
  have hb : w.labelBound ≤ w.team ^ 2 := hw.2.2.2.2.2.2.2.2.2.2.2
  have hn := team_eq_n hw
  show Nat.clog 2 (w.team + w.labelBound) ≤ _
  calc Nat.clog 2 (w.team + w.labelBound) ≤ Nat.clog 2 (w.n + w.n ^ 2) :=
        Nat.clog_mono_right 2 (by rw [← hn]; omega)
    _ ≤ 2 * Nat.log2 w.n + 3 := clog_add_sq_le w.n

/-- An instance of `anonymous-n-agents` is an instance of the dispersion axes `axD`. -/
theorem instanceOk_D {w : GraphAgentInstance} (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (partsOf axD familyGoal).instanceOk axD w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hw
  exact ⟨⟨h1, le_of_eq h9⟩, h2, h3, h4, h5, h6, h7, h8, h1, h10⟩

/-- An admitted execution of `anonymous-n-agents` is an admitted execution of the dispersion
axes: the condition reads the goal only for the black hole. -/
theorem execOk_D {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hok : (partsOf axC familyGoal).execOk axC w h e) :
    (partsOf axD Dispersion.Models.familyGoal).execOk axD w h e := by
  obtain ⟨h1, h2, h3, -⟩ := hok
  exact ⟨h1, h2, h3, fun hb => absurd (cast (goalOf_isBlackHole _) hb) (by decide)⟩

/-- The group DFS, as an algorithm of `anonymous-n-agents`. -/
noncomputable def dfsAlgC : (partsOf axC familyGoal).UniformAlgo :=
  ⟨dfsProgram, fun hc =>
    dfsProgram_admissible axC (by decide) (cast (communicationOf_isNone _) hc)⟩

/-- **In every admitted run, the team has visited every node within `4 m + 3` rounds**: the
group DFS disperses the `n` agents, and `n` agents on distinct nodes of `n` nodes occupy
them all. -/
theorem explores_within (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w)
    (h : (Dispersion.GroupDFSRows.P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (Dispersion.GroupDFSRows.P w.team))
      ((Dispersion.GroupDFSRows.P w.team).toAlgorithm w))
    (htime : (timingOf axC.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axC familyGoal).initialConf w (Dispersion.GroupDFSRows.P w.team) h)
    (hok : (partsOf axC familyGoal).execOk axC w h e) :
    ∃ T, T ≤ 4 * instanceEdges w + 3 ∧ Specs.TeamExploresBy (agentPosition e) T := by
  obtain ⟨T, hT, hd, -⟩ := dfs_run_final axD rfl rfl rfl rfl rfl trivial w (instanceOk_D hw)
    h e htime h0 (execOk_D h e hok) _ (scan_le_edges w)
  refine ⟨T, by omega, fun v => ⟨T, le_rfl, ?_⟩⟩
  have hinj : Function.Injective (ePos e T) := by
    intro a b hab
    by_contra hne
    exact hd a b hne hab
  have hcard : Fintype.card (Fin (Dispersion.GroupDFSRows.P w.team).agents) = Fintype.card (Fin w.n) := by
    simp only [Fintype.card_fin]
    rw [h, team_eq_n hw]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 v

/-- **The group DFS explores every admitted instance** of `anonymous-n-agents`. -/
theorem dfs_solves_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).Solves dfsAlgC w := by
  have hag : (Dispersion.GroupDFSRows.P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axC familyGoal).graphTask axC
    ((partsOf axC familyGoal).uniformRun (axes := axC) (goal := familyGoal) (epochs := false)
      dfsAlgC () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent dfsProgram dfsAlgC.2 w.team,
    (partsOf axC familyGoal).regBoundedOn_of_not_usesReg axC w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, -, hT⟩ := explores_within w hw h e htime h0 hok
  exact ⟨T, hT⟩

/-- **The time of the group DFS on `anonymous-n-agents` is at most `4 m + 3`**, and it is a
uniform bound. -/
theorem dfs_time_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).time dfsAlgC w ≤ 4 * instanceEdges w + 3 ∧
      (composeU axC familyGoal false (partsOf axC familyGoal)).timeBounded dfsAlgC w := by
  have hag : (Dispersion.GroupDFSRows.P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT : (partsOf axC familyGoal).TimeBound axC
      ((partsOf axC familyGoal).uniformRun (axes := axC) (goal := familyGoal) (epochs := false)
        dfsAlgC () w.team).1 w hag
      (4 * instanceEdges w + 3) := by
    intro e htime h0 hok
    obtain ⟨T, hTle, hT⟩ := explores_within w hw hag e htime h0 hok
    exact ⟨T, by omega, hT⟩
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

/-- The memory contents the group DFS takes here are among the ones it takes under `axD`. -/
theorem usedMemory_sub (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (partsOf axC familyGoal).usedMemory axC w p ⊆
      (partsOf axD Dispersion.Models.familyGoal).usedMemory axD w p := by
  intro x hx
  simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨h, e, t, i, htime, h0, hok, -, hx⟩ := hx
  refine ⟨h, e, t, i, htime, h0, execOk_D h e hok, ?_, hx⟩
  exact Parts.memoryHorizon_whole _ e
    (fun hc => absurd (cast (goalOf_isExploration _) hc.1) (by decide)) t

/-- **The memory of the group DFS on `anonymous-n-agents` is at most `⌈log₂ 3 (n + 1)⌉`
bits**, by the bound of rooted dispersion. -/
theorem dfs_bits_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).bits dfsAlgC w ≤ Nat.clog 2 (3 * (w.n + 1)) := by
  have hD := dfs_bits_le_size axD (by decide) rfl rfl rfl rfl trivial (by decide) w
    (instanceOk_D hw)
  change (partsOf axD Dispersion.Models.familyGoal).instanceBits axD w
    (Dispersion.GroupDFSRows.P w.team) ≤ _ at hD
  change (partsOf axC familyGoal).instanceBits axC w (Dispersion.GroupDFSRows.P w.team) ≤ _
  unfold Parts.instanceBits at hD ⊢
  rw [(partsOf axD Dispersion.Models.familyGoal).registerBits_of_not_usesReg axD w
    (Dispersion.GroupDFSRows.P w.team) rfl] at hD
  rw [(partsOf axC familyGoal).registerBits_of_not_usesReg axC w
    (Dispersion.GroupDFSRows.P w.team) rfl]
  exact (Nat.clog_mono_right 2 (Finset.card_le_card (usedMemory_sub w _))).trans hD

/-- **[Augustine2018Tradeoffs] on `anonymous-n-agents`: memory `O(log n)`, time `O(m)`** —
PROVED over the generated model, as generated, by the rooted group DFS (dispersion with
`k = n` is exploration). -/
theorem obligation_Augustine2018Tradeoffs_anonymous_n_agents_0_dfs :
    Claims.collaborative_exploration.obligation_Augustine2018Tradeoffs_anonymous_n_agents_0
      model_anonymous_n_agents model_anonymous_n_agents_assumptions := by
  unfold Claims.collaborative_exploration.obligation_Augustine2018Tradeoffs_anonymous_n_agents_0
  rw [show model_anonymous_n_agents = composeTSpace axes_anonymous_n_agents familyGoal false
    (partsOf axes_anonymous_n_agents familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTSpace axC familyGoal false (partsOf axC familyGoal))
      (Bound.atLeast (fun _ => 1)) 0
      dfsAlgC w → (partsOf axC familyGoal).instanceOk axC w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 hw.1
  refine ⟨dfsAlgC, 0, ⟨⟨Dispersion.GraphFacts.oneDispInst, ?_, ?_⟩, trivial, ?_,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => (dfs_time_C w (hadm w hw)).2⟩,
    fun w hw => dfs_solves_C w (hadm w hw)⟩⟩
  · exact (composeU_admits _ _ _ _ _ _).2
      (Dispersion.GraphFacts.oneDispInst_ok axC rfl (Or.inl rfl))
  · show 1 ≤ 1
    exact le_rfl
  · refine ⟨7, fun w hw => ?_⟩
    have := (dfs_bits_C w (hadm w hw)).trans (clog_three_le w.n)
    have hl := labelCharge_C (hadm w hw)
    show (composeU axC familyGoal false (partsOf axC familyGoal)).bits dfsAlgC w +
      labelCharge' axC.labelSpace w ≤
      7 * Nat.log2 (instanceSize w) + 7
    unfold instanceSize
    omega
  · have := (dfs_time_C w (hadm w hw)).1
    show (composeU axC familyGoal false (partsOf axC familyGoal)).time dfsAlgC w ≤ 4 * instanceEdges w + 4
    omega

/-! ## The `Ω(n)` lower bound -/

/-- The ring of `m + 3` nodes with its `m + 3` agents rooted at node `0` is an instance of
`anonymous-n-agents`. -/
theorem ringInst_okC (m : ℕ) :
    (partsOf axC familyGoal).instanceOk axC (Dispersion.RingTimeLower.ringInst m (m + 3) (by omega)) := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := m + 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ m + 3; omega
  · intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · exact ⟨by show 1 ≤ m + 3; omega, le_rfl, fun _ => rfl⟩
  · intro a b; rfl
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · rfl

/-- **The distance bound on the ring**: if the team has visited every node of the ring of
`m + 3` nodes by the round `r` of the synchronous run from node `0`, then `m + 3 ≤ 2 r + 1`. -/
theorem card_le_of_explored (p : GraphAgentProgram) (m : ℕ) (hk : 1 ≤ m + 3)
    (h : p.agents = (Dispersion.RingTimeLower.ringInst m (m + 3) hk).team) (r : ℕ)
    (hex : ∀ v : Fin (m + 3), ∃ t ≤ r, ∃ i : Fin p.agents,
      (graphAgentRun (Dispersion.RingTimeLower.ringInst m (m + 3) hk) p
        ((partsOf axC familyGoal).initialConf (Dispersion.RingTimeLower.ringInst m (m + 3) hk) p h) t i).1.1 = v) :
    m + 3 ≤ 2 * r + 1 := by
  let S : Finset (Fin (m + 3)) :=
    (Finset.Icc (-(r : ℤ)) r).image (fun j : ℤ => ((j : ℤ) : Fin (m + 3)))
  have hall : (Finset.univ : Finset (Fin (m + 3))) ⊆ S := by
    intro v _
    obtain ⟨t, ht, i, hi⟩ := hex v
    obtain ⟨j, hj, hpos⟩ := Dispersion.RingTimeLower.run_pos_near axC p m (m + 3) hk h t i
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have := neg_abs_le j
      have : (t : ℤ) ≤ r := by exact_mod_cast ht
      linarith
    · have := le_abs_self j
      have : (t : ℤ) ≤ r := by exact_mod_cast ht
      linarith
    · exact hpos.symm.trans hi
  have h1 := Finset.card_le_card hall
  have h2 : S.card ≤ (Finset.Icc (-(r : ℤ)) r).card := Finset.card_image_le
  rw [Int.card_Icc] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  omega

/-- **[Kshemkalyani2019Efficient] on `anonymous-n-agents`: `Ω(n)` rounds** — PROVED over the
generated model, as generated (`NeedsOmegaTimeT` with the growth clause, one constant `c = 2`
for every program).  Not vacuous: `obligation_Augustine2018Tradeoffs_anonymous_n_agents_0_dfs`
(the group DFS meets the goal on every admitted instance). -/
theorem obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0_ring :
    Claims.collaborative_exploration.obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0
      model_anonymous_n_agents model_anonymous_n_agents_assumptions := by
  unfold Claims.collaborative_exploration.obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0
  rw [show model_anonymous_n_agents = composeTSpace axes_anonymous_n_agents familyGoal false
    (partsOf axes_anonymous_n_agents familyGoal) from rfl]
  intro u hsol
  refine ⟨2, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ N + 3 := by omega
  let w := Dispersion.RingTimeLower.ringInst N (N + 3) hk
  have hwok : (partsOf axC familyGoal).instanceOk axC w := ringInst_okC N
  have hadm : (composeU axC familyGoal false (partsOf axC familyGoal)).admits u w :=
    (composeU_admits _ _ _ _ _ _).2 hwok
  refine ⟨w, hadm, trivial, ?_, Or.inr ?_⟩
  · show N ≤ N + 3; omega
  · let a := ((partsOf axC familyGoal).uniformRun (axes := axC) (goal := familyGoal)
      (epochs := false) u () w.team).1
    have h : a.program.agents = w.team := Nat.max_eq_right w.hteam
    have hS : (partsOf axC familyGoal).graphTask axC a w (fun e => collaborativeExplorationRead e) :=
      hsol w hadm trivial
    set E := (graphAgentExecution w a.program ((partsOf axC familyGoal).initialConf w a.program h)).toRelaxed
    have hadmE := syncExecution_admitted axC familyGoal (a := a) h rfl rfl (by decide)
    obtain ⟨T, hT⟩ := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
    have hcongr : ∀ (e e' : GraphAgentExecution a w) r,
        (∀ t, e.conf t = e'.conf t) → (partsOf axC familyGoal).holdsAt e r →
          (partsOf axC familyGoal).holdsAt e' r := by
      intro e e' r hc he
      change Specs.TeamExploresBy (agentPosition e) r at he
      change Specs.TeamExploresBy (agentPosition e') r
      intro v
      obtain ⟨t, ht, i, hi⟩ := he v
      exact ⟨t, ht, i, by simp only [agentPosition, ← hc]; exact hi⟩
    have hreach : (partsOf axC familyGoal).holdsAt E T := hT
    have hlate : ∀ r < (N + 2) / 2, ¬ (partsOf axC familyGoal).holdsAt E r := by
      intro r hr hhold
      have := card_le_of_explored a.program N hk h r hhold
      omega
    have hge := instanceTime_ge_of_sync axC familyGoal a w h rfl rfl rfl (by decide)
      hcongr T hreach ((N + 2) / 2) hlate
    change N + 3 ≤ 2 * leastTime ((partsOf axC familyGoal).TimeBound axC a w) + 2
    omega

/-! ## Large teams: `n ≤ k` (the variants `large-global` and `large-local`)

With at least as many agents as nodes the group DFS still explores: the abstract run ends,
within `4 m + 3` rounds, either with every agent settled on its own node (so `k = n` and every
node is occupied) or with every node holding a settled agent (`GroupDFS.Run.reach_or_full`, which
needs no bound on the team).  The two variants differ from `anonymous-n-agents` in the
communication (`global` / `local`), the node identifiers (`labelled`) and the team condition
(`team = large`: `n ≤ k`); the group DFS reads neither the node identifiers nor anything beyond
the co-located agents.

Since hub task 181 (coordinator ruling of 19 Nov 2026) the large-team result rows of
[Dereniowski2015Fast] are NOT STATED (GA-global, GA-known-n), so the two `_dfs` theorems over
them, which read every slot as `Bound.finite`, and the `claim_large` lemma behind them were
removed; `dfs_solves_large` remains as the exploration fact. -/

section large

variable (ax : GraphAgentAxes) (hcomm : ax.communication ≠ .none) (hf : ax.faults = .none)
  (hids : ax.ids = .unique) (hinit : ax.initial = .rooted) (hsync : ax.timing = .sync)
  (htop : (topologyOf ax.topology).connected) (hteam : ax.team = .large)

include hf hids hinit hsync htop hteam in
/-- **With `n ≤ k`, in every admitted run, the team has visited every node within `4 m + 3`
rounds.** -/
theorem explores_within_large (w : GraphAgentInstance) (hw : (partsOf ax familyGoal).instanceOk ax w)
    (h : (Dispersion.GroupDFSRows.P w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (Dispersion.GroupDFSRows.P w.team))
      ((Dispersion.GroupDFSRows.P w.team).toAlgorithm w))
    (htime : (timingOf ax.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf ax familyGoal).initialConf w (Dispersion.GroupDFSRows.P w.team) h)
    (hok : (partsOf ax familyGoal).execOk ax w h e)
    (hglob : (communicationOf ax.communication).glob = false := by decide) :
    ∃ T, T ≤ 4 * instanceEdges w + 3 ∧ Specs.TeamExploresBy (agentPosition e) T := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  have hnf : NoFaults e := execOk_noFaults hf hok hglob
  have hfs : Schedule.IsFSync e.sched := by rw [hsync] at htime; exact htime
  have hnk : w.n ≤ w.team := by
    have : (teamOf ax.team).ok w.team w.n := hw.2.2.2.2.2.2.2.2.1
    rw [hteam] at this; exact this
  let R := toRun ax w hids hinit hconn hw h e hfs h0 hnf
  obtain ⟨T, hT, hF⟩ := R.reach_or_full (2 * instanceEdges w) (scan_le_edges w R rfl)
  refine ⟨T, by omega, fun v => ⟨T, le_rfl, ?_⟩⟩
  rcases hF with hF | ⟨-, hfull⟩
  · have hinj : Function.Injective (ePos e T) := fun a b hab => hF.2 a b hab
    have hle := Fintype.card_le_of_injective _ hinj
    have hcard : Fintype.card (Fin (Dispersion.GroupDFSRows.P w.team).agents) =
        Fintype.card (Fin w.n) := by
      simp only [Fintype.card_fin] at hle ⊢
      rw [h] at hle ⊢
      omega
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 v
  · obtain ⟨a, ha, -⟩ := hfull v
    exact ⟨a, ha⟩

include hf hids hinit hsync htop hteam in
/-- **The group DFS explores every admitted instance** of a large-team variant. -/
theorem dfs_solves_large (w : GraphAgentInstance) (hw : (partsOf ax familyGoal).instanceOk ax w)
    (hglob : (communicationOf ax.communication).glob = false := by decide) :
    (composeU ax familyGoal false (partsOf ax familyGoal)).Solves (dfsAlg ax hcomm) w := by
  have hag : (Dispersion.GroupDFSRows.P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf ax familyGoal).graphTask ax
    ((partsOf ax familyGoal).uniformRun (axes := ax) (goal := familyGoal) (epochs := false)
      (dfsAlg ax hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent dfsProgram (dfsAlg ax hcomm).2 w.team,
    (partsOf ax familyGoal).regBoundedOn_of_not_usesReg ax w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, -, hT⟩ := explores_within_large ax hf hids hinit hsync htop hteam w hw h e htime h0 hok hglob
  exact ⟨T, hT⟩

end large

end MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer

#print axioms MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer.obligation_Augustine2018Tradeoffs_anonymous_n_agents_0_dfs
#print axioms MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer.obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0_ring
