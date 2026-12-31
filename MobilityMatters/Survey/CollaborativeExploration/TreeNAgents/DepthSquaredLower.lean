module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.ParentTree
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.RevealGlobalRun
public import MobilityMatters.Assemble.GraphAgents.GlobalSync

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the `D²/3` lower bound ([Disser2020General] Thm 2.5)

Subtask of hub task 407 (row `obligation_lb_Disser2020General_tree_n_agents_0`, pinned at
`measures axes_tree_n_agents`). [Disser2020General] Thm 2.5 p.5 (proof p.10): with `k = n` agents
some tree of height `D = ω(1)` needs `D²/3` rounds; `DepthSquaredLower` (CollaborativeLower.lean).
Since hub task 362 (GA-global) `model_tree_n_agents` admits only runs that follow the global view;
the proof is **over the global synchronous run** `GlobalSync.canonG` (re-assembled by hub task 1526,
3 Dec 2026), which the model admits (`GlobalSync.canonG_admitted`).

**Route** (hub task 471, split 20 Nov 2026 into subtasks 474, 475, 476).  The proof of Thm 2.5 takes
Lemma 4.1 (pp.6-9) with `L = 1`.  The revealer is played against the global synchronous run of
the program (`TreeNAgentsRevealG.reveal_adversary_G`, subtask of hub task 1526; the co-located
version is `TreeNAgentsRevealAdversary.reveal_adversary`) on trees given by parent arrays (`TreeNAgents/ParentTree.lean`, port bound `D = n` and
team `n` on every intermediate tree, since a program reads the port bound); the runs on the
stages' trees agree with the run on the final tree (`TreeNAgents/ParentTreeRun.lean`); the
construction (`TreeNAgents/RevealAdversary.lean`) gives, for `m ≥ 3` and `n ≥ 4 (m²)^m`, a tree on
exactly `n` nodes of height `m` with a node unvisited before the round `m(m-1)/2`.  Deviations
from the paper, recorded there: `i·a(v) + 1` leaves instead of `L(i+1)a(v)` (the paper's star is
empty when `a(v) = 0`), padding to exactly `n` nodes, sizes `s_i = (m²)^(m-1-i)`.

Here: the depth function `D(n) = ⌊√(log₂ n)⌋ / 2` (fixed before the strategy, `→ ∞`), `N0 = 2^36`
(then `D ≥ 3` and `4 (D²)^D ≤ 2^(2D² + 2) ≤ n`), the time bridge (a node unvisited before round
`L` of the global run gives `time ≥ L` when the time is bounded; `canonG`, `canonG_admitted`), and `D² ≤ 3 ⌊D(D-1)/2⌋` for `D ≥ 3`.

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.5 p.5, proof p.10 | `treeNAgents_depthSquaredLower` | PROVED over the global run (hub task 1526), from the stub `TreeNAgentsRevealG.reveal_adversary_G` |
| Lemma 4.1 pp.6-9 with `L = 1`, global run | `TreeNAgentsRevealG.reveal_adversary_G` | subtask of hub task 1526 (co-located version: subtask 476) |
| revealer game, Sect. 3 pp.5-6 | `TreeNAgentsParentTree.ptPos_extend` | subtask 475 |
| trees on `n` nodes, height | `TreeNAgentsParentTree.ptInst_ok`, `ptInst_depth` | subtask 474 |
| time bridge over the global run | `canonG`, `canonG_admitted`, `time_ge_of_unvisited` | PROVED |
| `D(n) = ⌊√(log₂ n)⌋/2` | `depthFn`, `depthFn_tendsto`, `depthFn_ok`, `sq_pow_le`, `sq_le_three_choose` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsDepthSquaredLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents in
/-- **The global synchronous run** of a uniform program on an instance, from the initial
configuration of the parts of `tree_n_agents` (`GlobalSync.canonG`). -/
noncomputable def canonG (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  GlobalSync.canonG parts_tree_n_agents w (u.runProgram w.team) (Nat.max_eq_right w.hteam)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Schedule in
/-- The global run is admitted by `tree_n_agents` (`GlobalSync.canonG_admitted`). -/
theorem canonG_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_tree_n_agents.timing.predicate (canonG u w).sched ∧
    (canonG u w).conf 0 =
      parts_tree_n_agents.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree_n_agents.execOk axes_tree_n_agents w (Nat.max_eq_right w.hteam) (canonG u w) ∧
    execDelay (canonG u w) = 0 :=
  GlobalSync.canonG_admitted parts_tree_n_agents axes_tree_n_agents rfl rfl rfl
    (fun h => absurd h (by decide)) w _ _

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  TreeNAgentsParentTree TreeNAgentsRevealG in
/-- **The time bridge** over the global run: if no agent reaches the node `v` before the round `L`
of the global run on a parent-array tree, a bounded time is at least `L`. -/
theorem time_ge_of_unvisited (alg : model_tree_n_agents.Algo) (n : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk n par) (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (L : ℕ)
    (hmiss : ∀ t, t < L → ∀ i, (ptPosG alg.1 n n par hpar hn le_rfl t i).val ≠ v)
    (hb : model_tree_n_agents.timeBounded alg (ptInst n n par hpar hn le_rfl)) :
    L ≤ model_tree_n_agents.time alg (ptInst n n par hpar hn le_rfl) := by
  obtain ⟨h, t, ht⟩ := hb
  show L ≤ leastTime
    (parts_tree_n_agents.TimeBound axes_tree_n_agents
      (alg.1.runAlgorithm (ptInst n n par hpar hn le_rfl).team) (ptInst n n par hpar hn le_rfl))
  obtain ⟨htim, hconf, hok, hdel⟩ := canonG_admitted alg.1 (ptInst n n par hpar hn le_rfl)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_tree_n_agents.TimeBound axes_tree_n_agents
      (alg.1.runAlgorithm (ptInst n n par hpar hn le_rfl).team) (ptInst n n par hpar hn le_rfl))
    h ⟨t, ht⟩ (canonG alg.1 (ptInst n n par hpar hn le_rfl)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨v, hv⟩
  by_contra hlt
  exact hmiss s (by omega) a (congrArg Fin.val ha)

/-- `m ≤ 2^m`, so `(m²)^m ≤ 2^(2 m²)`. -/
theorem sq_pow_le (m : ℕ) : (m ^ 2) ^ m ≤ 2 ^ (2 * m ^ 2) := by
  have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
  calc (m ^ 2) ^ m ≤ ((2 ^ m) ^ 2) ^ m := Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 2) m
    _ = 2 ^ (2 * m ^ 2) := by rw [← pow_mul, ← pow_mul]; ring_nf

/-- The depth function: `m(n) = ⌊√(log₂ n)⌋ / 2`. -/
def depthFn (n : ℕ) : ℕ := Nat.sqrt (Nat.log 2 n) / 2

theorem depthFn_tendsto : Filter.Tendsto depthFn Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ ((2 * b) ^ 2), fun n hn => ?_⟩
  have h1 : (2 * b) ^ 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h2 : 2 * b ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt'.mpr h1
  unfold depthFn
  omega

/-- `3 ≤ m` gives `m² ≤ 3 ⌊m(m-1)/2⌋`. -/
theorem sq_le_three_choose (m : ℕ) (hm : 3 ≤ m) : m ^ 2 ≤ 3 * (m * (m - 1) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have h1 : (k + 3) * (k + 3 - 1) = (k + 3) * (k + 2) := by congr 1
  rw [h1]
  have he : (k + 3) * (k + 2) / 2 * 2 = (k + 3) * (k + 2) := by
    have : 2 ∣ (k + 3) * (k + 2) := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · subst hj; exact ⟨(j + j + 3) * (j + 1), by ring⟩
      · subst hj; exact ⟨(j + 2) * (2 * j + 3), by ring⟩
    exact Nat.div_mul_cancel this
  nlinarith

/-- For `n ≥ 2^36`: `m(n) ≥ 3` and `4 (m²)^m ≤ n`. -/
theorem depthFn_ok (n : ℕ) (hn : 2 ^ 36 ≤ n) :
    3 ≤ depthFn n ∧ 4 * (depthFn n ^ 2) ^ depthFn n ≤ n := by
  have hn0 : n ≠ 0 := by intro h; rw [h] at hn; exact absurd hn (by norm_num)
  have hL : 36 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hs : 6 ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt'.mpr (by omega)
  have hsq : Nat.sqrt (Nat.log 2 n) * Nat.sqrt (Nat.log 2 n) ≤ Nat.log 2 n := Nat.sqrt_le _
  have hdm : 2 * depthFn n ≤ Nat.sqrt (Nat.log 2 n) := by unfold depthFn; omega
  refine ⟨by unfold depthFn; omega, ?_⟩
  have hm2 : 4 * depthFn n ^ 2 ≤ Nat.log 2 n := by nlinarith
  calc 4 * (depthFn n ^ 2) ^ depthFn n ≤ 4 * 2 ^ (2 * depthFn n ^ 2) :=
        Nat.mul_le_mul_left _ (sq_pow_le _)
    _ = 2 ^ (2 * depthFn n ^ 2 + 2) := by rw [pow_add]; ring
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ n := hpow

/-- [Disser2020General] Thm 2.5 at the variant's model and the family's measures, over the global
synchronous run. -/
theorem treeNAgents_depthSquaredLower :
    DepthSquaredLower model_tree_n_agents (measures axes_tree_n_agents (by decide)) := by
  refine ⟨depthFn, depthFn_tendsto, 2 ^ 36, fun n hn alg _ => ?_⟩
  obtain ⟨hm, hmn⟩ := depthFn_ok n hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ :=
    TreeNAgentsRevealG.reveal_adversary_G alg.1 (depthFn n) n hm hmn hn1
  have hadm : model_tree_n_agents.admits alg (TreeNAgentsParentTree.ptInst n n par hpar hn1 le_rfl) :=
    (MobilityMatters.Assemble.GraphAgents.Compose.composeU_admits axes_tree_n_agents familyGoal
      false parts_tree_n_agents alg _).2
      (TreeNAgentsParentTree.ptInst_ok n par hpar hn1)
  have hdepth : (measures axes_tree_n_agents (by decide)).depth
      (TreeNAgentsParentTree.ptInst n n par hpar hn1 le_rfl) = depthFn n := by
    show depth (TreeNAgentsParentTree.ptInst n n par hpar hn1 le_rfl) = depthFn n
    rw [TreeNAgentsParentTree.ptInst_depth, hdep]
  refine ⟨TreeNAgentsParentTree.ptInst n n par hpar hn1 le_rfl, hadm, rfl, hdepth, ?_⟩
  by_cases hb : model_tree_n_agents.timeBounded alg
      (TreeNAgentsParentTree.ptInst n n par hpar hn1 le_rfl)
  · right
    rw [hdepth]
    have ht := time_ge_of_unvisited alg n par hpar hn1 v hv _ hmiss hb
    have h3 := sq_le_three_choose (depthFn n) hm
    exact le_trans h3 (Nat.mul_le_mul_left 3 ht)
  · left; exact hb

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsDepthSquaredLower
