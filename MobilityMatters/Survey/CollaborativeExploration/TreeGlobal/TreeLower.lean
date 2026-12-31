module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealGeneral
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealGlobalRun
public import MobilityMatters.Assemble.GraphAgents.GlobalSync

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: the online-tree lower bound ([Disser2020General] Thm 2.1)

Subtask of hub task 406 (`obligation_lb_Disser2020General_tree_global_0`, pinned at
`measures axes_tree_global`, hub task 183 ruling (3)).  [Disser2020General] Thm 2.1 (p.4, proof
pp.9-10): for every positive integer constant `c`, every `n` and every `1 ≤ k ≤ n log^c n` there
is a depth `D = D(n, k, c)` such that every deterministic strategy with `k` agents needs
`Ω((log k / log log k)(n/k + D))` rounds on some tree with `n` vertices and height `D`.  The
paper's strategies communicate globally; the engine's agents (global view since hub task 362,
deterministic programs, no neighbour identifiers) are among them; labelled nodes make no
difference (p.2); the `arrival` port reveals nothing when the adversary gives the parent edge port
0 (finding E4).

**Route** (hub task 465, split 20 Nov 2026; re-assembled over the global run by hub task 1526,
3 Dec 2026).  Since hub task 362 (GA-global) `model_tree_global` admits only runs that follow the
global view, so the proof is **over the global synchronous run** `GlobalSync.canonG`
(admitted: `GlobalSync.canonG_admitted`).  The revealer of Lemma 4.1 (pp.6-9) is played against
that run on parent-array trees (`TreeGlobalRevealG.reveal_adversary_KG`, subtask of hub task 1526,
the global counterpart of `TreeGlobalReveal.reveal_adversary_K`); the parameters `L, m, r` depend
on `n, k, κ` only (`TreeGlobalReveal.reveal_params`, unchanged), so `D = L m` is fixed before the
strategy.  Here: the time bridge (a node unvisited before round `T` in the global run gives
`time ≥ T` when the time is bounded) and the assembly.

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.1 p.4, proof pp.9-10 | `treeGlobal_treeRevelationLower` | PROVED over the global run, from the stub `reveal_adversary_KG` (subtask of hub task 1526) |
| Lemma 4.1 pp.6-9 (integer form, team `k`), global run | `TreeGlobalRevealG.reveal_adversary_KG` | subtask of hub task 1526 |
| parameters, proof of Thm 2.1 p.10 (no [Dynia]) | `TreeGlobalReveal.reveal_params` | PROVED (subtask of hub task 465) |
| time bridge over the global run | `canonG`, `canonG_admitted`, `time_ge_of_unvisited` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalTreeLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents in
/-- **The global synchronous run** of a uniform program on an instance, from the initial
configuration of the parts of `tree_global` (`GlobalSync.canonG`). -/
noncomputable def canonG (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  GlobalSync.canonG parts_tree_global w (u.runProgram w.team) (Nat.max_eq_right w.hteam)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Schedule in
/-- The global run is admitted by `tree_global` (`GlobalSync.canonG_admitted`). -/
theorem canonG_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_tree_global.timing.predicate (canonG u w).sched ∧
    (canonG u w).conf 0 =
      parts_tree_global.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree_global.execOk axes_tree_global w (Nat.max_eq_right w.hteam) (canonG u w) ∧
    execDelay (canonG u w) = 0 :=
  GlobalSync.canonG_admitted parts_tree_global axes_tree_global rfl rfl rfl
    (fun h => absurd h (by decide)) w _ _

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  TreeNAgentsParentTree TreeGlobalParentTree TreeGlobalRevealG in
/-- **The time bridge** over the global run, on a parent-array tree with `k` agents: if no agent
reaches the node `v` before the round `T` of the global run, a bounded time is at least `T`. -/
theorem time_ge_of_unvisited (alg : model_tree_global.Algo) (n k : ℕ) (hk : 1 ≤ k)
    (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (T : ℕ)
    (hmiss : ∀ t, t < T → ∀ i, (ptPosKG alg.1 n n k par hpar hn le_rfl hk t i).val ≠ v)
    (hb : model_tree_global.timeBounded alg (ptInstK n n k par hpar hn le_rfl hk)) :
    T ≤ model_tree_global.time alg (ptInstK n n k par hpar hn le_rfl hk) := by
  obtain ⟨h, t, ht⟩ := hb
  show T ≤ leastTime
    (parts_tree_global.TimeBound axes_tree_global
      (alg.1.runAlgorithm (ptInstK n n k par hpar hn le_rfl hk).team)
      (ptInstK n n k par hpar hn le_rfl hk))
  obtain ⟨htim, hconf, hok, hdel⟩ := canonG_admitted alg.1 (ptInstK n n k par hpar hn le_rfl hk)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_tree_global.TimeBound axes_tree_global
      (alg.1.runAlgorithm (ptInstK n n k par hpar hn le_rfl hk).team)
      (ptInstK n n k par hpar hn le_rfl hk))
    h ⟨t, ht⟩ (canonG alg.1 (ptInstK n n k par hpar hn le_rfl hk)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨v, hv⟩
  by_contra hlt
  exact hmiss s (by omega) a (congrArg Fin.val ha)

/-- [Disser2020General] Thm 2.1 p.4 at the variant's model and the family's measures, for every
exponent `κ ≥ 1` (the paper's `c`), over the global synchronous run. -/
theorem treeGlobal_treeRevelationLower (κ : ℕ) (hκ : 1 ≤ κ) :
    TreeRevelationLower model_tree_global (measures axes_tree_global (by decide)) κ := by
  obtain ⟨C, hC, N0, hP⟩ := TreeGlobalReveal.reveal_params κ hκ
  refine ⟨C, hC, max N0 1, fun n k hn hk hkn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨L, m, r, hL, hm, hr, hcond, hineq⟩ := hP n k (le_trans (le_max_left _ _) hn) hk hkn
  refine ⟨L * m, fun alg _ => ?_⟩
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ :=
    TreeGlobalRevealG.reveal_adversary_KG alg.1 n k L m r hk hL hm hr hn1 hcond
  have hadm : model_tree_global.admits alg
      (TreeGlobalParentTree.ptInstK n n k par hpar hn1 le_rfl hk) :=
    (MobilityMatters.Assemble.GraphAgents.Compose.composeU_admits axes_tree_global familyGoal
      false parts_tree_global alg _).2
      (TreeGlobalParentTree.ptInstK_ok n k par hpar hn1 hk)
  have hdepth : (measures axes_tree_global (by decide)).depth
      (TreeGlobalParentTree.ptInstK n n k par hpar hn1 le_rfl hk) = L * m := by
    show depth (TreeGlobalParentTree.ptInstK n n k par hpar hn1 le_rfl hk) = L * m
    rw [TreeGlobalParentTree.ptInstK_depth, hdep]
  refine ⟨TreeGlobalParentTree.ptInstK n n k par hpar hn1 le_rfl hk, hadm, rfl, rfl, hdepth, ?_⟩
  by_cases hb : model_tree_global.timeBounded alg
      (TreeGlobalParentTree.ptInstK n n k par hpar hn1 le_rfl hk)
  · right
    have ht := time_ge_of_unvisited alg n k hk par hpar hn1 v hv _ hmiss hb
    exact le_trans hineq (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) C)
  · left; exact hb

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalTreeLower
