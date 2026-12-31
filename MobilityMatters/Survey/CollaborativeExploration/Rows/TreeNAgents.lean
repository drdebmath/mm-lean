module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeNAgents
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeNAgents
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.DepthSquaredUpper
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.DepthSquaredLower
public import MobilityMatters.Assemble.GraphAgents.GlobalSync

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the three audited rows (hub task 407)

Rows of [Disser2020General] over `model_tree_n_agents`, each at its `_at_model` pin
(`measures axes_tree_n_agents`, `Formalization/Previews/CollaborativeExploration/TreeLower/TreeNAgents.lean`).
Audit #184 (accepted); engine finding **GA-global**: since hub task 362 the model reads
`communication = global` with the global view, so its admitted runs follow the global step.  The
lower bounds are proved **over the global synchronous run** `GlobalSync.canonG` (hub task 1526,
3 Dec 2026), which the model admits (`GlobalSync.canonG_admitted`).

**Row `_1`, the distance bound `Ω(D)`** ([Disser2020General] Sect. 1 p.2, "Clearly, any offline
exploration algorithm needs Ω(n/k + D) rounds"; survey: "the root must reach the deepest node"),
proved here with constant `1`.  Hard instances: the path of `m + 2` nodes (`Dispersion.PathInstance`,
a shared lemma file), labelled nodes, `k = n = m + 2` agents all on the end node `0`: a tree, so it
is admitted.  Its depth is `m + 1`.  In the global synchronous run a robot's node index grows by
at most one per round (`GlobalSync.runG_succ_pos`: the view changes what a robot reads, not how it
moves), so the last node is first visited at a round `≥ m + 1`; a bounded time covers this run
(`leastTime_spec`, `execDelay = 0`).  The helpers are copied from `LargeLocal/DepthLower.lean`
(hub task 466) for this variant's parts.

**Row `lb_0` (`D²/3`, Thm 2.5)** is derived from `TreeNAgents/DepthSquaredLower.lean` (hub task
471, re-assembled over the global run by hub task 1526).  **Row `_0` (`D²` upper)** is re-proved
over the global step by hub task 1649 (`TreeNAgents/DepthSquaredUpper.lean`): the two-phase program
`tagProgram` tags each robot's light with its node label (labelled nodes), keeps only the lights
with its own tag (the co-located robots) and runs the dispersion rule of `logNProgram` on them, so
round `2 t` of every admitted run is round `t` of the abstract dispersion run.

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Sect. 1 p.2, `Ω(D)` (distance) | `obligation_lb_Disser2020General_tree_n_agents_1` | PROVED over the global run (hub task 1526) |
| [Disser2020General] Sect. 2 p.5, `O(D²)`; in the model via [Augustine2018Tradeoffs] Thm 6 p.12 | `obligation_Disser2020General_tree_n_agents_0` | PROVED over the global step (hub task 1649), via `TreeNAgentsDepthSquaredUpper.treeNAgents_roundUpper_depthSq` |
| [Disser2020General] Thm 2.5 p.5, `D²/3` | `obligation_lb_Disser2020General_tree_n_agents_0` | PROVED over the global run (hub task 1526), via `TreeNAgentsDepthSquaredLower.treeNAgents_depthSquaredLower` |
| path instance, its depth, one edge per round on the global run | `pInst`, `pInst_ok`, `pInst_depth`, `canonG`, `canonG_admitted`, `canonG_pos_le`, `depth_le_time` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsTreeNAgents

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Dispersion.PathInstance in
/-- The hard instance: the path of `m + 2` nodes, `m + 2` agents on node `0`, labelled nodes. -/
noncomputable def pInst (m : ℕ) : GraphAgentInstance :=
  { pathInst m (m + 2) (by omega) with labelsVisible := true }

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The path graph on `m + 2` nodes is a tree (from `pathGraph_isTree`). -/
theorem path_tree (m : ℕ) : (SimpleGraph.pathGraph (m + 2)).IsTree := pathGraph_isTree (m + 1)

/-- The path instance is well formed for the variant (a tree, `k = n`). -/
theorem pInst_ok (m : ℕ) : parts_tree_n_agents.instanceOk axes_tree_n_agents (pInst m) := by
  refine ⟨show 1 ≤ m + 2 by omega, fun a b hab => Fin.ext hab,
    fun i => by show i.val < m + 2 + 0; have : i.val < m + 2 := i.isLt; omega,
    ⟨show 1 ≤ m + 2 by omega, le_rfl, fun _ => rfl⟩, fun a b => rfl, path_tree m,
    fun _ => (path_tree m).1, fun _ _ _ h => h.symm, rfl,
    inferInstanceAs (Countable (Fin (m + 2))), rfl, trivial⟩

/-- A walk on the path raises the node index by at most its length. -/
theorem walk_val_le {n : ℕ} {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases SimpleGraph.pathGraph_adj.mp h with h' | h' <;> omega

/-- The distance from `0` to the node `j` is at most `j`. -/
theorem dist_le_val (m j : ℕ) (hj : j < m + 2) :
    (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨j, hj⟩ ≤ j := by
  induction j with
  | zero =>
    rw [show (⟨0, hj⟩ : Fin (m + 2)) = 0 from rfl, SimpleGraph.dist_self]
  | succ j ih =>
    have h1 := ih (by omega)
    have hadj : (SimpleGraph.pathGraph (m + 2)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have h2 := (path_tree m).1.dist_triangle (u := 0) (v := ⟨j, by omega⟩) (w := ⟨j + 1, hj⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h2
    omega

/-- The depth of the path instance is `m + 1`. -/
theorem pInst_depth (m : ℕ) : depth (pInst m) = m + 1 := by
  unfold depth
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    have hv : v.val < m + 2 := v.isLt
    have := dist_le_val m v.val hv
    exact (show (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨v.val, hv⟩ ≤ m + 1 by omega)
  · have hle := Finset.le_sup (f := fun v : Fin (pInst m).n =>
      (pInst m).H.dist ((pInst m).start ⟨0, (pInst m).hteam⟩) v)
      (Finset.mem_univ (⟨m + 1, by show m + 1 < m + 2; omega⟩ : Fin (pInst m).n))
    refine le_trans ?_ hle
    change m + 1 ≤ (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨m + 1, by omega⟩
    obtain ⟨p, hp⟩ := (path_tree m).1.exists_walk_length_eq_dist 0 ⟨m + 1, by omega⟩
    have := walk_val_le p
    simp only [Fin.val_zero] at this
    omega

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

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- On the path of `m + 2` nodes, the neighbour `pnbr m v q` of node `v` (port `q`) has index at most `v.val + 1`. -/
theorem pnbr_le (m : ℕ) (v : Fin (m + 2)) (q : Fin 2) : (pnbr m v q).val ≤ v.val + 1 := by
  unfold pnbr
  split_ifs <;> simp only <;> omega

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.GlobalSync in
/-- **One edge per round on the global run**: on the path, every robot's node index is at most
the round. -/
theorem canonG_pos_le (u : GraphUniformProgram) (m : ℕ) :
    ∀ t i, ((canonG u (pInst m)).conf t i).1.1.val ≤ t := by
  intro t
  induction t with
  | zero => intro i; show ((0 : Fin (m + 2)) : ℕ) ≤ 0; simp
  | succ t ih =>
    intro i
    let w := pInst m
    let c0 := parts_tree_n_agents.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam)
    have hc : ∀ j, (runG w (u.runProgram w.team) c0 t j).1.1.val ≤ t := ih
    change (runG w (u.runProgram w.team) c0 (t + 1) i).1.1.val ≤ t + 1
    rcases runG_succ_pos w (u.runProgram w.team) c0 t i with h | ⟨q, h⟩
    · rw [h]; have := hc i; omega
    · rw [h]
      have h1 := pnbr_le m (runG w (u.runProgram w.team) c0 t i).1.1 q
      have h2 := hc i
      change (MobilityMatters.Survey.Dispersion.PathInstance.pnbr m
        (runG w (u.runProgram w.team) c0 t i).1.1 q).val ≤ t + 1
      omega

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- Every algorithm of `model_tree_n_agents` is admitted on the path instance `pInst m`, since the instance is well formed (`pInst_ok`). -/
theorem pInst_admits (alg : model_tree_n_agents.Algo) (m : ℕ) :
    model_tree_n_agents.admits alg (pInst m) :=
  (composeU_admits axes_tree_n_agents familyGoal false parts_tree_n_agents alg _).2 (pInst_ok m)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The time bridge** over the global run: on the path a bounded time is at least the depth. -/
theorem depth_le_time (alg : model_tree_n_agents.Algo) (m : ℕ)
    (hb : model_tree_n_agents.timeBounded alg (pInst m)) :
    depth (pInst m) ≤ model_tree_n_agents.time alg (pInst m) := by
  have hdep : depth (pInst m) = m + 1 := pInst_depth m
  obtain ⟨h, t, ht⟩ := hb
  show depth (pInst m) ≤ leastTime
    (parts_tree_n_agents.TimeBound axes_tree_n_agents (alg.1.runAlgorithm (pInst m).team) (pInst m))
  obtain ⟨htim, hconf, hok, hdel⟩ := canonG_admitted alg.1 (pInst m)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_tree_n_agents.TimeBound axes_tree_n_agents
      (alg.1.runAlgorithm (pInst m).team) (pInst m))
    h ⟨t, ht⟩ (canonG alg.1 (pInst m)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨m + 1, by show m + 1 < m + 2; omega⟩
  have hpos := canonG_pos_le alg.1 m s a
  have hval : ((canonG alg.1 (pInst m)).conf s a).1.1.val = m + 1 := by
    have := congrArg Fin.val ha
    exact this
  rw [hdep]
  omega

/-- **Row `_1`**, the distance bound `Ω(D)`, at the variant's model and the family's measures, over
the global synchronous run (hub task 1526). -/
theorem obligation_lb_Disser2020General_tree_n_agents_1 :
    Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_1
      model_tree_n_agents model_tree_n_agents_assumptions
      (measures axes_tree_n_agents (by decide)) := by
  intro alg _
  refine ⟨1, one_pos, fun N => ⟨pInst N, pInst_admits alg N, trivial, ?_, ?_⟩⟩
  · show N ≤ depth (pInst N)
    rw [pInst_depth]; omega
  · by_cases hb : model_tree_n_agents.timeBounded alg (pInst N)
    · right
      have := depth_le_time alg N hb
      show depth (pInst N) ≤ 1 * model_tree_n_agents.time alg (pInst N) + 1
      omega
    · left; exact hb

/-- **Row `_0`**, [Disser2020General] Sect. 2 p.5, `O(D²)` rounds, over the global step (hub task
1649; `TreeNAgents/DepthSquaredUpper.lean`). -/
theorem obligation_Disser2020General_tree_n_agents_0 :
    Claims.collaborative_exploration.obligation_Disser2020General_tree_n_agents_0
      model_tree_n_agents model_tree_n_agents_assumptions
      (measures axes_tree_n_agents (by decide)) :=
  TreeNAgentsDepthSquaredUpper.treeNAgents_roundUpper_depthSq

/-- **Row `lb_0`**, [Disser2020General] Thm 2.5, `D²/3`, over the global synchronous run (hub task
1526; `TreeNAgents/DepthSquaredLower.lean`). -/
theorem obligation_lb_Disser2020General_tree_n_agents_0 :
    Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_0
      model_tree_n_agents model_tree_n_agents_assumptions
      (measures axes_tree_n_agents (by decide)) :=
  TreeNAgentsDepthSquaredLower.treeNAgents_depthSquaredLower

end MobilityMatters.Survey.CollaborativeExploration.RowsTreeNAgents

