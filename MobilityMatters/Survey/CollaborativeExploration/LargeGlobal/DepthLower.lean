module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.PathDepth
public import MobilityMatters.Assemble.GraphAgents.GlobalSync

@[expose] public section

/-!
# Collaborative exploration, `large_global`: the distance lower bound `Ω(D)` on the large-team class

Subtask of hub task 403 (lower half of `obligation_optimal_time_large_global`, pinned at
`measures axes_large_global`).  Every algorithm that solves the admitted instances of
`LargeTeamClass` needs at least `depth` rounds, up to a constant, on admitted instances of the class
of arbitrarily large depth: the agents start at the origin (`initial := .rooted`) and move at most
one edge per round, so the node at distance `depth` from the origin is not visited before round
`depth`.

**Proof (hub task 462; re-proved over the global run by hub task 1526, 3 Dec 2026).** Since hub
task 362 (GA-global) `model_large_global` runs on the global view: its admitted runs follow the
step of `graphAgentSystemG true`.  The proof is over the **global synchronous run**
`GlobalSync.canonG` (every agent acts every round on the global view), which the model admits
(`GlobalSync.canonG_admitted`).  Hard instances: the path instance `pInst` of the family lemma file
`LargeTeam/PathDepth.lean` (hub task 676): the path of `m + 2` nodes, every agent on the end node
`0`, labelled nodes, a team of `k = kOf c m = (m + 2) · (m + 2)^⌈c⌉` agents, so
`depth · n^c = (m + 1)(m + 2)^c ≤ k` (`pInst_class`, the class) and `n ≤ k` (`team := .large`).  In
the global run an agent's node index grows by at most one per round (`path_runG_pos_le`: the view
changes what an agent reads, not how it moves, `GlobalSync.roundG_pos`), so the last node `m + 1`
is first visited at a round `≥ m + 1 = depth`.  If the time is bounded, the least uniform time
bound covers this run (`leastTime_spec`, `execDelay = 0`), hence `depth ≤ time`; constant `1`.
No solver hypothesis is used: the bound holds for every algorithm, and `hc` is not used.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] p.38 (time = first visit of every node; agents start at r), the trivial `Ω(D)` half of the Θ(D) row | `largeGlobal_needsOmegaTimeT_depth` | PROVED (over the global run, hub task 1526) |
| the path instance is well formed for `large_global` and admitted for every algorithm | `pInst_ok`, `pInst_admits` | PROVED |
| the global run is admitted; one round moves the node index by at most one | `canonG`, `canonG_admitted`, `path_runG_pos_le`, `canonG_pos_le` | PROVED |
| a bounded time on the hard instance is at least its depth | `depth_le_time` | PROVED |

The row `obligation_optimal_time_large_global` stays STATED ONLY: its upper half is not proved, and
its refutation (`NbrIdsCounterexample`) was over the co-located run (`Rows/LargeGlobal.lean`).
The parts-independent lemmas (`pInst`, `path_connected`, `walk_val_le`, `dist_le_val`,
`pInst_depth`, `kOf`, `kOf_pos`, `kOf_ge`, `pInst_class`, `pnbr_le`) are in
`LargeTeam/PathDepth.lean`, shared with `LargeLocal/DepthLower.lean`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalDepthLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LargeTeamPathDepth

/-- The path instance is well formed for the variant when `n ≤ k`. -/
theorem pInst_ok (m k : ℕ) (hk : 1 ≤ k) (hkn : m + 2 ≤ k) :
    parts_large_global.instanceOk axes_large_global (pInst m k hk) := by
  refine ⟨hk, fun a b hab => Fin.ext hab, fun i => by show i.val < k + 0; have : i.val < k := i.isLt; omega,
    ⟨hk, le_rfl, fun _ => rfl⟩, fun a b => rfl, path_connected m, fun _ => path_connected m,
    fun _ _ _ h => h.symm, hkn, inferInstanceAs (Countable (Fin (m + 2))), rfl, trivial⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.GlobalSync in
/-- **The global synchronous run** of a uniform program on an instance, from the initial
configuration of the parts of `large_global` (`GlobalSync.canonG`): every agent acts every round
on the global view. -/
noncomputable def canonG (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  GlobalSync.canonG parts_large_global w (u.runProgram w.team) (Nat.max_eq_right w.hteam)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Schedule in
/-- The global run is admitted by `large_global` (`GlobalSync.canonG_admitted`). -/
theorem canonG_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_large_global.timing.predicate (canonG u w).sched ∧
    (canonG u w).conf 0 =
      parts_large_global.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_large_global.execOk axes_large_global w (Nat.max_eq_right w.hteam) (canonG u w) ∧
    execDelay (canonG u w) = 0 :=
  GlobalSync.canonG_admitted parts_large_global axes_large_global rfl rfl rfl
    (fun h => absurd h (by decide)) w _ _

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.GlobalSync in
/-- **One edge per round on the global run**: on the path, from a configuration with every agent
on node `0`, the node index of every agent is at most the round (`GlobalSync.roundG_pos`; the
global view changes what an agent reads, not how it moves). -/
theorem path_runG_pos_le (m k : ℕ) (hk : 1 ≤ k) (p : GraphAgentProgram)
    (c0 : GraphAgentConf (pInst m k hk) p) (h0 : ∀ i, (c0 i).1.1.val = 0) :
    ∀ t i, (runG (pInst m k hk) p c0 t i).1.1.val ≤ t := by
  intro t
  induction t with
  | zero => intro i; exact (h0 i).le
  | succ t ih =>
    intro i
    rcases runG_succ_pos (pInst m k hk) p c0 t i with h | ⟨q, h⟩
    · rw [h]; have := ih i; omega
    · rw [h]
      have h1 := pnbr_le m (runG (pInst m k hk) p c0 t i).1.1 q
      have h2 := ih i
      change (MobilityMatters.Survey.Dispersion.PathInstance.pnbr m
        (runG (pInst m k hk) p c0 t i).1.1 q).val ≤ t + 1
      omega

open MobilityMatters.Assemble.GraphAgents in
/-- **One edge per round**: in the global run on the path every agent's node index is at most the
round (every agent starts on node `0`). -/
theorem canonG_pos_le (u : GraphUniformProgram) (m k : ℕ) (hk : 1 ≤ k) :
    ∀ t i, ((canonG u (pInst m k hk)).conf t i).1.1.val ≤ t :=
  path_runG_pos_le m k hk (u.runProgram (pInst m k hk).team)
    (parts_large_global.initialConf (pInst m k hk) (u.runProgram (pInst m k hk).team)
      (Nat.max_eq_right (pInst m k hk).hteam)) (fun _ => rfl)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The hard instance is admitted for every algorithm of the model. -/
theorem pInst_admits (alg : model_large_global.Algo) (c : ℝ) (N : ℕ) :
    model_large_global.admits alg (pInst N (kOf c N) (kOf_pos c N)) :=
  (composeU_admits axes_large_global familyGoal false parts_large_global alg _).2
    (pInst_ok N _ _ (kOf_ge c N))

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The time bridge** over the global run: on the hard instance a bounded time is at least the
depth. -/
theorem depth_le_time (alg : model_large_global.Algo) (c : ℝ) (N : ℕ)
    (hb : model_large_global.timeBounded alg (pInst N (kOf c N) (kOf_pos c N))) :
    depth (pInst N (kOf c N) (kOf_pos c N)) ≤
      model_large_global.time alg (pInst N (kOf c N) (kOf_pos c N)) := by
  have hdep : depth (pInst N (kOf c N) (kOf_pos c N)) = N + 1 := pInst_depth _ _ _
  obtain ⟨h, t, ht⟩ := hb
  show depth (pInst N (kOf c N) (kOf_pos c N)) ≤ leastTime
    (parts_large_global.TimeBound axes_large_global
      (alg.1.runAlgorithm (pInst N (kOf c N) (kOf_pos c N)).team) (pInst N (kOf c N) (kOf_pos c N)))
  obtain ⟨htim, hconf, hok, hdel⟩ := canonG_admitted alg.1 (pInst N (kOf c N) (kOf_pos c N))
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_large_global.TimeBound axes_large_global
      (alg.1.runAlgorithm (pInst N (kOf c N) (kOf_pos c N)).team) (pInst N (kOf c N) (kOf_pos c N)))
    h ⟨t, ht⟩ (canonG alg.1 (pInst N (kOf c N) (kOf_pos c N))) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨N + 1, by show N + 1 < N + 2; omega⟩
  have hpos := canonG_pos_le alg.1 N (kOf c N) (kOf_pos c N) s a
  have hval : ((canonG alg.1 (pInst N (kOf c N) (kOf_pos c N))).conf s a).1.1.val = N + 1 := by
    have := congrArg Fin.val ha
    exact this
  rw [hdep]
  omega

/-- The distance lower bound on the large-team class, at the variant's model and the family's
measures, for every `c > 1` (over the global synchronous run). -/
theorem largeGlobal_needsOmegaTimeT_depth (c : ℝ) (_hc : 1 < c) :
    NeedsOmegaTimeT model_large_global (measures axes_large_global (by decide)).depth
      (LargeTeamClass model_large_global (measures axes_large_global (by decide)) c) := by
  intro alg _
  refine ⟨1, one_pos, fun N => ?_⟩
  have hdep : depth (pInst N (kOf c N) (kOf_pos c N)) = N + 1 := pInst_depth _ _ _
  refine ⟨pInst N (kOf c N) (kOf_pos c N), pInst_admits alg c N, ?_, ?_, ?_⟩
  · show ((depth (pInst N (kOf c N) (kOf_pos c N)) : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ^ c ≤
      ((kOf c N : ℕ) : ℝ)
    exact pInst_class c N
  · show N ≤ depth (pInst N (kOf c N) (kOf_pos c N))
    omega
  · by_cases hb : model_large_global.timeBounded alg (pInst N (kOf c N) (kOf_pos c N))
    · right
      have := depth_le_time alg c N hb
      show depth (pInst N (kOf c N) (kOf_pos c N)) ≤
        1 * model_large_global.time alg (pInst N (kOf c N) (kOf_pos c N)) + 1
      omega
    · left; exact hb

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalDepthLower
