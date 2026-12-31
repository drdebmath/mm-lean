module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.PathDepth

@[expose] public section

/-!
# Collaborative exploration, `large_local`: the distance lower bound `Ω(D)` on the large-team class

Subtask of hub task 404 (lower half of `obligation_optimal_time_large_local`, pinned at
`measures axes_large_local`).  Every algorithm that solves the admitted instances of
`LargeTeamClass` needs at least `depth` rounds, up to a constant, on admitted instances of the class
of arbitrarily large depth: the agents start at the origin (`initial := .rooted`) and move at most
one edge per round, so the node at distance `depth` from the origin is not visited before round
`depth`.

**Proof (hub task 466).** Hard instances: the path instance `pInst` of the family lemma file
`LargeTeam/PathDepth.lean` (hub task 676): the path of `m + 2` nodes, every agent on the end node
`0`, labelled nodes, a team of `k = kOf c m = (m + 2) · (m + 2)^⌈c⌉` agents, so
`depth · n^c = (m + 1)(m + 2)^c ≤ k` (`pInst_class`, the class) and `n ≤ k` (`team := .large`).  In
the canonical fully synchronous, fault-free run `canon` (the construction of
`TreeSilentAdversary.canonical`, over this variant's parts) an agent's node index grows by at most
one per round (`path_run_pos_le`), so the last node `m + 1` is first visited at a round
`≥ m + 1 = depth`.  If the time is bounded, the least uniform time bound covers this run
(`leastTime_spec`, `execDelay = 0`), hence `depth ≤ time`; constant `1`.  No solver hypothesis is
used: the bound holds for every algorithm, and `hc` is not used.

The lemmas read only the instance conditions and the synchronous run, which do not depend on the
communication axis (GA-global), so `large_global` (#462) uses the same argument
(`LargeGlobal/DepthLower.lean`).

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] p.38 (time = first visit of every node; agents start at r), the trivial `Ω(D)` half of the Θ(D) row | `largeLocal_needsOmegaTimeT_depth` | PROVED |
| the path instance is well formed for `large_local` and admitted for every algorithm | `pInst_ok`, `pInst_admits` | PROVED |
| the canonical run is admitted; one round moves the node index by at most one | `canon_admitted`, `canon_pos_le` (from `LargeTeamPathDepth.path_run_pos_le`) | PROVED |
| a bounded time on the hard instance is at least its depth | `depth_le_time` | PROVED |

The parts-independent lemmas (`pInst`, `path_connected`, `walk_val_le`, `dist_le_val`,
`pInst_depth`, `kOf`, `kOf_pos`, `kOf_ge`, `pInst_class`, `pnbr_le`, `path_run_pos_le`) are in
`LargeTeam/PathDepth.lean`, shared with `LargeGlobal/DepthLower.lean`.  This file keeps what reads
the parts of `large_local`: `pInst_ok`, `canon`, `canon_admitted`, `canon_pos_le`, `pInst_admits`,
`depth_le_time`.  `TreeSilentAdversary.canonical` is a third copy of `canon` (not touched).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalDepthLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LargeTeamPathDepth

/-- The path instance is well formed for the variant when `n ≤ k`. -/
theorem pInst_ok (m k : ℕ) (hk : 1 ≤ k) (hkn : m + 2 ≤ k) :
    parts_large_local.instanceOk axes_large_local (pInst m k hk) := by
  refine ⟨hk, fun a b hab => Fin.ext hab, fun i => by show i.val < k + 0; have : i.val < k := i.isLt; omega,
    ⟨hk, le_rfl, fun _ => rfl⟩, fun a b => rfl, path_connected m, fun _ => path_connected m,
    fun _ _ _ h => h.symm, hkn, inferInstanceAs (Countable (Fin (m + 2))), rfl, trivial⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The canonical (fully synchronous, fault-free) run of a uniform program on an instance
(the construction of `TreeSilentAdversary.canonical`, over the parts of `large_local`). -/
noncomputable def canon (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    (parts_large_local.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam))).toRelaxed

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Schedule in
/-- The canonical run is admitted (as `TreeSilentAdversary.canonical_admitted`). -/
theorem canon_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_large_local.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_large_local.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_large_local.execOk axes_large_local w (Nat.max_eq_right w.hteam) (canon u w) ∧
    execDelay (canon u w) = 0 := by
  have hf : IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- **One edge per round**: in the canonical run on the path, the node index of every agent is
at most the round (`LargeTeamPathDepth.path_run_pos_le`; every agent starts on node `0`). -/
theorem canon_pos_le (u : GraphUniformProgram) (m k : ℕ) (hk : 1 ≤ k) :
    ∀ t i, ((canon u (pInst m k hk)).conf t i).1.1.val ≤ t :=
  path_run_pos_le m k hk (u.runProgram (pInst m k hk).team)
    (parts_large_local.initialConf (pInst m k hk) (u.runProgram (pInst m k hk).team)
      (Nat.max_eq_right (pInst m k hk).hteam)) (fun _ => rfl)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The hard instance is admitted for every algorithm of the model. -/
theorem pInst_admits (alg : model_large_local.Algo) (c : ℝ) (N : ℕ) :
    model_large_local.admits alg (pInst N (kOf c N) (kOf_pos c N)) :=
  (composeU_admits axes_large_local familyGoal false parts_large_local alg _).2
    (pInst_ok N _ _ (kOf_ge c N))

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The time bridge**: on the hard instance a bounded time is at least the depth. -/
theorem depth_le_time (alg : model_large_local.Algo) (c : ℝ) (N : ℕ)
    (hb : model_large_local.timeBounded alg (pInst N (kOf c N) (kOf_pos c N))) :
    depth (pInst N (kOf c N) (kOf_pos c N)) ≤
      model_large_local.time alg (pInst N (kOf c N) (kOf_pos c N)) := by
  have hdep : depth (pInst N (kOf c N) (kOf_pos c N)) = N + 1 := pInst_depth _ _ _
  obtain ⟨h, t, ht⟩ := hb
  show depth (pInst N (kOf c N) (kOf_pos c N)) ≤ leastTime
    (parts_large_local.TimeBound axes_large_local
      (alg.1.runAlgorithm (pInst N (kOf c N) (kOf_pos c N)).team) (pInst N (kOf c N) (kOf_pos c N)))
  obtain ⟨htim, hconf, hok, hdel⟩ := canon_admitted alg.1 (pInst N (kOf c N) (kOf_pos c N))
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_large_local.TimeBound axes_large_local
      (alg.1.runAlgorithm (pInst N (kOf c N) (kOf_pos c N)).team) (pInst N (kOf c N) (kOf_pos c N)))
    h ⟨t, ht⟩ (canon alg.1 (pInst N (kOf c N) (kOf_pos c N))) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨N + 1, by show N + 1 < N + 2; omega⟩
  have hpos := canon_pos_le alg.1 N (kOf c N) (kOf_pos c N) s a
  have hval : ((canon alg.1 (pInst N (kOf c N) (kOf_pos c N))).conf s a).1.1.val = N + 1 := by
    have := congrArg Fin.val ha
    exact this
  rw [hdep]
  omega

/-- The distance lower bound on the large-team class, at the variant's model and the family's
measures, for every `c > 1`. -/
theorem largeLocal_needsOmegaTimeT_depth (c : ℝ) (hc : 1 < c) :
    NeedsOmegaTimeT model_large_local (measures axes_large_local (by decide)).depth
      (LargeTeamClass model_large_local (measures axes_large_local (by decide)) c) := by
  intro alg _
  refine ⟨1, one_pos, fun N => ?_⟩
  have hdep : depth (pInst N (kOf c N) (kOf_pos c N)) = N + 1 := pInst_depth _ _ _
  refine ⟨pInst N (kOf c N) (kOf_pos c N), pInst_admits alg c N, ?_, ?_, ?_⟩
  · show ((depth (pInst N (kOf c N) (kOf_pos c N)) : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ^ c ≤
      ((kOf c N : ℕ) : ℝ)
    exact pInst_class c N
  · show N ≤ depth (pInst N (kOf c N) (kOf_pos c N))
    omega
  · by_cases hb : model_large_local.timeBounded alg (pInst N (kOf c N) (kOf_pos c N))
    · right
      have := depth_le_time alg c N hb
      show depth (pInst N (kOf c N) (kOf_pos c N)) ≤
        1 * model_large_local.time alg (pInst N (kOf c N) (kOf_pos c N)) + 1
      omega
    · left; exact hb

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalDepthLower
