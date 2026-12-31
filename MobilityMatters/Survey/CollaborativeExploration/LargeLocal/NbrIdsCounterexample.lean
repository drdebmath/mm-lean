module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.Shared.ExistsLargeglobalCounterexampleParameters
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.NbrIdsCounterexample
public import MobilityMatters.Survey.CollaborativeExploration.Shared.RunStaysInFirst
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.NbrIdsRun

@[expose] public section

/-!
# Collaborative exploration, `large_local`: [Dereniowski2015Fast] Thm 3.4 fails in the engine (GA-nbr-ids)

Lemma file of hub task 404 (coordinator ruling of 21 Nov 2026, after the cancellation of #467,
#469 and #478); ported from the counterexample of hub task 469.  It refutes the upper half
`RoundUpperOn` of the row `obligation_optimal_time_large_local` in `model_large_local` at the
exponent `c = 3/2`, for the row's pin `measures axes_large_local`.

**Why the row fails.** [Dereniowski2015Fast] Thm 3.4 (p.46) rests on agents that read the
identifiers of the neighbours of their node (Lemma 3.1, p.45).  The engine's view has no neighbour
identifiers (declared deviation GA-nbr-ids of the audit #181): an agent sees its degree and the
reverse ports, not where a port leads.

**Construction.** Two copies of the complete bipartite graph `K_{m,m}`, with ports
`x ↦ x ± p (mod m)`.  Switching one edge index `q` exchanges the copies at the two edges with that
index (`portGraph m (some q)`): the result is connected, every node is within distance `8` of the root
(`topology_dist_le`; the proof uses `depth ≤ 12`), and has the same degrees and reverse ports as the unswitched graph.
All `k` agents start at a root of copy `0`; in the fully synchronous, fault-free run with empty
boards an agent's view is therefore the same in both graphs (`fixedView_eq`), so the runs agree as
long as no agent has crossed an edge of index `q` (`portStep_eq`).  In `T` rounds the agents cross
at most `T · k` edge indices; with `m = t²`, `k = 96 t³` (`exists_largeLocal_counterexample_parameters`)
we have `n = 4m ≤ k`, `12 · n^{3/2} ≤ k` and `(13C) · k < m²`, so some index `q` is never crossed
(`exists_unread`).  The run on the unswitched graph never leaves copy `0`
(`run_stays_in_first`), hence in the switched graph copy `1` is not visited within
`C · depth + C` rounds (`no_visit_after_switch`, `no_tel_time_at_three_halves`), for every program,
every constant `C` and every size threshold `N₀`, even with unrestricted registers.

`largeLocal_roundUpperOn_false` turns this into the negation of the model-level statement
`RoundUpperOn model_large_local (LargeTeamClass … (3/2)) depth`.  Axioms: `propext`,
`Classical.choice`, `Quot.sound` only (single-core check).
-/


namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds


namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

/-- The large-team threshold holds with `m = t²` and `k = 96t³`, while `m²`
eventually exceeds the total number of moves in `12C + C` rounds. -/
theorem exists_largeLocal_counterexample_parameters (C N₀ : ℕ) :
    ∃ m k : ℕ, 2 ≤ m ∧ 1 ≤ k ∧ N₀ ≤ 2 * (2 * m) ∧ 2 * (2 * m) ≤ k ∧
      (12 : ℝ) * ((2 * (2 * m) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ∧
      (C * 12 + C) * k < m * m :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.exists_counterexample_parameters C N₀

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The instance built by `portInstance` from a port graph `G`, a simple graph `H`, a decidable adjacency relation `hAdj`, a compatibility hypothesis `hCompat`, a root, a team size `k` with `hk : 1 ≤ k`, `hnk : n ≤ k`, and `hconn : H.Connected` satisfies `parts_large_local.instanceOk axes_large_local`. -/
theorem portInstance_ok {n d : ℕ} (G : PortGraph (Fin n) d) (H : SimpleGraph (Fin n))
    (hAdj : DecidableRel H.Adj)
    (hCompat : ∀ v w, H.Adj v w ↔ ∃ p : Fin d, p.val < G.degree v ∧ G.nbr v p = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (hconn : H.Connected) :
    parts_large_local.instanceOk axes_large_local (portInstance G H hAdj hCompat root k hk) := by
  refine ⟨hk, Fin.val_injective, fun i => ?_, ⟨hk, le_rfl, fun _ => rfl⟩,
    ?_, ?_, fun _ => hconn, fun _ _ _ h => h.symm, hnk, inferInstanceAs (Countable (Fin n)), rfl, trivial⟩
  · exact i.isLt
  · exact fun _ _ => rfl
  · exact hconn

/-- The fully synchronous, fault-free run of program `p` on instance `w`, given `h : p.agents = w.team`, for the parts `parts_large_local`: the shared `NbrIdsRun.syncRun`. -/
noncomputable abbrev syncRun (p : GraphAgentProgram) (w : GraphAgentInstance)
    (h : p.agents = w.team) :
    MobilityMatters.Common.Execution (graphAgentSystem w p) (p.toAlgorithm w) :=
  MobilityMatters.Survey.CollaborativeExploration.NbrIdsRun.syncRun parts_large_local p w h

/-- The synchronous run `syncRun p w h` is an admissible execution: `parts_large_local.execOk axes_large_local w h (syncRun p w h).toRelaxed` holds for any program `p`, instance `w`, and `h : p.agents = w.team`, since it is fault-free, synchronous, and starts with the initial configuration. -/
theorem syncRun_ok (p : GraphAgentProgram) (w : GraphAgentInstance) (h : p.agents = w.team) :
    parts_large_local.execOk axes_large_local w h (syncRun p w h).toRelaxed := by
  exact ⟨(syncRun p w h).noFaults, fun _ _ _ => rfl, fun _ => rfl, fun hb => by cases hb⟩

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Graphs.AgentsRound

/-- Counterexample to the exact TEL time guarantee for c = 3/2, even with unrestricted registers. -/
theorem no_tel_time_at_three_halves (u : GraphUniformProgram) (C N₀ : ℕ) :
    ∃ w : GraphAgentInstance,
      parts_large_local.instanceOk axes_large_local w ∧
      (depth w : ℝ) * (w.n : ℝ) ^ (3/2 : ℝ) ≤ (w.team : ℝ) ∧ N₀ ≤ w.n ∧
      ∃ (h : (u.runProgram w.team).agents = w.team)
        (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (u.runProgram w.team))
          ((u.runProgram w.team).toAlgorithm w)),
        parts_large_local.timing.predicate e.sched ∧
        e.conf 0 = parts_large_local.initialConf w (u.runProgram w.team) h ∧
        parts_large_local.execOk axes_large_local w h e ∧
        ∀ r ≤ C * depth w + C, ¬ MobilityMatters.Specs.TeamExploresBy (agentPosition e) r := by
  obtain ⟨m, k, hm₂, hk, hN, hnk, hteam, hbudget⟩ :=
    exists_largeLocal_counterexample_parameters C N₀
  have hm : 0 < m := by omega
  let p := u.runProgram k
  have ha : p.agents = k := Nat.max_eq_right hk
  obtain ⟨q, hbad⟩ := MobilityMatters.Survey.CollaborativeExploration.NbrIdsRun.no_visit_after_switch
    parts_large_local
    (fun _ _ _ _ _ _ => rfl) m k (C * 12 + C) hm hk p ha hbudget
  let w := world m k hm hk (some q)
  have hconn : w.H.Connected := topology_connected m hm₂ q
  have hdepth : depth w ≤ 12 := by
    unfold depth
    apply Finset.sup_le
    intro v _
    exact (topology_dist_le m hm₂ q v).trans (by decide)
  refine ⟨w, portInstance_ok _ _ _ _ _ _ hk hnk hconn, ?_, hN, ha,
    (syncRun p w ha).toRelaxed, fun _ => rfl, rfl, syncRun_ok p w ha, ?_⟩
  · change (depth w : ℝ) * ((2 * (2*m) : ℕ) : ℝ) ^ (3/2 : ℝ) ≤ (k : ℝ)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hdepth) (by positivity)).trans hteam
  · intro r hr
    apply hbad r
    exact hr.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hdepth) C)

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds






namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The same counterexample directly refutes the model-level upper bound of
hub task 467 at exponent 3/2. -/
theorem largeLocal_roundUpperOn_false :
    ¬ RoundUpperOn model_large_local
      (LargeTeamClass model_large_local (measures axes_large_local (by decide)) (3 / 2))
      (measures axes_large_local (by decide)).depth := by
  intro hupper
  obtain ⟨u, _, C, hbound⟩ := hupper
  change parts_large_local.UniformAlgo at u
  obtain ⟨w, hw, hteam, _, _, e, hsync, hinit, hexec, hmiss⟩ :=
    no_tel_time_at_three_halves u.1 C 0
  have hadm : model_large_local.admits u w := (composeU_admits _ _ _ _ u w).2 hw
  obtain ⟨_, hfinite, htime⟩ := hbound w hadm hteam
  let a := u.1.runAlgorithm w.team
  change ∃ h : a.program.agents = w.team, ∃ t,
    parts_large_local.TimeBound axes_large_local a w h t at hfinite
  change leastTime (parts_large_local.TimeBound axes_large_local a w) ≤ C * depth w + C at htime
  obtain ⟨ha, t, ht⟩ := hfinite
  have ht' := leastTime_spec ha ⟨t, ht⟩
  obtain ⟨r, hr, hcover⟩ := ht' e hsync hinit hexec
  have hrtime : r ≤ C * depth w + C := calc
    r ≤ execDelay e + leastTime (parts_large_local.TimeBound axes_large_local a w) := hr
    _ = leastTime (parts_large_local.TimeBound axes_large_local a w) :=
      (congrArg (· + leastTime (parts_large_local.TimeBound axes_large_local a w))
        (execDelay_of_FSync e hsync)).trans (Nat.zero_add _)
    _ ≤ C * depth w + C := htime
  exact hmiss r hrtime hcover

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalNbrIds
