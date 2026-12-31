module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.LayeredTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.RunTransport
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeAsyncGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalTrace
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TreeEmbed
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseRun

@[expose] public section

/-!
# [Cosson2025Asynchronous] Lemma 5.2 in the model `tree_async_global` (hub task #1180, piece P4)

Contract #1180, rulings (a)-(d), approved 7 Dec 2026. Cos25 v2 Lemma 5.2 (p.10, proof App. B.2
p.18): a `k`-robot algorithm with at most `c (n + k D)` moves gives a fractional tree traversal
algorithm with overhead `(c/k, c)`. Re-proved in the model with:

* (a) one **sentinel** leaf hung under a node `u*` of the final layer; the phase adversary
  ("move the robots until they all stand on `L(t+1)`, no further") never activates a robot on
  `L(t+1)`, so the sentinel is unoccupied at the end of every phase and every valid move bound `b`
  bounds all phase activations (`moves`, `TeamExploresBy`);
* (b) a stay is charged and moves no mass; a phase that never ends contradicts the bound (the
  prefix of `b + 1` activations, extended round-robin into a fair sequential run);
* (c) the instance puts the child-side port of every parent edge at `0`, labels each node by the
  encoding of its path (`2 · encode u`, the sentinel `1`: injective and fixed by the instance, in
  place of discovery-order labels), and the run prefix on two trees that agree on `T(L(≤ t+1))` is
  the same: `phaseStart_indep` (`PhaseIndep.lean`, a robot-wise correspondence of the two runs;
  `RunTransport.prefix_transport` needs a globally injective node map), so `x(t+1)`, the
  robots' distribution (mass `1/k` each) on `L(t+1)` at the end of phase `t`, is a function of the
  history;
* (d) the port bound is `w + 2` (at most `w` children, the parent, the sentinel).

Constants: the instance has `n ≤ length + 1` nodes and depth `≤ D + 1`, every activation moves mass
`1/k` along one edge, so `Cost ≤ b / k ≤ (c/k)(length + 1) + c (D + 1)`, within
`(3 c / k) · length + (3 c + 3) · D` (an instance of depth `0` costs `0`).

| Lean | content | status |
|---|---|---|
| `meas` | the row's measures (`measuresAt … true`, task #364) | definition |
| `model_to_traversal` | Cos25 Lemma 5.2 in the model, overhead `(3c/k, 3c+3)` on width-`w` instances | PROVED (over the pieces below) |

Pieces (hub split of #2998, 7 Dec 2026): `TraversalTrace.overhead_of_trace` (the accounting, #3022),
`TreeEmbed.exists_treeEmb` (the tree instance with the sentinel, ports and labels, #3023),
`PhaseRun.simulation_of_emb` (the phase adversary, termination from the move bound, the
indistinguishability by `RunTransport.prefix_transport`, #3024).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.ModelToTraversal

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The measures of the row `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` (task #364). -/
noncomputable abbrev meas : Measures model_tree_async_global :=
  measuresAt axes_tree_async_global (by decide) true

/-- **Cos25 Lemma 5.2 in the model.** If the program `a` explores every admitted instance with team
`k` within `c (n + k D)` moves (a valid bound of `meas.movesAtMost`), then some fractional algorithm
has overhead `(3 c / k, 3 c + 3)` on width-`w` instances. -/
theorem model_to_traversal (a : model_tree_async_global.Algo) (w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x : model_tree_async_global.World, model_tree_async_global.admits a x →
      model_tree_async_global.teamAt a x = k →
      ∃ b : ℕ, meas.movesAtMost a x b ∧
        (b : ℝ) ≤ c * ((model_tree_async_global.size x : ℝ) + (k : ℝ) * (meas.depth x : ℝ))) :
    ∃ x : FracAlg, x.HasOverhead w (3 * c / k) (3 * c + 3) := by
  obtain ⟨E, hgood, hagree⟩ := TreeEmbed.exists_treeEmb w k hw hk
  obtain ⟨pos, hpos⟩ := PhaseRun.simulation_of_emb a w k hw hk c hc hbound E hgood hagree
  exact ⟨_, TraversalTrace.overhead_of_trace w k hk c hc pos hpos⟩

end MobilityMatters.Survey.CollaborativeExploration.ModelToTraversal
