module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Survey.CollaborativeExploration.Shared.ExistsLargeglobalCounterexampleParameters
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.NbrIdsCounterexample
public import MobilityMatters.Survey.CollaborativeExploration.Shared.RunStaysInFirst
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.NbrIdsRun

@[expose] public section

/-!
# Collaborative exploration, large global teams (Dereniowski et al. 2015, Theorem 3.4)

The row `obligation_optimal_time_large_global` is **STATED ONLY**.
Task 362 withdrew the counterexample on 26 Nov 2026 because `model_large_global`
uses the global view. The co-located synchronous run studied here is no longer
admitted by that model.

The port graph consists of two copies of a complete bipartite graph. Switching
edges at a chosen port index joins the copies. The auxiliary lemma
`NbrIdsRun.run_stays_in_first` (`Lemmas/NbrIdsRun.lean`) concerns the unswitched graph and uses the shared
induction from task 5121. It gives no model-level refutation.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

/-- The large-team threshold holds with `m = t²` and `k = 96t³`, while `m²`
eventually exceeds the total number of moves in `12C + C` rounds. -/
theorem exists_largeGlobal_counterexample_parameters (C N₀ : ℕ) :
    ∃ m k : ℕ, 2 ≤ m ∧ 1 ≤ k ∧ N₀ ≤ 2 * (2 * m) ∧ 2 * (2 * m) ≤ k ∧
      (12 : ℝ) * ((2 * (2 * m) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ∧
      (C * 12 + C) * k < m * m :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.exists_counterexample_parameters C N₀

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.Models

theorem portInstance_ok {n d : ℕ} (G : PortGraph (Fin n) d) (H : SimpleGraph (Fin n))
    (hAdj : DecidableRel H.Adj)
    (hCompat : ∀ v w, H.Adj v w ↔ ∃ p : Fin d, p.val < G.degree v ∧ G.nbr v p = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (hconn : H.Connected) :
    parts_large_global.instanceOk axes_large_global (portInstance G H hAdj hCompat root k hk) := by
  refine ⟨hk, Fin.val_injective, fun i => ?_, ⟨hk, le_rfl, fun _ => rfl⟩,
    ?_, ?_, fun _ => hconn, fun _ _ _ h => h.symm, hnk, inferInstanceAs (Countable (Fin n)), rfl, trivial⟩
  · exact i.isLt
  · exact fun _ _ => rfl
  · exact hconn

/-- The fully synchronous, fault-free run of program `p` on instance `w`, given `h : p.agents = w.team`, for the parts `parts_large_global`: the shared `NbrIdsRun.syncRun`. -/
noncomputable abbrev syncRun (p : GraphAgentProgram) (w : GraphAgentInstance)
    (h : p.agents = w.team) :
    MobilityMatters.Common.Execution (graphAgentSystem w p) (p.toAlgorithm w) :=
  MobilityMatters.Survey.CollaborativeExploration.NbrIdsRun.syncRun parts_large_global p w h

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Graphs.AgentsRound

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalNbrIds
