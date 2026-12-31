module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree
public import MobilityMatters.Survey.CollaborativeExploration.LargeGlobal.TreeLowerGlobalRun
public import MobilityMatters.Survey.CollaborativeExploration.Shared.HardinstOk

@[expose] public section

/-!
# Collaborative exploration, `large_global`: the large-team tree lower bound ([Dereniowski2015Fast] Thm 4.1 (i))

Subtask of hub task 403 (`obligation_lb_Dereniowski2015Fast_large_global_0`, pinned at
`treeMeasures axes_large_global`).  [Dereniowski2015Fast] Thm 4.1 (i) (p.47, proof pp.47-48): for
every increasing `f` with `log f(n) = o(log n)` there are trees in `T_{n,D}`, `D = Θ(f)`, on which
every strategy with `D n^c` agents needs `D (1 + 1/c - o(1))` rounds.  The engine's agents read
the global view (since hub task 362) and see no neighbour identifiers (GA-nbr-ids), so they are
weaker than the source's global-communication strategies and the bound transfers; the statement is
for real `c ≥ 1`.

**Proof.**  The proof of hub task 464 (the window recursion of `LargeTeam/HardTreeAdversary.lean`,
written for local agents, over the co-located run) was withdrawn on 26 Nov 2026 (hub task 362,
GA-global).  Since then `model_large_global` admits only runs that follow the global view; the row
is re-proved over the global view in `LargeGlobal/TreeLowerGlobalRun.lean`
(`LargeGlobalTreeLowerG.largeGlobal_largeTeamDepthLowerG`, subtask of hub task 1526, which decides
whether the window recursion survives the global view or follows the source's counting for global
strategies).  This file keeps the admission of the hard trees and names the result.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1 (i), p.47 (factor `1 + 1/c`, `c ≥ 1`) | `largeGlobal_largeTeamDepthLower` | PROVED over the global view, from the stub `LargeGlobalTreeLowerG.largeGlobal_largeTeamDepthLowerG` (subtask of hub task 1526) |
| the hard tree is admitted by the variant | `hardInst_ok` | PROVED (`hardInst_isTree`, #482) |
| the global run is admitted | `GlobalSync.canonG_admitted` (hub task 1526) | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalTreeLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The hard instance is admitted by the variant when `n ≤ k`. -/
theorem hardInst_ok (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (q : ℕ → Fin Δ)
    (hkn : hN D Δ κ ≤ k) :
    parts_large_global.instanceOk axes_large_global (hardInst D Δ κ k hD hΔ hk q) := by
  exact MobilityMatters.Survey.CollaborativeExploration.Shared.hardInst_instanceOk_large_global
    D Δ κ k hD hΔ hk q hkn

/-- [Dereniowski2015Fast] Thm 4.1 (i) at the variant's model and the family's tree measures, for
every real `c ≥ 1`, over the global view (hub task 1526). -/
theorem largeGlobal_largeTeamDepthLower (c : ℝ) (hc : 1 ≤ c) :
    LargeTeamDepthLower model_large_global (treeMeasures axes_large_global (by decide)) 1 c :=
  LargeGlobalTreeLowerG.largeGlobal_largeTeamDepthLowerG c hc

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalTreeLower
