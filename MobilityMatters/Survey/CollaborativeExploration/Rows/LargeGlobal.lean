module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.LargeGlobal.NbrIdsCounterexample
public import MobilityMatters.Survey.CollaborativeExploration.LargeGlobal.TreeLower

@[expose] public section

/-!
# Collaborative exploration, `large_global`: the two audited rows over the generated model

Hub task 403.  Variant `large_global` ("Large teams, complete communication"), model
`Models.model_large_global`; readings and declared deviations of the accepted audit, hub task 181
(commit `a13572d9`).  Each row is stated at its `_at_model` pin (the measures of
`Formalization/Previews/CollaborativeExploration/TreeLower/LargeGlobal.lean`): the generated
obligations take a free `measures` argument and only the pin counts as the row (hub task 183
ruling (3), #364).

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1 (i), p.47: `D(1 + 1/c - o(1))` on trees, `⌈D n^c⌉` agents, real `c ≥ 1` | `obligation_lb_Dereniowski2015Fast_large_global_0` (at `treeMeasures axes_large_global`) | PROVED over the global view (hub task 1526; withdrawn 26 Nov 2026 by #362), via `LargeGlobalTreeLower.largeGlobal_largeTeamDepthLower` |
| [Dereniowski2015Fast] Thm 3.4, p.46 (upper, `O(D)` for `k ≥ D n^c`, `c > 1`) and the distance bound (lower) | `obligation_optimal_time_large_global` (at `measures axes_large_global`) | STATED ONLY: the lower half is proved over the global run (`LargeGlobalDepthLower.largeGlobal_needsOmegaTimeT_depth`, hub task 1526); the upper half is not proved, and its refutation (`NbrIdsCounterexample`, over the co-located run) was withdrawn on 26 Nov 2026 (#362) and is not restored |
| [Dereniowski2015Fast] Thm 4.1 for `0 < c < 1` | none | NOT FORMALISED: teams `D n^c < n` are not admitted under `team = large` |

**Declared deviations relied on** (audit #181): since hub task 362 `communication := .global` is
read with the global view, and the lower bounds are proved over the global synchronous run
(`GlobalSync.canonG`, hub task 1526), which the model admits.  GA-nbr-ids (the engine's view has
no neighbour identifiers, which the source's agents read, Lemma 3.1 p.45).  A lower bound proved
for the engine's agents is a lower bound only for agents that are weaker still; the engine's agents
(global view, no neighbour identifiers) are weaker than the source's, so the source's lower bound
is the right statement and the proof is of it.  GA-known-n (no knowledge of `n`).  The refutation
of the upper half of the optimality row (two copies of a switched `K_{m,m}`, `NbrIdsCounterexample`)
was over the co-located run; whether it survives the global view (far agents' lights now visible)
is not checked in Lean, so it is not restored.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsLargeGlobal

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- [Dereniowski2015Fast] Thm 4.1 (i) p.47, at the row's pin (`treeMeasures axes_large_global`),
over the global view (hub task 1526). -/
theorem obligation_lb_Dereniowski2015Fast_large_global_0 :
    Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_global_0
      model_large_global model_large_global_assumptions
      (treeMeasures axes_large_global (by decide)) :=
  fun c hc => LargeGlobalTreeLower.largeGlobal_largeTeamDepthLower c hc

/- `obligation_optimal_time_large_global`: STATED ONLY.  Its lower half is
`LargeGlobalDepthLower.largeGlobal_needsOmegaTimeT_depth` (over the global run, hub task 1526); its
upper half ([Dereniowski2015Fast] Thm 3.4) is not proved, and the refutation over the co-located
run (`NbrIdsCounterexample`) was withdrawn on 26 Nov 2026 (#362) and is not restored. -/
end MobilityMatters.Survey.CollaborativeExploration.RowsLargeGlobal
