module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeLocal
public import MobilityMatters.Survey.CollaborativeExploration.LargeLocal.NbrIdsCounterexample
public import MobilityMatters.Survey.CollaborativeExploration.LargeLocal.TreeLower

@[expose] public section

/-!
# Collaborative exploration, `large_local`: the two audited rows over the generated model

Hub task 404.  Variant `large_local` ("Large teams, local communication"), model
`Models.model_large_local`; readings and declared deviations of the accepted audit, hub task 181
(commit `a13572d9`).  Each row is stated at its `_at_model` pin (the measures of
`Formalization/Previews/CollaborativeExploration/TreeLower/LargeLocal.lean`): the generated
obligations take a free `measures` argument and only the pin counts as the row (hub task 183
ruling (3), #364).

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1 (ii), p.47 (proof sketched p.48): `D(1 + 2/c - o(1))` on trees, `⌈D n^c⌉` agents, local communication, real `c ≥ 1` | `obligation_lb_Dereniowski2015Fast_large_local_0` (at `treeMeasures axes_large_local`) | PROVED (28 Nov 2026) through subtask 468 (`LargeLocal/TreeLower.lean`, `largeLocal_largeTeamDepthLower`) |
| [Dereniowski2015Fast] Thm 3.4, p.46 (upper, `O(D)` for `k ≥ D n^c`, `c > 1`) and the distance bound (lower) | `obligation_optimal_time_large_local` (at `measures axes_large_local`) | FALSE IN THE MODEL (GA-nbr-ids): `obligation_optimal_time_large_local_false`, from the counterexample at `c = 3/2` (`LargeLocal/NbrIdsCounterexample.lean`, `largeLocal_roundUpperOn_false`); the lower half `NeedsOmegaTimeT` is PROVED in subtask 466 (`LargeLocal/DepthLower.lean`, `largeLocal_needsOmegaTimeT_depth`; not imported here, to keep the closure within budget) |
| [Dereniowski2015Fast] Thm 4.1 for `0 < c < 1` | none | NOT FORMALISED: teams `D n^c < n` are not admitted under `team = large` |

**Declared deviations relied on** (audit #181): GA-nbr-ids (the engine's view has no neighbour
identifiers, which the source's agents read, Lemma 3.1 p.45): it makes the upper half of the
optimality row false in the model (two-copy switched `K_{m,m}` with degree- and
reverse-port-preserving switch, see `NbrIdsCounterexample`); lower bounds transfer to the source's
stronger agents.  GA-known-n (no knowledge of `n`).  The engine's programs versus the paper's
strategies: transfer argued, not Lean-checked.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsLargeLocal

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- [Dereniowski2015Fast] Thm 4.1 (ii) p.47, at the row's pin (`treeMeasures axes_large_local`). -/
theorem obligation_lb_Dereniowski2015Fast_large_local_0 :
    Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_local_0
      model_large_local model_large_local_assumptions
      (treeMeasures axes_large_local (by decide)) :=
  fun c hc => LargeLocalTreeLower.largeLocal_largeTeamDepthLower c hc

/-- The `Θ(D)` optimality row ([Dereniowski2015Fast] Thm 3.4 p.46 and the distance bound) is
FALSE in `model_large_local` at its pin (`measures axes_large_local`): its upper half fails at
`c = 3/2` because the engine's view has no neighbour identifiers (GA-nbr-ids). -/
theorem obligation_optimal_time_large_local_false :
    ¬ Claims.collaborative_exploration.obligation_optimal_time_large_local
      model_large_local model_large_local_assumptions
      (measures axes_large_local (by decide)) :=
  fun h => LargeLocalNbrIds.largeLocal_roundUpperOn_false (h (3 / 2) (by norm_num)).1

end MobilityMatters.Survey.CollaborativeExploration.RowsLargeLocal
