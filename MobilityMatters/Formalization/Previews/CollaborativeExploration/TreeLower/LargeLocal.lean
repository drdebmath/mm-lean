module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeLocal

@[expose] public section

/-!
# Pins, variant `large_local`: collaborative exploration large-team rows (task #53 preview; hub task 181)

NOT GENERATED. One variant's part of the preview of task #53 (index:
`Formalization/Previews/CollaborativeExploration/TreeLower.lean`). Since the coordinator 2b of hub
task 181 (19 Nov 2026) the rows are emitted by `scripts/formalize.py` (`LARGE_TEAM_ROWS`) into
`Formalization/Claims/CollaborativeExploration/LargeLocal.lean`, and this file holds only their
**pins**: each `*_at_model` instantiates the generated row at `model_large_local` and the family's
measures (`treeMeasures axes_large_local` for the lower bound, tree := `w.H.IsTree`; `measures
axes_large_local` for the optimality row). The family's obligations take a free `measures` argument, so
an unpinned row admits trivial instances; only the pins count as the rows (hub task 183 ruling
(3), family follow-up #364). The pins cannot live in the generated claims file: they need
`model_large_local_assumptions`, whose file imports the claims file (hub task 183, finding P1).
Statements only, status STATED ONLY.

| entry | source | Lean | status |
|---|---|---|---|
| large-local, lower bound 0 (`c ≥ 1`) | [Dereniowski2015Fast] Thm 4.1 (ii), p.47 | `Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_local_0`, pinned `_at_model` | STATED ONLY |
| large-local, optimality `time` `Θ(D)` | [Dereniowski2015Fast] Thm 3.4, p.46 (upper); distance bound (lower) | `Claims.collaborative_exploration.obligation_optimal_time_large_local`, pinned `_at_model` | STATED ONLY |
| large-global / large-local, Thm 4.1 for `0 < c < 1` | [Dereniowski2015Fast] Thm 4.1, p.47 | none | NOT FORMALISED: teams `D n^c < n` are not admitted under `team = large` (`n ≤ k`) |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

namespace collaborative_exploration

/-! ### `large_local`: the rows at the variant's model (hub task 181) -/

/-- LL2, [Dereniowski2015Fast] Thm 4.1 (ii) p.47: the generated row at the variant's model and
the family's measures with the tree class. Only this pin counts as the row (hub task 183 ruling
(3), #364). -/
def obligation_lb_Dereniowski2015Fast_large_local_0_at_model : Prop :=
  Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_local_0 model_large_local
    model_large_local_assumptions (treeMeasures axes_large_local (by decide))

theorem obligation_lb_Dereniowski2015Fast_large_local_0_at_model_iff :
    obligation_lb_Dereniowski2015Fast_large_local_0_at_model ↔
      ∀ c : ℝ, 1 ≤ c → LargeTeamDepthLower model_large_local
        (treeMeasures axes_large_local (by decide)) 2 c := Iff.rfl

/-- LL4, [Dereniowski2015Fast] Thm 3.4 p.46 (upper) and the distance bound (lower): the
generated row at the variant's model and the family's measures. Only this pin counts as the row. -/
def obligation_optimal_time_large_local_at_model : Prop :=
  Claims.collaborative_exploration.obligation_optimal_time_large_local model_large_local
    model_large_local_assumptions (measures axes_large_local (by decide))

theorem obligation_optimal_time_large_local_at_model_iff :
    obligation_optimal_time_large_local_at_model ↔
      ∀ c : ℝ, 1 < c →
        RoundUpperOn model_large_local
          (LargeTeamClass model_large_local (measures axes_large_local (by decide)) c)
          (measures axes_large_local (by decide)).depth ∧
        NeedsOmegaTimeT model_large_local (measures axes_large_local (by decide)).depth
          (LargeTeamClass model_large_local (measures axes_large_local (by decide)) c) :=
  Iff.rfl

/-! ### The pinned tree class is the instance's `SimpleGraph.IsTree` -/

/-- The tree class of `treeMeasures` at `large_local` is `SimpleGraph.IsTree` of the instance. -/
theorem treeMeasures_large_local_tree (w : model_large_local.World) :
    (treeMeasures axes_large_local (by decide)).tree w ↔ isTree w := Iff.rfl

end collaborative_exploration

end Previews
