module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeAsyncGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeAsyncGlobal

@[expose] public section

/-!
# Statement preview, variant `tree_async_global`: collaborative exploration lower bounds (task #53, step 2a, 16 Nov 2026)

NOT GENERATED. One variant's part of the preview of task #53 (index:
`Formalization/Previews/CollaborativeExploration/TreeLower.lean`; restructured per variant by the
coordinator's FOLLOW-UP #53, 16 Nov 2026, so that each file stays within the import budget). The
definitions are the ones `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/CollaborativeExploration/TreeAsyncGlobal.lean`, namespace `Claims.collaborative_exploration`,
as approved in APPROVAL #53 (1/2) and (2/2); they are written here in the namespace
`Previews.collaborative_exploration` so that they do not clash with the generated names. They are
statements only: no proof is given (status STATED ONLY). The shapes are in
`Formalization/CollaborativeLower.lean`.

**Intended instantiation** (APPROVAL #53 (2/2), change (2)). The `measures` argument is free, as in
the family's existing rows, and so admits trivial instances (`movesAtMost := ⊥` makes
`MoveRegretLower` vacuous). The `*_at_model` definitions pin each row at the variant's model with
`measuresAt axes h true` (the model is assembled with `epochs = true`, `model_tree_async_global_eq_assembleT`; the measures do not read time, and `measuresAt_false` : `measuresAt axes h false = measures axes h`, by `rfl`), and the `*_at_model_iff` lemmas unfold them by `Iff.rfl`.

| entry | source | Lean | status |
|---|---|---|---|
| tree-async-global, lower bound 0 | [Cosson2025Asynchronous] Thm 3.2, p.7-8 | `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` | STATED ONLY |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

namespace collaborative_exploration

/-! ### `tree_async_global` -/

/-- **Survey lower bound [Cosson2025Asynchronous]** on the measure `time` (moves), on the
variant "Trees, asynchronous, complete communication": the survey writes "at least
\\Omega(\\log^2 k)\\cdot(n+kD)"; "equivalently, any $\\mathrm{CR}(k)(n+kD)$-move algorithm has
$\\mathrm{CR}(k)=\\Omega(\\log^2 k)$". Bottleneck: adversarial activation. Preconditions:
asynchronous, the adversary picks the agent that moves; centralised or distributed; from a
layered-graph-traversal lower bound.

Source: [Cosson2025Asynchronous], **Theorem 3.2**, p.7-8: "Any asynchronous collective tree
exploration algorithm that explores any tree with n nodes and depth D in at most
O(c(k)(n+kD)) moves satisfies c(k) = Ω(log² k)." Moves are activations summed over the agents
(rule S4, one robot per round, p.7), as `CollaborativeExploration.moves` counts them. The proof
argues from `c(k) = o(log² k)`, which gives the infinitely-often form in `k` of
`MoveRegretLower`. No new shape: this is the second conjunct of the existing
`obligation_optimal_time_tree_async_global`. -/
def obligation_lb_Cosson2025Asynchronous_tree_async_global_0 (M : Model)
    (hassumptions : M.assumptions = Claims.collaborative_exploration.assumptions_tree_async_global)
    (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveRegretLower M measures

def obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model : Prop :=
  obligation_lb_Cosson2025Asynchronous_tree_async_global_0 model_tree_async_global
    model_tree_async_global_assumptions (measuresAt axes_tree_async_global (by decide) true)

theorem obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model_iff :
    obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model ↔
      MoveRegretLower model_tree_async_global (measuresAt axes_tree_async_global (by decide) true) :=
  Iff.rfl

end collaborative_exploration

end Previews
