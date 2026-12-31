module

public import MobilityMatters.Survey.TreasureHunt.VertexPermutedTrap
public import MobilityMatters.Formalization.Bound.TreasureHunt.Dynamic

@[expose] public section

/-!
# Treasure hunt / `dynamic`: the two generated rows at `model_dynamic` (coordinator 2b of hub tasks 1177 and 116)

Since the 2b of hub task 1177, `model_dynamic` is `composeUDynGoal axes_dynamic familyGoal
(dynamicsReading .oneInterval) parts_dynamic DynGoal.treasureHuntAny`, which is `VertexPermutedTrap.modelDyn`
by `rfl` (`model_dynamic_eq_modelDyn`). The two rows are generated as the unrestricted
`Question M finite finite finite finite`, and hub task 116 proved exactly that statement (`lb_question`).

| Source | Lean name | Status |
|---|---|---|
| [Ayoubi2026Online] Thm 1 p. 6, the row as generated | `obligation_lb_Ayoubi2026Online_dynamic_0_proved` | PROVED (generated `Question`, deterministic agents) |
| the time optimality "impossible" | `obligation_optimal_time_dynamic_proved` | PROVED (same statement) |

Scope, as the #116 ruling requires: the adversary uses star snapshots, not vertex-permuted rings (the
model's 1-interval adversary admits every connected spanning subgraph, so "even in VP rings" is not
carried); the agents get the engine's co-located view, weaker than the paper's; the goal is "some agent
reaches the treasure" (§3 p. 4); the randomized half of Thm 1 is NOT FORMALISED. The restatement to the
source's class (k agents at one node, k ≤ n - 3: `QuestionOnT`, proved as `lb_questionOnT`) is a later
generator change.
-/

namespace MobilityMatters.Survey.TreasureHunt.DynamicRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.TreasureHunt.Models

theorem model_dynamic_eq_modelDyn : model_dynamic = VertexPermutedTrap.modelDyn := rfl

/-- **Row `lb_Ayoubi2026Online_dynamic_0`** at `model_dynamic`. -/
theorem obligation_lb_Ayoubi2026Online_dynamic_0_proved :
    Claims.treasure_hunt.obligation_lb_Ayoubi2026Online_dynamic_0_at_model :=
  VertexPermutedTrap.lb_question

/-- **Row `optimal_time_dynamic`** at `model_dynamic` (the same statement). -/
theorem obligation_optimal_time_dynamic_proved :
    Claims.treasure_hunt.obligation_optimal_time_dynamic_at_model :=
  VertexPermutedTrap.lb_question

end MobilityMatters.Survey.TreasureHunt.DynamicRows

#print axioms MobilityMatters.Survey.TreasureHunt.DynamicRows.obligation_lb_Ayoubi2026Online_dynamic_0_proved
