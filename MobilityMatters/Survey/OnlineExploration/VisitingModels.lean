module

public import MobilityMatters.Survey.OnlineExploration.Models.Common
public import MobilityMatters.Formalization.Claims.OnlineExploration.Cycles
public import MobilityMatters.Formalization.Claims.OnlineExploration.CyclesRandomized

@[expose] public section

/-!
# The models of `online-exploration` on weighted cycles

The graph is revealed on visiting (`Assemble/OnlineExploration/WeightedCycles.lean`, hub task 727);
the cost is masked to the admitted instances as in `Models/Common.lean` (hub task 152).
`scripts/formalize.py` binds the rows to these models (`HAND_WRITTEN_BINDINGS`).

| Source | Lean name | Status |
|---|---|---|
| weighted cycles ([Miyazaki2009Restricted] p. 1621; [Baligacs2026Randomization] Sect. 2) | `model_cycles` | DEFINED |
| a randomized agent, expected cost over the optimum ([Baligacs2026Randomization] Sect. 2) | `model_cycles_randomized` | DEFINED |
| forward-greedy algorithms ([Baligacs2026Randomization] Sect. 5, before Theorem 4) | `ForwardGreedy` | DEFINED |
| RandHeavyTest is forward-greedy | `randHeavyTest_forwardGreedy` | PROVED |
| the survey's assumptions of the variants | `model_cycles_assumptions`, `model_cycles_randomized_assumptions` | PROVED |

## Conventions

* An instance is admitted if it belongs to the class and its optimum is positive.
* The cost of an instance that is not admitted is `0`, so a bound reads the class only.
* The agent returns to its start.  The adversary fixes the cycle in advance.
-/

namespace MobilityMatters.Survey.OnlineExploration.VisitingModels

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.Common

/-- The model of the variant `cycles`: a deterministic agent on weighted cycles. -/
noncomputable def model_cycles : Model :=
  familyModel Claims.online_exploration.assumptions_cycles IsCycle

theorem model_cycles_assumptions :
    model_cycles.assumptions = Claims.online_exploration.assumptions_cycles := rfl

open Classical in
/-- The model of the variant `cycles_randomized`: a randomized agent on weighted cycles, the ratio of
the expected cost and the optimum on the admitted instances, `0` elsewhere. -/
noncomputable def model_cycles_randomized : Model :=
  { cyclesRandomized Claims.online_exploration.assumptions_cycles_randomized with
    cost := fun R I => if Admitted I then eratio R I else 0 }

theorem model_cycles_randomized_assumptions :
    model_cycles_randomized.assumptions =
      Claims.online_exploration.assumptions_cycles_randomized := rfl

/-- **Forward-greedy algorithms** ([Baligacs2026Randomization], Sect. 5): on every cycle, at every
newly visited node that the agent reaches with positive probability, it crosses the edge ahead
whenever the weight `b` of that edge is at most `a + d`.  The first step and the return after the
last node are free. -/
def ForwardGreedy (R : RAlgorithm) : Prop :=
  ∀ I : Instance, IsCycle I → ∀ (k : ℕ) (p : ℝ) (h : List (Fin I.n)), (p, h) ∈ law R I k → p ≠ 0 →
    ∀ (a b d : ℝ) (direct back : Option ℕ), (I.view h).step = .test a b d direct back → b ≤ a + d →
      ∀ x ∈ R.next (I.view h), x.1 ≠ 0 → x.2 = direct

/-- **RandHeavyTest is forward-greedy**, for every parameter `α ≥ 0`, on the views where the explored
distance `a` is nonnegative (every view of an instance, `dist_nonneg`). -/
theorem randHeavyTest_forwardGreedy {α : ℝ} (hα : 0 ≤ α) : ForwardGreedy (randHeavyTest α) := by
  intro I _ k p h _ _ a b d direct back hs hb x hx _
  have ha : 0 ≤ a := by
    unfold View.step at hs
    split_ifs at hs
    all_goals first
      | exact Move.noConfusion hs
      | (rw [← (Move.test.inj hs).1]; exact dist_nonneg I h _ _)
  have hle : b ≤ (α + 1) * a + d := by nlinarith [mul_nonneg hα ha]
  simp only [randHeavyTest, hs, if_pos hle, List.mem_singleton] at hx
  rw [hx]

end MobilityMatters.Survey.OnlineExploration.VisitingModels
