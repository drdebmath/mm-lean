module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.LineRandomized

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `LineRandomized`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/LinearSearch.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LinearSearch.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.LinearSearch

set_option linter.unusedVariables false
open Classical
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization

/-- **The model of the linear-search family** for the survey's variant "One randomized robot
on a line": one robot on the line that tosses coins before it starts; the target lies at an
unknown distance at least 1 on an unknown side; the measure is the *expected* competitive
ratio against an oblivious adversary. -/
noncomputable def model_line_randomized : Model where
  assumptions := Claims.linear_search.assumptions_line_randomized
  World := {x : ℝ // 1 ≤ |x|}
  Algo := RandomizedStrategy
  goal A w := (expectedTime A w.1 : ENNReal) < ⊤
  Solves A w := (∀ i, Causal (A.strat i)) ∧
    (∀ i, ∀ j, SpeedBounded 1 (A.strat i w.1 j) ∧ A.strat i w.1 j 0 = 0) ∧
    (expectedTime A w.1 : ENNReal) ≤ ENNReal.ofReal ((expectedRatio A) * |w.1|)
  team _ := 1
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time A _ := expectedRatio A

/-- **A randomized strategy with a finite expected competitive ratio exists**: the strategy
that tosses one coin for the first side and then doubles has expected competitive ratio at
most `9`, which is the claim the model can prove.

This is **weaker** than the survey's own bound for the variant, which is `≈ 4.5911`
[Kao1996Randomized]; see `stmt_obligation_Kao1996Randomized_line_randomized_0`. -/
theorem randomSide_expectedRatio_le_9 :
    RClaim model_line_randomized (Bound.finite) (Bound.finite) (Bound.finite)
      (RBound.atMost 9) := by
  refine ⟨randomSideStrategy, ?_, ?_, ?_, ?_, ⟨unitTarget, trivial⟩, ?_⟩
  · trivial
  · trivial
  · trivial
  · intro w
    have hcost : model_line_randomized.cost randomSideStrategy w
        = (expectedRatio randomSideStrategy : ℝ) := by
      show (expectedRatio randomSideStrategy : ℝ) = _
      rfl
    show model_line_randomized.cost randomSideStrategy w ≤ 9
    rw [hcost]
    have hle : expectedRatio randomSideStrategy ≤ 9 := randomSide_ratio_le
    norm_cast
  · intro w _
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases randomSide_cases i with h0 | h1
      · rw [randomSide_strat, ite_eq_left h0]
        exact doublingStrategy_causal
      · rw [randomSide_strat, ite_eq_right (by omega)]
        exact mirrorStrategy_causal
    · intro i j
      rcases randomSide_cases i with h0 | h1
      · rw [randomSide_strat, ite_eq_left h0]
        exact doublingStrategy_legal j w.1
      · rw [randomSide_strat, ite_eq_right (by omega)]
        exact mirrorStrategy_legal j w.1
    · exact expectedRatio_spec randomSide_ratio_exists w.1 w.2

/-- **The survey's result for the variant "One randomized robot on a line"**: the optimal
expected competitive ratio is `≈ 4.5911` [Kao1996Randomized].

This is **not proved** here.  The generated obligation states the survey's own bound on the
model's real measure `cost` -- the expected competitive ratio is at most `4.5912`, the
value of the survey rounded up at the last digit -- and that needs the strategy of
[Kao1996Randomized] (SmartCow), whose *first* turning point is itself random.  What *is*
proved here is the weaker statement that a randomized strategy with a finite expected
competitive ratio exists: the strategy that tosses one coin for the first side and then
doubles has expected competitive ratio at most `9`
(`randomSide_expectedRatio_le_9`). -/
def stmt_obligation_Kao1996Randomized_line_randomized_0 : Prop :=
  Claims.linear_search.obligation_Kao1996Randomized_line_randomized_0 model_line_randomized rfl

end MobilityMatters.Survey.LinearSearch
