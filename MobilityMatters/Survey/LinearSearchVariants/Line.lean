module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.Line

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `Line`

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

/-- **The model of the linear-search family** for the survey's variant "One robot on a line":
one robot on the real line, starting at the origin, moving at speed at most 1; the target
lies at an unknown point at distance at least 1; the measure is the competitive ratio.
The goal of the survey is *search*: the task ends when the first robot reaches the target. -/
noncomputable def model_line : Model where
  assumptions := Claims.linear_search.assumptions_line
  World := {x : ℝ // 1 ≤ |x|}
  Algo := LineStrategy 1
  goal A w := ∃ t, 0 ≤ t ∧ A w.1 0 t = w.1
  Solves A w := Causal A ∧ (∀ i, SpeedBounded 1 (A w.1 i) ∧ A w.1 i 0 = 0) ∧
    ∃ t, 0 ≤ t ∧ t ≤ (lineRatio A) * |w.1| ∧ A w.1 0 t = w.1
  team _ := 1
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time A _ := lineRatio A

/-- **The survey's result for the variant "One robot on a line"** [BaezaYates1993Searching]:
the doubling strategy walks out to `2^i` on the right for even `i` and to `2^i` on the left
for odd `i`, and finds every target at distance at least 1 within nine times that distance.
The assumptions are the survey's, and the goal is the survey's: the first robot to reach
the target ends the task.

The generated obligation states the bound on the model's **real** measure `cost` -- the
competitive ratio is a real number, and not a number of rounds -- so the fourth goal below
is that the competitive ratio of the doubling strategy is at most `9`. -/
theorem obligation_BaezaYates1993Searching_line_0 :
    Claims.linear_search.obligation_BaezaYates1993Searching_line_0 model_line rfl := by
  refine ⟨doublingStrategy, ?_, ?_, ?_, ?_, ⟨unitTarget, trivial⟩, ?_⟩
  · trivial
  · trivial
  · trivial
  · intro w
    have hcost : model_line.cost doublingStrategy w = (9 : ℝ) := by
      show (lineRatio doublingStrategy : ℝ) = 9
      exact_mod_cast doublingStrategy_ratio
    show model_line.cost doublingStrategy w ≤ 9
    rw [hcost]
  · intro w _
    refine ⟨doublingStrategy_causal, ?_, ?_⟩
    · intro i; exact doublingStrategy_legal i w.1
    · obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches w.1 w.2
      refine ⟨t, ht0, ?_, ?_⟩
      · rw [doublingStrategy_ratio]; exact ht1
      · have : doublingStrategy w.1 0 t = doublingPos t := rfl
        rw [this]; exact ht2

/-- **The doubling strategy satisfies the sup reading of the lower bound for `r = 9`.**

The real measure of the model is the competitive ratio of the strategy, and it is `9` in
every instance (`doublingStrategy_ratio`), so for every `ε > 0` there is an instance whose
measure is at least `9 - ε`: the sup reading of `RNeeds` holds for the doubling strategy.
The instance-level ratio of the strategy -- the time at which the robot first reaches the
target, divided by the distance to it -- comes arbitrarily close to `9` without ever
reaching it (`doubling_sup_reading`, `doubling_not_within`), which is why the lower bound
is a statement about a **supremum**. -/
theorem doubling_satisfies_sup_reading :
    ∀ ε > 0, ∃ w : model_line.World, 9 - ε ≤ model_line.cost doublingStrategy w := by
  intro ε hε
  refine ⟨⟨(1:ℝ), by norm_num⟩, ?_⟩
  have hcost : model_line.cost doublingStrategy ⟨(1:ℝ), by norm_num⟩ = 9 := by
    show (lineRatio doublingStrategy : ℝ) = 9
    exact_mod_cast doublingStrategy_ratio
  linarith

/-- **The survey's lower bound for the variant "One robot on a line"** [BaezaYates1993Searching,
Theorem 2.1]: no deterministic strategy finds every target within eight times its distance.

This statement is **not proved in this file** (it is the statement only; a proof here would need
the turning-point analysis, which lives in `MobilityMatters/Variants/LinearSearch/Line.lean`, that
imports this file): it is proved there, once, as
`Variants.LinearSearch.Line.obligation_lb_BaezaYates1993Searching_line_0`, whose type is exactly
this proposition.  The classical argument describes an arbitrary deterministic
strategy by its *turning points* `x₁, x₂, …` on alternating sides, lets the adversary put
the target just beyond `xᵢ`, and derives from the competitive ratio the inequality
`S_{i+1} ≤ c · xᵢ` for the partial sums `Sⱼ = x₁ + … + xⱼ`; since `q + c/q ≥ 2√c`, the
quotients `qᵢ = S_{i+1}/Sᵢ` would drop by a fixed amount at every step if `c < 4`, which is
impossible; hence `c ≥ 4` and the competitive ratio is at least `1 + 2·4 = 9`.  Formalising
this needs a description of the turning points of an arbitrary strategy and the adversary
that places the target just beyond a turning point, neither of which is part of this model.

What *is* proved here is the other side of the same statement: `doublingStrategy_ratio`
shows that the doubling strategy's competitive ratio is exactly 9, so 9 is achieved and no
smaller integer ratio can be achieved by it; and `doubling_not_within_8` exhibits the
adversary's target for the doubling strategy (the point `4.1` on the right).

The generated obligation is `RNeeds model_line 9`: every strategy that finds the target in
*every* instance has a competitive ratio of at least `9` (the **adversary** chooses the
position of the target, so this is the survey's own reading of the lower bound).  The
reading is the **supremum** one: for every `ε > 0` there is an instance whose competitive
ratio is at least `9 - ε`, which is what a competitive ratio that is not attained means
(`doubling_satisfies_sup_reading`, `doubling_sup_reading`). -/
def stmt_obligation_lb_BaezaYates1993Searching_line_0 : Prop :=
  Claims.linear_search.obligation_lb_BaezaYates1993Searching_line_0 model_line rfl

/-- **The survey's optimality claim for the variant "One robot on a line"**: the time is
tight, at 9.

This statement is **not proved in this file**; it is proved in
`Variants/LinearSearch/Line.lean` (`obligation_optimal_time_line`).  The generated obligation `obligation_optimal_time_line` is
now stated on the model's **real** measure `cost` -- the competitive ratio is a real
number, and not a number of rounds -- and reads
`RClaim model_line … (RBound.exact 9) ∧ RNeeds model_line 9`: some strategy has a
competitive ratio of exactly `9`, and no strategy has a smaller one.  The first half is
`obligation_BaezaYates1993Searching_line_0`, which is proved here; the second half is the
lower bound of [BaezaYates1993Searching, Theorem 2.1], which is proved in
`Variants/LinearSearch/Line.lean` (`obligation_optimal_time_line`, the type of this statement). -/
def stmt_obligation_optimal_time_line : Prop :=
  Claims.linear_search.obligation_optimal_time_line model_line rfl

end MobilityMatters.Survey.LinearSearch
