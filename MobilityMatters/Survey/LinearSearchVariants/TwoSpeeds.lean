module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.TwoSpeeds

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `TwoSpeeds`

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

/-- **The model of the linear-search family** for the survey's variant "Two robots of
different speeds, both must reach the target": two robots on the line, of maximum speeds
`v₁ ≤ v₂`, which must **both** reach the target; the measure is the time until the last
robot arrives, divided by the distance to the target. -/
noncomputable def twoSpeedsModel (v₁ v₂ : ℝ) (hv : 0 < v₁ ∧ v₁ ≤ v₂) : Model where
  assumptions := Claims.linear_search.assumptions_two_speeds
  World := {x : ℝ // 1 ≤ |x|}
  Algo := LineStrategy 2
  goal A w := ∀ i, ∃ t, 0 ≤ t ∧ A w.1 i t = w.1
  Solves A w := Causal A ∧ DistinctSpeeds (fun i => if i = 0 then v₁ else v₂) (A w.1) ∧
    (∀ i, A w.1 i 0 = 0) ∧
    ∃ t, 0 ≤ t ∧ t ≤ (twoSpeedsRatio v₁ v₂ A) * |w.1| ∧
      ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ A w.1 i s = w.1
  team _ := 2
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A _ := twoSpeedsRatio v₁ v₂ A

/-- **The model of the variant "Two robots of different speeds"** of the survey, with a slow
robot of speed 1 and a fast robot of speed 2. -/
noncomputable def model_two_speeds : Model := twoSpeedsModel 1 2 (by constructor <;> norm_num)

/-- **The survey's result for the variant "Two robots of different speeds, both must reach
the target"** [Bampas2019Speeds]: with face-to-face communication, the optimal strategy is
known for every ratio of the two speeds, and wireless communication helps only while the
faster robot is at most `√17 + 4 ≈ 8.12` times faster.

What is proved here is weaker: with a slow robot of speed 1 and a fast robot of speed 2, the
**mimicry strategy** -- the slow robot follows the path of the fast robot at its own speed
-- brings both robots to the target within nine times its distance, and the last robot to
arrive is the slow one (`mimicry_ratio`).  The survey's *optimal* strategies are **not**
proved: they depend on the ratio of the speeds and on the meeting points of the two
robots. -/
theorem obligation_Bampas2019Speeds_two_speeds_0 :
    Claim model_two_speeds Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨mimicryStrategy 1 2, ?_, ?_, ?_, ?_, ⟨unitTarget, trivial⟩, ?_⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · intro w _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e e' t _ _ i s _
      rfl
    · refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i = 0 <;> simp [hi]
      · intro i
        exact mimicry_speed i w.1
    · intro i
      exact mimicry_start i w.1
    · obtain ⟨t, ht0, ht1, ht2⟩ := twoSpeedsRatio_spec mimicry_ratio_exists w.1 w.2
      exact ⟨t, ht0, ht1, ht2⟩

end MobilityMatters.Survey.LinearSearch
