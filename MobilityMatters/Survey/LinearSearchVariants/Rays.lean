module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.Rays

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `Rays`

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

/-- **The model of the linear-search family** for the survey's variant "One robot on `m`
rays": one robot on `m ≥ 2` half-lines with a common origin, moving at speed at most 1;
the target lies on one of the rays at distance at least 1; the measure is the competitive
ratio. -/
noncomputable def model_rays : Model where
  assumptions := Claims.linear_search.assumptions_rays
  World := Σ m : {m : ℕ // 2 ≤ m}, {p : StarPoint m // RaysTarget m p}
  Algo := (m : ℕ) → RayStrategy m
  goal A w := ∃ t, 0 ≤ t ∧ A w.1.1 w.2.1 0 t = w.2.1
  Solves A w := Causal (A w.1.1) ∧
    (∀ i, (∀ s t, 0 ≤ s → s ≤ t →
        starDist (A w.1.1 w.2.1 i s) (A w.1.1 w.2.1 i t) ≤ t - s) ∧
      A w.1.1 w.2.1 i 0 = starOrigin w.1.1 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) w.1.2)) ∧
    ∃ t, 0 ≤ t ∧ t ≤ (raysRatio w.1.1 (A w.1.1)) * (w.2.1.2 : ℝ) ∧ A w.1.1 w.2.1 0 t = w.2.1
  team _ := 1
  size w := w.1.1
  edges _ := 0
  degree _ := 1
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time A w := raysRatio w.1.1 (A w.1.1)
  -- the number of rays, the parameter of the survey's ratio (12 Nov 2026, G7)
  realParam p w := match p with
    | .rays => (w.1.1 : ℝ)
    | _ => 0

/-- **The survey's result for the variant "One robot on `m` rays"**
[BaezaYates1993Searching, Theorem 2.3]: the generalised linear spiral, which turns at the
distances `(m/(m-1))^i` and visits the rays cyclically, has competitive ratio
`1 + 2 m^m/(m-1)^(m-1)`, and no deterministic strategy does better.

This is **not proved** here.  The analysis of the spiral on `m` rays is the same shape as
the analysis of the doubling strategy on the line (Section 2), but the robot's position is
a point of the `m`-star and the metric is the star's metric `starDist`; the geometric
lemmas about the star that the analysis needs are not formalised here.  What *is* formalised
is the model, the statement of the optimal ratio `raysOptimalRatio`, and the fact that the
two-ray star is the line (`starToLine_two`), which is the inclusion between the two values
of the survey's axis `domain`. -/
def stmt_obligation_BaezaYates1993Searching_rays_0 : Prop :=
  Claims.linear_search.obligation_BaezaYates1993Searching_rays_0 model_rays rfl

end MobilityMatters.Survey.LinearSearch
