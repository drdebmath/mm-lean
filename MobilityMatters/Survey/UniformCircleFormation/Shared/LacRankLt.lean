module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupUlriRankLt

@[expose] public section

/-!
# Shared fact: the number of smaller-angle points is strictly monotone in the angle

Source: elementary counting. The statement `lac_rank_lt` was proved identically in eight files of
`Survey/UniformCircleFormation`, each for its own private `lacRank` (the number of points of `A`
with smaller angle `q`); this lemma states it on the underlying filter cardinality (cleanup task
#5135). Its proof now lives in `ulri_rank_lt` (`Shared/DupUlriRankLt`, cleanup task #6637).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_rank_lt` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical
open MobilityMatters.Plane

/-- For `x ∈ A`, `q x < q y` iff fewer points of `A` have angle below `q x` than below `q y`. -/
theorem ucf_lac_rank_lt {A : Finset P} {q : P → ℝ} {x y : P} (hx : x ∈ A) :
    q x < q y ↔
      (A.filter fun z => q z < q x).card < (A.filter fun z => q z < q y).card :=
  ulri_rank_lt hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
