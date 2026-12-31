module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupUlriRankLt

@[expose] public section

/-!
# Shared fact: equal rank at an injective angle function means equal points

Source: elementary counting. The statement `lac_rank_inj` was proved identically in eight files of
`Survey/UniformCircleFormation`, each for its own private `lacRank` (the number of points of `A`
with smaller angle `q`); this lemma states it on the underlying filter cardinality (cleanup task
#5024). It uses the shared `ulri_rank_lt` (`Shared/DupUlriRankLt`, cleanup task #6637).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_rank_inj` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical
open MobilityMatters.Plane

/-- On a set where the angle `q` is injective, points with the same number of smaller-angle points
are equal. -/
theorem ucf_lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A)
    (he : (A.filter fun z => q z < q x).card = (A.filter fun z => q z < q y).card) :
    x = y := by
  apply hq hx hy
  rcases lt_trichotomy (q x) (q y) with ht | ht | ht
  · exact (ne_of_lt ((ulri_rank_lt hx).1 ht) he).elim
  · exact ht
  · exact (ne_of_lt ((ulri_rank_lt hy).1 ht) he.symm).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
