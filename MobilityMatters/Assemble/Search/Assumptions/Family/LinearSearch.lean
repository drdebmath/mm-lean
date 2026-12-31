module

public import MobilityMatters.Assemble.Search.Assumptions.Goal

@[expose] public section

/-!
# The family `linear-search`: its measure

The measure the strategy of a linear-search variant claims: a function of the number of rays on
the star, the competitive ratio at the speeds of the instance on the line with distinct speeds,
the competitive ratio otherwise (the old engine's `taskMeasure` at the family `linear-search`).
The goals are `LinearSearch/Goal/<Value>.lean`.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The **measure** of a linear-search variant, given the domain and the speeds. -/
noncomputable def measure (D : Family.Domain.Meaning) (S : Model.Speeds.Meaning)
    (alg : SearchStrategy) (w : SearchInstance) : ℝ :=
  bif D.rays then alg.raysBound w.rays
  else bif D.line then (bif S.distinct then alg.speedBound w.speeds else alg.T) else alg.T

end MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch
