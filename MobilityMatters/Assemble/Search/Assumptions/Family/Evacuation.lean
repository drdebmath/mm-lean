module

public import MobilityMatters.Assemble.Search.Assumptions.Goal

@[expose] public section

/-!
# The family `evacuation`: its measure

The measure the strategy of an evacuation variant claims: the competitive ratio at the speeds of
the instance on the line with distinct speeds [Bampas2019Speeds], the time at the start on the
boundary of a polygon [Czyzowicz2015Wireless], the evacuation time otherwise (the old engine's
`taskMeasure` at the family `evacuation`).  The goals are `Evacuation/Goal/<Value>.lean`.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The **measure** of an evacuation variant, given the domain and the speeds. -/
noncomputable def measure (D : Family.Domain.Meaning) (S : Model.Speeds.Meaning)
    (alg : SearchStrategy) (w : SearchInstance) : ℝ :=
  bif D.line then (bif S.distinct then alg.speedBound w.speeds else alg.T)
  else bif D.rays then alg.raysBound w.rays
  else bif D.boundaryStart then
      (bif D.shapeStart then alg.shapeBound w.domain w.start else alg.startBound w.start)
    else alg.T

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation
