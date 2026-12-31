module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Search.DomainsExtra

@[expose] public section

/-!
# The domain axis of the families of `search-in-geometric-domains`

A problem axis of the families `evacuation`, `linear-search` and `patrolling` (and of
`moving-target-search`, whose engine is separate); a value has the same meaning in every family
that records it, so its file is shared (the survey pages of each family are listed in the value
file and in `scripts/search_assumption_files.json`).  The **meaning** of a domain: where the hidden
point, the domain and the start of an instance are, what an exit of the domain is, the speed
vectors of distinct speeds it admits (given whether the goal is that every robot evacuates), and
four properties the measures and the movement read: the domain is the line, the star of rays, a
polygon whose robots start on its boundary, a closed fence.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of a domain. -/
structure Meaning where
  /-- the domain condition of an instance -/
  ok : SearchInstance → Prop
  /-- an exit of the domain -/
  exitOn : SearchInstance → EuclideanSpace ℝ (Fin 2) → Prop
  /-- the speed vectors of distinct speeds the domain admits, given whether the goal is that every
      robot evacuates -/
  speedRange : Bool → (ℕ → ℝ) → Prop
  /-- the domain is the line (the measure is a competitive ratio of the distance) -/
  line : Bool := false
  /-- the domain is the star of rays (the bound is a function of the number of rays) -/
  rays : Bool := false
  /-- the robots start on the boundary of a polygon (the time is a function of the start) -/
  boundaryStart : Bool := false
  /-- with `boundaryStart`: the polygon is not fixed, so the time is a function of the domain and
      the start (hub task 389) -/
  shapeStart : Bool := false
  /-- the domain is a closed fence (a one-way robot keeps its direction) -/
  closedFence : Bool := false

/-- **The robots start in the domain** (every value of the axis has it, `Domain/Inclusions.lean`). -/
def Meaning.StartIn (D : Meaning) : Prop := ∀ w : SearchInstance, D.ok w → w.start ∈ w.domain

/-- **The unit speeds are in the range** (every value has it). -/
def Meaning.UnitInRange (D : Meaning) : Prop := ∀ b, D.speedRange b (fun _ => 1)

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain
