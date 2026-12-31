module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_many_no_direction` of the family `hybrid-maintenance`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/HybridMaintenance.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace hybrid_maintenance
-- The survey's problem `hybrid-maintenance`: Dynamic structure maintenance by hybrid programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_many_no_direction
-- Variant "Line, any number of agents, no common direction".

/-- The variant's assumptions, as the survey records them: agents = any, orientation = none, structure = line. -/
def assumptions_line_many_no_direction : Assumptions :=
  [("agents", "any"), ("orientation", "none"), ("structure", "line")]

-- **Survey lower bound [Nokhanji2023Dynamic]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  Theorem 1: \"There exists no deterministic algorithm that solves the Dynamic Line Maintenance problem for all r > 1, regardless of the initial position of the robots and of the location of the faulty tiles. This results holds even in FSYNC with f = 1.\" In a synchronous run the configuration stays symmetric, since the agents may not collide, but some agent must move onto the faulty tile to remove it, which breaks the symmetry. Agreement on the direction of the line (setting line-many) escapes it; so would distinct identifiers or a leader, which the authors call strong assumptions.
-- The precondition: deterministic, identical agents with no agreement on the direction of the line.
-- The precondition: a line with an odd number of tiles whose centre tile is faulty ($f = 1$), and two agents on the two end tiles, placed symmetrically.
-- The precondition: holds even with a fully synchronous scheduler.
-- The precondition: the claim is for an algorithm that must work for every $r > 1$ and every placement of the agents.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Line, any number of agents, no common direction" is impossible.  Theorem 1 of [Nokhanji2023Dynamic]; with one agent (setting line) or a common direction (setting line-many) the problem is solvable. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_line_many_no_direction (M : Model) (hassumptions : M.assumptions = assumptions_line_many_no_direction) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

end line_many_no_direction

end hybrid_maintenance

end Claims
