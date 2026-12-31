module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stop` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stop
-- Variant "Exploration with stop, nothing known".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, termination = stop. -/
def assumptions_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("termination", "stop")]

/-- **Survey lower bound [Dieudonne2012Tokens]** on the measure `time`: at least \\text{impossible}.  Bottleneck: no way to recognise the start.   -/
-- The precondition: deterministic agent, no upper bound on $n$, no marking of nodes.
-- The precondition: unbounded memory does not help.
-- The precondition: even cycles cannot be explored with stop without a way to mark a node [Fraigniaud2006Reduced].
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Dieudonne2012Tokens_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_stop) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Dieudonne2012Tokens]** on the measure `memory`: at least \\text{impossible}.  Bottleneck: no way to recognise the start.   -/
-- The precondition: same conditions as for time.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Dieudonne2012Tokens_stop_1 (M : Model) (hassumptions : M.assumptions = assumptions_stop) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `memory` of the variant "Exploration with stop, nothing known" is impossible.  Impossible for any memory size. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_memory_stop (M : Model) (hassumptions : M.assumptions = assumptions_stop) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Exploration with stop, nothing known" is impossible.  Feasible with one unmovable token at the start node [Dieudonne2012Tokens]. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_stop (M : Model) (hassumptions : M.assumptions = assumptions_stop) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

end stop

end exploration

end Claims
