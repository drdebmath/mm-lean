module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_sequential` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_sequential
-- Variant "Rings, sequential scheduler, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = ring, scheduler = sequential. -/
def assumptions_ring_sequential : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "ring"), ("scheduler", "sequential")]

/-- **Survey lower bound [Navarra2025Oblivious]** on the measure `time`: at least \\text{impossible}.  Bottleneck: adversarial activation.   -/
-- The precondition: $k \\ge 3$ (Theorem III.1).
-- The precondition: just before gathering, all robots are on two adjacent nodes and one of them is a tower; every robot must move to the other node (Lemma III.1), and the adversary alternates between the two nodes.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition reads the team of the instance.
def obligation_lb_Navarra2025Oblivious_ring_sequential_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_sequential) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, (3 ≤ M.teamAt alg w) → ¬ M.Solves alg w

/-- **Survey optimality**: the measure `time` of the variant "Rings, sequential scheduler, no multiplicity detection" is impossible.  For every $k \\ge 3$. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The precondition reads the team of the instance.
def obligation_optimal_time_ring_sequential (M : Model) (hassumptions : M.assumptions = assumptions_ring_sequential) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, (3 ≤ M.teamAt alg w) → ¬ M.Solves alg w

end ring_sequential

end gathering_oblivious_graphs

end Claims
