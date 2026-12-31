module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `k_epf` of the family `partitioning-plane`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PartitioningPlane.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace partitioning_plane
-- The survey's problem `partitioning-plane`: Partitioning
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section k_epf
-- Variant "Exactly $n/k$ robots at each fixed point".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited. -/
def assumptions_k_epf : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Bhagat2021kCircle]** (role "best"), on the variant "Exactly $n/k$ robots at each fixed point", under the assumptions body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best. Also $k$-circle formation: disjoint circles of $n/k$ robots each, centred at the fixed points. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: for each group size `g = n / |F|`, which the algorithm of the paper reads (its `k`: a circle is saturated when it "contains exactly k robots", p. 5; Property 1, p. 23), the starts outside the unsolvability criterion, `fun g w => ¬ IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g`, `g > 0` ([Bhagat2021kCircle] Theorem 4 p. 23: "C(0) does not satisfy the unsolvability criterion stated in Theorem 1"; Theorem 1 p. 6: C(0) in I5 and an odd group size; I5, p. 6: the y-axis is a line of symmetry of the fixed points and of the robots, no robot is on it, some fixed point is on it).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Bhagat2021kCircle_k_epf_0 (M : Model) (hassumptions : M.assumptions = assumptions_k_epf) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, ClaimOn M (instances i) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Exactly $n/k$ robots at each fixed point" is tight.  No colours. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: for each group size `g = n / |F|`, which the algorithm of the paper reads (its `k`: a circle is saturated when it "contains exactly k robots", p. 5; Property 1, p. 23), the starts outside the unsolvability criterion, `fun g w => ¬ IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g`, `g > 0` ([Bhagat2021kCircle] Theorem 4 p. 23: "C(0) does not satisfy the unsolvability criterion stated in Theorem 1"; Theorem 1 p. 6: C(0) in I5 and an odd group size; I5, p. 6: the y-axis is a line of symmetry of the fixed points and of the robots, no robot is on it, some fixed point is on it).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_colours_k_epf (M : Model) (hassumptions : M.assumptions = assumptions_k_epf) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, ClaimOn M (instances i) Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Exactly $n/k$ robots at each fixed point" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Partitioning into $k$ groups of size $n/k$ at points chosen by the robots (no fixed points given).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end k_epf

end partitioning_plane

end Claims
