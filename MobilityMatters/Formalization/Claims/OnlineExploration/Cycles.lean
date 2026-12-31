module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `cycles` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section cycles
-- Variant "Weighted cycles".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, node-ids = labelled, topology = ring. -/
def assumptions_cycles : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("topology", "ring")]

/-- **Survey result [Miyazaki2009Restricted]** (role "best"), on the variant "Weighted cycles", under the assumptions direction = undirected, dynamics = static, node-ids = labelled, topology = ring: - agents, memory -, time \\tfrac{1+\\sqrt3}{2}.  Theorem 2, algorithm Dist: at each step the agent crosses the boundary edge ahead if and only if its weight is at most $\\sqrt3$ times the known distance to the unvisited end of the other boundary edge, minus the cost so far less the distance back to $s$; otherwise it turns back. Its choices depend on the cost so far. Before it, Asahiro, Miyano, Miyazaki and Yoshimuta showed that the nearest-neighbour rule is $3/2$-competitive on cycles, against a lower bound of $5/4$ (SOFSEM 2007), as reported by [Miyazaki2009Restricted]. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((1 + Real.sqrt (3)) / 2).
def obligation_Miyazaki2009Restricted_cycles_0 (M : Model) (hassumptions : M.assumptions = assumptions_cycles) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + Real.sqrt (3)) / 2))

/-- **Survey result [Baligacs2026Randomization]** (role "other"), on the variant "Weighted cycles", under the assumptions direction = undirected, dynamics = static, node-ids = labelled, topology = ring: - agents, memory -, time \\tfrac{1+\\sqrt3}{2}.  Theorem 1, algorithm HeavyTest: with $b$ the weight of the boundary edge at the agent, $a$ its distance back to $s$ and $d$ the distance from $s$ to the unvisited end of the other boundary edge (so turning back costs $a + d$), cross the edge ahead if and only if $b \\le \\sqrt3\\,a + d$. It depends only on the current state, and its analysis is shorter. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((1 + Real.sqrt (3)) / 2).
def obligation_Baligacs2026Randomization_cycles_1 (M : Model) (hassumptions : M.assumptions = assumptions_cycles) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + Real.sqrt (3)) / 2))

/-- **Survey lower bound [Miyazaki2009Restricted]** on the measure `time`: at least \\tfrac{1+\\sqrt3}{2}.  Bottleneck: online graph revelation.   -/
-- The precondition: deterministic algorithms.
-- The precondition: Theorem 1: no $((1+\\sqrt3)/2 - \\varepsilon)$-competitive algorithm, for every constant $\\varepsilon > 0$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((1 + Real.sqrt (3)) / 2).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((1 + Real.sqrt (3)) / 2) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Miyazaki2009Restricted_cycles_0 (M : Model) (hassumptions : M.assumptions = assumptions_cycles) : Prop :=
  RNeeds M ((1 + Real.sqrt (3)) / 2)

/-- **Survey optimality**: the measure `time` of the variant "Weighted cycles" is tight.  Exactly $(1+\\sqrt3)/2$ for deterministic algorithms. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_cycles (M : Model) (hassumptions : M.assumptions = assumptions_cycles) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + Real.sqrt (3)) / 2)) ∧ RNeeds M ((1 + Real.sqrt (3)) / 2)

end cycles

end online_exploration

end Claims
