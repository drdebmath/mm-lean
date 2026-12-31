module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_f2f_unknown` of the family `gray-hole-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GrayHoleExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gray_hole_exploration
-- The survey's problem `gray-hole-exploration`: Perpetual exploration with a gray hole
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_f2f_unknown
-- Variant "Ring, face-to-face, co-located agents, $n$ unknown".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, timing = sync, topology = ring. -/
def assumptions_ring_f2f_unknown : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, face-to-face, co-located agents, $n$ unknown", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, timing = sync, topology = ring: 5 agents, memory -, time -.  Conditions the survey records for this result: unbounded memory; works on unoriented rings too.  Introductory and current best (Theorem 7, Corollary 4; preprint): three agents form a tight chain whose every forward departure is watched by a partner; a survivor that has passed the gray hole walks on to the home and learns $n$, otherwise it returns to the home, where two agents wait to repeat the chain from the other side. -/
def obligation_Bhattacharya2026GrayHole_ring_f2f_unknown_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f_unknown) : Prop :=
  Claim M (Bound.atMost (fun _ => 5)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 5.  Bottleneck: indistinguishable ring sizes.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- It holds even with a known lower bound n₀ on the size (Theorem 6).
def obligation_lb_Bhattacharya2026GrayHole_ring_f2f_unknown_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f_unknown) : Prop :=
  ∀ n₀ : ℕ, QuestionOn M (fun w => n₀ ≤ M.size w) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Ring, face-to-face, co-located agents, $n$ unknown" is tight.  Five agents (preprint). -/
def obligation_optimal_agents_ring_f2f_unknown (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f_unknown) : Prop :=
  AgentComplexityIs M 5

-- **Survey optimality**: the measure `memory` of the variant "Ring, face-to-face, co-located agents, $n$ unknown" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ring_f2f_unknown

end gray_hole_exploration

end Claims
