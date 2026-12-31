module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_whiteboards_unknown` of the family `gray-hole-exploration`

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

section ring_whiteboards_unknown
-- Variant "Ring, append-only whiteboards, erasing gray hole, $n$ unknown".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = gray-erasing, initial = rooted, knowledge = unknown, marking = whiteboards, timing = sync, topology = ring. -/
def assumptions_ring_whiteboards_unknown : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, append-only whiteboards, erasing gray hole, $n$ unknown", under the assumptions direction = undirected, dynamics = static, faults = none, hole = gray-erasing, initial = rooted, knowledge = unknown, marking = whiteboards, timing = sync, topology = ring: 5 agents, memory -, time -.  Conditions the survey records for this result: append-only unbounded whiteboards; agents cannot sense each other; unbounded memory.  Corollary 1 with $f = 0$ (preprint): the known-size algorithm is run once in each direction; an agent coming from the other side learns $n$ from one of its own records. -/
def obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_whiteboards_unknown) : Prop :=
  Claim M (Bound.atMost (fun _ => 5)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 4.  Bottleneck: indistinguishable ring sizes.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- It holds even with a known lower bound n₀ on the size (Theorem 2 with f = 0).
def obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_whiteboards_unknown) : Prop :=
  ∀ n₀ : ℕ, QuestionOn M (fun w => n₀ ≤ M.size w) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Ring, append-only whiteboards, erasing gray hole, $n$ unknown" is tight.  Four or five agents (preprint).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, append-only whiteboards, erasing gray hole, $n$ unknown" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Do four agents suffice when $n$ is unknown, with whiteboards and no Byzantine agents? -/
def open_ring_whiteboards_unknown_gray_hole_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_whiteboards_unknown) : Prop :=
  Question M (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

end ring_whiteboards_unknown

end gray_hole_exploration

end Claims
