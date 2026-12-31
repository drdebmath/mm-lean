module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `graph_black_hole` of the family `gray-hole-exploration`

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

section graph_black_hole
-- Variant "Arbitrary graphs, classical black hole, face-to-face".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = black-hole, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = arbitrary. -/
def assumptions_graph_black_hole : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "black-hole"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "arbitrary")]

/-- **Survey result [Bhattacharya2025Perpetual]** (role "best"), on the variant "Arbitrary graphs, classical black hole, face-to-face", under the assumptions direction = undirected, dynamics = static, faults = none, hole = black-hole, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = arbitrary: \\Delta+2 agents, memory -, time -.  Conditions the survey records for this result: $n$ unknown.  Introductory and current best, sketched in Remark 67, not proved as a theorem: one agent stays at the home as a marker, an explorer enters every new node first while the others wait (a cautious walk), and a lost explorer marks its port as leading to the black hole; at most $\\Delta$ agents are lost. -/
-- The agent bound is in the maximum degree `Δ`, so the claim is stated **per
-- degree class** (`degree_class` of `scripts/formalize.py`): for every `d`, an
-- algorithm of at most `(d + 2)` agents meets the goal in every admitted instance
-- of maximum degree at most `d`.
-- The class is asked for only when it has an instance, and the algorithm must
-- admit an instance of it (the inhabitation guard of `Framework.Claim`).
-- Read on every instance, `agents ≤ Δ(w) + c` would cap the team at the least
-- degree of the family plus `c`, which is not the survey's claim
-- (`Survey/BlackHoleSearch/GeneratedShape.lean`).
def obligation_Bhattacharya2025Perpetual_graph_black_hole_0 (M : Model) (hassumptions : M.assumptions = assumptions_graph_black_hole) : Prop :=
  ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 2) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w

/-- **Survey lower bound [Bhattacharya2025Perpetual]** on the measure `agents`: at least \\Delta+1.  Bottleneck: agents lost in the black hole.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- Theorem 66 (p. 57).
def obligation_lb_Bhattacharya2025Perpetual_graph_black_hole_0 (M : Model) (hassumptions : M.assumptions = assumptions_graph_black_hole) : Prop :=
  ∀ d : ℕ, 4 ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Arbitrary graphs, classical black hole, face-to-face" is tight.  $\\Delta+1$ against $\\Delta+2$: one agent apart; the upper bound is only sketched.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Arbitrary graphs, classical black hole, face-to-face" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Are $\\Delta+1$ agents enough for perpetual exploration with a classical black hole, face-to-face, without knowledge of the graph?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end graph_black_hole

end gray_hole_exploration

end Claims
