module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_f2f` of the family `gray-hole-exploration`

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

section ring_f2f
-- Variant "Ring, face-to-face, co-located agents, known $n$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring. -/
def assumptions_ring_f2f : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Goswami2025Perpetual]** (role "introductory"), on the variant "Ring, face-to-face, co-located agents, known $n$", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring: 5 agents, memory O(\\log n), time -.  Conditions the survey records for this result: oriented ring; $n$ known.  Theorem 9: two extra agents play the two pebbles of PerpExplore-Coloc-Pbl. -/
-- The size n is known, so an algorithm is written for one n and admits only rings of that size:
-- the row asks for an algorithm **for every n ≥ 3** (one algorithm for n = 3 alone would meet a
-- plain claim).
-- The memory is one O-constant for all instances.  `1 ≤ bits` keeps out the protocols without a
-- state bound, whose `bits` is 0 by convention (`Assemble.GrayHole.bitsOf`).
def obligation_Goswami2025Perpetual_ring_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∃ alg : M.Algo, M.agents alg ≤ 5 ∧ (∃ w : M.World, M.admits alg w ∧ M.size w = n) ∧ ∀ w : M.World, M.admits alg w → M.size w = n → M.Solves alg w ∧ 1 ≤ M.bits alg w ∧ M.bits alg w ≤ C * Nat.log2 (M.size w) + C

/-- **Survey result [Bhattacharya2025Perpetual]** (role "other"), on the variant "Ring, face-to-face, co-located agents, known $n$", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring: 4 agents, memory -, time -.  Conditions the survey records for this result: $n$ known.  Remark 9: the four-agent path algorithm moves around the ring; a survivor that knows the gray hole and $n$ then explores the safe nodes. The paper asks whether three agents suffice. -/
-- The size n is known, so an algorithm is written for one n and admits only rings of that size:
-- the row asks for an algorithm **for every n ≥ 3** (one algorithm for n = 3 alone would meet a
-- plain claim).
-- Remark 9 (p. 10) of the source, not a theorem.
def obligation_Bhattacharya2025Perpetual_ring_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ClaimOn M (fun w => M.size w = n) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, face-to-face, co-located agents, known $n$", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring: 3 agents, memory -, time -.  Conditions the survey records for this result: $n$ known; $n \\ge 4$; unbounded memory; works on unoriented rings too.  Theorem 5 (preprint): before a missed meeting every step of the schedule lasts $n$ rounds, so the agent that notices a missing partner has time to walk around the ring, avoiding the suspected nodes, and warn the third agent before it moves. -/
-- The size n is known, so an algorithm is written for one n and admits only rings of that size:
-- the row asks for an algorithm **for every n ≥ 3** (one algorithm for n = 3 alone would meet a
-- plain claim).
-- Theorem 5 of the source is for n ≥ 4; two agents suffice for n = 3 (Proposition 2).
def obligation_Bhattacharya2026GrayHole_ring_f2f_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ClaimOn M (fun w => M.size w = n) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Goswami2025Perpetual]** on the measure `agents`: at least 3.  Bottleneck: indistinguishable gray hole positions.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
def obligation_lb_Goswami2025Perpetual_ring_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f) : Prop :=
  QuestionOn M (fun w => 4 ≤ M.size w) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 3.  Bottleneck: indistinguishable gray hole positions.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
def obligation_lb_Bhattacharya2026GrayHole_ring_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_f2f) : Prop :=
  QuestionOn M (fun w => 4 ≤ M.size w) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Ring, face-to-face, co-located agents, known $n$" is tight.  Three agents for $n \\ge 4$ (the upper bound is a preprint); two agents for $n = 3$ (Proposition 2 of [Bhattacharya2026GrayHole] with $f = 0$).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, face-to-face, co-located agents, known $n$" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: With face-to-face communication and agents that start scattered, no bound is known; Goswami et al. leave it open [Goswami2025Perpetual].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_f2f

end gray_hole_exploration

end Claims
