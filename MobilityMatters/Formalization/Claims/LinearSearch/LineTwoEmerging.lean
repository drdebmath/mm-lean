module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_emerging` of the family `linear-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LinearSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace linear_search
-- The survey's problem `linear-search`: Linear search (cow path)
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_two_emerging
-- Variant "Two wireless robots on a line, target emerging at an unknown time".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, emergence = emerges, faults = none, goal = evacuation, robots = two, speeds = equal. -/
def assumptions_line_two_emerging : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("emergence", "emerges"), ("faults", "none"), ("goal", "evacuation"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2026Emerging]** (role "best"), on the variant "Two wireless robots on a line, target emerging at an unknown time", under the assumptions communication = wireless, domain = line, emergence = emerges, faults = none, goal = evacuation, robots = two, speeds = equal: - agents, memory -, time 3+\\sqrt6 \\approx 5.449.  Introductory and current best (Theorem 3, Lemma 4 with $b = 3+\\sqrt6$): each robot keeps to its own half-line and makes trips from the origin to distance $b^i$ and back, $i \\in \\mathbb{Z}$, both robots in step; fully-informed ratio at most $\\max\\{3 + 2b/(b-1), b\\}$, so $3+\\sqrt6$ under both ratios. Theorem 4: every origin-separated algorithm (each robot on its own half-line, returning to the origin after every trip, with strictly growing trips) has both ratios at least $3+\\sqrt6$; this bound holds only for that class. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (3 + Real.sqrt (6)).
def obligation_Georgiou2026Emerging_line_two_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_emerging) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3 + Real.sqrt (6)))

/-- **Survey lower bound [Georgiou2026Emerging]** on the measure `time`: at least 219/50 = 4.38.  Bottleneck: unknown emergence time.   -/
-- The precondition: Theorem 5.
-- The precondition: any deterministic algorithm.
-- The precondition: computer-assisted: finitely many target positions, linear constraints for every order in which they are visited, infeasibility certified by exact rational Farkas certificates checked by an independent verifier.
-- The precondition: fully-informed ratio; $87/20 = 4.35$ for the emergence-aware ratio.
-- [Georgiou2026Emerging] Theorem 5 (arXiv v1): EELS^fi_2 >= 219/50 = 4.38, for every
-- deterministic algorithm of two wireless robots (computer-assisted: finitely many target
-- positions, exact rational Farkas certificates; not checked here).  The fully-informed
-- ratio, the measure the survey shows; 87/20 for the emergence-aware ratio is not stated.
-- Stated as the family's supremum shape `RNeeds`.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, survey batch of 18 Nov 2026).
def obligation_lb_Georgiou2026Emerging_line_two_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_emerging) : Prop :=
  RNeeds M ((219 : ℝ) / 50)

-- **Survey optimality**: the measure `time` of the variant "Two wireless robots on a line, target emerging at an unknown time" is gap.  Constant gap: $3+\\sqrt6 \\approx 5.449$ against $4.38$ (fully-informed) and $4.35$ (emergence-aware); $3+\\sqrt6$ is optimal among origin-separated algorithms.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $3+\\sqrt6$ optimal for two robots among all algorithms, under either ratio? Georgiou, Jones and Krupsky conjecture that it is [Georgiou2026Emerging].
-- Not stated (survey batch of 18 Nov 2026).  Optimality of 3+sqrt6 among all algorithms is the
-- conjunction of the result row and a lower bound 3+sqrt6 for every algorithm, which
-- [Georgiou2026Emerging] conjectures (Theorem 4 proves it for origin-separated algorithms only).
-- It would be `RNeeds M (3 + Real.sqrt 6)`.

-- **Open question of the survey**: Are the optimal fully-informed and emergence-aware ratios ever different, for any number of robots [Georgiou2026Emerging]?
-- Not stated (survey batch of 18 Nov 2026).  The question compares two measures, the
-- fully-informed ratio (time / max{d, tau}) and the emergence-aware ratio (time / (tau + d)), for
-- every number of robots; a model has one real measure `cost`, the fully-informed one.

-- **Open question of the survey**: How does the emergence time change the ratio 9 of robots that communicate only when they meet (face-to-face) [Georgiou2026Emerging]?
-- Not stated (survey batch of 18 Nov 2026).  The question is about face-to-face robots, outside
-- this wireless variant, and asks how a ratio changes, which is not a proposition.

end line_two_emerging

end linear_search

end Claims
