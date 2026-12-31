module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `proximity` of the family `black-hole-search-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearchAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search_amoebots
-- The survey's problem `black-hole-search-amoebots`: Black hole search by particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section proximity
-- Variant "Proximity".

/-- The variant's assumptions, as the survey records them: goal = proximity, lights = external, memory = oblivious, orientation = chirality, scheduler = weak. -/
def assumptions_proximity : Assumptions :=
  [("goal", "proximity"), ("lights", "external"), ("memory", "oblivious"), ("orientation", "chirality"), ("scheduler", "weak")]

/-- **Survey result [DiLuna2026Proximity]** (role "best"), on the variant "Proximity", under the assumptions goal = proximity, lights = external, memory = oblivious, orientation = chirality, scheduler = weak: - agents, 2 colours, memory -, time \\Theta(N).  Conditions the survey records for this result: chirality; 2-hop view; a convex area with room for three particles along each side; a connected initial configuration other than three mutual neighbours that see no boundary.  Introductory and current best (Theorem 5, algorithm OPBHS): at most $18N$ rounds; the two survivors end with a candidate set of at most five nodes. -/
-- Restated by review (coordinator, 27 Dec 2026): three particles, two colours and `O(N)` rounds, `N` the
-- number of nodes of the area ([DiLuna2026Proximity] Theorem 5, p. 21-22: at most `18N`).  The bounds are
-- asked on the admitted instances only.  The row asks for some algorithm; it is not a statement about
-- OPBHS as printed, which fails (`theorem5_printed_false`).  The survey writes `Θ(N)`: the lower half
-- `Ω(N)` is a row of its own, `obligation_lb_DiLuna2026Proximity_proximity_2`.
def obligation_DiLuna2026Proximity_proximity_0 (M : Model) (hassumptions : M.assumptions = assumptions_proximity) : Prop :=
  ∃ C : ℕ, ∃ a : M.Algo, M.agents a ≤ 3 ∧ M.colours a ≤ 2 ∧ (∃ w, M.admits a w) ∧
      ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧ M.time a w ≤ C * M.size w

-- **Survey lower bound [DiLuna2026Proximity]** on the measure `particles`: at least 3.  Bottleneck: exploration in a fixed formation.  
-- The precondition: Corollary 2: two particles with two colours fail.
-- The precondition: stated for two colours only; two particles with more colours are not treated for this goal.
-- The precondition: chirality.
-- The precondition: follows from the exploration argument in the proof of Theorem 4, a sketch.
-- The measure `particles` is not one of the model's measures, so no proposition
-- is stated for it; the survey's own bound is in the text above.

/-- **Survey lower bound [DiLuna2026Proximity]** on the measure `colours`: at least 2.  Bottleneck: exploration in a fixed formation.   -/
-- The precondition: Corollary 2: three particles with one colour fail.
-- The precondition: stated for three particles only.
-- The precondition: chirality.
-- The precondition: follows from the exploration argument in the proof of Theorem 4, a sketch.
-- [DiLuna2026Proximity] Corollary 2: three particles with one colour cannot solve PBHS.
-- Read uniformly: no one-colour algorithm solves every admitted instance
-- (`Survey/BlackHoleSearchAmoebots/Lower.lean`, `uniform_proximity_iff`).  An algorithm fitted to one
-- instance needs one colour only, so the per-instance shape `Needs` is false.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6801).
def obligation_lb_DiLuna2026Proximity_proximity_1 (M : Model) (hassumptions : M.assumptions = assumptions_proximity) : Prop :=
  QuestionOn M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey lower bound [DiLuna2026Proximity]** on the measure `time`: at least \\Omega(N).  Bottleneck: exploration of the area.  The paper states the bound in one sentence, for its own algorithm's setting. -/
-- The precondition: every node of the area must be visited before the black hole is surely met (proof of Theorem 5).
-- [DiLuna2026Proximity] Theorem 5, lower half (p. 22, one sentence): the time is `Ω(N)`, `N` the number
-- of nodes of the area.  Every algorithm that solves every admitted instance has admitted instances
-- with arbitrarily large `N` on which its time is at least a fixed fraction of `N` (or is unbounded).
-- The black hole is chosen by the adversary.  The upper half is `obligation_DiLuna2026Proximity_proximity_0`.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 7397).
def obligation_lb_DiLuna2026Proximity_proximity_2 (M : Model) (hassumptions : M.assumptions = assumptions_proximity) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

-- **Survey optimality**: the measure `colours` of the variant "Proximity" is tight.  Two, with three particles: three particles with one colour fail (Corollary 2). More particles with one colour are not treated.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `particles` of the variant "Proximity" is tight.  Three, with two colours: two particles with two colours fail (Corollary 2). Two particles with more colours are not treated.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Survey optimality**: the measure `time` of the variant "Proximity" is tight.  $\\Theta(N)$: at most $18N$ rounds, and every node must be visited.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Proximity black hole search in areas that are not convex [DiLuna2026Proximity].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

/-- **Open question of the survey**: Can two particles with three or more colours, or four or more particles with one colour, solve the proximity task? Corollary 2 of [DiLuna2026Proximity] excludes only two particles with two colours and three particles with one colour; the question is the atlas's, not the paper's. -/
def open_proximity_black_hole_search_amoebots_1 (M : Model) (hassumptions : M.assumptions = assumptions_proximity) : Prop :=
  Question M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

end proximity

end black_hole_search_amoebots

end Claims
