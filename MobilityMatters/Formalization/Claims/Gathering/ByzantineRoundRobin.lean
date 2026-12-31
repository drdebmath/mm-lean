module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_round_robin` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section byzantine_round_robin
-- Variant "Byzantine faults, round-robin, rigid moves, strong multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = byzantine, frames = none, memory = oblivious, movement = rigid, multiplicity = strong, opacity = transparent, scheduler = round-robin, visibility = unlimited. -/
def assumptions_byzantine_round_robin : Assumptions :=
  [("body", "point"), ("faults", "byzantine"), ("frames", "none"), ("memory", "oblivious"), ("movement", "rigid"), ("multiplicity", "strong"), ("opacity", "transparent"), ("scheduler", "round-robin"), ("visibility", "unlimited")]

/-- **Survey result [Frei2026Byzantine]** (role "best"), on the variant "Byzantine faults, round-robin, rigid moves, strong multiplicity detection", under the assumptions body = point, faults = byzantine, frames = none, memory = oblivious, movement = rigid, multiplicity = strong, opacity = transparent, scheduler = round-robin, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $f \\le \\lfloor\\sqrt{n}/2\\rfloor$, i.e. $n \\ge 4f^2$; $f$ is not known to the robots; any initial configuration, multiplicities allowed; coordinate systems may change between activations by rotation, reflection and uniform scaling.  Introductory and current best (Theorem 1, algorithm ToMax: move to a point of maximum multiplicity; on a tie, to such a point other than the own position; stay only on the unique one). Corollary 1: the resilience is $\\Omega(\\sqrt{n})$. ToMax itself fails for $f = \\lceil (n+2)/3\\rceil$ (Theorem 3). For $f = 1$ the same strategy gathers for every $n \\ge 3$ (an argument in Section 1.1 of [Frei2026Byzantine], extending the case $n = 3$ noted in the DISC 2006 version of [Defago2006Fault]). -/
def obligation_Frei2026Byzantine_byzantine_round_robin_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_round_robin) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Frei2026Byzantine]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable Byzantine agents.  
-- The precondition: $f = \\lceil n/2 \\rceil$ Byzantine robots, every $n \\ge 2$: no deterministic algorithm solves both the fault-free and the $f$-fault problem (Theorem 2), so the resilience is at most $\\lfloor (n-1)/2 \\rfloor$.
-- The precondition: the instance: a fault-free start with $n - f$ robots on one point and $f$ on another, from which some robot must move; the Byzantine robots wait until the correct robots meet, then rebuild that snapshot next to them.
-- The precondition: holds with identity coordinate systems (so also with a common compass), rigid moves and strong multiplicity detection.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "Byzantine faults, round-robin, rigid moves, strong multiplicity detection" is tight.  No colours. -/
def obligation_optimal_colours_byzantine_round_robin (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_round_robin) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Byzantine faults, round-robin, rigid moves, strong multiplicity detection" is gap.  Only solvability is known. The tolerated number of Byzantine robots lies between $\\lfloor\\sqrt{n}/2\\rfloor$ (Theorem 1) and $\\lfloor (n-1)/2\\rfloor$ (Theorem 2) [Frei2026Byzantine]: a factor $\\sqrt{n}$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Under a round-robin scheduler with rigid moves and strong multiplicity detection, does some deterministic algorithm gather oblivious robots despite $f = \\Theta(n)$ Byzantine robots, as $n \\ge 3f+1$ allows in FSYNC [Agmon2006Fault]? Known: the resilience lies between $\\lfloor\\sqrt{n}/2\\rfloor$ and $\\lfloor (n-1)/2\\rfloor$ [Frei2026Byzantine].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end byzantine_round_robin

end gathering

end Claims
