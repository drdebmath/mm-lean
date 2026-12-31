module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_transparent` of the family `leader-election-plane`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionPlane.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_plane
-- The survey's problem `leader-election-plane`: Leader election in the plane
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fat_transparent
-- Variant "Transparent fat robots, no chirality".

/-- The variant's assumptions, as the survey records them: body = fat, opacity = transparent, visibility = unlimited. -/
def assumptions_fat_transparent : Assumptions :=
  [("body", "fat"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [GanChaudhuri2015Leader]** (role "best"), on the variant "Transparent fat robots, no chirality", under the assumptions body = fat, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best (Theorems 1–6, algorithm MakeAsym).
-- Not stated (hub task 277, ruling of 19 Nov 2026, R5): [GanChaudhuri2015Leader] does not elect
-- on every configuration.  Thm 6 (p.27) characterises orderability ("P is orderable if and only
-- if P is in O_A", the asymmetric configurations, Def 7 p.9); sect. 5 elects on O_A and on some
-- symmetric configurations (Elect Leader Sym, Obs 14 pp.30-31; Obs 15 with MakeAsym, p.35), and
-- the election moves robots (MakeAsym moves a robot by epsilon).  The generic `Claim` over every
-- admitted instance overstates the source.  The variant has no model (E1).  Safe future
-- restatement: one-sided, solvable on O_A (not "exactly on asymmetric configurations").

-- **Survey lower bound [GanChaudhuri2015Leader]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- The precondition: symmetric configurations (Theorem 6).
-- The precondition: deterministic.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey optimality**: the measure `colours` of the variant "Transparent fat robots, no chirality" is tight.  No colours.
-- Not stated (hub task 277, ruling of 19 Nov 2026, R7): 0 colours is the OBLOT assumption of the
-- family (`Survey.LeaderElectionPlane.colours_oblivious`), not an optimality result; the upper half
-- of ColourComplexityIs M 0 needs an algorithm that elects on every admitted instance, which
-- [GanChaudhuri2015Leader] does not prove (Thm 6 p.27 characterises orderability by O_A).  The
-- variant has no model (E1).

-- **Survey optimality**: the measure `time` of the variant "Transparent fat robots, no chirality" is unknown.  Solvable exactly on asymmetric configurations.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_transparent

end leader_election_plane

end Claims
