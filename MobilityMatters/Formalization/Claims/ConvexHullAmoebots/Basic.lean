module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `basic` of the family `convex-hull-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ConvexHullAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace convex_hull_amoebots
-- The survey's problem `convex-hull-amoebots`: Convex hull formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section basic
-- Variant "No orientation".

/-- The variant's assumptions, as the survey records them: memory = constant, scheduler = strong. -/
def assumptions_basic : Assumptions :=
  [("memory", "constant"), ("scheduler", "strong")]

-- **Survey result [Daymude2020Hull]** (role "best"), on the variant "No orientation", under the assumptions memory = constant, scheduler = strong: - agents, memory -, time O(B).  Introductory and current best; uses distributed binary counters.
-- Not stated (reviewed result, hub task 190): the engine cannot state the source's claim.
-- [Daymude2020Hull] Thm 33 (p.30, O(B) asynchronous rounds; correctness Thm 25, p.27) needs
-- a visible, impenetrable object (p.4: particles "differentiate between object nodes and
-- nodes occupied by other particles"), a memory "it and its neighbors can directly read from
-- and write to" (p.3; the binary counters hold one bit per particle, sect. 3-4) and a unique
-- leader particle initially adjacent to O with |P| > log2 |H(O)| (p.5).  The Matter engine has
-- none: the object is read only by goals and a particle may expand onto it (engine finding
-- E7), no neighbour read/write (E1), one initial state for every particle and no leader (C2).
-- The deterministic reading `ClaimT model_basic .finite .finite .finite .finite` is false over
-- the generated model by E7: one particle cannot tell O = {(5,5)} from O = {(-5,-5)}, whose
-- hulls differ (scratch proof `T190.row_false`, checked in the coordinator ruling of 20 Nov 2026;
-- the scratch file is not kept in the library).  Restate after
-- engine task 144 with the goal `Survey.ConvexHullAmoebots.CoversHullContracted`, the
-- contracted-start, leader and object input, and time Bound.bigO |B(O)| on MatterEpochs.

-- **Survey optimality**: the measure `moves` of the variant "No orientation" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "No orientation" is unknown.  No lower bound found.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end basic

end convex_hull_amoebots

end Claims
