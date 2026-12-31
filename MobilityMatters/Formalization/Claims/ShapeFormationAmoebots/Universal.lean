module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `universal` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ShapeFormationAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace shape_formation_amoebots
-- The survey's problem `shape-formation-amoebots`: Shape formation in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section universal
-- Variant "Universal shapes, sequential, randomized".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, orientation = chirality, scheduler = sequential, shape = simply-connected. -/
def assumptions_universal : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("orientation", "chirality"), ("scheduler", "sequential"), ("shape", "simply-connected")]

-- **Survey result [Derakhshandeh2016Universal]** (role "best"), on the variant "Universal shapes, sequential, randomized", under the assumptions algorithm = randomized, memory = constant, orientation = chirality, scheduler = sequential, shape = simply-connected: - agents, memory -, time O(\\sqrt n).  Conditions the survey records for this result: well-initialised configuration.  Introductory and current best.
-- Not stated (reviewed result, hub task 317, contract approved with conditions by the coordinator
-- ruling of 25 Nov 2026): the generated claim is false over the model, and the engine cannot express
-- the source's algorithm.  [Derakhshandeh2016Universal] Thm 2 (p.298): "solves the shape formation
-- problem in O(sqrt n) rounds", from contracted particles arranged in a triangle with a unique
-- leader at a vertex that stores the shape S in its memory (p.291), for a constant-size connected
-- set of faces S formed up to translation, rotation by a multiple of 60 degrees and isotropic
-- scaling (pp.290-291).  The particles talk through "a constant-size shared local memory that can be
-- read and written to by any neighboring particle" (p.290); the matter engine passes no message
-- (E1).  TB1 (target blindness, audit 317): `MatterProgram` has no target field and admitted runs
-- depend only on the start (Assemble/Matter/Amoebot/Base.lean:126-178, Amoebot.lean:153-157), so
-- two admitted instances with one start and non-translate targets share their runs; the ClaimT is
-- false (scratch `T317.target_blind`, `T317.claimT_false`, ownscratch/lane2/t317/Sanity.lean).  The
-- start (no leader, expanded and non-triangle starts admitted), the goal (translate of an n-node
-- node set, not a scaled rotated face shape) and the O-constant (uniform over targets) also differ
-- (U2, U3, U6).  Restate per base shape S after the per-variant goal (follow-up of hub task 317:
-- `∃ n₀, ClaimTOn M (P_S ∧ n ≥ n₀)`), CONDITIONAL on messages in the engine (hub task 144).

-- **Survey lower bound [Derakhshandeh2016Universal]** on the measure `time`: at least \\Omega(\\sqrt n).  Bottleneck: distance.  
-- Not stated (reviewed lower bound, hub task 317, coordinator ruling of 25 Nov 2026): true over the
-- model only vacuously (TB1).  [Derakhshandeh2016Universal] Thm 3 (p.298): "Let S be any shape
-- except for a triangle", some particle must move a distance Omega(sqrt n) and moves at most 1 per
-- round in the worst case; abstract (p.289): "for any shape deviating from the initial
-- configuration".  The generated `NeedsOmegaTimeT` asks for a solver of every admitted instance,
-- and no program meets that premise, the program never reading the target (TB1; scratch
-- `T317.needsOmega_vacuous`), so booking it would be an empty PROVED.  The precondition "when the
-- shape differs from the initial configuration" is not encoded.  Restate per base shape S that is
-- not a triangle, on contracted-triangle starts, after the per-variant goal (follow-up of hub task
-- 317: `∀ n₀, NeedsOmegaTimeT M (sqrt size) (P_S ∧ n ≥ n₀)`; a slow adversary, since a pulled
-- particle moves without being activated, Matter/LCM.lean).

-- **Survey optimality**: the measure `moves` of the variant "Universal shapes, sequential, randomized" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Universal shapes, sequential, randomized" is tight.  $\\Theta(\\sqrt n)$.
-- Not stated (reviewed optimality, hub task 317, coordinator ruling of 25 Nov 2026): the Theta(sqrt
-- n) of [Derakhshandeh2016Universal] (Thms 2 and 3, p.298; "our runtime bound is best possible",
-- p.291) combines the upper bound, false over the model (TB1, E1), with the lower bound, vacuous
-- over it (TB1).  The survey's judgment has no separate source.  Restate with both halves after the
-- per-variant goal (follow-up of hub task 317).

end universal

end shape_formation_amoebots

end Claims
