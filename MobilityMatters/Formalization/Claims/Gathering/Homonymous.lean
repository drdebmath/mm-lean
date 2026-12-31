module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `homonymous` of the family `gathering`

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

section homonymous
-- Variant "Homonymous robots, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, ids = homonymous, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_homonymous : Assumptions :=
  [("body", "point"), ("faults", "none"), ("ids", "homonymous"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

-- **Survey result [Asahiro2025MAS]** (role "best"), on the variant "Homonymous robots, SSYNC", under the assumptions body = point, faults = none, ids = homonymous, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: 2 identifiers.  The minimum algorithm size of gathering is 2; gathering the non-faulty robots under crashes needs 3.
-- Not stated (hub task 258, ruling of 22 Nov 2026, (7)): the plane engine never reads `ids`
-- (`HomonymousScope.engine_ignores_ids`), so `model_homonymous` is the anonymous model, in which
-- no algorithm gathers (obligation_lb_Asahiro2025MAS_homonymous_0, PROVED, Proofs.lean l.557);
-- the generated `ClaimT` row was refuted there for a shape reason.  [Asahiro2025MAS] abstract
-- p.1: "the MAS for the gathering problem is 2"; p.2: an algorithm is a set of target functions
-- assigned by a surjection A : R → Φ and must work "no matter which assignment A that R takes".
-- Restate after the assembler fix: ℓ = 2 programs, an adversarial surjective assignment, and the
-- multiset view of §1 p.1 (strong multiplicity).

/-- **Survey lower bound [Asahiro2025MAS]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: with one identifier (anonymous robots).
-- The precondition: with one crash fault, for any number of identifiers.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Asahiro2025MAS_homonymous_0 (M : Model) (hassumptions : M.assumptions = assumptions_homonymous) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Homonymous robots, SSYNC" is tight.  No colours.
-- Not stated (hub task 258, ruling of 22 Nov 2026, (7)): ColourComplexityIsT M 0 contains the
-- upper bound of obligation_Asahiro2025MAS_homonymous_0 (NOT STATED: the engine never reads `ids`,
-- `HomonymousScope.engine_ignores_ids`), which is false in the anonymous model
-- (obligation_lb_Asahiro2025MAS_homonymous_0, PROVED).  0 colours is the oblivious assumption of
-- [Asahiro2025MAS].  Restate with the result row after the assembler fix.

-- **Survey optimality**: the measure `time` of the variant "Homonymous robots, SSYNC" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the minimum number of identifiers for Byzantine-tolerant gathering? [Asahiro2025MAS]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end homonymous

end gathering

end Claims
