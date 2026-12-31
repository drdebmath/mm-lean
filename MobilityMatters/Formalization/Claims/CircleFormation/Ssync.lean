module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync` of the family `circle-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CircleFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace circle_formation
-- The survey's problem `circle-formation`: Circle formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ssync
-- Variant "Circle formation, SSYNC".
-- Model: hand-written, `model_ssync` of `Survey/CircleFormation/SsyncModel.lean` (hub task 6903),
-- bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.  Goal: `GoalSsync = GoalOnCircle` (eventually
-- forever at distinct points of one fixed circle; the robots may keep moving), [Defago2008NonUniform]
-- Problem 3.2 (p. 8) and Theorem 5.15 (p. 20), [Defago2002Circle] p. 97; `Goal` implies it
-- (`goalSsync_of_goal`).  The rows are STRONGER than the cited sources (ruling of 24 Dec 2026) and
-- are proved by a program of our own: [Defago2002Circle] moves each robot at most one local
-- distance unit per activation (p. 98), not adversarial non-rigid moves, and gives a proof sketch
-- only ([Defago2008NonUniform] p. 3); [Defago2008NonUniform] assumes chirality and a per-robot step
-- cap (Section 3.1, p. 6) and converges to a uniform circle only asymptotically (Section 5.5,
-- p. 21).  Time: the rows read `Bound.finite`.

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Defago2002Circle]** (role "introductory"), on the variant "Circle formation, SSYNC", under the assumptions body = point, faults = none, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  No chirality needed; proofs only sketched (as stated by [Defago2008NonUniform]). -/
def obligation_Defago2002Circle_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey result [Defago2008NonUniform]** (role "best"), on the variant "Circle formation, SSYNC", under the assumptions body = point, faults = none, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: chirality; a maximum step length per robot instead of adversarial non-rigid moves.  Forms a circle and converges towards a uniform one without reaching it. -/
def obligation_Defago2008NonUniform_ssync_1 (M : Model) (hassumptions : M.assumptions = assumptions_ssync) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Circle formation, SSYNC" is tight.  No colours. -/
def obligation_optimal_colours_ssync (M : Model) (hassumptions : M.assumptions = assumptions_ssync) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Circle formation, SSYNC" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ssync

end circle_formation

end Claims
