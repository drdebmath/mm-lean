module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_fsync_chirality` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section lights_fsync_chirality
-- Variant "Lights, FSYNC, rigid, chirality".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited. -/
def assumptions_lights_fsync_chirality : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "fsync"), ("visibility", "unlimited")]

/-- **Survey result [Vaidyanathan2015Log]** (role "best"), on the variant "Lights, FSYNC, rigid, chirality", under the assumptions body = point, faults = none, frames = chirality, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, 12 colours, memory -, time O(\\log n).  Conditions the survey records for this result: $n \\ge 4$.  Introductory and current best (Theorem 11): $n \\ge 4$ robots, $O(\\log n)$ rounds, 12 colours, $n$ unknown. Robot paths may cross; no two robots head for the same point. -/
-- The source's team restriction is part of the covered team class.
def obligation_Vaidyanathan2015Log_lights_fsync_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_fsync_chirality) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 4)) (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

/-- **Survey optimality**: the measure `colours` of the variant "Lights, FSYNC, rigid, chirality" is tight.  $\\Theta(1)$. -/
-- The survey records the constant order only.  Upper half: [Vaidyanathan2015Log], Theorem 11,
-- p. 10 (N ≥ 4 robots, FSYNC, chirality, 12 colours, O(log N) rounds), with that team class and
-- time.  The survey records no colour lower bound for the variant; the lower half of a `Θ(1)`
-- (at least one colour) is a count, not an impossibility, and is not stated.  The exact minimum
-- is open.
-- The statement is the conjunction of: `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0`.
def obligation_optimal_colours_lights_fsync_chirality (M : Model) (hassumptions : M.assumptions = assumptions_lights_fsync_chirality) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 4)) (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

-- **Survey optimality**: the measure `time` of the variant "Lights, FSYNC, rigid, chirality" is unknown.  $O(\\log n)$ rounds here; the paper proves no lower bound and asks for one. $O(1)$ time is reported for rigid SSYNC without chirality [Sharma2016Complete] (not read), a weaker setting whose algorithm would carry over.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the lower bound on the number of rounds, and can chirality and crossing paths be dropped [Vaidyanathan2015Log]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_fsync_chirality

end mutual_visibility

end Claims
