module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `defected_fsync` of the family `gathering`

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

section defected_fsync
-- Variant "Adversarial defected view, FSYNC, weak multiplicity detection".
-- MODEL: hand-written and accepted (hub task 7283), bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.
-- `Survey/Gathering/DefectedFsyncModel.lean`: the adversarial defected view with K = n - 2 of
-- [Kim2023Gathering] Section 2, n >= 5; the frames are re-chosen in every round.

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = none, memory = oblivious, movement = rigid, multiplicity = weak, opacity = transparent, scheduler = fsync, team = three-plus, view = adversarial-defected, visibility = unlimited. -/
def assumptions_defected_fsync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"), ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "fsync"), ("team", "three-plus"), ("view", "adversarial-defected"), ("visibility", "unlimited")]

/-- **Survey result [Kim2023Gathering]** (role "best"), on the variant "Adversarial defected view, FSYNC, weak multiplicity detection", under the assumptions body = point, faults = none, frames = none, memory = oblivious, movement = rigid, multiplicity = weak, opacity = transparent, scheduler = fsync, team = three-plus, view = adversarial-defected, visibility = unlimited: - agents, 0 colours, memory -, time O(1).  Conditions the survey records for this result: $n \\ge 5$ and $K = n-2$; rigid moves.  Introductory and current best (Theorem 7: \"In the adversarial (N, N − 2)-defected model (N ≥ 5), Algorithm 1 solves the gathering problem in three rounds\"; their $N$ is $n$ here). A robot that sees only points with several robots, or only single robots, moves to the centre of the smallest enclosing circle of the points it sees; a single robot that sees a point with several robots moves to it; a robot that shares its point and sees a single robot stays. The proof rests on one property of $K = n-2$: a robot that shares its point sees every other robot. The algorithm fails for $n = 4$ (Section 3: three robots on an equilateral triangle and one at its centre). -/
-- The source's team restriction is part of the covered team class.
def obligation_Kim2023Gathering_defected_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 5)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey optimality**: the measure `colours` of the variant "Adversarial defected view, FSYNC, weak multiplicity detection" is tight.  No colours. -/
-- The source's team restriction is part of the covered team class.
def obligation_optimal_colours_defected_fsync (M : Model) (hassumptions : M.assumptions = assumptions_defected_fsync) : Prop :=
  ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 5))

/-- **Survey optimality**: the measure `time` of the variant "Adversarial defected view, FSYNC, weak multiplicity detection" is tight.  At most three rounds for $n \\ge 5$ and $K = n-2$ [Kim2023Gathering]. For $n = 4$, $K = 2$ the adversarial view of this setting is open: the four-robot algorithm of [Shukla2026Gathering] (a preprint) relies on an adversary that must show $K$ distinct occupied points, whereas here it chooses $K$ robots and may show two robots on one point while hiding a third point; for $n = 3$, $K = 1$ gathering is impossible already in the distance-based view ([Kim2023Gathering], Theorem 18). Smaller $K$ is open. -/
-- The source's team restriction is part of the covered team class.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_defected_fsync_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_defected_fsync_upper (M : Model) (hassumptions : M.assumptions = assumptions_defected_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 5)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Open question of the survey**: What is the smallest $K$, as a function of $n$, for which $n$ robots gather under FSYNC in the adversarial defected view? [Kim2023Gathering] solve only $K = n-2$ and name the minimum $K$ as future work (Section 6).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end defected_fsync

end gathering

end Claims
