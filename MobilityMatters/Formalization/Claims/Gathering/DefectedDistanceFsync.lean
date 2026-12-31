module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `defected_distance_fsync` of the family `gathering`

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

section defected_distance_fsync
-- Variant "Distance-based defected view, FSYNC".
-- MODEL: hand-written and accepted (hub task 7284), bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.
-- `Survey/Gathering/DefectedDistanceFsyncModel.lean`: the distance-based defected view with K = n - 2 of
-- [Kim2023Gathering] Section 2; the frames are re-chosen in every round, so the lower bound
-- (Theorem 18) is weaker than with fixed frames.

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = none, memory = oblivious, movement = rigid, multiplicity = weak, opacity = transparent, scheduler = fsync, team = three-plus, view = distance-defected, visibility = unlimited. -/
def assumptions_defected_distance_fsync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"), ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "fsync"), ("team", "three-plus"), ("view", "distance-defected"), ("visibility", "unlimited")]

/-- **Survey result [Kim2023Gathering]** (role "best"), on the variant "Distance-based defected view, FSYNC", under the assumptions body = point, faults = none, frames = none, memory = oblivious, movement = rigid, multiplicity = weak, opacity = transparent, scheduler = fsync, team = three-plus, view = distance-defected, visibility = unlimited: - agents, 0 colours, memory -, time O(1).  Conditions the survey records for this result: $n = 4$ and $K = 2$; rigid moves.  Introductory and current best (Theorem 17: \"In the distance-based (4, 2)-defected model, Algorithm 2 solves the gathering problem in at most four rounds\"). A single robot that sees two single robots moves to the centre of an equilateral triangle, to the midpoint of the base of an isosceles one, and otherwise to the midpoint of the longest side; the destination depends only on the set of points seen, so robots with equal views meet. When all four views differ, the robots form a convex quadrilateral whose diagonals join robots that do not see each other (Lemmas 10 to 12), and two robots meet within two rounds (Lemmas 14 to 16). -/
-- The source's team restriction is part of the covered team class.
def obligation_Kim2023Gathering_defected_distance_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_fsync) : Prop :=
  ClaimT M (Bound.exact 4) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey lower bound [Kim2023Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: $n = 3$ and $K = 1$: three robots at the vertices of an equilateral triangle, each seeing one other robot (the adversary breaks the tie).
-- The precondition: no agreement on chirality: all robots get the same view, so they keep forming an equilateral triangle; if they aim at its centre, the adversary reverses their chirality.
-- The precondition: Theorem 18; it holds in the adversarial defected view too.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- Uniform impossibility over the exact team of the source (reviewed, 21 Nov
-- 2026): [Kim2023Gathering] Theorem 18 ("no (deterministic) algorithm to solve the gathering problem in the distance-based (3,1)-defected model"); K = 1 = n - 2; the adversary chooses the start (the equilateral triangle).
def obligation_lb_Kim2023Gathering_defected_distance_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_fsync) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Distance-based defected view, FSYNC" is tight.  No colours. -/
-- The source's team restriction is part of the covered team class.
def obligation_optimal_colours_defected_distance_fsync (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_fsync) : Prop :=
  ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 4))

/-- **Survey optimality**: the measure `time` of the variant "Distance-based defected view, FSYNC" is tight.  At most four rounds for $n = 4$, $K = 2$ (Theorem 17) and three for $n \\ge 5$, $K = n-2$ (the algorithm for the adversarial view); impossible for $n = 3$, $K = 1$ (Theorem 18) [Kim2023Gathering]. Smaller $K$ is open. -/
-- The source's team restriction is part of the covered team class.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_defected_distance_fsync_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_defected_distance_fsync_upper (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 4)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Open question of the survey**: What is the smallest $K$, as a function of $n$, for which $n$ robots gather under FSYNC in the distance-based defected view? $K = n-2$ suffices for $n \\ge 4$, and $K = 1$ fails for $n = 3$ [Kim2023Gathering].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end defected_distance_fsync

end gathering

end Claims
