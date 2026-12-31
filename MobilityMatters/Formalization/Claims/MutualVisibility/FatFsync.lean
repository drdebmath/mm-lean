module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_fsync` of the family `mutual-visibility`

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

section fat_fsync
-- Variant "Fat robots, FSYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited. -/
def assumptions_fat_fsync : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "fsync"), ("visibility", "unlimited")]

/-- **Survey result [Sharma2018Fat]** (role "introductory"), on the variant "Fat robots, FSYNC, rigid", under the assumptions body = fat, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, 9 colours, memory -, time O(n).  Theorem 1.1: unit discs, $n \\ge 1$, $O(n)$ rounds, 9 colours, collision-free, no chirality, rigid moves. A short paper; details are deferred to a full version. -/
def obligation_Sharma2018Fat_fat_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fat_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 9)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Alsaedi2022Fat]** (role "best"), on the variant "Fat robots, FSYNC, rigid", under the assumptions body = fat, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, 2 colours, memory -, time O(n).  Current best; no chirality. A preprint, not peer reviewed. -/
def obligation_Alsaedi2022Fat_fat_fsync_1 (M : Model) (hassumptions : M.assumptions = assumptions_fat_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.bigO (fun w => M.size w))

-- **Survey lower bound [Alsaedi2022Fat]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 291 C1, ruling of 25 Nov 2026, review contract-291.md finding 4): no
-- source proves the bound for discs.  [Alsaedi2022Fat] p. 3: "The number of colors is optimal
-- since at least two colors are needed for point robots [9]", and p. 16: "even for point robots
-- at least two colors are required [19]": an inheritance remark, not proved for unit discs (the
-- survey's own precondition: "not reproved for discs").  The point-robot argument,
-- [DiLuna2017Mutual] Section 7, p. 55, needs irrevocable termination ("recall that the
-- termination operation cannot be undone"), and fn. 1, p. 55, says that it fails when the
-- robots need only stand still.  The goal of this variant, `GoalFat`
-- (`Survey/MutualVisibility/Goal.lean`), asks for a sight configuration once, with neither
-- stillness nor termination, which is weaker even than weak termination, so the generated
-- proposition (no one-colour program reaches mutual sight of the discs, uniformly over the
-- teams) is a question no source settles.  Restated after the fat-robot engine of task #718
-- and the round-based halt of engine task #1405.

/-- **Survey optimality**: the measure `colours` of the variant "Fat robots, FSYNC, rigid" is tight.  Exactly 2 colours. -/
-- The colour lower bound the tightness would read (`obligation_lb_Alsaedi2022Fat_fat_fsync_0`) is NOT STATED
-- (`RESULT_NOT_STATED`), so only the upper half is stated: some program
-- with at most 2 colours meets the goal in every instance it admits.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_fat_fsync_upper`; the lower half is NOT STATED: the one-colour lower bound is inherited from point robots ([Alsaedi2022Fat] pp. 3, 16) and not reproved for discs; the point-robot argument ([DiLuna2017Mutual] Section 7, p. 55) needs irrevocable termination, which the goal `GoalFat` (sight once) does not have; restated after engine tasks #718 and #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_fat_fsync_upper (M : Model) (hassumptions : M.assumptions = assumptions_fat_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Fat robots, FSYNC, rigid" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_fsync

end mutual_visibility

end Claims
