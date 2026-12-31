module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat` of the family `mutual-visibility`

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

section fat
-- Variant "Fat robots, ASYNC, rigid, one axis".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, frames = one-axis, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_fat : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("frames", "one-axis"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [Bhagat2024Fat]** (role "best"), on the variant "Fat robots, ASYNC, rigid, one axis", under the assumptions body = fat, faults = none, frames = one-axis, memory = lights, movement = rigid, visibility = unlimited: - agents, O(1) colours, memory -, time O(n).  Conditions the survey records for this result: $n \\ge 3$; robots know their common radius.  Introductory and current best for ASYNC (Theorem 1, Lemma 3.17): $n \\ge 3$ unit discs, collision-free, $n$ unknown; the robots end on a semicircle. -/
-- The source's team restriction is part of the covered team class.
def obligation_Bhagat2024Fat_fat_0 (M : Model) (hassumptions : M.assumptions = assumptions_fat) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey optimality**: the measure `colours` of the variant "Fat robots, ASYNC, rigid, one axis" is tight.  $\\Theta(1)$. -/
-- The survey records the constant order only.  Upper half: [Bhagat2024Fat], Theorem 1 and
-- Lemma 3.17, p. 10 (n ≥ 3 fat robots, ASYNC, one axis, O(n) rounds); the theorem does not
-- count the colours, the paper says "only O(1) colors" in its abstract and conclusion and
-- gives no total.  The survey records no colour lower bound for the variant; the lower half of
-- a `Θ(1)` (at least one colour) is a count, not an impossibility, and is not stated.  The
-- exact minimum is open.  STATED ONLY with a model-fidelity qualification (hub task 290,
-- ruling of 25 Nov 2026): centre-segment sight, sampled collisions and no completion, see
-- the model's notes; not creditable before engine task #718.
-- The statement is the conjunction of: `obligation_Bhagat2024Fat_fat_0`.
def obligation_optimal_colours_fat (M : Model) (hassumptions : M.assumptions = assumptions_fat) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => M.size w))

-- **Survey optimality**: the measure `time` of the variant "Fat robots, ASYNC, rigid, one axis" is unknown.  No lower bound is recorded. [Bhagat2024Fat] attribute an $\\Omega(\\sqrt{n})$ lower bound to [Sharma2018Fat], but that paper (ICDCN 2018) states no lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Non-rigid moves, and SSYNC and ASYNC extensions of the 2-colour FSYNC algorithm [Alsaedi2022Fat].
-- Not stated (hub task 290, coordinator ruling of 25 Nov 2026).  [Alsaedi2022Fat] §5 p. 16
-- asks for extensions of its rigid FSYNC two-colour algorithm (Theorems 2-3 p. 15) to
-- "non-rigid movements" and "semi-synchronous and asynchronous computations", with no
-- bound; the variant's model is rigid ASYNC with one axis, so the question concerns other
-- movement and scheduler models.  It was the placeholder `True`.

-- **Open question of the survey**: Mutual visibility of fat robots in ASYNC with non-rigid moves and no axis agreement [Bhagat2024Fat].
-- Not stated (hub task 290, coordinator ruling of 25 Nov 2026).  [Bhagat2024Fat] §4 p. 93
-- asks for ASYNC fat robots with non-rigid movement and without axis agreement, with no
-- bound; the variant's model is rigid with one axis, so the question concerns another
-- model.  It was the placeholder `True`.

end fat

end mutual_visibility

end Claims
