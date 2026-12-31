module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `opaque_lights_fsync` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformCircleFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_circle_formation
-- The survey's problem `uniform-circle-formation`: Uniform circle formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section opaque_lights_fsync
-- Variant "Opaque robots with lights, FSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited. -/
def assumptions_opaque_lights_fsync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "fsync"), ("visibility", "unlimited")]

/-- **Survey result [Feletti2018Opaque]** (role "introductory"), on the variant "Opaque robots with lights, FSYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, O(1) colours, memory -, time O(1).  Uniform circle formation for opaque luminous robots in FSYNC, without common coordinates or chirality: a Complete Visibility phase, then five cycles (the last repeated at most twice), each with $O(1)$ colours (Section 4 and conclusion). -/
def obligation_Feletti2018Opaque_opaque_lights_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey result [Feletti2023Schedulers]** (role "best"), on the variant "Opaque robots with lights, FSYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, O(1) colours, memory -, time 3.  Three cycles. -/
-- The source's "three cycles" count its own part only ([Feletti2023Schedulers],
-- p. 3 and p. 23: "uses three rounds ... in the original part"); before it come
-- Complete Visibility, "achieved in O(1) time" by the cited algorithms (pp. 8, 23),
-- and two preliminary steps of one round each (pp. 9, 23).  The time from an
-- arbitrary start is therefore stated as constant, `O(1)`; the paper has no
-- numbered theorem for it.
def obligation_Feletti2023Schedulers_opaque_lights_fsync_1 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey optimality**: the measure `colours` of the variant "Opaque robots with lights, FSYNC" is tight.  $\\Theta(1)$. -/
-- The survey records the constant order only.  Upper half: constantly many colours in constant
-- time under FSYNC, [Feletti2018Opaque], Section 4 and conclusion, and [Feletti2023Schedulers],
-- pp. 3 and 23 (prose, no numbered theorem: five colours for its own part, plus the constant of
-- the Complete Visibility phase it cites; no total).  The row conjoined is the `O(1)`-time
-- [Feletti2018Opaque] row; since hub task 76 the [Feletti2023Schedulers] row states the same
-- proposition (its "three cycles" count only its own part, p. 23).  The survey records no
-- colour lower bound for the variant; the lower half of a `Θ(1)` (at least one colour) is a
-- count, not an impossibility, and is not stated.  The exact minimum is open.
-- The statement is the conjunction of: `obligation_Feletti2018Opaque_opaque_lights_fsync_0`.
def obligation_optimal_colours_opaque_lights_fsync (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey optimality**: the measure `time` of the variant "Opaque robots with lights, FSYNC" is tight.  Constant. -/
-- Constant time (the survey's "Constant"): the claim, and a solver has an
-- admitted team ≥ 3 instance requiring at least one epoch.
def obligation_optimal_time_opaque_lights_fsync (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights_fsync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1)) ∧ (∀ alg : M.Algo, (∀ w, M.admits alg w → 3 ≤ M.teamAt alg w → M.Solves alg w) → ∃ w, M.admits alg w ∧ 3 ≤ M.teamAt alg w ∧ (¬ M.timeBounded alg w ∨ 1 ≤ M.time alg w))

end opaque_lights_fsync

end uniform_circle_formation

end Claims
