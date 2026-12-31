module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_one_axis_opaque` of the family `gathering`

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

section crash_one_axis_opaque
-- Variant "Crash faults, one common axis, opaque robots".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, frames = one-axis, opacity = opaque, visibility = unlimited. -/
def assumptions_crash_one_axis_opaque : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("frames", "one-axis"), ("opacity", "opaque"), ("visibility", "unlimited")]

/-- **Survey result [Bhagat2016Faulttolerant]** (role "best"), on the variant "Crash faults, one common axis, opaque robots", under the assumptions body = point, faults = crash, frames = one-axis, opacity = opaque, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: up to $f = n-1$ crashes; $n \\ge 2$; non-rigid moves of at least $\\delta$.  Introductory and current best (Theorem 3 for opaque robots; Theorems 1 and 2 for transparent ones). Robots order the horizontal lines through occupied points from north to south. If the northernmost line holds one occupied point, every robot moves to it; otherwise the target is the apex, north of that line, of the equilateral triangle on its two outermost occupied points. The target stays the same while robots move toward it (Lemma 3), so every correct robot reaches it, whichever robots crash. Wait-free: no robot can tell a crashed robot from an idle one. -/
def obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_one_axis_opaque) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Crash faults, one common axis, opaque robots" is tight.  No colours. -/
def obligation_optimal_colours_crash_one_axis_opaque (M : Model) (hassumptions : M.assumptions = assumptions_crash_one_axis_opaque) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Crash faults, one common axis, opaque robots" is unknown.  Finite time only; no bound on epochs is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end crash_one_axis_opaque

end gathering

end Claims
