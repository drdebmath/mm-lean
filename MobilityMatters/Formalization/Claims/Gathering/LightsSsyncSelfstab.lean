module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_ssync_selfstab` of the family `gathering`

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

section lights_ssync_selfstab
-- Variant "Self-stabilizing gathering, full lights, SSYNC, strong multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, movement = rigid, multiplicity = strong, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_lights_ssync_selfstab : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("multiplicity", "strong"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Bonnet2026Deterministic]** (role "best"), on the variant "Self-stabilizing gathering, full lights, SSYNC, strong multiplicity detection", under the assumptions body = point, faults = none, memory = lights, movement = rigid, multiplicity = strong, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Introductory and current best (the final theorem of the Coq development, Section 4.4 of the SIROCCO 2025 version): any $n$, deterministic, no chirality, any initial positions and colours; the proof is certified in the Coq proof assistant. The authors call it the first fully self-stabilizing deterministic uniform gathering algorithm in SSYNC. -/
def obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_selfstab) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Suzuki1999Formation]** on the measure `colours`: at least 2.  Bottleneck: symmetry.   -/
-- The precondition: $n = 2$: two oblivious robots at distinct points cannot gather in SSYNC (Theorem 3.1 of [Suzuki1999Formation]), already with rigid moves and common handedness; with two robots, multiplicity detection gives no information.
-- The precondition: for every even $n$ from a bivalent configuration, oblivious robots cannot gather in SSYNC, by a proof certified in Coq by Courtieu, Rieg, Tixeuil and Urbain (IPL 2015), as reported by [Bonnet2026Deterministic].
-- Uniform lower bound: no program with one colour solves every admitted
-- instance; the per-instance `Needs` of the generator is not the survey's claim.
def obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_selfstab) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Self-stabilizing gathering, full lights, SSYNC, strong multiplicity detection" is tight.  Exactly 2 colours. -/
def obligation_optimal_colours_lights_ssync_selfstab (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_selfstab) : Prop :=
  ColourComplexityIsT M 2 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Self-stabilizing gathering, full lights, SSYNC, strong multiplicity detection" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Does self-stabilizing gathering with 2 colours extend to ASYNC [Bonnet2026Deterministic]?
-- Not stated (hub task 260, coordinator ruling of 22 Nov 2026, (1)).  [Bonnet2026Deterministic]
-- Sect. 5 (PDF p.16): "The most obvious open question raised by our work is the extension of the
-- positive result to weaker scheduling constraints, namely the ASYNC execution model."  The
-- variant is SSYNC (`scheduler := .ssync`), so no proposition over its model asks about ASYNC.
-- The generic reading `QuestionT M finite (atMost 2) finite finite` was the negation of the
-- variant's result row `obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0` (ClaimT
-- with at most 2 colours).  Needs a self-stabilizing ASYNC LUMI variant (arbitrary initial
-- lights, strong multiplicity, rigid moves) in the survey data.

-- **Open question of the survey**: Is self-stabilizing SSYNC gathering with lights solvable with weak or no multiplicity detection, or with non-rigid moves? The algorithm of [Bonnet2026Deterministic] uses strong multiplicity detection and rigid moves.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_ssync_selfstab

end gathering

end Claims
