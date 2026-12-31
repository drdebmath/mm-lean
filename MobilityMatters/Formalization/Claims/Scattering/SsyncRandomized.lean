module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Assemble.Plane.ProbabilisticGoal

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync_randomized` of the family `scattering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Scattering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace scattering
-- The survey's problem `scattering`: Scattering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ssync_randomized
-- Variant "Randomized, SSYNC, strong multiplicity detection".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, multiplicity = strong, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_ssync_randomized : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("multiplicity", "strong"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Dieudonne2009Scatter]** (role "introductory"), on the variant "Randomized, SSYNC, strong multiplicity detection", under the assumptions algorithm = randomized, body = point, faults = none, multiplicity = strong, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Randomized and self-stabilizing. -/
-- [Dieudonne2009Scatter] Thm 5 (p.5; SSM p.2), on the coin runs of hub task #392
-- (`Assemble/Plane/ProbabilisticGoal.lean`): one oblivious coin program (0 colours) such that for
-- every team, from every start (self-stabilising), against every fair SSYNC adversary with nonempty
-- activation sets (`AdaptAdv.Fair`; schedule and frames fixed before the round's coins, the travel
-- after the destinations; no crash, f = 0), with probability 1 the run is eventually always
-- scattered (`∃ T, ∀ t ≥ T, IsScattered`: convergence and closure).  Non-rigid moves `.nonRigid 1`:
-- the paper's per-robot cap is one choice of the travel (ARGUED).  The algorithm needs no
-- multiplicity detection; the variant's strong detection is kept.  The row does not read `M`: the
-- generated model `model_ssync_randomized` has no coins, and its refutations
-- (`Survey.Scattering.Proofs.not_obligation_Dieudonne2009Scatter_ssync_randomized_0_shape`,
-- `Survey.Scattering.Rows.SsyncRandomizedRemaining`) are kept at that historical reading.
-- STATED ONLY.
def obligation_Dieudonne2009Scatter_ssync_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_randomized) : Prop :=
  MobilityMatters.Assemble.Plane.CoinRuns.SolvesAS .strong .unlimited (.nonRigid 1)
    (fun _ => 0) (fun _ _ => True)
    (fun _ _ c => ∃ T, ∀ t ≥ T, MobilityMatters.Survey.Scattering.IsScattered (c t))

/-- **Survey result [Clement2010Cost]** (role "best"), on the variant "Randomized, SSYNC, strong multiplicity detection", under the assumptions algorithm = randomized, body = point, faults = none, multiplicity = strong, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time O(1).  Expected rounds; $O(\\log n\\log\\log n)$-type bounds with weak multiplicity detection. -/
def obligation_Clement2010Cost_ssync_randomized_1 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_randomized) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey lower bound [Dieudonne2009Scatter]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: deterministic algorithms.
-- The precondition: robots at the same point are indistinguishable.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Dieudonne2009Scatter_ssync_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_randomized) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Randomized, SSYNC, strong multiplicity detection" is tight.  No colours. -/
-- The upper half of the tightness: result 0 of this variant, restated by hub task #392
-- (a `CoinProgram` has a trivial light: 0 colours).  The lower half is vacuous at 0
-- colours.  The historical reading `ColourComplexityIsT M 0 Bound.finite` is refuted at
-- `model_ssync_randomized` (no coins) and kept so
-- (`Survey.Scattering.Proofs.not_obligation_optimal_colours_ssync_randomized_shape`).
-- The statement is that of result 0:
-- [Dieudonne2009Scatter] Thm 5 (p.5; SSM p.2), on the coin runs of hub task #392
-- (`Assemble/Plane/ProbabilisticGoal.lean`): one oblivious coin program (0 colours) such that for
-- every team, from every start (self-stabilising), against every fair SSYNC adversary with nonempty
-- activation sets (`AdaptAdv.Fair`; schedule and frames fixed before the round's coins, the travel
-- after the destinations; no crash, f = 0), with probability 1 the run is eventually always
-- scattered (`∃ T, ∀ t ≥ T, IsScattered`: convergence and closure).  Non-rigid moves `.nonRigid 1`:
-- the paper's per-robot cap is one choice of the travel (ARGUED).  The algorithm needs no
-- multiplicity detection; the variant's strong detection is kept.  The row does not read `M`: the
-- generated model `model_ssync_randomized` has no coins, and its refutations
-- (`Survey.Scattering.Proofs.not_obligation_Dieudonne2009Scatter_ssync_randomized_0_shape`,
-- `Survey.Scattering.Rows.SsyncRandomizedRemaining`) are kept at that historical reading.
-- STATED ONLY.
def obligation_optimal_colours_ssync_randomized (M : Model) (hassumptions : M.assumptions = assumptions_ssync_randomized) : Prop :=
  MobilityMatters.Assemble.Plane.CoinRuns.SolvesAS .strong .unlimited (.nonRigid 1)
    (fun _ => 0) (fun _ _ => True)
    (fun _ _ c => ∃ T, ∀ t ≥ T, MobilityMatters.Survey.Scattering.IsScattered (c t))

/-- **Survey optimality**: the measure `time` of the variant "Randomized, SSYNC, strong multiplicity detection" is tight.  $O(1)$ expected rounds. -/
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_ssync_randomized_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_ssync_randomized_upper (M : Model) (hassumptions : M.assumptions = assumptions_ssync_randomized) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => 1))

end ssync_randomized

end scattering

end Claims
