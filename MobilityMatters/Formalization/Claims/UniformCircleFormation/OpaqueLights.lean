module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `opaque_lights` of the family `uniform-circle-formation`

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

section opaque_lights
-- Variant "Opaque robots with lights, ASYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_opaque_lights : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [Feletti2023Schedulers]** (role "introductory"), on the variant "Opaque robots with lights, ASYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, O(1) colours, memory -, time O(n).  First ASYNC result for opaque luminous robots (ICTCS 2022; journal 2023); $O(1)$ time in FSYNC and SSYNC. -/
def obligation_Feletti2023Schedulers_opaque_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Feletti2023Log]** (role "other"), on the variant "Opaque robots with lights, ASYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, O(1) colours, memory -, time O(\\log n). -/
def obligation_Feletti2023Log_opaque_lights_1 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

/-- **Survey result [Pattanayak2024TimeColor]** (role "other"), on the variant "Opaque robots with lights, ASYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, O(n^{1/2^x}) colours, memory -, time O(x).  A time–colour trade-off for $x \\in [1, O(\\log\\log n)]$: $O(1)$ time with $O(\\sqrt n)$ colours, or $O(\\log\\log n)$ time with $O(1)$ colours. Abstract only. -/
-- [Pattanayak2024TimeColor] Theorem 1 (p. 11): O(x) epochs with O(n^(1/2^x)) colours in ASYNC,
-- avoiding collisions, for x ∈ [1, O(log log n)] (abstract, p. 1).  First conjunct: the
-- trade-off for every fixed x ≥ 1, both measures stated (the constants may depend on x).
-- Deviation D5 (hub task 322, ruling of 23 Nov 2026): the model gives each team-free program
-- one fixed palette (`PlaneUniformProgram`, `Assemble/Plane/Uniform.lean`; `PlaneProgram.c`,
-- `Assemble/Plane/Core.lean`), whereas the paper relaxes the fixed O(1) palette and its robots
-- do not know n (sect. 2, p. 3).  Theorem 1 for a fixed x therefore does not witness this row
-- in this model; it follows only from a constant-palette algorithm, [Feletti2024Optimal]
-- Theorem 1 (p. 20) (`Reductions.opaque_constant_implies_tradeoff_row`).
-- Second conjunct (hub task 322, decision (i)): the endpoint x = O(log log n), Corollary 2
-- (p. 11): O(log log n) epochs with O(1) colours, a constant palette.
def obligation_Pattanayak2024TimeColor_opaque_lights_2 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  (∀ x : ℕ, 1 ≤ x → ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => Nat.ceil (((M.team w : ℕ) : ℝ) ^ ((1 : ℝ) / 2 ^ x)))) (Bound.finite) (Bound.bigO (fun _ => x))) ∧ ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (Nat.log2 (M.team w))))

/-- **Survey result [Feletti2024Optimal]** (role "best"), on the variant "Opaque robots with lights, ASYNC", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, O(1) colours, memory -, time O(1).  Asymptotically optimal in time and colours. -/
def obligation_Feletti2024Optimal_opaque_lights_3 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey lower bound [Feletti2024Optimal]** on the measure `time`: at least \\Omega(1).  Bottleneck: trivial.   -/
-- The precondition: trivial: at least one epoch.
-- Constant lower bound: a solver has an admitted team ≥ 3 instance
-- requiring at least one epoch (or with unbounded time); no growth clause.
def obligation_lb_Feletti2024Optimal_opaque_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  (∀ alg : M.Algo, (∀ w, M.admits alg w → 3 ≤ M.teamAt alg w → M.Solves alg w) → ∃ w, M.admits alg w ∧ 3 ≤ M.teamAt alg w ∧ (¬ M.timeBounded alg w ∨ 1 ≤ M.time alg w))

-- **Survey lower bound [Feletti2024Optimal]** on the measure `colours`: at least \\Omega(1).  Bottleneck: trivial.  
-- The precondition: trivial: at least one colour.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `NeedsOmegaEach M (fun alg _ => M.colours alg) (fun w => 1)` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey records a counting triviality ("trivial: at least one colour"), not an impossibility; as a per-instance statement it says that an algorithm without a light fails everywhere, which is false of oblivious robots on a start that is already a uniform circle, and a counting fact is not a lower bound (OPENCODE §3.0), so no proposition is stated.
-- The survey's record: bound "\\Omega(1)"; preconditions "trivial: at least one colour".
-- The Framework cannot state the record, so no proposition is stated for it;
-- the survey's own words are in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "Opaque robots with lights, ASYNC" is tight.  $\\Theta(1)$ colours; the exact minimum is open. -/
-- The survey records the constant order only ("the exact minimum is open").  Upper half:
-- [Feletti2024Optimal], Theorem 1, p. 20 (any n, ASYNC, O(1) epochs, O(1) colours; no total is
-- given), with the team class and constant time of that row.  The recorded colour lower bound
-- ("trivial: at least one colour") is a count, not an impossibility, and is not stated
-- (`PER_INSTANCE_UNIFORM`).
-- The statement is the conjunction of: `obligation_Feletti2024Optimal_opaque_lights_3`.
def obligation_optimal_colours_opaque_lights (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey optimality**: the measure `time` of the variant "Opaque robots with lights, ASYNC" is tight.  $\\Theta(1)$ epochs. -/
-- Constant lower bound: a solver has an admitted team ≥ 3 instance
-- requiring at least one epoch (or with unbounded time); no growth clause.
def obligation_optimal_time_opaque_lights (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.finite) (Bound.bigO (fun w => 1)) ∧ (∀ alg : M.Algo, (∀ w, M.admits alg w → 3 ≤ M.teamAt alg w → M.Solves alg w) → ∃ w, M.admits alg w ∧ 3 ≤ M.teamAt alg w ∧ (¬ M.timeBounded alg w ∨ 1 ≤ M.time alg w))

-- **Open question of the survey**: What is the exact minimum number of colours for $O(1)$-epoch uniform circle formation in ASYNC? [Feletti2024Optimal]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Uniform circle formation with non-rigid moves in the luminous opaque model [Feletti2024Optimal].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end opaque_lights

end uniform_circle_formation

end Claims
