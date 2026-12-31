module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Programs
public import MobilityMatters.Assemble.Plane.ExpectedTime

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `weak_multiplicity` of the family `scattering`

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

section weak_multiplicity
-- Variant "Randomized, SSYNC, weak multiplicity detection".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, multiplicity = weak, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_weak_multiplicity : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Bramas2017RandomBit]** (role "best"), on the variant "Randomized, SSYNC, weak multiplicity detection", under the assumptions algorithm = randomized, body = point, faults = none, multiplicity = weak, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time O(\\log\\log n).  Corollary 4.1, with an optimal number of random bits. The analysis is in FSYNC; the algorithms are valid in SSYNC. Without any multiplicity detection, algorithm $SA_\\phi$ (their $SA_f$) scatters in $O(\\phi(n))$ expected rounds for any increasing surjective function $\\phi$ (Theorem 4.2), but the robots never stop moving. -/
-- `n` is the number of robots `M.team w`, not the number of distinct start
-- points `M.size w` (reviewed table `N_IS_TEAM_VARIANTS`, hub task 888): [Bramas2017RandomBit] §2 pp.3-4: "There are n robots modeled as points on a geometric plane"; Thm 4.1 p.14: no algorithm scatters in `O(1)` expected rounds without strong multiplicity detection, by a start with every robot on one point, whose number of distinct start points `M.size w` is `1` for every team.
def obligation_Bramas2017RandomBit_weak_multiplicity_0 (M : Model) (hassumptions : M.assumptions = assumptions_weak_multiplicity) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (Nat.log2 (M.team w))))

/-- **Survey lower bound [Bramas2017RandomBit]** on the measure `time`: at least \\text{not } O(1).  Bottleneck: symmetry breaking.   -/
-- [Bramas2017RandomBit] Theorem 4.1 (p.14, proof pp.14-15), on the coin runs
-- (`Assemble/Plane/ExpectedTime.lean`; hub task #66, E1): for every minimal step `δ > 0`, no
-- coin program, the same for every number of robots and with finitely many destinations for each
-- view (`FiniteRange`, p.5; without it the claim is false), has a bound `E` on the expected
-- epochs until the robots stand on distinct points, for every team, start and fair SSYNC
-- adversary.  Global weak multiplicity detection, unlimited visibility, non-rigid moves,
-- adversarial frames.  The adversary is fixed before the coins.  The row does not read `M`.
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_0 (M : Model) (hassumptions : M.assumptions = assumptions_weak_multiplicity) : Prop :=
  ∀ δ : ℝ, 0 < δ → ¬ ∃ A : MobilityMatters.Assemble.Plane.CoinRuns.CoinProgram .weak,
    MobilityMatters.Assemble.Plane.CoinRuns.FiniteRange A ∧ ∃ E : ℕ,
      ∀ (n : ℕ) (s : MobilityMatters.Plane.Config n)
        (adv : MobilityMatters.Assemble.Plane.CoinRuns.CoinAdv n),
        MobilityMatters.Schedule.IsSSync adv.sched →
        MobilityMatters.Assemble.Plane.CoinRuns.expRounds .unlimited (.nonRigid δ) A s adv ≤ E

/-- **Survey lower bound [Bramas2017RandomBit]** on the measure `time`: at least \\Omega(\\log\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: Theorem 4.5: only for algorithms that use the optimal number of random bits.
-- `n` is the number of robots `M.team w`, not the number of distinct start
-- points `M.size w` (reviewed table `N_IS_TEAM_VARIANTS`, hub task 888): [Bramas2017RandomBit] §2 pp.3-4: "There are n robots modeled as points on a geometric plane"; Thm 4.1 p.14: no algorithm scatters in `O(1)` expected rounds without strong multiplicity detection, by a start with every robot on one point, whose number of distinct start points `M.size w` is `1` for every team.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: the bit-optimal algorithms of [Bramas2017RandomBit], bound as `WeakMultiplicityCoinModel.BitOptimal` (hub task 7061).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_1 (M : Model) (hassumptions : M.assumptions = assumptions_weak_multiplicity) (programs : M.Algo → Prop) : Prop :=
  NeedsOmegaTimeT (M.onPrograms programs) (fun w => Nat.log2 (Nat.log2 (M.team w)))

/-- **Survey optimality**: the measure `colours` of the variant "Randomized, SSYNC, weak multiplicity detection" is tight.  No colours. -/
def obligation_optimal_colours_weak_multiplicity (M : Model) (hassumptions : M.assumptions = assumptions_weak_multiplicity) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Randomized, SSYNC, weak multiplicity detection" is tight.  $\\Theta(\\log\\log n)$ among bit-optimal algorithms; in general only \"not $O(1)$\" is known. -/
-- `n` is the number of robots `M.team w`, not the number of distinct start
-- points `M.size w` (reviewed table `N_IS_TEAM_VARIANTS`, hub task 888): [Bramas2017RandomBit] §2 pp.3-4: "There are n robots modeled as points on a geometric plane"; Thm 4.1 p.14: no algorithm scatters in `O(1)` expected rounds without strong multiplicity detection, by a start with every robot on one point, whose number of distinct start points `M.size w` is `1` for every team.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: the bit-optimal algorithms, as for the lower bound of the variant.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_optimal_time_weak_multiplicity (M : Model) (hassumptions : M.assumptions = assumptions_weak_multiplicity) (programs : M.Algo → Prop) : Prop :=
  ThetaBoundTimeT (M.onPrograms programs) Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (Nat.log2 (M.team w)))) (fun w => Nat.log2 (Nat.log2 (M.team w)))

end weak_multiplicity

end scattering

end Claims
