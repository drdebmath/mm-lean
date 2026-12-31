module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Assemble.Plane.Conservative

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited` of the family `scattering`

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

section limited
-- Variant "Limited visibility, connectivity preserving".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, opacity = transparent, scheduler = ssync. -/
def assumptions_limited : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync")]

/-- **Survey result [Izumi2018Connectivity]** (role "best"), on the variant "Limited visibility, connectivity preserving", under the assumptions algorithm = randomized, body = point, faults = none, opacity = transparent, scheduler = ssync: - agents, 0 colours, memory -, time O(\\min\\{n,g^2+\\log n\\}).  Introduced at SSS 2010. -/
-- The bound(s) time O(\min\{n,g^2+\log n\}) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Izumi2018Connectivity_limited_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Izumi2018Connectivity]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: any algorithm, some configurations.
def obligation_lb_Izumi2018Connectivity_limited_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

/-- **Survey lower bound [Izumi2018Connectivity]** on the measure `time`: at least \\Omega(g^2).  Bottleneck: locality.   -/
-- [Izumi2018Connectivity] Theorem 4 (p.51), on the coin runs
-- (`Assemble/Plane/Conservative.lean`; hub task #66, E2), over the time until the robots are
-- scattered (abstract p.42, p.43, p.51).  Theorem 4 itself bounds the time until no robot is
-- blocked, and the paper does not derive the scattering bound from it.  `g` is the diameter of
-- the visibility graph at the start.  The start and the unit-frame SSYNC schedule come before
-- the program, and the bound holds for every conservative program (p.45) and all coins.
-- The programs see the multiplicity of every visible point and read any number of coins, more
-- than the paper gives them, so the statement is stronger.  The row does not read `M`.
def obligation_lb_Izumi2018Connectivity_limited_1 (M : Model) (hassumptions : M.assumptions = assumptions_limited) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ (k : ℕ) (s : MobilityMatters.Plane.Config k),
    (MobilityMatters.Survey.Scattering.visibilityGraph 1 s).Connected ∧
    N ≤ MobilityMatters.Assemble.Plane.CoinRuns.visDiam s ∧
    ∃ adv : MobilityMatters.Assemble.Plane.CoinRuns.CoinAdv k,
      MobilityMatters.Assemble.Plane.CoinRuns.UnitSSync adv ∧
      ∀ A : MobilityMatters.Assemble.Plane.CoinRuns.CoinProgram .weak,
        MobilityMatters.Assemble.Plane.CoinRuns.Conservative A →
        ∀ (ω : MobilityMatters.Assemble.Plane.CoinRuns.CoinOutcome k) (t : ℕ),
          MobilityMatters.Survey.Scattering.IsScattered
            (MobilityMatters.Assemble.Plane.CoinRuns.limitedRun A s adv ω t) →
          MobilityMatters.Assemble.Plane.CoinRuns.visDiam s ^ 2 ≤
            c * MobilityMatters.Assemble.Plane.CoinRuns.epochsUpTo adv.sched t + c

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility, connectivity preserving" is tight.  No colours. -/
def obligation_optimal_colours_limited (M : Model) (hassumptions : M.assumptions = assumptions_limited) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Limited visibility, connectivity preserving" is tight.  Optimal within conservative algorithms. -/
-- **One half only** (repair 6, `TightnessLedger.json`): the lower half of the
-- tightness is stated, under the name `obligation_optimal_time_limited_lower`; the upper half is NOT STATED: the survey records no value for the measure `time` in the result the tightness is about that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_limited_lower (M : Model) (hassumptions : M.assumptions = assumptions_limited) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

end limited

end scattering

end Claims
