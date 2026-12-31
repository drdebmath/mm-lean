module

public import MobilityMatters.Formalization.Framework.RealPerValue

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_two_speeds` of the family `evacuation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Evacuation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace evacuation
-- The survey's problem `evacuation`: Evacuation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section disk_two_speeds
-- Variant "Disk, two wireless robots of different speeds".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, robots = two. -/
def assumptions_disk_two_speeds : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("robots", "two")]

/-- **Survey result [Lamprou2020Fast]** (role "best"), on the variant "Disk, two wireless robots of different speeds", under the assumptions communication = wireless, domain = disk, faults = none, robots = two: - agents, memory -, time \\tfrac{1+2\\arccos(-2/v)}{v}+\\sqrt{1-4/v^2}.  Introductory and current best: optimal (Half-Chord) for $v \\ge 2.75$; for $1 \\le v < 2.75$ the best of three algorithms, within a factor $1.22$ of the lower bound. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of the fast robot, robot `1` (`M.realParam (.speedOf 1) w`).
-- The claim is read **one value of `V` at a time** (reviewed `per_value`):
-- for every value in the source's range, one algorithm meets the bound on the
-- admitted instances of that value; the algorithm may read the value, as the
-- source's does.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Lamprou2020Fast_disk_two_speeds_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_speeds) : Prop :=
  ∀ V : ℝ, 2 ≤ V → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) = V) (fun w => (((1 : ℝ) + ((2 : ℝ) * Real.arccos (((-(2 : ℝ)) / (M.realParam (.speedOf 1) w))))) / (M.realParam (.speedOf 1) w)) + Real.sqrt (((1 : ℝ) - ((4 : ℝ) / ((M.realParam (.speedOf 1) w) ^ 2)))))

/-- **Survey lower bound [Lamprou2020Fast]** on the measure `time`: at least \\text{matching for } v \\ge 2.75.  Bottleneck: unknown exit.   -/
-- The precondition: speeds $1$ and $v \\ge 1$, both known.
-- The precondition: Section 5.
-- Reviewed verbatim row (hub task 224; APPROVAL #61 D2, 16 Nov 2026; the preview
-- `Formalization/Previews/Evacuation/DiskTwoSpeeds.lean`).  Source: [Lamprou2020Fast]
-- Lemma 15 (the FES lower bound `(1 + 2 arccos(-2/s))/s + √(1 - 4/s²)`, `s ≥ 2`), and
-- Sections 5.1 and 5.3: for `s ≥ c2.75` the lower bound, the minimum of the (maximum) BES
-- and the FES bounds, is the FES bound, which equals the Half-Chord time of Theorem 5.
-- The survey's "Section 5" is Sections 5.1 and 5.3.
-- The threshold `c2.75` is a numerical constant of the paper: the Improved BES bound
-- (Section 4.3) is computed in Matlab on a grid of step `0.1` in `s`, and the paper names
-- its constants by their two-decimal rounding (`c4.97 ≈ 4.9699`), so the window
-- `2.745 ≤ c < 2.755` is the paper's assertion, not a computed precision.  Lemmas 15 and
-- 17 alone cover `s ≥ c4.97`; the part `[c2.75, c4.97)` rests on the Matlab computation.
-- Reading: `v` is the speed of the fast robot, robot `1` (`M.realParam (.speedOf 1)`),
-- known to the robots, so the bound is stated for the algorithms that solve the slice
-- `v = V` (`RNeedsOn`, a supremum), for each `V ≥ c`: on the disk the measure is the
-- strategy's constant `alg.T`, and under `RNeedsAt` one algorithm would have to solve every
-- `v`, which bounds only its worst value.  Only the lower side is stated; the optimality
-- of the variant is a gap.
def obligation_lb_Lamprou2020Fast_disk_two_speeds_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_speeds) : Prop :=
  ∃ c : ℝ, 2.745 ≤ c ∧ c < 2.755 ∧ ∀ V : ℝ, c ≤ V →
    RNeedsOn M (fun w => M.realParam (.speedOf 1) w = V)
      (fun _ => (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2))

-- **Survey optimality**: the measure `time` of the variant "Disk, two wireless robots of different speeds" is gap.  Tight for $v \\ge 2.75$; a constant factor below it.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Optimal evacuation for $1 < v < 2.75$, for more than two robots, and face-to-face [Lamprou2020Fast].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end disk_two_speeds

end evacuation

end Claims
