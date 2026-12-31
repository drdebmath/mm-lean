module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_weighted_f2f` of the family `evacuation`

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

section line_weighted_f2f
-- Variant "Line, weighted evacuation of two face-to-face robots".

/-- The variant's assumptions, as the survey records them: communication = f2f, domain = line, faults = none, goal = weighted, robots = two, speeds = equal. -/
def assumptions_line_weighted_f2f : Assumptions :=
  [("communication", "f2f"), ("domain", "line"), ("faults", "none"), ("goal", "weighted"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2023WeightedLine]** (role "best"), on the variant "Line, weighted evacuation of two face-to-face robots", under the assumptions communication = f2f, domain = line, faults = none, goal = weighted, robots = two, speeds = equal: - agents, memory -, time 6.60258 \\text{ to } 6.82843.  Introductory and current best (Theorem 4.1; numerical parameters in Theorems 4.12–4.14): $4+2\\sqrt2 \\approx 6.82843$ at $w=1$, decreasing to $6.60258$ as $w$ grows. Oblivious to the identities: $(2w+4\\sqrt{w(w+1)})/(w+1)+3$ with $w$ known, $4w/(w+1)+5$ with nothing known (Theorem 5.2). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- Reviewed rewriting of the survey's value: the survey's upper end 4+2√2 ≈ 6.82843 (w = 1), taken uniformly: [Georgiou2023WeightedLine] Lemma 4.9 (b = √2+1 ∈ [2, 2.9], R(w, b) decreasing in w) and Thm 4.10 (R(1, √2+1) = 4+2√2); the w-dependent values down to 6.60258 are numerical (Thms 4.12-4.14) and NOT STATED.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2023WeightedLine_line_weighted_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_f2f) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (4 : ℝ) + ((2 : ℝ) * Real.sqrt ((2 : ℝ))))

/-- **Survey lower bound [Georgiou2023WeightedLine]** on the measure `time`: at least 1+\\sqrt{2w/(1+w)}.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 3.6.
-- The precondition: wireless bound; it holds face-to-face.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the weight `w` of the heavy robot (`M.realParam .weight w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_f2f) : Prop :=
  RNeedsAt M (fun w => (M.realParam .weight w)) (fun _ => True) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (M.realParam .weight w)) / ((1 : ℝ) + (M.realParam .weight w)))))

-- **Survey optimality**: the measure `time` of the variant "Line, weighted evacuation of two face-to-face robots" is gap.  Constant gap: only the wireless lower bound is known.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Lower bounds for weighted evacuation of two face-to-face robots on the line [Georgiou2023WeightedLine].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_weighted_f2f

end evacuation

end Claims
