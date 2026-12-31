module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_priority_f2f` of the family `evacuation`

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

section line_priority_f2f
-- Variant "Line, priority evacuation, queen and one face-to-face servant".

/-- The variant's assumptions, as the survey records them: communication = f2f, domain = line, faults = none, goal = queen, robots = two, speeds = equal. -/
def assumptions_line_priority_f2f : Assumptions :=
  [("communication", "f2f"), ("domain", "line"), ("faults", "none"), ("goal", "queen"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2023WeightedLine]** (role "best"), on the variant "Line, priority evacuation, queen and one face-to-face servant", under the assumptions communication = f2f, domain = line, faults = none, goal = queen, robots = two, speeds = equal: - agents, memory -, time 2+\\sqrt5.  Introductory and current best (Theorem 6.2): the queen walks one way at unit speed, the servant the other way at speed $\\sqrt5-2$; a servant that finds the exit catches the queen and brings her back. If the servant must also reach the exit, $6.60258$ (Theorem 6.1). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (2 + Real.sqrt (5)).
def obligation_Georgiou2023WeightedLine_line_priority_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_priority_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (2 + Real.sqrt (5)))

-- **Survey optimality**: the measure `time` of the variant "Line, priority evacuation, queen and one face-to-face servant" is unknown.  No lower bound is known.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: A lower bound for priority evacuation of a queen and one face-to-face servant on the line.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_priority_f2f

end evacuation

end Claims
