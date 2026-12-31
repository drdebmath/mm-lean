module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_f2f` of the family `evacuation`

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

section line_f2f
-- Variant "Line, any number of face-to-face robots".

/-- The variant's assumptions, as the survey records them: domain = line, faults = none, speeds = equal. -/
def assumptions_line_f2f : Assumptions :=
  [("domain", "line"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [BaezaYates1995Parallel]** (role "introductory"), on the variant "Line, any number of face-to-face robots", under the assumptions domain = line, faults = none, speeds = equal: - agents, memory -, time 9.  Section 2.2: two robots that cannot communicate wait half the time (equivalently, search at speed $1/3$); the finder goes back, meets the other and both return to the exit, in time $9d$, \"the same time as one robot\". No lower bound is claimed for two robots. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 9.
def obligation_BaezaYates1995Parallel_line_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (9))

/-- **Survey result [Chrobak2015GroupSearch]** (role "best"), on the variant "Line, any number of face-to-face robots", under the assumptions domain = line, faults = none, speeds = equal: - agents, memory -, time 9.  Each robot runs the doubling strategy, the finder waiting at the exit, or two robots search in opposite directions at speed $1/3$ and the finder catches the other (Section 2.2); with the lower bound of Theorem 3 this shows that $9d$ is optimal for any number of robots. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 9.
def obligation_Chrobak2015GroupSearch_line_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (9))

/-- **Survey lower bound [Bampas2019Speeds]** on the measure `time`: at least 9.  Bottleneck: unknown distance.   -/
-- The precondition: any number of robots of maximum speed at most 1.
-- The precondition: full proof of $9d-o(d)$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 9.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 9 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Bampas2019Speeds_line_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_f2f) : Prop :=
  RNeeds M (9)

/-- **Survey lower bound [Chrobak2015GroupSearch]** on the measure `time`: at least 9.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 3 and Corollary 1.
-- The precondition: any number $k \\ge 2$ of unit-speed robots that communicate only when they meet.
-- The precondition: the argument covers algorithms whose explored segment does not grow at rate exactly $1/3$; [Bampas2019Speeds] call it partial and complete it (Corollary 3.4).
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 9.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 9 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Chrobak2015GroupSearch_line_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_f2f) : Prop :=
  RNeeds M (9)

/-- **Survey optimality**: the measure `time` of the variant "Line, any number of face-to-face robots" is tight.  Exactly 9. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_f2f (M : Model) (hassumptions : M.assumptions = assumptions_line_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (9)) ∧ RNeeds M (9)

end line_f2f

end evacuation

end Claims
