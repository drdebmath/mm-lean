module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_wireless` of the family `evacuation`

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

section line_wireless
-- Variant "Line, any number of wireless robots".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, faults = none, speeds = equal. -/
def assumptions_line_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [BaezaYates1995Parallel]** (role "introductory"), on the variant "Line, any number of wireless robots", under the assumptions communication = wireless, domain = line, faults = none, speeds = equal: - agents, memory -, time 3.  Section 2.2: with instantaneous communication, two robots search in opposite directions; \"if both robots must reach the goal, the distance increases to $4D$ and the time to 3 units\" (their $D$ is $d$ here). Stated without a lower bound. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 3.
def obligation_BaezaYates1995Parallel_line_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3))

/-- **Survey result [Bampas2019Speeds]** (role "best"), on the variant "Line, any number of wireless robots", under the assumptions communication = wireless, domain = line, faults = none, speeds = equal: - agents, memory -, time 3.  Algorithm $B^*$ with $v = 1$ (Corollary 4.3): two robots move in opposite directions at unit speed, the finder calls the other, which needs $2d$ more. Further robots can move with one of the two (the catalogue's own observation, see notes). [Czyzowicz2021GroupEvacuation] attribute the bound to [Chrobak2015GroupSearch], which treats only robots that communicate when they meet; it is stated earlier by [BaezaYates1995Parallel]. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 3.
def obligation_Bampas2019Speeds_line_wireless_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3))

/-- **Survey lower bound [Czyzowicz2021GroupEvacuation]** on the measure `time`: at least 3.  Bottleneck: unknown distance.   -/
-- The precondition: Section 4 (a remark).
-- The precondition: consider the first time any robot reaches $d$ or $-d$ and put the exit at the other point.
-- The precondition: any number of robots and any communication model.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 3.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 3 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_wireless) : Prop :=
  RNeeds M (3)

/-- **Survey lower bound [Bampas2019Speeds]** on the measure `time`: at least 3.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 4.8 with equal speeds ($v = 1$).
-- The precondition: two robots.
-- The measure of this family is a **real** number, and the source proves the
-- bound for one team: it is stated for the algorithms of 2 robots (reviewed
-- table `LOWER_TEAM_TABLE`), as `RNeedsAt` on the instances of that team.
-- Reviewed: [Bampas2019Speeds] Theorem 4.8 with equal speeds (v = 1) is proved for two
-- robots (the record's precondition \"two robots\"); the row is aligned with its source's
-- scope, not weakened to fit the model: the all-teams bound 3 is the
-- [Czyzowicz2021GroupEvacuation] remark (\"a trivial lower bound of 3 ... considering the
-- first time any agent reaches location ±x\", PDF p. 13), stated by
-- obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0
def obligation_lb_Bampas2019Speeds_line_wireless_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_wireless) : Prop :=
  RNeedsAt M (fun w => M.team w) (fun w => M.team w = 2) (fun _ => 3)

/-- **Survey optimality**: the measure `time` of the variant "Line, any number of wireless robots" is tight.  Exactly 3. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_wireless (M : Model) (hassumptions : M.assumptions = assumptions_line_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (3)) ∧ RNeeds M (3)

end line_wireless

end evacuation

end Claims
