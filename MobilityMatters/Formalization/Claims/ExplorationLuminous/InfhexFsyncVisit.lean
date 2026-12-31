module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `infhex_fsync_visit` of the family `exploration-luminous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationLuminous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_luminous
-- The survey's problem `exploration-luminous`: Exploration by luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section infhex_fsync_visit
-- Variant "Infinite hexagonal grid, FSYNC, eventual visit, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = visit, memory = lights, network = infinite-hexagonal, scheduler = fsync. -/
def assumptions_infhex_fsync_visit : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "visit"), ("memory", "lights"), ("network", "infinite-hexagonal"), ("scheduler", "fsync")]

/-- **Survey result [Babicky2026Infinite]** (role "best"), on the variant "Infinite hexagonal grid, FSYNC, eventual visit, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = visit, memory = lights, network = infinite-hexagonal, scheduler = fsync: 12 agents, 4 colours, memory -, time -.  Conditions the survey records for this result: collision-free: no two robots ever share a node or swap along an edge; self-inconsistent robots: the adversary may rotate and mirror each snapshot differently in every round (no compass, no chirality); opaque robots: a robot does not see the nodes directly behind another robot; colours change during the execution; uses ambiguous rules: it explores whatever the adversary chooses.  Introductory and current best (algorithm $A^{\\text{hex}}_3$, Theorem 7): a moving group spirals around six beacons. -/
def obligation_Babicky2026Infinite_infhex_fsync_visit_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_fsync_visit) : Prop :=
  Claim M (Bound.atMost (fun _ => 12)) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Babicky2026Infinite]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: at most four robots, any number of colours and any visibility range $\\varphi$ (Theorem 1).
-- The precondition: a single adversary suffices: a robot that sees no other robot is made to move back and forth along one edge, so a group that stays isolated never leaves a strip of finite width.
-- The precondition: extends the square-grid argument of [Bramas2021Infinite] (Theorem 3), which needs only that the grid is periodic and that finitely many strips never cover it; given as a proof sketch.
def obligation_lb_Babicky2026Infinite_infhex_fsync_visit_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_fsync_visit) : Prop :=
  Needs M (fun alg _ => M.agents alg) 5

-- **Survey optimality**: the measure `agents` of the variant "Infinite hexagonal grid, FSYNC, eventual visit, $\\varphi = 1$" is tight.  Between five and twelve robots.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Infinite hexagonal grid, FSYNC, eventual visit, $\\varphi = 1$" is unknown.  No colour lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: How many robots, between five and twelve, explore the infinite hexagonal grid with $\\varphi = 1$? Can three beacons replace six [Babicky2026Infinite]? -/
-- The question asks for the number of agents; the Framework has no shape
-- for it, so the question is stated as the existence of the number.
def open_infhex_fsync_visit_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_fsync_visit) : Prop :=
  ∃ c, AgentComplexityIs M c

end infhex_fsync_visit

end exploration_luminous

end Claims
