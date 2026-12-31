module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `inftri_fsync_visit` of the family `exploration-luminous`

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

section inftri_fsync_visit
-- Variant "Infinite triangular grid, FSYNC, eventual visit, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = visit, memory = lights, network = infinite-triangular, scheduler = fsync. -/
def assumptions_inftri_fsync_visit : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "visit"), ("memory", "lights"), ("network", "infinite-triangular"), ("scheduler", "fsync")]

/-- **Survey result [Babicky2026Infinite]** (role "best"), on the variant "Infinite triangular grid, FSYNC, eventual visit, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = visit, memory = lights, network = infinite-triangular, scheduler = fsync: 5 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: fixed colours: no robot ever changes its colour; collision-free: no two robots ever share a node or swap along an edge; self-inconsistent robots: the adversary may rotate and mirror each snapshot differently in every round (no compass, no chirality); opaque robots: a robot does not see the nodes directly behind another robot; a designated initial configuration: a leader $L$, a follower $F$ and three beacons $B$.  Introductory and current best (algorithm $A^{\\triangle}_3$, Theorem 4, proof in Appendix B.3): the leader–follower pair walks the sides of ever larger triangles and pushes each beacon outward. Well-defined: the execution is unique and uses no ambiguous rule. -/
def obligation_Babicky2026Infinite_inftri_fsync_visit_0 (M : Model) (hassumptions : M.assumptions = assumptions_inftri_fsync_visit) : Prop :=
  Claim M (Bound.atMost (fun _ => 5)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Babicky2026Infinite]** (role "other"), on the variant "Infinite triangular grid, FSYNC, eventual visit, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = visit, memory = lights, network = infinite-triangular, scheduler = fsync: 6 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: fixed colours: no robot ever changes its colour; collision-free: no two robots ever share a node or swap along an edge; self-inconsistent robots: the adversary may rotate and mirror each snapshot differently in every round (no compass, no chirality); opaque robots: a robot does not see the nodes directly behind another robot.  Algorithm $A^{\\triangle}_2$ (Theorem 3): one robot more, one colour fewer; well-defined. -/
def obligation_Babicky2026Infinite_inftri_fsync_visit_1 (M : Model) (hassumptions : M.assumptions = assumptions_inftri_fsync_visit) : Prop :=
  Claim M (Bound.atMost (fun _ => 6)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Babicky2026Infinite]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: at most four robots, any number of colours and any visibility range $\\varphi$ (Theorem 1).
-- The precondition: a single adversary suffices: a robot that sees no other robot is made to move back and forth along one edge, so a group that stays isolated never leaves a strip of finite width.
-- The precondition: extends the square-grid argument of [Bramas2021Infinite] (Theorem 3), which needs only that the grid is periodic and that finitely many strips never cover it; given as a proof sketch.
def obligation_lb_Babicky2026Infinite_inftri_fsync_visit_0 (M : Model) (hassumptions : M.assumptions = assumptions_inftri_fsync_visit) : Prop :=
  Needs M (fun alg _ => M.agents alg) 5

/-- **Survey optimality**: the measure `agents` of the variant "Infinite triangular grid, FSYNC, eventual visit, $\\varphi = 1$" is tight.  Five robots. -/
def obligation_optimal_agents_inftri_fsync_visit (M : Model) (hassumptions : M.assumptions = assumptions_inftri_fsync_visit) : Prop :=
  AgentComplexityIs M 5

-- **Survey optimality**: the measure `colours` of the variant "Infinite triangular grid, FSYNC, eventual visit, $\\varphi = 1$" is unknown.  No colour lower bound; whether one colour suffices with $\\varphi = 1$ is open [Babicky2026Infinite].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can oblivious robots of a single colour explore the infinite triangular grid with $\\varphi = 1$ [Babicky2026Infinite]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Is there a perpetual version (every node of the infinite triangular grid visited infinitely often), as on the square grid [Bramas2020Poleless] [Babicky2026Infinite]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: With five robots and $\\varphi = 1$, are three colours necessary?
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end inftri_fsync_visit

end exploration_luminous

end Claims
