module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `infhex_oblivious_fsync_visit_phi3` of the family `exploration-luminous`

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

section infhex_oblivious_fsync_visit_phi3
-- Variant "Infinite hexagonal grid, oblivious, FSYNC, eventual visit, $\\varphi = 3$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = visit, memory = oblivious, network = infinite-hexagonal, scheduler = fsync, visibility = phi-3. -/
def assumptions_infhex_oblivious_fsync_visit_phi3 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "visit"), ("memory", "oblivious"), ("network", "infinite-hexagonal"), ("scheduler", "fsync"), ("visibility", "phi-3")]

/-- **Survey result [Babicky2026Infinite]** (role "best"), on the variant "Infinite hexagonal grid, oblivious, FSYNC, eventual visit, $\\varphi = 3$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = visit, memory = oblivious, network = infinite-hexagonal, scheduler = fsync, visibility = phi-3: 9 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: collision-free: no two robots ever share a node or swap along an edge; self-inconsistent robots: the adversary may rotate and mirror each snapshot differently in every round (no compass, no chirality); opaque robots: a robot does not see the nodes directly behind another robot; a designated initial configuration: a moving group of three robots and six beacons.  Introductory and current best (algorithm $A^{\\text{hex}}_2$, Theorems 6 and 12); well-defined. The authors remark that a visibility range of two would suffice for the moving group; the theorem is stated for $\\varphi = 3$. -/
def obligation_Babicky2026Infinite_infhex_oblivious_fsync_visit_phi3_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_oblivious_fsync_visit_phi3) : Prop :=
  Claim M (Bound.atMost (fun _ => 9)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Babicky2026Infinite]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: at most four robots, any number of colours and any visibility range $\\varphi$ (Theorem 1).
-- The precondition: a single adversary suffices: a robot that sees no other robot is made to move back and forth along one edge, so a group that stays isolated never leaves a strip of finite width.
-- The precondition: extends the square-grid argument of [Bramas2021Infinite] (Theorem 3), which needs only that the grid is periodic and that finitely many strips never cover it; given as a proof sketch.
def obligation_lb_Babicky2026Infinite_infhex_oblivious_fsync_visit_phi3_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_oblivious_fsync_visit_phi3) : Prop :=
  Needs M (fun alg _ => M.agents alg) 5

-- **Survey optimality**: the measure `agents` of the variant "Infinite hexagonal grid, oblivious, FSYNC, eventual visit, $\\varphi = 3$" is tight.  Between five and nine robots.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Survey optimality**: the measure `colours` of the variant "Infinite hexagonal grid, oblivious, FSYNC, eventual visit, $\\varphi = 3$" is tight.  One colour. -/
def obligation_optimal_colours_infhex_oblivious_fsync_visit_phi3 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_oblivious_fsync_visit_phi3) : Prop :=
  ColourComplexityIs M 1

/-- **Open question of the survey**: Do oblivious robots of one colour explore the infinite hexagonal grid with $\\varphi = 2$? -/
def open_infhex_oblivious_fsync_visit_phi3_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_infhex_oblivious_fsync_visit_phi3) : Prop :=
  Question M Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end infhex_oblivious_fsync_visit_phi3

end exploration_luminous

end Claims
