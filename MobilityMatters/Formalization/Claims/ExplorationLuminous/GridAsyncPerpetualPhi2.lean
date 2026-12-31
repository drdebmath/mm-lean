module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_async_perpetual_phi2` of the family `exploration-luminous`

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

section grid_async_perpetual_phi2
-- Variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async, visibility = phi-2. -/
def assumptions_grid_async_perpetual_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "grid"), ("scheduler", "async"), ("visibility", "phi-2")]

/-- **Survey result [Bramas2026AsyncGrid]** (role "best"), on the variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async, visibility = phi-2: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; transparent robots (no opacity); initial L-shape coloured A, A, B.  Introductory and current best (algorithm $A_2$). -/
def obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Rauch2021Chirality]** on the measure `agents`: at least 3.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots without chirality, any finite number of colours, under FSYNC (hence ASYNC).
-- The precondition: stated for every finite $\\varphi$ in the contributions of [Rauch2021Chirality] and in [Bramas2026AsyncGrid], but the proof of Theorem 1 of [Rauch2021Chirality] assumes $\\varphi = 1$; for $\\varphi \\ge 2$ the proved bound is two (one robot fails for every $\\varphi$ even with chirality [Bramas2023Chirality]).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the argument is the adversary's choice of a large enough grid ("on a large enough grid", "grids of at least 9 × 9 nodes"), and two robots meet the goal on the grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's; the survey notes that for `φ ≥ 2` the proved bound is two.
-- The survey's record: bound "3"; preconditions "two robots without chirality, any finite number of colours, under FSYNC (hence ASYNC)"; "stated for every finite $\\varphi$ in the contributions of [Rauch2021Chirality] and in [Bramas2026AsyncGrid], but the proof of Theorem 1 of [Rauch2021Chirality] assumes $\\varphi = 1$; for $\\varphi \\ge 2$ the proved bound is two (one robot fails for every $\\varphi$ even with chirality [Bramas2023Chirality])".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Rauch2021Chirality_grid_async_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bramas2026AsyncGrid]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: three oblivious robots, $\\varphi = 2$ (Theorem 3).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly.
-- The survey's record: bound "2"; preconditions "three oblivious robots, $\\varphi = 2$ (Theorem 3)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 2$" is tight.  Three, if the two-robot impossibility holds for $\\varphi \\ge 2$ as [Rauch2021Chirality] and [Bramas2026AsyncGrid] state; the published proof covers $\\varphi = 1$, so the proved range is two to three.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Survey optimality**: the measure `colours` of the variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 2$" is tight.  Two, for three robots. -/
-- The survey's note gives the number of colours for a team of 3 robots
-- ("Two, for three robots"), so the tightness is stated for that team: 3 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_grid_async_perpetual_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_phi2) : Prop :=
  Claim M (Bound.exact 3) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Open question of the survey**: Is there an optimal ASYNC algorithm (three robots, $\\varphi = 2$, no chirality) for opaque robots? Posed in [Bramas2026AsyncGrid].
-- Not stated (hub task 241, coordinator ruling of 22 Nov 2026): the question is about opaque
-- robots ([Bramas2026AsyncGrid] Sect. 5, p. 15: "our second algorithm assumes that a robot
-- can see another robot even if it is behind a third one (i.e., we do not assume opacity)
-- ... designing an optimal algorithm that works in this case is a challenging open
-- problem"), while the model is transparent (`opacity := .transparent`; GridEgo reads no
-- opacity), so no graphrobots model expresses it.  The generic reading `Question M
-- (atMost 3) finite finite finite` contradicts the variant's result row (A2: 3 robots,
-- 2 colours, Theorem 5, p. 13).

-- **Open question of the survey**: Can two robots without chirality explore a grid perpetually with $\\varphi \\ge 2$ under FSYNC? [Rauch2021Chirality] state that they cannot for every finite $\\varphi$, but prove it for $\\varphi = 1$.
-- Not stated (hub task 241, coordinator ruling of 22 Nov 2026): the question is about FSYNC
-- ([Rauch2021Chirality] contribution, p. 97, "under any finite visibility range"; Theorem 1,
-- p. 103, proved for visibility range 1 only), while the variant is ASYNC (read as fair SSYNC,
-- engine finding GR-async).  The generic reading `Question M (atMost 2) finite finite finite`
-- is a different question: a negative FSYNC answer implies it, a positive one does not decide
-- it; in this model it is also the same proposition as the variant's agents lower bound
-- (`QuestionOn M True`, designated start).  No FSYNC variant with visibility >= 2 and no
-- chirality exists in the family (survey-data batch).

end grid_async_perpetual_phi2

end exploration_luminous

end Claims
