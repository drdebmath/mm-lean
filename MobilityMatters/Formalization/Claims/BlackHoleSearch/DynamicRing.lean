module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_ring
-- Variant "Dynamic rings".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = 1-interval, faults = none, marking = tokens, timing = sync, topology = ring. -/
def assumptions_dynamic_ring : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("marking", "tokens"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [DiLuna2025DynamicBHS]** (role "best"), on the variant "Dynamic rings", under the assumptions appearance = initial, direction = undirected, dynamics = 1-interval, faults = none, marking = tokens, timing = sync, topology = ring: 3 agents, memory -, time O(n^{1.5}).  Conditions the survey records for this result: co-located start, pebbles.  Introductory and current best; with face-to-face communication or vision $\\Theta(n^2)$. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_DiLuna2025DynamicBHS_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.sqrt ((M.size w ^ 3))))

/-- **Survey lower bound [DiLuna2025DynamicBHS]** on the measure `agents`: at least 3.  Bottleneck: adversarial edge changes.   -/
-- The precondition: fewer agents fail even when co-located with whiteboards and identifiers.
-- The precondition: $n$ must be known.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: Theorem 2 of [DiLuna2025DynamicBHS] is for the rings of more than three nodes; the per-instance reading claims the bound on every ring, the small ones included, and on a ring whose only non-home nodes are two a survivor locates the black hole by elimination.
-- The survey's record: bound "3"; preconditions "fewer agents fail even when co-located with whiteboards and identifiers"; "$n$ must be known".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [DiLuna2025DynamicBHS]** on the measure `time`: at least \\Omega(n^{1.5}).  Bottleneck: adversarial edge changes.   -/
-- The precondition: co-located agents, whiteboards.
-- The precondition: three agents.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms (fun alg => M.agents alg = 3)`, the programs of the class only.
-- The class: the three-agent programs ([DiLuna2025DynamicBHS] Theorem 11, p. 12); non-vacuous by the three-agent solver of Theorem 17 (p. 20), once the variant has a model (1-interval dynamics not assembled).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  NeedsOmegaTime (M.onPrograms (fun alg => M.agents alg = 3)) (fun w => Nat.sqrt ((M.size w ^ 3)))

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic rings" is tight.  Three. -/
def obligation_optimal_agents_dynamic_ring (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  AgentComplexityIs M 3

/-- **Survey optimality**: the measure `time` of the variant "Dynamic rings" is tight.  $\\Theta(n^{1.5})$. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the lower half of the obligation is stated over `M.onPrograms (fun alg => M.agents alg = 3)`, the programs of the class only.
-- The class: the three-agent programs, as for the lower bound of the variant ([DiLuna2025DynamicBHS] Theorem 18, p. 20); the upper half keeps every program of at most three agents.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_optimal_time_dynamic_ring (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.sqrt ((M.size w ^ 3)))) ∧ NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg = 3)) (fun w => Nat.sqrt ((M.size w ^ 3)))

end dynamic_ring

end black_hole_search

end Claims
