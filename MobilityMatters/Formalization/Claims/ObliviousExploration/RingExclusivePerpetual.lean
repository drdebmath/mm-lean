module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.SourceScopes

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_exclusive_perpetual` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ObliviousExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace oblivious_exploration
-- The survey's problem `oblivious-exploration`: Exploration by oblivious robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_exclusive_perpetual
-- Variant "Rings, ASYNC, exclusive perpetual".

/-- The variant's assumptions, as the survey records them: algorithm = deterministic, direction = undirected, dynamics = static, goal = exclusive-perpetual, scheduler = async, topology = ring. -/
def assumptions_ring_exclusive_perpetual : Assumptions :=
  [("algorithm", "deterministic"), ("direction", "undirected"), ("dynamics", "static"), ("goal", "exclusive-perpetual"), ("scheduler", "async"), ("topology", "ring")]

/-- **Survey result [Blin2010Exclusive]** (role "introductory"), on the variant "Rings, ASYNC, exclusive perpetual", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = exclusive-perpetual, scheduler = async, topology = ring: 3 agents, memory -, time -.  Conditions the survey records for this result: $n \\ge 10$, $3 \\nmid n$; every initial configuration without towers.  Not correct as published: model checking found a collision under ASYNC for $n = 10$ [Berard2016Formal], also found by Doan, Bonnet and Ogata [Doan2017Perpetual] (as reported by [Ilcinkas2019Exploration]); under FSYNC the algorithm was verified collision-free for $n > 10$ [Sangnier2020Verification]. Read in the 2010 research report; the DISC 2010 version was not read. -/
-- The source assumes n ≥ 10 and 3 ∤ n; the guard requires an admitted
-- instance in that class. The class is the binding's BerardRing.
-- Read on the admitted instances (`ClaimTOn`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_Blin2010Exclusive_ring_exclusive_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  ClaimTOn M (fun w => 10 ≤ M.size w ∧ ¬ 3 ∣ M.size w) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Berard2016Formal]** (role "best"), on the variant "Rings, ASYNC, exclusive perpetual", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = exclusive-perpetual, scheduler = async, topology = ring: 3 agents, memory -, time -.  Conditions the survey records for this result: $n \\ge 10$, $\\gcd(n, 3) = 1$; every initial configuration without towers.  Corrects rule RC5 of [Blin2010Exclusive]; model-checked under ASYNC for $n \\in \\{10, 11, 13, 14, 16\\}$ and proved for every such $n$ (Theorems 2 and 3: from a legitimate configuration the ring is explored perpetually, and a legitimate configuration is always reached). The inductive proof was read for its statements only. -/
-- The source assumes n ≥ 10 and 3 ∤ n; the guard requires an admitted
-- instance in that class. The class is the binding's BerardRing.
-- Read on the admitted instances (`ClaimTOn`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_Berard2016Formal_ring_exclusive_perpetual_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  ClaimTOn M (fun w => 10 ≤ M.size w ∧ ¬ 3 ∣ M.size w) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [DAngelo2015Unified]** (role "other"), on the variant "Rings, ASYNC, exclusive perpetual", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = exclusive-perpetual, scheduler = async, topology = ring: 5 \\le k \\le n - 3 agents, memory -, time -.  Conditions the survey records for this result: rigid initial configuration (no non-trivial symmetry), without towers; $n \\ge 10$, $(k, n) \\ne (5, 10)$.  Theorems 6 and 7: the same algorithm also clears the ring perpetually (graph searching). Large teams are possible from rigid starts, so the impossibilities for $k \\ge n - 4$ in [Blin2010Exclusive] come from symmetric starts. -/
-- The bound(s) agents 5 \le k \le n - 3 could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_DAngelo2015Unified_ring_exclusive_perpetual_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Blin2010Exclusive]** on the measure `agents`: at least 3.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k \\le 2$, $n \\ge 3$: one robot (Lemma 12) and two robots (Corollary 1) in the 2010 report.
-- The precondition: a single robot always has a symmetric snapshot, so the adversary moves it back and forth between two nodes.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: "$n \\ge 3$": a single robot that moves back and forth explores the ring of two nodes perpetually and exclusively, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "$k \\le 2$, $n \\ge 3$: one robot (Lemma 12) and two robots (Corollary 1) in the 2010 report"; "a single robot always has a symmetric snapshot, so the adversary moves it back and forth between two nodes".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Blin2010Exclusive]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k = 3$ and $n < 10$ (Theorem 1); in the 2010 report the proof is given for $n = 4, 5$, the cases $n = 7, 8$ are omitted, and $n = 3, 6, 9$ are referred to the $k \\mid n$ case.
-- The precondition: $(n - k) \\mid n$ with $n - k > 2$ (evenly spaced empty nodes, Lemma 5), and $k \\in \\{n - 4, n - 3, n - 2\\}$ from specific symmetric starts (Lemmas 4, 6, 7).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.agents alg = 3 ∧ M.size w < 10) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the impossibilities of [Blin2010Exclusive] for three robots on the rings of fewer than ten nodes are from specific starts ("$n = 3, 6, 9$ are referred to the $k \\mid n$ case", the evenly spaced start; "from specific symmetric starts"), so the per-instance reading (every start) is not the survey's claim; the class is the rings of fewer than ten nodes, the team three.
-- The survey's record: bound "\\text{impossible}"; preconditions "$k = 3$ and $n < 10$ (Theorem 1); in the 2010 report the proof is given for $n = 4, 5$, the cases $n = 7, 8$ are omitted, and $n = 3, 6, 9$ are referred to the $k \\mid n$ case"; "$(n - k) \\mid n$ with $n - k > 2$ (evenly spaced empty nodes, Lemma 5), and $k \\in \\{n - 4, n - 3, n - 2\\}$ from specific symmetric starts (Lemmas 4, 6, 7)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  QuestionOn M (fun w => M.size w < 10) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Ilcinkas2019Exploration]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k$ divides $n$ and $k < n/2$, $n \\ge 3$ (Lemma 1 of the survey, inspired by Lemma 2.1 of [Flocchini2013Ring]).
-- The precondition: initial configuration: the $k$ robots evenly spaced.
-- The precondition: holds even under FSYNC, with global strong multiplicity detection and for robots with memory; deterministic.
-- Reviewed fixed-parameter impossibility: forall n>=3 and k>0, k divides n and 2*k<n.
-- Size and team are fixed before solver quantification; an allowed hard start defeats each program.
-- The native proof also establishes the recorded private-memory strengthening separately.
-- This generated export is the same certified source result, not an additional result.
def obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  PeriodicRingQuestion M

-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, exclusive perpetual" is tight.  Three, for $n \\ge 10$ with $3 \\nmid n$ (two robots never suffice). Three robots are impossible for $n < 10$ (claimed; proofs for $n = 7, 8$ omitted in the report read) and for $3 \\mid n$ when $n > 6$ (Lemma 1 of [Ilcinkas2019Exploration]).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Rings, ASYNC, exclusive perpetual" is unknown.  Not a measure of perpetual exploration in these papers; no bound on the time between visits is catalogued.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: What is the minimum number of robots for exclusive perpetual exploration of a ring whose size is a multiple of 3, from every configuration without towers? -/
-- Reviewed (12 Nov 2026, `OPEN_INSTANCE_CLASS` of `scripts/formalize.py`): the survey asks for the least team on the rings whose size is a multiple of 3; the starts without towers are already the variant's (`towerFree`).
-- The least team on that class of instances ("a ring whose size is a multiple of 3"); it counts only with an
-- explicit value (AGENTS.md).
def open_ring_exclusive_perpetual_oblivious_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  ∃ c, AgentComplexityIsOn M (fun w => 3 ∣ M.size w) c

-- **Open question of the survey**: Would coin flips help in the cases where deterministic exclusive perpetual exploration is impossible? Posed in [Blin2010Exclusive].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: What is the largest team that can explore exclusively and perpetually from every configuration without towers? [Blin2010Exclusive] claim $n - 5$ robots for odd $k \\ge 7$ with $k \\nmid n$, but an SMT check found collisions in their algorithm for 7 and 9 robots on rings of $k + 5$ nodes under FSYNC [Sangnier2020Verification].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_exclusive_perpetual

end oblivious_exploration

end Claims
