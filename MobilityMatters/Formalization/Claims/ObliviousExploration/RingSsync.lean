module

public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.RingScopes

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_ssync` of the family `oblivious-exploration`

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

section ring_ssync
-- Variant "Rings, SSYNC, terminating".

/-- The variant's assumptions, as the survey records them: algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = ssync, topology = ring. -/
def assumptions_ring_ssync : Assumptions :=
  [("algorithm", "deterministic"), ("direction", "undirected"), ("dynamics", "static"), ("goal", "terminating"), ("scheduler", "ssync"), ("topology", "ring")]

/-- **Survey result [Lamani2010Ring]** (role "best"), on the variant "Rings, SSYNC, terminating", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = ssync, topology = ring: 4 agents, memory -, time -.  Conditions the survey records for this result: odd $n > 7$; every initial configuration without towers.  Algorithm Exploration-odd, in the appendix of the arXiv version (Lemma 14); [Ilcinkas2019Exploration] also cites it from there. Introductory and current best. Whether the appendix is in the SIROCCO 2010 version is not known (not read). -/
-- Restated by review (hub task 99, coordinator ruling of 25 Nov 2026, C1); STATED ONLY.
-- [Lamani2010Ring] (arXiv 0910.0832 v1) Appendix A, pdf p.14, and Algorithm 5, p.15: one
-- deterministic protocol, Exploration-odd, explores with exactly four robots every ring of odd
-- size n > 7 in the ATOM (SSYNC) model, from every initial configuration without towers (Phase 1
-- "from any initial towerless configuration"); Lemma 13 (pp.22-23) gives coverage and Lemma 14
-- (p.23) termination.  The class is the source's (`ClaimTOn`, rings of odd size > 7).  The
-- generated reading over every ring is false: Lemma 1 (p.4) of the source rules out four robots
-- on even rings, and in the Lean model every admitted team of 1-4 robots divides 12 and fails on
-- the 12-node ring (`GeneratedRing.lb_lamani_ring_ssync`, row 10).  `atMost 4` keeps the shape of
-- the sibling `ring` row; with the PROVED Devismes row (k <= 3 fails) it is equivalent to exactly
-- four robots here.  The model (tower-free starts, fair SSYNC atomic rounds, exact-count views,
-- robots that know n) is stronger than the source, so the source's algorithm is admitted.
def obligation_Lamani2010Ring_ring_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  ClaimTOn M (fun w => Odd (M.size w) ∧ 7 < M.size w) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Devismes2013Probabilistic]** on the measure `agents`: at least 4.  Bottleneck: memory.   -/
-- The precondition: $k \\le 3$, every $n > k$, even for probabilistic algorithms (Corollary 2 of the 2009 report).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 4` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: on a ring of at most as many nodes as robots a start that covers every node is explored at once ("every $n > k$"), so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "4"; preconditions "$k \\le 3$, every $n > k$, even for probabilistic algorithms (Corollary 2 of the 2009 report)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Devismes2013Probabilistic_ring_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Lamani2010Ring]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: even $n$, $k = 4$ (Lemma 1).
-- The precondition: initial configuration with two axes of symmetry.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 5` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the bound of [Lamani2010Ring] (Lemma 1) is for the even rings, from a start with two axes of symmetry; four robots explore the odd rings (the variant's result), so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "5"; preconditions "even $n$, $k = 4$ (Lemma 1)"; "initial configuration with two axes of symmetry".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Lamani2010Ring_ring_ssync_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Flocchini2013Ring]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k$ divides $n$, $k < n$ (Lemma 2.1).
-- The precondition: initial configuration: the $k$ robots evenly spaced.
-- The precondition: holds even under FSYNC.
-- Reviewed fixed-parameter impossibility: forall n>=3 and positive k<n dividing n.
-- Fix size and team before solver quantification; the hard start is evenly spaced.
-- The native proof includes spacing two: stay fails coverage, movement fails stopping.
-- ASYNC and SSYNC records refer to the same source mathematical result.
def obligation_lb_Flocchini2013Ring_ring_ssync_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  DivisibilityRingQuestion M

/-- **Survey lower bound [Flocchini2013Ring]** on the measure `agents`: at least \\Omega(\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: for infinitely many $n$ (Theorem 4.1); consequence of the $k \\mid n$ impossibility, which holds even under FSYNC.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `NeedsOmegaEach M (fun alg _ => M.agents alg) (fun w => Nat.log2 (M.size w))` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's bound holds "for infinitely many $n$" (the rings of `lcm(1, …, m)` nodes, [Flocchini2013Ring], Theorem 4.1); the per-instance reading on every ring is false (seventeen robots explore every prime ring of more than seventeen nodes); the faithful shape is the Framework's `NeedsOmegaOften`: on infinitely many rings, of unbounded size, every algorithm below the bound fails.
-- The survey's record: bound "\\Omega(\\log n)"; preconditions "for infinitely many $n$ (Theorem 4.1); consequence of the $k \\mid n$ impossibility, which holds even under FSYNC".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Flocchini2013Ring_ring_ssync_3 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  NeedsOmegaOften M (fun alg _ => M.agents alg) (fun w => Nat.log2 (M.size w))

-- **Survey optimality**: the measure `agents` of the variant "Rings, SSYNC, terminating" is tight.  Worst case over $n$: $\\Theta(\\log n)$, as in the ASYNC setting. For a given $n$: exactly four for odd $n > 7$; exactly five for even $n$ not a multiple of 5 (the ASYNC algorithm of [Lamani2010Ring]); for $10 \\mid n$ at least six, against the least $k \\ge 17$ co-prime with $n$ [Flocchini2013Ring].
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Rings, SSYNC, terminating" is unknown.  Moves of the four-robot SSYNC algorithm are not analysed; $\\Omega(n)$ moves are needed, and five robots use $O(n)$ moves when $n$ is not a multiple of 5 [Lamani2010Ring].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: What is the minimum number of robots under SSYNC when $n$ is a multiple of 10 (four and five robots are impossible)? This is the SSYNC case of the characterisation of solvable pairs $(n, k)$ asked for in [Flocchini2013Ring]. -/
-- Reviewed (12 Nov 2026, `OPEN_INSTANCE_CLASS` of `scripts/formalize.py`): the survey asks for the least team on the rings whose size is a multiple of 10.
-- The least team on that class of instances ("when $n$ is a multiple of 10"); it counts only with an
-- explicit value (AGENTS.md).
def open_ring_ssync_oblivious_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  ∃ c, AgentComplexityIsOn M (fun w => 10 ∣ M.size w) c

end ring_ssync

end oblivious_exploration

end Claims
