module

public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.RingSizeClasses
public import MobilityMatters.Formalization.RingScopes

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring` of the family `oblivious-exploration`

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

section ring
-- Variant "Rings, ASYNC, terminating".

/-- The variant's assumptions, as the survey records them: algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = async, topology = ring. -/
def assumptions_ring : Assumptions :=
  [("algorithm", "deterministic"), ("direction", "undirected"), ("dynamics", "static"), ("goal", "terminating"), ("scheduler", "async"), ("topology", "ring")]

/-- **Survey result [Flocchini2013Ring]** (role "introductory"), on the variant "Rings, ASYNC, terminating", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = async, topology = ring: O(\\log n) agents, memory -, time -.  Conditions the survey records for this result: $17 \\le k < n$ and $\\gcd(n, k) = 1$ (Theorem 3.4); every initial configuration without towers.  Theorem 4.1: taking the least $k \\ge 17$ co-prime with $n$ gives $O(\\log n)$ robots for every $n$; for prime $n > 17$, 17 robots suffice. Moves are not analysed. -/
-- Restated by review (hub task 297, ruling of 22 Nov 2026, (2)); STATED ONLY.
-- [Flocchini2013Ring] (Algorithmica 65(3), 2013; numbering of the survey) Thm 3.4 (pdf p.19;
-- OPODIS 2007 Theorem 2, pdf p.13): k >= 17 robots with gcd(n, k) = 1 and k < n explore the
-- n-node ring from every start without towers; Thm 4.1 part 1 (pdf p.20; OPODIS Theorem 3 part 1,
-- pdf p.14): rho(n) in O(log n), taking the least k >= 17 coprime with n.  rho(n) is per ring
-- size (OPODIS pdf p.3: "the minimum number rho(n) of robots that can explore a ring of size
-- n"), so both parts are stated per (n, k) (`TeamSolvesAt`, `Formalization/RingSizeClasses.lean`),
-- the team bound as `Bound.teamIn` reads it (k <= C * log2 n + C).  The generated reading
-- `ClaimT M (bigO log2 n) ...` asks one team for every ring: refuted in the Lean model for a shape
-- reason (one program has one team; n = k * 2^(k+1)), argued from abstract scratch lemmas of hub
-- task 297, not library; the source is not contradicted.  The model's strong multiplicity and
-- fair atomic rounds (GR-async) are stronger than the source's weak multiplicity and CORDA, so
-- the source's algorithm is admitted.
def obligation_Flocchini2013Ring_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  (∀ n k : ℕ, 17 ≤ k → k < n → Nat.Coprime n k → TeamSolvesAt M n k) ∧ ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, 0 < k ∧ k ≤ C * Nat.log2 n + C ∧ TeamSolvesAt M n k

/-- **Survey result [Lamani2010Ring]** (role "best"), on the variant "Rings, ASYNC, terminating", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = async, topology = ring: 5 agents, memory -, time O(n).  Conditions the survey records for this result: $\\gcd(n, 5) = 1$; every initial configuration without towers.  Introductory and current best for five robots; $O(n)$ moves, which is optimal. Read in the arXiv version (October 2009); the SIROCCO 2010 version was not read. -/
-- Restated by review (hub task 297, ruling of 22 Nov 2026, (4)); STATED ONLY.
-- [Lamani2010Ring] (arXiv v1, October 2009) abstract, pdf p.1: "five robots are sufficient for
-- any n that is coprime with five", from every start without towers (pdf p.4, printed 3).  The
-- agents part is stated on the source's class, the rings of size coprime with 5 (`ClaimTOn`);
-- the generated reading over every ring is refuted in the Lean model for a shape reason (a
-- program of at most five robots fails on a ring whose size its team divides, [Flocchini2013Ring]
-- Lemma 2.1), argued from abstract scratch lemmas of hub task 297, not library; the source is not
-- contradicted.  The O(n) moves are NOT STATED: the model has no move measure (its time is 0,
-- `RingWholeView`); the move measure is a coordinator follow-up.
def obligation_Lamani2010Ring_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ClaimTOn M (fun w => Nat.Coprime (M.size w) 5) (Bound.atMost (fun _ => 5)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Devismes2013Probabilistic]** on the measure `agents`: at least 4.  Bottleneck: memory.   -/
-- The precondition: $k \\le 3$ and every $n > k$ (Corollary 2 of the 2009 report).
-- The precondition: holds for probabilistic algorithms too.
-- The precondition: proved under SSYNC, so it holds under ASYNC; a sequential scheduler suffices except for $k = 3$, $n = 4$, settled by enumerating all protocols (Theorem 2).
-- The precondition: an execution must pass through at least $n - k + 1$ pairwise distinguishable configurations that contain a tower of fewer than $k$ robots (Corollary 1); three robots have only $\\lfloor n/2 \\rfloor$ such configurations (Lemma 5).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 4` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: on a ring of at most as many nodes as robots a start that covers every node is explored at once ("every $n > k$"), so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "4"; preconditions "$k \\le 3$ and every $n > k$ (Corollary 2 of the 2009 report)"; "holds for probabilistic algorithms too".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Devismes2013Probabilistic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Lamani2010Ring]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k = 4$ and even $n$, deterministic (Lemma 1).
-- The precondition: initial configuration: four robots with two axes of symmetry.
-- The precondition: proved under SSYNC: robots with the same snapshot are activated together, so the four robots act as two.
-- The precondition: for odd $n$ the bound is 4.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 5` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the bound of [Lamani2010Ring] (Lemma 1) is for the even rings, from a start with two axes of symmetry; four robots explore the odd rings (the variant's result), so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "5"; preconditions "$k = 4$ and even $n$, deterministic (Lemma 1)"; "initial configuration: four robots with two axes of symmetry".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Lamani2010Ring_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Flocchini2013Ring]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: $k$ divides $n$, $k < n$ (Lemma 2.1).
-- The precondition: initial configuration: the $k$ robots evenly spaced.
-- The precondition: holds even under FSYNC: the adversary activates all robots and sends them the same way, so every configuration is evenly spaced and none is terminal.
-- The precondition: deterministic.
-- Reviewed fixed-parameter impossibility: forall n>=3 and positive k<n dividing n.
-- Fix size and team before solver quantification; the hard start is evenly spaced.
-- The native proof includes spacing two: stay fails coverage, movement fails stopping.
-- ASYNC and SSYNC records refer to the same source mathematical result.
def obligation_lb_Flocchini2013Ring_ring_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  DivisibilityRingQuestion M

/-- **Survey lower bound [Flocchini2013Ring]** on the measure `agents`: at least \\Omega(\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: for infinitely many $n$: $n = \\mathrm{lcm}(1, \\dots, m)$, which every $k \\le m$ divides (Theorem 4.1).
-- The precondition: consequence of the $k \\mid n$ impossibility; deterministic; holds even under FSYNC.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `NeedsOmegaEach M (fun alg _ => M.agents alg) (fun w => Nat.log2 (M.size w))` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's bound holds "for infinitely many $n$" (the rings of `lcm(1, …, m)` nodes, [Flocchini2013Ring], Theorem 4.1); the per-instance reading on every ring is false (seventeen robots explore every prime ring of more than seventeen nodes); the faithful shape is the Framework's `NeedsOmegaOften`: on infinitely many rings, of unbounded size, every algorithm below the bound fails.
-- The survey's record: bound "\\Omega(\\log n)"; preconditions "for infinitely many $n$: $n = \\mathrm{lcm}(1, \\dots, m)$, which every $k \\le m$ divides (Theorem 4.1)"; "consequence of the $k \\mid n$ impossibility; deterministic; holds even under FSYNC".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Flocchini2013Ring_ring_3 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  NeedsOmegaOften M (fun alg _ => M.agents alg) (fun w => Nat.log2 (M.size w))

-- **Survey lower bound [Lamani2010Ring]** on the measure `time`: at least \\Omega(n).  Bottleneck: every node visited.  
-- Not stated (hub task 297, ruling of 22 Nov 2026, (5)): the model has no move measure.
-- [Lamani2010Ring] pdf p.2: "the total number of robot moves is upper bounded by O(n), which is
-- trivially optimal": the bound is on moves.  The ring model's time is 0 and it has no moves
-- (`RingWholeView`; the move measure is a coordinator follow-up), and the previous shape
-- `NeedsOmegaTime M (fun w => M.size w)` asks its bound of every solver without the guard
-- (some admitted instance): it is false over `model_ring`, the program with no robot admitting
-- nothing (`GeneratedRingUpper.lamani_time_shape_diagnostic`, on the old shape written out).
-- A later statement: per (n, k), every solver makes at least n - k moves (`M.onMoves`, guarded).

-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, terminating" is tight.  Tight only in the worst case over $n$: $\\Theta(\\log n)$ [Flocchini2013Ring]. For a given $n$: exactly 5 when $n$ is even and not a multiple of 5; 4 or 5 when $n$ is odd and not a multiple of 5 (gap of one robot); for multiples of 5 (five robots impossible) the best algorithm uses the least $k \\ge 17$ co-prime with $n$, against at least 4 robots (at least 6 when $10 \\mid n$).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Rings, ASYNC, terminating" is tight.  $\\Theta(n)$ moves with five robots; moves of the $k \\ge 17$ algorithm are not analysed.
-- Not stated (hub task 297, ruling of 22 Nov 2026, (5)): the model has no move measure.
-- Theta(n) moves with five robots ([Lamani2010Ring] abstract and pdf p.2) is a bound on moves;
-- the ring model's time is 0 and it has no moves (`RingWholeView`; coordinator follow-up).  The
-- previous shape `ThetaBoundTimeT M (atMost 5) finite finite (bigO size) size` is false over
-- `model_ring`: its upper half asks five robots on every ring (refuted for a shape reason, as the
-- restated [Lamani2010Ring] row), its lower half has no guard
-- (`GeneratedRingUpper.optimal_time_shape_diagnostic`, on the old shape written out).  A later
-- statement: `ThetaBoundTimeTOn` on the rings of size coprime with 5, over `M.onMoves`, guarded.

-- **Open question of the survey**: Can four robots explore and stop on every ring of odd size $n$ under ASYNC? Four suffice under SSYNC for odd $n > 7$; the question is posed in [Lamani2010Ring].
-- OPEN, NOT STATED (engine ASYNC = fair atomic rounds, GR-async; the question is about CORDA).
-- Hub task 297, ruling of 22 Nov 2026, (6).  [Lamani2010Ring] Conclusion item 2 (pdf p.12): "the
-- open question of designing a deterministic exploration protocol with four robots for odd sized
-- rings in the CORDA model (note that this is feasible in the ATOM model as presented in the
-- appendix)"; App. A (pdf p.14): odd n > 7.  The engine's ASYNC is ATOM, where the question is
-- answered; stale views are not modelled.  The previous reading `Question M (atMost 4) ...` over
-- every ring is trivially true in the model (a team of at most four fails on a ring whose size
-- it divides, [Flocchini2013Ring] Lemma 2.1).  `Theorems/RingOddFourAsync.lean` is the CORDA
-- artefact, unchanged.

-- **Open question of the survey**: For which pairs $(n, k)$ can $k$ robots explore an $n$-node ring [Flocchini2013Ring]? In particular, is exploration impossible whenever $\\gcd(n, k) > 1$ and $k < n$, as conjectured in [Lamani2010Ring]? Impossibility is proved only when $k$ divides $n$ [Flocchini2013Ring], and for $k = 4$ with even $n$ [Lamani2010Ring].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: What is the minimum number of robots when $n$ is a multiple of 5? From model checking on rings of fewer than 18 nodes, Bérard et al. conjecture that the algorithm of [Flocchini2013Ring] is correct for every odd $k$ with $5 \\le k < 17$ from initial configurations with at most one axis of symmetry [Berard2016Formal]; the lower bounds use more symmetric starts.
-- OPEN, NOT STATED (hub task 297, ruling of 22 Nov 2026, (7)).  The question asks, per ring size
-- n with 5 | n, for the least team; [Berard2016Formal] conjecture (pdf p.5 and p.20) from model
-- checking on rings of fewer than 18 nodes, from non-periodic starts.  The previous reading
-- `∃ c, AgentComplexityIsOn M (fun w => 5 ∣ M.size w) c` asks one team for every such ring and is
-- refuted in the Lean model for a shape reason (a k-robot program fails on n = 5 * k,
-- [Flocchini2013Ring] Lemma 2.1); the source is not contradicted.  The per-size reading
-- `∃ f, ∀ n, 5 ∣ n → LeastTeamAt M n (f n)` is settled without answering the question (for
-- n >= 18, k = n - 1 is coprime with n, so the restated [Flocchini2013Ring] row and `Nat.find`
-- give f), so the question is text only.

end ring

end oblivious_exploration

end Claims
