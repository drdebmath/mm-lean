module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_randomized_ssync` of the family `oblivious-exploration`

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

section ring_randomized_ssync
-- Variant "Rings, probabilistic, SSYNC, terminating".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, direction = undirected, dynamics = static, goal = terminating, scheduler = ssync, topology = ring. -/
def assumptions_ring_randomized_ssync : Assumptions :=
  [("algorithm", "randomized"), ("direction", "undirected"), ("dynamics", "static"), ("goal", "terminating"), ("scheduler", "ssync"), ("topology", "ring")]

/-- **Survey result [Devismes2013Probabilistic]** (role "best"), on the variant "Rings, probabilistic, SSYNC, terminating", under the assumptions algorithm = randomized, direction = undirected, dynamics = static, goal = terminating, scheduler = ssync, topology = ring: 4 agents, memory -, time -.  Conditions the survey records for this result: $n > 8$ (Theorem 3 of the 2009 report); every initial configuration without towers; no condition linking $n$ and $k$.  Introductory and current best. Read in INRIA report RR-6838 (2009), which calls the robots asynchronous but defines atomic cycles; the TCS 2013 version was not read. Rings of five to eight nodes are covered by [Devismes2010Small], so four probabilistic robots suffice for every $n > 4$, as Ilcinkas also reports [Ilcinkas2019Exploration]. -/
-- The source proves four robots on the rings of more than eight nodes only (INRIA report
-- RR-6838 (2009), Theorem 3, p. 23: "Algorithm 1 is a probabilistic exploration protocol for
-- 4 robots in a ring of n > 8 nodes"); [Devismes2010Small] covers 4 < n ≤ 8.  The row is
-- stated on the source's range (hub task #298).  The towerless starts (§2, p. 7) and the
-- multiplicity detection (§2, p. 5) are not stated: the variant has no generated model.
-- Possible gap in the report's proof of Lemma 7, case 4(c), printed p. 21
-- (`Theorems/RingProbabilisticTime.lean`, `trap`), with three caveats: only the 2009 report
-- was read (the survey cites the TCS 2013 article); only rule 4(c) of Algorithm 2 is
-- formalised; the trap scheduler is fair with probability 1, not on every path
-- (`trap_not_pathwise_fair`), while the paper's fairness is a predicate on computations (p. 6).
def obligation_Devismes2013Probabilistic_ring_randomized_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_randomized_ssync) : Prop :=
  ClaimOn M (fun w => 8 < M.size w) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Devismes2010Small]** (role "other"), on the variant "Rings, probabilistic, SSYNC, terminating", under the assumptions algorithm = randomized, direction = undirected, dynamics = static, goal = terminating, scheduler = ssync, topology = ring: 4 agents, memory -, time -.  Conditions the survey records for this result: $4 < n \\le 8$ (Theorem 5); every initial configuration without towers; multiplicity detection: a robot sees whether a node holds no robot, one robot or several.  The same model (atomic Look–Compute–Move cycles, oblivious anonymous robots without a common orientation), with the rings that [Devismes2013Probabilistic] leaves out; each size from 5 to 8 is checked separately. Read in the author's copy. -/
-- The source proves four robots on the rings of five to eight nodes only ([Devismes2010Small]
-- Theorem 5, p. 5: "Algorithm 1 is a probabilistic exploration protocol for 4 robots in a
-- ring of n nodes with 4 < n ≤ 8").  The row is stated on the source's range (hub task
-- #298).  The starts without an overcrowded node and the weak multiplicity detection (§2,
-- p. 2) are not stated: the variant has no generated model.
def obligation_Devismes2010Small_ring_randomized_ssync_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_randomized_ssync) : Prop :=
  ClaimOn M (fun w => 4 < M.size w ∧ M.size w ≤ 8) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Devismes2013Probabilistic]** on the measure `agents`: at least 4.  Bottleneck: memory.   -/
-- The precondition: $k \\le 3$, every $n > k$ (Corollary 2 of the 2009 report).
-- The precondition: proved with a sequential scheduler, except $k = 3$, $n = 4$ (Theorem 2).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 4` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: on a ring of at most as many nodes as robots a start that covers every node is explored at once ("every $n > k$"), so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "4"; preconditions "$k \\le 3$, every $n > k$ (Corollary 2 of the 2009 report)"; "proved with a sequential scheduler, except $k = 3$, $n = 4$ (Theorem 2)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_randomized_ssync) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, probabilistic, SSYNC, terminating" is tight.  Four, for every $n > 4$ ([Devismes2013Probabilistic] for $n > 8$, [Devismes2010Small] for $4 < n \\le 8$). -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`) is
-- the instance predicate of the bound: the rings of more than four nodes, `4 < M.size w` ([Devismes2013Probabilistic] RR-6838 Cor 2, p. 15 and Thm 3, p. 23; [Devismes2010Small] Thm 5, p. 5); the upper half combines the two algorithms by case on n, which neither paper states, and carries the flag of the [Devismes2013Probabilistic] row (possible gap in the proof of Lemma 7, case 4(c), p. 21); hub task #298.
def obligation_optimal_agents_ring_randomized_ssync (M : Model) (hassumptions : M.assumptions = assumptions_ring_randomized_ssync) : Prop :=
  AgentComplexityIsOn M (fun w => 4 < M.size w) 4

-- **Survey optimality**: the measure `time` of the variant "Rings, probabilistic, SSYNC, terminating" is unknown.  Only finite expected termination is proved; no bound on moves or rounds is given [Devismes2013Probabilistic].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many moves (or rounds) do four probabilistic robots need to explore a ring of $n$ nodes and stop, and how does the time decrease when more robots are used? Posed in [Devismes2013Probabilistic], where termination is only shown to be finite.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_randomized_ssync

end oblivious_exploration

end Claims
