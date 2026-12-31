module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_oblivious_async_stop` of the family `exploration-luminous`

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

section ring_oblivious_async_stop
-- Variant "Rings, oblivious, ASYNC, terminating, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = oblivious, network = ring, scheduler = async. -/
def assumptions_ring_oblivious_async_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "oblivious"), ("network", "ring"), ("scheduler", "async")]

/-- **Survey lower bound [Datta2013Local]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: $1 \\le k < n$, $n > 1$, deterministic, proved under SSYNC (Theorem 3.1, Corollary 3.2).
-- Audit of 13 Nov 2026 (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.agents alg < M.size w ∧ 1 < M.size w) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: [Datta2013Local] Definition 2.1 asks a protocol to explore the `n`-ring "starting from any towerless configuration", and Theorem 3.1 says that no protocol for `k < n` robots does: for every ring of `n > 1` nodes and every team of `k < n`, the adversary chooses a towerless start (Lemma 3.10: two 1.blocks at distance 2) from which the protocol fails; the per-instance reading (fails from every start, towered ones included) is false in the model (four robots with a tower explore the 5-ring, `DattaLower.stepAway_solves`), and fails from every towerless start is stronger than the source; the class is the instances of `n` nodes, whose admitted starts are the towerless ones (the start policy `towerFree` of the variant, defect queue item 34).
-- The survey's record: bound "\\text{impossible}"; preconditions "$1 \\le k < n$, $n > 1$, deterministic, proved under SSYNC (Theorem 3.1, Corollary 3.2)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Datta2013Local_ring_oblivious_async_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_async_stop) : Prop :=
  ∀ n : ℕ, 1 < n → QuestionOn M (fun w => M.size w = n) (Bound.atMost (fun _ => n - 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, oblivious, ASYNC, terminating, $\\varphi = 1$" is impossible.  For every $k < n$. -/
-- Audit of 13 Nov 2026 (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.agents alg < M.size w) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: as the lower bound of the variant: for every ring and every team of `k < n` robots the adversary chooses a towerless start from which the protocol fails ([Datta2013Local] Definition 2.1, Theorem 3.1); the per-instance reading is false in the model over the towered instances and stronger than the source over the towerless ones (defect queue item 34).
-- The survey's record: the optimality "impossible": "For every $k < n$.".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_optimal_agents_ring_oblivious_async_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_async_stop) : Prop :=
  ∀ n : ℕ, QuestionOn M (fun w => M.size w = n) (Bound.atMost (fun _ => n - 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rings, oblivious, ASYNC, terminating, $\\varphi = 1$" is impossible.  No light. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_ring_oblivious_async_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_async_stop) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

end ring_oblivious_async_stop

end exploration_luminous

end Claims
