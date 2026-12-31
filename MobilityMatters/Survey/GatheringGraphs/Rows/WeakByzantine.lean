module

public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Lemmas.LoneAgentRing

@[expose] public section

/-!
# The unconstrained claim over the generated model of `weak_byzantine` (`gathering-graphs`) is false

Hub task #6087.  Until 25 Dec 2026 the result row of [Dieudonne2014Mischief] was
`ClaimT model_weak_byzantine` with every measure unconstrained: *one program gathers the good
agents, with termination, on every admitted instance*.  This file proves its negation, which
confirmed audit #864 (witness W1).  The row is now stated over the fault-budget families of
`FaultBudgetWakeModels.lean` and proved in `Rows/ByzantineBudget.lean`.

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief], Theorems 3.6 and 3.10 | `not_claim` | the former generated row, REFUTED; the paper's theorems are proved in `Rows/ByzantineBudget.lean` |

**Why the claim is false.**  The argument is [Hirose2025SelfStabilizing], Theorem 3.1
(`Lemmas/LoneAgentRing.lean`, `no_program_gathers`).  The model tells the program neither the size
of the graph nor the number of good agents, and it admits instances with a single good agent
(`goodCount = 1`).

1. On the ring of three nodes, one good agent and one weakly Byzantine agent that walks and keeps
   away from it: the good agent is always alone and must stop.
2. On a large ring, two good agents that start far apart: each one runs its solo run and stops
   before it meets the other.

**The paper is not contradicted.**  [Dieudonne2014Mischief] assumes known size `n` in Theorem 3.6
(p. 1:10, any number of good agents) and at least `f + 2` good agents in Theorem 3.10 (p. 1:14,
unknown size; Theorem 3.11, p. 1:16 proves that `f + 1` good agents cannot gather when `n` is
unknown).  The former row dropped these conditions.

**Limits.**

* The refutation uses instances with one good agent (`goodCount = 1`).  Whether the claim stays
  false when at least two good agents are required is NOT FORMALISED here ([Dieudonne2014Mischief],
  Theorem 3.11 says so for `f = 1` and unknown size).
* Deviations of the model (audit #864, G1–G3; audit #863, G4, G6, G7): the fault budget is fixed
  at `f = 1` (implicitly known to every program); the size `n` is unknown; all agents are awake
  from round `0` (dormant agents, #107); label `0` is admitted; the program receives the degree
  bound `D`.
-/

namespace MobilityMatters.Survey.GatheringGraphs.RowsWeakByzantine

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility

/-- The parts of the weakly Byzantine variant (model of [Hirose2025SelfStabilizing]). -/
noncomputable abbrev weakParts : Parts := partsOf axes_weak_byzantine familyGoal

/-- The generated model of the variant `weak_byzantine` is the uniform composed model of its
parts. -/
theorem model_weak_byzantine_eq_uniform :
    model_weak_byzantine = composeU axes_weak_byzantine familyGoal false weakParts := by
  show composeT axes_weak_byzantine familyGoal false weakParts = _
  rfl

/-- **No program meets the goal on every admitted instance of the variant `weak_byzantine`**: the
unconstrained claim over the generated model is false.  The instances that refute it are rings with
two agents, first one good agent and one walking weakly Byzantine agent, then two good agents. -/
theorem not_claim :
    ¬ ClaimT model_weak_byzantine Bound.finite Bound.finite Bound.finite Bound.finite := by
  rw [model_weak_byzantine_eq_uniform]
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact no_program_gathers u.1 (fun w hw =>
    hall w ((Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ u w).2 hw)))

/-- **The refutation is not vacuous**: the variant's model admits the instances used, here the ring
of three nodes with one good agent and one weakly Byzantine agent, for every program. -/
theorem admits_wA (u : model_weak_byzantine.Algo) :
    ∃ w : model_weak_byzantine.World, model_weak_byzantine.admits u w := by
  revert u
  rw [model_weak_byzantine_eq_uniform]
  exact fun u => ⟨wA 0, (composeU_admits _ _ _ _ u _).2 (wA_ok 0 (by norm_num))⟩

end MobilityMatters.Survey.GatheringGraphs.RowsWeakByzantine
