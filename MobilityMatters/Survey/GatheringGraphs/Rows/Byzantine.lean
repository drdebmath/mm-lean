module

public import MobilityMatters.Formalization.Bound.GatheringGraphs.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Lemmas.LoneAgentRing

@[expose] public section

/-!
# The unconstrained claim over the generated model of `byzantine` (`gathering-graphs`) is false

Hub task #6086.  Until 25 Dec 2026 the three result rows of the variant were one proposition,
`ClaimT model_byzantine` with every measure unconstrained: *one program gathers the good agents, with termination, on every
admitted instance*.  This file proves its negation.  Two rows are now stated over the fault-budget
families of `FaultBudgetWakeModels.lean` and proved in `Rows/ByzantineBudget.lean`; the row of
[Bouchard2022Polynomial] is stated over the strong teams of `StrongTeamRows.lean` (STATED ONLY).

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief], Theorems 4.5 and 4.6 | `not_claim` | the former generated row, REFUTED; the paper's theorems are proved in `Rows/ByzantineBudget.lean` |
| [Bouchard2016Byzantine], Theorems 3.3 and 4.3 | `not_claim` | the former generated row, REFUTED; the paper's theorems are proved in `Rows/ByzantineBudget.lean` |
| [Bouchard2022Polynomial], strong teams | `not_claim` | the former generated row, REFUTED; the paper's Theorem 4.1 is STATED ONLY (`StrongTeamRows.bouchard41`) |

**Why the claim is false.**  The argument is the one of [Hirose2025SelfStabilizing], Theorem 3.1
(`Lemmas/LoneAgentRing.lean`).  The model tells the program neither the size of the graph nor the
number of good agents, and it admits instances with a single good agent (`goodCount = 1`).

1. On the ring of three nodes, one good agent and one Byzantine agent that keeps away from it: the
   good agent is always alone and must stop.
2. On a large ring, two good agents that start far apart: each one behaves as in 1 and stops before
   it meets the other.

A weakly Byzantine run is also a strongly Byzantine run (`execOk_of_weak`), so the impossibility
for the weakly Byzantine model carries over (`graphTask_weak_of_strong`).

**The papers are not contradicted.**  They bound the number of good agents from below: `2f + 1`
(known size) and `4f + 2` (unknown size) in [Dieudonne2014Mischief]; `f + 1` and `f + 2` in
[Bouchard2016Byzantine]; at least `5f² + 6f + 2`, with advice, in [Bouchard2022Polynomial].  The
unconstrained claim drops these conditions (audit #863).

**Limits.**

* The refutation uses the instances with one good agent.  Whether the claim stays false when at
  least two good agents are required is NOT FORMALISED here.  The papers say so for `f = 1` and
  unknown size ([Dieudonne2014Mischief], Theorem 3.11, two good agents).
* Deviations of the model (audit #863, G1 to G7): the budget is `f = 1`; the size is unknown; all
  agents are awake from round `0`; label `0` is admitted.
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.GatheringGraphs.RowsByzantine

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility

/-- The parts of the weakly Byzantine variant (model of [Hirose2025SelfStabilizing]). -/
noncomputable abbrev weakParts : Parts := partsOf axes_weak_byzantine familyGoal

/-- The parts of the variant `byzantine` (strongly Byzantine agents, budget `f = 1`). -/
noncomputable abbrev strongParts : Parts := partsOf axes_byzantine familyGoal

/-- **An instance of the weakly Byzantine variant is an instance of the variant `byzantine`**: the
two variants differ in the behaviour of the faulty agents only. -/
theorem instanceOk_of_weak {w : GraphAgentInstance}
    (hw : weakParts.instanceOk axes_weak_byzantine w) :
    strongParts.instanceOk axes_byzantine w := by
  obtain ⟨h1, h2, h3, ⟨h4, h5, -⟩, h6⟩ := hw
  exact ⟨h1, h2, h3, ⟨h4, h5, fun h => absurd h (by decide)⟩, h6⟩

/-- **A weakly Byzantine run is a strongly Byzantine run**: a strongly Byzantine agent may keep its
own label, so forgetting the condition on the labels leaves an admitted run. -/
theorem execOk_of_weak {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : weakParts.execOk axes_weak_byzantine w h e) :
    strongParts.execOk axes_byzantine w h e := by
  obtain ⟨⟨F, hF, hfol, -, hgood, hwalk⟩, hrest⟩ := he
  exact ⟨⟨F, hF, hfol, hgood, hwalk⟩, hrest⟩

/-- **A program that gathers against strongly Byzantine agents gathers against weakly Byzantine
ones**, on the same instance. -/
theorem graphTask_weak_of_strong {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (hs : strongParts.graphTask axes_byzantine a w (fun e => strongParts.read a w e)) :
    weakParts.graphTask axes_weak_byzantine a w (fun e => weakParts.read a w e) := by
  obtain ⟨hk, ⟨hsil, hreg⟩, hex, hrv, hall⟩ := hs
  refine ⟨hk, ⟨fun h => absurd h (by decide), ?_⟩, hex, hrv, ?_⟩
  · refine BddAbove.mono (Set.image_mono ?_) hreg
    rintro r ⟨h, e, t, i, h1, h2, h3, h4⟩
    exact ⟨h, e, t, i, h1, h2, execOk_of_weak h h3, h4⟩
  · intro h e h1 h2 h3
    exact hall h e h1 h2 (execOk_of_weak h h3)

/-- The generated model of the variant is the uniform composed model of its parts. -/
theorem model_byzantine_eq_uniform :
    model_byzantine = composeU axes_byzantine familyGoal false strongParts := by
  show composeT axes_byzantine familyGoal false strongParts = _
  rfl

/-- **No program meets the goal on every admitted instance of the variant `byzantine`**: the
unconstrained claim over the generated model is false.  The instances that refute it are rings with
two agents, first one good agent and one Byzantine agent, then two good agents. -/
theorem not_claim : ¬ ClaimT model_byzantine Bound.finite Bound.finite Bound.finite Bound.finite := by
  rw [model_byzantine_eq_uniform]
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact no_program_gathers u.1 (fun w hw => graphTask_weak_of_strong
    (hall w ((Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ u w).2 (instanceOk_of_weak hw)))))

/-- **The refutation is not vacuous**: the variant's model admits the instances used, here the ring
of three nodes with one good agent and one Byzantine agent, for every program. -/
theorem admits_wA (u : model_byzantine.Algo) :
    ∃ w : model_byzantine.World, model_byzantine.admits u w := by
  revert u
  rw [model_byzantine_eq_uniform]
  exact fun u => ⟨wA 0, (composeU_admits _ _ _ _ u _).2 (instanceOk_of_weak (wA_ok 0 (by norm_num)))⟩

end MobilityMatters.Survey.GatheringGraphs.RowsByzantine
