module

public import MobilityMatters.Assemble.DynamicRingCoverage
public import MobilityMatters.Survey.DynamicExploration.Models.Ring
public import MobilityMatters.Survey.DynamicExploration.Models.Assumptions.Ring

@[expose] public section

/-!
# Dynamic exploration on 1-interval-connected rings, over the generated model

The variant `ring` of `dynamic-exploration` is generated on the dynamic-ring model
(`Assemble/DynamicRing.lean`, routed by `VARIANT_MODELS` in `scripts/generate_models.py`).

* `lb_DiLuna2020Dynamic_ring_0` (at least two agents): a blocking adversary, driven by the
  agent's own requests, keeps a lone agent at its start (`DynamicRing.no_small_team`); not
  vacuous: two agents explore the 3-ring and terminate (`DynamicRing.witness_solves`).
-/

namespace MobilityMatters.Survey.DynamicExploration.RingRows

open MobilityMatters.Survey.DynamicExploration.Models

/-- **[DiLuna2020Dynamic]: at least two agents explore a 1-interval-connected ring — PROVED
over the generated model.** -/
theorem lb_DiLuna2020Dynamic_ring_0 :
    Claims.dynamic_exploration.obligation_lb_DiLuna2020Dynamic_ring_0 model_ring
      model_ring_assumptions :=
  MobilityMatters.Assemble.DynamicRing.obligation_lb_DiLuna2020Dynamic_ring_0_assembled ℕ

/-- The lower-bound model admits a smaller team and also has a solvable,
nontrivial two-agent instance. This is not a uniform upper bound. -/
theorem lb_model_nonvacuous :
    (∃ a : model_ring.Algo, ∃ w : model_ring.World,
      model_ring.admits a w ∧ model_ring.agents a < 2) ∧
    (∃ a : model_ring.Algo, ∃ w : model_ring.World,
      model_ring.admits a w ∧ model_ring.Solves a w) := by
  constructor
  · exact ⟨_, _, MobilityMatters.Assemble.DynamicRing.admitted_small_team⟩
  · exact ⟨_, _, MobilityMatters.Assemble.DynamicRing.witness_admitted,
      MobilityMatters.Assemble.DynamicRing.witness_solves⟩

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Formalization

/-- The decision bound `3N − 6` from the coverage assertion: the ring is explored by
configuration `3N − 6`, and every agent decides to stop there (the stop is recorded in
configuration `3N − 6 + 1`, `knownN_uniformBound_of_decisionCoverage`). -/
theorem knownN_uniformDecision_of_coverage (coverage : KnownNDecisionCoverage) (w : World) :
    UniformDecision knownNAlgorithm w (3 * (w.n + 3 + w.boundSlack) - 6) := by
  intro h schedule arbs
  obtain ⟨_, hstop, hsafe⟩ := knownN_uniformBound_of_decisionCoverage coverage w h schedule arbs
  exact ⟨coverage w h schedule arbs, hstop, hsafe⟩

/-- Conditional bridge: the hypothesis is the geometric coverage assertion, not an assumption
built into the generated model (proved: `DynamicRingDecisionCoverageFinal.knownN_decisionCoverage`).
Since 10 Nov 2026 the generated statement carries the time bound `3N − 6`, `N` the known bound
(`Model.knownBound`), on the model's decision-time measure (`DynamicRing.decisionTime`). -/
theorem DiLuna2020Dynamic_ring_0_of_coverage (coverage : KnownNDecisionCoverage) :
    Claims.dynamic_exploration.obligation_DiLuna2020Dynamic_ring_0 model_ring
      model_ring_assumptions := by
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  change Claim (assemble ℕ) _ _ _ _
  refine ⟨knownNAlgorithm, ?_, trivial, trivial, ?_, ?_, ?_⟩
  · intro w
    exact le_rfl
  · refine TimeHolds.of_holds ?_ ?_
    · intro w
      exact time_le_of_uniformDecision knownNAlgorithm w _
        (knownN_uniformDecision_of_coverage coverage w)
    · intro w
      exact ⟨_, knownN_uniformBound_of_decisionCoverage coverage w⟩
  · exact ⟨witnessWorld, rfl⟩
  · intro w _hw
    exact knownN_solves_of_decisionCoverage coverage w

/-- Conditional optimality bridge, including the existing one-agent lower bound. -/
theorem optimal_agents_ring_of_coverage (coverage : KnownNDecisionCoverage) :
    Claims.dynamic_exploration.obligation_optimal_agents_ring model_ring
      model_ring_assumptions := by
  change AgentComplexityIs (assemble ℕ) 2
  constructor
  · refine ⟨knownNAlgorithm, le_rfl, ⟨witnessWorld, rfl⟩, ?_⟩
    intro w _hw
    exact knownN_solves_of_decisionCoverage coverage w
  · intro alg solves
    by_contra h
    have hk : alg.k < 2 := by change ¬ 2 ≤ alg.k at h; omega
    let w : World := ⟨0, alg.k, fun _ => 0, 0, fun _ => false⟩
    exact no_small_team alg w rfl hk (solves w rfl)

end MobilityMatters.Survey.DynamicExploration.RingRows

#print axioms MobilityMatters.Survey.DynamicExploration.RingRows.lb_DiLuna2020Dynamic_ring_0

#print axioms MobilityMatters.Survey.DynamicExploration.RingRows.lb_model_nonvacuous

#print axioms MobilityMatters.Survey.DynamicExploration.RingRows.knownN_uniformDecision_of_coverage
#print axioms MobilityMatters.Survey.DynamicExploration.RingRows.DiLuna2020Dynamic_ring_0_of_coverage
#print axioms MobilityMatters.Survey.DynamicExploration.RingRows.optimal_agents_ring_of_coverage
