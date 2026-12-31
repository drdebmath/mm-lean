module

public import MobilityMatters.Survey.DynamicExploration.RingRows
public import MobilityMatters.Assemble.DynamicRingDecisionCoverageFinal

@[expose] public section

/-! The two rows of dynamic exploration on 1-interval-connected rings that follow from
`knownN_decisionCoverage` (Di Luna et al. 2020, two agents with a known bound `N`).

**The time convention** (10 Nov 2026, fix queue).  The generated row carries the source's time
bound `3N − 6` ([DiLuna2020Dynamic] Thm 3), with `N = model_ring.knownBound w = n + 3 + boundSlack`,
the bound every agent reads.  The model's time is `DynamicRing.decisionTime`: the completed rounds
after which, in every execution, every node is visited and every agent has decided to stop.  The
engine records a stop one configuration after the decision, so the engine's own duration
(`DynamicRing.duration`, the model's time until 10 Nov 2026) is one more:
`knownN_decisionTime_eq` and `knownN_duration_eq` give both values exactly, `3N − 6` and
`3N − 6 + 1`, on every instance of two agents. -/

namespace MobilityMatters.Survey.DynamicExploration.RingCoverageRows

open MobilityMatters.Survey.DynamicExploration.Models
open MobilityMatters.Survey.DynamicExploration.RingRows
open MobilityMatters.Assemble.DynamicRing

/-- The known-N program has decided by configuration `3N − 6`, on every instance. -/
theorem knownN_uniformDecision (w : World) :
    UniformDecision knownNAlgorithm w (3 * (w.n + 3 + w.boundSlack) - 6) :=
  knownN_uniformDecision_of_coverage knownN_decisionCoverage w

/-- **The model's time of the known-N program is exactly `3N − 6`** on every instance of two
agents: at most by `knownN_uniformDecision`, and at least because no agent stops before
configuration `3N − 6 + 1` (`knownN_stopped_iff`). -/
theorem knownN_decisionTime_eq (w : World) (h : w.team = knownNAlgorithm.k) :
    (assemble ℕ).time knownNAlgorithm w = 3 * (assemble ℕ).knownBound w - 6 := by
  change decisionTime knownNAlgorithm w = 3 * (w.n + 3 + w.boundSlack) - 6
  apply le_antisymm (decisionTime_le_of_uniformDecision _ _ _ (knownN_uniformDecision w))
  obtain ⟨_, hstop, _⟩ := decisionTime_spec knownNAlgorithm w ⟨_, knownN_uniformBound w⟩
    h (fun _ => none) (prioritySchedule knownNAlgorithm w)
  obtain ⟨t, ht, hs⟩ := hstop (0 : Fin 2)
  have := (knownN_stopped_iff w h _ _ t 0).mp hs
  omega

/-- **The engine's duration of the known-N program is exactly `3N − 6 + 1`** on every instance
of two agents: with the stop counted in the configuration that records it, `3N − 6` would be
false by one, a matter of convention only (the decision is taken at configuration `3N − 6`). -/
theorem knownN_duration_eq (w : World) (h : w.team = knownNAlgorithm.k) :
    duration knownNAlgorithm w = 3 * (w.n + 3 + w.boundSlack) - 6 + 1 := by
  have hb : ∃ T, UniformBound knownNAlgorithm w T := ⟨_, knownN_uniformBound w⟩
  apply le_antisymm
  · have h1 := duration_le_decisionTime_succ knownNAlgorithm w hb
    have h2 := knownN_decisionTime_eq w h
    change decisionTime knownNAlgorithm w = 3 * (w.n + 3 + w.boundSlack) - 6 at h2
    omega
  · obtain ⟨_, hstop, _⟩ := duration_spec knownNAlgorithm w hb
      h (fun _ => none) (prioritySchedule knownNAlgorithm w)
    obtain ⟨t, ht, hs⟩ := hstop (0 : Fin 2)
    have := (knownN_stopped_iff w h _ _ t 0).mp hs
    omega

/-- **[DiLuna2020Dynamic] Thm 3 — PROVED over the generated model, with its time bound**: two
agents explore every 1-interval-connected ring and stop, within time `3N − 6` (decision
convention, above), for every start, private orientation, bound slack, deletion schedule and
legal port arbitration. -/
theorem DiLuna2020Dynamic_ring_0 :
    Claims.dynamic_exploration.obligation_DiLuna2020Dynamic_ring_0 model_ring
      model_ring_assumptions :=
  DiLuna2020Dynamic_ring_0_of_coverage knownN_decisionCoverage

theorem optimal_agents_ring :
    Claims.dynamic_exploration.obligation_optimal_agents_ring model_ring
      model_ring_assumptions :=
  optimal_agents_ring_of_coverage knownN_decisionCoverage

end MobilityMatters.Survey.DynamicExploration.RingCoverageRows

#print axioms MobilityMatters.Survey.DynamicExploration.RingCoverageRows.knownN_decisionTime_eq
#print axioms MobilityMatters.Survey.DynamicExploration.RingCoverageRows.knownN_duration_eq
#print axioms MobilityMatters.Survey.DynamicExploration.RingCoverageRows.DiLuna2020Dynamic_ring_0
#print axioms MobilityMatters.Survey.DynamicExploration.RingCoverageRows.optimal_agents_ring
