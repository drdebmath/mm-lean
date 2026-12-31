module

public import MobilityMatters.Survey.DynamicExploration.RingCoverageRows

@[expose] public section

/-! # The two three-agent rows of dynamic ring exploration (11 Nov 2026)

The survey records, on the variant `ring` (1-interval-connected rings, synchronous agents),
two results with **three** agents and explicit termination: [Mandal2023Live] ("identifiers, no
landmark") and [Das2022Landmark] ("identifiers, no landmark, no edge-crossing detection").  The
generator stated both as `Claim M (≤ 3 agents) finite finite finite` over `model_ring` until hub
task 218.

Over `model_ring` both rows follow from the two-agent program of [DiLuna2020Dynamic]
(`RingCoverageRows.DiLuna2020Dynamic_ring_0`): two agents are at most three, and that program
explores every admitted ring and stops.

**Fidelity.**  `model_ring` gives every agent the bound `N = n + 3 + boundSlack`
(`Model.knownBound`), which the two sources do not assume (their agents know neither `n` nor a
bound; they have identifiers instead, which the model does not give).  The witness reads `N`, so
the lemma is in a model with more capability than the sources.  Since hub task 218 (coordinator
ruling of 19 Nov 2026) the two rows are **NOT STATED** (`RESULT_NOT_STATED`; follow-up F2: the
ring model with identifiers, no bound and edge-crossing flags); the lemmas here are remarks, not
row proofs. -/

namespace MobilityMatters.Survey.DynamicExploration.ThreeAgentRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.DynamicExploration.Models

/-- A claim with at most two agents and a time bound is a claim with at most three agents and
no time bound. -/
theorem claim_three_of_two {M : Model} {t : Bound M.World}
    (h : Claim M (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite t) :
    Claim M (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite := by
  obtain ⟨alg, ha, -, -, -, hadm, hsol⟩ := h
  exact ⟨alg, fun w => (ha w).trans (by norm_num), trivial, trivial, trivial, hadm, hsol⟩

/-- The same from the claim read on the admitted instances (`ClaimT`, defect queue item 30),
in a model whose team of the run is the algorithm's. -/
theorem claim_three_of_twoT {M : Model} {t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (h : ClaimT M (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite t) :
    Claim M (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite := by
  obtain ⟨alg, C, ⟨w₀, hw₀, ha⟩, -, -, -, hsol⟩ := h
  have ha' : M.agents alg ≤ 2 := by
    have h2 : M.teamAt alg w₀ ≤ 2 := ha
    rwa [hfix] at h2
  refine ⟨alg, fun _ => ha'.trans (by norm_num), trivial, trivial, trivial, ⟨w₀, hw₀⟩,
    fun w hw => hsol w ⟨hw, ?_⟩⟩
  show M.teamAt alg w ≤ 2
  rw [hfix]; exact ha'

/-- A remark, not a row proof: over `model_ring` (which gives the known bound `N` and anonymous
agents) three agents suffice, by the two-agent known-`N` program of [DiLuna2020Dynamic].  The
rows of [Mandal2023Live] and [Das2022Landmark] are NOT STATED since hub task 218. -/
theorem three_agents_of_two_known_N :
    Claim model_ring (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite :=
  claim_three_of_twoT (fun _ _ => rfl) RingCoverageRows.DiLuna2020Dynamic_ring_0

end MobilityMatters.Survey.DynamicExploration.ThreeAgentRows

#print axioms MobilityMatters.Survey.DynamicExploration.ThreeAgentRows.three_agents_of_two_known_N
