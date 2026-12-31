module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-! The delayed synchronous schedule, independent of the task readings. Both old and parts-based models use this same schedule predicate. -/

namespace MobilityMatters.Assemble.GraphAgentsDelay
open MobilityMatters.Schedule

/-- **A delayed synchronous schedule**: each agent wakes up in a round of the adversary's
choice and acts in every round from it. -/
def IsDelayedFSync {ι : Type*} (σ : RoundSchedule ι) : Prop :=
  ∃ wake : ι → ℕ, ∀ t i, i ∈ σ t ↔ wake i ≤ t

/-- Every fully synchronous schedule is a delayed synchronous schedule. Hypothesis: `σ` is `IsFSync` (every agent acts in every round). Conclusion: `IsDelayedFSync σ`, witnessed by the wake-up function that wakes every agent in round `0`. -/
theorem isDelayedFSync_of_FSync {ι : Type*} {σ : RoundSchedule ι} (h : IsFSync σ) :
    IsDelayedFSync σ :=
  ⟨fun _ => 0, fun t i => by rw [h t]; simp⟩

end MobilityMatters.Assemble.GraphAgentsDelay
