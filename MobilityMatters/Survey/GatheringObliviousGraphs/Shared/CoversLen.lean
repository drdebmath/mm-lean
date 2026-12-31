module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Shared: under a sequential schedule an epoch has at least `k` rounds

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): under a sequential schedule an epoch `[s, e)` has at least `k` rounds | `covers_len_of_sequential` | PROVED |

Reusable helper (hub task 5111) replacing the identical proofs `InfiniteGridASTRun.covers_len'`
(`InfiniteGridASTRun.lean`) and `NvtANTRun.covers_len_nvt` (`NvtANTRun.lean`), which are kept as
thin applications with their names and statements. No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CoversLen

open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Under a sequential schedule an epoch `[s, e)` has at least `k` rounds. -/
theorem covers_len_of_sequential {k : ℕ} {σ : RoundSchedule (Fin k)}
    (hseq : ∀ t, ∃ a, σ t = {a}) {s e : ℕ} (hc : Covers σ s e) : k ≤ e - s := by
  classical
  choose f hf1 hf2 hf3 using hc
  have hinj : Function.Injective f := fun a a' h => by
    obtain ⟨x, hx⟩ := hseq (f a)
    have h1 := hf3 a
    have h2 := hf3 a'
    rw [← h] at h2
    rw [hx] at h1 h2
    exact h1.trans h2.symm
  have hsub : Finset.univ.image f ⊆ Finset.Ico s e := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_Ico.2 ⟨hf1 a, hf2 a⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ico] at this
  exact this

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CoversLen
