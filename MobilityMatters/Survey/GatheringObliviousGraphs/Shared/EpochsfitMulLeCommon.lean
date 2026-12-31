module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CoversLen

@[expose] public section

/-!
# Shared: `m` epochs of a sequential schedule need `m k` rounds, and `epochsWithin ≤ T / k`

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): `m` epochs need `m * k` rounds | `epochsFit_mul_le_of_sequential` | PROVED |
| helper (no survey claim): `epochsWithin σ T ≤ T / k` | `epochsWithin_le_div_of_sequential` | PROVED |

Reusable helpers (hub task 6774) replacing the identical proofs `InfiniteGridASTRun.epochsFit_mul_le'`,
`InfiniteGridASTRun.epochsWithin_le_div'`, `NvtANTRun.epochsFit_mul_le_nvt` and
`NvtANTRun.epochsWithin_le_div_nvt`, which are kept as thin applications with their names and statements.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EpochsfitMulLeCommon

open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- `m` epochs of a sequential schedule need `m k` rounds. -/
theorem epochsFit_mul_le_of_sequential {k : ℕ} {σ : RoundSchedule (Fin k)}
    (hseq : ∀ t, ∃ a, σ t = {a}) {m T : ℕ} (h : EpochsFit σ m T) : m * k ≤ T := by
  obtain ⟨b, hb0, hb, hbm⟩ := h
  have : ∀ i ≤ m, i * k ≤ b i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := Shared.CoversLen.covers_len_of_sequential hseq (hb i (by omega)).2
      have h2 := ih (by omega)
      have h3 := (hb i (by omega)).1
      rw [Nat.succ_mul]
      omega
  exact (this m le_rfl).trans hbm

/-- Under a sequential schedule on `Fin k`, `epochsWithin σ T ≤ T / k`. -/
theorem epochsWithin_le_div_of_sequential {k : ℕ} {σ : RoundSchedule (Fin k)}
    (hseq : ∀ t, ∃ a, σ t = {a}) (T : ℕ) : epochsWithin σ T ≤ T / k := by
  apply csSup_le'
  intro m hm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    obtain ⟨b, hb0, hb, _⟩ := hm
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · simp [hm0]
    · exfalso
      obtain ⟨a, _⟩ := hseq 0
      exact a.elim0
  · exact (Nat.le_div_iff_mul_le hk).2 (epochsFit_mul_le_of_sequential hseq hm)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EpochsfitMulLeCommon
