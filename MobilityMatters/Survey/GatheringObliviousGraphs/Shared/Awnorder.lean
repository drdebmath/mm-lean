module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# A permutation ordering robots by a numeric key

Shared helper (hub task #5107).  For every key `g : Fin k → ℕ` there is a permutation `e` of
`Fin k` that is strictly monotone along `g`: `g i < g j → e i < e j` (the inverse of
`Tuple.sort g`).  Replaces the proof copies

* `RingRRUC.awnOrder` (`RingRRUC/FiveTowerAwayStayAllAwayNear.lean`),
* `RingRRUC.aanrOrder` (`RingRRUC/FiveTowerMoveAAllAwayNear.lean`).

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `exists_perm_val_lt_of_lt` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- Some permutation of `Fin k` orders the indices strictly along the key `g`. -/
theorem exists_perm_val_lt_of_lt {k : ℕ} (g : Fin k → ℕ) :
    ∃ e : Equiv.Perm (Fin k), ∀ i j, g i < g j → (e i).val < (e j).val := by
  refine ⟨(Tuple.sort g).symm, fun i j hij => ?_⟩
  by_contra h
  have hle : (Tuple.sort g).symm j ≤ (Tuple.sort g).symm i := by
    rw [Fin.le_def]
    omega
  have hmono := Tuple.monotone_sort g hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
