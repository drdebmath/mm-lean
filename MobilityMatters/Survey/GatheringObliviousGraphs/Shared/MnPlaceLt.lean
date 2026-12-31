module

public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Sorting places: a smaller key gets an earlier place

Shared helper of the GatheringObliviousGraphs round-robin adversary constructions.  It replaces the
identical proofs `mn_place_lt`, `cv_place_lt` and `ia_place_lt` (hub task 4897).

| source | Lean name | status |
|---|---|---|
| helper (no survey claim) | `sort_place_lt` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- The sorting order puts a robot of smaller key in an earlier place. -/
theorem sort_place_lt {k : ℕ} (key : Fin k → ℕ) (i j : Fin k) (h : key i < key j) :
    ((Tuple.sort key).symm i).val < ((Tuple.sort key).symm j).val := by
  by_contra hc
  rw [not_lt] at hc
  have hm := Tuple.monotone_sort key
    (show (Tuple.sort key).symm j ≤ (Tuple.sort key).symm i from hc)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hm
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
