module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Without multiplicity detection a node is seen as its occupancy bit (dedup of hub task 5104)

One copy of `capc`, formerly proved identically in `RingRRFive` (`RingRRFive.capc`, four robots,
`C = Fin 4 → ZMod 5`) and `RingRRUC/FullFive` (`RingRRUC.FullFive.capc`, five robots,
`C = Fin 5 → ZMod 5`). The two files use different local occupancy checkers `occB`, so the shared
lemma is stated for any configuration `c : Fin k → ZMod n` and any Boolean `b` that is `true`
exactly when some robot stands on `x` (each file passes its `occB c x` and its `occB_iff c x`).
Both old names remain as one-line applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Navarra2025Oblivious] Theorems III.2, III.3 (views without multiplicity detection) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.cap_none_count_eq_ite_of_iff` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

/-- Without multiplicity detection, node `x` is seen as `1` if the Boolean occupancy check `b` holds
and `0` otherwise, for any `b` that is `true` exactly when some robot stands on `x`. Used by
`RingRRFive.capc` and `RingRRUC.FullFive.capc`. -/
theorem cap_none_count_eq_ite_of_iff {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) (b : Bool)
    (hb : b = true ↔ ∃ j, c j = x) : cap .none (count c x) = if b then 1 else 0 := by
  rw [cap_none_eq]
  by_cases h : b = true
  · have : count c x ≠ 0 := fun h0 => by
      obtain ⟨j, hj⟩ := hb.1 h
      exact (count_eq_zero_iff c x).1 h0 j hj
    simp [h, this]
  · have : count c x = 0 := (count_eq_zero_iff c x).2 fun j hj => h (hb.2 ⟨j, hj⟩)
    simp [h, this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
