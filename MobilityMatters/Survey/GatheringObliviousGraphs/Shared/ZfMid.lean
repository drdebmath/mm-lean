module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Shared helper: the middle node of a flipped pair

Source: helper of the `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` adversary files
([Cicerone2025Gathering] Corollary 1 p.8).  Shared by five files that each had an identical copy.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMid.zf_mid` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMid

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- If `flipR p k` is adjacent to the node `flipR (flipR p i) j` (`i ≠ j`), then `k = i` or `k = j`.
Adjacency is spelled out as `∃ l, q = flipR p l`. -/
theorem zf_mid {d : ℕ} (p : Fin d → Bool) {i j k : Fin d} (hij : i ≠ j)
    (h : ∃ l, flipR (flipR p i) j = flipR (flipR p k) l) : k = i ∨ k = j := by
  by_contra hn
  have hki : k ≠ i := fun he => hn (Or.inl he)
  have hkj : k ≠ j := fun he => hn (Or.inr he)
  obtain ⟨l, hl⟩ := h
  have hlk : l = k := by
    by_contra hne
    have hh := congrFun hl k
    rw [flipR_of_ne _ hkj, flipR_of_ne _ hki, flipR_of_ne _ (Ne.symm hne), flipR_self] at hh
    exact bool_not_ne (p k) hh.symm
  subst l
  rw [flipR_flipR] at hl
  have hh := congrFun hl i
  rw [flipR_of_ne _ hij, flipR_self] at hh
  exact bool_not_ne (p i) hh

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMid
