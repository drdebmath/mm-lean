module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared fact: the number of smaller-angle points is strictly monotone in the angle

Source: elementary counting. The one proof of this fact, used by `ucf_lac_rank_lt`
(`Shared/LacRankLt`) and `ucf_lac_rank_inj` (`Shared/LacRankInj`) (cleanup task #6637).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ulri_rank_lt` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical
open MobilityMatters.Plane

/-- The number of points of `A` with smaller angle is strictly monotone in the angle. -/
theorem ulri_rank_lt {A : Finset P} {q : P → ℝ} {x y : P} (hx : x ∈ A) :
    q x < q y ↔
      (A.filter fun z => q z < q x).card < (A.filter fun z => q z < q y).card := by
  constructor
  · intro h
    have hsub : (A.filter fun z => q z < q x) ⊆ A.filter fun z => q z < q y := by
      intro z hz
      obtain ⟨hzA, hzq⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzA, hzq.trans h⟩
    have hne : (A.filter fun z => q z < q x) ≠ A.filter fun z => q z < q y := by
      intro he
      have hm : x ∈ A.filter fun z => q z < q y := Finset.mem_filter.2 ⟨hx, h⟩
      rw [← he] at hm
      exact lt_irrefl _ (Finset.mem_filter.1 hm).2
    exact Finset.card_lt_card (lt_of_le_of_ne hsub hne)
  · intro h
    by_contra! hge
    apply (not_lt_of_ge (Finset.card_le_card ?_)) h
    intro z hz
    obtain ⟨hzA, hzq⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hzA, hzq.trans_le hge⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
