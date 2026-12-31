module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Shared `lac_min_depth_lt` for the Uniform Circle Formation `lac*` development

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1 (target map on the half-step grid), helper | `ucf_lac_min_depth_lt` | PROVED |

The proof of `lac_min_depth_lt` was copied in eight files, each over its own private `lacDepth`
and `LacAngles`. Here it is proved once, abstracting over the depth function `D` through its
defining equation and over the two fields of `LacAngles` that it uses (injectivity and bounds of
the angle `q`); each file specialises it with `fun _ => rfl`, `h.inj` and `h.bounds`.
A point of minimal depth in a set of more than two angles has depth below `π / 2`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical

/-- Depth is at most `π / 2` and the angle is in one of the four quarters. -/
private theorem ulm_quarter (D : ℝ → ℝ)
    (hD : ∀ q, D q = if q ≤ Real.pi / 2 then q
      else if q ≤ Real.pi then Real.pi - q
      else if q ≤ 3 * Real.pi / 2 then q - Real.pi
      else 2 * Real.pi - q)
    {q : ℝ} (h2 : q ≤ 2 * Real.pi) :
    D q ≤ Real.pi / 2 ∧
      (q = D q ∨ q = Real.pi - D q ∨ q = Real.pi + D q ∨ q = 2 * Real.pi - D q) := by
  have hp := Real.pi_pos
  rw [hD q]
  split_ifs with h1 h2' h3
  · exact ⟨h1, Or.inl rfl⟩
  · exact ⟨by linarith, Or.inr (Or.inl (by ring))⟩
  · exact ⟨by linarith, Or.inr (Or.inr (Or.inl (by ring)))⟩
  · exact ⟨by linarith, Or.inr (Or.inr (Or.inr (by ring)))⟩

/-- A point of `A` of minimal depth, with more than two points and injective bounded angles,
has depth below `π / 2`. -/
theorem ucf_lac_min_depth_lt {α : Type*} {A : Finset α} {q : α → ℝ} (D : ℝ → ℝ)
    (hD : ∀ q, D q = if q ≤ Real.pi / 2 then q
      else if q ≤ Real.pi then Real.pi - q
      else if q ≤ 3 * Real.pi / 2 then q - Real.pi
      else 2 * Real.pi - q)
    (hinj : Set.InjOn q (A : Set α))
    (hb : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi)
    (hn : 2 < A.card) {x : α}
    (hm : ∀ y ∈ A, D (q x) ≤ D (q y)) :
    D (q x) < Real.pi / 2 := by
  by_contra! hh
  have hsub : A.image q ⊆ ({Real.pi / 2, 3 * Real.pi / 2} : Finset ℝ) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨-, h2, -⟩ := hb y hy
    obtain ⟨hle, hq⟩ := ulm_quarter D hD h2.le
    have he := le_antisymm hle (hh.trans (hm y hy))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hq with hyq | hyq | hyq | hyq
    · left; linarith
    · left; linarith
    · right; linarith
    · right; linarith
  have he := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem, Finset.card_singleton] at he
  · omega
  · simp only [Finset.mem_singleton]
    linarith [Real.pi_pos]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
