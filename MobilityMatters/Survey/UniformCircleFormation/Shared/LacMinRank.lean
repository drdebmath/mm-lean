module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard

@[expose] public section

/-!
# Shared `lac_min_rank` for the Uniform Circle Formation `lac*` development

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1 (target map on the half-step grid), helper | `ucf_lac_min_rank` | PROVED |

The proof of `lac_min_rank` was copied in eight files, each over its own private `lacDepth`,
`lacRank`, `lacEndRank` and `LacAngles`. Here it is proved once, abstracting over the depth
function `D`, the rank function `Rk` and the end-rank function `ER` through their defining
equations, and over the three fields of `LacAngles` (injectivity, bounds, mirror); each file
specialises it with `fun _ => rfl` and `h.inj`, `h.bounds`, `h.mirror`.
A point of minimal depth has the rank of the end of its quarter.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical

/-- A point of minimal depth among mirror-symmetric angles has rank `ER n q` (`n = |A|`). -/
theorem ucf_lac_min_rank {α : Type*} {A : Finset α} {q : α → ℝ} {f : α → α}
    (D : ℝ → ℝ) (Rk : Finset α → (α → ℝ) → α → ℕ) (ER : ℕ → ℝ → ℕ)
    (hD : ∀ q, D q = if q ≤ Real.pi / 2 then q
      else if q ≤ Real.pi then Real.pi - q
      else if q ≤ 3 * Real.pi / 2 then q - Real.pi
      else 2 * Real.pi - q)
    (hRk : ∀ (B : Finset α) (g : α → ℝ) (y : α), Rk B g y = (B.filter fun z => g z < g y).card)
    (hER : ∀ n q, ER n q = if q ≤ Real.pi / 2 then 0
      else if q ≤ Real.pi then n / 2 - 1
      else if q ≤ 3 * Real.pi / 2 then n / 2
      else n - 1)
    (hinj : Set.InjOn q (A : Set α))
    (hb : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi)
    (hmir : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x)
    {x : α} (hx : x ∈ A) (hm : ∀ y ∈ A, D (q x) ≤ D (q y)) :
    Rk A q x = ER A.card (q x) := by
  let L := A.filter fun y => q y < Real.pi
  have hL : L.card = A.card / 2 := (ucf_lac_half_card hinj hb hmir).1
  have hxπ := (hb x hx).2.2
  by_cases h0 : q x ≤ Real.pi / 2
  · rw [hER, ite_eq_left h0, hRk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyx
    have he := hm y hy
    simp only [hD, ite_eq_left h0, ite_eq_left (hyx.le.trans h0)] at he
    exact (not_lt_of_ge he) hyx
  · by_cases h1 : q x ≤ Real.pi
    · have hxL : x ∈ L := Finset.mem_filter.2 ⟨hx, lt_of_le_of_ne h1 hxπ⟩
      have he : (A.filter fun y => q y < q x) = L.erase x := by
        ext y
        simp only [L, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hyx⟩
          exact ⟨fun e => lt_irrefl _ (e ▸ hyx), hy, hyx.trans_le h1⟩
        · rintro ⟨hne, hy, hyπ⟩
          refine ⟨hy, ?_⟩
          by_contra! hxy
          have hs : q x < q y := lt_of_le_of_ne hxy (fun e => hne (hinj hx hy e).symm)
          have hh := hm y hy
          simp only [hD, ite_eq_right h0, ite_eq_left h1,
            ite_eq_right (show ¬ q y ≤ Real.pi / 2 by linarith), ite_eq_left hyπ.le] at hh
          linarith
      rw [hER, ite_eq_right h0, ite_eq_left h1, hRk, he, Finset.card_erase_of_mem hxL, hL]
    · by_cases h2 : q x ≤ 3 * Real.pi / 2
      · have he : (A.filter fun y => q y < q x) = L := by
          ext y
          simp only [L, Finset.mem_filter]
          constructor
          · rintro ⟨hy, hyx⟩
            refine ⟨hy, ?_⟩
            by_contra! hyπ
            have hs : Real.pi < q y := lt_of_le_of_ne hyπ (Ne.symm (hb y hy).2.2)
            have hh := hm y hy
            have hp := Real.pi_pos
            simp only [hD, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
              ite_eq_right (show ¬ q y ≤ Real.pi / 2 by linarith), ite_eq_right (not_le_of_gt hs),
              ite_eq_left (hyx.le.trans h2)] at hh
            linarith
          · rintro ⟨hy, hyπ⟩
            exact ⟨hy, hyπ.trans_le (le_of_not_ge h1)⟩
        rw [hER, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, hRk, he, hL]
      · have he : (A.filter fun y => q y < q x) = A.erase x := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hy, hyx⟩
            exact ⟨fun e => lt_irrefl _ (e ▸ hyx), hy⟩
          · rintro ⟨hne, hy⟩
            refine ⟨hy, ?_⟩
            by_contra! hxy
            have hs : q x < q y := lt_of_le_of_ne hxy (fun e => hne (hinj hx hy e).symm)
            have hh := hm y hy
            have hp := Real.pi_pos
            simp only [hD, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right (show ¬ q y ≤ Real.pi / 2 by linarith),
              ite_eq_right (show ¬ q y ≤ Real.pi by linarith),
              ite_eq_right (show ¬ q y ≤ 3 * Real.pi / 2 by linarith)] at hh
            linarith
        rw [hER, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, hRk, he, Finset.card_erase_of_mem hx]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
