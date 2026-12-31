module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Adding one direction to a flip mask flips that direction

Shared helper for the hypercube round-robin case files of [Cicerone2025Gathering]
(`HypercubeUPath3ClawOutQStayROntoNBackFIn`, `HypercubeUPath3ClawOutQStayROntoNTowardYAFIn`).
Each of them defines its own word `W y D m` (the word `y` with the directions `D i` of the mask
`m` flipped) with the same body, and keeps its local `W_upd` as a thin application of this lemma,
which states the same fact with `W` unfolded (task 5090). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| setting one more mask bit flips its direction (helper, replaces both `W_upd` proof copies) | `xorMask_update_eq_flipR` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.WUpd

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd)

/-- For injective directions `D`, setting the unset mask bit `i` in the word
`l ↦ y l xor [∃ j, m j ∧ D j = l]` is the same as flipping that word along `D i`. -/
theorem xorMask_update_eq_flipR {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d}
    (hD : Function.Injective D) (m : Fin 4 → Bool) (i : Fin 4) (hm : m i = false) :
    (fun l => xor (y l) (decide (∃ j, Function.update m i true j = true ∧ D j = l))) =
      flipR (fun l => xor (y l) (decide (∃ j, m j = true ∧ D j = l))) (D i) := by
  funext l
  simp only [flipR]
  by_cases hl : l = D i
  · subst hl
    have h1 : ∃ j, Function.update m i true j = true ∧ D j = D i := ⟨i, by simp, rfl⟩
    have h2 : ¬ ∃ j, m j = true ∧ D j = D i := by
      rintro ⟨j, hj, hd⟩
      rw [hD hd, hm] at hj
      exact Bool.noConfusion hj
    simp [h1, h2]
  · have h3 : (∃ j, Function.update m i true j = true ∧ D j = l) ↔ (∃ j, m j = true ∧ D j = l) := by
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hji : j ≠ i := fun h => hl (by rw [h])
        rw [Function.update_of_ne hji] at hj
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hji : j ≠ i := fun h => hl (by rw [h])
        exact ⟨j, by rw [Function.update_of_ne hji]; exact hj, rfl⟩
    simp [h3, hl]

end MobilityMatters.Survey.GatheringObliviousGraphs.WUpd
