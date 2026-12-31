module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Flipping one coded direction of a node coded along four directions

Shared proof of the helper `nd4_flip`, which was repeated in
`HypercubeUPath3ClawStayQLeafRCommonTStar`, `...RShiftTIn` and `...RShiftTStay`.
The node `y ⊕ Σ_{m i} e_{D i}` is written out as `nd4S`; each file's local `nd4` is definitionally `nd4S`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] Corollary 1 p.8 (helper only) | `nd4_flip_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Nd4Flip

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd)

/-- The node `y ⊕ Σ_{m i} e_{D i}` coded by `m` (same body as each file's `nd4`). -/
def nd4S {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (m : Fin 4 → Bool) : Wd d :=
  fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))

/-- **Flipping the direction `D i` of a coded node flips the bit `i` of its code.** -/
theorem nd4_flip_aux {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (y : Wd d)
    (m : Fin 4 → Bool) (i : Fin 4) :
    flipR (nd4S y D m) (D i) = nd4S y D (fun j => xor (m j) (decide (j = i))) := by
  have hdir : ∀ (m : Fin 4 → Bool) (j : Fin 4), nd4S y D m (D j) = xor (y (D j)) (m j) := by
    intro m j
    simp only [nd4S, hinj.eq_iff]
    cases h : m j <;> simp [h]
  have hoff : ∀ (m : Fin 4 → Bool) {l : Fin d}, (∀ j, D j ≠ l) → nd4S y D m l = y l := by
    intro m l hl
    simp [nd4S, hl]
  funext l
  by_cases hl : ∃ j, D j = l
  · obtain ⟨j, rfl⟩ := hl
    simp only [flipR]
    rw [hdir, hdir]
    simp only [hinj.eq_iff]
    cases y (D j) <;> cases m j <;> by_cases hji : j = i <;> simp [hji]
  · push Not at hl
    simp only [flipR]
    rw [hoff _ hl, hoff _ hl]
    have : l ≠ D i := fun h => hl i h.symm
    simp [this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Nd4Flip
