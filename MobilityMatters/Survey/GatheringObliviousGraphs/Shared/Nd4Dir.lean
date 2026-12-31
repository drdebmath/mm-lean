module

public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-!
# A coded node along an injective direction differs from `y` exactly when the code bit is set

Shared helper factored out of the three `HypercubeUPath3ClawStayQLeafRCommonTStar`,
`HypercubeUPath3ClawStayQLeafRShiftTIn` and `HypercubeUPath3ClawStayQLeafRShiftTStay` files
(task #5019). Each defines `nd4 y D m := fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))`
and proved `nd4_dir` by the same three lines; they now apply `Nd4Dir.nd4_dir_aux`, stated on the
unfolded definition, so every local `nd4` specialises to it by `rfl`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `Nd4Dir.nd4_dir_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir

/-- **A coded node along a coded direction.** For injective directions `D`, the node coded by `m`
has, at the coordinate `D j`, the value of `y` xor the bit `m j`. -/
theorem nd4_dir_aux {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (y : Fin d → Bool) (m : Fin 4 → Bool) (j : Fin 4) :
    (fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))) (D j) = xor (y (D j)) (m j) := by
  simp only [hinj.eq_iff]
  cases h : m j <;> simp [h]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir
