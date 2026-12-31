module

public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-!
# The offset word of a code along injective directions takes the code's value at a direction

Shared helper factored out of the three `HypercubeUPath3ClawStayQLeafRCommonTStar`,
`HypercubeUPath3ClawStayQLeafRShiftTIn` and `HypercubeUPath3ClawStayQLeafRShiftTStay` files
(task #4997). Each defines `tw D t := fun l => decide (∃ i, t i = true ∧ D i = l)` and proved
`tw_dir` by the same two lines; they now apply `TwDir.tw_dir_aux`, which is stated on the
unfolded definition, so every local `tw` specialises to it by `rfl`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `TwDir.tw_dir_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TwDir

/-- **The offset word at a coded direction.** For injective directions `D`, the offset word of a
code `t` along `D` has value `t j` at the node coordinate `D j`. -/
theorem tw_dir_aux {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (t : Fin 4 → Bool) (j : Fin 4) :
    (fun l => decide (∃ i, t i = true ∧ D i = l)) (D j) = t j := by
  simp only [hinj.eq_iff]
  cases h : t j <;> simp [h]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TwDir
