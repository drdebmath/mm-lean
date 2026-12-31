module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# The words of the 4-cube used by the star-side `w` runs, as nodes of `Q_d`

Shared by `HypercubeUPath3StarSideWOutTOntoDStay`, `...TStayXOntoZToward` and `...TTowardXToY`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] §5.2 p.9 | `SwCnEq.sw_cN_eq` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.SwCnEq

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08.Cube4

/-- The words of the 4-cube spanned at `y` by `a, b, e, i` used by the runs, as nodes of `Q_d`. -/
theorem sw_cN_eq {d : ℕ} (y : SWd d) (a b e i : Fin d) :
    sw_cN y a b e i (false, false, false, false) = y ∧
    sw_cN y a b e i (true, false, false, false) = flipR y a ∧
    sw_cN y a b e i (false, true, false, false) = flipR y b ∧
    sw_cN y a b e i (false, false, true, false) = flipR y e ∧
    sw_cN y a b e i (true, true, false, false) = flipR (flipR y a) b ∧
    sw_cN y a b e i (true, false, true, false) = flipR (flipR y a) e ∧
    sw_cN y a b e i (false, true, false, true) = flipR (flipR y b) i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext l <;> unfold sw_cN sw_emb <;> (try unfold flipR) <;>
    generalize y l = p <;> generalize decide (l = a) = A <;> generalize decide (l = b) = B <;>
    generalize decide (l = e) = E <;> generalize decide (l = i) = I <;> revert p A B E I <;>
    decide

end MobilityMatters.Survey.GatheringObliviousGraphs.SwCnEq
