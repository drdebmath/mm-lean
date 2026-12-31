module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared: a hypercube frame is injective

Source: [Cicerone2025Gathering] §5.2 p.9 (frames are cube automorphisms).

| Source | Lean name | Status |
| --- | --- | --- |
| frame `z ↦ p xor π z` is a bijection of `Q_d` words | `hframe_injective` | PROVED |

Factored out of the four copies `bout_frame_injective`, `dOutFrameInj`, `vOut_frame_inj`,
`wStay_frame_injective` of the `HypercubeUPath3EndOutHigh…` files.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The frame `hframe p π` is injective on the words of `Q_d`. -/
theorem hframe_injective {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) := by
  intro z w h
  funext i
  have hi := congrFun h (π i)
  change xor (p (π i)) (z (π.symm (π i))) = xor (p (π i)) (w (π.symm (π i))) at hi
  rw [Equiv.symm_apply_apply] at hi
  cases hp : p (π i) <;> cases hz : z i <;> cases hw : w i <;> simp_all

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective
