module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# The relabelling `p ↦ q xor (y xor p) ∘ π⁻¹` sends `y` to `q`

Shared proof of the helper `zf_map_base` repeated in the `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 (relabelling of nodes by an automorphism) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapBase.map_base` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapBase

/-- The relabelling fixes the base point: it sends `y` to `q`. -/
theorem map_base {d : ℕ} (q y : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    (fun p : Fin d → Bool => fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) y = q := by
  funext i
  show xor (q i) (xor (y (π.symm i)) (y (π.symm i))) = q i
  cases q i <;> cases y (π.symm i) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapBase
