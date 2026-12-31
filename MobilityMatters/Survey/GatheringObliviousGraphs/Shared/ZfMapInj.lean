module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Injectivity of the hypercube relabelling `p ↦ q xor (y xor p) ∘ π⁻¹`

Shared proof of the helper `zf_map_inj` repeated in the `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 (relabelling of nodes by an automorphism) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapInj.map_inj` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapInj

/-- The relabelling `p ↦ (i ↦ q i xor (y (π⁻¹ i) xor p (π⁻¹ i)))` of the nodes of the hypercube is injective. -/
theorem map_inj {d : ℕ} (q y : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective
      (fun p : Fin d → Bool => fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) := by
  intro p p' h
  funext i
  have hi := congrFun h (π i)
  simp only [Equiv.symm_apply_apply] at hi
  cases q (π i) <;> cases y i <;> simpa using hi

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapInj
