module

public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Injectivity of the automorphism `v ↦ y ⊕ σ (y ⊕ v)` of the hypercube

Shared proof of the helper `gT_inj` that seven hypercube round-robin files repeat for their local
definition `gT σ y v = fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 lassos | `gt_inj_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GtInj

/-- The map `v ↦ y ⊕ σ (y ⊕ v)` (written out) is injective in `v`. -/
theorem gt_inj_aux {d : Nat} (σ : Equiv.Perm (Fin d)) (y v w : Fin d → Bool)
    (h : (fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))) =
      fun l => xor (y l) (xor (y (σ.symm l)) (w (σ.symm l)))) : v = w := by
  funext m
  have := congrFun h (σ m)
  simpa using this

end MobilityMatters.Survey.GatheringObliviousGraphs.GtInj
