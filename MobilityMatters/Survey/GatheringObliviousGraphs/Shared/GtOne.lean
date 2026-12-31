module

public import Mathlib.Algebra.Group.End

@[expose] public section

/-!
# The identity frame gives the identity automorphism of the hypercube

Shared proof of the helper `gT_one` that three hypercube round-robin files repeat for their local
definition `gT σ y v = fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`: with `σ = 1`
the map `v ↦ y ⊕ σ (y ⊕ v)` is the identity.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 lassos | `gt_one_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GtOne

/-- With the identity permutation, the map `v ↦ y ⊕ σ (y ⊕ v)` (written out) is the identity. -/
theorem gt_one_aux {d : ℕ} (y v : Fin d → Bool) :
    (fun l => xor (y l) (xor (y ((1 : Equiv.Perm (Fin d)).symm l))
      (v ((1 : Equiv.Perm (Fin d)).symm l)))) = v := by
  funext l
  show xor (y l) (xor (y l) (v l)) = v l
  cases y l <;> cases v l <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.GtOne
