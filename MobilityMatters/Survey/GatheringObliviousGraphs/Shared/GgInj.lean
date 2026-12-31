module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj

@[expose] public section

/-!
# Injectivity of the automorphism `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` of the hypercube

Shared proof of the helper `gG_inj` that three hypercube round-robin files
(`HypercubeUPath3ClawStayQLeafRCommonTStar`, `HypercubeUPath3ClawStayQLeafRShiftTIn`,
`HypercubeUPath3ClawStayQLeafRShiftTStay`) repeat for their local definition
`gG σ y T v = fun l => xor (T l) (gT σ y v l)`, with
`gT σ y v = fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`.
The translation by `T` cancels pointwise; the rest is `GtInj.gt_inj_aux`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 lassos | `gg_inj_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GgInj

/-- The map `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` (written out) is injective in `v`. -/
theorem gg_inj_aux {d : Nat} (σ : Equiv.Perm (Fin d)) (y T v w : Fin d → Bool)
    (h : (fun l => xor (T l) (xor (y l) (xor (y (σ.symm l)) (v (σ.symm l))))) =
      fun l => xor (T l) (xor (y l) (xor (y (σ.symm l)) (w (σ.symm l))))) : v = w := by
  apply GtInj.gt_inj_aux σ y v w
  funext l
  have key : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
  exact key _ _ _ (congrFun h l)

end MobilityMatters.Survey.GatheringObliviousGraphs.GgInj
