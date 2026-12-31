module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helpers: composition and inverse of order isomorphisms

Support lemmas for the target-map constructions of Algorithm UCF ([Flocchini2017Uniform], Lemmas
5.3.11–5.3.12). They replace the identical private proofs of `fsuomt_iso_comp` / `fsuomt_iso_inv`
(`AsyncFiveSymUnlockedOrdMiddleTarget`), `mswt_iso_comp` / `mswt_iso_inv`
(`AsyncManyLinkLockedTentSymTarget`) and `mlmt_iso_comp` / `mlmt_iso_inv`
(`AsyncManyLinkSymMiddleTargetMap`), which are kept as thin applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| engine support (`IsOrderIso`, `cwNext`) | `orderIso_comp` | PROVED |
| engine support (`IsOrderIso`, `cwNext`) | `orderIso_inv` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Composition of order isomorphisms: if `f` is an order isomorphism `A → M` and `σ` is one
`M → T`, then `fun x => σ (f x)` is an order isomorphism `A → T`. -/
theorem orderIso_comp {A M T : Finset P} {f σ : P → P} (hf : IsOrderIso A M f)
    (hσ : IsOrderIso M T σ) : IsOrderIso A T (fun x => σ (f x)) :=
  ⟨hσ.1.comp hf.1, fun x hx => by
    simp only
    rw [hf.2 x hx, hσ.2 _ (hf.1.mapsTo hx)]⟩

/-- The inverse of an order isomorphism `g : A → T`, given by `Function.invFunOn g A`, is an order
isomorphism `T → A`. -/
theorem orderIso_inv {A T : Finset P} {g : P → P} (hg : IsOrderIso A T g) :
    IsOrderIso T A (Function.invFunOn g (A : Set P)) := by
  have hinv := hg.1.invOn_invFunOn
  refine ⟨hg.1.symm hinv.symm, fun t ht => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hg.1.surjOn ht
  have ha' : (a ∈ (A : Set P)) := ha
  have hcA : cwNext A a ∈ A := by
    unfold cwNext
    split_ifs with h
    · exact Finset.mem_of_mem_erase
        (Classical.choose_spec (Finset.exists_min_image (A.erase a) (cw (center A) a) h)).1
    · exact ha
  rw [← hg.2 a ha, hinv.1 hcA, hinv.1 ha']

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
