module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply

@[expose] public section

/-!
# Shared: moves follow the automorphism `v ↦ y ⊕ σ (y ⊕ v)` of the hypercube

Common proof of the `hdest_g` helper repeated in six `HypercubeUPath3Claw…` files.  Each file
defines its own `gT σ y v := fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`; the lemma
here is stated for the written-out function, so each file's `hdest_g` is a one-line application.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `hdest_g_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HdestG

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Moves follow the automorphism** (`gT σ y` written out): the answer `m` read in the frame `σ`
at the image of `p` leads to the image of the node the answer leads to from `p` in the frame `1`. -/
theorem hdest_g_aux {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p : Fin d → Bool) (m : Option (Fin d)) :
    hdest (fun l => xor (y l) (xor (y (σ.symm l)) (p (σ.symm l)))) σ m =
      fun l => xor (y l) (xor (y (σ.symm l)) (hdest p 1 m (σ.symm l))) := by
  cases m with
  | none => rfl
  | some j =>
    have h : ∀ z : Fin d → Bool,
        hframe (fun l => xor (y l) (xor (y (σ.symm l)) (p (σ.symm l)))) σ z =
          fun l => xor (y l) (xor (y (σ.symm l)) (hframe p 1 z (σ.symm l))) := by
      intro z
      funext l
      simp [hframe, OneSymmApply.one_symm_apply]
    exact h (unitW j)

end MobilityMatters.Survey.GatheringObliviousGraphs.HdestG
