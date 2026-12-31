module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply

@[expose] public section

/-!
# Shared: frames follow the automorphism `v ↦ y ⊕ σ (y ⊕ v)` of the hypercube

Common proof of the `hframe_g` helper repeated in six `HypercubeUPath3Claw…` files.  Each file
defines its own `gT σ y v := fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`; the lemma
here is stated for the written-out function, so each file's `hframe_g` is a one-line application.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `hframe_g_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HframeG

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Frames follow the automorphism** (`gT σ y` written out): the frame `σ` at the image of `p`
is the image of the frame `1` at `p`. -/
theorem hframe_g_aux {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p z : Fin d → Bool) :
    hframe (fun l => xor (y l) (xor (y (σ.symm l)) (p (σ.symm l)))) σ z =
      fun l => xor (y l) (xor (y (σ.symm l)) (hframe p 1 z (σ.symm l))) := by
  funext l
  simp [hframe, OneSymmApply.one_symm_apply]

end MobilityMatters.Survey.GatheringObliviousGraphs.HframeG
