module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply

@[expose] public section

/-!
# Shared: frames follow the automorphism `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` of the hypercube

Common proof of the `hframe_gG` helper repeated in `HypercubeUPath3ClawStayQLeafRCommonTStar.lean`,
`HypercubeUPath3ClawStayQLeafRShiftTIn.lean` and `HypercubeUPath3ClawStayQLeafRShiftTStay.lean`.
Each file defines its own `gT σ y v := fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))` and
`gG σ y T v := fun l => xor (T l) (gT σ y v l)`; the lemma here is stated for the written-out
function, so each file's `hframe_gG` is a one-line application (by definitional unfolding).

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `hframe_gG_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HframeGg

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Frames follow the automorphism** (`gG σ y T` written out): the frame `σ` at the image of `p`
under `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` is the image of the frame `1` at `p`. -/
theorem hframe_gG_aux {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T p z : Fin d → Bool) :
    hframe (fun l => xor (T l) (xor (y l) (xor (y (σ.symm l)) (p (σ.symm l))))) σ z =
      fun l => xor (T l) (xor (y l) (xor (y (σ.symm l)) (hframe p 1 z (σ.symm l)))) := by
  funext l
  simp [hframe, OneSymmApply.one_symm_apply]

end MobilityMatters.Survey.GatheringObliviousGraphs.HframeGg
