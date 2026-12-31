module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared: the automorphism `v ↦ y ⊕ σ (y ⊕ v)` of the hypercube carries steps to steps

Common proof of the `gT_flipR` helper repeated in four `HypercubeUPath3ClawOutQStayROnto…`
files.  Each file defines its own `gT σ y v := fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))`;
the lemma here is stated for the written-out function, so each file's `gT_flipR` is a one-line
application.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `gt_flipR_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GtFlipr

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR)

/-- **Steps follow the automorphism** (`gT σ y` written out): the image of the neighbour of `v`
along `j` is the neighbour of the image of `v` along `σ j`. -/
theorem gt_flipR_aux {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Fin d → Bool) (j : Fin d) :
    (fun l => xor (y l) (xor (y (σ.symm l)) (flipR v j (σ.symm l)))) =
      flipR (fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))) (σ j) := by
  funext l
  simp [flipR, Equiv.symm_apply_eq]

end MobilityMatters.Survey.GatheringObliviousGraphs.GtFlipr
