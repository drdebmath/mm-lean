module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# The relabelling commutes with flipping one coordinate

Shared proof of the helper `zf_map_flip` repeated in the
`HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files: the relabelling
`p ↦ q xor (y xor p) ∘ π⁻¹` sends a flip of coordinate `i` of `p` to a flip of
coordinate `π i` of the image.  The map is written out as a lambda here, as in
`Shared.ZfMapBase`; each file applies this lemma to its own local `zfMap`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 (relabelling of nodes by an automorphism) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapFlip.map_flip` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapFlip

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping coordinate `i` before relabelling is flipping coordinate `π i` after. -/
theorem map_flip {d : ℕ} (q y p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (i : Fin d) :
    (fun p : Fin d → Bool => fun j => xor (q j) (xor (y (π.symm j)) (p (π.symm j))))
        (flipR p i) =
      flipR ((fun p : Fin d → Bool => fun j =>
        xor (q j) (xor (y (π.symm j)) (p (π.symm j)))) p) (π i) := by
  funext j
  have he : (π.symm j = i) ↔ (j = π i) := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · rintro rfl
      exact π.symm_apply_apply i
  show xor (q j) (xor (y (π.symm j)) (xor (p (π.symm j)) (decide (π.symm j = i)))) =
    xor (xor (q j) (xor (y (π.symm j)) (p (π.symm j)))) (decide (j = π i))
  have hdec : decide (π.symm j = i) = decide (j = π i) := by
    by_cases h1 : π.symm j = i <;> by_cases h2 : j = π i
    · simp [h1, h2]
    · exact absurd (he.mp h1) h2
    · exact absurd (he.mpr h2) h1
    · simp [h1, h2]
  rw [hdec]
  cases q j <;> cases y (π.symm j) <;> cases p (π.symm j) <;> cases decide (j = π i) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapFlip
