module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Shared: the relabelling of the hypercube commutes with moving in a frame

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 (hypercube lower bounds) | `map_frame`, `map_dest` | PROVED |

Deduplicates the helper `zf_map_dest` (with its auxiliary `zf_map_frame`) that was copied into the
five `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapDest

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- The relabelling `p ↦ (i ↦ q i xor (y (π⁻¹ i) xor p (π⁻¹ i)))` commutes with the frame
translation by `z`. -/
theorem map_frame {d : ℕ} (q y p z : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    (fun p : Fin d → Bool => fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i))))
        (hframe p 1 z) =
      hframe ((fun p : Fin d → Bool => fun i =>
        xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) p) π z := by
  funext i
  change xor (q i) (xor (y (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) (z (π.symm i))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- The relabelling carries the move `m` in frame `1` to the move `m` in frame `π`. -/
theorem map_dest {d : ℕ} (q y p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    (fun p : Fin d → Bool => fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i))))
        (hdest p 1 m) =
      hdest ((fun p : Fin d → Bool => fun i =>
        xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) p) π m := by
  cases m with
  | none => rfl
  | some i => exact map_frame q y p (unitW i) π

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapDest
