module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared: the far node of a three-node path in the hypercube differs from a second neighbour

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] Corollary 1 p.8 (helper: robots `1` and `2` stay apart) | `cb_P_ne` | PROVED |

For `a ≠ b` and `g ≠ a`, `flipR (flipR y a) g ≠ flipR y b` (they differ at coordinate `a`).
Replaces the identical copies `cb_P_ne`, `rb_P_ne`, `rs_P_ne` of the `HypercubeUPath3EndOutHighCOutTFQ…`
files; the old names remain as thin applications.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR)

/-- Flipping `a` then `g ≠ a` never reaches the neighbour `flipR y b` of `y`, `b ≠ a`. -/
theorem cb_P_ne {d : ℕ} (y : Fin d → Bool) {a b g : Fin d} (hab : a ≠ b) (hga : g ≠ a) :
    flipR (flipR y a) g ≠ flipR y b := by
  intro h
  have h1 := congrFun h a
  have hag : a ≠ g := hga.symm
  revert h1
  cases y a <;> simp [flipR, hab, hag]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe
