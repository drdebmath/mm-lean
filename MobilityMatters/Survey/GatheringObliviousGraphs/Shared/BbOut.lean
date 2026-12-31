module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd8

@[expose] public section

/-!
# Off the directions `a, b, e` a code changes no coordinate

Shared helper of the hypercube round-robin lassos on the cube of `y` along `a, b, e`
([Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8; codes `0 … 7`, bits `a = 1`, `b = 2`,
`e = 4`).  Each lasso file defines its bit table `tb` and the offset
`bB a b e n l = xor (l = a ∧ tb n 0) (xor (l = b ∧ tb n 1) (l = e ∧ tb n 2))`; its `bB_out` is
`bB_out_gen tb n hl`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey row) | `bB_out_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.BbOut

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (dir3)

/-- **Off the directions `a, b, e` every offset is `false`**: for any bit table `tb`, a coordinate
`l` that is none of `dir3 a b e 0, 1, 2` is not flipped by the code `n` (the proof is
`GNd8.bBg_out`). -/
theorem bB_out_gen {d : ℕ} (tb : Fin 8 → Fin 3 → Bool) {a b e : Fin d} (n : Fin 8) {l : Fin d}
    (hl : ∀ j, dir3 a b e j ≠ l) :
    xor (decide (l = a) && tb n 0) (xor (decide (l = b) && tb n 1) (decide (l = e) && tb n 2)) =
      false :=
  MobilityMatters.Survey.GatheringObliviousGraphs.GNd8.bBg_out tb n hl

end MobilityMatters.Survey.GatheringObliviousGraphs.BbOut
