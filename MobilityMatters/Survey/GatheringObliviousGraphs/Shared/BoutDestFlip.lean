module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared: the destination of the answer `some j` on the hypercube

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): the answer `some j` read in frame `π` moves a robot at `p` along the coordinate `π j` | `hdest_some_xor` | PROVED |

The per-file copies `bout_dest_flip`, `dOutDest`, `vInDest`, `qf_hdest_some`, `cb_hdest`,
`hdest_some`, `rb_hdest` of the `HypercubeUPath3EndOutHighC…` files state this with their own
`flipR` (all defined as `fun l => xor (p l) (decide (l = i))`); each is now an application of
`hdest_some_xor`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The answer `some j`, read in the frame `π` of a robot at `p`, moves it to `p` with the
coordinate `π j` flipped (`flipR p (π j)` in the files that name it). -/
theorem hdest_some_xor {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = fun l => xor (p l) (decide (l = π j)) := by
  funext i
  simp [hdest, hframe, unitW, Equiv.symm_apply_eq]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
