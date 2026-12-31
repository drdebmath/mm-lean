module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview

@[expose] public section

/-!
# Shared helper `qnViewNone`: the view without multiplicity detection is an occupancy test

Documented shared entry point for the repeated private helper `qnViewNone` of the
`HypercubeUPath3EndOutHighCOutTAQNbrR*` files (`RNear`, `ROutFInBack`, `RStay`; task #5079).
With no multiplicity detection, the view of the robot at `p` with frame `π` shows `1` at the local
node `z` exactly when some robot occupies the global node `hframe p π z`, and `0` otherwise.

The proof already lives once in the lower dependency `Shared.Qnpairview.viewNone` (which every
branch imports); this module only gives it the branches' name, so no proof is copied.
Source context: [Cicerone2025Gathering] Corollary 1 p.8 (helper only, no survey claim).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone.qnViewNone` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- **The view without multiplicity detection is an occupancy test.** The robot at `p` with frame
`π` sees `1` at the local node `z` iff some robot of `c` sits at `hframe p π z`, else `0`. -/
theorem qnViewNone {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 :=
  Shared.Qnpairview.viewNone c p π z

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone
