module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome

@[expose] public section

/-!
# Round 3 of the P3 opening: the robot at `flipR y f` moves onto `y`

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbr{RNear,RStay,ROutFInBack}` files
([Cicerone2025Gathering] Corollary 1 p.8).  Source → Lean name → status:

| Source | Lean name | Status |
| --- | --- | --- |
| Cor. 1 p.8, round 3 (answer `hQ`) | `qnStep3` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep3

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Round 3: after the long-hook answer `hQ = some f`, the robot at `flipR y f` (frame `1`)
moves back onto `y`. -/
theorem qnStep3 {d : ℕ} (u : HRule) (y : Fin d → Bool) (a b f : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1)) := by
  rw [hQ, Shared.Qndestsome.qnDestSome]
  exact (flipR_flipR y f).symm

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep3
