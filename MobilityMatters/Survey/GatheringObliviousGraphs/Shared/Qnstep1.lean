module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone

@[expose] public section

/-!
# Shared opening step 1 of the three-robot hypercube P3 runs

Source: [Cicerone2025Gathering] Corollary 1 p.8 (opening of the `HypercubeUPath3EndOutHighCOutTAQNbr*` runs).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, round 1: the robot at `flipR y a` sees the equilateral triangle and moves to `y` | `qnStep1` | PROVED (CONDITIONAL on the stated rule answer `hT`) |

The proof is the one formerly copied in `...RNear`, `...ROutFInBack` and `...RStay`; the view without
multiplicity depends only on the set of occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep1
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Round 1: the robot at `flipR y a` (frame `1`) sees the equilateral triangle in either order
of the occupied nodes and moves to `y`. -/
theorem qnStep1 {d : ℕ} (u : HRule) (y : Fin d → Bool) (a b f : Fin d)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a) :
    y = hdest (flipR y a) 1
      (u.move d (hview .none ![flipR y f, flipR y a, flipR y b] (flipR y a) 1)) := by
  have hv : hview .none ![flipR y f, flipR y a, flipR y b] (flipR y a) 1 =
      hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1 := by
    funext z
    simp only [Qnviewnone.qnViewNone, Qnvectorocc.qnVectorOcc]
    congr 1
    exact propext (by tauto)
  rw [hv, hT, Qndestsome.qnDestSome]
  exact (flipR_flipR y a).symm

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep1
