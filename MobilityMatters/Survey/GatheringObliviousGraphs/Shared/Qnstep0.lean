module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc

@[expose] public section

/-!
# Shared opening step 0 of the three-robot hypercube P3 runs

Source: [Cicerone2025Gathering] Corollary 1 p.8 (opening of the `HypercubeUPath3EndOutHighCOutTAQNbr*` runs).

| Source | Lean name | Status |
| --- | --- | --- |
| Opening round 0 (corner answer `hC` moves the robot at `y` along `f`) | `qnStep0` | PROVED |

Factored out of `...RNear`, `...ROutFInBack` and `...RStay`, where the identical proof was copied.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep0

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Round 0: the robot at `y` (frame `1`) sees the occupied set `{y, y ⊕ e_a, y ⊕ e_b}` in either
listing order, so the corner answer `hC` moves it to `flipR y f`. -/
theorem qnStep0 {d : ℕ} (u : HRule) (y : Fin d → Bool) (a b f : Fin d)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f) :
    flipR y f = hdest y 1 (u.move d (hview .none ![y, flipR y a, flipR y b] y 1)) := by
  have h : ∀ x : Fin d → Bool, (∃ j : Fin 3, (![y, flipR y a, flipR y b] : Fin 3 → Fin d → Bool) j = x) ↔
      (∃ j : Fin 3, (![flipR y a, y, flipR y b] : Fin 3 → Fin d → Bool) j = x) := fun x => by
    simp only [Shared.Qnvectorocc.qnVectorOcc]; tauto
  have hv : hview .none ![y, flipR y a, flipR y b] y 1 =
      hview .none ![flipR y a, y, flipR y b] y 1 := by
    funext z
    simp only [Shared.Qnpairview.viewNone, h]
  rw [hv, hC, Shared.Qndestsome.qnDestSome]
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep0
