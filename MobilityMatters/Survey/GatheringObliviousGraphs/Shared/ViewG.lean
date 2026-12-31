module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeG

@[expose] public section

/-!
# Shared helper: views follow the automorphism `v ↦ y ⊕ σ (y ⊕ v)`

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 (hypercube, round robin) | `view_g_aux` | PROVED |

The automorphism `gT σ y` is written out, as in `Shared/HframeG.lean`; the per-file `view_g`
of six hypercube path files is a thin application of `view_g_aux`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.ViewG

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (hviewN)

/-- **Views follow the automorphism** (`gT σ y` written out): a robot at the image of `p` in the
frame `σ` sees, in a configuration `c'` whose occupied nodes are the images of those of `c`, what
a robot at `p` sees in `c` in the frame `1`. -/
theorem view_g_aux {d k k' : ℕ} (σ : Equiv.Perm (Fin d)) (y : Fin d → Bool)
    (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool) (p : Fin d → Bool)
    (h : ∀ w, (∃ r, c' r = w) ↔
      (∃ r, (fun l => xor (y l) (xor (y (σ.symm l)) (c r (σ.symm l)))) = w)) :
    hview .none c' (fun l => xor (y l) (xor (y (σ.symm l)) (p (σ.symm l)))) σ =
      hview .none c p 1 := by
  funext z
  rw [hviewN, hviewN, HframeG.hframe_g_aux]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, GtInj.gt_inj_aux σ y _ _ hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.ViewG
