module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ObsRun

@[expose] public section

/-!
# What the observation rounds keep: `ox`, `kind` and `last`

One copy of the helper `obs_extra` for the radius-2 algorithm `r2Algo`, shared by
`TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA` and `TwoRadius2DepartCycleB` of the variant
`two_radius_2`. Each of those files keeps its old theorem name as a thin application of
`ObsExtra.obs_extra`.

| source | Lean name | status |
|---|---|---|
| `r2Algo` observation rounds | `obs_extra` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ObsExtra

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- The observation also keeps `ox`, `kind` and records the last view in `last`. -/
theorem obs_extra (w : CFInstance) (s : ℕ) (P : Fin w.k) (hact : Active w s P)
    (hm : (memAt w s P).mode = 2) (hc : (memAt w s P).cnt = 1) (hmv : (memAt w s P).moved = false) :
    ∀ k, k ≤ 4 → (memAt w (s + k) P).ox = (memAt w s P).ox ∧
      (memAt w (s + k) P).kind = (memAt w s P).kind ∧
      (0 < k → (memAt w (s + k) P).last = otherAt (viewOf w (s + k - 1) P))
  | 0, _ => ⟨rfl, rfl, fun h => absurd h (lt_irrefl 0)⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2, -⟩ := obs_extra w s P hact hm hc hmv k (by omega)
    obtain ⟨a, m2, c1, mv, -, -, -⟩ := ObsRun.obs_run w s P hact hm hc hmv k (by omega)
    have htr := tr_obs w.bound (memAt w (s + k) P) (viewOf w (s + k) P) m2 (by omega) mv
    have hmem : memAt w (s + (k + 1)) P = _ :=
      (memAt_succ_active w (s + k) P a).trans (congrArg Prod.fst htr)
    refine ⟨by rw [hmem]; exact ih1, by rw [hmem]; exact ih2, fun _ => ?_⟩
    rw [hmem, show s + (k + 1) - 1 = s + k by omega]

end MobilityMatters.Survey.CollisionFreeExploration.ObsExtra
