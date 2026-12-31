module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# Injectivity of the 4-cube embedding `sw_cN`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (shared helper of the round-robin
hypercube refutations `HypercubeUPath3StarSideWOutT*`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper for Corollary 1 p.8 | `SwCnInj.sw_cN_inj_of_crd` | PROVED |

Each user file has its own structure `SwNe` of distinct coordinates, so the lemma is abstracted over
the one consequence of `SwNe` it needs: `sw_emb` reads the bit `m` on the coordinate `sw_crd m`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.SwCnInj

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08.Cube4

/-- Distinct local words give distinct nodes of `Q_d`, given that the embedding reads bit `m` on
the coordinate `sw_crd a b e i m` (true when `a, b, e, i` are distinct). -/
theorem sw_cN_inj_of_crd {d : ℕ} (y : SWd d) {a b e i : Fin d}
    (hcrd : ∀ (u : SV) (m : Fin 4), sw_emb a b e i u (sw_crd a b e i m) = sw_vc u m)
    {v w : SV} (hvw : sw_cN y a b e i v = sw_cN y a b e i w) : v = w := by
  have g : ∀ m, sw_vc v m = sw_vc w m := fun m => bool_xor_left_cancel _ _ _ (by
    have h1 := congrFun hvw (sw_crd a b e i m)
    simp only [sw_cN, hcrd] at h1
    exact h1)
  exact Prod.ext (g 0) (Prod.ext (g 1) (Prod.ext (g 2) (g 3)))

end MobilityMatters.Survey.GatheringObliviousGraphs.SwCnInj
