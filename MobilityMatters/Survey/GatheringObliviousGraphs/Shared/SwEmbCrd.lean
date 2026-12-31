module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# The 4-cube embedding `sw_emb` reads the bit `m` on the coordinate `sw_crd m`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (shared helper of the round-robin
hypercube refutations `HypercubeUPath3StarSideWOutT*`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper for Corollary 1 p.8 | `SwEmbCrd.sw_emb_crd_of_ne` | PROVED |

Each user file has its own structure `SwNe` of distinct coordinates, so the lemma takes the six
inequalities of `SwNe` as separate hypotheses; each file keeps `sw_emb_crd` as a one-line
application.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.SwEmbCrd

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08.Cube4

/-- On the coordinate `m` of the 4-cube spanned by distinct `a, b, e, i`, the embedding of the
local word `u` reads the bit `m` of `u`. -/
theorem sw_emb_crd_of_ne {d : ℕ} {a b e i : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hai : a ≠ i)
    (hbe : b ≠ e) (hbi : b ≠ i) (hei : e ≠ i) (u : SV) (m : Fin 4) :
    sw_emb a b e i u (sw_crd a b e i m) = sw_vc u m := by
  fin_cases m <;>
    simp [sw_emb, sw_crd, sw_vc, hab, hae, hai, hbe, hbi, hei, Ne.symm hab, Ne.symm hae,
      Ne.symm hai, Ne.symm hbe, Ne.symm hbi, Ne.symm hei]

end MobilityMatters.Survey.GatheringObliviousGraphs.SwEmbCrd
