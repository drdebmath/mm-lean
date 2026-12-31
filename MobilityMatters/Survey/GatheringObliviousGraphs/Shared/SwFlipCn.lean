module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# Shared 4-cube lemma: flipping a coordinate of the 4-cube

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] Corollary 1 p.8 (helper of the P3 star-side lower-bound cases) | `SwFlipCn.flip_cN` | PROVED |

Flipping the coordinate `sw_crd a b e i c` of the node `sw_cN y a b e i v` of the 4-cube spanned at
`y` gives the node `v ⊕ unit c`.  It was copied verbatim into three files
(`HypercubeUPath3StarSideWOutT{OntoDStay,StayXOntoZToward,TowardXToY}`); they now apply it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.SwFlipCn

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08.Cube4

/-- Flipping the coordinate `c` of the 4-cube at the node `v` gives the node `v ⊕ unit c`. -/
theorem flip_cN {d : ℕ} (y : SWd d) (a b e i : Fin d) (v : SV) (c : Fin 4) :
    flipR (sw_cN y a b e i v) (sw_crd a b e i c) = sw_cN y a b e i (sw_vx v (sw_unitV c)) := by
  have hu : ∀ l, sw_emb a b e i (sw_unitV c) l = decide (l = sw_crd a b e i c) := by
    intro l
    fin_cases c <;> simp [sw_emb, sw_unitV, sw_crd] <;> congr
  funext l
  show xor (xor (y l) (sw_emb a b e i v l)) (decide (l = sw_crd a b e i c)) =
    xor (y l) (sw_emb a b e i (sw_vx v (sw_unitV c)) l)
  rw [sw_emb_vx, hu]
  exact Bool.xor_assoc _ _ _

end MobilityMatters.Survey.GatheringObliviousGraphs.SwFlipCn
