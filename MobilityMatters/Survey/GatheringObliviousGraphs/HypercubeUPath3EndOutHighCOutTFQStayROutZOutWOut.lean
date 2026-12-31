module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ROutZShared

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, dimension at least 4, the robot at z leaves the cube of a, b, f, g, h, then the robot at w leaves the cube of a, b, c, f, g, h

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2224
(`path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut`, `HypercubeUPath3EndOutHighCOutTFQStayROutZOut.lean`), split by
the answer `W` of the rule at the view of the robot at `flipR y f` (frame `1`, occupied
`flipR (flipR (flipR y a) g) h`, `flipR (flipR y b) c`, `flipR y f`): here the robot at w leaves the cube of a, b, c, f, g, h.

The adversary does not need the answers `T`, `Q`, `R`, `Z` or `W`: it is the adversary of the
sibling `path3_bad_endOut_high_cOut_tOut_qStay_rOut_zFar` (`HypercubeUPath3EndOutHighCOutTFQStayROutZFar.lean`,
with the helpers of `HypercubeUPath3ROutZShared.lean`): three robots at x, z, y, RR order x, z, y,
frames chosen each round, keep the run safe (never two robots meeting next to the third, never a
three-node path occupied); the one dangerous combination of the pair view `D` and the view `U` is
refuted by an explicit periodic run (`zf_loop`).  Only `hE`, `hC` (with `hab`, `hea`, `heb`,
`hfa`, `hfb`) are used.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at w leaves the cube of a, b, c, f, g, h | `path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut_wOut` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ROutZShared

set_option linter.unusedVariables false in
/-- At the view `W`, the robot at w leaves the cube of a, b, c, f, g, h. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut_wOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = some h)
    (c : Fin d) (hca : c ≠ a) (hcb : c ≠ b) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hZ : u.move d (hview .none ![flipR (flipR (flipR y a) g) h, flipR y b, flipR y f] (flipR y b) 1) = some c)
    (j : Fin d) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) (hjf : j ≠ f) (hjg : j ≠ g) (hjh : j ≠ h)
    (hW : u.move d (hview .none ![flipR (flipR (flipR y a) g) h, flipR (flipR y b) c, flipR y f] (flipR y f) 1) = some j) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let A : zfConf d := ![flipR y a, flipR y b, y]
  let P := flipR (flipR y a) e
  let D := u.move d (hview .none ![y, P] y 1)
  let U := u.move d (hview .none ![flipR y b, y, P] (flipR y b) 1)
  refine ⟨3, by decide, A, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · by_cases hbad : zfTowards D a e ∧ U = some b
    · exact zf_loop hd u y hab hea hE D rfl hbad.2 hbad.1
    · apply zf_invariant hd u A (zfSafe (zfTowards D a e))
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact (hab (zf_flip_index h)).elim
        · exact (zf_flip_ne y a h).elim
        · exact (zf_flip_ne y b h).elim
      · exact zf_safe_step u y hab hea heb hfa hfb hE hC D U rfl rfl hbad
      · intro c hc
        by_cases he : c 0 = c 1
        · exact ⟨0, 2, (hc.1 he).1⟩
        · exact ⟨0, 1, he⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWOut
