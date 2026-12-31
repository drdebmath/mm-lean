module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWOut

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, dimension at least 4, the centre and the star leave, the next leaf stays, the far node leaves the cube of a, b, f, g, then the robot at z leaves the cube of a, b, f, g, h

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2046
(`path3_bad_endOut_high_cOut_tOut_qStay_rOut`, `HypercubeUPath3EndOutHighCOutTFQStayROut.lean`), split by
the answer `Z` of the rule at the view of the robot at `flipR y b` (frame `1`, occupied
`flipR (flipR (flipR y a) g) h`, `flipR y b`, `flipR y f`): here the robot at z leaves the cube of a, b, f, g, h.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at z leaves the cube of a, b, f, g, h | `path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut` | PROVED from the subtask lemmas `..._zOut_wStay`, `..._wIn`, `..._wOut` (subtasks #2284, #2285, #2286) |

**Proof.** The run from known views is forced one round further: after `z` moves to
`Z' = flipR z c` (`hZ`), the next robot (RR order `y, x, z`), at `w = flipR y f`, sees the
occupancy `{P', Z', w}` (relative to `w`: `P'` differs in `a, f, g, h`, `Z'` in `b, c, f`), with no
known answer; a tower would add a fourth occupied node.  The proof splits by the answer `W` at that
view: stay, `f` (back to `y`), a coordinate of `{a, g, h}` (towards `P'`), `b` or `c` (towards `Z'`),
or a fresh coordinate.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- At the view `Z`, the robot at z leaves the cube of a, b, f, g, h. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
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
    (hZ : u.move d (hview .none ![flipR (flipR (flipR y a) g) h, flipR y b, flipR y f] (flipR y b) 1) = some c) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  cases hW : u.move d (hview .none ![flipR (flipR (flipR y a) g) h, flipR (flipR y b) c, flipR y f] (flipR y f) 1) with
  | none =>
    exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWStay.path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut_wStay
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT hQ h hha hhb hhf hhg hR c hca hcb hcf hcg hch hZ hW
  | some j =>
    by_cases hjo : j = f ∨ j = a ∨ j = g ∨ j = h ∨ j = b ∨ j = c
    · exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWIn.path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut_wIn
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT hQ h hha hhb hhf hhg hR c hca hcb hcf hcg hch hZ j hjo hW
    · simp only [not_or] at hjo
      obtain ⟨hjf, hja, hjg, hjh, hjb, hjc⟩ := hjo
      exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOutWOut.path3_bad_endOut_high_cOut_tOut_qStay_rOut_zOut_wOut
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT hQ h hha hhb hhf hhg hR c hca hcb hcf hcg hch hZ j hja hjb hjc hjf hjg hjh hW

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZOut
