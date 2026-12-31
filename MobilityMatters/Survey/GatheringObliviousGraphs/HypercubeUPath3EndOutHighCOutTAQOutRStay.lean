module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWFar
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWOut

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = out of the cube of a, b, f, R = stay

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1492
(`path3_bad_endOut_high_cOut_tCentre_qOut`, `HypercubeUPath3EndOutHighCOutTAQOut.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after three single robots in
the RR order `y, x, z` moved: the centre to `flipR y f`, the leaf `x` to `y`, the endpoint `z` to
`flipR (flipR y a) b`; then the robot at `flipR y f` left along a fresh coordinate `g` (`hQ`).  The
robot at `y` sees `y`, `flipR (flipR y f) g` and `flipR (flipR y a) b` (two nodes at distance 2 on
disjoint coordinate pairs).  Branch: the robot at `y` stays (`hR`).

Split (hub task #1607) by the answer `W` of the rule at the next view: the robot at
`flipR (flipR y a) b` (frame `1`) sees the same three nodes.  Stay (`...WStay`, #2105), along `a` or
`b` (`...WIn`, #2106), along `f` or `g` (`...WFar`, #2107), along a fifth coordinate (`...WOut`,
#2108).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view leaves along a fresh coordinate, then the robot at `y` stays | `path3_bad_endOut_high_cOut_tCentre_qOut_rStay` | PROVED from the subtask lemmas `..._w_stay`, `..._w_in`, `..._w_far`, `..._w_out` (stubs of the #1607 split) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- At the view `R` the robot stays. -/
theorem path3_bad_endOut_high_cOut_tCentre_qOut_rStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some g)
    (hR : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  cases hW : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] (flipR (flipR y a) b) 1) with
  | none =>
    exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWStay.path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_stay
      u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC hT g hga hgb hgf hQ hR hW
  | some h =>
    by_cases hin : h = a ∨ h = b
    · exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWIn.path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_in
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC hT g hga hgb hgf hQ hR h hin hW
    · by_cases hfg : h = f ∨ h = g
      · exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWFar.path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_far
          u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC hT g hga hgb hgf hQ hR h hfg hW
      · simp only [not_or] at hin hfg
        exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWOut.path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_out
          u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC hT g hga hgb hgf hQ hR h hin.1 hin.2 hfg.1 hfg.2 hW

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStay
