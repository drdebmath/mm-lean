module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import MobilityMatters.Survey.Evacuation.Shared.PotlgWBounds
public import MobilityMatters.Survey.Evacuation.Shared.PotlgArctanPiece
public import MobilityMatters.Survey.Evacuation.Shared.DupPotlgArctanSubLe

@[expose] public section

/-!
# Shared helper of the potential step: the split `arctan` difference

Hub task 6671 deduplicates the helper that `Rows/DiskPriorityPotentialLeftBoundLarge.lean`
(`potLg_arctan_total`) and `Rows/DiskPriorityPotentialLeftBoundMid.lean`
(`potMid_arctan_total`) proved with identical statements and proofs; the old names are now
one-line applications. No survey claim.

| source | Lean name | status |
| --- | --- | --- |
| `arctan` difference over `[y, y + a]` split at `y + aL/2`, `y + aL` | `potlg_arctan_total` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

/-- The `arctan` difference over `[y, y + a]`, `a ≥ aL`, split at `y + aL/2` and `y + aL`. -/
lemma potlg_arctan_total (κ y y1 a aL μl μu w1L w1U w2L w2U : ℝ) (hκ : 0 ≤ κ)
    (hμ1 : μl ≤ κ ^ 2) (hμ2 : κ ^ 2 ≤ μu) (n0 : 0 ≤ y1) (hy1 : y1 ≤ y) (naL : 0 ≤ aL)
    (ha : aL ≤ a) (nμ : 0 ≤ μl)
    (n11 : 0 ≤ w1L) (n12 : 0 ≤ w1U) (n11' : w1L * (1 + μu * y1 * (y1 + aL / 2)) ≤ aL / 2)
    (n12' : aL / 2 ≤ w1U * (1 + μl * y1 * (y1 + aL / 2)))
    (n14 : 0 ≤ w2L) (n15 : 0 ≤ w2U)
    (n14' : w2L * (1 + μu * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)) ≤ aL / 2)
    (n15' : aL / 2 ≤ w2U * (1 + μl * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2))) :
    Real.arctan ((y + a) * κ) - Real.arctan (y * κ) ≤ κ * ((a - aL) + ((w1U - μl * w1L ^ 3 / 3 + μu
        ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 +
        μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U ^ 9 / 9))) := by
  have hy0 : 0 ≤ y := n0.trans hy1
  have P1 : Real.arctan ((y + a) * κ) - Real.arctan ((y + aL) * κ) ≤ κ * (a - aL) := by
    have := potlg_arctan_sub_le (u := (y + aL) * κ) (v := (y + a) * κ) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hκ)
    linarith
  have P2 := potlg_arctan_piece κ (y + aL / 2) (y1 + aL / 2) (aL / 2) hκ (by linarith)
    (by linarith) (by linarith)
  have P3 := potlg_arctan_piece κ y y1 (aL / 2) hκ n0 hy1 (by linarith)
  rw [show y + aL / 2 + aL / 2 = y + aL by ring] at P2
  have hw1 := potlg_w_bounds (κ ^ 2) μl μu (aL / 2) y1 (y1 + aL / 2) w1L w1U hμ1 hμ2 n0
    (by linarith) nμ n11 n12 n11' n12'
  have hw2 := potlg_w_bounds (κ ^ 2) μl μu (aL / 2) (y1 + aL / 2) (y1 + aL / 2 + aL / 2) w2L w2U
    hμ1 hμ2 (by linarith) (by linarith) nμ n14 n15 n14' n15'
  have T1b := potlg_T_le hw1.1 hw1.2 n11 hμ1 hμ2 nμ
  have T2b := potlg_T_le hw2.1 hw2.2 n14 hμ1 hμ2 nμ
  have k1 := mul_le_mul_of_nonneg_left T1b hκ
  have k2 := mul_le_mul_of_nonneg_left T2b hκ
  have e : κ * ((a - aL) + ((w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 +
      μu ^ 4 * w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7
      + μu ^ 4 * w2U ^ 9 / 9))) = κ * (a - aL) + κ * (w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5
      - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9 / 9) + κ * (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^
      5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U ^ 9 / 9) := by ring
  rw [e]
  linarith

end MobilityMatters.Survey.Evacuation.Shared
