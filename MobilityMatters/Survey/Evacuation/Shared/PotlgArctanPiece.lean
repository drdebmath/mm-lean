module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools

@[expose] public section

/-!
# Shared `arctan` piece bound by the degree-9 Taylor polynomial (potential step, Evacuation disk-priority)

One `arctan` piece over `[u, u + d]` with `u ≥ u₁ ≥ 0` is bounded by `κ T(w)` where
`w = d / (1 + κ² u₁ (u₁ + d))` and `T` is the degree-9 Taylor polynomial of `arctan`.
Hub task 5088 deduplicates `potLg_arctan_piece`
(`Rows/DiskPriorityPotentialLeftBoundLarge.lean`) and `potMid_arctan_piece`
(`Rows/DiskPriorityPotentialLeftBoundMid.lean`), which are now one-line applications of this
lemma. No survey claim.

| source | Lean name | status |
| --- | --- | --- |
| `arctan((u+d)κ) - arctan(uκ) ≤ κ T(d / (1 + κ² u₁ (u₁ + d)))` for `0 ≤ u₁ ≤ u`, `0 ≤ d`, `0 ≤ κ` (hub task 5088) | `potlg_arctan_piece` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper in
/-- One `arctan` piece over `[u, u + d]`, `u ≥ u₁ ≥ 0`, bounded by the Taylor polynomial at
`w = d / (1 + κ² u₁ (u₁ + d))`. -/
lemma potlg_arctan_piece (κ u u1 d : ℝ) (hκ : 0 ≤ κ) (hu1 : 0 ≤ u1) (hu : u1 ≤ u)
    (hd : 0 ≤ d) :
    Real.arctan ((u + d) * κ) - Real.arctan (u * κ) ≤
      κ * (d / (1 + κ ^ 2 * u1 * (u1 + d)) -
        κ ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 3 / 3 +
        (κ ^ 2) ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 5 / 5 -
        (κ ^ 2) ^ 3 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 7 / 7 +
        (κ ^ 2) ^ 4 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 9 / 9) := by
  have hu0 : 0 ≤ u := hu1.trans hu
  rw [arctan_sub_eq_of_nonneg (mul_nonneg hu0 hκ) (mul_nonneg (by linarith) hκ)]
  set w := d / (1 + κ ^ 2 * u1 * (u1 + d)) with hw
  have hden1 : 0 < 1 + κ ^ 2 * u1 * (u1 + d) := by positivity
  have hw0 : 0 ≤ w := div_nonneg hd hden1.le
  have hmono : ((u + d) * κ - u * κ) / (1 + u * κ * ((u + d) * κ)) ≤ κ * w := by
    have e : (u + d) * κ - u * κ = κ * d := by ring
    have e2 : 1 + u * κ * ((u + d) * κ) = 1 + κ ^ 2 * u * (u + d) := by ring
    rw [e, e2, hw, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hκ
    apply div_le_div_of_nonneg_left hd hden1
    have : u1 * (u1 + d) ≤ u * (u + d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg κ)]
  refine (Real.arctan_mono hmono).trans ?_
  refine (arctan_le_taylor9 (mul_nonneg hκ hw0)).trans (le_of_eq ?_)
  ring

end MobilityMatters.Survey.Evacuation.Shared
