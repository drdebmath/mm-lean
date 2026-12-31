module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar

@[expose] public section

/-!
# Shared: clockwise angles between vertices of a regular polygon

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.11 pp. 66–67 (helpers) | `ucf_cw_polar`, `ucf_poly_cw`, `ucf_poly_w` | PROVED |

Replaces the identical proofs `acc_poly_cw`, `acc_poly_w` (AsyncManyLinkConcordance) and
`dfps_poly_cw`, `dfps_poly_w` (DupFsuoPolyStep), which are now thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For `0 < r`, the clockwise angle `cw c` between the polar points of radius `r` and angles `s`, `t` around `c` is `s - t` reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. -/
theorem ucf_cw_polar (c : P) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    cw c (c + !₂[r * Real.cos s, r * Real.sin s]) (c + !₂[r * Real.cos t, r * Real.sin t]) =
      toIcoMod Real.two_pi_pos 0 (s - t) := by
  unfold cw
  rw [ucf_arg_polar c hr, ucf_arg_polar c hr,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) s,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t]
  rw [show s - toIocDiv Real.two_pi_pos (-Real.pi) s • (2 * Real.pi) -
      (t - toIocDiv Real.two_pi_pos (-Real.pi) t • (2 * Real.pi)) =
      (s - t) + (toIocDiv Real.two_pi_pos (-Real.pi) t -
        toIocDiv Real.two_pi_pos (-Real.pi) s) • (2 * Real.pi) by rw [sub_zsmul]; abel]
  exact toIcoMod_add_zsmul _ _ _ _

/-- The clockwise angle from `polyVertex c r φ n a` to `polyVertex c r φ n j` is `2 * Real.pi * a / n - 2 * Real.pi * j / n` reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. Only `0 < r` is assumed. -/
theorem ucf_poly_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) (n a j : ℕ) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n j) =
      toIcoMod Real.two_pi_pos 0 (2 * Real.pi * a / n - 2 * Real.pi * j / n) := by
  unfold polyVertex
  rw [ucf_cw_polar c hr]
  congr 1
  ring

/-- For `0 < n` and `m < n`, stepping `m` places backwards from vertex `a` of the regular `n`-gon, to `polyVertex c r φ n ((a + n - m) % n)`, moves clockwise by exactly `2 * m * Real.pi / n`. -/
theorem ucf_poly_w (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ)
    {m : ℕ} (hm : m < n) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n ((a + n - m) % n)) =
      2 * m * Real.pi / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ucf_poly_cw c hr]
  have hd := Nat.mod_add_div (a + n - m) n
  have hdR : (((a + n - m) % n : ℕ) : ℝ) + n * (((a + n - m) / n : ℕ) : ℝ) = a + n - m := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) hd
    simp only [Nat.cast_add, Nat.cast_mul] at h
    rw [h, Nat.cast_sub (by omega), Nat.cast_add]
  have he : 2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (((a + n - m) % n : ℕ) : ℝ) / n =
      2 * m * Real.pi / n + ((((a + n - m) / n : ℕ) : ℤ) - 1) • (2 * Real.pi) := by
    rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [show (((a + n - m) % n : ℕ) : ℝ) = a + n - m - n * (((a + n - m) / n : ℕ) : ℝ) by
      linarith]
    field_simp
    ring
  rw [he, toIcoMod_add_zsmul, fc_tm_nonneg (by positivity)]
  rw [div_lt_iff₀ hnR]
  have : (m : ℝ) < n := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
