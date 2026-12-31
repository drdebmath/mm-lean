module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Geometry
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Alg. 4): geometry of the North-cone destination

Stub of hub task #1722 (split).  Status: all lemmas PROVED (hub task #1785).

`destNCσ σ`: `ProgramNC.destNC` with the outward side `σ` as a parameter (a frame may reflect the
`x` axis, so in global coordinates a move is `destNCσ σ` for `σ = ±1`, equal to `sideS` when the
line of the mover is nonempty; compare `SafetyDest.destσ`).  `gruleNC σ`: `ProgramNC.ruleNC` with
`destNCσ σ`.

| source | Lean name | status |
|---|---|---|
| the side as a parameter | `slopeIdxNCσ`, `destNCσ`, `gruleNC`, `destNC_eq_destNCσ`, `ruleNC_eq_gruleNC` | DEFINED / PROVED (`rfl`) |
| a move has positive length | `epsNC_pos`, `destNCσ_ne` | PROVED |
| Alg. 4 l. 15-16, 19, 27: the move stays in the strip above the seen South robots | `destNCσ_strip` | PROVED |
| Alg. 4: the move is outward (side `σ`) | `destNCσ_side` | PROVED |
| Alg. 4 l. 7, 10, 20-23, 28-31 (cone areas): no robot on the rays through seen robots gets between a point of the move and another such robot | `destNCσ_sees_all` | PROVED |

Proof hints.  `destNCσ_strip`, `destNCσ_side`: copy `SafetyDest.destσ_strip`, `destσ_side` with
`epsNC ≤ epsS` (`epsNC_le_epsS`).  `destNCσ_sees_all`: for `a = p + α (x - p)`, `b = p + β (y - p)`,
`α, β ≥ 1`: if `crossAt p x y ≠ 0`, the distance from `p` to the line `ab` is at least
`αβ|cross|/(α‖x-p‖₁ + β‖y-p‖₁) ≥ |cross|/(‖x-p‖₁ + ‖y-p‖₁) ≥ shadowA ≥ 4 epsNC` while `|q - p| ≤ epsNC`
(as `SafetyDest.destσ_sees`, with `allPairs` in place of `shadowPairs`); if `crossAt p x y = 0`, `a`
and `b` lie on one line through `p`, which the move leaves at once (`slopeIdxNCσ` avoids its
direction; for `x` on the line of `p` the move is not horizontal), so `q`, `a`, `b` are not collinear.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC

open Classical in
/-- The slope index for the side `σ`: the least `k` such that the direction `(σ / (k + 1), -1)`
is parallel to no line from `p` through a seen robot off `p`. -/
noncomputable def slopeIdxNCσ (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : ℕ :=
  if h : ∃ k : ℕ, ∀ x ∈ O, x.1 ≠ p →
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) then Nat.find h else 0

/-- The destination for the side `σ`: down by `ε / 2` and sideways by `σ ε / (2 (k + 1))`. -/
noncomputable def destNCσ (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : P :=
  !₂[p 0 + epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1)), p 1 - epsNC p O / 2]

open Classical in
/-- `ProgramNC.ruleNC` with the destination `destNCσ σ`. -/
noncomputable def gruleNC (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if col = cFinal then (cFinal, p)
  else if col = cTransit then (if blocked p O then cTransit else cFinal, p)
  else if blocked p O then (cOff, p)
  else if ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty then (cFinal, p)
  else if endpoint p O then (cTransit, destNCσ σ p O)
  else (cOff, p)

/-- `destNC` is `destNCσ` at the side `sideS`. -/
theorem destNC_eq_destNCσ (p : P) (O : Finset (P × Fin 3)) :
    destNC p O = destNCσ (sideS p O) p O := rfl

/-- `ruleNC` is `gruleNC` at the side `sideS`. -/
theorem ruleNC_eq_gruleNC (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    ruleNC p col O = gruleNC (sideS p O) p col O := rfl

/-- The North-cone step is at most the step of `Program.dest`. -/
theorem epsNC_le_epsS (p : P) (O : Finset (P × Fin 3)) : epsNC p O ≤ epsS p O :=
  min_le_left _ _

/-- A seen robot off `p` has positive `ℓ¹` distance. -/
theorem nc_l1_pos_of_ne {p a : P} (h : a ≠ p) : 0 < l1At p a := by
  unfold l1At
  by_contra hc
  have h0 : a 0 - p 0 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (a 0 - p 0), abs_nonneg (a 1 - p 1)])
  have h1 : a 1 - p 1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (a 0 - p 0), abs_nonneg (a 1 - p 1)])
  exact h (Geometry.g_ext (sub_eq_zero.1 h0) (sub_eq_zero.1 h1))

/-- A nonzero cross product has both points off `p`. -/
theorem nc_ne_of_cross {p a b : P} (h : crossAt p a b ≠ 0) : a ≠ p ∧ b ≠ p := by
  constructor
  · rintro rfl; apply h; unfold crossAt; ring
  · rintro rfl; apply h; unfold crossAt; ring

/-- The cone-shadow bound `shadowA` is positive: the infimum over the finitely many pairs with nonzero cross product of `|cross| / (ℓ¹ + ℓ¹)` is positive (both points are off `p`), and the fallback value is `hS`, positive by `Geometry.g_hS_pos`. -/
theorem nc_shadowA_pos (p : P) (O : Finset (P × Fin 3)) : 0 < shadowA p O := by
  unfold shadowA
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro z hz
    unfold allPairs at hz
    obtain ⟨-, hc⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2⟩ := nc_ne_of_cross hc
    exact div_pos (abs_pos.2 hc) (add_pos (nc_l1_pos_of_ne h1) (nc_l1_pos_of_ne h2))
  · exact Geometry.g_hS_pos p O

/-- The step is positive. -/
theorem epsNC_pos (p : P) (O : Finset (P × Fin 3)) : 0 < epsNC p O := by
  unfold epsNC
  exact lt_min (Geometry.g_eps_pos p O) (by linarith [nc_shadowA_pos p O])

/-- The North-cone step `epsNC` is at most `hS p O / 4`, via `epsNC_le_epsS` and `Geometry.g_eps_le_hS`. -/
theorem nc_eps_le_hS (p : P) (O : Finset (P × Fin 3)) : epsNC p O ≤ hS p O / 4 :=
  le_trans (epsNC_le_epsS p O) (Geometry.g_eps_le_hS p O)

/-- The North-cone step `epsNC` is at most `shadowA p O / 4` (the second argument of the minimum defining `epsNC`). -/
theorem nc_eps_le_sh (p : P) (O : Finset (P × Fin 3)) : epsNC p O ≤ shadowA p O / 4 :=
  min_le_right _ _

/-- The `x`-coordinate of the move for side `σ`: `p 0 + epsNC p O / 2 * (σ / (k + 1))` with `k = slopeIdxNCσ σ p O`. -/
theorem nc_dest0 (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    destNCσ σ p O 0 = p 0 + epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1)) := by
  simp [destNCσ]

/-- The `y`-coordinate of the move for side `σ`: `p 1 - epsNC p O / 2`, i.e. down by half the step. -/
theorem nc_dest1 (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    destNCσ σ p O 1 = p 1 - epsNC p O / 2 := by
  simp [destNCσ]

/-- A move goes somewhere else. -/
theorem destNCσ_ne (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : destNCσ σ p O ≠ p := by
  intro h
  have h1 := congrArg (fun z : P => z 1) h
  simp only [nc_dest1] at h1
  linarith [epsNC_pos p O]

/-- The slope index for `σ = ±1` avoids every line from `p` through a seen robot off `p`. -/
theorem nc_slope (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3)) :
    ∀ x ∈ O, x.1 ≠ p →
      ((slopeIdxNCσ σ p O : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) := by
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hex : ∃ k : ℕ, ∀ x ∈ O, x.1 ≠ p →
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) := by
    refine ⟨∑ x ∈ O, ⌈|p 1 - x.1 1| / |x.1 0 - p 0|⌉₊, fun x hx hxp heq => ?_⟩
    have hB1 : (0 : ℝ) < ((∑ x ∈ O, ⌈|p 1 - x.1 1| / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) + 1 := by
      positivity
    by_cases hx0 : x.1 0 - p 0 = 0
    · rw [hx0, mul_zero] at heq
      have h1 : p 1 - x.1 1 = 0 := by
        rcases hσ with hs | hs <;> rw [hs] at heq <;> linarith
      exact hxp (Geometry.g_ext (sub_eq_zero.1 hx0) (by linarith))
    have habs0 : |x.1 0 - p 0| ≠ 0 := abs_ne_zero.2 hx0
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hB1] at habs
    have hle : |p 1 - x.1 1| / |x.1 0 - p 0| ≤
        ((∑ x ∈ O, ⌈|p 1 - x.1 1| / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast Finset.single_le_sum
          (f := fun x : P × Fin 3 => ⌈|p 1 - x.1 1| / |x.1 0 - p 0|⌉₊)
          (fun _ _ => Nat.zero_le _) hx)
    have hd : |p 1 - x.1 1| / |x.1 0 - p 0| =
        ((∑ x ∈ O, ⌈|p 1 - x.1 1| / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) + 1 := by
      rw [← habs]
      field_simp
    linarith
  unfold slopeIdxNCσ
  rw [dite_eq_left hex]
  exact @Nat.find_spec _ _ hex

/-- **The strip**: every point of the move but its start is strictly below `p` and strictly above
every seen robot South of `p`. -/
theorem destNCσ_strip (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    ∀ q ∈ segment ℝ p (destNCσ σ p O), q ≠ p → q 1 < p 1 ∧ ∀ x ∈ southL p O, x.1 1 < q 1 := by
  intro q hq hqp
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      rw [← h, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  have htle : t ≤ 1 := by linarith
  have hε := epsNC_pos p O
  have hq1 : (s • p + t • destNCσ σ p O) 1 = p 1 - t * (epsNC p O / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nc_dest1]
    rw [show s = 1 - t by linarith]
    ring
  have htε : t * epsNC p O ≤ epsNC p O := mul_le_of_le_one_left hε.le htle
  refine ⟨by rw [hq1]; nlinarith, fun x hx => ?_⟩
  rw [hq1]
  have hsN : (southL p O).Nonempty := ⟨x, hx⟩
  have hgap : gapS p O ≤ p 1 - x.1 1 := by
    unfold gapS
    rw [dite_eq_left hsN]
    have h2 := Finset.le_sup' (fun x : P × Fin 3 => x.1 1) hx
    linarith
  have hhS : hS p O = gapS p O := by
    unfold hS
    rw [ite_eq_left hsN]
  have hεle := nc_eps_le_hS p O
  have hpos := Geometry.g_hS_pos p O
  rw [hhS] at hεle hpos
  linarith

/-- **Outward**: every point of the move is on the side `σ` of `p`. -/
theorem destNCσ_side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3)) :
    ∀ q ∈ segment ℝ p (destNCσ σ p O), 0 ≤ σ * (q 0 - p 0) := by
  intro q hq
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hε := epsNC_pos p O
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hq0 : (s • p + t • destNCσ σ p O) 0 - p 0 =
      t * (epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1))) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nc_dest0]
    rw [show s = 1 - t by linarith]
    ring
  rw [hq0]
  have hk1 : (0 : ℝ) < (slopeIdxNCσ σ p O : ℝ) + 1 := by positivity
  calc (0 : ℝ) ≤ t * (epsNC p O / 2) * (1 / ((slopeIdxNCσ σ p O : ℝ) + 1)) :=
        mul_nonneg (mul_nonneg ht (half_pos hε).le) (by positivity)
    _ = σ * (t * (epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1)))) := by
        rw [← hσσ]; ring

/-- **The North cone, all pairs** ([Poudel2021FaultTolerant] Alg. 4 l. 7, 10, 20-23, 28-31): for
points `a ≠ b` on the rays from `p` through seen robots (seen, or hidden behind a seen robot; any
direction), no point `q ≠ p` of the move has `b` on the segment from `q` to `a`. -/
theorem destNCσ_sees_all (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3))
    (R : Set P) (hR : ∀ a ∈ R, ∃ x ∈ O, x.1 ≠ p ∧ ∃ α : ℝ, 1 ≤ α ∧ a = p + α • (x.1 - p)) :
    ∀ q ∈ segment ℝ p (destNCσ σ p O), q ≠ p → ∀ a ∈ R, ∀ b ∈ R, b ≠ a → b ∉ segment ℝ q a := by
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  intro q hq hqp a ha b hb hba hbs
  obtain ⟨x, hx, hxp, α, hα, rfl⟩ := hR a ha
  obtain ⟨y, hy, hyp, β, hβ, rfl⟩ := hR b hb
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      rw [← h, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  have htle : t ≤ 1 := by linarith
  obtain rfl : s = 1 - t := by linarith
  obtain ⟨l, m, hl, hm, hlm, hbe⟩ := hbs
  have hl0 : 0 < l := by
    rcases hl.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hba
      rw [← hbe, ← h, zero_smul, zero_add, show m = 1 by linarith, one_smul]
  have hl1 : l ≤ 1 := by linarith
  obtain rfl : m = 1 - l := by linarith
  have hε := epsNC_pos p O
  have hα0 : 0 < α := by linarith
  have hk1 : (0 : ℝ) < (slopeIdxNCσ σ p O : ℝ) + 1 := by positivity
  have hk1' : (slopeIdxNCσ σ p O : ℝ) + 1 ≠ 0 := hk1.ne'
  have e0 := congrArg (fun z : P => z 0) hbe
  have e1 := congrArg (fun z : P => z 1) hbe
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, nc_dest0,
    nc_dest1] at e0 e1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (x.1 0 - p 0) * (t * -(epsNC p O / 2)) -
      (x.1 1 - p 1) * (t * (epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1)))) :=
    ⟨_, rfl⟩
  have key : α * β * crossAt p x.1 y.1 = l * α * E := by
    rw [hE]
    unfold crossAt
    linear_combination (α * (x.1 1 - p 1)) * e0 - (α * (x.1 0 - p 0)) * e1
  by_cases hC : crossAt p x.1 y.1 = 0
  · have h2 : l * α * E = 0 := by rw [← key, hC, mul_zero]
    have hE0 : E = 0 := (mul_eq_zero.1 h2).resolve_left (mul_pos hl0 hα0).ne'
    apply nc_slope σ hσ p O x hx hxp
    have h3 : t * (epsNC p O / 2) *
        (((slopeIdxNCσ σ p O : ℝ) + 1) * (x.1 0 - p 0) - σ * (p 1 - x.1 1)) =
          -(((slopeIdxNCσ σ p O : ℝ) + 1) * E) := by
      rw [hE]
      field_simp
      ring
    rw [hE0, mul_zero, neg_zero] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (mul_pos ht0 (half_pos hε)).ne'
    linarith
  · have hCpos : 0 < |crossAt p x.1 y.1| := abs_pos.2 hC
    have habs := congrArg abs key
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (by linarith : (0 : ℝ) < β),
      abs_of_pos hl0] at habs
    have h5 : β * |crossAt p x.1 y.1| = l * |E| :=
      mul_left_cancel₀ hα0.ne' (by linarith [habs])
    have h6 : l * |E| ≤ |E| := mul_le_of_le_one_left (abs_nonneg _) hl1
    have h7 : |crossAt p x.1 y.1| ≤ β * |crossAt p x.1 y.1| :=
      le_mul_of_one_le_left (abs_nonneg _) hβ
    have hσk : |σ / ((slopeIdxNCσ σ p O : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, hσabs, abs_of_pos hk1]
      exact (div_le_one hk1).2 (by linarith)
    have hb1 : |(x.1 0 - p 0) * (t * -(epsNC p O / 2))| ≤ |x.1 0 - p 0| * (epsNC p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_neg, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      exact mul_le_of_le_one_left (half_pos hε).le htle
    have hb2 : |(x.1 1 - p 1) * (t * (epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1))))| ≤
        |x.1 1 - p 1| * (epsNC p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      calc t * (epsNC p O / 2 * |σ / ((slopeIdxNCσ σ p O : ℝ) + 1)|)
          ≤ 1 * (epsNC p O / 2 * 1) :=
            mul_le_mul htle (mul_le_mul_of_nonneg_left hσk (half_pos hε).le)
              (mul_nonneg (half_pos hε).le (abs_nonneg _)) zero_le_one
        _ = epsNC p O / 2 := by ring
    have hEb : |E| ≤ (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsNC p O / 2) := by
      rw [hE]
      calc _ ≤ |(x.1 0 - p 0) * (t * -(epsNC p O / 2))| +
            |(x.1 1 - p 1) * (t * (epsNC p O / 2 * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1))))| :=
            abs_sub _ _
        _ ≤ |x.1 0 - p 0| * (epsNC p O / 2) + |x.1 1 - p 1| * (epsNC p O / 2) :=
            add_le_add hb1 hb2
        _ = (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsNC p O / 2) := by ring
    have hmem : (x, y) ∈ allPairs p O := by
      unfold allPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hC⟩
    have hL : 0 < l1At p x.1 + l1At p y.1 :=
      add_pos (nc_l1_pos_of_ne hxp) (nc_l1_pos_of_ne hyp)
    have hsh : shadowA p O ≤ |crossAt p x.1 y.1| / (l1At p x.1 + l1At p y.1) := by
      unfold shadowA
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le
        (fun z : (P × Fin 3) × (P × Fin 3) =>
          |crossAt p z.1.1 z.2.1| / (l1At p z.1.1 + l1At p z.2.1))
        hmem
    have hsh' : shadowA p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| :=
      (le_div_iff₀ hL).1 hsh
    have hεs := nc_eps_le_sh p O
    have hfin : 4 * epsNC p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| := by
      have h8 : 4 * epsNC p O ≤ shadowA p O := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h8 hL.le]
    have hLx : l1At p x.1 = |x.1 0 - p 0| + |x.1 1 - p 1| := rfl
    have hLy : 0 ≤ l1At p y.1 := (nc_l1_pos_of_ne hyp).le
    rw [hLx] at hfin
    nlinarith [mul_nonneg hε.le hLy, mul_nonneg hε.le (abs_nonneg (x.1 0 - p 0)),
      mul_nonneg hε.le (abs_nonneg (x.1 1 - p 1))]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
