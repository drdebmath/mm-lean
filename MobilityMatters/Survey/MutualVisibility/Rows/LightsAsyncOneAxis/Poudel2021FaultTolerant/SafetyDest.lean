module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Geometry

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): the destination with a chosen side

Stub of hub task #1727 (split).  Status: all eight lemmas PROVED (hub task #1746); the geometry
copies `Geometry.dest_strip` / `dest_sees` with `σ` in place of `sideS p O` (`sd_slope` is
`Geometry.g_slope` for `σ = ±1`), and `destσ_side` reads `σ (q₀ - p₀) = t ε σ² / (2 (k + 1)) ≥ 0`.

`Program.dest` moves outward on the side `sideS`; when the robot sees no robot of its line, that
side is `-1` in its local frame, which a reflected frame turns into `+1` in global coordinates.
So in global coordinates the move is `destσ σ` for a side `σ = ±1` (equal to `sideS` when the
line is nonempty): `grule σ` is `Program.rule` with that destination.  The lemmas: `dest` is
`destσ (sideS ..)`, the colour of `grule` is that of `rule`, a robot that moves under `grule` is an
`Off` unblocked endpoint going to `destσ`, and the move stays in the open strip above the seen
South robots (`destσ_strip`), on the side `σ` (`destσ_side`), and sees past every shadow
(`destσ_sees`), generalising `Geometry.dest_strip` and `Geometry.dest_sees` (copy their proofs
with `σ` in place of `sideS p O`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

open Classical in
/-- The slope index for the side `σ`: the least `k` such that the direction `(σ / (k + 1), -1)`
is parallel to no ray from `p` through a seen robot South of `p`. -/
noncomputable def slopeIdxσ (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : ℕ :=
  if h : ∃ k : ℕ, ∀ x ∈ southL p O,
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) then Nat.find h else 0

/-- The destination for the side `σ`: down by `ε / 2` and sideways by `σ ε / (2 (k + 1))`. -/
noncomputable def destσ (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : P :=
  !₂[p 0 + epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1)), p 1 - epsS p O / 2]

open Classical in
/-- `Program.rule` with the destination `destσ σ`. -/
noncomputable def grule (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if col = cFinal then (cFinal, p)
  else if col = cTransit then (if blocked p O then cTransit else cFinal, p)
  else if blocked p O then (cOff, p)
  else if ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty then (cFinal, p)
  else if endpoint p O then (cTransit, destσ σ p O)
  else (cOff, p)

/-- `dest` is the destination for the side `sideS`. -/
theorem dest_eq_destσ (p : P) (O : Finset (P × Fin 3)) : dest p O = destσ (sideS p O) p O := rfl

/-- `rule` is `grule` for the side `sideS`. -/
theorem rule_eq_grule (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    rule p col O = grule (sideS p O) p col O := rfl

/-- The colour of `grule` is that of `rule`. -/
theorem grule_fst (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (grule σ p col O).1 = (rule p col O).1 := by
  unfold grule rule
  split_ifs <;> rfl

/-- **Who moves under `grule`**: an `Off` robot, unblocked, an endpoint of its line, with a seen
robot on its line or South of it; it turns `Transit` and goes to `destσ σ`. -/
theorem grule_moves (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : (grule σ p col O).2 ≠ p) :
    col = cOff ∧ (grule σ p col O).1 = cTransit ∧ ¬ blocked p O ∧ endpoint p O ∧
      ((lineL p O).Nonempty ∨ (southL p O).Nonempty) ∧ (grule σ p col O).2 = destσ σ p O := by
  by_cases h1 : col = cFinal
  · exfalso; unfold grule at h; rw [ite_eq_left h1] at h; exact h rfl
  by_cases h2 : col = cTransit
  · exfalso; unfold grule at h; rw [ite_eq_right h1, ite_eq_left h2] at h; exact h rfl
  by_cases h3 : blocked p O
  · exfalso; unfold grule at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h; exact h rfl
  by_cases h4 : ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty
  · exfalso; unfold grule at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at h; exact h rfl
  by_cases h5 : endpoint p O
  · have hg : grule σ p col O = (cTransit, destσ σ p O) := by
      unfold grule
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    rw [hg]
    refine ⟨pg_off h1 h2, rfl, h3, h5, ?_, rfl⟩
    by_contra hc
    exact h4 ⟨fun hl => hc (Or.inl hl), fun hs => hc (Or.inr hs)⟩
  · exfalso; unfold grule at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5] at h
    exact h rfl

/-- Otherwise the robot stays. -/
theorem grule_stays (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : ¬ (col = cOff ∧ ¬ blocked p O ∧ endpoint p O ∧
      ((lineL p O).Nonempty ∨ (southL p O).Nonempty))) :
    (grule σ p col O).2 = p := by
  by_contra hne
  obtain ⟨a, -, b, c, d, -⟩ := grule_moves σ p col O hne
  exact h ⟨a, b, c, d⟩

theorem sd_dest0 (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    destσ σ p O 0 = p 0 + epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1)) := by
  simp [destσ]

theorem sd_dest1 (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    destσ σ p O 1 = p 1 - epsS p O / 2 := by
  simp [destσ]

/-- The slope index for `σ = ±1` avoids every ray from `p` through a seen South robot. -/
theorem sd_slope (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3)) :
    ∀ x ∈ southL p O, ((slopeIdxσ σ p O : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) := by
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hex : ∃ k : ℕ, ∀ x ∈ southL p O,
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ σ * (p 1 - x.1 1) := by
    refine ⟨∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊, fun x hx heq => ?_⟩
    have hpos : 0 < p 1 - x.1 1 := by linarith [Geometry.g_south hx]
    have hB1 : (0 : ℝ) < ((∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) + 1 := by
      positivity
    have hx0 : x.1 0 - p 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      rcases hσ with hs | hs <;> rw [hs] at heq <;> linarith
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hB1, abs_of_pos hpos] at habs
    have hle : (p 1 - x.1 1) / |x.1 0 - p 0| ≤
        ((∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast Finset.single_le_sum
          (f := fun x : P × Fin 3 => ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊)
          (fun _ _ => Nat.zero_le _) hx)
    have hd : (p 1 - x.1 1) / |x.1 0 - p 0| =
        ((∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) + 1 := by
      rw [← habs]
      field_simp
    linarith
  unfold slopeIdxσ
  rw [dite_eq_left hex]
  exact @Nat.find_spec _ _ hex

/-- **The strip** for any side: every point of the move other than its start is strictly South
of the own line and strictly North of every seen robot South of it. -/
theorem destσ_strip (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) :
    ∀ q ∈ segment ℝ p (destσ σ p O), q ≠ p → q 1 < p 1 ∧ ∀ x ∈ southL p O, x.1 1 < q 1 := by
  intro q hq hqp
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      rw [← h, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  have htle : t ≤ 1 := by linarith
  have hε := Geometry.g_eps_pos p O
  have hq1 : (s • p + t • destσ σ p O) 1 = p 1 - t * (epsS p O / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sd_dest1]
    rw [show s = 1 - t by linarith]
    ring
  have htε : t * epsS p O ≤ epsS p O := mul_le_of_le_one_left hε.le htle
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
  have hεle := Geometry.g_eps_le_hS p O
  have hpos := Geometry.g_hS_pos p O
  rw [hhS] at hεle hpos
  linarith

/-- **The side**: the move goes sideways on the side `σ`. -/
theorem destσ_side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3)) :
    ∀ q ∈ segment ℝ p (destσ σ p O), 0 ≤ σ * (q 0 - p 0) := by
  intro q hq
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hε := Geometry.g_eps_pos p O
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hq0 : (s • p + t • destσ σ p O) 0 - p 0 =
      t * (epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1))) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sd_dest0]
    rw [show s = 1 - t by linarith]
    ring
  rw [hq0]
  have hk1 : (0 : ℝ) < (slopeIdxσ σ p O : ℝ) + 1 := by positivity
  calc (0 : ℝ) ≤ t * (epsS p O / 2) * (1 / ((slopeIdxσ σ p O : ℝ) + 1)) :=
        mul_nonneg (mul_nonneg ht (half_pos hε).le) (by positivity)
    _ = σ * (t * (epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1)))) := by
        rw [← hσσ]; ring

/-- **The shadows are avoided** for any side `σ = ±1` (as `Geometry.dest_sees`). -/
theorem destσ_sees (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3)) (R : Set P)
    (hR : ∀ a ∈ R, ∃ x ∈ southL p O, ∃ α : ℝ, 1 ≤ α ∧ a = p + α • (x.1 - p)) :
    ∀ q ∈ segment ℝ p (destσ σ p O), q ≠ p → ∀ a ∈ R, ∀ b ∈ R, b ≠ a → b ∉ segment ℝ q a := by
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  intro q hq hqp a ha b hb hba hbs
  obtain ⟨x, hx, α, hα, rfl⟩ := hR a ha
  obtain ⟨y, hy, β, hβ, rfl⟩ := hR b hb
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
  have hε := Geometry.g_eps_pos p O
  have hα0 : 0 < α := by linarith
  have hk1 : (0 : ℝ) < (slopeIdxσ σ p O : ℝ) + 1 := by positivity
  have hk1' : (slopeIdxσ σ p O : ℝ) + 1 ≠ 0 := hk1.ne'
  have e0 := congrArg (fun z : P => z 0) hbe
  have e1 := congrArg (fun z : P => z 1) hbe
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sd_dest0,
    sd_dest1] at e0 e1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (x.1 0 - p 0) * (t * -(epsS p O / 2)) -
      (x.1 1 - p 1) * (t * (epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1)))) :=
    ⟨_, rfl⟩
  have key : α * β * crossAt p x.1 y.1 = l * α * E := by
    rw [hE]
    unfold crossAt
    linear_combination (α * (x.1 1 - p 1)) * e0 - (α * (x.1 0 - p 0)) * e1
  by_cases hC : crossAt p x.1 y.1 = 0
  · have h2 : l * α * E = 0 := by rw [← key, hC, mul_zero]
    have hE0 : E = 0 := (mul_eq_zero.1 h2).resolve_left (mul_pos hl0 hα0).ne'
    apply sd_slope σ hσ p O x hx
    have h3 : t * (epsS p O / 2) *
        (((slopeIdxσ σ p O : ℝ) + 1) * (x.1 0 - p 0) - σ * (p 1 - x.1 1)) =
          -(((slopeIdxσ σ p O : ℝ) + 1) * E) := by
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
    have hσk : |σ / ((slopeIdxσ σ p O : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, hσabs, abs_of_pos hk1]
      exact (div_le_one hk1).2 (by linarith)
    have hb1 : |(x.1 0 - p 0) * (t * -(epsS p O / 2))| ≤ |x.1 0 - p 0| * (epsS p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_neg, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      exact mul_le_of_le_one_left (half_pos hε).le htle
    have hb2 : |(x.1 1 - p 1) * (t * (epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1))))| ≤
        |x.1 1 - p 1| * (epsS p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      calc t * (epsS p O / 2 * |σ / ((slopeIdxσ σ p O : ℝ) + 1)|)
          ≤ 1 * (epsS p O / 2 * 1) :=
            mul_le_mul htle (mul_le_mul_of_nonneg_left hσk (half_pos hε).le)
              (mul_nonneg (half_pos hε).le (abs_nonneg _)) zero_le_one
        _ = epsS p O / 2 := by ring
    have hEb : |E| ≤ (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsS p O / 2) := by
      rw [hE]
      calc _ ≤ |(x.1 0 - p 0) * (t * -(epsS p O / 2))| +
            |(x.1 1 - p 1) * (t * (epsS p O / 2 * (σ / ((slopeIdxσ σ p O : ℝ) + 1))))| :=
            abs_sub _ _
        _ ≤ |x.1 0 - p 0| * (epsS p O / 2) + |x.1 1 - p 1| * (epsS p O / 2) := add_le_add hb1 hb2
        _ = (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsS p O / 2) := by ring
    have hmem : (x, y) ∈ shadowPairs p O := by
      unfold shadowPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hC⟩
    have hL : 0 < l1At p x.1 + l1At p y.1 :=
      add_pos (Geometry.g_l1_pos hx) (Geometry.g_l1_pos hy)
    have hsh : shadowB p O ≤ |crossAt p x.1 y.1| / (l1At p x.1 + l1At p y.1) := by
      unfold shadowB
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le
        (fun z : (P × Fin 3) × (P × Fin 3) => |crossAt p z.1.1 z.2.1| / (l1At p z.1.1 + l1At p z.2.1))
        hmem
    have hsh' : shadowB p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| :=
      (le_div_iff₀ hL).1 hsh
    have hεs := Geometry.g_eps_le_sh p O
    have hfin : 4 * epsS p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| := by
      have h8 : 4 * epsS p O ≤ shadowB p O := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h8 hL.le]
    have hLx : l1At p x.1 = |x.1 0 - p 0| + |x.1 1 - p 1| := rfl
    have hLy : 0 ≤ l1At p y.1 := (Geometry.g_l1_pos hy).le
    rw [hLx] at hfin
    nlinarith [mul_nonneg hε.le hLy, mul_nonneg hε.le (abs_nonneg (x.1 0 - p 0)),
      mul_nonneg hε.le (abs_nonneg (x.1 1 - p 1))]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
