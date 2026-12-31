module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): the destination

Stub of hub task #1722 (split).  Status: `dest_strip` and `dest_sees` PROVED (hub task #1725).

Two plane-geometry facts about `Program.dest` (pure geometry, no engine): every point of the
move but its start lies in the open strip between the own line and the highest seen South robot
(`dest_strip`), and from such a point no robot on the rays from `p` through the seen South robots
blocks another (`dest_sees`; the hidden robots lie on those rays, so the mover sees every robot
South of its line from every point of its move).

Proof.  The step `ε = epsS p O` is positive (`g_eps_pos`) and at most a quarter of the South gap
and of the shadow bound.  A point `q` of the move is `p + t (dest - p)`, `0 < t ≤ 1`: it is
`t ε / 2` below `p`, hence in the strip.  If a robot `b = p + β (y - p)` lay on the segment from `q`
to `a = p + α (x - p)` (`α, β ≥ 1`), then `α β C = l α E` with `C = cross (x - p, y - p)` and
`E = cross (x - p, q - p)` (`l > 0` the weight of `q`).  If `C = 0`, then `E = 0`, i.e. the move
direction is parallel to the ray through `x`, which the slope index excludes (`g_slope`).  If
`C ≠ 0`, then `|C| ≤ |E| ≤ l1(x - p) ε / 2` while the shadow bound gives
`4 ε (l1(x - p) + l1(y - p)) ≤ |C|`, so `|C| ≤ |C| / 8`.  Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Geometry

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

/-- Extensionality for points of the plane `P`: two points with equal coordinate `0` (horizontal) and equal coordinate `1` (vertical) are equal. -/
theorem g_ext {a b : P} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A robot `x` in `southL p O` (a seen robot of the observation `O` strictly South of `p`) has vertical coordinate `x.1 1` strictly below `p 1`. -/
theorem g_south {p : P} {O : Finset (P × Fin 3)} {x : P × Fin 3} (hx : x ∈ southL p O) :
    x.1 1 < p 1 := by
  unfold southL at hx
  exact (Finset.mem_filter.1 hx).2

/-- The line gap `gapL p O` is strictly positive: it is the infimum of `|x.1 0 - p 0|` over the finitely many seen robots of `lineL p O` (same height as `p`, different from `p`, hence at nonzero horizontal distance), or `1` when `lineL p O` is empty. -/
theorem g_gapL_pos (p : P) (O : Finset (P × Fin 3)) : 0 < gapL p O := by
  unfold gapL
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro x hx
    unfold lineL at hx
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    apply abs_pos.2
    intro h0
    exact h2 (g_ext (sub_eq_zero.1 h0) h1)
  · norm_num

/-- The vertical scale `hS p O` is strictly positive: when some seen robot is South of `p` it is the gap `p 1` minus the highest South height, positive since the finite supremum is below `p 1`; otherwise it is `gapL p O`, positive by `g_gapL_pos`. -/
theorem g_hS_pos (p : P) (O : Finset (P × Fin 3)) : 0 < hS p O := by
  unfold hS
  split_ifs with h
  · unfold gapS
    rw [dite_eq_left h]
    have h2 := (Finset.sup'_lt_iff h (f := fun x : P × Fin 3 => x.1 1) (a := p 1)).2
      (fun x hx => g_south hx)
    linarith
  · exact g_gapL_pos p O

/-- The horizontal scale `dL p O` is strictly positive: it is `gapL p O` (`g_gapL_pos`) when `lineL p O` is nonempty and `hS p O` (`g_hS_pos`) otherwise. -/
theorem g_dL_pos (p : P) (O : Finset (P × Fin 3)) : 0 < dL p O := by
  unfold dL
  split_ifs
  · exact g_gapL_pos p O
  · exact g_hS_pos p O

theorem g_l1_pos {p : P} {O : Finset (P × Fin 3)} {x : P × Fin 3} (hx : x ∈ southL p O) :
    0 < l1At p x.1 := by
  unfold l1At
  have h1 := abs_pos.2 (sub_neg.2 (g_south hx)).ne
  linarith [abs_nonneg (x.1 0 - p 0)]

theorem g_shadowB_pos (p : P) (O : Finset (P × Fin 3)) : 0 < shadowB p O := by
  unfold shadowB
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro z hz
    unfold shadowPairs at hz
    obtain ⟨hzp, hc⟩ := Finset.mem_filter.1 hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hzp
    exact div_pos (abs_pos.2 hc) (add_pos (g_l1_pos hx) (g_l1_pos hy))
  · exact g_hS_pos p O

theorem g_K_nonneg (p : P) (O : Finset (P × Fin 3)) : 0 ≤ slopeK p O := by
  unfold slopeK
  exact Finset.sum_nonneg (fun x hx => div_nonneg (abs_nonneg _) (by linarith [g_south hx]))

theorem g_eps_pos (p : P) (O : Finset (P × Fin 3)) : 0 < epsS p O := by
  unfold epsS
  have h1 := g_hS_pos p O
  have h2 := g_shadowB_pos p O
  have h3 := g_dL_pos p O
  have h4 := g_K_nonneg p O
  refine lt_min (lt_min (by linarith) (by linarith)) (div_pos (mul_pos h3 h1) ?_)
  nlinarith [mul_nonneg h4 h1.le]

theorem g_eps_le_hS (p : P) (O : Finset (P × Fin 3)) : epsS p O ≤ hS p O / 4 := by
  unfold epsS
  exact min_le_of_left_le (min_le_left _ _)

theorem g_eps_le_sh (p : P) (O : Finset (P × Fin 3)) : epsS p O ≤ shadowB p O / 4 := by
  unfold epsS
  exact min_le_of_left_le (min_le_right _ _)

theorem g_side (p : P) (O : Finset (P × Fin 3)) : sideS p O = 1 ∨ sideS p O = -1 := by
  unfold sideS
  split_ifs
  · left; rfl
  · right; rfl

theorem g_side_abs (p : P) (O : Finset (P × Fin 3)) : |sideS p O| = 1 := by
  rcases g_side p O with h | h <;> rw [h] <;> norm_num

/-- The slope index avoids every ray from `p` through a seen South robot. -/
theorem g_slope (p : P) (O : Finset (P × Fin 3)) :
    ∀ x ∈ southL p O, ((slopeIdx p O : ℝ) + 1) * (x.1 0 - p 0) ≠ sideS p O * (p 1 - x.1 1) := by
  have hex : ∃ k : ℕ, ∀ x ∈ southL p O,
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ sideS p O * (p 1 - x.1 1) := by
    refine ⟨∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊, fun x hx heq => ?_⟩
    have hpos : 0 < p 1 - x.1 1 := by linarith [g_south hx]
    have hB1 : (0 : ℝ) < ((∑ x ∈ southL p O, ⌈(p 1 - x.1 1) / |x.1 0 - p 0|⌉₊ : ℕ) : ℝ) + 1 := by
      positivity
    have hx0 : x.1 0 - p 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      rcases g_side p O with hs | hs <;> rw [hs] at heq <;> linarith
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul, g_side_abs, one_mul, abs_of_pos hB1, abs_of_pos hpos] at habs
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
  unfold slopeIdx
  rw [dite_eq_left hex]
  exact @Nat.find_spec _ _ hex

theorem g_dest0 (p : P) (O : Finset (P × Fin 3)) :
    dest p O 0 = p 0 + epsS p O / 2 * (sideS p O / ((slopeIdx p O : ℝ) + 1)) := by
  simp [dest]

theorem g_dest1 (p : P) (O : Finset (P × Fin 3)) : dest p O 1 = p 1 - epsS p O / 2 := by
  simp [dest]

/-- **The strip**: every point of the move other than its start is strictly South of the own
line and strictly North of every seen robot South of it. -/
theorem dest_strip (p : P) (O : Finset (P × Fin 3)) :
    ∀ q ∈ segment ℝ p (dest p O), q ≠ p → q 1 < p 1 ∧ ∀ x ∈ southL p O, x.1 1 < q 1 := by
  intro q hq hqp
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      rw [← h, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  have htle : t ≤ 1 := by linarith
  have hε := g_eps_pos p O
  have hq1 : (s • p + t • dest p O) 1 = p 1 - t * (epsS p O / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g_dest1]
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
  have hεle := g_eps_le_hS p O
  have hpos := g_hS_pos p O
  rw [hhS] at hεle hpos
  linarith

/-- **The shadows are avoided**: let `R` be robots each on the ray from `p` through a seen robot
South of `p`, at or beyond it.  From every point of the move other than its start, no robot of
`R` lies on the segment to another robot of `R`. -/
theorem dest_sees (p : P) (O : Finset (P × Fin 3)) (R : Set P)
    (hR : ∀ a ∈ R, ∃ x ∈ southL p O, ∃ α : ℝ, 1 ≤ α ∧ a = p + α • (x.1 - p)) :
    ∀ q ∈ segment ℝ p (dest p O), q ≠ p → ∀ a ∈ R, ∀ b ∈ R, b ≠ a → b ∉ segment ℝ q a := by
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
  have hε := g_eps_pos p O
  have hα0 : 0 < α := by linarith
  have hk1 : (0 : ℝ) < (slopeIdx p O : ℝ) + 1 := by positivity
  have hk1' : (slopeIdx p O : ℝ) + 1 ≠ 0 := hk1.ne'
  have e0 := congrArg (fun z : P => z 0) hbe
  have e1 := congrArg (fun z : P => z 1) hbe
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, g_dest0,
    g_dest1] at e0 e1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (x.1 0 - p 0) * (t * -(epsS p O / 2)) -
      (x.1 1 - p 1) * (t * (epsS p O / 2 * (sideS p O / ((slopeIdx p O : ℝ) + 1)))) :=
    ⟨_, rfl⟩
  have key : α * β * crossAt p x.1 y.1 = l * α * E := by
    rw [hE]
    unfold crossAt
    linear_combination (α * (x.1 1 - p 1)) * e0 - (α * (x.1 0 - p 0)) * e1
  by_cases hC : crossAt p x.1 y.1 = 0
  · -- the two rays coincide: the move direction would be parallel to them
    have h2 : l * α * E = 0 := by rw [← key, hC, mul_zero]
    have hE0 : E = 0 := (mul_eq_zero.1 h2).resolve_left (mul_pos hl0 hα0).ne'
    apply g_slope p O x hx
    have h3 : t * (epsS p O / 2) *
        (((slopeIdx p O : ℝ) + 1) * (x.1 0 - p 0) - sideS p O * (p 1 - x.1 1)) =
          -(((slopeIdx p O : ℝ) + 1) * E) := by
      rw [hE]
      field_simp
      ring
    rw [hE0, mul_zero, neg_zero] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (mul_pos ht0 (half_pos hε)).ne'
    linarith
  · -- different rays: the shadow bound keeps `q` off the line through `a` and `b`
    have hCpos : 0 < |crossAt p x.1 y.1| := abs_pos.2 hC
    have habs := congrArg abs key
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (by linarith : (0 : ℝ) < β),
      abs_of_pos hl0] at habs
    have h5 : β * |crossAt p x.1 y.1| = l * |E| :=
      mul_left_cancel₀ hα0.ne' (by linarith [habs])
    have h6 : l * |E| ≤ |E| := mul_le_of_le_one_left (abs_nonneg _) hl1
    have h7 : |crossAt p x.1 y.1| ≤ β * |crossAt p x.1 y.1| :=
      le_mul_of_one_le_left (abs_nonneg _) hβ
    have hσk : |sideS p O / ((slopeIdx p O : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, g_side_abs, abs_of_pos hk1]
      exact (div_le_one hk1).2 (by linarith)
    have hb1 : |(x.1 0 - p 0) * (t * -(epsS p O / 2))| ≤ |x.1 0 - p 0| * (epsS p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_neg, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      exact mul_le_of_le_one_left (half_pos hε).le htle
    have hb2 : |(x.1 1 - p 1) * (t * (epsS p O / 2 * (sideS p O / ((slopeIdx p O : ℝ) + 1))))| ≤
        |x.1 1 - p 1| * (epsS p O / 2) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg ht0.le, abs_of_pos (half_pos hε)]
      calc t * (epsS p O / 2 * |sideS p O / ((slopeIdx p O : ℝ) + 1)|)
          ≤ 1 * (epsS p O / 2 * 1) :=
            mul_le_mul htle (mul_le_mul_of_nonneg_left hσk (half_pos hε).le)
              (mul_nonneg (half_pos hε).le (abs_nonneg _)) zero_le_one
        _ = epsS p O / 2 := by ring
    have hEb : |E| ≤ (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsS p O / 2) := by
      rw [hE]
      calc _ ≤ |(x.1 0 - p 0) * (t * -(epsS p O / 2))| +
            |(x.1 1 - p 1) * (t * (epsS p O / 2 * (sideS p O / ((slopeIdx p O : ℝ) + 1))))| :=
            abs_sub _ _
        _ ≤ |x.1 0 - p 0| * (epsS p O / 2) + |x.1 1 - p 1| * (epsS p O / 2) := add_le_add hb1 hb2
        _ = (|x.1 0 - p 0| + |x.1 1 - p 1|) * (epsS p O / 2) := by ring
    have hmem : (x, y) ∈ shadowPairs p O := by
      unfold shadowPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hC⟩
    have hL : 0 < l1At p x.1 + l1At p y.1 := add_pos (g_l1_pos hx) (g_l1_pos hy)
    have hsh : shadowB p O ≤ |crossAt p x.1 y.1| / (l1At p x.1 + l1At p y.1) := by
      unfold shadowB
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le
        (fun z : (P × Fin 3) × (P × Fin 3) => |crossAt p z.1.1 z.2.1| / (l1At p z.1.1 + l1At p z.2.1))
        hmem
    have hsh' : shadowB p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| :=
      (le_div_iff₀ hL).1 hsh
    have hεs := g_eps_le_sh p O
    have hfin : 4 * epsS p O * (l1At p x.1 + l1At p y.1) ≤ |crossAt p x.1 y.1| := by
      have h8 : 4 * epsS p O ≤ shadowB p O := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h8 hL.le]
    have hLx : l1At p x.1 = |x.1 0 - p 0| + |x.1 1 - p 1| := rfl
    have hLy : 0 ≤ l1At p y.1 := (g_l1_pos hy).le
    rw [hLx] at hfin
    nlinarith [mul_nonneg hε.le hLy, mul_nonneg hε.le (abs_nonneg (x.1 0 - p 0)),
      mul_nonneg hε.le (abs_nonneg (x.1 1 - p 1))]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Geometry
