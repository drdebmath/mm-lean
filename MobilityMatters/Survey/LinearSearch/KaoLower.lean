module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.SmartCow
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Hits
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The randomised lower bound of [Kao1996Randomized] on the line (11 Nov 2026)

`obligation_lb_Kao1996Randomized_line_randomized_0` (`RNeeds M 4.5910`) and
`obligation_optimal_time_line_randomized`, exactly as generated.  The proof is not the paper's
(which assumes that an optimal sweep sequence exists):

* **(A) hit functions**: for one outcome of the coins, `h b D` is the first time the robot is at
  distance `D > 1` on side `b`; `D ≤ h`, monotonicity in `D`, and the opposite-side rule
  `h (!b) D' ≤ h b D → h (!b) D' + D' + D ≤ h b D` (`HitFn`).  The **first sweep**
  (`first_sweep`) and the rescaled tail `H'(c, D) = (h c (s D) − 2s)/s` (`tail`).
* **(B) the waste** against Pareto targets (`ε D^{−1−ε}`, side uniform):
  `W(H) ≥ 2c(s + s^{−ε}) + s^{−ε} W(H')` (`recursion`), `c = ε/(1+ε)`, and with
  `K = 3.591 ≤ (s+1)/ln s` (`log_le`) the infimum argument gives `W ≥ 2(K − ε)/(1 + ε)`
  (`W_ge`).
* **(C) the model**: the runs of one outcome at two targets agree until one of them is found
  (`agree`, from the outcome causality of the randomised task), so each outcome has a hit
  function (`hitFn`); Yao's averaging over the finitely many outcomes and the Pareto targets
  gives `T ≥ 1 + (K − ε)/(1 + ε)` (`T_ge`), hence `T ≥ 4.591`.
-/

namespace MobilityMatters.Survey.LinearSearch.KaoLower

open Finset

/-! ## 1. The certificate `3.591 · ln s ≤ s + 1` -/

/-- `e^{1 + 1/K} ≥ K` for `K = 3.591` (Taylor's lower bound for `e^{1/K}`). -/
theorem exp_ge : (3591 / 1000 : ℝ) ≤ Real.exp (1 + 1000 / 3591) := by
  rw [Real.exp_add]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := 1000 / 3591) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  nlinarith [Real.exp_pos (1000 / 3591)]

/-- **`K ln s ≤ s + 1`** for every `s > 0`, `K = 3.591` (the tangent of `ln` at `K`). -/
theorem log_le {s : ℝ} (hs : 0 < s) : 3591 / 1000 * Real.log s ≤ s + 1 := by
  have hK : (0 : ℝ) < 3591 / 1000 := by norm_num
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs hK)
  rw [Real.log_div hs.ne' hK.ne'] at h1
  have h2 : Real.log (3591 / 1000) ≤ 1 + 1000 / 3591 := by
    rw [Real.log_le_iff_le_exp hK]; exact exp_ge
  have : 3591 / 1000 * Real.log s ≤ 3591 / 1000 * (Real.log (3591 / 1000) + s / (3591 / 1000) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  have e : 3591 / 1000 * (s / (3591 / 1000)) = s := by field_simp
  nlinarith

/-! ## 2. Hit functions -/

/-- **A hit function**: `h b D` is the first time the robot reaches distance `D > 1` on side
`b`. -/
structure HitFn where
  h : Bool → ℝ → ℝ
  ge : ∀ b D, 1 < D → D ≤ h b D
  mono : ∀ b D D', 1 < D → D ≤ D' → h b D ≤ h b D'
  opp : ∀ b D D', 1 < D → 1 < D' → h (!b) D' ≤ h b D → h (!b) D' + D' + D ≤ h b D

namespace HitFn

variable (H : HitFn)

/-- The time near `1` on side `b`: the infimum of `h b` over `(1, ∞)`. -/
noncomputable def h₁ (b : Bool) : ℝ := ⨅ D : Set.Ioi (1 : ℝ), H.h b D

/-- The values `H.h b D` for `D > 1` are bounded below by `1`, since `H.ge` gives
`D ≤ H.h b D` and `1 < D`. This boundedness is what makes `h₁` an infimum over a
nonempty bounded-below set. -/
theorem bdd (b : Bool) : BddBelow (Set.range fun D : Set.Ioi (1 : ℝ) => H.h b D) :=
  ⟨1, by rintro _ ⟨⟨D, hD⟩, rfl⟩; exact le_trans hD.le (H.ge b D hD)⟩

/-- `H.h₁ b`, the infimum of `H.h b D` over `D > 1`, does not exceed `H.h b D`
for any particular `D > 1` (via `H.bdd` and `ciInf_le`). -/
theorem h₁_le (b : Bool) {D : ℝ} (hD : 1 < D) : H.h₁ b ≤ H.h b D :=
  ciInf_le (H.bdd b) ⟨D, hD⟩

/-- `1 ≤ H.h₁ b`: every value `H.h b D` with `D > 1` is at least `1` (as
`1 < D ≤ H.h b D` by `H.ge`), so the infimum `H.h₁ b` is at least `1`. -/
theorem one_le_h₁ (b : Bool) : 1 ≤ H.h₁ b :=
  le_ciInf fun ⟨D, hD⟩ => le_trans hD.le (H.ge b D hD)

/-- For every `η > 0` some target near `1` is reached before `h₁ + η`. -/
theorem h₁_approx (b : Bool) {η : ℝ} (hη : 0 < η) : ∃ D, 1 < D ∧ H.h b D < H.h₁ b + η := by
  obtain ⟨⟨D, hD⟩, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (H.h₁ b) hη)
  exact ⟨D, hD, h⟩

/-- **The two sides near `1` are reached at different times**: `h₁ b + 2 ≤ h₁ (!b)` or the
reverse. -/
theorem h₁_sep (b : Bool) (hle : H.h₁ b ≤ H.h₁ (!b)) : H.h₁ b + 2 ≤ H.h₁ (!b) := by
  obtain ⟨D, hD, hlt⟩ := H.h₁_approx b one_pos
  refine le_ciInf fun ⟨D', hD'⟩ => ?_
  show H.h₁ b + 2 ≤ H.h (!b) D'
  have hD'' : 1 < D' := hD'
  rcases le_total (H.h b D) (H.h (!b) D') with h | h
  · have := H.opp (!b) D' D hD'' hD (by simpa using h)
    simp only [Bool.not_not] at this
    linarith [H.h₁_le b hD]
  · have := H.opp b D D' hD hD'' h
    linarith [H.h₁_le (!b) hD'']

/-- **The rescaled tail**: if every target beyond `s` is reached after `2s + D`, then
`H'(c, D) = (h c (s D) − 2s)/s` is again a hit function. -/
noncomputable def tail (s : ℝ) (hs : 1 < s) (hbeyond : ∀ c D, s < D → 2 * s + D ≤ H.h c D) :
    HitFn where
  h c D := (H.h c (s * D) - 2 * s) / s
  ge c D hD := by
    have hs0 : 0 < s := by linarith
    have := hbeyond c (s * D) (by nlinarith)
    rw [le_div_iff₀ hs0]; nlinarith
  mono c D D' hD hDD' := by
    have hs0 : 0 < s := by linarith
    have := H.mono c (s * D) (s * D') (by nlinarith) (by nlinarith)
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  opp c D D' hD hD' hle := by
    have hs0 : 0 < s := by linarith
    have hle' : H.h (!c) (s * D') ≤ H.h c (s * D) := by
      have := (div_le_div_iff_of_pos_right hs0).mp hle; linarith
    have := H.opp c (s * D) (s * D') (by nlinarith) (by nlinarith) hle'
    rw [div_add' _ _ _ hs0.ne', div_add' _ _ _ hs0.ne', div_le_div_iff_of_pos_right hs0]
    nlinarith

/-- The hit time of the rescaled tail `H.tail s hs hb` at side `c` and distance
`D` is `(H.h c (s * D) - 2 * s) / s` by definition of `tail`; `hb` is the
beyond-`s` hypothesis `∀ c D, s < D → 2 * s + D ≤ H.h c D` that `tail` takes. -/
theorem tail_h (s : ℝ) (hs : 1 < s) (hb) (c : Bool) (D : ℝ) :
    (H.tail s hs hb).h c D = (H.h c (s * D) - 2 * s) / s := rfl

/-- **The first sweep.**  Some side `b` is reached first; it is swept to an extent `s > 1`
before the other side is reached; every target of the other side is reached after `2s + D`,
and every target beyond `s` on side `b` after `2s + 2 + D`. -/
theorem first_sweep : ∃ b : Bool, ∃ s : ℝ, 1 < s ∧
    (∀ D, 1 < D → 2 * s + D ≤ H.h (!b) D) ∧ (∀ D, s < D → 2 * s + 2 + D ≤ H.h b D) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Bool, H.h₁ b ≤ H.h₁ (!b) := by
    rcases le_total (H.h₁ true) (H.h₁ false) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hsep := H.h₁_sep b hb
  set hm := H.h₁ (!b)
  set S : Set ℝ := {D | 1 < D ∧ H.h b D < hm}
  obtain ⟨D₀, hD₀, hlt₀⟩ := H.h₁_approx b one_pos
  have hD₀S : D₀ ∈ S := ⟨hD₀, by linarith⟩
  have hbdd : BddAbove S := ⟨hm, fun D hD => le_trans (H.ge b D hD.1) hD.2.le⟩
  set s := sSup S
  have hs1 : 1 < s := lt_of_lt_of_le hD₀ (le_csSup hbdd hD₀S)
  -- (a) the other side
  have ha : ∀ D, 1 < D → 2 * s + D ≤ H.h (!b) D := by
    intro D hD
    have hup : s ≤ (H.h (!b) D - D) / 2 := by
      apply csSup_le ⟨D₀, hD₀S⟩
      rintro D' ⟨hD', hlt⟩
      have hle : H.h b D' ≤ H.h (!b) D := le_trans hlt.le (H.h₁_le (!b) hD)
      have := H.opp (!b) D D' hD hD' (by simpa using hle)
      simp only [Bool.not_not] at this
      have := H.ge b D' hD'
      linarith
    linarith
  refine ⟨b, s, hs1, ha, fun D hD => ?_⟩
  have hD1 : 1 < D := by linarith
  have hnot : hm ≤ H.h b D := by
    by_contra hcon; push Not at hcon
    exact absurd (le_csSup hbdd ⟨hD1, hcon⟩) (not_le.mpr hD)
  -- some target of the other side is reached no later than `D`
  have hex : ∃ D', 1 < D' ∧ H.h (!b) D' ≤ H.h b D := by
    rcases hnot.lt_or_eq with hlt | heq
    · obtain ⟨D', hD', h'⟩ := H.h₁_approx (!b) (show 0 < H.h b D - hm by linarith)
      exact ⟨D', hD', by linarith⟩
    · exfalso
      have : hm + D + 1 ≤ hm := by
        refine le_ciInf fun ⟨D', hD'⟩ => ?_
        have hD'' : 1 < D' := hD'
        have hle : H.h b D ≤ H.h (!b) D' := heq ▸ H.h₁_le (!b) hD''
        have := H.opp (!b) D' D hD'' hD1 (by simpa using hle)
        simp only [Bool.not_not] at this
        linarith
      linarith
  obtain ⟨D', hD', hle⟩ := hex
  have := H.opp b D D' hD1 hD' hle
  have := ha D' hD'
  linarith

end HitFn

/-! ## 3. Integrals over `(1, ∞)` -/

open MeasureTheory Set ENNReal in
/-- **Scaling**: `∫_{(s,∞)} F = s ∫_{(1,∞)} F(s y) dy`. -/
theorem lintegral_Ioi_scale {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi s, F x = ENNReal.ofReal s * ∫⁻ y in Ioi 1, F (s * y) := by
  set e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ s hs.ne'
  have he : ∀ y, e y = s * y := fun _ => rfl
  have h1 : ∫⁻ y in Ioi 1, F (s * y) = ∫⁻ y, (Ioi s).indicator F (e y) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext y
    rw [he]
    by_cases hy : 1 < y
    · rw [indicator_of_mem (show y ∈ Ioi (1:ℝ) from hy),
        indicator_of_mem (show s * y ∈ Ioi s from by simp only [Set.mem_Ioi]; nlinarith)]
    · rw [indicator_of_notMem (show y ∉ Ioi (1:ℝ) from hy),
        indicator_of_notMem (show s * y ∉ Ioi s from by simp only [Set.mem_Ioi]; push Not at hy ⊢; nlinarith)]
  have h2 : ∫⁻ y, (Ioi s).indicator F (e y) = ENNReal.ofReal s⁻¹ * ∫⁻ x in Ioi s, F x := by
    rw [← lintegral_map_equiv _ e]
    have hmap : Measure.map e volume = ENNReal.ofReal |s⁻¹| • volume := Real.map_volume_mul_left hs.ne'
    rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hs), lintegral_indicator measurableSet_Ioi]
    rfl
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one,
    one_mul]

open MeasureTheory Set in
/-- `∫_{(c,∞)} t^a = c^{a+1}/(−a−1)` as a lintegral. -/
theorem lintegral_Ioi_rpow {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (c ^ (a + 1) / (-a - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (le_of_lt (hc.trans ht)) a)),
    integral_Ioi_rpow_of_lt ha hc, show -a - 1 = -(a + 1) by ring, div_neg, neg_div]


/-! ## 4. The waste against Pareto targets -/

open MeasureTheory Set ENNReal

section waste

variable (ε : ℝ)

/-- The weighted waste of the target at distance `D` on side `c`:
`((h c D − D)/D) · ε D^{−1−ε}`. -/
noncomputable def wst (H : HitFn) (c : Bool) (D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((H.h c D - D) / D * (ε * D ^ (-1 - ε)))

/-- The waste of one side. -/
noncomputable def Wside (H : HitFn) (c : Bool) : ℝ≥0∞ := ∫⁻ D in Ioi 1, wst ε H c D

/-- The waste of both sides (twice the Pareto-expected ratio minus `2`). -/
noncomputable def W (H : HitFn) : ℝ≥0∞ := Wside ε H true + Wside ε H false

variable {ε} (hε : 0 < ε)
include hε

/-- With `0 < ε` and `0 < y`, the Pareto weight `2 / y * (ε * y ^ (-1 - ε))`
rewrites as `2 * ε * y ^ (-2 - ε)`, absorbing the factor `2 / y` into the
real power. -/
theorem rpow_div {y : ℝ} (hy : 0 < y) : 2 / y * (ε * y ^ (-1 - ε)) = 2 * ε * y ^ (-2 - ε) := by
  rw [show (-2 - ε) = (-1 - ε) + (-1) by ring, Real.rpow_add hy, Real.rpow_neg_one]
  field_simp

/-- `∫_{(c,∞)} (2/y) ε y^{−1−ε} = 2ε c^{−1−ε}/(1 + ε)`. -/
theorem E1 {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Ioi c, ENNReal.ofReal (2 / y * (ε * y ^ (-1 - ε))) =
      ENNReal.ofReal (2 * ε * (c ^ (-1 - ε) / (1 + ε))) := by
  have : ∀ y ∈ Ioi c, ENNReal.ofReal (2 / y * (ε * y ^ (-1 - ε))) =
      ENNReal.ofReal (2 * ε) * ENNReal.ofReal (y ^ (-2 - ε)) := fun y hy => by
    rw [rpow_div hε (hc.trans hy), ENNReal.ofReal_mul (by linarith)]
  rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_const_mul' _ _ ofReal_ne_top,
    lintegral_Ioi_rpow (by linarith) hc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  rw [show -2 - ε + 1 = -1 - ε by ring, show -(-2 - ε) - 1 = 1 + ε by ring]

/-- `∫_{(1,s]} (2s/y) ε y^{−1−ε} = 2sε(1 − s^{−1−ε})/(1 + ε)`. -/
theorem E2 {s : ℝ} (hs : 1 < s) :
    ∫⁻ y in Ioc 1 s, ENNReal.ofReal (s * (2 / y * (ε * y ^ (-1 - ε)))) =
      ENNReal.ofReal (s * (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε)))) := by
  have hs0 : 0 < s := by linarith
  have hsplit : Ioi (1 : ℝ) = Ioc 1 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs.le).symm
  have hall := E1 hε (c := 1) one_pos
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)] at hall
  have h2 := E1 hε hs0
  have hsm : ∀ (A : Set ℝ), ∫⁻ y in A, ENNReal.ofReal (s * (2 / y * (ε * y ^ (-1 - ε)))) =
      ENNReal.ofReal s * ∫⁻ y in A, ENNReal.ofReal (2 / y * (ε * y ^ (-1 - ε))) := fun A => by
    rw [← lintegral_const_mul' _ _ ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 ≤ 2 / y * (ε * y ^ (-1 - ε))
    · rw [ENNReal.ofReal_mul hs0.le]
    · push Not at hy
      rw [ENNReal.ofReal_of_nonpos hy.le, ENNReal.ofReal_of_nonpos (by nlinarith), mul_zero]
  rw [hsm]
  rw [Real.one_rpow, h2] at hall
  have hfin : ENNReal.ofReal (2 * ε * (s ^ (-1 - ε) / (1 + ε))) ≠ ⊤ := ofReal_ne_top
  have key : ∫⁻ y in Ioc 1 s, ENNReal.ofReal (2 / y * (ε * y ^ (-1 - ε))) =
      ENNReal.ofReal (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε))) := by
    have hle : s ^ (-1 - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith)
    have hnn : 0 ≤ s ^ (-1 - ε) := Real.rpow_nonneg hs0.le _
    apply (ENNReal.add_left_inj hfin).mp
    rw [hall, ← ENNReal.ofReal_add (by
      have : 0 ≤ 1 - s ^ (-1 - ε) := by linarith
      positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [key, ← ENNReal.ofReal_mul hs0.le]


omit hε in
/-- `W ε H` is the sum of the two side wastes: splitting on `b`, it equals
`Wside ε H b + Wside ε H (!b)`. -/
theorem W_split (H : HitFn) (b : Bool) : W ε H = Wside ε H b + Wside ε H (!b) := by
  cases b <;> simp [W, add_comm]

omit hε in
/-- For `0 < s`, multiplying `s ^ (-1 - ε)` by `s` cancels the `-1` in the
exponent, giving `s ^ (-ε)`. -/
theorem s_rpow {s : ℝ} (hs : 0 < s) : s * s ^ (-1 - ε) = s ^ (-ε) := by
  have h := Real.rpow_add hs (1 : ℝ) (-1 - ε)
  rw [Real.rpow_one, show (1 : ℝ) + (-1 - ε) = -ε by ring] at h
  exact h.symm

omit hε in
/-- Scaling a distance by `s` factors the Pareto power: for `0 < s` and
`0 < y`, `s * (s * y) ^ (-1 - ε)` equals `s ^ (-ε) * y ^ (-1 - ε)`. -/
theorem rpow_scale {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    s * (s * y) ^ (-1 - ε) = s ^ (-ε) * y ^ (-1 - ε) := by
  rw [Real.mul_rpow hs.le hy.le, ← mul_assoc, s_rpow hs]

/-- **The tail part of a side**: `∫_{(s,∞)} = s^{−ε} (W'(c) + 2ε/(1+ε))`. -/
theorem tail_part (H : HitFn) {s : ℝ} (hs : 1 < s) (hbe) (c : Bool) :
    ∫⁻ D in Ioi s, wst ε H c D =
      ENNReal.ofReal (s ^ (-ε)) * (Wside ε (H.tail s hs hbe) c +
        ENNReal.ofReal (2 * ε * (1 / (1 + ε)))) := by
  have hs0 : 0 < s := by linarith
  rw [lintegral_Ioi_scale hs0]
  have hpt : ∀ y ∈ Ioi (1 : ℝ), ENNReal.ofReal s * wst ε H c (s * y) =
      ENNReal.ofReal (s ^ (-ε)) * (wst ε (H.tail s hs hbe) c y +
        ENNReal.ofReal (2 / y * (ε * y ^ (-1 - ε)))) := by
    intro y hy
    have hy1 : (1 : ℝ) < y := hy
    have hy0 : 0 < y := by linarith
    have hge := (H.tail s hs hbe).ge c y hy1
    rw [HitFn.tail_h] at hge
    have hA : 0 ≤ ((H.tail s hs hbe).h c y - y) / y * (ε * y ^ (-1 - ε)) := by
      rw [HitFn.tail_h]
      have := Real.rpow_nonneg hy0.le (-1 - ε)
      apply mul_nonneg (div_nonneg (by linarith) hy0.le); positivity
    have hB : 0 ≤ 2 / y * (ε * y ^ (-1 - ε)) := by
      have := Real.rpow_nonneg hy0.le (-1 - ε); positivity
    unfold wst
    rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_mul hs0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
    congr 1
    rw [HitFn.tail_h]
    have hsc := rpow_scale (ε := ε) hs0 hy0
    have hh : H.h c (s * y) = s * ((H.h c (s * y) - 2 * s) / s) + 2 * s := by
      field_simp; ring
    set X := (H.h c (s * y) - 2 * s) / s
    rw [hh]
    have e1 : s * ((s * X + 2 * s - s * y) / (s * y) * (ε * (s * y) ^ (-1 - ε))) =
        ((X - y + 2) / y) * ε * (s * (s * y) ^ (-1 - ε)) := by
      field_simp; ring
    rw [e1, hsc]
    field_simp
  rw [← lintegral_const_mul' _ _ ofReal_ne_top, setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_right _ (by fun_prop), E1 hε one_pos,
    Real.one_rpow]
  rfl

/-- **The recursion**: `W(H) ≥ 2c(s + s^{−ε}) + s^{−ε} W(H')` for the first sweep `s` and the
rescaled tail `H'`, `c = ε/(1+ε)`. -/
theorem recursion (H : HitFn) : ∃ s : ℝ, 1 < s ∧ ∃ H' : HitFn,
    ENNReal.ofReal (2 * (ε / (1 + ε)) * (s + s ^ (-ε))) + ENNReal.ofReal (s ^ (-ε)) * W ε H' ≤
      W ε H := by
  obtain ⟨b, s, hs1, ha, hb⟩ := H.first_sweep
  have hs0 : 0 < s := by linarith
  have hbe : ∀ c D, s < D → 2 * s + D ≤ H.h c D := by
    intro c D hD
    rcases Bool.eq_false_or_eq_true c with rfl | rfl <;> rcases Bool.eq_false_or_eq_true b with rfl | rfl
    all_goals first
      | (have := hb D hD; linarith)
      | (have := ha D (by linarith); simpa using this)
  refine ⟨s, hs1, H.tail s hs1 hbe, ?_⟩
  have hsplit : Ioi (1 : ℝ) = Ioc 1 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs1.le).symm
  have side : ∀ c, Wside ε H c = (∫⁻ D in Ioc 1 s, wst ε H c D) + ∫⁻ D in Ioi s, wst ε H c D :=
    fun c => by rw [Wside, hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  -- the first sweep of the other side
  have hfirst : ∫⁻ y in Ioc 1 s, ENNReal.ofReal (s * (2 / y * (ε * y ^ (-1 - ε)))) ≤
      ∫⁻ D in Ioc 1 s, wst ε H (!b) D := by
    apply setLIntegral_mono' measurableSet_Ioc
    intro y hy
    have hy1 : 1 < y := hy.1
    have hy0 : 0 < y := by linarith
    apply ENNReal.ofReal_le_ofReal
    have := ha y hy1
    have hr := Real.rpow_nonneg hy0.le (-1 - ε)
    have : s * (2 / y) ≤ (H.h (!b) y - y) / y := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hy0]; linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [W_split H b, side, side, tail_part hε H hs1 hbe, tail_part hε H hs1 hbe,
    W_split (H.tail s hs1 hbe) b]
  rw [E2 hε hs1] at hfirst
  set Tb := ENNReal.ofReal (s ^ (-ε)) * (Wside ε (H.tail s hs1 hbe) b +
    ENNReal.ofReal (2 * ε * (1 / (1 + ε))))
  set Tn := ENNReal.ofReal (s ^ (-ε)) * (Wside ε (H.tail s hs1 hbe) (!b) +
    ENNReal.ofReal (2 * ε * (1 / (1 + ε))))
  have hsum : ENNReal.ofReal (2 * (ε / (1 + ε)) * (s + s ^ (-ε))) +
      ENNReal.ofReal (s ^ (-ε)) * (Wside ε (H.tail s hs1 hbe) b + Wside ε (H.tail s hs1 hbe) (!b))
      = ENNReal.ofReal (s * (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε)))) + (Tb + Tn) := by
    have hle : s ^ (-1 - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1.le (by linarith)
    have hp : 0 ≤ s ^ (-ε) := Real.rpow_nonneg hs0.le _
    have h0 : 0 ≤ s * (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε))) := by
      have : 0 ≤ 1 - s ^ (-1 - ε) := by linarith
      positivity
    have hsplit2 : ENNReal.ofReal (2 * (ε / (1 + ε)) * (s + s ^ (-ε))) =
        ENNReal.ofReal (s * (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε)))) +
        ENNReal.ofReal (s ^ (-ε)) * ENNReal.ofReal (2 * ε * (1 / (1 + ε))) +
        ENNReal.ofReal (s ^ (-ε)) * ENNReal.ofReal (2 * ε * (1 / (1 + ε))) := by
      rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_add h0 (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hss := s_rpow (ε := ε) hs0
      field_simp
      rw [mul_sub, hss]
      ring
    rw [hsplit2]
    simp only [Tb, Tn, mul_add]
    ring
  rw [hsum]
  calc ENNReal.ofReal (s * (2 * ε * ((1 - s ^ (-1 - ε)) / (1 + ε)))) + (Tb + Tn)
      ≤ (∫⁻ D in Ioc 1 s, wst ε H (!b) D) + (Tb + Tn) := add_le_add_left hfirst _
    _ ≤ (∫⁻ D in Ioc 1 s, wst ε H b D) + Tb + ((∫⁻ D in Ioc 1 s, wst ε H (!b) D) + Tn) := by
        rw [show (∫⁻ D in Ioc 1 s, wst ε H b D) + Tb + ((∫⁻ D in Ioc 1 s, wst ε H (!b) D) + Tn) =
          (∫⁻ D in Ioc 1 s, wst ε H b D) + ((∫⁻ D in Ioc 1 s, wst ε H (!b) D) + (Tb + Tn)) by ring]
        exact le_add_self


/-- **The coefficient**: `Λ (1 − s^{−ε}) ≤ c (s + s^{−ε})`, `Λ = (K − ε)/(1+ε)`, `c = ε/(1+ε)`. -/
theorem coef (hε1 : ε ≤ 1) {s : ℝ} (hs : 1 < s) :
    (3591 / 1000 - ε) / (1 + ε) * (1 - s ^ (-ε)) ≤ ε / (1 + ε) * (s + s ^ (-ε)) := by
  have hs0 : 0 < s := by linarith
  have hl : 0 < Real.log s := Real.log_pos hs
  have hq : 1 - ε * Real.log s ≤ s ^ (-ε) := by
    rw [Real.rpow_def_of_pos hs0]
    have := Real.add_one_le_exp (Real.log s * -ε)
    linarith
  have hK := log_le hs0
  have h1 : 1 - s ^ (-ε) ≤ ε * Real.log s := by linarith
  have h2 : (3591 / 1000 - ε) * Real.log s ≤ s + s ^ (-ε) := by nlinarith
  have hΛ : 0 ≤ (3591 / 1000 - ε) / (1 + ε) := div_nonneg (by linarith) (by linarith)
  calc (3591 / 1000 - ε) / (1 + ε) * (1 - s ^ (-ε))
      ≤ (3591 / 1000 - ε) / (1 + ε) * (ε * Real.log s) := mul_le_mul_of_nonneg_left h1 hΛ
    _ = ε / (1 + ε) * ((3591 / 1000 - ε) * Real.log s) := by ring
    _ ≤ ε / (1 + ε) * (s + s ^ (-ε)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hε.le (by linarith))

/-- **The waste of every hit function is at least `2Λ`.** -/
theorem W_ge (hε1 : ε ≤ 1) (H : HitFn) :
    ENNReal.ofReal (2 * ((3591 / 1000 - ε) / (1 + ε))) ≤ W ε H := by
  set Λ := (3591 / 1000 - ε) / (1 + ε)
  set c := ε / (1 + ε) with hcdef
  have hc : 0 < c := div_pos hε (by linarith)
  set w := ⨅ H : HitFn, W ε H
  suffices hw : ENNReal.ofReal (2 * Λ) ≤ w from hw.trans (iInf_le _ H)
  by_contra hlt
  push Not at hlt
  have hwt : w ≠ ⊤ := ne_top_of_lt hlt
  set x := w.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hwx : w = ENNReal.ofReal x := (ENNReal.ofReal_toReal hwt).symm
  have hx2 : x < 2 * Λ := by
    rw [hwx] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0).mp hlt
  set θ := c / (c + x + 1)
  have hθ0 : 0 < θ := div_pos hc (by linarith)
  have hθ1 : θ * (2 * c + x) ≤ 2 * c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  set g := min ((2 * Λ - x) * θ) (2 * c)
  have hg : 0 < g := lt_min (mul_pos (by linarith) hθ0) (by linarith)
  have hall : ∀ H : HitFn, ENNReal.ofReal (x + g) ≤ W ε H := by
    intro H
    obtain ⟨s, hs1, H', hrec⟩ := recursion hε H
    have hs0 : 0 < s := by linarith
    set q := s ^ (-ε)
    have hq0 : 0 ≤ q := Real.rpow_nonneg hs0.le _
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs1 (by linarith)
    have hW' : ENNReal.ofReal x ≤ W ε H' := hwx ▸ iInf_le _ H'
    have hcoef := coef hε hε1 hs1
    have hreal : x + g ≤ 2 * c * (s + q) + q * x := by
      rcases le_or_gt θ (1 - q) with h | h
      · have : g ≤ (2 * Λ - x) * θ := min_le_left _ _
        nlinarith
      · have : g ≤ 2 * c := min_le_right _ _
        nlinarith
    calc ENNReal.ofReal (x + g) ≤ ENNReal.ofReal (2 * c * (s + q) + q * x) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 * c * (s + q)) + ENNReal.ofReal q * ENNReal.ofReal x := by
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (2 * c * (s + q)) + ENNReal.ofReal q * W ε H' := by gcongr
      _ ≤ W ε H := hrec
  have h1 : ENNReal.ofReal (x + g) ≤ w := le_iInf hall
  rw [hwx] at h1
  have := (ENNReal.ofReal_le_ofReal_iff hx0).mp h1
  linarith

end waste


/-! ## 5. The model: the hit function of one outcome -/

section model

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Formalization
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Specs
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The point `y` of the line. -/
noncomputable def lpt (y : ℝ) : E2 := !₂[y, 0]

/-- The instance `w₀` with its target moved to `y`. -/
noncomputable def instY (w₀ : SearchInstance) (y : ℝ) : SearchInstance :=
  { w₀ with hidden := lpt y, exits := {lpt y} }

/-- Moving the hidden target of a well-formed instance `w₀` to the point
`lpt y`, with `1 ≤ |y|`, keeps it well-formed for
`Models.parts_line_randomized`: `instY w₀ y` has hidden point and exit set
`{lpt y}`, and the distance condition becomes `1 ≤ |(lpt y) 0|`, i.e. `hy`. -/
theorem instY_wf {w₀ : SearchInstance} (hw : WellFormed Models.parts_line_randomized w₀) {y : ℝ}
    (hy : 1 ≤ |y|) : WellFormed Models.parts_line_randomized (instY w₀ y) := by
  obtain ⟨h1, -, ⟨-, -, hD, hs, -⟩, h4, h5, h6, h7, h8⟩ := hw
  refine ⟨h1, by show ({lpt y} : Finset E2).card = 1; simp, ⟨by simp [instY, lpt], ?_, hD, hs,
    Finset.mem_singleton_self _⟩, h4, h5, h6, h7, h8⟩
  show 1 ≤ |(lpt y) 0|
  simpa [lpt] using hy

/-- The absolute difference of the first coordinates of `a` and `b` in
`EuclideanSpace ℝ (Fin 2)` does not exceed their Euclidean distance `dist a b`. -/
theorem coord_le (a b : E2) : |a 0 - b 0| ≤ dist a b := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  apply Real.abs_le_sqrt
  rw [sq_abs, sq_abs]
  nlinarith [sq_nonneg (a 1 - b 1)]

/-- The points `lpt a = !₂[a, 0]` and `lpt b = !₂[b, 0]` on the line differ
only in the first coordinate, so `dist (lpt a) (lpt b) = |a - b|`. -/
theorem dist_lpt (a b : ℝ) : dist (lpt a) (lpt b) = |a - b| := dist_line a b

variable (alg : Models.model_line_randomized.Algo) (hsol : ∀ w : Models.model_line_randomized.World, Models.model_line_randomized.admits alg w → Models.model_line_randomized.Solves alg w)
  (w₀ : Models.model_line_randomized.World) (hw₀ : Models.model_line_randomized.admits alg w₀)

/-- The algorithm `alg` has a single agent: `alg.1.k = 1`, from `alg.2.1`. -/
theorem k_one : alg.1.k = 1 := alg.2.1

/-- The robot. -/
def r0 : Fin alg.1.k := ⟨0, by rw [k_one]; omega⟩

/-- The world of the target `y`. -/
noncomputable def wY (y : ℝ) (hy : 1 ≤ |y|) : Models.model_line_randomized.World := ⟨instY w₀.1 y, instY_wf w₀.2 hy⟩

include hsol hw₀

/-- What `Solves` gives at the target `y`. -/
theorem solvesY {y : ℝ} (hy : 1 ≤ |y|) : LinearSearchRandomWithin alg.1 (instY w₀.1 y) :=
  hsol (wY w₀ y hy) hw₀

omit hsol hw₀ in
theorem speed_one (i : Fin alg.1.k) : alg.1.speed i = 1 := alg.2.2.2.2.2.2.2.2 rfl i

/-- The run of the outcome `p` at the target `y`. -/
noncomputable def run (y : ℝ) (r : Fin alg.1.k → ℝ) : ℝ → E2 := alg.1.γ (instY w₀.1 y) r (r0 alg)

theorem run_speed {y : ℝ} (hy : 1 ≤ |y|) {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    SpeedBounded 1 (run alg w₀ y p.1) := by
  have := (solvesY alg hsol w₀ hw₀ hy).1 p hp (r0 alg)
  rwa [speed_one] at this

omit hsol hw₀ in
theorem run_zero (y : ℝ) (hy : 1 ≤ |y|) (r) : run alg w₀ y r 0 = 0 := by
  have := alg.2.2.1 (instY w₀.1 y) (instY_wf w₀.2 hy) r (r0 alg)
  show alg.1.γ (instY w₀.1 y) r (r0 alg) 0 = 0
  rw [this]
  exact (w₀.2.2.2.1.2.2.2.1)

omit hsol hw₀ in
theorem run_line (y : ℝ) (hy : 1 ≤ |y|) (r) {t : ℝ} (ht : 0 ≤ t) : run alg w₀ y r t 1 = 0 := by
  have := alg.2.2.2.2.1 (instY w₀.1 y) (instY_wf w₀.2 hy) r (r0 alg) t ht
  have hD : (instY w₀.1 y).domain = lineAxis := w₀.2.2.2.1.2.2.1
  rw [hD] at this
  exact this

theorem run_reach {y : ℝ} (hy : 1 ≤ |y|) {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    ∃ t, 0 ≤ t ∧ run alg w₀ y p.1 t = lpt y := by
  obtain ⟨-, -, tt, hreach, -⟩ := solvesY alg hsol w₀ hw₀ hy
  obtain ⟨i, ht0, hti⟩ := hreach p hp
  have hi : i = r0 alg := Fin.ext (by have := i.isLt; have := k_one alg; simp only [r0]; omega)
  exact ⟨tt p.1, ht0, by rw [run, ← hi]; exact hti⟩

/-- **The first hit** of `y` in the run of the outcome `p`. -/
theorem hit_ex {y : ℝ} (hy : 1 ≤ |y|) {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    ∃ a, 0 ≤ a ∧ run alg w₀ y p.1 a = lpt y ∧
      ∀ t, 0 ≤ t → run alg w₀ y p.1 t = lpt y → a ≤ t :=
  MobilityMatters.Survey.EvacuationDisk.WirelessLower.hit_spec (run_speed alg hsol w₀ hw₀ hy hp) (run_reach alg hsol w₀ hw₀ hy hp)


/-- The first hit time of `y` in the run of the outcome `p` (`0` off the targets). -/
noncomputable def hitT {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) (y : ℝ) : ℝ :=
  if hy : 1 ≤ |y| then Classical.choose (hit_ex alg hsol w₀ hw₀ hy hp) else 0

variable {alg w₀}

theorem hitT_spec {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) {y : ℝ}
    (hy : 1 ≤ |y|) :
    0 ≤ hitT alg hsol w₀ hw₀ hp y ∧ run alg w₀ y p.1 (hitT alg hsol w₀ hw₀ hp y) = lpt y ∧
      ∀ t, 0 ≤ t → run alg w₀ y p.1 t = lpt y → hitT alg hsol w₀ hw₀ hp y ≤ t := by
  unfold hitT; simp only [hy, ↓reduceDIte]; exact Classical.choose_spec (hit_ex alg hsol w₀ hw₀ hy hp)

theorem hitT_ge {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) {y : ℝ}
    (hy : 1 ≤ |y|) : |y| ≤ hitT alg hsol w₀ hw₀ hp y := by
  obtain ⟨h0, hr, -⟩ := hitT_spec hsol hw₀ hp hy
  have := run_speed alg hsol w₀ hw₀ hy hp 0 _ le_rfl h0
  rw [run_zero alg w₀ y hy, hr, zero_eq_linePoint, one_mul, sub_zero] at this
  rw [show (!₂[0, 0] : E2) = lpt 0 from rfl, dist_lpt] at this
  simpa using this

/-- **The runs of two targets agree until the first of them is hit.** -/
theorem agree {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) {y y' : ℝ}
    (hy : 1 ≤ |y|) (hy' : 1 ≤ |y'|) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ hitT alg hsol w₀ hw₀ hp y) (ht' : t ≤ hitT alg hsol w₀ hw₀ hp y') :
    run alg w₀ y p.1 t = run alg w₀ y' p.1 t := by
  have hcaus := (solvesY alg hsol w₀ hw₀ hy).2.1 p hp (instY w₀.1 y')
    (by simp [SameShape, instY])
  have hlt : ∀ s, 0 ≤ s → s < hitT alg hsol w₀ hw₀ hp y → s < hitT alg hsol w₀ hw₀ hp y' →
      run alg w₀ y p.1 s = run alg w₀ y' p.1 s := by
    intro s hs0 hs hs'
    by_contra hne
    obtain ⟨j, u, hu0, hus, hf⟩ := hcaus (r0 alg) s hne
    have hj : j = r0 alg := Fin.ext (by have := j.isLt; have := k_one alg; simp only [r0]; omega)
    subst hj
    rcases hf with hf | hf
    · have := (hitT_spec hsol hw₀ hp hy).2.2 u hu0 hf; linarith
    · have := (hitT_spec hsol hw₀ hp hy').2.2 u hu0 hf; linarith
  rcases (lt_or_eq_of_le ht).symm.elim (fun h => Or.inr h) (fun h => Or.inl h) with h | h
  · rcases lt_or_eq_of_le ht' with h' | h'
    · exact hlt t ht0 h h'
    · rw [h']
      exact agree_at_limit (run_speed alg hsol w₀ hw₀ hy hp) (run_speed alg hsol w₀ hw₀ hy' hp)
        (by linarith [hitT_ge hsol hw₀ hp hy']) (fun s hs0 hs => hlt s hs0 (by linarith) hs)
  · rw [h]
    exact agree_at_limit (run_speed alg hsol w₀ hw₀ hy hp) (run_speed alg hsol w₀ hw₀ hy' hp)
      (by linarith [hitT_ge hsol hw₀ hp hy]) (fun s hs0 hs => hlt s hs0 hs (by linarith))


/-- The target of side `b` at distance `D`. -/
def tgt (b : Bool) (D : ℝ) : ℝ := if b then D else -D

omit hsol hw₀ in
theorem abs_tgt (b : Bool) {D : ℝ} (hD : 0 ≤ D) : |tgt b D| = D := by
  cases b <;> simp [tgt, abs_of_nonneg hD]

theorem run_cont {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) {y : ℝ}
    (hy : 1 ≤ |y|) (T : ℝ) :
    ContinuousOn (fun t => run alg w₀ y p.1 t 0) (Set.Icc 0 T) := by
  have hsp := run_speed alg hsol w₀ hw₀ hy hp
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a b with h | h
  · have := hsp a b ha.1 h; rw [one_mul] at this
    exact (coord_le _ _).trans (this.trans (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]))
  · have := hsp b a hb.1 h; rw [one_mul] at this
    rw [abs_sub_comm]
    exact (coord_le _ _).trans (this.trans (by rw [abs_of_nonneg (by linarith)]))

/-- **The hit function of the outcome `p`.** -/
noncomputable def hitFn {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) : HitFn where
  h b D := hitT alg hsol w₀ hw₀ hp (tgt b D)
  ge b D hD := by
    have := hitT_ge hsol hw₀ hp (y := tgt b D) (by rw [abs_tgt b (by linarith)]; linarith)
    rwa [abs_tgt b (by linarith)] at this
  mono b D D' hD hDD' := by
    have hy : 1 ≤ |tgt b D| := by rw [abs_tgt b (by linarith)]; linarith
    have hy' : 1 ≤ |tgt b D'| := by rw [abs_tgt b (by linarith)]; linarith
    by_contra hlt
    push Not at hlt
    obtain ⟨h0', hr', -⟩ := hitT_spec hsol hw₀ hp hy'
    -- the run of `D'` passes `D` before it reaches `D'`
    have hivt : ∃ τ, 0 ≤ τ ∧ τ ≤ hitT alg hsol w₀ hw₀ hp (tgt b D') ∧
        run alg w₀ (tgt b D') p.1 τ 0 = tgt b D := by
      have hc := run_cont hsol hw₀ hp hy' (hitT alg hsol w₀ hw₀ hp (tgt b D'))
      have hz : run alg w₀ (tgt b D') p.1 0 0 = 0 := by
        rw [run_zero alg w₀ _ hy']; rfl
      have he : run alg w₀ (tgt b D') p.1 (hitT alg hsol w₀ hw₀ hp (tgt b D')) 0 = tgt b D' := by
        rw [hr']; rfl
      cases b
      · obtain ⟨τ, hτ, hτv⟩ := intermediate_value_Icc' h0' hc
          (show tgt false D ∈ Set.Icc _ _ by rw [hz, he]; simp only [tgt, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith)
        exact ⟨τ, hτ.1, hτ.2, hτv⟩
      · obtain ⟨τ, hτ, hτv⟩ := intermediate_value_Icc h0' hc
          (show tgt true D ∈ Set.Icc _ _ by rw [hz, he]; simp only [tgt, ↓reduceIte]; constructor <;> linarith)
        exact ⟨τ, hτ.1, hτ.2, hτv⟩
    obtain ⟨τ, hτ0, hτ, hτv⟩ := hivt
    have hpt : run alg w₀ (tgt b D') p.1 τ = lpt (tgt b D) := by
      ext i; fin_cases i
      · exact hτv
      · exact run_line alg w₀ _ hy' p.1 hτ0
    have hag := agree hsol hw₀ hp hy hy' hτ0 (by linarith) hτ
    rw [hpt] at hag
    have := (hitT_spec hsol hw₀ hp hy).2.2 τ hτ0 hag
    linarith
  opp b D D' hD hD' hle := by
    have hy : 1 ≤ |tgt b D| := by rw [abs_tgt b (by linarith)]; linarith
    have hy' : 1 ≤ |tgt (!b) D'| := by rw [abs_tgt (!b) (by linarith)]; linarith
    obtain ⟨h0', hr', -⟩ := hitT_spec hsol hw₀ hp hy'
    obtain ⟨h0, hr, -⟩ := hitT_spec hsol hw₀ hp hy
    have hag := agree hsol hw₀ hp hy hy' h0' hle le_rfl
    rw [hr'] at hag
    have hsp := run_speed alg hsol w₀ hw₀ hy hp _ _ h0' hle
    rw [hag, hr, one_mul, dist_lpt] at hsp
    have : |tgt (!b) D' - tgt b D| = D' + D := by
      cases b
      · show |D' - -D| = D' + D
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
      · show |-D' - D| = D' + D
        rw [show -D' - D = -(D' + D) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [this] at hsp
    linarith


/-! ## 6. Yao's averaging -/

omit hsol hw₀ in
theorem list_sum_le {α : Type*} (l : List α) {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

omit hsol hw₀ in
theorem list_lintegral_le {α : Type*} (l : List α) (f : α → ℝ → ℝ≥0∞) (S : Set ℝ) :
    (l.map fun a => ∫⁻ x in S, f a x).sum ≤ ∫⁻ x in S, (l.map fun a => f a x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans
      (le_lintegral_add (μ := MeasureTheory.volume.restrict S) (fun x => f a x)
        (fun x => (l.map fun a => f a x).sum))

omit hsol hw₀ in
theorem ofReal_list_sum {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 ≤ f a) :
    (l.map fun a => ENNReal.ofReal (f a)).sum = ENNReal.ofReal (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun b hb => h b (List.mem_cons_of_mem a hb), ENNReal.ofReal_add (h a List.mem_cons_self)
      (List.sum_nonneg fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact h b (List.mem_cons_of_mem a hb))]

omit hsol hw₀ in
theorem sum_split {α : Type*} (l : List α) (π h : α → ℝ) {D : ℝ} (hD : D ≠ 0) :
    (l.map fun a => π a * ((h a - D) / D)).sum = (l.map fun a => π a * h a).sum / D -
      (l.map π).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    field_simp
    ring

/-- **The pointwise bound**: averaged over the outcomes, the waste at `D` is at most `T − 1`. -/
theorem avg_le {b : Bool} {D : ℝ} (hD : 1 < D) :
    (alg.1.dist.support.attach.map fun a =>
      a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D)).sum ≤ alg.1.T - 1 := by
  have hD0 : 0 < D := by linarith
  have hy : 1 ≤ |tgt b D| := by rw [abs_tgt b hD0.le]; linarith
  obtain ⟨-, -, tt, hreach, hexp⟩ := solvesY alg hsol w₀ hw₀ hy
  set A := alg.1.dist.support.attach
  have hdist : dist (instY w₀.1 (tgt b D)).start (instY w₀.1 (tgt b D)).hidden = D := by
    show dist w₀.1.start (lpt (tgt b D)) = D
    rw [w₀.2.2.2.1.2.2.2.1, zero_eq_linePoint, show (!₂[0, 0] : E2) = lpt 0 from rfl, dist_lpt,
      zero_sub, abs_neg, abs_tgt b hD0.le]
  have hexp' : (A.map fun a => a.1.2 * tt a.1.1).sum ≤ alg.1.T * D := by
    rw [← hdist]
    have : (A.map fun a => a.1.2 * tt a.1.1) = alg.1.dist.support.map fun p => p.2 * tt p.1 :=
      List.attach_map_val (f := fun p : (Fin alg.1.k → ℝ) × ℝ => p.2 * tt p.1)
    rw [this]
    exact hexp
  have hle : (A.map fun a => a.1.2 * (hitFn hsol hw₀ a.2).h b D).sum ≤
      (A.map fun a => a.1.2 * tt a.1.1).sum := by
    refine list_sum_le A fun a _ => mul_le_mul_of_nonneg_left ?_ (alg.1.dist.prob_nonneg a.1 a.2)
    obtain ⟨i, h0, hi⟩ := hreach a.1 a.2
    have hi' : i = r0 alg := Fin.ext (by have := i.isLt; have := k_one alg; simp only [r0]; omega)
    subst hi'
    exact (hitT_spec hsol hw₀ a.2 hy).2.2 (tt a.1.1) h0 hi
  have hπ : (A.map fun a => a.1.2).sum = 1 := by
    have : (A.map fun a => a.1.2) = alg.1.dist.support.map Prod.snd :=
      List.attach_map_val (f := Prod.snd)
    rw [this]; exact alg.1.dist.prob_sum
  have hsplit : (A.map fun a => a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D)).sum =
      (A.map fun a => a.1.2 * (hitFn hsol hw₀ a.2).h b D).sum / D - (A.map fun a => a.1.2).sum :=
    sum_split A _ _ hD0.ne'
  rw [hsplit, hπ]
  have : (A.map fun a => a.1.2 * (hitFn hsol hw₀ a.2).h b D).sum / D ≤ alg.1.T := by
    rw [div_le_iff₀ hD0]; linarith
  linarith


omit hsol hw₀ in
theorem sum_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit hsol hw₀ in
theorem esum_add {α : Type*} (l : List α) (f g : α → ℝ≥0∞) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit hsol hw₀ in
theorem esum_mul_right {α : Type*} (l : List α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit hsol hw₀ in
/-- `∫_{(1,∞)} ε D^{−1−ε} = 1`. -/
theorem pareto_one {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (ε * D ^ (-1 - ε)) = 1 := by
  have : ∀ D ∈ Ioi (1 : ℝ), ENNReal.ofReal (ε * D ^ (-1 - ε)) =
      ENNReal.ofReal ε * ENNReal.ofReal (D ^ (-1 - ε)) := fun D _ => ENNReal.ofReal_mul hε.le
  rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_const_mul' _ _ ofReal_ne_top,
    lintegral_Ioi_rpow (by linarith) one_pos, Real.one_rpow, ← ENNReal.ofReal_mul hε.le,
    show -(-1 - ε) - 1 = ε by ring, mul_one_div_cancel hε.ne', ENNReal.ofReal_one]

/-- **One side, averaged over the outcomes**: `Σ π_p W_b(H_p) ≤ T − 1`. -/
theorem side_le {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    (alg.1.dist.support.attach.map fun a =>
      ENNReal.ofReal a.1.2 * Wside ε (hitFn hsol hw₀ a.2) b).sum ≤ ENNReal.ofReal (alg.1.T - 1) := by
  set A := alg.1.dist.support.attach
  have h1 : (A.map fun a => ENNReal.ofReal a.1.2 * Wside ε (hitFn hsol hw₀ a.2) b) =
      A.map fun a => ∫⁻ D in Ioi 1, ENNReal.ofReal a.1.2 * wst ε (hitFn hsol hw₀ a.2) b D := by
    refine List.map_congr_left fun a _ => ?_
    rw [Wside, lintegral_const_mul' _ _ ofReal_ne_top]
  rw [h1]
  refine (list_lintegral_le A _ _).trans ?_
  calc ∫⁻ D in Ioi 1, (A.map fun a => ENNReal.ofReal a.1.2 * wst ε (hitFn hsol hw₀ a.2) b D).sum
      ≤ ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (alg.1.T - 1) * ENNReal.ofReal (ε * D ^ (-1 - ε)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun D hD => ?_
        have hD1 : (1 : ℝ) < D := hD
        have hρ : 0 ≤ ε * D ^ (-1 - ε) := mul_nonneg hε.le (Real.rpow_nonneg (by linarith) _)
        have hx : ∀ a ∈ A, 0 ≤ a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D * (ε * D ^ (-1 - ε))) :=
          fun a _ => mul_nonneg (alg.1.dist.prob_nonneg a.1 a.2)
            (mul_nonneg (div_nonneg (by linarith [(hitFn hsol hw₀ a.2).ge b D hD1]) (by linarith)) hρ)
        have e : (A.map fun a => ENNReal.ofReal a.1.2 * wst ε (hitFn hsol hw₀ a.2) b D) =
            A.map fun a => ENNReal.ofReal
              (a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D * (ε * D ^ (-1 - ε)))) := by
          refine List.map_congr_left fun a _ => ?_
          rw [wst, ← ENNReal.ofReal_mul (alg.1.dist.prob_nonneg a.1 a.2)]
        rw [e, ofReal_list_sum A _ hx, ← ENNReal.ofReal_mul' hρ]
        apply ENNReal.ofReal_le_ofReal
        set g : { x // x ∈ alg.1.dist.support } → ℝ :=
          fun a => a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D)
        have e2 : (A.map fun a => a.1.2 * (((hitFn hsol hw₀ a.2).h b D - D) / D *
            (ε * D ^ (-1 - ε)))).sum = (A.map g).sum * (ε * D ^ (-1 - ε)) := by
          rw [← sum_mul_right]; congr 1; refine List.map_congr_left fun a _ => ?_
          simp only [g]; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_right (avg_le hsol hw₀ hD1) hρ
    _ = ENNReal.ofReal (alg.1.T - 1) := by
        rw [lintegral_const_mul' _ _ ofReal_ne_top, pareto_one hε, mul_one]

/-- **Yao's averaging**: `T ≥ 1 + (K − ε)/(1 + ε)` for every `0 < ε ≤ 1`. -/
theorem T_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + (3591 / 1000 - ε) / (1 + ε) ≤ alg.1.T := by
  set A := alg.1.dist.support.attach
  set Λ := (3591 / 1000 - ε) / (1 + ε)
  have hΛ : 0 < Λ := div_pos (by linarith) (by linarith)
  have hπ : (A.map fun a => ENNReal.ofReal a.1.2) = A.map fun a => ENNReal.ofReal a.1.2 := rfl
  have hsum : (A.map fun a => ENNReal.ofReal a.1.2).sum = 1 := by
    rw [ofReal_list_sum A _ (fun a _ => alg.1.dist.prob_nonneg a.1 a.2)]
    have : (A.map fun a => a.1.2) = alg.1.dist.support.map Prod.snd :=
      List.attach_map_val (f := Prod.snd)
    rw [this, alg.1.dist.prob_sum, ENNReal.ofReal_one]
  have hlow : ENNReal.ofReal (2 * Λ) ≤
      (A.map fun a => ENNReal.ofReal a.1.2 * W ε (hitFn hsol hw₀ a.2)).sum := by
    calc ENNReal.ofReal (2 * Λ) = (A.map fun a => ENNReal.ofReal a.1.2).sum * ENNReal.ofReal (2 * Λ) := by
          rw [hsum, one_mul]
      _ = (A.map fun a => ENNReal.ofReal a.1.2 * ENNReal.ofReal (2 * Λ)).sum := by
          rw [esum_mul_right]
      _ ≤ _ := by
          refine List.sum_le_sum fun a _ => ?_
          have := W_ge hε hε1 (hitFn hsol hw₀ a.2)
          gcongr
  have hup : (A.map fun a => ENNReal.ofReal a.1.2 * W ε (hitFn hsol hw₀ a.2)).sum ≤
      ENNReal.ofReal (alg.1.T - 1) + ENNReal.ofReal (alg.1.T - 1) := by
    have e : (A.map fun a => ENNReal.ofReal a.1.2 * W ε (hitFn hsol hw₀ a.2)) =
        A.map fun a => ENNReal.ofReal a.1.2 * Wside ε (hitFn hsol hw₀ a.2) true +
          ENNReal.ofReal a.1.2 * Wside ε (hitFn hsol hw₀ a.2) false := by
      refine List.map_congr_left fun a _ => ?_
      rw [W, mul_add]
    rw [e, esum_add]
    exact add_le_add (side_le hsol hw₀ hε true) (side_le hsol hw₀ hε false)
  have hle := hlow.trans hup
  have hT1 : 0 ≤ alg.1.T - 1 := by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le, add_zero] at hle
    have := ENNReal.ofReal_pos.mpr (show 0 < 2 * Λ by linarith)
    exact absurd hle (not_le.mpr this)
  rw [← ENNReal.ofReal_add hT1 hT1, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
  linarith

end model


/-! ## 7. The rows -/

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Formalization in
/-- **[Kao1996Randomized] Theorem 4.1 (lower bound), `line-randomized`** — every randomised
strategy has expected competitive ratio at least `4.5910`, exactly as generated. -/
theorem obligation_lb_Kao1996Randomized_line_randomized_0 :
    Claims.linear_search.obligation_lb_Kao1996Randomized_line_randomized_0
      Models.model_line_randomized rfl := by
  intro alg hsol ε' hε'
  obtain ⟨w₀, hw₀⟩ := Compose.admits_line_instance _ _ alg alg.2.1
    (by have h : alg.1.k = 1 := alg.2.1; omega) rfl rfl trivial (fun h => nomatch h)
  refine ⟨w₀, ?_⟩
  have hcost : Models.model_line_randomized.cost alg w₀ = alg.1.T := by
    show alg.1.dist.expect (fun _ => alg.1.T) = alg.1.T
    rw [SearchDistribution.expect_const]
  rw [hcost]
  set ε := min 1 (ε' / 10)
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεε : ε ≤ ε' / 10 := min_le_right _ _
  have h := T_ge hsol hw₀ hε hε1
  have : 3591 / 1000 - 4591 / 1000 * ε ≤ (3591 / 1000 - ε) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

open MobilityMatters.Formalization in
/-- **The optimality row of `line-randomized`**: `4.5912` is attained (`SmartCow`) and `4.5910`
is needed. -/
theorem obligation_optimal_time_line_randomized :
    Claims.linear_search.obligation_optimal_time_line_randomized
      Models.model_line_randomized rfl :=
  ⟨SmartCow.obligation_Kao1996Randomized_line_randomized_0,
    obligation_lb_Kao1996Randomized_line_randomized_0⟩

#print axioms obligation_lb_Kao1996Randomized_line_randomized_0
#print axioms obligation_optimal_time_line_randomized

end MobilityMatters.Survey.LinearSearch.KaoLower
