module

public import MobilityMatters.Survey.Gathering.FcomAlg5Runs

@[expose] public section

/-!
# Algorithm 5 on the line: the rule, case by case

Orientation `ori 0 = -1`, `ori 1 = 1` (robot 0 starts at `0`, robot 1 at `D₀ > 0`), the distance
`Dst = x₁ - x₀`, the oriented snapshot distance `sds`, the *Start* step `sact`, and the outcome of
a *Compute* for each colour seen (`S_compute`, `R_compute`, `C_compute_zero`, `C_compute_pos`);
the stopping points (`stop1_exact`, `stop1_mem`, `stop1_close`).
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## Stopping points -/

theorem stop1_exact {a D : ℝ} (τ : ℝ) (h : |D - a| ≤ 1) : stop1 a D τ = D := by
  unfold stop1
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have : τ * |D - a| ≤ τ * 1 := mul_le_mul_of_nonneg_left h h2.1
    linarith [h2.2]
  · have : |D - a| = 1 := le_antisymm h h3
    rw [this]
    ring
  · rfl

theorem stop1_mem (a D τ : ℝ) : stop1 a D τ ∈ Set.uIcc a D := by
  unfold stop1
  rw [Set.mem_uIcc]
  split_ifs with h1 h2 h3
  · rcases le_total a D with h | h
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨le_rfl, h⟩
  · have hτ : τ < 1 := lt_of_not_ge h1
    rcases le_total a D with h | h
    · left; constructor <;> nlinarith [h2.1]
    · right; constructor <;> nlinarith [h2.1]
  · have hp : 0 < |D - a| := by linarith
    rcases le_total a D with h | h
    · left
      have he : |D - a| = D - a := abs_of_nonneg (by linarith)
      rw [he] at h3 ⊢
      have : 1 / (D - a) * (D - a) = 1 := by field_simp
      constructor <;> nlinarith
    · right
      have he : |D - a| = a - D := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [he] at h3 ⊢
      have : 1 / (a - D) * (D - a) = -1 := by
        have hne : a - D ≠ 0 := by linarith
        rw [show D - a = -(a - D) by ring, mul_neg, one_div, inv_mul_cancel₀ hne]
      constructor <;> nlinarith
  · rcases le_total a D with h | h
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨le_rfl, h⟩

/-- A stopping point of a move of length at most `2` is within `1` of the target. -/
theorem stop1_close {a D : ℝ} (τ : ℝ) (h : |D - a| ≤ 2) : |stop1 a D τ - D| ≤ 1 := by
  unfold stop1
  split_ifs with h1 h2 h3
  · simp
  · have hτ : τ < 1 := lt_of_not_ge h1
    rw [show a + τ * (D - a) - D = -((1 - τ) * (D - a)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
    nlinarith [h2.1, h2.2, abs_nonneg (D - a)]
  · have hp : 0 < |D - a| := by linarith
    rw [show a + 1 / |D - a| * (D - a) - D = -((1 - 1 / |D - a|) * (D - a)) by ring, abs_neg,
      abs_mul]
    have h01 : 0 ≤ 1 - 1 / |D - a| := by
      rw [sub_nonneg, div_le_one hp]; exact h3
    rw [abs_of_nonneg h01, sub_mul, one_div, inv_mul_cancel₀ hp.ne']
    linarith
  · simp

/-! ## Orientation and distances -/

/-- The outward direction of robot `i`. -/
def ori (i : Fin 2) : ℝ := if i = 0 then -1 else 1

theorem ori_sq (i : Fin 2) : ori i * ori i = 1 := by
  rcases fin_two' i with rfl | rfl <;> simp [ori]

theorem abs_ori (i : Fin 2) : |ori i| = 1 := by
  rcases fin_two' i with rfl | rfl <;> simp [ori]

theorem ori_other (i : Fin 2) : ori (other i) = - ori i := by
  rcases fin_two' i with rfl | rfl <;> simp [ori, other]

/-- The distance `x₁ - x₀`. -/
def Dst (l : LS) : ℝ := l.pos 1 - l.pos 0

theorem Dst_eq (l : LS) (i : Fin 2) : Dst l = ori i * (l.pos i - l.pos (other i)) := by
  rcases fin_two' i with rfl | rfl <;> simp [Dst, ori, other] <;> ring

/-- The oriented distance of a snapshot. -/
def sds (cf : LCF) (i : Fin 2) : ℝ := ori i * ((cf i).1 - (cf (other i)).1)

theorem sds_cur (l : LS) (i : Fin 2) : sds (lcur l) i = Dst l := by
  rw [Dst_eq l i]; rfl

theorem ld_eq_abs (cf : LCF) (i : Fin 2) : ld cf i = |sds cf i| := by
  rw [ld, sds, abs_mul, abs_ori, one_mul, abs_sub_comm]

theorem ld_of_sds {cf : LCF} {i : Fin 2} (h : 0 ≤ sds cf i) : ld cf i = sds cf i := by
  rw [ld_eq_abs, abs_of_nonneg h]

theorem other_minus_own (cf : LCF) (i : Fin 2) :
    (cf (other i)).1 - (cf i).1 = - (ori i * sds cf i) := by
  have := ori_sq i
  simp only [sds]
  linear_combination ((cf i).1 - (cf (other i)).1) * this

/-! ## The outcome of a *Compute* -/

/-- The step of a robot that sees `Start` at the oriented distance `d > 0`. -/
noncomputable def sact (d : ℝ) : ℝ := if d ≤ 1 then 1 / 2 else if 2 < d then -(1 / 2) else 0

/-- The colour a robot that sees `Start` at the distance `d > 0` writes. -/
noncomputable def scol (d : ℝ) : Fin 3 := if d ≤ 1 then cS else if 2 < d then cS else cR

theorem sact_abs (d : ℝ) : |sact d| ≤ 1 / 2 := by
  unfold sact; split_ifs <;> norm_num

/-- **Seeing `Start`**: away or towards by `1/2`, or stay and turn `Ready` in the band. -/
theorem S_compute {cf : LCF} {i : Fin 2} (τ : ℝ) (hS : (cf (other i)).2 = cS)
    (hd : 0 < sds cf i) :
    lcol cf i = scol (sds cf i) ∧
    stop1 (cf i).1 (ldest cf i) τ = (cf i).1 + ori i * sact (sds cf i) ∧ ¬ lhalt cf i := by
  have hld := ld_of_sds hd.le
  have hom := other_minus_own cf i
  have hos := ori_sq i
  set d := sds cf i with hdd
  have hd0 : d ≠ 0 := hd.ne'
  have hdest : ldest cf i = (cf i).1 + ori i * sact d := by
    simp only [ldest, hld, hS, lam, cS, ite_true, hd0, ite_false, hom, sact]
    split_ifs <;> field_simp <;> ring_nf <;> nlinarith [hos]
  refine ⟨?_, ?_, ?_⟩
  · simp only [lcol, newCol, hld, hS, cS, ite_true, hd0, ite_false, scol]
  · rw [hdest]
    apply stop1_exact
    rw [show (cf i).1 + ori i * sact d - (cf i).1 = ori i * sact d by ring, abs_mul, abs_ori,
      one_mul]
    linarith [sact_abs d]
  · rintro ⟨hc, -⟩
    rw [hS] at hc
    exact absurd hc (by decide)

/-- **Seeing `Ready`**: turn `Come`, to the midpoint in the band, else stay (exactly). -/
theorem R_compute {cf : LCF} {i : Fin 2} (τ : ℝ) (hR : (cf (other i)).2 = cR) :
    lcol cf i = cC ∧
    stop1 (cf i).1 (ldest cf i) τ =
      (if 1 < ld cf i ∧ ld cf i ≤ 2 then ((cf i).1 + (cf (other i)).1) / 2 else (cf i).1) ∧
    ¬ lhalt cf i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lcol, newCol, hR, cR, cS]
  · have hdest : ldest cf i =
        (if 1 < ld cf i ∧ ld cf i ≤ 2 then ((cf i).1 + (cf (other i)).1) / 2 else (cf i).1) := by
      unfold ldest lam
      rw [hR, if_neg (show cR ≠ cS by decide), if_pos rfl]
      split_ifs <;> ring
    rw [hdest]
    apply stop1_exact
    split_ifs with h
    · rw [show ((cf i).1 + (cf (other i)).1) / 2 - (cf i).1 = ((cf (other i)).1 - (cf i).1) / 2 by
        ring, abs_div, abs_two]
      have : |(cf (other i)).1 - (cf i).1| = ld cf i := rfl
      rw [this]; linarith [h.2]
    · simp
  · rintro ⟨hc, -⟩
    rw [hR] at hc
    exact absurd hc (by decide)

/-- **Seeing `Come` at distance `0`**: terminate, staying, showing `Come`. -/
theorem C_compute_zero {cf : LCF} {i : Fin 2} (τ : ℝ) (hC : (cf (other i)).2 = cC)
    (h0 : (cf (other i)).1 = (cf i).1) :
    lcol cf i = cC ∧ stop1 (cf i).1 (ldest cf i) τ = (cf i).1 ∧ lhalt cf i := by
  have hld : ld cf i = 0 := by simp [ld, h0]
  refine ⟨?_, ?_, hC, hld⟩
  · simp [lcol, newCol, hC, hld, cC, cS, cR]
  · have : ldest cf i = (cf i).1 := by simp [ldest, h0]
    rw [this]; exact stop1_exact τ (by simp)

/-- **Seeing `Come` at a positive distance**: turn `Ready` and chase. -/
theorem C_compute_pos {cf : LCF} {i : Fin 2} (τ : ℝ) (hC : (cf (other i)).2 = cC)
    (h0 : (cf (other i)).1 ≠ (cf i).1) :
    lcol cf i = cR ∧ ldest cf i = (cf (other i)).1 ∧ ¬ lhalt cf i := by
  have hld : ld cf i ≠ 0 := by
    simp only [ld, ne_eq, abs_eq_zero, sub_eq_zero]; exact h0
  refine ⟨?_, ?_, ?_⟩
  · simp [lcol, newCol, hC, hld, cC, cS, cR]
  · simp [ldest, hC, hld, lam, cC, cS, cR]
  · rintro ⟨-, h⟩; exact hld h

end MobilityMatters.Survey.Gathering.FcomAlg5
