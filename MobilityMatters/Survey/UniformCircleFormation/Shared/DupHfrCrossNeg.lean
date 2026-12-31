module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHocCwPi
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.HxeArgPos

@[expose] public section

/-!
# Shared helpers: clockwise-angle facts for the ASYNC Half-disk files

Shared lemmas of `AsyncCirclePhaseHalfFill` and `AsyncCirclePhaseHalfTurnStart`: the sign of the cross
product fixes the clockwise angle (`dup_cross_neg`, `dup_cross_pos`), and a leg inside its sector
avoids the centre and the rays of the other robots (`dup_clean`, with its chain of helpers).
`hfr_cross_neg`, `hts_cross_neg` etc. are thin applications of them. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform Lemma 5.3.6 p. 62, helper | `dup_cross_neg`, `dup_cross_pos` | PROVED (helper) |
| Flocchini2017Uniform Lemma 5.3.6 p. 62, helper | `dup_clean` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The dot product of a vector `v : P` with itself is the square of its norm: `dot v v = ‖v‖ ^ 2`. -/
theorem dup_dot_self (v : P) : dot v v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [dot, Fin.sum_univ_two, sq]

/-- The clockwise angle `cw c x y` lies in the half-open interval `[0, 2π)`. -/
theorem dup_cw_mem (c x y : P) : cw c x y ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
  toIcoMod_mem_Ico _ _ _

/-- Opposite directions are at clockwise angle `π`. -/
theorem dup_cw_pi {c x y : P} (h0 : cross (x - c) (y - c) = 0) (hd : dot (x - c) (y - c) < 0) :
    cw c x y = Real.pi :=
  ucf_cw_pi h0 hd

/-- `cross` and `dot` give the clockwise angle. -/
theorem dup_trig (c a b : P) : ∃ K : ℝ, 0 ≤ K ∧
    cross (a - c) (b - c) = -K * Real.sin (cw c a b) ∧
    dot (a - c) (b - c) = K * Real.cos (cw c a b) := by
  obtain ⟨A, B, hA, hB, h1, h2⟩ := cw_cross_dot_trig c a b
  exact ⟨A * B, mul_nonneg hA hB, h1, h2⟩

/-- If `cross (a - c) (b - c) < 0`, then the clockwise angle `cw c a b` from `a` to `b` about `c` lies strictly between `0` and `π`. -/
theorem dup_cross_neg {c a b : P} (h : cross (a - c) (b - c) < 0) :
    0 < cw c a b ∧ cw c a b < Real.pi := by
  obtain ⟨K, hK, h1, -⟩ := dup_trig c a b
  obtain ⟨m0, m1⟩ := ucf_cw_mem c a b
  have hs : 0 < Real.sin (cw c a b) := by
    by_contra hs
    push Not at hs
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hK hs]
  refine ⟨lt_of_le_of_ne m0 ?_, ?_⟩
  · intro h0
    rw [← h0, Real.sin_zero] at hs
    exact lt_irrefl _ hs
  · by_contra hge
    push Not at hge
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw c a b - Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- If `0 < cross (a - c) (b - c)`, then the clockwise angle `cw c a b` from `a` to `b` about `c` exceeds `π`. -/
theorem dup_cross_pos {c a b : P} (h : 0 < cross (a - c) (b - c)) : Real.pi < cw c a b := by
  obtain ⟨K, hK, h1, -⟩ := dup_trig c a b
  obtain ⟨m0, m1⟩ := ucf_cw_mem c a b
  have hs : Real.sin (cw c a b) < 0 := by
    by_contra hs
    push Not at hs
    nlinarith [mul_nonneg hK hs]
  by_contra hle
  push Not at hle
  have := Real.sin_nonneg_of_nonneg_of_le_pi m0 hle
  linarith

/-- The Lagrange identity for the dot and cross products: `dot X Q ^ 2 + cross X Q ^ 2 = (‖X‖ * ‖Q‖) ^ 2`. -/
theorem dup_dc_sq (X Q : P) : dot X Q ^ 2 + cross X Q ^ 2 = (‖X‖ * ‖Q‖) ^ 2 := by
  rw [mul_pow, ← dup_dot_self X, ← dup_dot_self Q]
  unfold dot cross
  ring

/-- A vector `Q` with `cross X Q = 0` is parallel to the nonzero vector `X`: it is the scalar multiple `(dot X Q / dot X X) • X`, with the orthogonal-projection coefficient. -/
theorem dup_par {X Q : P} (hX : X ≠ 0) (h : cross X Q = 0) :
    Q = (dot X Q / dot X X) • X := by
  have hXX : 0 < dot X X := by
    rw [dup_dot_self]
    exact pow_pos (norm_pos_iff.2 hX) 2
  have hne : dot X X ≠ 0 := hXX.ne'
  unfold cross at h
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    unfold dot
    simp only [Fin.zero_eta, Fin.isValue]
    linear_combination (-(X.ofLp 1)) * h
  · simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    unfold dot
    simp only [Fin.mk_one, Fin.isValue]
    linear_combination (X.ofLp 0) * h

/-- The clockwise angle from a point `x` to itself about `c` is `0`: `cw c x x = 0`. -/
theorem dup_cw_self (c x : P) : cw c x x = 0 := by
  unfold cw
  rw [sub_self]
  exact ucf_tm_zero

/-- Along a chord turning clockwise by less than `π`, the clockwise angle from the start grows to
the end and the chord avoids the centre. -/
theorem dup_cw_seg {c x q y : P} (hx : x ≠ c) (hq : q ≠ c) (hlt : cw c x q < Real.pi)
    (hy : y ∈ segment ℝ x q) : y ≠ c ∧ cw c x y ≤ cw c x q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have hY : a • x + b • q - c = a • (x - c) + b • (q - c) := by
    have : a • (x - c) + b • (q - c) = a • x + b • q - (a + b) • c := by
      simp only [smul_sub, add_smul]
      abel
    rw [this, hab, one_smul]
  have hXY : cross (x - c) (a • x + b • q - c) = b * cross (x - c) (q - c) := by
    rw [hY]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hYQ : cross (a • x + b • q - c) (q - c) = a * cross (x - c) (q - c) := by
    rw [hY]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hX : x - c ≠ 0 := sub_ne_zero.2 hx
  have hQ : q - c ≠ 0 := sub_ne_zero.2 hq
  obtain ⟨m0, m1⟩ := ucf_cw_mem c x q
  rcases lt_trichotomy (cross (x - c) (q - c)) 0 with hneg | hzero | hpos
  · have hyc : a • x + b • q ≠ c := by
      intro hyc
      have h0 : a • (x - c) + b • (q - c) = 0 := by rw [← hY, hyc, sub_self]
      have hb0 : b = 0 := by
        have h1 : cross (x - c) (a • x + b • q - c) = 0 := by
          rw [hY, h0]; simp [cross]
        rw [hXY] at h1
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h hneg.ne
      have ha1 : a = 1 := by linarith
      rw [hb0, ha1, one_smul, zero_smul, add_zero] at h0
      exact hX h0
    refine ⟨hyc, ?_⟩
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      subst hb0 ha1
      rw [one_smul, zero_smul, add_zero, dup_cw_self]
      exact m0
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1
      rw [one_smul, zero_smul, zero_add]
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h1 := (dup_cross_neg (c := c) (a := x) (b := a • x + b • q)
      (by rw [hXY]; exact mul_neg_of_pos_of_neg hbpos hneg)).2
    have h2 := (dup_cross_neg (c := c) (a := a • x + b • q) (b := q)
      (by rw [hYQ]; exact mul_neg_of_pos_of_neg hapos hneg)).2
    have htr := ucf_cw_trans c x (a • x + b • q) q
    by_contra hgt
    push Not at hgt
    obtain ⟨n0, n1⟩ := ucf_cw_mem c x (a • x + b • q)
    rw [ucf_tm_neg (by linarith) (by linarith)] at htr
    linarith
  · obtain ⟨K, hK, h1, h2⟩ := dup_trig c x q
    have hsq := dup_dc_sq (x - c) (q - c)
    rw [h1, h2] at hsq
    have hK2 : K ^ 2 = (‖x - c‖ * ‖q - c‖) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (cw c x q)
      nlinarith
    have hKpos : 0 < K := by
      have : 0 < (‖x - c‖ * ‖q - c‖) ^ 2 :=
        pow_pos (mul_pos (norm_pos_iff.2 hX) (norm_pos_iff.2 hQ)) 2
      rw [← hK2] at this
      rcases hK.lt_or_eq with h | h
      · exact h
      · rw [← h] at this; norm_num at this
    have hsin : Real.sin (cw c x q) = 0 := by
      rw [hzero] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · linarith
      · exact h
    have hθ : cw c x q = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).1 hsin
    have hdot : 0 < dot (x - c) (q - c) := by
      rw [h2, hθ, Real.cos_zero, mul_one]; exact hKpos
    have hXX : 0 < dot (x - c) (x - c) := by
      rw [dup_dot_self]; exact pow_pos (norm_pos_iff.2 hX) 2
    set lam := dot (x - c) (q - c) / dot (x - c) (x - c) with hlam
    have hlpos : 0 < lam := div_pos hdot hXX
    have hQe := dup_par hX hzero
    have hcoef : 0 < a + b * lam := by
      rcases ha.lt_or_eq with h | h
      · nlinarith
      · have : b = 1 := by linarith
        rw [this]; linarith
    have hYe : a • x + b • q - c = (a + b * lam) • (x - c) := by
      rw [hY, hQe, smul_smul, ← add_smul]
    refine ⟨?_, ?_⟩
    · intro hyc
      rw [hyc, sub_self] at hYe
      exact hX (smul_eq_zero.1 hYe.symm |>.resolve_left hcoef.ne')
    · have harg := ucf_arg_pos hcoef hYe
      have : cw c x (a • x + b • q) = 0 := by
        unfold cw
        rw [harg, sub_self]
        exact ucf_tm_zero
      rw [this]
      exact m0
  · exact absurd (dup_cross_pos hpos) (not_lt.2 hlt.le)

/-- Two points `a` and `z`, both distinct from `c`, on the same ray from `c` (that is, `SameRay ℝ (a - c) (z - c)`) have the same argument from `c`: `argAt c a = argAt c z`. -/
theorem dup_arg_eq {c a z : P} (h : SameRay ℝ (a - c) (z - c)) (ha : a ≠ c) (hz : z ≠ c) :
    argAt c a = argAt c z := by
  obtain ⟨r1, r2, h1, h2, heq⟩ := h.exists_pos (sub_ne_zero.2 ha) (sub_ne_zero.2 hz)
  have : a - c = (r2 / r1) • (z - c) := by
    rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  exact ucf_arg_pos (div_pos h2 h1) this

/-- From any point, one of two antipodal directions is clockwise within `π`. -/
theorem dup_half_pi {c e e' : P} (x : P) (hee : e' - c = -(e - c)) (hec : e ≠ c) :
    cw c x e < Real.pi ∨ cw c x e' < Real.pi := by
  have hE : e - c ≠ 0 := sub_ne_zero.2 hec
  have hpi : cw c e e' = Real.pi := by
    apply dup_cw_pi
    · rw [hee]; simp [cross]; ring
    · rw [hee]
      have : dot (e - c) (-(e - c)) = -dot (e - c) (e - c) := by simp [dot]; ring
      rw [this, dup_dot_self]
      have := pow_pos (norm_pos_iff.2 hE) 2
      linarith
  have htr := ucf_cw_trans c x e e'
  rw [hpi] at htr
  obtain ⟨a0, a1⟩ := ucf_cw_mem c x e
  obtain ⟨b0, b1⟩ := ucf_cw_mem c x e'
  rcases le_or_gt 0 (cw c x e' - cw c x e) with h | h
  · rw [ucf_tm_nonneg h (by linarith)] at htr
    left; linarith
  · rw [ucf_tm_neg (by linarith) h] at htr
    right; linarith [Real.pi_pos]

/-- A leg inside its sector (`SameSector` with two antipodal robots `e`, `e'` among the others)
avoids the centre and the rays of all other robots. -/
theorem dup_clean {c x q e e' : P} {E : Finset P} (hx : x ≠ c) (hq : q ≠ c)
    (hE : ∀ z ∈ E, z ≠ c) (he : e ∈ E) (he' : e' ∈ E) (hee : e' - c = -(e - c)) (hec : e ≠ c)
    (hS : SameSector c E x q) :
    ∀ a ∈ segment ℝ x q, a ≠ c ∧ ∀ z ∈ E, ¬ SameRay ℝ (a - c) (z - c) := by
  rcases hS with h | h
  · have hlt : cw c x q < Real.pi := by
      rcases dup_half_pi x hee hec with h1 | h1
      · exact (h e he).trans h1
      · exact (h e' he').trans h1
    intro a ha
    obtain ⟨hac, hle⟩ := dup_cw_seg hx hq hlt ha
    refine ⟨hac, fun z hz hsr => ?_⟩
    have harg := dup_arg_eq hsr hac (hE z hz)
    have : cw c x z = cw c x a := by unfold cw; rw [harg]
    linarith [h z hz]
  · have hlt : cw c q x < Real.pi := by
      rcases dup_half_pi q hee hec with h1 | h1
      · exact (h e he).trans h1
      · exact (h e' he').trans h1
    intro a ha
    rw [segment_symm] at ha
    obtain ⟨hac, hle⟩ := dup_cw_seg hq hx hlt ha
    refine ⟨hac, fun z hz hsr => ?_⟩
    have harg := dup_arg_eq hsr hac (hE z hz)
    have : cw c q z = cw c q a := by unfold cw; rw [harg]
    linarith [h z hz]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
