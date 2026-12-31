module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect

@[expose] public section

/-!
# Shared helper: clockwise angles of a mirror-symmetric set on a circle

Source: cleanup task #4975. The private lemma `lac_circle_angles` was proved identically in eight
files of `Survey/UniformCircleFormation` (with the conclusion packaged in each file's private
structure `LacAngles`); its proof is stated here once, with the three fields of `LacAngles` spelled
out as a conjunction. Each file keeps `lac_circle_angles` as a one-line specialization.

For points `A` on the circle of radius `r` about `c`, closed under the reflection in the line through
`c` with direction angle `a` and avoiding that line, the clockwise angle `q` measured from the polar
point of angle `a` is injective on `A`, lies in `(0, 2π)` away from `π`, and the reflection sends
`q` to `2π - q`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_circle_angles` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- Two points at the same distance from `c` with the same clockwise angle from `p` are equal. -/
private theorem ulca_eq_of_cw {c p q q' : P} (hd : ‖q - c‖ = ‖q' - c‖) (h : cw c p q = cw c p q') :
    q = q' := by
  have h0 : cw c q q' = 0 := by rw [ucf_cw_trans c p q q', h, sub_self, ucf_tm_zero]
  have ha := ucf_cw_eq_zero h0
  have hn : ‖(⟨(q - c).ofLp 0, (q - c).ofLp 1⟩ : ℂ)‖ =
      ‖(⟨(q' - c).ofLp 0, (q' - c).ofLp 1⟩ : ℂ)‖ := by
    rw [ucf_cplx_norm, ucf_cplx_norm, hd]
  have hz := Complex.ext_norm_arg hn ha
  have : q - c = q' - c := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
  exact sub_left_injective this

/-- A point on the circle is the polar point at its clockwise angle below `a`. -/
private theorem ulca_polar_of_cw {c x : P} {r : ℝ} (hr : 0 < r) (hx : ‖x - c‖ = r) (a : ℝ) :
    x = lacPolar c r (a - cw c (lacPolar c r a) x) := by
  symm
  apply ulca_eq_of_cw (c := c) (p := lacPolar c r a)
  · rw [lac_polar_norm c hr.le, hx]
  · rw [lac_polar_cw c hr, sub_sub_cancel]
    exact ucf_tm_nonneg (ucf_cw_mem _ _ _).1 (ucf_cw_mem _ _ _).2

/-- Clockwise angles of a reflection-closed set on a circle, off the mirror line: they are
injective, lie in `(0, 2π)` and differ from `π`, and the reflection sends `q` to `2π - q`. -/
theorem ucf_lac_circle_angles {A : Finset P} {c : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (a : ℝ)
    (hnorm : ∀ x ∈ A, ‖x - c‖ = r) (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    Set.InjOn (cw c (lacPolar c r a)) (A : Set P) ∧
      (∀ x ∈ A, 0 < cw c (lacPolar c r a) x ∧ cw c (lacPolar c r a) x < 2 * Real.pi ∧
        cw c (lacPolar c r a) x ≠ Real.pi) ∧
      ∀ x ∈ A, reflect c (lacPolar 0 s a) x ∈ A ∧
        cw c (lacPolar c r a) (reflect c (lacPolar 0 s a) x) =
          2 * Real.pi - cw c (lacPolar c r a) x := by
  have hcross : ∀ q : ℝ, cross (lacPolar 0 s a) (lacPolar c r (a - q) - c) =
      -(s * r) * Real.sin q := by
    intro q
    simp [lacPolar, cross, Real.cos_sub, Real.sin_sub]
    linear_combination (-(s * r) * Real.sin q) * Real.sin_sq_add_cos_sq a
  have hon : ∀ x ∈ A, ∀ q, cw c (lacPolar c r a) x = q → Real.sin q = 0 →
      OnLine c (lacPolar 0 s a) x := by
    intro x hx q hq hsin
    have hx' := ulca_polar_of_cw hr (hnorm x hx) a
    rw [hq] at hx'
    change cross (lacPolar 0 s a) (x - c) = 0
    rw [hx', hcross, hsin, mul_zero]
  have hb : ∀ x ∈ A, 0 < cw c (lacPolar c r a) x ∧ cw c (lacPolar c r a) x < 2 * Real.pi ∧
      cw c (lacPolar c r a) x ≠ Real.pi := by
    intro x hx
    have hmem := ucf_cw_mem c (lacPolar c r a) x
    have hn0 : cw c (lacPolar c r a) x ≠ 0 := fun h => hoff x hx (hon x hx 0 h Real.sin_zero)
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hn0), hmem.2,
      fun h => hoff x hx (hon x hx Real.pi h Real.sin_pi)⟩
  refine ⟨fun x hx y hy h => ulca_eq_of_cw ((hnorm x hx).trans (hnorm y hy).symm) h, hb, ?_⟩
  intro x hx
  have hf := Finset.mem_image_of_mem (reflect c (lacPolar 0 s a)) hx
  rw [himage] at hf
  refine ⟨hf, ?_⟩
  obtain ⟨hq0, hq2, -⟩ := hb x hx
  set q := cw c (lacPolar c r a) x with hqdef
  have he : reflect c (lacPolar 0 s a) x = lacPolar c r (a + q) :=
    (congrArg (reflect c (lacPolar 0 s a)) (ulca_polar_of_cw hr (hnorm x hx) a)).trans
      (ucf_lac_polar_reflect c hs r a q)
  rw [he, lac_polar_cw c hr,
    show a - (a + q) = (2 * Real.pi - q) + (-1 : ℤ) • (2 * Real.pi) by
      rw [zsmul_eq_mul]
      push_cast
      ring,
    toIcoMod_add_zsmul]
  exact ucf_tm_nonneg (by linarith) (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
