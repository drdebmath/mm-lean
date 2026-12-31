module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Double-biangular sets are invariant under the rotation by `8π/n`

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (period 4) as used in Lemma 5.2.20 pp. 46-47.
Subtask of #1803.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 period 4 (`4 ∣ n`; the rotation by `8π/n` about the centre keeps the still class on SEC) | `dbc_rot_still` | PROVED |

Proof notes. `ucfClass S = 2` gives period 4, so `4 ∣ n` and every clockwise angle sequence is
fixed by the shift by 4 (`p4s_per`). For `x ∉ M`, let `y` be the `(n - 4)`-th point clockwise
from `x`; then `x` is the fourth point clockwise from `y`, the clockwise angle from `y` to `x` is
`2π/(n/4) = 8π/n` (`p4s_gap`), and `y` has the angle sequence of `x` (shift by `n - 4 ≡ 0 mod 4`),
hence the same `μ`, so `y ∉ M`. Both lie on `SEC` (`hF`), so `y - c` is `x - c` turned
counterclockwise by `8π/n`. Helpers come from AsyncPreRegularCoverPeriodicFourSED.lean (`p4s_*`).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A Double-biangular set has `4 ∣ n`, and the counterclockwise rotation by `8π/n` about its
centre maps the complement `S \ M` of an analogy class `M` into itself. -/
theorem dbc_rot_still {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hMS : M ⊆ S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hF : ∀ x ∈ S, x ∉ M → OnSEC S x) :
    4 ∣ S.card ∧ ∀ x ∈ S, x ∉ M → ∃ y ∈ S, y ∉ M ∧
      y.ofLp 0 - (center S).ofLp 0 =
        Real.cos (8 * Real.pi / S.card) * (x.ofLp 0 - (center S).ofLp 0) -
          Real.sin (8 * Real.pi / S.card) * (x.ofLp 1 - (center S).ofLp 1) ∧
      y.ofLp 1 - (center S).ofLp 1 =
        Real.sin (8 * Real.pi / S.card) * (x.ofLp 0 - (center S).ofLp 0) +
          Real.cos (8 * Real.pi / S.card) * (x.ofLp 1 - (center S).ofLp 1) := by
  have hp : period S = 4 := by
    unfold ucfClass at h2
    split_ifs at h2 with h0 h1 hD <;> first | exact hD.2.1 | omega
  obtain ⟨hmod, hrot4⟩ := p4s_per h5 hC hp
  have h4 : 4 ∣ S.card := Nat.dvd_of_mod_eq_zero hmod
  refine ⟨h4, fun x hx hxM => ?_⟩
  obtain ⟨m, hm⟩ := h4
  obtain ⟨y, hydef⟩ : ∃ y, y = cwSeq S x (S.card - 4) := ⟨_, rfl⟩
  have hyS : y ∈ S := hydef ▸ fc_seq_mem hx _
  have hy4 : cwSeq S y 4 = x := by
    rw [hydef, p4s_seq_add, show 4 + (S.card - 4) = S.card * 1 by omega, p4s_seq_mul hC hx]
  have hay : alphaSeq S y = alphaSeq S x := by
    rw [hydef, p4s_alpha_rot hC hx, p4s_rot_mod (hrot4 x hx),
      show (S.card - 4) % 4 = 0 by omega, List.rotate_zero]
  have hyM : y ∉ M := by
    obtain ⟨z, -, rfl⟩ := hMc
    intro hyM'
    apply hxM
    unfold analogyClass at hyM' ⊢
    rw [Finset.mem_filter] at hyM' ⊢
    have hmu : mu S y = mu S x := by unfold mu betaSeq; rw [hay]
    exact ⟨hx, hmu ▸ hyM'.2⟩
  refine ⟨y, hyS, hyM, ?_⟩
  have hgap := p4s_gap h5 hC hm hyS (hrot4 y hyS) 1 (by omega)
  rw [mul_one, hy4, Nat.cast_one, one_mul] at hgap
  have hθ : 2 * Real.pi / m = 8 * Real.pi / S.card := by
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 0 < m := by omega
      exact_mod_cast this.ne'
    rw [hm]; push_cast; field_simp; ring
  have e := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0
    (argAt (center S) y - argAt (center S) x)
  rw [zsmul_eq_mul] at e
  unfold cw at hgap
  rw [← e, hθ] at hgap
  have hargs : argAt (center S) y = argAt (center S) x + 8 * Real.pi / S.card +
      ((toIcoDiv Real.two_pi_pos 0 (argAt (center S) y - argAt (center S) x) : ℤ) : ℝ) *
        (2 * Real.pi) := by linarith
  unfold argAt at hargs
  have hxR : ‖(⟨(x - center S).ofLp 0, (x - center S).ofLp 1⟩ : ℂ)‖ = radius S := by
    rw [p4s_cnorm, ← dist_eq_norm]; exact hF x hx hxM
  have hyR : ‖(⟨(y - center S).ofLp 0, (y - center S).ofLp 1⟩ : ℂ)‖ = radius S := by
    rw [p4s_cnorm, ← dist_eq_norm]; exact hF y hyS hyM
  have hx0 := Complex.norm_mul_cos_arg (⟨(x - center S).ofLp 0, (x - center S).ofLp 1⟩ : ℂ)
  have hx1 := Complex.norm_mul_sin_arg (⟨(x - center S).ofLp 0, (x - center S).ofLp 1⟩ : ℂ)
  have hy0 := Complex.norm_mul_cos_arg (⟨(y - center S).ofLp 0, (y - center S).ofLp 1⟩ : ℂ)
  have hy1 := Complex.norm_mul_sin_arg (⟨(y - center S).ofLp 0, (y - center S).ofLp 1⟩ : ℂ)
  rw [hxR] at hx0 hx1
  rw [hyR, hargs, Real.cos_add_int_mul_two_pi, Real.cos_add] at hy0
  rw [hyR, hargs, Real.sin_add_int_mul_two_pi, Real.sin_add] at hy1
  simp only [PiLp.sub_apply] at hx0 hx1 hy0 hy1
  constructor
  · linear_combination -hy0 + Real.cos (8 * Real.pi / S.card) * hx0 -
      Real.sin (8 * Real.pi / S.card) * hx1
  · linear_combination -hy1 + Real.sin (8 * Real.pi / S.card) * hx0 +
      Real.cos (8 * Real.pi / S.card) * hx1

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
