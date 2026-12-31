module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart

@[expose] public section

/-!
# The mover is off the line at the first effective Look

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_offline` | PROVED (off-line step) |

The nominal turn point `q` is at angle `π/3` from the mover's start `x`, so `q` is not on the line
through the centre with direction `v`; `pcPend r t i` is on `[x, q]` and differs from `x`, so it is
off the line too, and the current position, on `[x, pcPend r t i]` and different from `x`, is off
the line on the same side as `q`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If `x` lies on the line through the centre `c` with direction `v` (`cross v (x - c) = 0`), `d` does not (`cross v (d - c) ≠ 0`), and `y` is a point of the segment `[x, d]` other than `x`, then `y` is not on that line either: `cross v (y - c) ≠ 0`. The cross product is affine along the segment, so it is `b * cross v (d - c)` with `b ≠ 0`. -/
private theorem halfShort_cross_ne_of_segment {v c x d y : P}
    (hx : cross v (x - c) = 0) (hd : cross v (d - c) ≠ 0)
    (hy : y ∈ segment ℝ x d) (hne : y ≠ x) : cross v (y - c) ≠ 0 := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hy
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 1 := by simpa only [hb, add_zero] using hab
    exact hne (by simp [ha, hb])
  have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
  have hoffset : a • x + b • d - c = a • (x - c) + b • (d - c) := by
    conv_lhs => rw [← hc]
    rw [smul_sub, smul_sub]
    abel
  have hcross : cross v (a • (x - c) + b • (d - c)) =
      a * cross v (x - c) + b * cross v (d - c) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hoffset, hcross, hx, mul_zero, zero_add]
  exact mul_ne_zero hb hd

/-- Off-line step of Flocchini2017Uniform, Lemma 5.3.6: if the mover `i` is in a half-short turn at time `t` (`HalfShortTurn r t v 2 i q`), and its position at a later time `t2` lies on the segment from its start `r.posAt t i` to its pending target `pcPend r t i` and differs from the start, then that position is off the line through the centre of `cfgAt r t` with direction `v`: `cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0`. The start is on the line, the nominal turn point `q` is at angle `π/3` from it and so is off the line, and the cross product stays nonzero along each of the two segments. -/
theorem halfShort_handoff_offline {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hseg : r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hne : r.posAt t2 i ≠ r.posAt t i) :
    cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0 := by
  let S := cfgAt r t
  let x := r.posAt t i
  have hxmem : x ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨a, hx⟩ := hturn.line.on_line x hxmem
  have hxne : x ≠ center S := by
    intro he
    apply hturn.line.not_central
    show center S ∈ S
    simpa only [he] using hxmem
  have hxv : x - center S = a • v := by rw [hx, add_sub_cancel_left]
  have hxline : cross v (x - center S) = 0 := by
    rw [hxv, rif_cross_smul]
    unfold cross
    ring
  have hqline : cross v (q - center S) ≠ 0 := by
    intro hcross
    obtain ⟨b, hq⟩ : ∃ b : ℝ, q = center S + b • v :=
      ⟨_, hs_on_line _ _ _ hturn.line.unit_axis hcross⟩
    have ha : a ≠ 0 := by
      intro he
      exact hxne (by simpa only [he, zero_smul, add_zero] using hx)
    have hr : 0 < radius S := hturn.line.radius_pos
    have hb : b ≠ 0 := by
      intro he
      have heq : q = center S := by simpa only [he, zero_smul, add_zero] using hq
      have hdist : dist q (center S) = radius S / 3 := hturn.nominal.1
      rw [heq, dist_self] at hdist
      linarith
    have hparallel : q - center S = (b / a) • (x - center S) := by
      rw [hxv, hq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ha]
    have htheta : theta S x q = Real.pi / 3 := hturn.nominal.2
    simp only [theta, EuclideanGeometry.angle, vsub_eq_sub] at htheta
    rw [hparallel] at htheta
    rcases lt_or_gt_of_ne (div_ne_zero hb ha) with hneg | hpos
    · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
        InnerProductGeometry.angle_self_neg_of_nonzero (sub_ne_zero.mpr hxne)] at htheta
      linarith [Real.pi_pos]
    · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hpos,
        InnerProductGeometry.angle_self (sub_ne_zero.mpr hxne)] at htheta
      linarith [Real.pi_pos]
  have hpend := halfShort_cross_ne_of_segment hxline hqline hturn.pending hturn.pending_ne
  exact halfShort_cross_ne_of_segment hxline hpend hseg hne

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
