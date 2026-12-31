module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrfcCrossZero

@[expose] public section

/-!
# The set at the first effective Look is a non-Central half-disk

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_halfdisk` | PROVED |

The centre is not in the set: it was not at time `t` and the mover is off the line.  The line's
direction `v`, or its opposite, is a principal direction, because every robot except the mover has
`cross v (z - c) = 0` and the mover has `cross v (y - c) ≠ 0`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cross product of `v` with any multiple `a • v` of itself is `0`.  In
`halfShort_handoff_halfdisk` it shows that every robot other than the mover, which lies at
`center + a • v` on the principal line, has `cross v (z - center) = 0`. -/
theorem hshd_cross_self_smul (v : P) (a : ℝ) : cross v (a • v) = 0 := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The cross product of `v` with the zero vector is `0`.  In `halfShort_handoff_halfdisk` it
rules out the mover sitting at the centre: there `cross v (y - center) = cross v 0 = 0`,
contradicting the hypothesis that the mover is off the line. -/
theorem hshd_cross_zero (v : P) : cross v 0 = 0 := ucf_cross_zero_right v

/-- Flocchini2017Uniform, Lemma 5.3.6 (handoff step).  Let `hturn` be a Half-disk turn at `t`
with `k = 2`, and let the set at `t2` be the set at `t` with only robot `i` moved, with the same
centre of `SED`, and with the mover strictly off the line (`hoff`).  Then the set at `t2` is not
Central (the centre is neither the mover nor a robot of the line, `HalfShortLine.not_central`) and
is a Half-disk, with principal direction `-(cross v (y - c)) • v` where `y` is the mover's position
and `c` the centre: the other robots give cross product `0`, the mover gives `-(cross v (y - c))^2 ≤ 0`.
The hypothesis `hradius` is not used by the proof. -/
theorem halfShort_handoff_halfdisk {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hcfg : cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i)))
    (hcenter : center (cfgAt r t2) = center (cfgAt r t))
    (hradius : radius (cfgAt r t2) = radius (cfgAt r t))
    (hoff : cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0) :
    ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) := by
  have _ := hradius
  have L := hturn.line
  have hv : v ≠ 0 := by
    intro h
    have := L.unit_axis
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hS : ∀ z ∈ (cfgAt r t).erase (r.posAt t i), cross v (z - center (cfgAt r t)) = 0 := by
    intro z hz
    obtain ⟨a, ha⟩ := L.on_line z (Finset.mem_of_mem_erase hz)
    rw [ha, add_sub_cancel_left, hshd_cross_self_smul]
  refine ⟨?_, ?_⟩
  · unfold IsCentral
    rw [hcenter]
    rw [hcfg]
    rw [Finset.mem_insert]
    rintro (h | h)
    · apply hoff
      rw [← h, sub_self, hshd_cross_zero]
    · exact L.not_central (Finset.mem_of_mem_erase h)
  · refine ⟨(-(cross v (r.posAt t2 i - center (cfgAt r t)))) • v, ?_, ?_⟩
    · exact smul_ne_zero (neg_ne_zero.mpr hoff) hv
    · intro z hz
      rw [hcenter, hs_cross_smul_left]
      rw [hcfg, Finset.mem_insert] at hz
      rcases hz with h | h
      · rw [h]
        nlinarith [sq_nonneg (cross v (r.posAt t2 i - center (cfgAt r t)))]
      · rw [hS z h, mul_zero]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
