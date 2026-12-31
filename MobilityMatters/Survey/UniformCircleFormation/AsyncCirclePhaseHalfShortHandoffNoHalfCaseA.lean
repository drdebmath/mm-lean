module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart

@[expose] public section

/-!
# Half-disk case A is not available at the first effective Look

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_not_halfcaseA` | PROVED |

A principal direction `w` with `HalfCaseA` puts every robot on the line through the centre with
direction `w`.  That line contains the two anchors `c ± R v` and the off-line mover, hence both `v`
and the mover's offset are orthogonal to `w`; in the plane this forces `cross v (y - c) = 0`,
contradicting that the mover is off the line.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem halfShort_handoff_not_halfcaseA {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hseg : r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hne : r.posAt t2 i ≠ r.posAt t i)
    (hcfg : cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i)))
    (hcenter : center (cfgAt r t2) = center (cfgAt r t))
    (hradius : radius (cfgAt r t2) = radius (cfgAt r t))
    (hoff : cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0) :
    ¬ ∃ w, IsPrincipalDir (cfgAt r t2) w ∧ HalfCaseA (cfgAt r t2) w := by
  rintro ⟨w, hw, hA⟩
  have L := hturn.line
  have hρ := L.radius_pos
  have hxmem : r.posAt t i ∈ cfgAt r t := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hxin : dist (r.posAt t i) (center (cfgAt r t)) ≤ radius (cfgAt r t) / 3 := hturn.inside
  have hanchor : center (cfgAt r t) + radius (cfgAt r t) • v ∈ cfgAt r t2 := by
    rw [hcfg]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, L.right_mem⟩)
    intro h
    have hd := hs_dist_line (center (cfgAt r t)) v (radius (cfgAt r t)) L.unit_axis
    rw [h, abs_of_pos hρ] at hd
    linarith
  have hyin : r.posAt t2 i ∈ cfgAt r t2 := by
    rw [hcfg]
    exact Finset.mem_insert_self _ _
  have h1 := hA.1 _ hanchor
  rw [hcenter, add_sub_cancel_left] at h1
  have hsm : cross w (radius (cfgAt r t) • v) = radius (cfgAt r t) * cross w v := by
    simp only [cross, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsm] at h1
  have hwv : cross w v = 0 := (mul_eq_zero.1 h1).resolve_left hρ.ne'
  have hwb := hA.1 _ hyin
  rw [hcenter] at hwb
  apply hoff
  generalize r.posAt t2 i - center (cfgAt r t) = b at hwb ⊢
  have hw0 : w.ofLp 0 ≠ 0 ∨ w.ofLp 1 ≠ 0 := by
    by_contra hcon
    obtain ⟨hc0, hc1⟩ := not_or.1 hcon
    apply hw.1
    ext k
    fin_cases k
    · exact not_not.1 hc0
    · exact not_not.1 hc1
  simp only [cross] at hwv hwb ⊢
  rcases hw0 with h0 | h0
  · have : w.ofLp 0 * (v.ofLp 0 * b.ofLp 1 - v.ofLp 1 * b.ofLp 0) = 0 := by
      linear_combination v.ofLp 0 * hwb - b.ofLp 0 * hwv
    exact (mul_eq_zero.1 this).resolve_left h0
  · have : w.ofLp 1 * (v.ofLp 0 * b.ofLp 1 - v.ofLp 1 * b.ofLp 0) = 0 := by
      linear_combination v.ofLp 1 * hwb - b.ofLp 1 * hwv
    exact (mul_eq_zero.1 this).resolve_left h0

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
