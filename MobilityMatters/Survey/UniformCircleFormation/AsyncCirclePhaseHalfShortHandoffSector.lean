module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialExitSector

@[expose] public section

/-!
# The mover and the nominal turn point are in one open main sector

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_sameSector` | PROVED |

Every robot other than the mover is on the line through the centre, and the segment from the mover
to `q` stays strictly off that line, so it meets no ray of another robot and contains no point at
the centre: `coRadialExit_sameSector_of_segment` gives the claim.

Proof. The disk does not move (`hss_center`: the antipodal anchors `c ± R v` stay, every point is in
the closed disk, `halfShort_disk_of_diameter`), so the centre is that of time `t`. The cross product
with `v` of `y - c` is a positive multiple of that of `q - c` (`hss_segment`), hence every point of
`[y, q]` is off the line, differs from `c` and is on no ray of a robot of the line.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cross product with `v` is affine along a segment. -/
theorem hss_cross_seg {v c x d y : P} (hy : y ∈ segment ℝ x d) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      cross v (y - c) = (1 - b) * cross v (x - c) + b * cross v (d - c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  refine ⟨b, hb, by linarith, ?_⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point of the line configuration is on the line through the centre. -/
theorem hss_cross_line {S : Finset P} {v z : P} {k : ℕ} (hline : HalfShortLine S v k)
    (hz : z ∈ S) : cross v (z - center S) = 0 := by
  obtain ⟨a, ha⟩ := hline.on_line z hz
  have h : z - center S = a • v := by rw [ha, add_sub_cancel_left]
  rw [h, rif_cross_smul]
  unfold cross
  ring

/-- The disk does not move while the mover stays on its chord and some robots stay. -/
theorem hss_center {S S2 : Finset P} {v x y q pend : P} {k : ℕ}
    (hline : HalfShortLine S v k) (hxmem : x ∈ S) (hxball : InSED3 S x)
    (hq : OnSEC3 S q) (hpend : pend ∈ segment ℝ x q) (hseg : y ∈ segment ℝ x pend)
    (hcfg : S2 = insert y (S.erase x)) : center S2 = center S := by
  have hR := hline.radius_pos
  have hxb : dist x (center S) ≤ radius S / 3 := hxball
  have hqb : dist q (center S) = radius S / 3 := hq
  have hconv := convex_closedBall (center S) (radius S / 3)
  have hxm : x ∈ Metric.closedBall (center S) (radius S / 3) := Metric.mem_closedBall.2 hxb
  have hqm : q ∈ Metric.closedBall (center S) (radius S / 3) := Metric.mem_closedBall.2 hqb.le
  have hpm := hconv.segment_subset hxm hqm hpend
  have hym := hconv.segment_subset hxm hpm hseg
  have hyb : dist y (center S) ≤ radius S / 3 := Metric.mem_closedBall.1 hym
  have hne : ∀ w : P, dist w (center S) = radius S → w ≠ x := by
    intro w hw h
    rw [h] at hw
    linarith
  have hsed := isSED_center (⟨x, hxmem⟩ : S.Nonempty)
  have hv := hline.unit_axis
  have hl : center S - radius S • v ∈ S2 := by
    rw [hcfg]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne _ ?_, hline.left_mem⟩)
    rw [hs_dist_sub _ _ _ hv, abs_of_pos hR]
  have hr : center S + radius S • v ∈ S2 := by
    rw [hcfg]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne _ ?_, hline.right_mem⟩)
    rw [hs_dist_line _ _ _ hv, abs_of_pos hR]
  have hdisk : ∀ z ∈ S2, dist z (center S) ≤ radius S := by
    intro z hz
    rw [hcfg, Finset.mem_insert] at hz
    rcases hz with h | hz
    · rw [h]; linarith
    · exact hsed.1 z (Finset.mem_erase.1 hz).2
  exact (halfShort_disk_of_diameter hv hR hl hr hdisk).1

/-- The segment from `y` to `q` is strictly off the line, so the sector claim follows. -/
theorem hss_segment {c v x y q pend : P} {E : Finset P}
    (hx : cross v (x - c) = 0) (hpend : pend ∈ segment ℝ x q) (hy : y ∈ segment ℝ x pend)
    (hoff : cross v (y - c) ≠ 0) (hE : ∀ z ∈ E, cross v (z - c) = 0 ∧ z ≠ c) :
    SameSector c E y q := by
  obtain ⟨s, hs0, hs1, hys⟩ := hss_cross_seg (v := v) (c := c) hy
  obtain ⟨u, hu0, hu1, hpu⟩ := hss_cross_seg (v := v) (c := c) hpend
  rw [hx, mul_zero, zero_add] at hys hpu
  have hα : cross v (y - c) = s * u * cross v (q - c) := by rw [hys, hpu]; ring
  have hβ : cross v (q - c) ≠ 0 := by
    intro h
    apply hoff
    rw [hα, h, mul_zero]
  have hαβ : 0 < cross v (y - c) * cross v (q - c) := by
    have e : cross v (y - c) * cross v (q - c) =
        (s * u) * (cross v (q - c) * cross v (q - c)) := by rw [hα]; ring
    have hnn : 0 ≤ cross v (y - c) * cross v (q - c) := by
      rw [e]
      exact mul_nonneg (mul_nonneg hs0 hu0) (mul_self_nonneg _)
    exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hoff hβ))
  have hα2 : 0 < cross v (y - c) * cross v (y - c) := mul_self_pos.2 hoff
  have key : ∀ a ∈ segment ℝ y q, cross v (a - c) ≠ 0 := by
    intro a ha h0
    obtain ⟨w, hw0, hw1, haw⟩ := hss_cross_seg (v := v) (c := c) ha
    have e : cross v (y - c) * cross v (a - c) =
        (1 - w) * (cross v (y - c) * cross v (y - c)) +
          w * (cross v (y - c) * cross v (q - c)) := by
      rw [haw]; ring
    rw [h0, mul_zero] at e
    rcases le_total w (1 / 2) with hw | hw
    · have h1 : 0 < (1 - w) * (cross v (y - c) * cross v (y - c)) :=
        mul_pos (by linarith) hα2
      have h2 : 0 ≤ w * (cross v (y - c) * cross v (q - c)) := mul_nonneg hw0 hαβ.le
      linarith
    · have h1 : 0 < w * (cross v (y - c) * cross v (q - c)) := mul_pos (by linarith) hαβ
      have h2 : 0 ≤ (1 - w) * (cross v (y - c) * cross v (y - c)) :=
        mul_nonneg (by linarith) hα2.le
      linarith
  refine coRadialExit_sameSector_of_segment (fun a ha hac => key a ha ?_) ?_
  · rw [hac, sub_self]
    simp [cross]
  · intro z hz a ha hsr
    obtain ⟨hz0, hzc⟩ := hE z hz
    unfold SameRay at hsr
    rcases hsr with h | h | ⟨r1, r2, hr1, hr2, h⟩
    · apply key a ha
      rw [h]
      simp [cross]
    · exact hzc (sub_eq_zero.1 h)
    · apply key a ha
      have h3 := congrArg (cross v) h
      rw [rif_cross_smul, rif_cross_smul, hz0, mul_zero] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hr1.ne'
      · exact h4

theorem halfShort_handoff_sameSector {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hseg : r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hne : r.posAt t2 i ≠ r.posAt t i)
    (hcfg : cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i)))
    (hoff : cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0) :
    SameSector (center (cfgAt r t2)) ((cfgAt r t2).erase (r.posAt t2 i))
      (r.posAt t2 i) q := by
  have _ := hne
  have hline := hturn.line
  have hxmem : r.posAt t i ∈ cfgAt r t := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hcen := hss_center hline hxmem hturn.inside hturn.nominal.1 hturn.pending hseg hcfg
  rw [hcen]
  refine hss_segment (x := r.posAt t i) (pend := pcPend r t i) (hss_cross_line hline hxmem)
    hturn.pending hseg hoff ?_
  intro z hz
  rw [Finset.mem_erase] at hz
  obtain ⟨hzy, hz2⟩ := hz
  rw [hcfg, Finset.mem_insert] at hz2
  rcases hz2 with h | hz2
  · exact absurd h hzy
  · have hz3 : z ∈ cfgAt r t := (Finset.mem_erase.1 hz2).2
    refine ⟨hss_cross_line hline hz3, fun h => hline.not_central ?_⟩
    show center (cfgAt r t) ∈ cfgAt r t
    rw [← h]
    exact hz3

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
