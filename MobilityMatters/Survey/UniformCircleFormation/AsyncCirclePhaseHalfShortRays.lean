module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShort
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: case A of Half-disk ends with two robots on each ray

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-62. Subtask of hub #1298
(coordinator restub of 18 Dec 2026, after the #1650 finding).

`half_disk_short_ray` (hub #1297, proved) ends at a time `t2` reached by `halfShort_handoff`:
the line held a short ray of exactly two robots and a long ray of at least three (`n ≥ 5`, no robot
at the centre), and the robot of the long ray closest to the centre has left the line on a lateral
leg inside `SED/3`. So at `t2` the short ray still holds its two robots and the long ray at least
two. This piece adds that fact (`RaysTwo`) to the conclusion. The proof is the proof of
`half_disk_short_ray` (`AsyncCirclePhaseHalfShort.lean`) with the ray counts carried through
`halfShort_handoff`; it may restate or extend the hand-off lemmas in new files.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 pp. 61-62, end of case A | `half_disk_short_ray_rays` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Ray counts after the hand-off (Lemma 5.3.6, p. 62): a collinear `HalfShortLine S v 2` with at
least five points, from which the robot `x` of the long ray inside `SED/3` is replaced by a robot `y`
(off the line) while the centre stays, has every principal direction parallel to `v`, and each of its
principal rays holds at least two robots (the short ray its two, the long ray at least two of its
three or more). -/
theorem hsr_rays_two {S S' : Finset P} {v x y : P} (hl : HalfShortLine S v 2)
    (h5 : 5 ≤ S.card) (hx : x ∈ rayPts S v 1) (hxin : InSED3 S x)
    (hcfg : S' = insert y (S.erase x)) (hc : center S' = center S) : RaysTwo S' := by
  intro w hw s hs
  obtain ⟨hw0, hwle⟩ := hw
  have hR := hl.radius_pos
  have hdot : ∀ a : ℝ, dot v (a • v) = a := by
    intro a
    rw [hs_dot_smul_right, hs_dot_self, hl.unit_axis]
    ring
  have hnv : ‖radius S • v‖ = radius S := by
    rw [norm_smul, hl.unit_axis, mul_one, Real.norm_of_nonneg hR.le]
  have hxin' : dist x (center S) ≤ radius S / 3 := hxin
  have hxne1 : x ≠ center S + radius S • v := by
    intro h
    rw [h, dist_eq_norm, add_sub_cancel_left, hnv] at hxin'
    linarith
  have hxne2 : x ≠ center S - radius S • v := by
    intro h
    rw [h, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnv] at hxin'
    linarith
  have hmem : ∀ z ∈ S, z ≠ x → z ∈ S' := by
    intro z hz hzx
    rw [hcfg]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz⟩)
  have h1 := hwle _ (hmem _ hl.right_mem hxne1.symm)
  rw [hc, add_sub_cancel_left, rif_cross_smul] at h1
  have h2 := hwle _ (hmem _ hl.left_mem hxne2.symm)
  rw [hc, sub_sub_cancel_left, ← neg_smul, rif_cross_smul] at h2
  have hcw : cross w v = 0 := le_antisymm (by nlinarith) (by nlinarith)
  have hdw : dot w v ≠ 0 := by
    intro hd
    apply hw0
    have hvv : dot v v = 1 := by rw [hs_dot_self, hl.unit_axis]; norm_num
    simp only [cross, dot] at hcw hd hvv
    have e0 : w.ofLp 0 = 0 := by
      linear_combination (-w.ofLp 0) * hvv + v.ofLp 0 * hd + v.ofLp 1 * hcw
    have e1 : w.ofLp 1 = 0 := by
      linear_combination (-w.ofLp 1) * hvv + v.ofLp 1 * hd - v.ofLp 0 * hcw
    have hn2 : ‖w‖ ^ 2 = 0 := by
      rw [← hs_dot_self]
      simp only [dot]
      rw [e0, e1]
      ring
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hsub : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 < σ * (s * dot w v) →
      (rayPts S v σ).erase x ⊆ rayPts S' w s := by
    intro σ hσ hσp z hz
    obtain ⟨hzx, hz'⟩ := Finset.mem_erase.mp hz
    simp only [rayPts, Finset.mem_filter] at hz' ⊢
    obtain ⟨hzS, -, hpos⟩ := hz'
    obtain ⟨a, ha⟩ := hl.on_line z hzS
    have hza : z - center S = a • v := by rw [ha, add_sub_cancel_left]
    rw [hza, hdot] at hpos
    refine ⟨hmem z hzS hzx, ?_, ?_⟩
    · rw [hc, hza, rif_cross_smul, hcw, mul_zero]
    · rw [hc, hza, hs_dot_smul_right]
      rcases hσ with rfl | rfl <;> nlinarith
  have hxneg : x ∉ rayPts S v (-1) := by
    intro h
    have h' := (Finset.mem_filter.mp h).2.2
    have hx' := (Finset.mem_filter.mp hx).2.2
    linarith
  have hcover : S ⊆ rayPts S v 1 ∪ rayPts S v (-1) := by
    intro z hz
    obtain ⟨a, ha⟩ := hl.on_line z hz
    have hza : z - center S = a • v := by rw [ha, add_sub_cancel_left]
    have ha0 : a ≠ 0 := by
      intro h0
      apply hl.not_central
      show center S ∈ S
      rw [ha, h0, zero_smul, add_zero] at hz
      exact hz
    have hcr : cross v (z - center S) = 0 := by
      rw [hza, rif_cross_smul]
      simp only [cross]
      ring
    rw [Finset.mem_union]
    simp only [rayPts, Finset.mem_filter]
    rcases lt_or_gt_of_ne ha0 with h | h
    · right
      exact ⟨hz, hcr, by rw [hza, hdot]; linarith⟩
    · left
      exact ⟨hz, hcr, by rw [hza, hdot]; linarith⟩
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [hl.short_card] at hcard
  have hμ : s * dot w v ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hdw
  rcases lt_or_gt_of_ne hμ with h | h
  · have hle := Finset.card_le_card (hsub (-1) (Or.inr rfl) (by linarith))
    rw [Finset.erase_eq_self.mpr hxneg, hl.short_card] at hle
    exact hle
  · have hle := Finset.card_le_card (hsub 1 (Or.inl rfl) (by linarith))
    rw [Finset.card_erase_of_mem hx] at hle
    omega

/-- `half_disk_short_ray` with two robots on every principal ray at the hand-off time `t2`. -/
theorem half_disk_short_ray_rays {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t1 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t1))
    (hA : ∃ v, IsPrincipalDir (cfgAt r t1) v ∧ HalfCaseA (cfgAt r t1) v)
    (htraj : ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
        SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1)))) :
    (∃ t, t1 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t))) ∨
    ∃ t2, t1 ≤ t2 ∧ ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) ∧
      (¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v) ∧
      (∀ i, pcPend r t2 i = r.posAt t2 i ∨
        EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i)) ∧
      OneTurn r t2 ∧ RaysTwo (cfgAt r t2) := by
  clear hR hC
  obtain ⟨hz, v, k, hline⟩ := halfShort_initial hn r (hI t1) hc hA htraj
  have fromTwo (t : ℕ) (ht : t1 ≤ t) (hf : FrozenAt r t)
      (hl : HalfShortLine (cfgAt r t) v 2) :
      ∃ t2, t1 ≤ t2 ∧ ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) ∧
        (¬ ∃ w, IsPrincipalDir (cfgAt r t2) w ∧ HalfCaseA (cfgAt r t2) w) ∧
        (∀ j, pcPend r t2 j = r.posAt t2 j ∨
          EarlyRadial (cfgAt r t2) (r.posAt t2 j) (pcPend r t2 j)) ∧
        OneTurn r t2 ∧ RaysTwo (cfgAt r t2) := by
    obtain ⟨u, hu, i, q, hturn⟩ := halfShort_first_turn hn hT r hI hF hf hl
    obtain ⟨u', hu', -, t2, hut, -, -, hpos, hpend, hpendi, hseg, hne, hcfg⟩ :=
      halfShort_handoff_first hn hT r hI hF hturn
    obtain ⟨hcenter, hradius⟩ := halfShort_handoff_disk r t2 hturn hpos hseg hne hcfg
    have hoff := halfShort_handoff_offline r t2 hturn hseg hne
    obtain ⟨hnc, hhd⟩ := halfShort_handoff_halfdisk r t2 hturn hcfg hcenter hradius hoff
    have hnA := halfShort_handoff_not_halfcaseA r t2 hturn hseg hne hcfg hcenter hradius hoff
    have hsame := halfShort_handoff_sameSector r t2 hturn hseg hne hcfg hoff
    have hrad := halfShort_handoff_radial r t2 hturn hpend hpendi hseg hne hcfg hcenter hradius
      hoff hsame
    have h5 : 5 ≤ (cfgAt r u).card := by rw [hsa_card_cfg r u (hI u)]; exact hn
    have hrays := hsr_rays_two hturn.line h5 hturn.closest.1 hturn.inside hcfg hcenter
    have hone : OneTurn r t2 := by
      intro a b hab ha hb
      exfalso
      by_cases hai : a = i
      · subst hai
        exact hb (hpend b (Ne.symm hab))
      · exact ha (hpend a hai)
    exact ⟨t2, ht.trans (hu.trans (hu'.le.trans hut)), hnc, hhd, hnA, hrad, hone, hrays⟩
  right
  rcases hline.short_size with rfl | rfl
  · obtain ⟨u, hu, i, q, hturn⟩ := halfShort_first_turn hn hT r hI hF hz hline
    obtain ⟨t, ht, hf, hl⟩ := halfShort_transfer hn hT r hI hF hturn
    exact fromTwo t (hu.trans ht) hf hl
  · exact fromTwo t1 le_rfl hz hline

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
