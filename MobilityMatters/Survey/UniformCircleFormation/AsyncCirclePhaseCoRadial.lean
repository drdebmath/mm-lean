module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialEnds
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialExit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Co-radial phase ends frozen (Lemma 5.3.5)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 | `co_radial_freezes` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

private theorem coRadial_freezes_clean_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule}
    {Fs : FinishRule} {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : IsCoRadial (cfgAt r t0)) {t1 : ℕ} (h01 : t0 ≤ t1)
    (hco1 : ∀ t, t0 ≤ t → t < t1 → IsCoRadial (cfgAt r t))
    (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    LegsClean (center (cfgAt r t1)) (r.posAt t1) (pcPend r t1) := by
  classical
  have hlt : t0 < t1 := by
    by_contra h
    have he : t1 = t0 := by omega
    exact hnco (by simpa only [he] using hco)
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, t1 = u + 1 := ⟨t1 - 1, by omega⟩
  have h0u : t0 ≤ u := by omega
  have hinv := (coRadial_run_invariant hn hT r hI hz hc hh h0u
    (fun s hs hsu => hco1 s hs (by omega))).1
  have hlook (i : Fin n) :
      ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) := by
    rintro ⟨hev, hi⟩
    have hs : r.state (u + 1) = ⟨(r.state u).conf, Function.update (r.state u).phase i
        (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv u) (r.state u).seen)⟩ := by
      show (r.state u).run _ _ (r.adv u) (r.ev u) = _
      rw [hev]
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
    have hp : r.posAt (u + 1) = r.posAt u := by
      funext j
      change ((r.state (u + 1)).conf j).1.1 = ((r.state u).conf j).1.1
      rw [hs]
    apply hnco
    unfold cfgAt
    rw [hp]
    exact hco1 u h0u (by omega)
  have hstep (i : Fin n) := pc_other r u i (hlook i)
  have hsub (i : Fin n) :
      segment ℝ (r.posAt (u + 1) i) (pcPend r (u + 1) i) ⊆
        segment ℝ (r.posAt u i) (pcPend r u i) := by
    rw [(hstep i).1]
    exact (convex_segment _ _).segment_subset (hstep i).2 (right_mem_segment ℝ _ _)
  have hc0 : center (cfgAt r t0) ∉ cfgAt r t0 := hc
  have haway0 (i : Fin n) : r.posAt t0 i ≠ center (cfgAt r t0) := by
    intro he
    apply hc0
    rw [← he]
    exact rif_mem r t0 i
  have hcenter : center (cfgAt r (u + 1)) = center (cfgAt r t0) :=
    (coRadialExit_run hn hT r hI hz hc hh hco h01 hco1 hnco).1
  rw [hcenter]
  intro y hy
  have hyu (i : Fin n) : y i ∈ segment ℝ (r.posAt u i) (pcPend r u i) :=
    hsub i (hy i)
  -- An exit leg meeting its original ray must start on that ray.
  have hroot (i : Fin n)
      (hi : CoRadialRay (cfgAt r t0) (r.posAt t0 i) (y i)) :
      CoRadialRay (cfgAt r t0) (r.posAt t0 i) (r.posAt (u + 1) i) := by
    by_contra h
    have he := hinv.root_endpoint i _ (hstep i).2 h _ (hyu i) hi
    have hyi := hy i
    rw [he, (hstep i).1] at hyi
    have hd : dist (r.posAt u i) (r.posAt (u + 1) i) = 0 := by
      linarith only [dist_add_dist_of_mem_segment hyi,
        dist_add_dist_of_mem_segment (hstep i).2,
        dist_comm (r.posAt u i) (r.posAt (u + 1) i)]
    have he' : r.posAt (u + 1) i = y i := (dist_eq_zero.mp hd).symm.trans he.symm
    exact h (by rw [he']; exact hi)
  have hscale (i : Fin n)
      (hi : CoRadialRay (cfgAt r t0) (r.posAt t0 i) (y i)) :
      ∃ a : ℝ, 0 < a ∧ r.posAt (u + 1) i - center (cfgAt r t0) =
        a • (y i - center (cfgAt r t0)) := by
    obtain ⟨a, ha, hya⟩ := crStill_ray_scale hi (haway0 i) (hinv.away i _ (hyu i))
    obtain ⟨b, hb, hxb⟩ := crStill_ray_scale (hroot i hi) (haway0 i)
      (hinv.away i _ (hstep i).2)
    refine ⟨b / a, div_pos hb ha, ?_⟩
    rw [hxb, hya, smul_smul, div_mul_cancel₀ _ ha.ne']
  refine ⟨fun i => hinv.away i _ (hyu i), ?_, ?_⟩
  · intro i j hij hrs
    obtain ⟨hi, hj⟩ := hinv.overlap i j hij _ (hyu i) _ (hyu j) hrs
    obtain ⟨a, ha, hia⟩ := hscale i hi
    obtain ⟨b, hb, hjb⟩ := hscale j hj
    have hs := (hrs.pos_smul_left ha).pos_smul_right hb
    rw [← hia, ← hjb, ← hcenter] at hs
    exact hnco ⟨_, rif_mem r (u + 1) i, _, rif_mem r (u + 1) j,
      fun he => hij (hI (u + 1) he), hs⟩
  · rintro ⟨v, hv, hle⟩
    refine hh ⟨v, hv, ?_⟩
    intro z hz'
    obtain ⟨i, rfl⟩ := rif_cfg r t0 hz'
    -- The outermost robot on this original ray keeps that ray along its whole leg.
    let c := center (cfgAt r t0)
    let ray := (Finset.univ : Finset (Fin n)).filter fun j =>
      ∃ a : ℝ, 0 < a ∧ r.posAt t0 j - c = a • (r.posAt t0 i - c)
    have hi : i ∈ ray := by
      simp only [ray, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image ray
      (fun k => -dist (r.posAt t0 k) c) ⟨i, hi⟩
    simp only [ray, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨a, ha, hja⟩ := hj
    have hanchor : CoRadialRayAnchor (cfgAt r t0) (r.posAt t0) j := by
      intro k hk
      obtain ⟨b, hb, hkb⟩ := crStill_ray_scale hk (haway0 j) (haway0 k)
      change r.posAt t0 k - c = b • (r.posAt t0 j - c) at hkb
      have hkRay : k ∈ ray := by
        simp only [ray, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨b * a, mul_pos hb ha, ?_⟩
        rw [hkb, hja, smul_smul]
      change dist (r.posAt t0 k) c ≤ dist (r.posAt t0 j) c
      linarith only [hmin k hkRay]
    obtain ⟨b, hb, hyb⟩ :=
      crStill_ray_scale (hinv.anchors j hanchor _ (hyu j)) (haway0 j)
        (hinv.away j _ (hyu j))
    change y j - c = b • (r.posAt t0 j - c) at hyb
    have hcross := hle j
    change cross v (y j - c) ≤ 0 at hcross
    rw [hyb, hja, smul_smul, rif_cross_smul] at hcross
    change cross v (r.posAt t0 i - c) ≤ 0
    apply le_of_mul_le_mul_left _ (mul_pos hb ha)
    simpa only [mul_zero] using hcross

/-- Lemma 5.3.5, from a frozen Co-radial start that is not Central and not Half-disk (`n > 4`).
The robots freeze in a Regular, Pre-regular, Valid or Invalid configuration. The paper concludes
Valid or Invalid, reached by procedure Co-radial and then Lemma 5.3.4; Regular and Pre-regular
are included because those branches of Algorithm UCF also discharge `early_phases_freeze`. -/
theorem co_radial_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : IsCoRadial (cfgAt r t0)) :
    ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  classical
  have hex : ∃ t, t0 ≤ t ∧ ¬ IsCoRadial (cfgAt r t) :=
    co_radial_ends hn hT r hI hF hz hc hh hco
  obtain ⟨h01, hnco⟩ := Nat.find_spec hex
  have hco1 : ∀ t, t0 ≤ t → t < Nat.find hex → IsCoRadial (cfgAt r t) := fun t h1 h2 =>
    Classical.byContradiction fun h => Nat.find_min hex h2 ⟨h1, h⟩
  obtain ⟨hclass, htraj⟩ := co_radial_exit hn hT r hI hz hc hh hco h01 hco1 hnco
  have hclean := coRadial_freezes_clean_exit hn hT r hI hz hc hh hco h01 hco1 hnco
  obtain ⟨t, ht, hzt, hcl⟩ := radial_interior_freezes hn hR hC hT r hI hF hclass htraj hclean
  exact ⟨t, h01.trans ht, hzt, hcl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
