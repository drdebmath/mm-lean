module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupPcritJobFrame

@[expose] public section

/-!
# Shared proof of the one-event track lemma of a cautious move

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 pp. 33-34, §5.1 pp. 37-40.
Shared by `AsyncPreRegularCoverPeriodicCrit` (`pcrit_track`) and `AsyncPreRegularCoverRadial` (`rad_track`), which had identical proofs.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 a cautious move keeps each mover on its ray in `[R/3, R]` | `pcrit_track_shared` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One more event of a cautious prefix: the non-movers did not move, and every mover lies on its ray from the centre at a distance in `[R/3, R]`. Shared proof behind `pcrit_track` and `rad_track`. -/
theorem pcrit_track_shared {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) :
    (∀ i ∉ movers, r.posAt (t + 1) i = r.posAt start i) ∧
      ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
        r.posAt (t + 1) i - center (cfgAt r start) =
          κ • (r.posAt start i - center (cfgAt r start)) ∧
        radius (cfgAt r start) / 3 ≤ dist (r.posAt (t + 1) i) (center (cfgAt r start)) ∧
        dist (r.posAt (t + 1) i) (center (cfgAt r start)) ≤ radius (cfgAt r start) := by
  obtain ⟨hst, hpre⟩ := hp
  have hmemc : ∀ u i, r.posAt u i ∈ cfgAt r u := fun u i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpre start le_rfl hst
  have hjf := icv_job_facts hjob0
  obtain ⟨c, hc⟩ : ∃ c, c = center (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = if dir then R else R / 3 := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = if dir then 1 else -1 := ⟨_, rfl⟩
  have hsgpm : sg = 1 ∨ sg = -1 := by rw [hsg]; exact icv_sgpm dir
  have ha : ∀ i, r.posAt start i ≠ c := by
    intro i h
    apply hjf.1
    unfold IsCentral
    rw [← hc, ← h]
    exact hmemc start i
  have hSED : ∀ i, dist (r.posAt start i) c ≤ R := by
    intro i
    rw [hc, hR]
    exact (isSED_center ⟨_, hmemc start i⟩).1 _ (hmemc start i)
  have hint : ∀ i, R / 3 ≤ dist (r.posAt start i) c := by
    intro i
    rw [hc, hR]
    exact not_lt.mp (hjf.2 _ (hmemc start i))
  have hRpos : 0 < R := lt_of_lt_of_le (dist_pos.mpr (ha ⟨0, by omega⟩)) (hSED _)
  have hR'pos : 0 < R' := icv_R'pos hR' hRpos
  have hsgR : ∀ i, sg * dist (r.posAt start i) c ≤ sg * R' := fun i =>
    icv_sgR hsg hR' (hSED i) (hint i)
  -- the endpoints of the tracks
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i)
      else r.posAt start i := ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = icvEndpoint (cfgAt r start) dir (r.posAt start i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt start i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have hEip : ∀ i ∈ movers, E i = icvRay c (r.posAt start i) R' := by
    intro i hi
    unfold icvRay
    rw [hEm i hi, icv_endpoint_eq, ← hc, ← hR, ← hR']
  -- the commands issued in the prefix stay on the tracks
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ i D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u i) →
      D ∈ segment ℝ (r.posAt u i) (E i) := by
    intro u h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hpre u h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u i
    · subst hDx
      exact left_mem_segment ℝ _ _
    obtain ⟨hxM, -⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u (by omega) hji ▸ hj
    have hEi : icvEndpoint (cfgAt r u) dir (r.posAt u i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, hfa⟩ := hfeet i hi
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEi] at hseg
    exact hseg
  -- one event of the prefix
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (E i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (E i) := by
    intro u h1 h2 i h
    by_cases hL : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hT r u i hL.2 hL.1
      have hDseg := F1 u h1 h2 i D hD
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r u i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant
  have hinvk : ∀ k, start + k ≤ t + 1 → ∀ i,
      r.posAt (start + k) i ∈ segment ℝ (r.posAt start i) (E i) ∧
        icvPend r (start + k) i ∈ segment ℝ (r.posAt (start + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [Nat.add_zero, (icv_frozen_iff r start).1 hF i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) (by omega) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  have hfin : ∀ i, r.posAt (t + 1) i ∈ segment ℝ (r.posAt start i) (E i) := by
    intro i
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show start ≤ t + 1 by omega)
    rw [hk]
    exact (hinvk k (by omega) i).1
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h := hfin i
    rw [hEn i hi, segment_same, Set.mem_singleton_iff] at h
    exact h
  · obtain ⟨L, hL, hL0, hL1, hL2⟩ := icv_seg_H hsgpm (icv_ray_self (ha i)).symm (hEip i hi)
      dist_nonneg hR'pos.le (hsgR i) (hfin i)
    have hw := pcrit_window hsg hR' (hint i) (hSED i) hL1 hL2
    have hLpos : 0 < L := lt_of_lt_of_le (by linarith) hw.1
    rw [← hc, ← hR]
    refine ⟨L / dist (r.posAt start i) c, div_pos hLpos (dist_pos.2 (ha i)), ?_, ?_, ?_⟩
    · rw [hL]
      unfold icvRay
      rw [add_sub_cancel_left]
    · rw [hL, icv_ray_dist_c (ha i) hL0]
      exact hw.1
    · rw [hL, icv_ray_dist_c (ha i) hL0]
      exact hw.2


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
