module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule

@[expose] public section

/-!
# Uniform circle formation in ASYNC: monotone radial progress of the movers in a cautious prefix

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1140 (`sixCompanion_formed`, cover side of #1135).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 Cautious Move: movers move forwards only | `sixRun_mono` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Monotone radial progress in a cautious prefix (§4.2.1, Cautious Move): a mover only moves
forwards along its ray, outwards for `dir = true` (Move All to SEC) and inwards for `dir = false`
(Move Walkers to SEC/3); a frozen start excludes stale moves. -/
theorem sixRun_mono {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s))
    {i : Fin n} (hi : i ∈ movers) {s s' : ℕ} (h1 : start ≤ s) (h2 : s ≤ s') (h3 : s' ≤ t + 1) :
    if dir then
      dist (r.posAt s i) (center (cfgAt r start)) ≤ dist (r.posAt s' i) (center (cfgAt r start))
    else
      dist (r.posAt s' i) (center (cfgAt r start)) ≤ dist (r.posAt s i) (center (cfgAt r start)) := by
  obtain ⟨hst, hpre⟩ := hP
  have hmemc : ∀ u j, r.posAt u j ∈ cfgAt r u := fun u j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpre start le_rfl hst
  have hjf := icv_job_facts hjob0
  obtain ⟨c, hc⟩ : ∃ c, c = center (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = if dir then R else R / 3 := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = if dir then 1 else -1 := ⟨_, rfl⟩
  have hsgpm : sg = 1 ∨ sg = -1 := by rw [hsg]; exact icv_sgpm dir
  have ha : ∀ j, r.posAt start j ≠ c := by
    intro j h
    apply hjf.1
    unfold IsCentral
    rw [← hc, ← h]
    exact hmemc start j
  have hSED : ∀ j, dist (r.posAt start j) c ≤ R := by
    intro j
    rw [hc, hR]
    exact (isSED_center ⟨_, hmemc start j⟩).1 _ (hmemc start j)
  have hint : ∀ j, R / 3 ≤ dist (r.posAt start j) c := by
    intro j
    rw [hc, hR]
    exact not_lt.mp (hjf.2 _ (hmemc start j))
  have hRpos : 0 < R := lt_of_lt_of_le (dist_pos.mpr (ha ⟨0, by omega⟩)) (hSED _)
  have hR'pos : 0 < R' := icv_R'pos hR' hRpos
  have hsgR : ∀ j, sg * dist (r.posAt start j) c ≤ sg * R' := fun j =>
    icv_sgR hsg hR' (hSED j) (hint j)
  -- the endpoints of the tracks
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun j =>
      if j ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start j)
      else r.posAt start j := ⟨_, rfl⟩
  have hEm : ∀ j ∈ movers, E j = icvEndpoint (cfgAt r start) dir (r.posAt start j) := by
    intro j hj; rw [hE]; exact ite_eq_left hj
  have hEip : ∀ j ∈ movers, E j = icvRay c (r.posAt start j) R' := by
    intro j hj
    unfold icvRay
    rw [hEm j hj, icv_endpoint_eq, ← hc, ← hR, ← hR']
  -- the commands issued in the prefix stay on the tracks
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ j D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u j) →
      D ∈ segment ℝ (r.posAt u j) (E j) := by
    intro u hu1 hu2 j D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hpre u hu1 hu2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u j
    · subst hDx
      exact left_mem_segment ℝ _ _
    obtain ⟨hxM, -⟩ := hsel hDx
    have hj : j ∈ movers := by
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hxM
      exact hI u (by omega) hkj ▸ hk
    have hEj : icvEndpoint (cfgAt r u) dir (r.posAt u j) = E j := by
      rw [hEm j hj]
      obtain ⟨hf, hfa⟩ := hfeet j hj
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEj] at hseg
    exact hseg
  -- one event of the prefix
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ j,
      icvPend r u j ∈ segment ℝ (r.posAt u j) (E j) →
      r.posAt (u + 1) j ∈ segment ℝ (r.posAt u j) (E j) ∧
        icvPend r (u + 1) j ∈ segment ℝ (r.posAt (u + 1) j) (E j) := by
    intro u hu1 hu2 j h
    by_cases hL : r.ev u = .look j ∧ (r.state u).phase j = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hG r u j hL.2 hL.1
      have hDseg := F1 u hu1 hu2 j D hD
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r u j hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant, from any base instant `b` of the prefix with its pending move on track
  have hinvb : ∀ b, start ≤ b → ∀ j, icvPend r b j ∈ segment ℝ (r.posAt b j) (E j) →
      ∀ k, b + k ≤ t + 1 →
      r.posAt (b + k) j ∈ segment ℝ (r.posAt b j) (E j) ∧
        icvPend r (b + k) j ∈ segment ℝ (r.posAt (b + k) j) (E j) := by
    intro b hb j hbj k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact ⟨left_mem_segment ℝ _ _, hbj⟩
    | succ k ih =>
      intro hk
      obtain ⟨g1, g2⟩ := ih (by omega)
      obtain ⟨g3, g4⟩ := hstep (b + k) (by omega) (by omega) j g2
      exact ⟨(convex_segment _ _).segment_subset g1 (right_mem_segment ℝ _ _) g3, g4⟩
  have hbase : ∀ j, icvPend r start j ∈ segment ℝ (r.posAt start j) (E j) := by
    intro j
    rw [(icv_frozen_iff r start).1 hF j]
    exact left_mem_segment ℝ _ _
  obtain ⟨k1, hk1⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨k2, hk2⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨hs0, hps⟩ := hinvb start le_rfl i (hbase i) k1 (by omega)
  rw [← hk1] at hs0 hps
  have hs1 := (hinvb s h1 i hps k2 (by omega)).1
  rw [← hk2] at hs1
  -- signed levels along the ray of `i`
  obtain ⟨L1, hL1, hL10, hL11, hL12⟩ := icv_seg_H hsgpm (icv_ray_self (ha i)).symm (hEip i hi)
    dist_nonneg hR'pos.le (hsgR i) hs0
  rw [hEip i hi] at hs1
  obtain ⟨L2, hL2, hL20, hL21, -⟩ := icv_seg_H hsgpm hL1 rfl hL10 hR'pos.le
    hL12 hs1
  have d1 : dist (r.posAt s i) c = L1 := by rw [hL1, icv_ray_dist_c (ha i) hL10]
  have d2 : dist (r.posAt s' i) c = L2 := by rw [hL2, icv_ray_dist_c (ha i) hL20]
  rw [← hc, d1, d2]
  cases dir
  · simp only [Bool.false_eq_true, ite_false] at hsg ⊢
    rw [hsg] at hL21
    linarith
  · simp only [ite_true] at hsg ⊢
    rw [hsg] at hL21
    linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
