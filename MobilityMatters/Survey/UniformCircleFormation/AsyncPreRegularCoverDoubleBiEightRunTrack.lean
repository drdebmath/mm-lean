module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept

@[expose] public section

/-!
# Monotone tracks for eight-robot Cautious Move

Flocchini2017Uniform (arXiv), §4.2.1 pp. 33–34 and Lemma 5.2.21 pp. 48–49.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 | `d8_run_track` | PROVED |
| §4.2.1, the exact cautious-prefix contract | `d8_run_track` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem d8_run_track
    {Cr : CritRule} {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin 8)} (hF : FrozenAt r start)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    {E : Fin 8 → P}
    (hE : ∀ i ∈ movers, E i = d8_end (cfgAt r start) dir (r.posAt start i))
    {u v : ℕ} (hu : start ≤ u) (huv : u ≤ v) (hv : v ≤ t + 1) :
    (∀ i ∈ movers, r.posAt v i ∈ segment ℝ (r.posAt u i) (E i)) ∧
    (∀ i ∉ movers, r.posAt v i = r.posAt u i) := by
  classical
  let endpoint (i : Fin 8) := if i ∈ movers then E i else r.posAt start i
  have hdest : ∀ s, start ≤ s → s ≤ t → ∀ i D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r s) (r.posAt s i) →
      D ∈ segment ℝ (r.posAt s i) (endpoint i) := by
    intro s hs hst i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hP.2 s hs hst
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases heq : D = r.posAt s i
    · rw [heq]
      exact left_mem_segment ℝ _ _
    obtain ⟨hx, -⟩ := hsel heq
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx
    have hi : i ∈ movers := hI s hst hji ▸ hj
    obtain ⟨hf, hfa⟩ := hfeet i hi
    have hendpoint : icvEndpoint (cfgAt r s) dir (r.posAt s i) = endpoint i := by
      simp only [endpoint, ite_eq_left hi, hE i hi, icvEndpoint, d8_end, hf, hfa]
    rwa [hendpoint] at hseg
  have hstep : ∀ s, start ≤ s → s ≤ t → ∀ i,
      icvPend r s i ∈ segment ℝ (r.posAt s i) (endpoint i) →
      r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) (endpoint i) ∧
        icvPend r (s + 1) i ∈ segment ℝ (r.posAt (s + 1) i) (endpoint i) := by
    intro s hs hst i hp
    by_cases hL : r.ev s = .look i ∧ (r.state s).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hG r s i hL.2 hL.1
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
          (hdest s hs hst i D hD) hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r s i hL
      rw [hpe]
      exact ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp hpos,
        mem_segment_iff_wbtw.mpr
          ((mem_segment_iff_wbtw.mp hp).trans_left_right (mem_segment_iff_wbtw.mp hpos))⟩
  have hrun (i : Fin 8) (b : ℕ) (hb : start ≤ b)
      (hp : icvPend r b i ∈ segment ℝ (r.posAt b i) (endpoint i)) (k : ℕ)
      (hk : b + k ≤ t + 1) :
      r.posAt (b + k) i ∈ segment ℝ (r.posAt b i) (endpoint i) ∧
        icvPend r (b + k) i ∈ segment ℝ (r.posAt (b + k) i) (endpoint i) := by
    induction k with
    | zero =>
      simpa only [Nat.add_zero] using And.intro (left_mem_segment ℝ (r.posAt b i) (endpoint i)) hp
    | succ k ih =>
      obtain ⟨hpos, hpend⟩ := ih (by omega)
      obtain ⟨hnext, hpnext⟩ := hstep (b + k) (by omega) (by omega) i hpend
      exact ⟨(convex_segment _ _).segment_subset hpos (right_mem_segment ℝ _ _) hnext, hpnext⟩
  have fromStart (i : Fin 8) (s : ℕ) (hs : start ≤ s) (hst : s ≤ t + 1) :
      r.posAt s i ∈ segment ℝ (r.posAt start i) (endpoint i) ∧
        icvPend r s i ∈ segment ℝ (r.posAt s i) (endpoint i) := by
    have hp : icvPend r start i ∈ segment ℝ (r.posAt start i) (endpoint i) := by
      rw [(icv_frozen_iff r start).1 hF i]
      exact left_mem_segment ℝ _ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact hrun i start le_rfl hp k hst
  constructor
  · intro i hi
    have hp := (fromStart i u hu (huv.trans hv)).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
    simpa only [endpoint, ite_eq_left hi] using (hrun i u hu hp k hv).1
  · intro i hi
    have hstill (s : ℕ) (hs : start ≤ s) (hst : s ≤ t + 1) :
        r.posAt s i = r.posAt start i := by
      simpa [endpoint, hi] using (fromStart i s hs hst).1
    exact (hstill v (hu.trans huv) hv).trans (hstill u hu (huv.trans hv)).symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
