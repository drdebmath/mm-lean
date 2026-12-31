module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHsaFraction

@[expose] public section

/-!
# Fair progress to a fixed destination

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61–62 (the walker of a Half-disk
configuration reaches its destination; Half-disk p. 36). This is the event-run part of that
argument, independent of the geometry: a robot whose every *Look* (while it is not yet at `D`)
commands exactly the destination `D` reaches `D` in a fair run, and a supplied one-step invariant
`I` still holds at that time.

**Proof.** Suppose not. Then `I` holds and the robot is away from `D` at every time from `s` on, so
every *Look* commands `D`. After its first fresh *Look* the end of its pending *Move* lies on the
segment from its position to `D`, so the remaining distance never increases. Each later fresh
*Look* followed by the arrival of its *Move* (fairness) moves it by at least `min 1 (dist x D)`
towards `D` (non-rigid `delta = 1`): it hits `D` or gains `1`. The Archimedean property ends the
argument.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_relay_reaches` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The point `p + s • (D - p)` for `0 ≤ s ≤ 1` lies on the segment from `p` to `D` and is at distance `s * dist p D` from `p`. Thin application of the shared `dup_hsa_fraction`. -/
theorem relay_fraction (p D : P) {s : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ 1) :
    p + s • (D - p) ∈ segment ℝ p D ∧ dist p (p + s • (D - p)) = s * dist p D :=
  dup_hsa_fraction p D hs h₁

/-- The non-rigid stop (`delta = 1`) lies on the segment and is at least `min 1 (dist p D)` away
from the start. Thin application of the shared `dup_hsa_stop`. -/
theorem relay_stop (p D : P) (τ : ℝ) :
    stopPoint p D τ 1 ∈ segment ℝ p D ∧
      min 1 (dist p D) ≤ dist p (stopPoint p D τ 1) :=
  dup_hsa_stop p D τ

/-- The remaining distance after a non-rigid stop. -/
theorem relay_stop_dist (p D : P) (τ : ℝ) :
    dist (stopPoint p D τ 1) D ≤ dist p D - min 1 (dist p D) := by
  obtain ⟨hs, hd⟩ := relay_stop p D τ
  have := dist_add_dist_of_mem_segment hs
  linarith

/-- A point between the position and a pending end on the segment to `D` keeps the pending end on
its own segment to `D`. -/
theorem relay_seg_step {x y p D : P} (h1 : p ∈ segment ℝ x D) (h2 : y ∈ segment ℝ x p) :
    p ∈ segment ℝ y D :=
  mem_segment_iff_wbtw.2
    ((mem_segment_iff_wbtw.1 h1).trans_left_right (mem_segment_iff_wbtw.1 h2))

/-- Moving towards a pending end on the segment to `D` does not increase the distance to `D`. -/
theorem relay_dist_le {x y p D : P} (h1 : p ∈ segment ℝ x D) (h2 : y ∈ segment ℝ x p) :
    dist y D ≤ dist x D := by
  have hw : Wbtw ℝ x y D :=
    (mem_segment_iff_wbtw.1 h1).trans_left (mem_segment_iff_wbtw.1 h2)
  have := dist_add_dist_of_mem_segment (mem_segment_iff_wbtw.2 hw)
  linarith [dist_nonneg (x := x) (y := y)]

/-- Fair progress to a fixed destination (Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62). In a fair run `r` of the asynchronous local algorithm, if from time `s` on, whenever the invariant `I` holds at `k` and robot `i` is away from `D`, then `I` holds at `k + 1` and the generalised destination set of `i` is exactly `{D}`, and `I` holds at `s`, then some time `u ≥ s` has robot `i` at `D` with `I u`. -/
theorem halfShort_relay_reaches {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hF : r.Fair)
    (i : Fin n) (D : P) (I : ℕ → Prop) {s : ℕ} (hInit : I s)
    (hStep : ∀ k, s ≤ k → I k → r.posAt k i ≠ D →
      I (k + 1) ∧ genDest W Fs Cr (cfgAt r k) (r.posAt k i) = {D}) :
    ∃ u, s ≤ u ∧ r.posAt u i = D ∧ I u := by
  classical
  by_contra hcon
  have hno : ∀ u, s ≤ u → I u → r.posAt u i ≠ D := fun u hu hI he => hcon ⟨u, hu, he, hI⟩
  have hall : ∀ k, s ≤ k → I k ∧ r.posAt k i ≠ D := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hInit, hno s le_rfl hInit⟩
    | succ k hk ih =>
      have h := (hStep k hk ih.1 ih.2).1
      exact ⟨h, hno (k + 1) (by omega) h⟩
  have hdest : ∀ k, s ≤ k → genDest W Fs Cr (cfgAt r k) (r.posAt k i) = {D} :=
    fun k hk => (hStep k hk (hall k hk).1 (hall k hk).2).2
  -- a fresh *Look* commands `D`
  have hfresh : ∀ k, s ≤ k → r.ev k = .look i → (r.state k).phase i = .idle →
      r.posAt (k + 1) i = r.posAt k i ∧ (r.state (k + 1)).phase i ≠ .idle ∧
        ∃ τ : ℝ, pcPend r (k + 1) i = stopPoint (r.posAt k i) D τ 1 := by
    intro k hk hev hid
    obtain ⟨hp, hph, D', hD', τ, hτ⟩ := pc_look hT r k i hid hev
    rw [hdest k hk, Set.mem_singleton_iff] at hD'
    rw [hD'] at hτ
    exact ⟨hp, hph, τ, hτ⟩
  obtain ⟨L0, hL0, hev0, hid0⟩ := pc_look_after r hF i s
  -- after the first fresh *Look* the pending end lies on the segment to `D`
  have hJ : ∀ k, L0 + 1 ≤ k → pcPend r k i ∈ segment ℝ (r.posAt k i) D := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨hp, -, τ, hτ⟩ := hfresh L0 hL0 hev0 hid0
      rw [hp, hτ]
      exact stopPoint_mem_segment _ _ _ _
    | succ k hk ih =>
      by_cases hl : r.ev k = .look i ∧ (r.state k).phase i = .idle
      · obtain ⟨hp, -, τ, hτ⟩ := hfresh k (by omega) hl.1 hl.2
        rw [hp, hτ]
        exact stopPoint_mem_segment _ _ _ _
      · obtain ⟨hpe, hseg⟩ := pc_other r k i hl
        rw [hpe]
        exact relay_seg_step ih hseg
  have hmstep : ∀ k, L0 + 1 ≤ k → dist (r.posAt (k + 1) i) D ≤ dist (r.posAt k i) D := by
    intro k hk
    by_cases hl : r.ev k = .look i ∧ (r.state k).phase i = .idle
    · rw [(hfresh k (by omega) hl.1 hl.2).1]
    · exact relay_dist_le (hJ k hk) (pc_other r k i hl).2
  have hmono : ∀ a b, L0 + 1 ≤ a → a ≤ b →
      dist (r.posAt b i) D ≤ dist (r.posAt a i) D := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih => exact (hmstep b (by omega)).trans ih
  -- each fresh *Look* followed by its arrival gains at least `1`
  have hprog : ∀ k, L0 + 1 ≤ k → ∃ k', L0 + 1 ≤ k' ∧
      dist (r.posAt k' i) D ≤ dist (r.posAt k i) D - 1 := by
    intro k hk
    obtain ⟨L, hL, hev, hid⟩ := pc_look_after r hF i k
    obtain ⟨-, hph, τ, hτ⟩ := hfresh L (by omega) hev hid
    obtain ⟨c, hc, hpos⟩ := pc_arrives r hF L i hph
    refine ⟨c + 1, by omega, ?_⟩
    have h1 := relay_stop_dist (r.posAt L i) D τ
    rw [← hτ, ← hpos] at h1
    have h2 := hmono k L hk hL
    have h3 : 0 < dist (r.posAt (c + 1) i) D := dist_pos.2 (hall (c + 1) (by omega)).2
    rcases le_total 1 (dist (r.posAt L i) D) with h | h
    · rw [min_eq_left h] at h1; linarith
    · rw [min_eq_right h] at h1; linarith
  have hiter : ∀ m : ℕ, ∃ k, L0 + 1 ≤ k ∧
      dist (r.posAt k i) D ≤ dist (r.posAt (L0 + 1) i) D - m := by
    intro m
    induction m with
    | zero => exact ⟨L0 + 1, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨k, hk, hd⟩ := ih
      obtain ⟨k', hk', hd'⟩ := hprog k hk
      refine ⟨k', hk', ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (dist (r.posAt (L0 + 1) i) D)
  obtain ⟨k, -, hd⟩ := hiter m
  linarith [dist_nonneg (x := r.posAt k i) (y := D)]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
