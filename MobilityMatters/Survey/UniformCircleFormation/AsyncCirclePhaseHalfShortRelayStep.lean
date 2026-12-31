module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayGeometry
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# Preserve the relay through an ASYNC event

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_relay_step` | PROVED |

One event of the actual ASYNC event run (`PlaneEventRun axes_async (localAlgo n target)`, non-rigid
`delta = 1`) keeps the singleton relay of Lemma 5.3.6 (Half-disk, p. 36) while the short mover has not
reached the negative endpoint `c - (R/3) v`. `halfShort_relay_off_dest` gives the destinations at
time `s`; a fresh *Look* (`pc_look`) puts the new pending point on the segment to that destination
(`stopPoint_mem_segment`), every other event (`pc_other`) moves the robot along its pending segment
and keeps the pending point. The short mover stays in its part of SED/3 by
`halfShort_relay_short_segment`; the positive mover keeps its pending point between its position and
`c + min a (R/3) v` by ordered segment inclusion (`Wbtw.trans_left_right`); fixed robots are commanded
to stay. No fairness is used.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event, for one robot: either a fresh *Look* (position kept, new pending point on the segment
to an allowed destination) or a step along the pending segment with the pending point kept. -/
theorem hsrs_event {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (s : ℕ) (k : Fin n) :
    (r.posAt (s + 1) k = r.posAt s k ∧ ∃ D ∈ genDest W Fs Cr (cfgAt r s) (r.posAt s k),
        pcPend r (s + 1) k ∈ segment ℝ (r.posAt s k) D) ∨
      (pcPend r (s + 1) k = pcPend r s k ∧
        r.posAt (s + 1) k ∈ segment ℝ (r.posAt s k) (pcPend r s k)) := by
  by_cases h : r.ev s = .look k ∧ (r.state s).phase k = .idle
  · obtain ⟨hpos, -, D, hD, τ, hp⟩ := pc_look hT r s k h.2 h.1
    exact Or.inl ⟨hpos, D, hD, by rw [hp]; exact stopPoint_mem_segment _ _ _ _⟩
  · exact Or.inr (pc_other r s k h)

/-- Ordered segment inclusion: if `q ∈ [p, m]` and `z ∈ [p, q]` then `q ∈ [z, m]`. -/
theorem hsrs_ordered {p q m z : P} (hq : q ∈ segment ℝ p m) (hz : z ∈ segment ℝ p q) :
    q ∈ segment ℝ z m := by
  rw [mem_segment_iff_wbtw] at hq hz ⊢
  exact hq.trans_left_right hz

theorem halfShort_relay_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hI : Function.Injective (r.posAt s))
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side)
    (hoff : r.posAt s i ≠ c - (R / 3) • v) :
    HalfShortRelayAt r (s + 1) x v i j c R a side ∧
      genDest W Fs Cr (cfgAt r s) (r.posAt s i) = {c - (R / 3) • v} := by
  obtain ⟨hdi, hdj, hdk⟩ := halfShort_relay_off_dest hn W Fs Cr r hI hG hAt hoff
  have hR := hG.radius_pos
  have hLreg : c - (R / 3) • v ∈ halfShortRelayRegion c v R side := by
    refine ⟨?_, Or.inr rfl⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hG.unit_axis, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hdi⟩
  -- the short mover: position
  · rcases hsrs_event hT r s i with ⟨hp, -⟩ | ⟨-, hp⟩
    · rw [hp]; exact hAt.short_pos
    · exact (halfShort_relay_short_segment hAt.short_pos hAt.short_pending hp).1
  -- the short mover: pending point
  · rcases hsrs_event hT r s i with ⟨-, D, hD, hp⟩ | ⟨hp, -⟩
    · rw [hdi, Set.mem_singleton_iff] at hD
      subst hD
      exact (halfShort_relay_short_segment hAt.short_pos hLreg hp).1
    · rw [hp]; exact hAt.short_pending
  -- the short mover: arrival forces the pending point
  · intro hon
    rcases hsrs_event hT r s i with ⟨hp, -⟩ | ⟨hq, hp⟩
    · exact absurd (hp ▸ hon) hoff
    · rw [hq]
      exact (halfShort_relay_short_segment hAt.short_pos hAt.short_pending hp).2 hoff hon
  -- the positive mover: position
  · rcases hsrs_event hT r s j with ⟨hp, -⟩ | ⟨-, hp⟩
    · rw [hp]; exact hAt.positive_pos
    · have hconv := convex_segment (𝕜 := ℝ) (c + a • v) (c + (min a (R / 3)) • v)
      have hq := hconv.segment_subset hAt.positive_pos (right_mem_segment _ _ _)
        hAt.positive_pending
      exact hconv.segment_subset hAt.positive_pos hq hp
  -- the positive mover: pending point
  · rcases hsrs_event hT r s j with ⟨hp, D, hD, hq⟩ | ⟨hq, hp⟩
    · rw [hp]
      exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment _ _ _) (hdj hD) hq
    · rw [hq]
      exact hsrs_ordered hAt.positive_pending hp
  -- every fixed robot
  · intro k hki hkj
    obtain ⟨hxk, hpk⟩ := hAt.fixed k hki hkj
    rcases hsrs_event hT r s k with ⟨hp, D, hD, hq⟩ | ⟨hq, hp⟩
    · rw [hdk k hki hkj, Set.mem_singleton_iff] at hD
      rw [hD, segment_same, Set.mem_singleton_iff] at hq
      exact ⟨hp.trans hxk, hq.trans hp.symm⟩
    · rw [hpk, segment_same, Set.mem_singleton_iff] at hp
      exact ⟨hp.trans hxk, by rw [hq, hpk, hp]⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
