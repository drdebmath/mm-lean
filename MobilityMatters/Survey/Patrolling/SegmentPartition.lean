module

public import MobilityMatters.Survey.Patrolling.SegmentSweep

@[expose] public section

/-!
# The partition strategy on the generated segment model

[Czyzowicz2011Patrolling, Proposition 1]: the **partition** strategy A1 cuts the segment into
`k` pieces of lengths proportional to the speeds, `L v_i / Σ v_j`, and robot `i` sweeps its
own piece back and forth at its full speed; the idle time is `2L / Σ v_i`, for every team.

The motion is the hand-written `partitionTraj` of `Survey/Patrolling.lean`, on the
`SegmentWorld` whose speeds are rescaled to `2L v_i / S` (`S = Σ v_i`, so that the world's
fence `Σ (2L v_i / S) / 2` is the instance's length `L`), run at the time scale `S / 2L`: robot
`i` then moves at its own speed `v_i`, and every unit window of the rescaled time is a window
of length `2L / S` of the real time.  The robots start on their own pieces, which the
patrolling models allow since G-P1 (`assemblePatrol`, 12 Nov 2026).

This proves the row `obligation_Czyzowicz2011Patrolling_segment_0` exactly as generated (G-P2).
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.SegmentPartition

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Survey.Patrolling.SegmentSweep
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The sum of the speeds of the first `k` robots. -/
def spdSum (k : ℕ) (spd : ℕ → ℝ) : ℝ := ∑ i : Fin k, spd i

lemma spdSum_pos {k : ℕ} (hk : 0 < k) {spd : ℕ → ℝ} (h : ∀ i, 0 < spd i) : 0 < spdSum k spd :=
  Finset.sum_pos (fun i _ => h i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- The hand-written segment world of length `L` whose speeds are `2L v_i / S`. -/
def scaledWorld (k : ℕ) (L : ℝ) (spd : ℕ → ℝ) (h : 0 < L ∧ 0 < k ∧ ∀ i, 0 < spd i) :
    Patrolling.SegmentWorld k where
  len := L
  speeds i := 2 * L * spd i / spdSum k spd
  speed_pos i := by
    have := spdSum_pos h.2.1 h.2.2
    have := h.2.2 i
    have := h.1
    positivity
  reachable := by
    have hS := spdSum_pos h.2.1 h.2.2
    have : ∑ i : Fin k, 2 * L * spd i / spdSum k spd = 2 * L := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change 2 * L * spdSum k spd / spdSum k spd = 2 * L
      field_simp
    rw [this]
    ring

/-- Robot `i` of the partition strategy on the instance `w`, in the plane. -/
def partPos (k : ℕ) (w : SearchInstance) (i : Fin k) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if h : 0 < w.len ∧ 0 < k ∧ ∀ i, 0 < w.speeds i then
    !₂[Patrolling.partitionTraj (scaledWorld k w.len w.speeds h) i
        (t * spdSum k w.speeds / (2 * w.len)), 0]
  else !₂[0, 0]

/-- The idle time the partition strategy of `k` robots claims: `2L / Σ_{i<k} v_i`. -/
def partBound (k : ℕ) (L : ℝ) (_k' : ℕ) (spd : ℕ → ℝ) : ℝ :=
  if 0 < L then 2 * L / spdSum k spd else 0

def partStrategy (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ w _ i t := partPos k w i t
  T := 0
  fenceBound := partBound k
  reports w i t := if partPos k w i t = w.hidden then some w.hidden else none

lemma partPos_mem {k : ℕ} {w : SearchInstance} (hL0 : 0 ≤ w.len) (i : Fin k) (t : ℝ) :
    partPos k w i t ∈ segmentPlane w.len := by
  unfold partPos
  split_ifs with h
  · have hm := Patrolling.piece_subset_segment (scaledWorld k w.len w.speeds h) i
      (Patrolling.partitionTraj_mem_piece (scaledWorld k w.len w.speeds h) i
        (t * spdSum k w.speeds / (2 * w.len)))
    simp only [Segment, Set.mem_Icc] at hm
    exact ⟨by simp, by simpa using hm.1, by simp; exact hm.2⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [hL0]

lemma partPos_of {k : ℕ} {w : SearchInstance} (h : 0 < w.len ∧ 0 < k ∧ ∀ i, 0 < w.speeds i)
    (i : Fin k) (t : ℝ) :
    partPos k w i t = !₂[Patrolling.partitionTraj (scaledWorld k w.len w.speeds h) i
        (t * spdSum k w.speeds / (2 * w.len)), 0] := by
  unfold partPos
  split_ifs
  rfl

lemma partPos_of_not {k : ℕ} {w : SearchInstance}
    (hnot : ¬ (0 < w.len ∧ 0 < k ∧ ∀ i, 0 < w.speeds i)) (i : Fin k) (t : ℝ) :
    partPos k w i t = !₂[0, 0] := by
  unfold partPos
  split_ifs
  rfl

lemma partPos_speed {k : ℕ} (hk : 0 < k) {w : SearchInstance} (hpos : ∀ i, 0 < w.speeds i)
    (i : Fin k) : SpeedBounded (w.speeds i) (partPos k w i) := by
  intro s t hs hst
  by_cases hL : 0 < w.len
  · have h : 0 < w.len ∧ 0 < k ∧ ∀ i, 0 < w.speeds i := ⟨hL, hk, hpos⟩
    rw [partPos_of h, partPos_of h, SegmentSweep.dist_axis]
    set c : ℝ := spdSum k w.speeds / (2 * w.len) with hc
    have hS := spdSum_pos hk hpos
    have hcpos : 0 < c := by positivity
    have hsc : s * spdSum k w.speeds / (2 * w.len) = s * c := by rw [hc]; ring
    have htc : t * spdSum k w.speeds / (2 * w.len) = t * c := by rw [hc]; ring
    rw [hsc, htc]
    have hb := Patrolling.partitionTraj_speedBounded (scaledWorld k w.len w.speeds h) i (s * c)
      (t * c) (mul_nonneg hs hcpos.le) (mul_le_mul_of_nonneg_right hst hcpos.le)
    rw [Real.dist_eq] at hb
    have hspeed : (scaledWorld k w.len w.speeds h).speeds i * (t * c - s * c) =
        w.speeds i * (t - s) := by
      change 2 * w.len * w.speeds i / spdSum k w.speeds * (t * c - s * c) = _
      rw [hc]
      field_simp
    linarith
  · have hnot : ¬ (0 < w.len ∧ 0 < k ∧ ∀ i, 0 < w.speeds i) := fun h => hL h.1
    rw [partPos_of_not hnot, partPos_of_not hnot, dist_self]
    exact mul_nonneg (hpos i).le (sub_nonneg.mpr hst)

theorem part_patrolAdmissible {k : ℕ} (hk : 1 ≤ k) :
    Compose.Admissible Models.parts_segment (partStrategy k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · intro w hw _ i
    have hdom := segment_domain hw
    rw [hdom.2.1, hdom.1]
    exact partPos_mem (le_trans hdom.2.2.2.1 hdom.2.2.2.2) i 0
  · intro w hw
    have hpos := segment_speeds_pos hw
    exact ⟨fun i => hpos i.val, fun i => partPos_speed hk hpos i⟩
  · intro w hw _ i t _
    have hdom := segment_domain hw
    rw [hdom.1]
    exact partPos_mem (le_trans hdom.2.2.2.1 hdom.2.2.2.2) i t
  · intro w w' _ _
    unfold Compose.CommOk
    intro hshape r i s hne
    exfalso
    apply hne
    rcases hshape with ⟨_, _, _, _, _, _, _, _, _, hlen, _, _, _, _, hspeeds_eq⟩
    simp only [partStrategy, partPos]
    rw [hlen, hspeeds_eq]
  · intro w _
    intro i
    refine ⟨fun t ht => ?_, fun t y hy => ?_⟩
    · change partPos k w i t = w.hidden at ht
      simp only [partStrategy, ht, ↓reduceIte]
    · simp only [partStrategy] at hy
      split_ifs at hy with hcond
      exact (Option.some_injective _ hy).symm
  · intro _ w _ _ _ _
    rfl
  · intro heq
    cases heq

def partAlg (k : ℕ) (hk : 1 ≤ k) : Models.model_segment.Algo :=
  ⟨partStrategy k, part_patrolAdmissible hk⟩

/-- **The partition strategy patrols every segment**, with idle time `2L / Σ_{i<k} v_i`. -/
theorem part_solves {k : ℕ} (hk : 1 ≤ k) (w : Models.model_segment.World) :
    Models.model_segment.Solves (partAlg k hk) w := by
  have hpos := segment_speeds_pos w.2
  have hdom := segment_domain w.2
  have hL0 : 0 ≤ w.1.len := le_trans hdom.2.2.2.1 hdom.2.2.2.2
  have hfence : w.1.fence = segmentPlane w.1.len := by rw [hdom.2.1, hdom.1]
  have hk0 : 0 < k := hk
  have hboth :
      (∀ (r : Fin k → ℝ) (i : Fin k), TwoWayMovement w.1.domain (partPos k w.1 i)) ∧
        Idle (fun i : Fin k => partPos k w.1 i) w.1.fence
          (partBound k w.1.len w.1.k w.1.speeds) := by
    refine ⟨fun _ i t _ => ?_, ?_⟩
    · rw [hdom.1]
      exact partPos_mem hL0 i t
    rw [hfence]
    rcases hL0.lt_or_eq with hL | hL
    · have h : 0 < w.1.len ∧ 0 < k ∧ ∀ i, 0 < w.1.speeds i := ⟨hL, hk0, hpos⟩
      have hS := spdSum_pos hk0 hpos
      set c : ℝ := spdSum k w.1.speeds / (2 * w.1.len) with hc
      have hcpos : 0 < c := by positivity
      have hb : partBound k w.1.len w.1.k w.1.speeds = 1 / c := by
        simp only [partBound, hL, ↓reduceIte, hc]
        field_simp
      rw [hb]
      intro y hy s hs
      have hy0 : y 0 ∈ Segment (scaledWorld k w.1.len w.1.speeds h).len := ⟨hy.2.1, hy.2.2⟩
      obtain ⟨i, t', ht', hti⟩ := Patrolling.partition_idle (scaledWorld k w.1.len w.1.speeds h)
        hk0 (y 0) hy0 (s * c) (mul_nonneg hs hcpos.le)
      refine ⟨i, t' / c, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hcpos]; exact ht'.1
      · rw [div_le_iff₀ hcpos]
        have : (s + 1 / c) * c = s * c + 1 := by field_simp
        rw [this]; exact ht'.2
      · show partPos k w.1 i (t' / c) = y
        rw [partPos_of h]
        have harg : t' / c * spdSum k w.1.speeds / (2 * w.1.len) = t' := by
          rw [hc]; field_simp
        rw [harg, hti]
        exact (eq_axis hy.1).symm
    · have hnot : ¬ (0 < w.1.len ∧ 0 < k ∧ ∀ i, 0 < w.1.speeds i) := fun h => by
        rw [← hL] at h; exact lt_irrefl 0 h.1
      have hb : partBound k w.1.len w.1.k w.1.speeds = 0 := by
        simp [partBound, ← hL]
      rw [hb]
      intro y hy s _
      have hy0 : y 0 = 0 := le_antisymm (hL ▸ hy.2.2) hy.2.1
      refine ⟨⟨0, hk0⟩, s, ⟨le_rfl, by linarith⟩, ?_⟩
      show partPos k w.1 ⟨0, hk0⟩ s = y
      rw [partPos_of_not hnot, eq_axis hy.1, hy0]
  exact hboth

/-- A unit segment with `k` robots of speed `1`. -/
def unitSegmentK (k : ℕ) : SearchInstance :=
  { unitSegment with k := k }

theorem unitSegmentK_wellFormed {k : ℕ} (hk : 1 ≤ k) :
    Compose.WellFormed Models.parts_segment (unitSegmentK k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · show Problems.OneExit (unitSegmentK k).exits
    simp [unitSegmentK, unitSegment, Problems.OneExit]
  · refine ⟨rfl, rfl, ?_⟩
    simp [unitSegmentK, unitSegment, segmentPlane]
  · exact hk
  · exact hk
  · simp [unitSegmentK, unitSegment, Models.parts_segment]
  · exact Model.Speeds.Distinct.admitsUnit _ trivial
  · exact (Family.Patrolling.Goal.weightOk_iff _).2 trivial

/-- **Row `obligation_Czyzowicz2011Patrolling_segment_0`**, exactly as generated (G-P2):
[Czyzowicz2011Patrolling, Proposition 1], for every team `k ≥ 1`: the partition strategy of `k`
robots patrols every segment it admits with idle time at most `2L / Σ_{i<k} v_i`. -/
theorem obligation_Czyzowicz2011Patrolling_segment_0 :
    Claims.patrolling.obligation_Czyzowicz2011Patrolling_segment_0 Models.model_segment
      Models.model_segment_assumptions := by
  intro k hk
  refine ⟨partAlg k hk, fun _ => rfl, trivial, trivial,
    ⟨⟨unitSegmentK k, unitSegmentK_wellFormed hk⟩, rfl, trivial⟩, ?_⟩
  intro w hadm _
  refine ⟨part_solves hk w, ?_⟩
  have hwk : w.1.k = k := hadm
  have hcost : Models.model_segment.cost (partAlg k hk) w =
      partBound k w.1.len w.1.k w.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  change partBound k w.1.len w.1.k w.1.speeds ≤
    2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i
  rw [hwk, ← Fin.sum_univ_eq_sum_range]
  unfold partBound
  split_ifs with hL
  · rfl
  · have hdom := segment_domain w.2
    have hL0 : w.1.len = 0 :=
      le_antisymm (not_lt.mp hL) (le_trans hdom.2.2.2.1 hdom.2.2.2.2)
    rw [hL0]
    simp

end MobilityMatters.Survey.Patrolling.SegmentPartition
