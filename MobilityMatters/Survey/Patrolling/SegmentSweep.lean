module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Patrolling
public import MobilityMatters.Survey.Patrolling.Models.Segment
public import MobilityMatters.Formalization.Claims.Patrolling.Segment
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Segment

@[expose] public section

/-!
# One robot sweeping an open fence

The generated segment obligations of `patrolling` are `Claim` with every bound `finite`.
This file supplies a solver for them on the generated `model_segment`: one robot sweeps
the segment `[0, L]` back and forth at its own speed `v₀`.  Its position at time `t` is the
tent wave `2L · triWave ((x₀ - v₀ t) / 2L)` (`triWave` of `Survey/Patrolling.lean`): it is
`x₀` at time `0`, it moves at speed `v₀`, it stays in `[0, L]`, and in every window of
length `2L / v₀` its argument runs over an interval of length `1`, so it passes every point
of the segment.  The idle time is `2L / v₀` (the partition strategy with one robot), and `0`
on the degenerate segment of length `0`.

The survey's ratios (partition optimal for `k = 2, 3`, `25/24`, `4/3`, `→ 2`) are not in the
generated statements; discharging them is `PROVED (WEAKENED)`.
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.SegmentSweep

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-! ## The sweep -/

/-- The abscissa of the sweeping robot. -/
def sweepPos (L v x₀ t : ℝ) : ℝ :=
  if 0 < L ∧ 0 < v then 2 * L * Patrolling.triWave ((x₀ - v * t) / (2 * L)) else x₀

/-- The sweeping robot in the plane, on the axis of the segment. -/
def sweep (L v : ℝ) (start : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sweepPos L v (start 0) t, 0]

/-- Idle time claimed for fence length `L` and speed `spd 0`; the team is not read. -/
def sweepBound (L : ℝ) (_k : ℕ) (spd : ℕ → ℝ) : ℝ :=
  if 0 < L ∧ 0 < spd 0 then 2 * L / spd 0 else 0

lemma dist_axis (a b : ℝ) :
    dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma sweepPos_mem {L v x₀ : ℝ} (hx0 : 0 ≤ x₀) (hxL : x₀ ≤ L) (t : ℝ) :
    0 ≤ sweepPos L v x₀ t ∧ sweepPos L v x₀ t ≤ L := by
  unfold sweepPos
  split_ifs with h
  · have h0 := Patrolling.triWave_nonneg ((x₀ - v * t) / (2 * L))
    have h1 := Patrolling.triWave_le_half ((x₀ - v * t) / (2 * L))
    have hL := h.1
    constructor <;> nlinarith
  · exact ⟨hx0, hxL⟩

lemma sweepPos_zero {L v x₀ : ℝ} (hx0 : 0 ≤ x₀) (hxL : x₀ ≤ L) : sweepPos L v x₀ 0 = x₀ := by
  unfold sweepPos
  split_ifs with h
  · have hL := h.1
    have hd0 : 0 ≤ x₀ / (2 * L) := by positivity
    have hd1 : x₀ / (2 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have := Patrolling.triWave_add_intCast 0 (x₀ / (2 * L)) hd0 hd1
    simp only [Int.cast_zero, zero_add] at this
    rw [mul_zero, sub_zero, this]
    field_simp
  · rfl

lemma sweepPos_lip {L v : ℝ} (hv : 0 ≤ v) (x₀ s t : ℝ) :
    |sweepPos L v x₀ s - sweepPos L v x₀ t| ≤ v * |s - t| := by
  unfold sweepPos
  split_ifs with h
  · have hL := h.1
    have hlip := Patrolling.triWave_lipschitz ((x₀ - v * t) / (2 * L)) ((x₀ - v * s) / (2 * L))
    have hdiff : (x₀ - v * s) / (2 * L) - (x₀ - v * t) / (2 * L) = v * (t - s) / (2 * L) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg hv, abs_of_pos (by positivity : (0:ℝ) < 2 * L)]
      at hlip
    have h2L : (0 : ℝ) < 2 * L := by positivity
    have : |2 * L * Patrolling.triWave ((x₀ - v * s) / (2 * L)) -
        2 * L * Patrolling.triWave ((x₀ - v * t) / (2 * L))| =
        2 * L * |Patrolling.triWave ((x₀ - v * s) / (2 * L)) -
          Patrolling.triWave ((x₀ - v * t) / (2 * L))| := by
      rw [← mul_sub, abs_mul, abs_of_pos h2L]
    rw [this, abs_sub_comm s t]
    calc 2 * L * |_ - _| ≤ 2 * L * (v * |t - s| / (2 * L)) :=
          mul_le_mul_of_nonneg_left hlip h2L.le
      _ = v * |t - s| := by field_simp
  · simp only [sub_self, abs_zero]
    exact mul_nonneg hv (abs_nonneg _)

lemma sweep_speed {L v : ℝ} (hv : 0 ≤ v) (start : EuclideanSpace ℝ (Fin 2)) :
    SpeedBounded v (sweep L v start) := by
  intro s t _ hst
  unfold sweep
  rw [dist_axis]
  have := sweepPos_lip (L := L) hv (start 0) s t
  rw [abs_of_nonpos (sub_nonpos.mpr hst)] at this
  linarith

lemma mem_segmentPlane {L : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ segmentPlane L ↔ p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ L := Iff.rfl

lemma eq_axis {p : EuclideanSpace ℝ (Fin 2)} (h : p 1 = 0) : p = !₂[p 0, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [h]

lemma sweep_mem {L v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hs : start ∈ segmentPlane L)
    (t : ℝ) : sweep L v start t ∈ segmentPlane L := by
  have h := sweepPos_mem (v := v) hs.2.1 hs.2.2 t
  refine ⟨?_, ?_, ?_⟩ <;> simp [sweep, h.1, h.2]

lemma sweep_zero {L v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hs : start ∈ segmentPlane L) :
    sweep L v start 0 = start := by
  unfold sweep
  rw [sweepPos_zero hs.2.1 hs.2.2]
  exact (eq_axis hs.1).symm

lemma sweep_idle {L v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hs : start ∈ segmentPlane L)
    (hv : 0 < v) :
    Idle (fun _ : Fin 1 => sweep L v start) (segmentPlane L) (sweepBound L 1 (fun _ => v)) := by
  have hL0 : 0 ≤ L := le_trans hs.2.1 hs.2.2
  intro y hy s _
  rcases hL0.lt_or_eq with hL | hL
  · have hcond : 0 < L ∧ 0 < v := ⟨hL, hv⟩
    have hbound : sweepBound L 1 (fun _ => v) = 2 * L / v := by simp [sweepBound, hcond]
    rw [hbound]
    have h2L : (0 : ℝ) < 2 * L := by positivity
    set x₀ := start 0
    set d : ℝ := y 0 / (2 * L)
    have hd0 : 0 ≤ d := div_nonneg hy.2.1 h2L.le
    have hd1 : d ≤ 1 / 2 := by
      rw [div_le_iff₀ h2L]; linarith [hy.2.2]
    obtain ⟨u, hu, hwu⟩ := Patrolling.exists_triWave_eq d ((x₀ - v * s) / (2 * L) - 1) hd0 hd1
    refine ⟨0, (x₀ - 2 * L * u) / v, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hv]
      have := hu.2
      have h' : u * (2 * L) ≤ x₀ - v * s := by
        have := mul_le_mul_of_nonneg_right this h2L.le
        rw [show ((x₀ - v * s) / (2 * L) - 1 + 1) * (2 * L) = x₀ - v * s by field_simp; ring]
          at this
        exact this
      nlinarith
    · rw [div_le_iff₀ hv]
      have := hu.1
      have h' : x₀ - v * s - 2 * L ≤ u * (2 * L) := by
        have := mul_le_mul_of_nonneg_right this h2L.le
        rw [show ((x₀ - v * s) / (2 * L) - 1) * (2 * L) = x₀ - v * s - 2 * L by field_simp]
          at this
        exact this
      have : (s + 2 * L / v) * v = s * v + 2 * L := by field_simp
      nlinarith
    · show sweep L v start ((x₀ - 2 * L * u) / v) = y
      have harg : (x₀ - v * ((x₀ - 2 * L * u) / v)) / (2 * L) = u := by
        field_simp; ring
      unfold sweep sweepPos
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rw [harg, hwu]
      rw [eq_axis hy.1]
      congr 1
      simp only [d]
      field_simp
  · subst hL
    have hbound : sweepBound 0 1 (fun _ => v) = 0 := by simp [sweepBound]
    rw [hbound]
    refine ⟨0, s, ⟨le_rfl, by linarith⟩, ?_⟩
    have hy0 : y 0 = 0 := le_antisymm hy.2.2 hy.2.1
    have hs0 : start 0 = 0 := le_antisymm hs.2.2 hs.2.1
    show sweep 0 v start s = y
    have hnot : ¬ (0 < (0 : ℝ) ∧ 0 < v) := by simp
    simp only [sweep, sweepPos, hnot, ↓reduceIte]
    rw [eq_axis hy.1, hs0, hy0]

/-! ## The strategy -/

def sweepStrategy : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ w _ _ t := sweep w.len (w.speeds 0) w.start t
  T := 0
  fenceBound := sweepBound
  reports w _ t :=
    if sweep w.len (w.speeds 0) w.start t = w.hidden then some w.hidden else none

lemma segment_domain {w : SearchInstance} (hw : Compose.WellFormed Models.parts_segment w) :
    w.domain = segmentPlane w.len ∧ w.fence = w.domain ∧ w.start ∈ segmentPlane w.len := by
  have hdom : w.domain = segmentPlane w.len ∧ w.fence = w.domain ∧ w.start ∈ w.domain :=
    hw.2.2.1
  refine ⟨hdom.1, hdom.2.1, ?_⟩
  simpa [hdom.1] using hdom.2.2

lemma segment_speeds_pos {w : SearchInstance} (hw : Compose.WellFormed Models.parts_segment w) :
    ∀ i, 0 < w.speeds i :=
  hw.2.2.2.2.2.2.1.1

/-- **The sweep starts at the start of the instance** (the common start; the start condition of
the model is the patrolling one, which it implies on a fence, `sweep_admissible`). -/
theorem sweep_start (w : SearchInstance) (hw : Compose.WellFormed Models.parts_segment w) :
    Assumptions.Goal.commonStart sweepStrategy w := by
  intro _ _
  simpa [sweepStrategy] using sweep_zero (v := w.speeds 0) (segment_domain hw).2.2

theorem sweep_admissible : Compose.Admissible Models.parts_segment sweepStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_rfl
  · intro w hw
    have hd := segment_domain hw
    exact Family.Patrolling.Goal.acceptsCommonStart _ w (by rw [hd.2.1, hd.1]; exact hd.2.2)
      (sweep_start w hw)
  · intro w hw
    have hpos := segment_speeds_pos hw
    refine ⟨fun i => hpos i.val, fun i => ?_⟩
    fin_cases i
    simpa [sweepStrategy] using sweep_speed (L := w.len) (hpos 0).le w.start
  · intro w hw _ _ t _
    have hdom := segment_domain hw
    rw [hdom.1]
    simpa [sweepStrategy] using sweep_mem (v := w.speeds 0) hdom.2.2 t
  · intro w w' _ _
    unfold Compose.CommOk
    intro hshape r i s hne
    exfalso
    apply hne
    rcases hshape with ⟨_, _, _, _, hstart, _, _, _, _, hlen, _, _, _, _, hspeeds_eq⟩
    simp only [sweepStrategy]
    rw [hlen, hstart, hspeeds_eq]
  · intro w _
    intro i
    refine ⟨fun t ht => ?_, fun t y hy => ?_⟩
    · change sweep w.len (w.speeds 0) w.start t = w.hidden at ht
      simp only [sweepStrategy, ht, ↓reduceIte]
    · simp only [sweepStrategy] at hy
      split_ifs at hy with hcond
      exact (Option.some_injective _ hy).symm
  · intro _ w _ _ _ _
    rfl
  · intro heq
    cases heq

def sweepAlg : Models.model_segment.Algo :=
  ⟨sweepStrategy, sweep_admissible⟩

theorem segment_solves (w : Models.model_segment.World) :
    Models.model_segment.Solves sweepAlg w := by
  have hpos := segment_speeds_pos w.2
  have hdom := segment_domain w.2
  have htwo : ∀ (r : Fin 1 → ℝ) (i : Fin 1),
      TwoWayMovement w.1.domain (sweepStrategy.γ w.1 r i) := by
    intro r i t _
    rw [hdom.1]
    exact sweep_mem (v := w.1.speeds 0) hdom.2.2 t
  have hidle := sweep_idle hdom.2.2 (hpos 0)
  have hfence : w.1.fence = segmentPlane w.1.len := by rw [hdom.2.1, hdom.1]
  have hboth :
      (∀ (r : Fin 1 → ℝ) (i : Fin 1),
          TwoWayMovement w.1.domain (sweepStrategy.γ w.1 r i)) ∧
        Idle (sweepStrategy.γ w.1 sweepStrategy.coins) w.1.fence
          (sweepBound w.1.len w.1.k w.1.speeds) :=
    ⟨htwo, by simpa [sweepStrategy, hfence, sweepBound] using hidle⟩
  exact hboth

/-! ## A unit segment -/

def unitSegment : SearchInstance where
  k := 1
  carrySpeed := 0
  hidden := !₂[0, 0]
  exits := {!₂[0, 0]}
  domain := segmentPlane 1
  start := !₂[0, 0]
  fence := segmentPlane 1
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 1
  faulty := ∅
  crashed := 0
  weight := 1
  speeds := fun _ => 1

theorem unitSegment_wellFormed : Compose.WellFormed Models.parts_segment unitSegment := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_rfl
  · show Problems.OneExit unitSegment.exits
    simp [unitSegment, Problems.OneExit]
  · refine ⟨rfl, rfl, ?_⟩
    simp [unitSegment, segmentPlane]
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · simp [unitSegment, Models.parts_segment]
  · exact Model.Speeds.Distinct.admitsUnit _ trivial
  · exact (Family.Patrolling.Goal.weightOk_iff _).2 trivial

/-! ## The generated finite claims

The row `obligation_Czyzowicz2011Patrolling_segment_0` carries the partition's idle time since
G-P2 (12 Nov 2026); it is proved in `SegmentPartition.lean`. The rows `_1` to `_4` were plain
`Claim ... finite` rows that the sweep met trivially; hub task 304 (ruling of 19 Nov 2026) restated
`_1` as the per-team lower bound of [Kawamura2015Fence] and recorded `_2` to `_4` as NOT STATED, so
their trivial proofs were removed here (coordinator 2b, 23 Nov 2026). -/

end MobilityMatters.Survey.Patrolling.SegmentSweep
