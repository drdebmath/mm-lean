module

public import MobilityMatters.Specs.Search
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Patrolling.Circle
public import MobilityMatters.Formalization.Claims.Patrolling.GraphFaulty
public import MobilityMatters.Formalization.Claims.Patrolling.Segment

@[expose] public section

/-!
# Patrolling

Robots move forever along a **fence** so that no point of the fence stays unvisited for
long.  The **idle time** of a **schedule** (the motion of every robot over all time,
fixed in advance) is the largest length of a time interval during which some point of the
fence is not visited; equivalently, fixing the idle time to `1`, we ask for the longest
fence that can be patrolled.

The survey's family `patrolling` has three variants, and this file gives each of them a
concrete model over the components of `MobilityMatters.Search`:

| variant | fence | speeds | faults | the model |
|---|---|---|---|---|
| `segment` | `Search.Segment ℓ = [0, ℓ]` | distinct | none | `model_segment` |
| `circle` | `Search.Circle ℓ = ℝ / ℓℤ` | distinct | none | `model_circle` |
| `graph_faulty` | the edges of a graph | equal | crash | `model_graph_faulty` |

Each model carries the survey's own assumptions for its variant
(`Claims.patrolling.assumptions_segment`, `..._circle`, `..._graph_faulty`), so that an
obligation about one variant can never be used for another.

**What is proved here.**  The **partition** strategy -- cut the fence into `k` **pieces**,
piece `i` of length `v i / 2`, and let robot `i` walk back and forth over its own piece
at full speed, forever -- is formalised for the open fence and for the closed fence, and
so is the theorem that it patrols the fence with idle time `1`: every point of the fence
is visited in every time window of length `1` (`Idle`).  This is the survey's
introductory result [Czyzowicz2011Patrolling]; the pieces of a circle are **arcs**.

**What is stated but not proved.**  The survey's *optimality* statements -- that
partition is optimal for `k = 2` and `k = 3`, that it is *not* optimal for `k = 6`
[Kawamura2015Fence], that on a circle the simple strategies can be beaten by a factor
`21/20` [Kawamura2020Simple], and the fault-tolerant bounds of
[Czyzowicz2017Patrolmen] -- are recorded as `stmt_` propositions, each with the reason
why it is not proved here.  They are statements about *optimal* schedules, i.e. about all
schedules at once, and they need arguments (a counting argument over the fence, or the
six-robot counterexample) that are not part of this formalisation.
-/

namespace MobilityMatters.Survey.Patrolling

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Specs

variable {k : ℕ}

/-! ## The triangle wave

A robot of maximum speed `v` that walks back and forth over a **piece** of the fence of
length `v/2` has, at time `t`, the normalised position `triWave t`: it goes from `0` to
`1/2` and back to `0`, with period `1` and speed `1`.  We model it as the distance from
`t` to the nearest integer, which is Lipschitz by construction. -/

section Triangle

/-- The **triangle wave**: the distance from the time `t` to the nearest integer.  It has
period `1`, takes the value `0` at the integers and `1/2` half-way between them, and grows
and shrinks with speed `1`. -/
noncomputable def triWave (t : ℝ) : ℝ := Metric.infDist t (Set.range fun n : ℤ => (n : ℝ))

theorem triWave_nonneg (t : ℝ) : 0 ≤ triWave t := Metric.infDist_nonneg

/-- The triangle wave never exceeds `1/2`: the nearest integer to `t` is within `1/2`. -/
theorem triWave_le_half (t : ℝ) : triWave t ≤ 1 / 2 := by
  unfold triWave
  have h1 : Metric.infDist t (Set.range fun n : ℤ => (n : ℝ)) ≤ dist t (⌊t + 1 / 2⌋ : ℝ) :=
    Metric.infDist_le_dist_of_mem ⟨⌊t + 1 / 2⌋, rfl⟩
  rw [Real.dist_eq] at h1
  have h2 : |t - (⌊t + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor
    · have := Int.floor_le (t + 1 / 2); linarith
    · have := Int.lt_floor_add_one (t + 1 / 2); linarith
  linarith

/-- The triangle wave has speed `1`: it never moves faster. -/
theorem triWave_lipschitz (s t : ℝ) : |triWave t - triWave s| ≤ |t - s| := by
  have h := Metric.lipschitz_infDist_pt (Set.range fun n : ℤ => (n : ℝ))
  have h' := h.dist_le_mul s t
  simp only [Real.dist_eq] at h'
  simpa [triWave, NNReal.coe_one, NNReal.coe_mul, mul_one, abs_sub_comm] using h'

/-- The triangle wave at the time `m + d`, for an integer `m` and `0 ≤ d ≤ 1/2`, is `d`:
the robot is at the `d`-th fraction of its piece. -/
theorem triWave_add_intCast (m : ℤ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    triWave ((m : ℝ) + d) = d := by
  have hsub : ((m : ℝ) + d) - (m : ℝ) = d := by ring
  have hle : Metric.infDist ((m : ℝ) + d) (Set.range fun n : ℤ => (n : ℝ))
      ≤ dist ((m : ℝ) + d) (m : ℝ) := Metric.infDist_le_dist_of_mem ⟨m, rfl⟩
  rw [Real.dist_eq, hsub, abs_of_nonneg hd0] at hle
  have hge : d ≤ Metric.infDist ((m : ℝ) + d) (Set.range fun n : ℤ => (n : ℝ)) := by
    refine (Metric.le_infDist (s := Set.range fun n : ℤ => (n : ℝ)) (Set.range_nonempty _)).2 ?_
    intro y hy
    obtain ⟨n, rfl⟩ := hy
    rw [Real.dist_eq]
    rcases lt_trichotomy n m with hlt | heq | hgt
    · -- `n < m`: the integer `n` is at least `1` below `m`
      have hcast : (n : ℝ) ≤ (m : ℝ) - 1 := by
        have hle' : n ≤ m - 1 := by omega
        simpa using (Int.cast_le.mpr hle')
      rw [abs_of_nonneg (by linarith)]
      linarith
    · -- `n = m`
      rw [heq, show ((m : ℝ) + d) - (m : ℝ) = d by ring, abs_of_nonneg hd0]
    · -- `n > m`: the integer `n` is at least `1` above `m`
      have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by
        have hle' : m + 1 ≤ n := by omega
        simpa using (Int.cast_le.mpr hle')
      rw [abs_of_neg (by linarith)]
      linarith [hd1]
  exact le_antisymm hle hge

/-- **The triangle wave visits every point of a piece once per period.**  For
`0 ≤ d ≤ 1/2` and any time `s`, there is a time `t` in the window `[s, s+1]` at which the
triangle wave is `d`. -/
theorem exists_triWave_eq (d s : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    ∃ t ∈ Set.Icc s (s + 1), triWave t = d := by
  have hle : (⌊s⌋ : ℤ) ≤ s := Int.floor_le s
  have hlt : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
  have hcast : ((⌊s⌋ + 1 : ℤ) : ℝ) = (⌊s⌋ : ℝ) + 1 := by rw [Int.cast_add, Int.cast_one]
  by_cases h : s - (⌊s⌋ : ℝ) ≤ d
  · refine ⟨(⌊s⌋ : ℝ) + d, ?_, triWave_add_intCast _ d hd0 hd1⟩
    constructor
    · have h2 : s - (⌊s⌋ : ℝ) + (⌊s⌋ : ℝ) ≤ d + (⌊s⌋ : ℝ) := add_le_add_left h _
      rw [sub_add_cancel] at h2
      rwa [add_comm] at h2
    · have hd2 : d ≤ 1 := le_trans hd1 (by norm_num)
      have h3 : (⌊s⌋ : ℝ) + d ≤ s + d := add_le_add_left hle d
      have h4 : s + d ≤ s + 1 := add_le_add_right hd2 s
      exact le_trans h3 h4
  · refine ⟨((⌊s⌋ + 1 : ℤ) : ℝ) + d, ?_, triWave_add_intCast _ d hd0 hd1⟩
    constructor
    · have h3 : (⌊s⌋ : ℝ) + 1 ≤ (⌊s⌋ : ℝ) + 1 + d := le_add_of_nonneg_right hd0
      have h4 : s < (⌊s⌋ : ℝ) + 1 + d := lt_of_lt_of_le hlt h3
      rw [hcast]
      exact le_of_lt h4
    · have h2 : d < s - (⌊s⌋ : ℝ) := lt_of_not_ge h
      have h3 : d + (⌊s⌋ : ℝ) < s := by
        have h3' : d + (⌊s⌋ : ℝ) < s - (⌊s⌋ : ℝ) + (⌊s⌋ : ℝ) := add_lt_add_left h2 _
        rwa [sub_add_cancel] at h3'
      have h3' : (⌊s⌋ : ℝ) + d < s := by rwa [add_comm] at h3
      have h4 : (⌊s⌋ : ℝ) + d + 1 < s + 1 := add_lt_add_left h3' 1
      rw [add_right_comm] at h4
      rw [hcast]
      exact le_of_lt h4

end Triangle

/-! ## The open fence: the segment variant

The **fence** is the segment `[0, ℓ]` (`Search.Segment`).  Every robot `i` has its own
maximum speed `v i` (`Search.DistinctSpeeds`), and the **schedule** is the motion of
every robot over all time, fixed in advance. -/

section Segment

variable {k : ℕ}

/-- An instance of the **open fence** family: a segment of length `len`, patrolled by `k`
robots with maximum speeds `speeds`.

The instance carries the survey's normalisation: the fence is the longest one that the
**partition** strategy can patrol with idle time `1`, namely of length
`(v₁ + ⋯ + v_k)/2`.  A shorter fence is patrolled by the same strategy with a smaller
idle time. -/
structure SegmentWorld (k : ℕ) where
  /-- the length of the fence -/
  len : ℝ
  /-- the maximum speed of every robot -/
  speeds : Fin k → ℝ
  /-- every robot has a positive maximum speed -/
  speed_pos : ∀ i, 0 < speeds i
  /-- the fence is the longest one the **partition** strategy patrols with idle time `1` -/
  reachable : len = (∑ i, speeds i) / 2

/-- **A segment of the family** (the inhabitation witness of the claims): every robot has the
speed `1`, and the fence is half the sum of the speeds. -/
noncomputable def SegmentWorld.unit (k : ℕ) : SegmentWorld k :=
  ⟨(∑ _i : Fin k, (1 : ℝ)) / 2, fun _ => 1, fun _ => one_pos, rfl⟩

/-- The `i`-th **breakpoint** of the partition: the point where the fence is cut before
the **piece** of robot `i`.  The pieces are proportional to the maximum speeds, so the
breakpoint after the first `i` robots is half the sum of their speeds. -/
noncomputable def breakpoint {k : ℕ} (w : SegmentWorld k) (i : Fin (k + 1)) : ℝ :=
  (∑ j : Fin k, if (j : ℕ) < i.val then w.speeds j else 0) / 2

theorem breakpoint_zero {k : ℕ} (w : SegmentWorld k) : breakpoint w ⟨0, by omega⟩ = 0 := by
  simp [breakpoint]

theorem breakpoint_last {k : ℕ} (w : SegmentWorld k) : breakpoint w ⟨k, by omega⟩ = w.len := by
  rw [breakpoint]
  have h : (∑ j : Fin k, if (j : ℕ) < k then w.speeds j else 0) = ∑ j, w.speeds j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℕ) < k := j.isLt
    simp [hj']
  rw [h]
  exact w.reachable.symm

theorem breakpoint_mono {k : ℕ} (w : SegmentWorld k) {i j : Fin (k + 1)} (h : i ≤ j) :
    breakpoint w i ≤ breakpoint w j := by
  have h2 : (∑ j' : Fin k, if (j' : ℕ) < i.val then w.speeds j' else 0)
      ≤ ∑ j' : Fin k, if (j' : ℕ) < j.val then w.speeds j' else 0 := by
    refine Finset.sum_le_sum fun j' hj' => ?_
    by_cases h1 : (j' : ℕ) < i.val
    · have h3 : (j' : ℕ) < j.val := by omega
      simp [h1, h3]
    · by_cases h3 : (j' : ℕ) < j.val
      · simp [h1, h3]
        exact (w.speed_pos j').le
      · simp [h1, h3]
  have h3 : (∑ j' : Fin k, if (j' : ℕ) < i.val then w.speeds j' else 0) / 2
      ≤ (∑ j' : Fin k, if (j' : ℕ) < j.val then w.speeds j' else 0) / 2 :=
    div_le_div_of_nonneg_right (G₀ := ℝ) h2 (by norm_num : (0:ℝ) ≤ 2)
  simpa only [breakpoint] using h3

/-- The **piece** of the fence that the partition strategy assigns to robot `i`: the
segment between two consecutive breakpoints, of length `v i / 2`. -/
noncomputable def piece {k : ℕ} (w : SegmentWorld k) (i : Fin k) : Set ℝ :=
  Set.Icc (breakpoint w ⟨i.val, by omega⟩) (breakpoint w ⟨i.val + 1, by omega⟩)

/-- The length of the **piece** of robot `i`: half of its maximum speed. -/
theorem pieceLen {k : ℕ} (w : SegmentWorld k) (i : Fin k) :
    breakpoint w ⟨i.val + 1, by omega⟩ - breakpoint w ⟨i.val, by omega⟩ = w.speeds i / 2 := by
  have key : (∑ j : Fin k, if (j : ℕ) < i.val + 1 then w.speeds j else 0)
      = (∑ j : Fin k, if (j : ℕ) < i.val then w.speeds j else 0)
        + ∑ j : Fin k, if (j : ℕ) = i.val then w.speeds j else 0 := by
    have hi : i.val < k := i.isLt
    have h1 : (∑ j : Fin k, if (j : ℕ) < i.val + 1 then w.speeds j else 0)
        = ∑ j : Fin k, ((if (j : ℕ) < i.val then w.speeds j else 0)
          + (if (j : ℕ) = i.val then w.speeds j else 0)) := by
      refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
        (f := fun j : Fin k => if (j : ℕ) < i.val + 1 then w.speeds j else 0)
        (g := fun j : Fin k => (if (j : ℕ) < i.val then w.speeds j else 0)
          + (if (j : ℕ) = i.val then w.speeds j else 0)) rfl ?_
      intro j hj
      by_cases h2 : (j : ℕ) < i.val
      · have h3 : ¬((j : ℕ) = i.val) := by omega
        have h4 : (j : ℕ) < i.val + 1 := by omega
        simp [h2, h3, h4]
      · by_cases h3 : (j : ℕ) = i.val
        · have h4 : (j : ℕ) < i.val + 1 := by omega
          simp [h3]
        · have h4 : ¬((j : ℕ) < i.val + 1) := by omega
          simp [h2, h3, h4]
    rw [h1, Finset.sum_add_distrib]
  have hone : (∑ j : Fin k, if (j : ℕ) = i.val then w.speeds j else 0) = w.speeds i := by
    have h : (∑ j : Fin k, if (j : ℕ) = i.val then w.speeds j else 0)
        = (if (i : ℕ) = i.val then w.speeds i else 0) := by
      refine Finset.sum_eq_single (s := Finset.univ)
        (f := fun j : Fin k => if (j : ℕ) = i.val then w.speeds j else 0) i ?_ (by simp)
      intro b hb hbi
      by_cases h2 : (b : ℕ) = i.val
      · exfalso
        exact hbi (Fin.ext_iff.mpr h2)
      · simp [h2]
    rw [h]
    simp
  unfold breakpoint
  rw [key, hone]
  ring

/-- The **partition** strategy [Czyzowicz2011Patrolling]: robot `i` walks back and forth
over its own **piece** of the fence, at its full speed, forever. -/
noncomputable def partitionTraj {k : ℕ} (w : SegmentWorld k) (i : Fin k) (t : ℝ) : ℝ :=
  breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t

/-- The partition strategy moves every robot at its own maximum speed. -/
theorem partitionTraj_speedBounded {k : ℕ} (w : SegmentWorld k) (i : Fin k) :
    SpeedBounded (w.speeds i) (partitionTraj w i) := by
  intro s t hs hst
  have h1 : |triWave s - triWave t| ≤ |s - t| := triWave_lipschitz t s
  have h2 : |partitionTraj w i s - partitionTraj w i t|
      = w.speeds i * |triWave s - triWave t| := by
    have key : partitionTraj w i s - partitionTraj w i t = w.speeds i * (triWave s - triWave t) := by
      simp only [partitionTraj]; ring
    rw [key, abs_mul, abs_of_nonneg (w.speed_pos i).le]
  rw [Real.dist_eq, h2]
  have h3 : w.speeds i * |triWave s - triWave t| ≤ w.speeds i * |s - t| :=
    mul_le_mul_of_nonneg_left h1 (w.speed_pos i).le
  have h4 : w.speeds i * |s - t| = w.speeds i * (t - s) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith

/-- The partition strategy keeps every robot on its own **piece** of the fence. -/
theorem partitionTraj_mem_piece {k : ℕ} (w : SegmentWorld k) (i : Fin k) (t : ℝ) :
    partitionTraj w i t ∈ piece w i := by
  have h1 : 0 ≤ triWave t := triWave_nonneg t
  have h2 : triWave t ≤ 1 / 2 := triWave_le_half t
  have h3 : 0 ≤ w.speeds i * triWave t := mul_nonneg (w.speed_pos i).le h1
  simp only [piece, Set.mem_Icc]
  constructor
  · have h4 : breakpoint w ⟨i.val, by omega⟩ ≤ breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t := by
      linarith
    simpa [partitionTraj] using h4
  · have h5 : w.speeds i * triWave t ≤ w.speeds i * (1 / 2) :=
      mul_le_mul_of_nonneg_left h2 (w.speed_pos i).le
    have h6 : breakpoint w ⟨i.val + 1, by omega⟩
        = breakpoint w ⟨i.val, by omega⟩ + w.speeds i * (1 / 2) := by
      linarith [pieceLen w i]
    have h7 : breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t
        ≤ breakpoint w ⟨i.val, by omega⟩ + w.speeds i * (1 / 2) := by linarith
    rw [h6]
    simpa [partitionTraj] using h7

end Segment

/-- The breakpoint at the far end of the fence: the fence ends where the last piece
ends. -/
theorem breakpoint_of_val {k : ℕ} (w : SegmentWorld k) (i : Fin (k + 1)) (h : i.val = k) :
    breakpoint w i = w.len := by
  have hi : i = ⟨k, by omega⟩ := Fin.ext_iff.mpr h
  rw [hi, breakpoint_last]

/-- **The pieces tile the fence.**  Every point of the fence lies in the **piece** of
some robot. -/
theorem exists_piece {k : ℕ} (w : SegmentWorld k) (hk : 0 < k) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ w.len) :
    ∃ i : Fin k, breakpoint w ⟨i.val, by omega⟩ ≤ x
      ∧ x ≤ breakpoint w ⟨i.val + 1, by omega⟩ := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) => breakpoint w i ≤ x
  have hSne : S.Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    show (⟨0, by omega⟩ : Fin (k + 1))
      ∈ Finset.univ.filter fun i : Fin (k + 1) => breakpoint w i ≤ x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [breakpoint_zero]
    exact hx0
  let m : Fin (k + 1) := S.max' hSne
  have hm : m ∈ S := Finset.max'_mem S hSne
  have hmax_le : breakpoint w m ≤ x := by
    have hm' : m ∈ Finset.univ.filter fun i : Fin (k + 1) => breakpoint w i ≤ x := hm
    exact (Finset.mem_filter.mp hm').2
  have hmax_le' : ∀ j ∈ S, j ≤ m := fun j hj => Finset.le_max' S j hj
  have hmv : m.val ≤ k := by
    have hm' : m ∈ Finset.univ.filter fun i : Fin (k + 1) => breakpoint w i ≤ x := hm
    have hm3 := (Finset.mem_filter.mp hm').1
    simp only [Finset.mem_univ] at hm3
    omega
  by_cases hlast : m.val = k
  · -- the point is the right end of the fence: it lies in the last piece
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · have hle : (k - 1 : ℕ) ≤ m.val := by omega
      have hmono : breakpoint w ⟨k - 1, by omega⟩ ≤ breakpoint w m :=
        breakpoint_mono w ((Fin.mk_le_mk).2 hle)
      linarith
    · have hidx : ((⟨k - 1, by omega⟩ : Fin k).val + 1 : ℕ) = k := by simp; omega
      have h3 : breakpoint w ⟨(⟨k - 1, by omega⟩ : Fin k).val + 1, by omega⟩ = w.len := by
        apply breakpoint_of_val
        exact hidx
      rw [h3]
      exact hx1
  · have hmv' : m.val < k := by omega
    refine ⟨⟨m.val, by omega⟩, ?_, ?_⟩
    · exact hmax_le
    · have hgt : breakpoint w ⟨m.val + 1, by omega⟩ > x := by
        by_contra hcon
        have hmem : ⟨m.val + 1, by omega⟩ ∈ S := by
          have hm' : ⟨m.val + 1, by omega⟩
              ∈ Finset.univ.filter fun i : Fin (k + 1) => breakpoint w i ≤ x := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact le_of_not_gt hcon
          exact hm'
        have hle := hmax_le' _ hmem
        have hle' : ((⟨m.val + 1, by omega⟩ : Fin (k + 1)).val : ℕ) ≤ m.val := Fin.mk_le_mk.mp hle
        have hval : ((⟨m.val + 1, by omega⟩ : Fin (k + 1)).val : ℕ) = m.val + 1 := rfl
        have hle'' : m.val + 1 ≤ m.val := by simp at hle'
        exact False.elim (absurd hle'' (by omega))
      exact hgt.le

/-- **The partition strategy patrols the fence with idle time `1`.**  Every point of the
fence is visited in every time window of length `1`: this is the survey's introductory
result [Czyzowicz2011Patrolling], the analysis of the **partition** strategy.

A round trip over the piece of robot `i` takes `2 · (v i / 2) / v i = 1` time units, so
every point of the piece is visited at least once in every unit of time. -/
theorem partition_idle {k : ℕ} (w : SegmentWorld k) (hk : 0 < k) :
    Idle (partitionTraj w) (Segment w.len) 1 := by
  intro x hx s hs
  obtain ⟨i, h1, h2⟩ := exists_piece w hk x hx.1 hx.2
  have hv : 0 < w.speeds i := w.speed_pos i
  set d : ℝ := (x - breakpoint w ⟨i.val, by omega⟩) / w.speeds i with hd
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact div_nonneg (sub_nonneg.mpr h1) hv.le
  have hd1 : d ≤ 1 / 2 := by
    have hle : x - breakpoint w ⟨i.val, by omega⟩ ≤ w.speeds i * (1 / 2) := by
      have h6 : breakpoint w ⟨i.val + 1, by omega⟩
          = breakpoint w ⟨i.val, by omega⟩ + w.speeds i * (1 / 2) := by
        linarith [pieceLen w i]
      linarith
    rw [hd, div_le_iff₀ hv]
    simpa [mul_comm] using hle
  obtain ⟨t, ht, htri⟩ := exists_triWave_eq d s hd0 hd1
  refine ⟨i, t, ht, ?_⟩
  have hmul : w.speeds i * d = x - breakpoint w ⟨i.val, by omega⟩ := by
    rw [hd, mul_div_cancel₀ _ (ne_of_gt hv)]
  simp only [partitionTraj]
  rw [htri, hmul]
  ring

/-- The **breakpoints** are never negative: they are sums of positive speeds. -/
theorem breakpoint_nonneg {k : ℕ} (w : SegmentWorld k) (i : Fin (k + 1)) : 0 ≤ breakpoint w i := by
  have h : (∑ j : Fin k, if (j : ℕ) < i.val then w.speeds j else 0) ≥ 0 := by
    refine Finset.sum_nonneg fun j hj => ?_
    by_cases hj' : (j : ℕ) < i.val
    · simp [hj', (w.speed_pos j).le]
    · simp [hj']
  unfold breakpoint
  exact div_nonneg h (by norm_num)

/-- Every **piece** of the partition lies in the fence. -/
theorem piece_subset_segment {k : ℕ} (w : SegmentWorld k) (i : Fin k) :
    piece w i ⊆ Segment w.len := by
  intro x hx
  simp only [piece, Set.mem_Icc] at hx
  simp only [Segment, Set.mem_Icc]
  constructor
  · exact le_trans (breakpoint_nonneg w _) hx.1
  · have hle : (i.val + 1 : ℕ) ≤ k := by omega
    have hmono : breakpoint w ⟨i.val + 1, by omega⟩ ≤ breakpoint w ⟨k, by omega⟩ :=
      breakpoint_mono w ((Fin.mk_le_mk).2 hle)
    rw [breakpoint_last] at hmono
    exact hx.2.trans hmono

/-- The **idle time** of a schedule, in whole time units: the least `n ≥ 1` such that
every point of the fence is visited in every time window of length `n`; `0` when the
schedule does not patrol the fence at all.  This is the measure of the survey, rounded up
to whole time units. -/
noncomputable def idleUnits {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (γ : Fin k → ℝ → X) (fence : Set X) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ Idle γ fence n then Nat.find h else 0

/-- A schedule that patrols the fence with idle time `1` has idle time `1`. -/
theorem idleUnits_eq_one {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (γ : Fin k → ℝ → X) (fence : Set X) (h : Idle γ fence 1) : idleUnits γ fence = 1 := by
  classical
  have h1 : Idle γ fence ((1 : ℕ) : ℝ) := by simpa only [Nat.cast_one] using h
  have hex : ∃ n : ℕ, 1 ≤ n ∧ Idle γ fence n := ⟨1, by simp, h1⟩
  rw [idleUnits, dite_eq_left hex]
  have hmin : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨by simp, h1⟩
  have hspec : 1 ≤ Nat.find hex ∧ Idle γ fence (Nat.find hex) := Nat.find_spec hex
  omega

/-- A **schedule** is admissible when every robot stays on the fence and moves at most
at its maximum speed. -/
def SegmentAdmissible {k : ℕ} (w : SegmentWorld k) (γ : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, SpeedBounded (w.speeds i) (γ i)) ∧ (∀ i t, γ i t ∈ Segment w.len)

/-- A **patrolling plan** is the rule that turns an instance into a schedule. -/
abbrev SegmentPlan (k : ℕ) := (w : SegmentWorld k) → (Fin k → ℝ → ℝ)

/-- The **partition plan**: the partition strategy, on every instance. -/
noncomputable def partitionPlan (k : ℕ) : SegmentPlan k := fun w i t => partitionTraj w i t

/-- The partition plan is admissible: every robot stays on the fence and moves at most at
its own maximum speed. -/
theorem partitionPlan_admissible {k : ℕ} (w : SegmentWorld k) :
    SegmentAdmissible w (partitionPlan k w) := by
  constructor
  · intro i
    exact partitionTraj_speedBounded w i
  · intro i t
    exact (piece_subset_segment w i) (partitionTraj_mem_piece w i t)

/-! ### The model of the segment family -/

/-- **The model of the segment family**, for the survey's variant "Open fence, distinct
speeds" of the problem "Patrolling".

An instance is a fence of length `(v₁ + ⋯ + v_k)/2` and `k` robots with distinct
maximum speeds; the **schedule** is the motion of every robot over all time; the goal is
that the schedule patrols the fence with idle time `1`, that is, that every point of
the fence is visited in every time window of length `1`.  The measure of the survey is
the **idle time**, rounded up to whole time units.

The assumptions are the survey's own, for this variant: `domain = segment`,
`faults = none`. -/
noncomputable def model_segment (k : ℕ) (_hk : 0 < k) : Model where
  assumptions := Claims.patrolling.assumptions_segment
  World := SegmentWorld k
  Algo := SegmentPlan k
  goal A w := SegmentAdmissible w (A w) ∧ Idle (A w) (Segment w.len) 1
  Solves A w := SegmentAdmissible w (A w) ∧ Idle (A w) (Segment w.len) 1
  team _ := k
  size w := Nat.ceil w.len
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A w := idleUnits (A w) (Segment w.len)
  -- the real measure of the family is the **idle time**, a real number and not a
  -- number of whole units; the model fixes it in the goal: the schedule must patrol
  -- the fence with idle time 1
  cost A _ := 1

/-- **The partition strategy patrols the segment.**  There is a schedule -- the partition
strategy -- that patrols every segment of the family with idle time `1`, using no memory
at all. -/
theorem partition_plan_solves {k : ℕ} (hk : 0 < k) :
    ∃ alg : (model_segment k hk).Algo, ∀ w : (model_segment k hk).World,
      (model_segment k hk).Solves alg w := by
  refine ⟨partitionPlan k, fun w => ?_⟩
  exact ⟨partitionPlan_admissible w, partition_idle w hk⟩

/-- The survey's claim for the variant "Open fence, distinct speeds", in the model
above: some schedule with no memory patrols every segment of the family with idle time
`1`.  This is the **partition** strategy [Czyzowicz2011Patrolling].

Since G-P2 (12 Nov 2026) the generated row carries the partition's idle time `2L / Σ v_i` for
every team (`∀ k, 1 ≤ k → RClaimAt … (Bound.exact k)`), which this hand-written model (one team
`k`, the cost fixed at `1`) cannot state; the row is proved on the generated model in
`Survey/Patrolling/SegmentPartition.lean`, and the earlier, weakened statement is kept here. -/
theorem obligation_Czyzowicz2011Patrolling_segment_0_weakened {k : ℕ} (hk : 0 < k) :
    Claim (model_segment k hk) Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨partitionPlan k, trivial, trivial, trivial, trivial, ⟨SegmentWorld.unit k, trivial⟩, ?_⟩
  intro w _
  exact ⟨partitionPlan_admissible w, partition_idle w hk⟩

-- `obligation_Kawamura2015Fence_segment_1` and `obligation_Kawamura2020Simple_segment_3` were
-- proved here as plain `Claim ... finite` rows met by the partition; hub task 304 (ruling of 19 Nov
-- 2026) restated the first as a lower bound and recorded the second as NOT STATED, so the trivial
-- proofs were removed (coordinator 2b, 23 Nov 2026).

/-! ## The closed fence: the circle variant

The **fence** is now a circle of length `ℓ`, `Search.Circle ℓ = ℝ / ℓℤ`.  A robot that
walks along the circle at speed `v` is described by a *lift* of its trajectory to the
line: the distance between two points of the circle is at most the distance between
lifts of them, which is what the speed bound below uses. -/

section Circle

variable {k : ℕ}

/-- An instance of the **closed fence** family: a circle of length `len`, patrolled by
`k` robots with maximum speeds `speeds`.  The instance carries the same data as for the
open fence -- the length of the fence and the maximum speeds -- and the fence itself is
now a circle. -/
abbrev CircleWorld (k : ℕ) := SegmentWorld k

/-- The distance between two points of the circle is at most the distance between lifts
of them on the line: the circle is the quotient of the line by the multiples of its
length. -/
theorem circle_dist_le {len : ℝ} (hlen : 0 < len) (a b : ℝ) :
    dist ((a : AddCircle len)) ((b : AddCircle len)) ≤ |a - b| := by
  have hsub : ((a : AddCircle len)) - ((b : AddCircle len)) = ((a - b : ℝ) : AddCircle len) := by
    rw [← AddCircle.coe_sub]
  rw [dist_eq_norm, hsub, AddCircle.norm_eq]
  have h := round_le (len⁻¹ * (a - b)) 0
  have hkey : |(a - b) - ↑(round (len⁻¹ * (a - b))) * len| ≤ |a - b| := by
    calc |(a - b) - ↑(round (len⁻¹ * (a - b))) * len|
        = |len * (len⁻¹ * (a - b) - ↑(round (len⁻¹ * (a - b))))| := by
          congr 1
          field_simp
      _ = len * |len⁻¹ * (a - b) - ↑(round (len⁻¹ * (a - b)))| := by
        rw [abs_mul, abs_of_pos hlen]
      _ ≤ len * |len⁻¹ * (a - b)| := mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)
      _ = |a - b| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hlen)]
        field_simp
  exact hkey

/-- The **partition** strategy on a circle: the circle is cut into `k` **arcs**, arc `i`
of length `v i / 2`, and robot `i` walks back and forth over its own arc, at its full
speed, forever. -/
noncomputable def partitionTrajCircle {k : ℕ} (w : CircleWorld k) (i : Fin k) (t : ℝ) :
    AddCircle w.len :=
  ((breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t : ℝ) : AddCircle w.len)

/-- The partition strategy on a circle moves every robot at its own maximum speed. -/
theorem partitionTrajCircle_speedBounded {k : ℕ} (w : CircleWorld k) (hk : 0 < k)
    (i : Fin k) :
    SpeedBounded (w.speeds i) (partitionTrajCircle w i) := by
  have hlen : 0 < w.len := by
    have h2 : 0 < ∑ j, w.speeds j :=
      Finset.sum_pos (s := Finset.univ) (f := w.speeds) (fun j hj => w.speed_pos j)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [w.reachable]
    linarith
  intro s t hs hst
  have h1 : dist (partitionTrajCircle w i s) (partitionTrajCircle w i t)
      ≤ |(breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave s)
        - (breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t)| :=
    circle_dist_le hlen _ _
  have h2 : |(breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave s)
        - (breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t)|
      = w.speeds i * |triWave s - triWave t| := by
    rw [show (breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave s)
        - (breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t)
        = w.speeds i * (triWave s - triWave t) by ring]
    rw [abs_mul, abs_of_nonneg (w.speed_pos i).le]
  have h3 : |triWave s - triWave t| ≤ |s - t| := triWave_lipschitz t s
  have h4 : w.speeds i * |triWave s - triWave t| ≤ w.speeds i * |s - t| :=
    mul_le_mul_of_nonneg_left h3 (w.speed_pos i).le
  have h5 : w.speeds i * |s - t| = w.speeds i * (t - s) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith

/-- **The partition strategy patrols the circle with idle time `1`.**  Every point of the
circle is visited in every time window of length `1`. -/
theorem partitionTrajCircle_idle {k : ℕ} (w : CircleWorld k) (hk : 0 < k) :
    Idle (partitionTrajCircle w) (Set.univ : Set (AddCircle w.len)) 1 := by
  let _ : Fact (0 < w.len) := ⟨by
    have h2 : 0 < ∑ j, w.speeds j :=
      Finset.sum_pos (s := Finset.univ) (f := w.speeds) (fun j hj => w.speed_pos j)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [w.reachable]
    linarith⟩
  intro y hy s hs
  obtain ⟨u, hu, hu_eq⟩ := AddCircle.eq_coe_Ico y
  have hu0 : 0 ≤ (u : ℝ) := hu.1
  have hu1 : (u : ℝ) ≤ w.len := le_of_lt hu.2
  obtain ⟨i, h1, h2⟩ := exists_piece w hk (u : ℝ) hu0 hu1
  have hv : 0 < w.speeds i := w.speed_pos i
  set d : ℝ := ((u : ℝ) - breakpoint w ⟨i.val, by omega⟩) / w.speeds i with hd
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact div_nonneg (sub_nonneg.mpr h1) hv.le
  have hd1 : d ≤ 1 / 2 := by
    have hle : (u : ℝ) - breakpoint w ⟨i.val, by omega⟩ ≤ w.speeds i * (1 / 2) := by
      have h6 : breakpoint w ⟨i.val + 1, by omega⟩
          = breakpoint w ⟨i.val, by omega⟩ + w.speeds i * (1 / 2) := by
        linarith [pieceLen w i]
      linarith
    rw [hd, div_le_iff₀ hv]
    simpa [mul_comm] using hle
  obtain ⟨t, ht, htri⟩ := exists_triWave_eq d s hd0 hd1
  have hmul : w.speeds i * d = (u : ℝ) - breakpoint w ⟨i.val, by omega⟩ := by
    rw [hd, mul_div_cancel₀ _ (ne_of_gt hv)]
  refine ⟨i, t, ht, ?_⟩
  have hpos : ((breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t : ℝ) : AddCircle w.len)
      = y := by
    have h3 : (breakpoint w ⟨i.val, by omega⟩ + w.speeds i * triWave t : ℝ) = (u : ℝ) := by
      rw [htri, hmul]
      ring
    rw [h3, hu_eq]
  exact hpos

/-- A **patrolling plan** for the closed fence: the rule that turns an instance into a
schedule on the circle. -/
abbrev CirclePlan (k : ℕ) := (w : CircleWorld k) → (Fin k → ℝ → AddCircle w.len)

/-- The **partition plan** on a circle. -/
noncomputable def partitionPlanCircle (k : ℕ) : CirclePlan k :=
  fun w i t => partitionTrajCircle w i t

/-- **The model of the circle family**, for the survey's variant "Closed fence, distinct
speeds" of the problem "Patrolling".

An instance is a circle of length `(v₁ + ⋯ + v_k)/2` and `k` robots with distinct
maximum speeds; the **schedule** is the motion of every robot over all time, on the
circle `Search.Circle len = ℝ / len ℤ`; the goal is that the schedule patrols the circle
with idle time `1`.  The measure is the **idle time**.

The assumptions are the survey's own, for this variant: `domain = circle`,
`faults = none`. -/
noncomputable def model_circle (k : ℕ) (_hk : 0 < k) : Model where
  assumptions := Claims.patrolling.assumptions_circle
  World := CircleWorld k
  Algo := CirclePlan k
  goal A w := (∀ i, SpeedBounded (w.speeds i) (A w i))
    ∧ Idle (A w) (Set.univ : Set (AddCircle w.len)) 1
  Solves A w := (∀ i, SpeedBounded (w.speeds i) (A w i))
    ∧ Idle (A w) (Set.univ : Set (AddCircle w.len)) 1
  team _ := k
  size w := Nat.ceil w.len
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A w := idleUnits (A w) (Set.univ : Set (AddCircle w.len))
  -- the real measure of the family is the **idle time**, a real number and not a
  -- number of whole units; the model fixes it in the goal: the schedule must patrol
  -- the fence with idle time 1
  cost A _ := 1

/-- **The partition strategy patrols the circle.**  There is a schedule -- the partition
strategy on arcs -- that patrols every circle of the family with idle time `1`, using no
memory at all. -/
theorem partition_plan_circle_solves {k : ℕ} (hk : 0 < k) :
    ∃ alg : (model_circle k hk).Algo, ∀ w : (model_circle k hk).World,
      (model_circle k hk).Solves alg w := by
  refine ⟨partitionPlanCircle k, fun w => ?_⟩
  exact ⟨fun i => partitionTrajCircle_speedBounded w hk i, partitionTrajCircle_idle w hk⟩

/-- In the model above, some schedule with no memory patrols every circle of the family with idle
time `1`.  The bound of the row [Kawamura2020Simple] is proved in `Patrolling/CircleBounds.lean`. -/
theorem partitionPlanCircle_claim {k : ℕ} (hk : 0 < k) :
    Claim (model_circle k hk) (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite) := by
  refine ⟨partitionPlanCircle k, trivial, trivial, trivial, trivial, ⟨SegmentWorld.unit k, trivial⟩, ?_⟩
  intro w _
  exact ⟨fun i => partitionTrajCircle_speedBounded w hk i, partitionTrajCircle_idle w hk⟩

end Circle

/-! ## The statements of the survey that are not proved here

Each of them is the survey's own statement, in the vocabulary of this file, with the
reason why it is not proved. -/

/-- **Statement** of the survey's counting argument [Czyzowicz2011Patrolling]: if a
schedule with maximum speeds `v` patrols the segment `[0, ℓ]` with idle time `T`, then
`ℓ ≤ (v₁ + ⋯ + v_k) · T`.  Since the **partition** strategy patrols a fence of length
`(v₁ + ⋯ + v_k)/2` with idle time `1`, the partition strategy is optimal up to a
factor of `2`.

*Why it is not proved here*: the argument counts, in a window of length `T`, the total
length of the fence that the robots cover -- robot `i` covers a stretch of length at
most `v i · T`, and together they must cover the whole fence.  Formalising it needs the
length of the image of a Lipschitz trajectory, that is, an integral over the fence,
which this formalisation does not set up. -/
def stmt_counting_bound_segment : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ) (γ : Fin k → ℝ → ℝ) (ℓ T : ℝ),
    (∀ i, 0 < v i) → (∀ i, SpeedBounded (v i) (γ i)) → Idle γ (Segment ℓ) T →
    ℓ ≤ (∑ i, v i) * T

/-- **Statement** [Czyzowicz2011Patrolling]: for two robots the **partition** strategy is
optimal -- no schedule patrols a longer fence with idle time `1`.

*Why it is not proved here*: the statement is about *all* schedules at once, and its
proof is the delicate part of the paper. -/
def stmt_partition_optimal_two : Prop :=
  ∀ (v : Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ) (ℓ : ℝ),
    (∀ i, 0 < v i) → (∀ i, SpeedBounded (v i) (γ i)) →
    ℓ > (∑ i, v i) / 2 → ¬ Idle γ (Segment ℓ) 1

/-- **Statement** [Kawamura2015Fence, Theorem 4]: for three robots the **partition**
strategy is optimal as well.

*Why it is not proved here*: as above. -/
def stmt_partition_optimal_three : Prop :=
  ∀ (v : Fin 3 → ℝ) (γ : Fin 3 → ℝ → ℝ) (ℓ : ℝ),
    (∀ i, 0 < v i) → (∀ i, SpeedBounded (v i) (γ i)) →
    ℓ > (∑ i, v i) / 2 → ¬ Idle γ (Segment ℓ) 1

/-- **Statement** [Kawamura2015Fence, Theorem 1]: six robots with speeds
`1, 1, 1, 1, 7/3, 1/2` patrol a fence of length `7/2`, which is longer than the fence
`(1 + 1 + 1 + 1 + 7/3 + 1/2)/2 = 41/12` that the **partition** strategy patrols; so the
partition strategy is *not* always optimal.

*Why it is not proved here*: the schedule of the counterexample is given in the paper by
a figure, and reproducing it would need the motion of each of the six robots to be
written out. -/
def stmt_partition_not_optimal_six : Prop :=
  ∃ (γ : Fin 6 → ℝ → ℝ) (v : Fin 6 → ℝ),
    v 0 = 1 ∧ v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 1 ∧ v 4 = 7 / 3 ∧ v 5 = 1 / 2 ∧
    (∀ i, SpeedBounded (v i) (γ i)) ∧
    Idle γ (Segment (7 / 2 : ℝ)) 1 ∧
    7 / 2 > (∑ i, v i) / 2

/-- **Statement** [Kawamura2020Simple]: there are schedules that patrol a segment `4/3`
times longer than the **partition** strategy does.

*Why it is not proved here*: as for the counterexample above. -/
def stmt_four_thirds_longer : Prop :=
  ∃ (k : ℕ) (v : Fin k → ℝ) (γ : Fin k → ℝ → ℝ),
    (∀ i, 0 < v i) → (∀ i, SpeedBounded (v i) (γ i)) →
    Idle γ (Segment ((4 / 3 : ℝ) * (∑ i, v i) / 2)) 1

/- Not stated in Lean: it names no measure the model can state. **Statement** of the survey's **open question** on the segment
[Czyzowicz2011Patrolling, Kawamura2020Simple]: how much better than the partition
strategy can an optimal schedule be on a segment, and is computing an optimal schedule
hard? -/

/-- **Statement** [Kawamura2020Simple]: on a circle there are schedules that beat the
simple strategies by a factor `21/20`.

*Why it is not proved here*: the schedules of the paper are given by figures. -/
def stmt_circle_twenty_first : Prop :=
  ∃ (k : ℕ) (v : Fin k → ℝ) (γ : Fin k → ℝ → Search.Circle (1 : ℝ)),
    (∀ i, 0 < v i) →
    Idle γ (Set.univ : Set (Search.Circle (1 : ℝ))) 1 ∧
    ∃ (v' : Fin k → ℝ) (γ' : Fin k → ℝ → Search.Circle (1 : ℝ)),
      (∀ i, 0 < v' i) → Idle γ' (Set.univ : Set (Search.Circle (1 : ℝ))) ((20 / 21 : ℝ))

/-! ## Graphs with faulty patrollers

Now the **fence** is the union of the **edges** of a graph, each edge a segment of a
given length, and up to `f` of the `k` robots are **unreliable**: their visits do not
count.  The **adversary** chooses them, knowing the schedule, and so every point of the
fence must be visited by at least `f + 1` *distinct* robots in every **window** of time
of length `T`: otherwise the adversary declares the robots that visited it unreliable,
and the point counts as unvisited. -/

section Graph

variable {V : Type}

/-- The **fence** of a graph: all the points of all its edges. -/
abbrev GraphFence (G : SimpleGraph V) : Set (Search.EdgePoint G) := Set.univ

/-- A **schedule** on a graph: the motion of every robot over all time. -/
abbrev GraphSchedule (k : ℕ) (G : SimpleGraph V) := Fin k → ℝ → Search.EdgePoint G

/-- A schedule **patrols** the graph with idle time `T` when every point of the fence is
visited, in every window of length `T`, by at least `f + 1` distinct robots.  This is
the requirement of the **adversary**: it knows the schedule and declares up to `f`
robots **unreliable**, so a point visited by at most `f` robots counts as unvisited. -/
def GraphPatrols {k : ℕ} {G : SimpleGraph V} (f : ℕ) (γ : GraphSchedule k G) (T : ℝ) : Prop :=
  ∀ p ∈ GraphFence G, ∀ s ≥ 0, ∃ S : Finset (Fin k), f + 1 ≤ S.card
    ∧ ∀ i ∈ S, ∃ t ∈ Set.Icc s (s + T), γ i t = p

/-- An instance of the **fault-tolerant graph** family: a graph `G` whose **edges** are
the fence, `k` robots of equal speed `1`, and at most `f` of them **unreliable**. -/
structure GraphWorld (k f : ℕ) where
  /-- the graph whose edges are patrolled -/
  graph : SimpleGraph V
  /-- the number of edges of the graph -/
  edgeCount : ℕ
  /-- the total length `|E|` of the edges -/
  totalLength : ℝ
  /-- the total length is positive -/
  totalLength_pos : 0 < totalLength
  /-- the length of a **closed walk** through all the edges -- a **Chinese Postman
  Tour** of the graph -/
  cptLength : ℝ
  /-- the closed walk is at least as long as the edges themselves -/
  cpt_ge : totalLength ≤ cptLength
  /-- the number of **unreliable** robots -/
  faulty : ℕ
  /-- at most `f` robots are unreliable -/
  faulty_le : faulty ≤ f

/-- **The model of the fault-tolerant graph family**, for the survey's variant "Graphs
with faulty patrollers" of the problem "Patrolling".

An instance is a graph whose **edges** are the fence, `k` robots of **equal speed** `1`,
and at most `f` of them **unreliable**: their visits do not count, and the
**adversary** -- which knows the schedule -- chooses them.  The goal is that the
schedule patrols the fence with idle time `(f + 1) · CPT(G) / k`, the bound of
[Czyzowicz2017Patrolmen, Theorem 3]; the measure is the **idle time**.

The assumptions are the survey's own, for this variant: `faults = crash`,
`speeds = equal`. -/
noncomputable def model_graph_faulty (k f : ℕ) (_hk : 0 < k) : Model where
  assumptions := Claims.patrolling.assumptions_graph_faulty
  World := @GraphWorld V k f
  Algo := (w : @GraphWorld V k f) → GraphSchedule k w.graph
  goal A w := GraphPatrols f (A w) ((f + 1) * w.cptLength / k)
  Solves A w := GraphPatrols f (A w) ((f + 1) * w.cptLength / k)
  team _ := k
  size w := w.edgeCount
  edges w := w.edgeCount
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time _ w := Nat.ceil ((f + 1) * w.cptLength / k)
  -- the real measure of the family is the **idle time**, a real number and not a
  -- number of whole units; the model fixes it in the goal: the schedule must patrol
  -- the fence with idle time `(f + 1) · CPT(G) / k`
  cost _ w := (f + 1) * w.cptLength / k

/-- **Statement** of the counting bound [Czyzowicz2017Patrolmen, Lemma 1 and
Theorem 3]: in every window of length `T` of a patrol of a graph whose edges have total
length `|E|`, every point of the fence is visited by at least `f + 1` distinct robots
(else the **adversary** declares the robots that visited it **unreliable**), and the `k`
robots together travel at most `k · T` in the window; hence `(f + 1) · |E| ≤ k · T`, that
is, `T ≥ (f + 1) · |E| / k`.

*Why it is not proved here*: the argument integrates the number of visits over the
edges of the graph, that is, an integral over the metric graph, which this
formalisation does not set up. -/
def stmt_counting_bound_graph : Prop :=
  ∀ (k f : ℕ) (edgesLength T cover : ℝ),
    0 < T → 0 < f + 1 → 0 ≤ edgesLength →
    -- the fence is covered `f + 1` times in the window ...
    (f + 1) * edgesLength ≤ cover →
    -- ... and the robots travel at most `k · T` in it
    cover ≤ k * T →
    (f + 1) * edgesLength ≤ k * T

/-- **Statement** [Czyzowicz2017Patrolmen, Theorem 3]: spreading the `k` robots equally
apart along a **Chinese Postman Tour** of the graph -- a **closed walk** through all the
edges -- patrols the graph with idle time `(f + 1) · CPT(G) / k`.

*Why it is not proved here*: the schedule walks along a closed walk of the metric graph,
whose length is the sum of the lengths of its edges; the metric graph is not set up
here. -/
def stmt_chinese_postman_tour : Prop :=
  ∀ (k f : ℕ) (G : SimpleGraph V) (cpt : ℝ),
    0 < k → 0 < f + 1 → 0 ≤ cpt →
    ∃ (γ : GraphSchedule k G), GraphPatrols f γ ((f + 1) * cpt / k)

/-- **Statement** [Czyzowicz2017Patrolmen, Corollary 1]: on a connected **Eulerian**
graph the Chinese Postman Tour has length `|E|`, so the idle time of the patrol is
`(f + 1) · |E| / k`, which meets the counting bound.

*Why it is not proved here*: as above. -/
def stmt_eulerian_graph : Prop :=
  ∀ (k f : ℕ) (G : SimpleGraph V) (edgesLength : ℝ),
    0 < k → 0 < f + 1 → 0 ≤ edgesLength →
    ∃ (γ : GraphSchedule k G), GraphPatrols f γ ((f + 1) * edgesLength / k)

/- Not stated in Lean: it names no measure the model can state. **Statement** [Czyzowicz2017Patrolmen, Theorem 4]: deciding whether the idle time of
a graph patrolled by `k = 3` robots, at most one of them unreliable, is `2/3 · |E|` is
**NP-hard**: there is a reduction from the 3-edge-colouring of cubic graphs.

*Why it is not proved here*: a hardness result is a statement about an algorithm on
instances, not about a single instance, and the framework of the survey records results
about a single instance. -/

/- Not stated in Lean: it names no measure the model can state. **Statements** of the survey's **open questions** about fault-tolerant patrolling
[Czyzowicz2017Patrolmen]: is the decision version in NP; what is the optimal
fault-tolerant patrolling of a segment when `f ≥ k/2 - 1` and for even `f`; and are
there approximation algorithms for the optimal idle time on general graphs? -/

/-- **Statement** of the survey's result for the variant "Graphs with faulty patrollers"
[Czyzowicz2017Patrolmen, Theorem 3 and Lemma 1]: there is a schedule that patrols
every graph of the family with idle time `(f + 1) · CPT(G) / k`, and no schedule does
better than `(f + 1) · |E| / k`.

*Why it is not proved here*: the schedules walk along **closed walks** of the metric
graph, whose length is the sum of the lengths of their edges; the metric graph is not
set up here. -/
def stmt_graph_faulty_patrolling : Prop :=
  ∀ (k f : ℕ) (G : SimpleGraph V) (edgesLength cpt : ℝ),
    0 < k → 0 < f + 1 → 0 ≤ edgesLength → 0 ≤ cpt →
    (∃ (γ : GraphSchedule k G), GraphPatrols f γ ((f + 1) * cpt / k)) ∧
    (f + 1) * edgesLength ≤ k * ((f + 1) * cpt / k)



/-! ## Sanity checks

The models are not vacuous: each family has instances, and the partition strategy
patrols them with idle time exactly `1`. -/

/-- **Non-vacuity** of the segment family: one robot of speed `1` patrols a fence of
length `1/2`. -/
noncomputable def segmentInstance : SegmentWorld 1 where
  len := 1 / 2
  speeds := fun _ => 1
  speed_pos := fun _ => by norm_num
  reachable := by norm_num

/-- **Non-vacuity** of the circle family: one robot of speed `1` patrols a circle of
length `1/2`. -/
noncomputable def circleInstance : CircleWorld 1 where
  len := 1 / 2
  speeds := fun _ => 1
  speed_pos := fun _ => by norm_num
  reachable := by norm_num

/-- The **idle time** of the partition strategy on a segment is exactly `1`: it is at
most `1`, by `partition_idle`, and it is a whole number of time units, so it is not `0`. -/
theorem partition_idleUnits {k : ℕ} (w : SegmentWorld k) (hk : 0 < k) :
    idleUnits (partitionPlan k w) (Segment w.len) = 1 :=
  idleUnits_eq_one _ _ (partition_idle w hk)

/-- The **idle time** of the partition strategy on a circle is exactly `1`. -/
theorem partition_idleUnits_circle {k : ℕ} (w : CircleWorld k) (hk : 0 < k) :
    idleUnits (partitionPlanCircle k w) (Set.univ : Set (AddCircle w.len)) = 1 :=
  idleUnits_eq_one _ _ (partitionTrajCircle_idle w hk)

/-- The partition strategy patrols the one-robot instance of the segment family. -/
theorem partition_solves_instance :
    (model_segment 1 (by decide)).Solves (partitionPlan 1) segmentInstance :=
  ⟨partitionPlan_admissible segmentInstance, partition_idle segmentInstance (by decide)⟩


end Graph

end MobilityMatters.Survey.Patrolling
