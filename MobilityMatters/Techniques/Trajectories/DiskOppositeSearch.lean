module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Techniques.Geometry.UnitCircle

@[expose] public section

/-!
# Unit-speed searches of the unit circle in two opposite directions

The model-free part of the disk evacuation proofs: gluing of unit-speed paths, the walk from the centre to
the circle and along it in one of two directions (`baseline`), and the clamped straight walk (`travel`).  Moved
verbatim, with the old names and namespaces, from `Survey/EvacuationDisk.lean`, `Survey/EvacuationDiskThreeSector/Motion.lean`
and `Survey/EvacuationDiskTwoWireless/{Plan,Motion}.lean` (hub task 7301), so that search-and-fetch files can use it.

| content | Lean name | status |
|---|---|---|
| the first boundary point | `EvacuationDisk.startPoint`, `norm_startPoint` | DEFINED, PROVED |
| two unit-speed paths that meet, glued | `ThreeSector.Motion.speedBounded_concat` | PROVED |
| the two opposite searches; they have unit speed and stay in the disk | `TwoWireless.baseline`, `Motion.baseline_speedBounded`, `Motion.baseline_mem_unitDisk` | DEFINED, PROVED |
| the clamped walk; it has unit speed, arrives, and stays in the disk | `TwoWireless.travel`, `Motion.travel_speedBounded`, `Motion.travel_eq_end`, `Motion.travel_mem_unitDisk` | DEFINED, PROVED |
-/

namespace MobilityMatters.Survey.EvacuationDisk

open MobilityMatters.Search

export MobilityMatters.Techniques.Geometry.UnitCircle
  (circlePoint circlePoint_zero circlePoint_one circlePoint_mem_sphere
   dist_circlePoint_sq dist_circlePoint_le exists_angle_in_range)

/-- The point of the boundary at angle `0`, where the walk around the boundary
starts. -/
noncomputable def startPoint : EuclideanSpace ℝ (Fin 2) := circlePoint 0

/-- The point `startPoint` is at distance `1` from the centre: it is on the
boundary. -/
theorem norm_startPoint : ‖startPoint‖ = 1 := by
  rw [startPoint, circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

namespace ThreeSector.Motion

/-- Gluing two unit-speed paths at a common position preserves the speed bound.
Only nonnegative times are used, as in `SpeedBounded`. -/
theorem speedBounded_concat {X : Type*} [PseudoMetricSpace X]
    {f g : ℝ → X} {a : ℝ} (ha : 0 ≤ a)
    (hf : SpeedBounded 1 f) (hg : SpeedBounded 1 g) (hjoin : f a = g a) :
    SpeedBounded 1 (fun t => if t ≤ a then f t else g t) := by
  intro s t hs hst
  change dist (if s ≤ a then f s else g s) (if t ≤ a then f t else g t) ≤ 1 * (t - s)
  rw [one_mul]
  by_cases ht : t ≤ a
  · have hs' : s ≤ a := le_trans hst ht
    simpa only [ite_eq_left hs', ite_eq_left ht, one_mul] using hf s t hs hst
  · by_cases hs' : s ≤ a
    · rw [ite_eq_left hs', ite_eq_right ht]
      calc
        dist (f s) (g t) ≤ dist (f s) (f a) + dist (f a) (g t) :=
          dist_triangle _ _ _
        _ = dist (f s) (f a) + dist (g a) (g t) := by rw [hjoin]
        _ ≤ (a - s) + (t - a) := by
          exact add_le_add (by simpa only [one_mul] using hf s a hs hs')
            (by simpa only [one_mul] using hg a t ha (by linarith))
        _ = t - s := by ring
    · simpa only [ite_eq_right hs', ite_eq_right ht, one_mul] using hg s t hs hst

/-- Every `circlePoint θ` lies on the unit circle: `‖circlePoint θ‖ = 1` (from
`circlePoint_mem_sphere`). The one copy of this fact for the evacuation families. -/
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  simpa only [dist_zero_right] using
    (Metric.mem_sphere.mp (circlePoint_mem_sphere θ))

/-- For a unit vector `p` (hypothesis `hp : ‖p‖ = 1`) and arbitrary scalars `a b : ℝ`, the points `a • p` and `b • p` are at distance `|a - b|`, since their difference is `(a - b) • p`. -/
theorem dist_smul_unit {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) (a b : ℝ) :
    dist (a • p) (b • p) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hp, mul_one]

end ThreeSector.Motion

namespace TwoWireless

abbrev Point := EuclideanSpace ℝ (Fin 2)

noncomputable def sign (i : Fin 2) : ℝ := if i.val = 0 then 1 else -1
noncomputable def baseline (i : Fin 2) (t : ℝ) : Point :=
  if t ≤ 1 then t • startPoint else circlePoint (sign i * (t - 1))

/-- Travel from p to q, clamped at both endpoints, using elapsed time u. -/
noncomputable def travel (p q : Point) (u : ℝ) : Point :=
  p + (min (max u 0) (dist p q) / dist p q) • (q - p)

namespace Motion

@[simp] theorem travel_self (p : Point) (u : ℝ) : travel p p u = p := by
  simp [travel]

/-- Negative elapsed time is clamped to the starting point as well. -/
theorem travel_of_nonpos (p q : Point) {u : ℝ} (hu : u ≤ 0) :
    travel p q u = p := by
  rw [travel, max_eq_right hu, min_eq_left dist_nonneg]
  simp

@[simp] theorem travel_zero (p q : Point) : travel p q 0 = p :=
  travel_of_nonpos p q le_rfl

/-- Arrival includes the zero-length chord: division by zero in the definition
never requires a distinct-endpoints hypothesis in the public statement. -/
theorem travel_eq_end (p q : Point) {u : ℝ} (hu : dist p q ≤ u) :
    travel p q u = q := by
  by_cases hpq : p = q
  · subst q
    exact travel_self p u
  · have hd : dist p q ≠ 0 := dist_ne_zero.mpr hpq
    have hcap : dist p q ≤ max u 0 := hu.trans (le_max_left _ _)
    rw [travel, min_eq_right hcap, div_self hd, one_smul]
    abel

/-- Clamping elapsed time at either endpoint is nonexpansive. -/
theorem clamp_dist_le (d u v : ℝ) :
    |min (max u 0) d - min (max v 0) d| ≤ |u - v| := by
  calc
    |min (max u 0) d - min (max v 0) d| ≤
        max |max u 0 - max v 0| |d - d| :=
      abs_min_sub_min_le_max _ _ _ _
    _ = |max u 0 - max v 0| := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    _ ≤ |u - v| := abs_max_sub_max_le_abs u v 0

/-- A global elapsed-time estimate, also valid before time zero.  This is what
allows a translated travel phase to be glued without assuming its speed. -/
theorem travel_dist_le (p q : Point) (u v : ℝ) :
    dist (travel p q u) (travel p q v) ≤ |u - v| := by
  by_cases hpq : p = q
  · subst q
    simpa only [travel_self, dist_self] using abs_nonneg (u - v)
  · have hd : dist p q ≠ 0 := dist_ne_zero.mpr hpq
    have hsub : travel p q u - travel p q v =
        ((min (max u 0) (dist p q) - min (max v 0) (dist p q)) /
          dist p q) • (q - p) := by
      unfold travel
      rw [sub_div, sub_smul]
      abel
    have hnorm : ‖q - p‖ = dist p q := by
      rw [dist_eq_norm, norm_sub_rev]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (dist_nonneg (x := p) (y := q)), hnorm,
      div_mul_cancel₀ _ hd]
    exact clamp_dist_le (dist p q) u v

theorem travel_speedBounded (p q : Point) : SpeedBounded 1 (travel p q) := by
  intro s t _hs hst
  have h := travel_dist_le p q s t
  rw [abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [one_mul, neg_sub] using h

theorem travel_shift_speedBounded (p q : Point) (a : ℝ) :
    SpeedBounded 1 (fun t => travel p q (t - a)) := by
  intro s t _hs hst
  have h := travel_dist_le p q (s - a) (t - a)
  have hdiff : (s - a) - (t - a) = s - t := by ring
  rw [hdiff, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [one_mul, neg_sub] using h

/-- Every clamped position is on the closed segment, even for negative elapsed
 time and coincident endpoints. -/
theorem travel_mem_segment (p q : Point) (u : ℝ) :
    travel p q u ∈ segment ℝ p q := by
  by_cases hpq : p = q
  · subst q
    rw [travel_self]
    exact left_mem_segment ℝ p p
  · have hd : 0 < dist p q := dist_pos.mpr hpq
    let a : ℝ := min (max u 0) (dist p q) / dist p q
    have ha0 : 0 ≤ a :=
      div_nonneg (le_min (le_max_right u 0) dist_nonneg) hd.le
    have ha1 : a ≤ 1 := by
      apply (div_le_iff₀ hd).2
      simpa only [one_mul] using min_le_right (max u 0) (dist p q)
    refine ⟨1 - a, a, sub_nonneg.mpr ha1, ha0, by ring, ?_⟩
    change (1 - a) • p + a • q = p + a • (q - p)
    rw [sub_smul, one_smul, smul_sub]
    abel

/-- Disk containment follows from convexity, not a bound on the chord length. -/
theorem travel_mem_unitDisk {p q : Point} (hp : p ∈ unitDisk)
    (hq : q ∈ unitDisk) (u : ℝ) : travel p q u ∈ unitDisk := by
  exact (convex_closedBall (0 : Point) (1 : ℝ)).segment_subset hp hq
    (travel_mem_segment p q u)

theorem abs_sign (i : Fin 2) : |sign i| = 1 := by
  unfold sign
  split_ifs <;> norm_num

theorem sign_eq_one_or_neg_one (i : Fin 2) : sign i = 1 ∨ sign i = -1 := by
  unfold sign
  split_ifs <;> simp

@[simp] theorem baseline_origin (i : Fin 2) : baseline i 0 = 0 := by
  simp [baseline]

@[simp] theorem baseline_one (i : Fin 2) : baseline i 1 = startPoint := by
  simp [baseline]

theorem radial_speed : SpeedBounded 1 (fun t : ℝ => t • startPoint) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit norm_startPoint,
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

theorem arc_speed (i : Fin 2) :
    SpeedBounded 1 (fun t : ℝ => circlePoint (sign i * (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (sign i * (s - 1)) (sign i * (t - 1))
  have hdiff : sign i * (s - 1) - sign i * (t - 1) = sign i * (s - t) := by
    ring
  rw [hdiff, abs_mul, abs_sign, one_mul,
    abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [one_mul, neg_sub] using h

/-- Reuse the generic concatenation theorem at the radial/arc join. -/
theorem baseline_speedBounded (i : Fin 2) : SpeedBounded 1 (baseline i) := by
  unfold baseline
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) radial_speed (arc_speed i)
  simp only [sub_self, mul_zero, one_smul, startPoint]

theorem norm_baseline_le (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖baseline i t‖ ≤ 1 := by
  by_cases hfirst : t ≤ 1
  · rw [baseline, ite_eq_left hfirst, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, norm_startPoint, mul_one]
    exact hfirst
  · rw [baseline, ite_eq_right hfirst]
    exact (ThreeSector.Motion.norm_circlePoint _).le

theorem baseline_mem_unitDisk (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    baseline i t ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact norm_baseline_le i ht

end Motion

end TwoWireless

end MobilityMatters.Survey.EvacuationDisk
