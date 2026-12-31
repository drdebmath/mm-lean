module

public import MobilityMatters.Techniques.Geometry.UnitCircle
public import MobilityMatters.Techniques.Trajectories.UnitSpeed

@[expose] public section

/-!
# The arc walks of the spread exploration of the disk

Moved from `Survey/EvacuationRows/DiskSpreadWalk.lean` (hub task 6420; names, namespace and
statements unchanged), so that every family can use these walks without importing another family.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2014Evacuating] algorithm A4, steps 1-2; [Georgiou2023OptimalCircle] Theorem 2 (the walk of one robot) | `arcWalk`, `angle` | DEFINED |
| the walk starts at the centre, has unit speed, stays in the disk and meets the angle `σ` at `1 + (σ - θ)` | `arcWalk_zero`, `arcWalk_lip`, `arcWalk_mem`, `arcWalk_hit` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSpread

open MobilityMatters.Search
open MobilityMatters.Techniques.Geometry.UnitCircle
open MobilityMatters.Survey.EvacuationRows.Split

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The circle -/

/-- For every angle `θ : ℝ`, the distance from `(0 : E)` to `circlePoint θ` is `1`: `circlePoint θ` lies on the unit circle, the sphere of radius `1` about the origin. -/
theorem dist_zero_circlePoint (θ : ℝ) : dist (0 : E) (circlePoint θ) = 1 := by
  rw [dist_comm]
  exact Metric.mem_sphere.mp (circlePoint_mem_sphere θ)

/-- For every angle `θ : ℝ`, `circlePoint θ ∈ unitDisk`: a point of the sphere of radius `1` about the origin lies in the closed unit disk `unitDisk`. -/
theorem circlePoint_mem_unitDisk (θ : ℝ) : circlePoint θ ∈ unitDisk :=
  Metric.sphere_subset_closedBall (circlePoint_mem_sphere θ)

/-- The origin `(0 : E)` belongs to `unitDisk`, since its distance from itself is `0 ≤ 1`. -/
theorem zero_mem_unitDisk : (0 : E) ∈ unitDisk := Metric.mem_closedBall_self zero_le_one

/-- For every `σ : ℝ`, adding one full turn `2 * Real.pi` to the angle does not change the point: `circlePoint (σ + 2 * Real.pi) = circlePoint σ`, by the `2π`-periodicity of cosine and sine. -/
theorem circlePoint_add_two_pi (σ : ℝ) : circlePoint (σ + 2 * Real.pi) = circlePoint σ := by
  unfold circlePoint
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For every fixed angle `θ : ℝ`, the arc walk `fun s => circlePoint (θ + s)` is `Lip1`: the chord between two points of the circle is at most the change in angle, so the walk is 1-Lipschitz in `s`. -/
theorem circleArc_lip (θ : ℝ) : Lip1 (fun s => circlePoint (θ + s)) := by
  intro s t _ hst
  have h := dist_circlePoint_le (θ + s) (θ + t)
  rwa [show θ + s - (θ + t) = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith)] at h

/-! ## One robot: to the angle `θ`, then around -/

/-- To the point of the circle at the angle `θ` (time `1`), then counter-clockwise. -/
noncomputable def arcWalk (θ : ℝ) : ℝ → E :=
  glue 1 (go 0 (circlePoint θ)) (fun s => circlePoint (θ + s))

/-- For every `θ : ℝ`, the two pieces of `arcWalk θ` agree at the junction time `1`: the circular piece at `s = 0` is `circlePoint θ`, which is exactly where the straight piece `go 0 (circlePoint θ)` arrives at time `1`, since the distance from `0` to `circlePoint θ` is `1`. -/
theorem arcWalk_join (θ : ℝ) :
    (fun s => circlePoint (θ + s)) 0 = go 0 (circlePoint θ) 1 := by
  simp only [add_zero]
  exact (go_reach _ _ (dist_zero_circlePoint θ).le).symm

/-- For every `θ : ℝ`, `arcWalk θ` starts at the origin: `arcWalk θ 0 = 0`, as the first piece is `go 0 (circlePoint θ)`, which is at `0` at time `0`. -/
theorem arcWalk_zero (θ : ℝ) : arcWalk θ 0 = 0 := by
  unfold arcWalk
  rw [glue_before _ _ zero_le_one, go_zero]

/-- For every `θ : ℝ`, `arcWalk θ` is `Lip1`: it is the gluing at time `1` of the 1-Lipschitz straight piece `go 0 (circlePoint θ)` and the 1-Lipschitz circular piece `fun s => circlePoint (θ + s)`, which agree at the junction by `arcWalk_join`. -/
theorem arcWalk_lip (θ : ℝ) : Lip1 (arcWalk θ) :=
  glue_lip zero_le_one (go_lip1 _ _) (circleArc_lip θ) (arcWalk_join θ)

/-- For every `θ t : ℝ`, `arcWalk θ t ∈ unitDisk`: before the junction the straight piece stays in the convex set `unitDisk`, joining `0` to `circlePoint θ`, and afterwards the circular piece stays on the circle, hence in `unitDisk`. -/
theorem arcWalk_mem (θ t : ℝ) : arcWalk θ t ∈ unitDisk := by
  unfold arcWalk glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) zero_mem_unitDisk (circlePoint_mem_unitDisk θ) _
  · exact circlePoint_mem_unitDisk _

/-- The walk is at the angle `σ ≥ θ` at the time `1 + (σ - θ)`. -/
theorem arcWalk_hit {θ σ : ℝ} (h : θ ≤ σ) : arcWalk θ (1 + (σ - θ)) = circlePoint σ := by
  unfold arcWalk
  rw [glue_after (arcWalk_join θ) (by linarith)]
  congr 1
  ring

/-- After the time `1` the walk is on the circle. -/
theorem arcWalk_after (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) : arcWalk θ (1 + s) = circlePoint (θ + s) := by
  unfold arcWalk
  rw [glue_after (arcWalk_join θ) hs]

/-! ## The spread exploration -/

/-- The angle robot `i` of `k` starts its arc from. -/
noncomputable def angle (k : ℕ) (i : Fin k) : ℝ := (i : ℝ) * (2 * Real.pi) / k

/-- Every point of the circle is at an angle in `[0, 2π]`. -/
theorem sphere_angle {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 2 * Real.pi ∧ circlePoint σ = x :=
  exists_angle x hx

end MobilityMatters.Survey.EvacuationRows.DiskSpread
