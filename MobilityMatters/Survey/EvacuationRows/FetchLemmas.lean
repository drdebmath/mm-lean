module

public import MobilityMatters.Survey.EvacuationRows.FetchModel
public import MobilityMatters.Techniques.Trajectories.DiskOppositeSearch
public import MobilityMatters.Techniques.Trajectories.Hits

@[expose] public section

/-!
# Search-and-fetch: routes and chords

Lemmas shared by the wireless and the face-to-face row of [Georgiou2019SearchFetch]
(`FetchRows.lean`, `FetchF2f.lean`): straight routes at unit speed, the opposite search in angles,
and the chords of the unit circle.

| content | Lean name | status |
|---|---|---|
| a route of two legs | `route`, `route_mid`, `route_end`, `route_speed`, `norm_route_le` | PROVED |
| the opposite search at the angle `y` | `baseline_add` | PROVED |
| the chord across an arc, and the points at a given arc distance | `chord_eq`, `other_point` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.Fetch

open MobilityMatters.Formalization
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationDisk
  (circlePoint circlePoint_mem_sphere dist_circlePoint_sq dist_circlePoint_le)
open MobilityMatters.Techniques.Geometry.UnitCircle (exists_angle)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless (sign baseline travel)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless.Motion
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion (norm_circlePoint speedBounded_concat)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-! ## Routes -/

/-- Walk straight from `p` to `q`, then straight from `q` to `r`, and stay there. -/
noncomputable def route (p q r : Point) (u : ℝ) : Point :=
  if u ≤ dist p q then travel p q u else travel q r (u - dist p q)

/-- A route starts at `p`. -/
theorem route_zero (p q r : Point) : route p q r 0 = p := by
  rw [route, ite_eq_left dist_nonneg, travel_zero]

/-- A route is at `q` after the length of its first leg. -/
theorem route_mid (p q r : Point) : route p q r (dist p q) = q := by
  rw [route, ite_eq_left le_rfl, travel_eq_end p q le_rfl]

/-- A route is at `r` once both legs are walked. -/
theorem route_end (p q r : Point) {u : ℝ} (hu : dist p q + dist q r ≤ u) : route p q r u = r := by
  by_cases h : u ≤ dist p q
  · have h0 : dist q r = 0 := le_antisymm (by linarith) dist_nonneg
    have hqr : q = r := dist_eq_zero.mp h0
    rw [route, ite_eq_left h, travel_eq_end p q (by linarith), hqr]
  · rw [route, ite_eq_right h, travel_eq_end q r (by linarith)]

/-- The route that goes nowhere. -/
theorem route_stay (p : Point) (u : ℝ) : route p p p u = p := by
  rw [route]
  split_ifs <;> exact travel_self _ _

/-- A route started at time `F` has speed at most `1`. -/
theorem route_speed (p q r : Point) {F : ℝ} (hF : 0 ≤ F) :
    SpeedBounded 1 (fun t => route p q r (t - F)) := by
  have h := speedBounded_concat (a := F + dist p q) (add_nonneg hF dist_nonneg)
    (travel_shift_speedBounded p q F) (travel_shift_speedBounded q r (F + dist p q)) (by
      rw [sub_self, travel_zero, travel_eq_end p q (by linarith)])
  have e : (fun t => route p q r (t - F)) = fun t => if t ≤ F + dist p q then travel p q (t - F)
      else travel q r (t - (F + dist p q)) := by
    funext t
    by_cases ht : t ≤ F + dist p q
    · rw [route, ite_eq_left (by linarith), ite_eq_left ht]
    · rw [route, ite_eq_right (by intro h; exact ht (by linarith)), ite_eq_right ht, sub_sub]
  rw [e]
  exact h

/-- A route between points of the disk stays in the disk. -/
theorem norm_route_le {p q r : Point} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) (u : ℝ) :
    ‖route p q r u‖ ≤ 1 := by
  have hm : ∀ {x : Point}, ‖x‖ ≤ 1 → x ∈ MobilityMatters.Search.unitDisk := by
    intro x hx
    rwa [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right]
  have hn : ∀ {x : Point}, x ∈ MobilityMatters.Search.unitDisk → ‖x‖ ≤ 1 := by
    intro x hx
    rwa [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right] at hx
  rw [route]
  split_ifs
  · exact hn (travel_mem_unitDisk (hm hp) (hm hq) _)
  · exact hn (travel_mem_unitDisk (hm hq) (hm hr) _)

/-! ## Angles and chords -/

/-- During the opposite search, robot `j` is at the angle `sign j * y` at time `1 + y`. -/
theorem baseline_add (j : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    baseline j (1 + y) = circlePoint (sign j * y) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [add_zero, baseline_one, mul_zero]
    rfl
  · rw [baseline, ite_eq_right (by linarith)]
    congr 2
    ring

/-- The angle `u - 2π` is the angle `u`. -/
theorem circlePoint_period (u : ℝ) (k : ℤ) : circlePoint (u + k * (2 * Real.pi)) = circlePoint u := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact Real.cos_add_int_mul_two_pi u k
  · exact Real.sin_add_int_mul_two_pi u k

/-- The chord across the arc `2θ` is `2 sin θ`. -/
theorem chord_eq {u v θ : ℝ} (h : u - v = 2 * θ ∨ v - u = 2 * θ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    dist (circlePoint u) (circlePoint v) = 2 * Real.sin θ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hsq : dist (circlePoint u) (circlePoint v) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    have hc : Real.cos (u - v) = Real.cos (2 * θ) := by
      rcases h with h | h
      · rw [h]
      · rw [← Real.cos_neg, neg_sub, h]
    rw [dist_circlePoint_sq, hc, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp hsq

/-- The two points of the circle at arc distance `α` from the point at the angle `θ`. -/
theorem other_point {θ α : ℝ} {q : Point} (hq : ‖q‖ = 1)
    (hd : dist (circlePoint θ) q = 2 * Real.sin (α / 2)) :
    q = circlePoint (θ + α) ∨ q = circlePoint (θ - α) := by
  have hq' : q ∈ Metric.sphere (0 : Point) 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hq
  obtain ⟨φ, -, -, hφ⟩ := exists_angle q hq'
  change circlePoint φ = q at hφ
  have hsq := dist_circlePoint_sq θ φ
  rw [hφ, hd] at hsq
  have hc := Real.cos_two_mul (α / 2)
  rw [show 2 * (α / 2) = α by ring] at hc
  have hcos : Real.cos (θ - φ) = Real.cos α := by nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · right
    rw [← hφ, ← circlePoint_period φ (-k)]
    congr 1
    push_cast
    linarith
  · left
    rw [← hφ, ← circlePoint_period φ k]
    congr 1
    linarith

/-- The robots of the opposite search have opposite signs. -/
theorem sign_of_ne {i f : Fin 2} (h : i ≠ f) : sign i = -sign f := by
  fin_cases i <;> fin_cases f <;> simp_all [sign]

end MobilityMatters.Survey.EvacuationRows.Fetch
