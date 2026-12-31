module

public import MobilityMatters.Survey.EvacuationRows.FetchLemmas
public import MobilityMatters.Formalization.Bound.Evacuation.FetchTwoF2f
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Search-and-fetch with two face-to-face robots: Theorem 3.1 of [Georgiou2019SearchFetch]

Theorem 3.1 (p. 11): for every known arc distance `α ∈ [0, π]` between the treasure and the exit,
two robots that exchange information only when they meet bring the treasure to the exit by time
`1 + π - α/2 + 3 sin (α/2)`.

**The algorithm** is the source's Algorithm 2 (p. 15) without its subroutine A2: the subroutine A3,
which the source runs for `α > 2π/3`, also works for the smaller `α`. The robots search in opposite
directions from one point. Let robot `i` make its own first find at the point `I`, at the angle `x`
in its direction; `B`, `C`, `D` are the points at the angles `x + α`, `x - α`, `x - 2α`, and
`τ = α/2 + sin (α/2) + sin α`.
* It finds the exit: it goes to `B`; if the treasure is there it returns to `I`, else it goes on to
  `C` and then to `I`.
* It finds the treasure (not yet taken): if `x ≤ π - α/2 + sin (α/2) - 2 sin α`, or `x > τ`, or
  `x ≥ α`, it goes to `B` and then to `C` (A1). Otherwise it walks on the chord from `I` to `D`
  until time `1 + τ` (A3). If the other robot is there, the exit is at `C`; if not, at `B`.

If the exit is at `C`, the other robot found it at `α - x`, went to `D` in vain, and is on the chord
from `D` to `I`: the two meet at time `1 + τ` (`meets_behind`). If the exit is at `B`, the other
robot is elsewhere at that time (`not_meets_ahead`).

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] Theorem 3.1, p. 11, `α ∈ [0, π]` (row `fetch_two_f2f_0`) | `f2fRow` | PROVED |
| Algorithm 2, pp. 13–15, with A3 in place of A2 | `f2fFetch` | DEFINED |
| the meeting inference of A3, pp. 15–16 | `meets_behind`, `not_meets_ahead` | PROVED |
| Lemma 3.2, p. 15 (correctness), and Lemmas 3.3, 3.4, pp. 16–18 (time) | `f2fFetch_delivers` | PROVED for our variant |
-/

namespace MobilityMatters.Survey.EvacuationRows.Fetch

open MobilityMatters.Formalization
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationDisk
  (circlePoint circlePoint_mem_sphere dist_circlePoint_sq dist_circlePoint_le)
open MobilityMatters.Techniques.Geometry.UnitCircle (exists_angle)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless (sign baseline travel)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless.Motion
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion (norm_circlePoint speedBounded_concat)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-! ## Angles in the direction of a robot -/

/-- Two angles of one point differ by whole turns. -/
theorem circlePoint_eq {u v : ℝ} (h : circlePoint u = circlePoint v) :
    ∃ k : ℤ, u = v + k * (2 * Real.pi) := by
  have hsq := dist_circlePoint_sq u v
  rw [h, dist_self] at hsq
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (u - v)).mp (by linarith)
  exact ⟨k, by linarith⟩

/-- The angles of one point in the direction of a robot differ by whole turns. -/
theorem robot_angle_eq {i : Fin 2} {y z : ℝ}
    (h : circlePoint (sign i * y) = circlePoint (sign i * z)) :
    ∃ k : ℤ, y = z + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := circlePoint_eq h
  rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs] at hk
  · exact ⟨k, by linarith⟩
  · exact ⟨-k, by push_cast; linarith⟩

/-- Rotating two equal points gives equal points. -/
theorem robot_angle_add {i : Fin 2} {y z : ℝ}
    (h : circlePoint (sign i * y) = circlePoint (sign i * z)) (c : ℝ) :
    circlePoint (sign i * (y + c)) = circlePoint (sign i * (z + c)) := by
  obtain ⟨k, hk⟩ := circlePoint_eq h
  rw [mul_add, mul_add, hk, ← circlePoint_period (sign i * z + sign i * c) k]
  congr 1
  ring

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The other robot of the other robot is the robot itself. -/
theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl

/-- The two robots search in opposite directions. -/
theorem sign_other (i : Fin 2) : sign (other i) = -sign i := by
  fin_cases i <;> simp [other, sign]

/-- Every robot is `i` or the other one. -/
theorem eq_or_other (i j : Fin 2) : j = i ∨ j = other i := by
  fin_cases i <;> fin_cases j <;> simp [other]

/-- An angle in the direction of the other robot. -/
theorem flip_angle (i : Fin 2) (y : ℝ) :
    circlePoint (sign (other i) * y) = circlePoint (sign i * (-y)) := by
  rw [sign_other]
  congr 1
  ring

/-- An angle in the direction of the other robot, a turn later. -/
theorem flip_angle_turn (i : Fin 2) (y : ℝ) :
    circlePoint (sign (other i) * (2 * Real.pi - y)) = circlePoint (sign i * y) := by
  rw [sign_other]
  rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs]
  · rw [← circlePoint_period (1 * y) (-1)]
    congr 1
    push_cast
    ring
  · rw [← circlePoint_period (-1 * y) 1]
    congr 1
    push_cast
    ring

/-- Every point of the circle has an angle in `[0, 2π)` in the direction of a robot. -/
theorem exists_robot_angle (i : Fin 2) {p : Point} (hp : ‖p‖ = 1) :
    ∃ y, 0 ≤ y ∧ y < 2 * Real.pi ∧ circlePoint (sign i * y) = p := by
  have hπ := Real.pi_pos
  have hp' : p ∈ Metric.sphere (0 : Point) 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
  obtain ⟨θ, h0, h2, hθ⟩ := exists_angle p hp'
  change circlePoint θ = p at hθ
  rcases sign_eq_one_or_neg_one i with hs | hs
  · rcases h2.lt_or_eq with h2 | h2
    · exact ⟨θ, h0, h2, by rw [hs, one_mul, hθ]⟩
    · refine ⟨0, le_rfl, by linarith, ?_⟩
      rw [← hθ, h2, mul_zero, ← circlePoint_period 0 1]
      congr 1
      push_cast
      ring
  · rcases h0.eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, by linarith, by rw [mul_zero, ← hθ, ← h0]⟩
    · refine ⟨2 * Real.pi - θ, by linarith, by linarith, ?_⟩
      rw [hs, ← hθ, ← circlePoint_period θ (-1)]
      congr 1
      push_cast
      ring

open Classical in
/-- The angle in `[0, 2π)` at which robot `i` passes the point `p` in its search. -/
noncomputable def ang (i : Fin 2) (p : Point) : ℝ :=
  if h : ∃ y, 0 ≤ y ∧ y < 2 * Real.pi ∧ circlePoint (sign i * y) = p then h.choose else 0

/-- `ang i p` is an angle of `p` in `[0, 2π)`. -/
theorem ang_spec (i : Fin 2) {p : Point} (hp : ‖p‖ = 1) :
    0 ≤ ang i p ∧ ang i p < 2 * Real.pi ∧ circlePoint (sign i * ang i p) = p := by
  have h := exists_robot_angle i hp
  rw [ang, dite_eq_left h]
  exact h.choose_spec

/-- The search passes `p` first at the angle `ang i p`. -/
theorem ang_le {i : Fin 2} {p : Point} (hp : ‖p‖ = 1) {y : ℝ} (hy : 0 ≤ y)
    (h : circlePoint (sign i * y) = p) : ang i p ≤ y := by
  obtain ⟨-, h2, h3⟩ := ang_spec i hp
  obtain ⟨k, hk⟩ := robot_angle_eq (h3.trans h.symm)
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [Real.pi_pos]

/-- An angle in `[0, 2π)` of `p` is `ang i p`. -/
theorem ang_eq {i : Fin 2} {p : Point} (hp : ‖p‖ = 1) {y : ℝ} (hy : 0 ≤ y) (hy2 : y < 2 * Real.pi)
    (h : circlePoint (sign i * y) = p) : ang i p = y := by
  refine le_antisymm (ang_le hp hy h) ?_
  obtain ⟨h1, -, h3⟩ := ang_spec i hp
  obtain ⟨k, hk⟩ := robot_angle_eq (h.trans h3.symm)
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [Real.pi_pos]

/-- The search is not at `p` before the time `1 + ang i p`. -/
theorem baseline_ne {i : Fin 2} {p : Point} (hp : ‖p‖ = 1) {v : ℝ} (hv : 0 ≤ v)
    (h : v < 1 + ang i p) : baseline i v ≠ p := by
  intro he
  have h1 := baseline_speedBounded i 0 v le_rfl hv
  rw [baseline_origin, he, dist_zero_left, hp] at h1
  have h2 := baseline_add i (y := v - 1) (by linarith)
  rw [add_sub_cancel, he] at h2
  have := ang_le hp (by linarith) h2.symm
  linarith

/-- Chords in the direction of a robot. -/
theorem robot_chord (i : Fin 2) {y z θ : ℝ} (h : y - z = 2 * θ ∨ z - y = 2 * θ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi) :
    dist (circlePoint (sign i * y)) (circlePoint (sign i * z)) = 2 * Real.sin θ := by
  apply chord_eq _ h0 h1
  rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs] <;> rcases h with h | h
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

/-- The two points at arc distance `α` from a point, in the direction of a robot. -/
theorem robot_place (i : Fin 2) {y α : ℝ} {q : Point} (hq : ‖q‖ = 1)
    (hd : dist (circlePoint (sign i * y)) q = 2 * Real.sin (α / 2)) :
    q = circlePoint (sign i * (y + α)) ∨ q = circlePoint (sign i * (y - α)) := by
  have h := other_point hq hd
  rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs] at h ⊢
  · simpa only [one_mul] using h
  · rcases h with h | h
    · right
      rw [h]
      congr 1
      ring
    · left
      rw [h]
      congr 1
      ring

/-! ## Straight moves -/

/-- After time `u` a robot is `u` away from its start. -/
theorem dist_travel_start (p q : Point) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ dist p q) :
    dist (travel p q u) p = u := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd | hd
  · have hu : u = 0 := by linarith
    rw [hu, travel_zero, dist_self]
  · rw [travel, max_eq_left h0, min_eq_left h1, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm q p]
    exact div_mul_cancel₀ _ hd.ne'

/-- The way back passes the same points. -/
theorem travel_rev (p q : Point) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ dist p q) :
    travel q p (dist p q - u) = travel p q u := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd | hd
  · have hpq : p = q := dist_eq_zero.mp hd.symm
    subst hpq
    rw [travel_self, travel_self]
  · rw [travel, travel, dist_comm q p, max_eq_left h0, min_eq_left h1, max_eq_left (by linarith),
      min_eq_left (by linarith), sub_div, div_self hd.ne']
    module

/-- A robot is `dist p q - u` away from its goal. -/
theorem dist_travel_end (p q : Point) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ dist p q) :
    dist (travel p q u) q = dist p q - u := by
  rw [← travel_rev p q h0 h1, dist_travel_start q p (by linarith) (by rw [dist_comm q p]; linarith)]

/-- Inside a chord the distance to the centre is less than `1`. -/
theorem norm_travel_sq {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ dist p q) : ‖travel p q u‖ ^ 2 = 1 - u * (dist p q - u) := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd | hd
  · have hu : u = 0 := by linarith
    rw [hu, travel_zero, hp]
    ring
  · have hdd : dist p q ^ 2 = 2 - 2 * inner ℝ p q := by
      rw [dist_eq_norm, norm_sub_sq_real, hp, hq]
      ring
    have hqp : ‖q - p‖ = dist p q := by rw [← dist_eq_norm, dist_comm]
    rw [travel, max_eq_left h0, min_eq_left h1, norm_add_sq_real, norm_smul, inner_smul_right,
      inner_sub_right, real_inner_self_eq_norm_sq, hp, hqp, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
    have hin : inner ℝ p q = 1 - dist p q ^ 2 / 2 := by linarith
    rw [hin]
    field_simp
    ring

/-- The first leg of a route. -/
theorem route_first (p q r : Point) {u : ℝ} (hu : u ≤ dist p q) :
    route p q r u = travel p q u := by
  rw [route, ite_eq_left hu]

/-- Walk straight from `p` to `q`, to `r` and to `s`, and stay there. -/
noncomputable def route3 (p q r s : Point) (u : ℝ) : Point :=
  if u ≤ dist p q then travel p q u else route q r s (u - dist p q)

/-- A three-leg route starts at `p`. -/
theorem route3_zero (p q r s : Point) : route3 p q r s 0 = p := by
  rw [route3, ite_eq_left dist_nonneg, travel_zero]

/-- The first leg of a three-leg route. -/
theorem route3_first (p q r s : Point) {u : ℝ} (hu : u ≤ dist p q) :
    route3 p q r s u = travel p q u := by
  rw [route3, ite_eq_left hu]

/-- After its first leg a three-leg route is a two-leg route. -/
theorem route3_later (p q r s : Point) {v : ℝ} (hv : 0 ≤ v) :
    route3 p q r s (dist p q + v) = route q r s v := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [add_zero, route3_first _ _ _ _ le_rfl, travel_eq_end p q le_rfl, route_zero]
  · rw [route3, ite_eq_right (by linarith), add_sub_cancel_left]

/-- A three-leg route started at time `F` has speed at most `1`. -/
theorem route3_speed (p q r s : Point) {F : ℝ} (hF : 0 ≤ F) :
    SpeedBounded 1 (fun t => route3 p q r s (t - F)) := by
  have hFd : 0 ≤ F + dist p q := add_nonneg hF dist_nonneg
  have h := speedBounded_concat hFd (travel_shift_speedBounded p q F) (route_speed q r s hFd) (by
      rw [sub_self, route_zero, travel_eq_end p q (by linarith)])
  have e : (fun t => route3 p q r s (t - F)) = fun t => if t ≤ F + dist p q then travel p q (t - F)
      else route q r s (t - (F + dist p q)) := by
    funext t
    by_cases ht : t ≤ F + dist p q
    · rw [route3, ite_eq_left (by linarith), ite_eq_left ht]
    · rw [route3, ite_eq_right (by intro h; exact ht (by linarith)), ite_eq_right ht, sub_sub]
  rw [e]
  exact h

/-- A straight move between points of the disk stays in the disk. -/
theorem norm_travel_le {p q : Point} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (u : ℝ) :
    ‖travel p q u‖ ≤ 1 := by
  have h := travel_mem_unitDisk (p := p) (q := q)
    (by rwa [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right])
    (by rwa [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right]) u
  rwa [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right] at h

/-- A three-leg route between points of the disk stays in the disk. -/
theorem norm_route3_le {p q r s : Point} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) (u : ℝ) : ‖route3 p q r s u‖ ≤ 1 := by
  rw [route3]
  split_ifs
  · exact norm_travel_le hp hq _
  · exact norm_route_le hq hr hs _

/-! ## Inequalities -/

/-- `α + sin α ≤ π`, strictly for `α < π`. -/
theorem add_sin_le {α : ℝ} (h : α ≤ Real.pi) : α + Real.sin α ≤ Real.pi := by
  have := Real.sin_le (x := Real.pi - α) (by linarith)
  rw [Real.sin_pi_sub] at this
  linarith

/-- `α + sin α < π` for `α < π`. -/
theorem add_sin_lt {α : ℝ} (h : α < Real.pi) : α + Real.sin α < Real.pi := by
  have := Real.sin_lt (x := Real.pi - α) (by linarith)
  rw [Real.sin_pi_sub] at this
  linarith

/-- The rendezvous time, counted from the arrival at the circle. -/
noncomputable def meetAt (α : ℝ) : ℝ := α / 2 + Real.sin (α / 2) + Real.sin α

/-- Up to this search time the finder of the treasure tries both places on its own. -/
noncomputable def aloneTill (α : ℝ) : ℝ :=
  Real.pi - α / 2 + Real.sin (α / 2) - 2 * Real.sin α

/-- The limit `aloneTill α` is positive. -/
theorem aloneTill_pos {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi) : 0 < aloneTill α := by
  have hπ := Real.pi_gt_three
  have hs : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  unfold aloneTill
  by_cases h : α < 2 * Real.pi - 4
  · linarith [Real.sin_le_one α]
  · linarith [add_sin_le h1]

/-- The way back from the rendezvous to the place ahead is short enough. -/
theorem ahead_cost {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi) :
    α + Real.sin α + 2 * |Real.sin (3 * α / 2)| ≤ Real.pi + 2 * Real.sin (α / 2) := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  set s := Real.sin (α / 2) with hs
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have h3 : Real.sin (3 * α / 2) = s * (3 - 4 * s ^ 2) := by
    rw [show 3 * α / 2 = 3 * (α / 2) by ring, Real.sin_three_mul]
    ring
  have hc : Real.cos α = 1 - 2 * s ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  rw [h3, abs_mul, abs_of_nonneg hs0]
  by_cases hα : Real.pi / 2 ≤ α
  · have hcn : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hα (by linarith)
    have habs : |3 - 4 * s ^ 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    nlinarith [add_sin_le h1]
  · have hα := not_le.mp hα
    have hcp : 0 ≤ Real.cos α := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα.le
    rw [abs_of_nonneg (by linarith)]
    have hsb : s ≤ α / 2 := Real.sin_le (by linarith)
    set u := Real.pi / 2 - α with hu
    have hu0 : 0 ≤ u := by linarith
    have hcu : Real.cos α ≤ u := by
      have h := Real.sin_le hu0
      rwa [hu, Real.sin_pi_div_two_sub] at h
    have hsu : Real.sin α ≤ 1 - 2 / Real.pi ^ 2 * u ^ 2 := by
      have h' := Real.cos_le_one_sub_mul_cos_sq (x := u) (by rw [abs_of_nonneg hu0]; linarith)
      rwa [hu, Real.cos_pi_div_two_sub] at h'
    have hq : (2 / 10 : ℝ) ≤ 2 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hprod : s * Real.cos α ≤ α / 2 * u :=
      mul_le_mul hsb hcu hcp (by linarith)
    have hαu : α = Real.pi / 2 - u := by linarith
    have hsu' : Real.sin α ≤ 1 - 2 / 10 * u ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg u)]
    have hfin : s * (3 - 4 * s ^ 2) = 2 * (s * Real.cos α) + s := by
      rw [hc]
      ring
    rw [hfin]
    have hαu2 : α / 2 * u = Real.pi * u / 4 - u ^ 2 / 2 := by
      rw [hu]
      ring
    have hπu : Real.pi * u ≤ 3.15 * u := mul_le_mul_of_nonneg_right hπ'.le hu0
    have hsq : 0 ≤ u ^ 2 - 43 / 44 * u + (43 / 88) ^ 2 := by
      linarith [sq_nonneg (u - 43 / 88), show (u - 43 / 88) ^ 2 = u ^ 2 - 43 / 44 * u + (43 / 88) ^ 2
        by ring]
    linarith

/-! ## The algorithm -/

open Classical in
/-- The time at which robot `i` is first at the treasure if nobody has taken it before. -/
noncomputable def pickTime (w : FetchInstance) (i : Fin 2) : ℝ :=
  if ang i w.treasure ≤ ang i w.exit then 1 + ang i w.treasure
  else if w.treasure = circlePoint (sign i * (ang i w.exit + w.α)) then
    1 + ang i w.exit + 2 * Real.sin (w.α / 2)
  else 1 + ang i w.exit + 2 * Real.sin (w.α / 2) + 2 * Real.sin w.α

/-- Robot `i` is at the treasure before the other robot, or at the same time. -/
def Sees (w : FetchInstance) (i : Fin 2) : Prop := pickTime w i ≤ pickTime w (other i)

/-- Robot `i` finds the treasure in its search, untaken and not after the exit. -/
def Took (w : FetchInstance) (i : Fin 2) : Prop :=
  Sees w i ∧ ang i w.treasure ≤ ang i w.exit

/-- The finder of the treasure goes to the rendezvous (subroutine A3). -/
def Rendezvous (α x : ℝ) : Prop := aloneTill α < x ∧ x ≤ meetAt α ∧ x < α

/-- The rendezvous point: on the chord from the find at the angle `x` to the angle `x - 2α`. -/
noncomputable def meetPoint (α : ℝ) (i : Fin 2) (x : ℝ) : Point :=
  travel (circlePoint (sign i * x)) (circlePoint (sign i * (x - 2 * α))) (meetAt α - x)

open Classical in
/-- The search angle of the own first find of robot `i`. -/
noncomputable def stopAngle (w : FetchInstance) (i : Fin 2) : ℝ :=
  if Took w i then ang i w.treasure else ang i w.exit

open Classical in
/-- The three goals of robot `i` after its first find. -/
noncomputable def goals (w : FetchInstance) (i : Fin 2) : Point × Point × Point :=
  if Took w i then
    if Rendezvous w.α (ang i w.treasure) then (meetPoint w.α i (ang i w.treasure), w.exit, w.exit)
    else (circlePoint (sign i * (ang i w.treasure + w.α)),
      circlePoint (sign i * (ang i w.treasure - w.α)), circlePoint (sign i * (ang i w.treasure - w.α)))
  else (circlePoint (sign i * (ang i w.exit + w.α)),
    if Sees w i ∧ w.treasure = circlePoint (sign i * (ang i w.exit + w.α)) then
      (circlePoint (sign i * ang i w.exit), circlePoint (sign i * ang i w.exit))
    else (circlePoint (sign i * (ang i w.exit - w.α)), circlePoint (sign i * ang i w.exit)))

/-- **The face-to-face algorithm**, with the bound of Theorem 3.1 as deadline. -/
noncomputable def f2fFetch : FetchStrategy where
  γ w i t := if t ≤ 1 + stopAngle w i then baseline i t
    else route3 (baseline i (1 + stopAngle w i)) (goals w i).1 (goals w i).2.1 (goals w i).2.2
      (t - (1 + stopAngle w i))
  T α := 1 + Real.pi - α / 2 + 3 * Real.sin (α / 2)

section Run

variable {w : FetchInstance}

/-- The first find is at an angle in `[0, 2π)`. -/
theorem stopAngle_spec (hw : w.WellFormed) (i : Fin 2) :
    0 ≤ stopAngle w i ∧ stopAngle w i < 2 * Real.pi := by
  unfold stopAngle
  split_ifs
  · exact ⟨(ang_spec i hw.1).1, (ang_spec i hw.1).2.1⟩
  · exact ⟨(ang_spec i hw.2.1).1, (ang_spec i hw.2.1).2.1⟩

/-- Until its first find a robot follows the opposite search. -/
theorem run_before (i : Fin 2) {t : ℝ} (ht : t ≤ 1 + stopAngle w i) :
    f2fFetch.γ w i t = baseline i t := ite_eq_left ht

/-- From its first find on a robot follows its route. -/
theorem run_after (hw : w.WellFormed) (i : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    f2fFetch.γ w i (1 + stopAngle w i + u) = route3 (circlePoint (sign i * stopAngle w i))
      (goals w i).1 (goals w i).2.1 (goals w i).2.2 u := by
  rw [← baseline_add i (stopAngle_spec hw i).1]
  rcases hu.eq_or_lt with rfl | hu
  · rw [add_zero, run_before i le_rfl, route3_zero]
  · refine (ite_eq_right (by linarith)).trans ?_
    rw [add_sub_cancel_left]

/-- The three goals are points of the disk. -/
theorem norm_goals (hw : w.WellFormed) (i : Fin 2) :
    ‖(goals w i).1‖ ≤ 1 ∧ ‖(goals w i).2.1‖ ≤ 1 ∧ ‖(goals w i).2.2‖ ≤ 1 := by
  have hc : ∀ θ, ‖circlePoint θ‖ ≤ 1 := fun θ => (norm_circlePoint θ).le
  unfold goals
  split_ifs
  · exact ⟨norm_travel_le (hc _) (hc _) _, hw.2.1.le, hw.2.1.le⟩
  · exact ⟨hc _, hc _, hc _⟩
  · exact ⟨hc _, hc _, hc _⟩
  · exact ⟨hc _, hc _, hc _⟩

/-- Both sines of the bounds are nonnegative. -/
theorem sines (hw : w.WellFormed) : 0 ≤ Real.sin (w.α / 2) ∧ 0 ≤ Real.sin w.α := by
  have h0 := hw.2.2.1
  have h1 := hw.2.2.2.1
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith),
    Real.sin_nonneg_of_nonneg_of_le_pi h0 h1⟩

/-- The chord to the place ahead. -/
theorem chord_ahead (hw : w.WellFormed) (i : Fin 2) (y : ℝ) :
    dist (circlePoint (sign i * y)) (circlePoint (sign i * (y + w.α))) =
      2 * Real.sin (w.α / 2) :=
  robot_chord i (Or.inr (by ring)) (by linarith [hw.2.2.1])
    (by linarith [hw.2.2.2.1, Real.pi_pos])

/-- The chord to the place behind. -/
theorem chord_behind (hw : w.WellFormed) (i : Fin 2) (y : ℝ) :
    dist (circlePoint (sign i * y)) (circlePoint (sign i * (y - w.α))) =
      2 * Real.sin (w.α / 2) :=
  robot_chord i (Or.inl (by ring)) (by linarith [hw.2.2.1])
    (by linarith [hw.2.2.2.1, Real.pi_pos])

/-- The chord between the place ahead and the place behind. -/
theorem chord_across (hw : w.WellFormed) (i : Fin 2) (y : ℝ) :
    dist (circlePoint (sign i * (y + w.α))) (circlePoint (sign i * (y - w.α))) =
      2 * Real.sin w.α :=
  robot_chord i (Or.inl (by ring)) hw.2.2.1 hw.2.2.2.1

/-- The chord to the point at twice the arc distance behind. -/
theorem chord_double (hw : w.WellFormed) (i : Fin 2) (y : ℝ) :
    dist (circlePoint (sign i * y)) (circlePoint (sign i * (y - 2 * w.α))) = 2 * Real.sin w.α :=
  robot_chord i (Or.inl (by ring)) hw.2.2.1 hw.2.2.2.1

/-- The treasure seen from the exit: ahead or behind. -/
theorem treasure_place (hw : w.WellFormed) (i : Fin 2) :
    w.treasure = circlePoint (sign i * (ang i w.exit + w.α)) ∨
      w.treasure = circlePoint (sign i * (ang i w.exit - w.α)) :=
  robot_place i hw.1 (by rw [(ang_spec i hw.2.1).2.2]; exact hw.2.2.2.2)

/-- The exit seen from the treasure: ahead or behind. -/
theorem exit_place (hw : w.WellFormed) (i : Fin 2) :
    w.exit = circlePoint (sign i * (ang i w.treasure + w.α)) ∨
      w.exit = circlePoint (sign i * (ang i w.treasure - w.α)) :=
  robot_place i hw.2.1 (by rw [(ang_spec i hw.1).2.2, dist_comm]; exact hw.2.2.2.2)

/-- The first goal after finding the exit is the place ahead. -/
theorem goals_exit {i : Fin 2} (h : ¬ Took w i) :
    stopAngle w i = ang i w.exit ∧
      (goals w i).1 = circlePoint (sign i * (ang i w.exit + w.α)) := by
  constructor
  · rw [stopAngle, ite_eq_right h]
  · rw [goals, ite_eq_right h]

/-- **Nobody is at the treasure before its pick time.** -/
theorem run_ne_treasure (hw : w.WellFormed) (i : Fin 2) {v : ℝ} (hv : 0 ≤ v)
    (h : v < pickTime w i) : f2fFetch.γ w i v ≠ w.treasure := by
  obtain ⟨hs, hsα⟩ := sines hw
  by_cases hle : ang i w.treasure ≤ ang i w.exit
  · rw [pickTime, ite_eq_left hle] at h
    have hstop : ang i w.treasure ≤ stopAngle w i := by
      unfold stopAngle
      split_ifs
      · exact le_rfl
      · exact hle
    rw [run_before i (by linarith)]
    exact baseline_ne hw.1 hv h
  · have hnt : ¬ Took w i := fun ht => hle ht.2
    obtain ⟨hst, hg1⟩ := goals_exit hnt
    have hlt := not_le.mp hle
    by_cases hv1 : v ≤ 1 + ang i w.exit
    · rw [run_before i (by rw [hst]; exact hv1)]
      exact baseline_ne hw.1 hv (by linarith)
    have hv1 := not_le.mp hv1
    obtain ⟨u, rfl⟩ : ∃ u, v = 1 + stopAngle w i + u := ⟨v - (1 + stopAngle w i), by ring⟩
    rw [hst] at hv1 h
    rw [run_after hw i (by linarith), hst, hg1]
    have dB := chord_ahead hw i (ang i w.exit)
    by_cases hB : w.treasure = circlePoint (sign i * (ang i w.exit + w.α))
    · rw [pickTime, ite_eq_right hle, ite_eq_left hB] at h
      rw [route3_first _ _ _ _ (by linarith)]
      intro he
      have hd := dist_travel_start (circlePoint (sign i * ang i w.exit))
        (circlePoint (sign i * (ang i w.exit + w.α))) (u := u) (by linarith) (by linarith)
      rw [he, hB, dist_comm, dB] at hd
      linarith
    · rw [pickTime, ite_eq_right hle, ite_eq_right hB] at h
      have hC := (treasure_place hw i).resolve_left hB
      have hns : ¬ (Sees w i ∧ w.treasure = circlePoint (sign i * (ang i w.exit + w.α))) :=
        fun h => hB h.2
      have hg2 : (goals w i).2.1 = circlePoint (sign i * (ang i w.exit - w.α)) := by
        rw [goals, ite_eq_right hnt]
        simp only [ite_eq_right hns]
      by_cases hu : u ≤ 2 * Real.sin (w.α / 2)
      · rw [route3_first _ _ _ _ (by linarith)]
        intro he
        have hd := dist_travel_start (circlePoint (sign i * ang i w.exit))
          (circlePoint (sign i * (ang i w.exit + w.α))) (u := u) (by linarith) (by linarith)
        rw [he, hC, dist_comm, chord_behind hw] at hd
        have hend := travel_eq_end (circlePoint (sign i * ang i w.exit))
          (circlePoint (sign i * (ang i w.exit + w.α))) (u := u) (by linarith)
        exact hB (he.symm.trans hend)
      · obtain ⟨z, rfl⟩ : ∃ z, u = 2 * Real.sin (w.α / 2) + z :=
          ⟨u - 2 * Real.sin (w.α / 2), by ring⟩
        have dBC := chord_across hw i (ang i w.exit)
        rw [← dB, route3_later _ _ _ _ (by linarith), hg2, route_first _ _ _ (by linarith)]
        intro he
        have hd := dist_travel_start (circlePoint (sign i * (ang i w.exit + w.α)))
          (circlePoint (sign i * (ang i w.exit - w.α))) (u := z) (by linarith) (by linarith)
        rw [he, hC, dist_comm, dBC] at hd
        linarith

/-- The robot that is first is at the treasure at its pick time. -/
theorem run_pick (hw : w.WellFormed) {i : Fin 2} (hS : Sees w i) :
    f2fFetch.γ w i (pickTime w i) = w.treasure := by
  obtain ⟨hs, hsα⟩ := sines hw
  by_cases hle : ang i w.treasure ≤ ang i w.exit
  · have hst : stopAngle w i = ang i w.treasure := by rw [stopAngle, ite_eq_left ⟨hS, hle⟩]
    rw [pickTime, ite_eq_left hle, run_before i (by rw [hst]), baseline_add i (ang_spec i hw.1).1]
    exact (ang_spec i hw.1).2.2
  · have hnt : ¬ Took w i := fun ht => hle ht.2
    obtain ⟨hst, hg1⟩ := goals_exit hnt
    have dB := chord_ahead hw i (ang i w.exit)
    by_cases hB : w.treasure = circlePoint (sign i * (ang i w.exit + w.α))
    · rw [pickTime, ite_eq_right hle, ite_eq_left hB, ← hst, run_after hw i (by linarith), hst, hg1,
        route3_first _ _ _ _ (by linarith), travel_eq_end _ _ (by linarith)]
      exact hB.symm
    · have hC := (treasure_place hw i).resolve_left hB
      have hns : ¬ (Sees w i ∧ w.treasure = circlePoint (sign i * (ang i w.exit + w.α))) :=
        fun h => hB h.2
      have hg2 : (goals w i).2.1 = circlePoint (sign i * (ang i w.exit - w.α)) := by
        rw [goals, ite_eq_right hnt]
        simp only [ite_eq_right hns]
      have dBC := chord_across hw i (ang i w.exit)
      rw [pickTime, ite_eq_right hle, ite_eq_right hB, ← hst, add_assoc,
        run_after hw i (by linarith), hst, hg1, hg2, ← dB, route3_later _ _ _ _ (by linarith),
        ← dBC, route_mid]
      exact hC.symm

/-- The treasure is there for the first robot. -/
theorem available_of_sees (hw : w.WellFormed) {i : Fin 2} (hS : Sees w i) {u : ℝ}
    (hu : u ≤ pickTime w i) : f2fFetch.TreasureAvailable w u := by
  intro j v hv hvu
  rcases eq_or_other i j with rfl | rfl
  · exact run_ne_treasure hw _ hv (hvu.trans_le hu)
  · exact run_ne_treasure hw _ hv (hvu.trans_le (hu.trans hS))

/-- If the treasure is still there at the pick time of `i` or later, `i` is the first robot. -/
theorem sees_of_available (hw : w.WellFormed) {i : Fin 2} {u : ℝ} (hu : pickTime w i ≤ u)
    (hav : f2fFetch.TreasureAvailable w u) : Sees w i := by
  by_contra hS
  have hlt : pickTime w (other i) < pickTime w i := not_le.mp hS
  have hS' : Sees w (other i) := by
    unfold Sees
    rw [other_other]
    exact hlt.le
  have h0 : 0 ≤ pickTime w (other i) := by
    obtain ⟨hs, hsα⟩ := sines hw
    have h1 := (ang_spec (other i) hw.1).1
    have h2 := (ang_spec (other i) hw.2.1).1
    unfold pickTime
    split_ifs <;> linarith
  exact hav _ _ h0 (hlt.trans_le hu) (run_pick hw hS')

/-! ## What it means to be first -/

/-- A robot is at the treasure at the latest after trying both places. -/
theorem pickTime_le_far (hw : w.WellFormed) (j : Fin 2) :
    pickTime w j ≤ 1 + ang j w.exit + 2 * Real.sin (w.α / 2) + 2 * Real.sin w.α := by
  obtain ⟨hs, hsα⟩ := sines hw
  unfold pickTime
  split_ifs <;> linarith

/-- If the treasure is ahead of the exit, the first place is enough. -/
theorem pickTime_le_near (hw : w.WellFormed) {j : Fin 2}
    (h : w.treasure = circlePoint (sign j * (ang j w.exit + w.α))) :
    pickTime w j ≤ 1 + ang j w.exit + 2 * Real.sin (w.α / 2) := by
  obtain ⟨hs, hsα⟩ := sines hw
  unfold pickTime
  split_ifs <;> linarith

/-- The treasure is found first and the exit is ahead: the other robot would have been at the
treasure by `2π - x - α + 2 sin (α/2)`. -/
theorem took_ahead (hw : w.WellFormed) {i : Fin 2} (hT : Took w i)
    (hE : w.exit = circlePoint (sign i * (ang i w.treasure + w.α))) :
    ang i w.treasure + w.α ≤ 2 * Real.pi ∧
      ang i w.treasure ≤ 2 * Real.pi - ang i w.treasure - w.α + 2 * Real.sin (w.α / 2) := by
  obtain ⟨hx0, hx2, hx⟩ := ang_spec i hw.1
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  have h1 : ang i w.treasure + w.α ≤ 2 * Real.pi := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have h := ang_le (i := i) hw.2.1 (y := ang i w.treasure + w.α - 2 * Real.pi) (by linarith) (by
      rw [hE]
      rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs]
      · rw [← circlePoint_period (1 * (ang i w.treasure + w.α)) (-1)]
        congr 1; push_cast; ring
      · rw [← circlePoint_period (-1 * (ang i w.treasure + w.α)) 1]
        congr 1; push_cast; ring)
    linarith [hT.2]
  refine ⟨h1, ?_⟩
  have hEj : circlePoint (sign (other i) * (2 * Real.pi - (ang i w.treasure + w.α))) = w.exit := by
    rw [flip_angle_turn, hE]
  have he := ang_le (i := other i) hw.2.1 (by linarith) hEj
  have hTj : w.treasure = circlePoint (sign (other i) * (ang (other i) w.exit + w.α)) := by
    rw [robot_angle_add ((ang_spec (other i) hw.2.1).2.2.trans hEj.symm) w.α,
      show 2 * Real.pi - (ang i w.treasure + w.α) + w.α = 2 * Real.pi - ang i w.treasure by ring,
      flip_angle_turn, hx]
  have hp := pickTime_le_near hw hTj
  have hS : pickTime w i ≤ pickTime w (other i) := hT.1
  rw [pickTime, ite_eq_left hT.2] at hS
  linarith

/-- The treasure is found first and the exit is behind: the search time is less than `α` and not
after the rendezvous time. -/
theorem took_behind (hw : w.WellFormed) {i : Fin 2} (hT : Took w i) (hα : 0 < w.α)
    (hE : w.exit = circlePoint (sign i * (ang i w.treasure - w.α))) :
    ang i w.treasure < w.α ∧ ang i w.treasure ≤ meetAt w.α := by
  obtain ⟨hx0, hx2, hx⟩ := ang_spec i hw.1
  have h1 : ang i w.treasure < w.α := by
    by_contra hlt
    have h := ang_le (i := i) hw.2.1 (y := ang i w.treasure - w.α) (by linarith) hE.symm
    linarith [hT.2]
  refine ⟨h1, ?_⟩
  have hEj : circlePoint (sign (other i) * (w.α - ang i w.treasure)) = w.exit := by
    rw [flip_angle, hE]
    congr 2
    ring
  have he := ang_le (i := other i) hw.2.1 (by linarith) hEj
  have hp := pickTime_le_far hw (other i)
  have hS : pickTime w i ≤ pickTime w (other i) := hT.1
  rw [pickTime, ite_eq_left hT.2] at hS
  unfold meetAt
  linarith

/-- The exit is found first and the treasure is ahead. -/
theorem exit_ahead (hw : w.WellFormed) {i : Fin 2} (hS : Sees w i)
    (hlt : ang i w.exit < ang i w.treasure)
    (hB : w.treasure = circlePoint (sign i * (ang i w.exit + w.α))) :
    ang i w.exit + 4 * Real.sin (w.α / 2) ≤ Real.pi - w.α / 2 + 3 * Real.sin (w.α / 2) := by
  obtain ⟨he0, he2, he⟩ := ang_spec i hw.2.1
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  have hsb : Real.sin (w.α / 2) ≤ w.α / 2 := Real.sin_le (by linarith)
  rcases he0.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  have h1 : ang i w.exit + w.α ≤ 2 * Real.pi := by
    by_contra hlt'
    have hlt' := not_le.mp hlt'
    have h := ang_le (i := i) hw.1 (y := ang i w.exit + w.α - 2 * Real.pi) (by linarith) (by
      rw [hB]
      rcases sign_eq_one_or_neg_one i with hs | hs <;> rw [hs]
      · rw [← circlePoint_period (1 * (ang i w.exit + w.α)) (-1)]
        congr 1; push_cast; ring
      · rw [← circlePoint_period (-1 * (ang i w.exit + w.α)) 1]
        congr 1; push_cast; ring)
    linarith
  have hej : ang (other i) w.exit = 2 * Real.pi - ang i w.exit :=
    ang_eq hw.2.1 (by linarith) (by linarith) (by rw [flip_angle_turn, he])
  have htj := ang_le (i := other i) hw.1 (y := 2 * Real.pi - (ang i w.exit + w.α)) (by linarith)
    (by rw [flip_angle_turn, hB])
  have hS : pickTime w i ≤ pickTime w (other i) := hS
  rw [pickTime, ite_eq_right (not_le.mpr hlt), ite_eq_left hB, pickTime,
    ite_eq_left (by linarith)] at hS
  linarith

/-- The exit is found first and the treasure is behind. -/
theorem exit_behind (hw : w.WellFormed) {i : Fin 2} (hS : Sees w i)
    (hlt : ang i w.exit < ang i w.treasure)
    (hB : w.treasure ≠ circlePoint (sign i * (ang i w.exit + w.α))) :
    ang i w.exit + 4 * Real.sin (w.α / 2) + 2 * Real.sin w.α ≤
      Real.pi - w.α / 2 + 3 * Real.sin (w.α / 2) := by
  obtain ⟨he0, he2, he⟩ := ang_spec i hw.2.1
  have hC := (treasure_place hw i).resolve_left hB
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  obtain ⟨hs, hsα⟩ := sines hw
  have hsb : Real.sin (w.α / 2) ≤ w.α / 2 := Real.sin_le (by linarith)
  have h1 : ang i w.exit < w.α := by
    by_contra hlt'
    have h := ang_le (i := i) hw.1 (y := ang i w.exit - w.α) (by linarith) hC.symm
    linarith
  have hTj : circlePoint (sign (other i) * (w.α - ang i w.exit)) = w.treasure := by
    rw [flip_angle, hC]
    congr 2
    ring
  have hS : pickTime w i ≤ pickTime w (other i) := hS
  rw [pickTime, ite_eq_right (not_le.mpr hlt), ite_eq_right hB] at hS
  rcases he0.eq_or_lt with h0 | h0
  · have hEj : circlePoint (sign (other i) * 0) = w.exit := by
      rw [← he, ← h0, mul_zero, mul_zero]
    have hej : ang (other i) w.exit = 0 := ang_eq hw.2.1 le_rfl (by linarith) hEj
    have hp := pickTime_le_near hw (j := other i) (by
      rw [hej, ← hTj, ← h0]
      congr 2
      ring)
    rw [hej] at hp
    rw [← h0] at hS ⊢
    linarith
  · have hej : ang (other i) w.exit = 2 * Real.pi - ang i w.exit :=
      ang_eq hw.2.1 (by linarith) (by linarith) (by rw [flip_angle_turn, he])
    have htj := ang_le (i := other i) hw.1 (by linarith) hTj
    rw [pickTime, ite_eq_left (by linarith)] at hS
    linarith [add_sin_le hαπ]

/-! ## The rendezvous -/

/-- At the rendezvous rule the arc distance is less than `π`, the search time is positive, and the
walk on the chord is shorter than the chord. -/
theorem Rendezvous.facts {α x : ℝ} (h : Rendezvous α x) (h0 : 0 ≤ α) (h1 : α ≤ Real.pi) :
    α < Real.pi ∧ 0 < x ∧ 0 ≤ meetAt α - x ∧ meetAt α - x < 2 * Real.sin α := by
  obtain ⟨ha, hb, hc⟩ := h
  have hpos := aloneTill_pos h0 h1
  have hS1 := add_sin_le h1
  unfold aloneTill at ha hpos
  unfold meetAt at hb ⊢
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rcases h1.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    rw [h1, Real.sin_pi] at ha hb
    linarith

/-- **If the exit is behind, the other robot is at the rendezvous.** -/
theorem meets_behind (hw : w.WellFormed) {i : Fin 2}
    (hR : Rendezvous w.α (ang i w.treasure))
    (hE : w.exit = circlePoint (sign i * (ang i w.treasure - w.α))) :
    f2fFetch.γ w (other i) (1 + meetAt w.α) = meetPoint w.α i (ang i w.treasure) := by
  obtain ⟨hx0, hx2, hx⟩ := ang_spec i hw.1
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  obtain ⟨hs, hsα⟩ := sines hw
  obtain ⟨hlt, hxp, hy0, hy1⟩ := hR.facts hα0 hαπ
  have hxα := hR.2.2
  have hej : ang (other i) w.exit = w.α - ang i w.treasure :=
    ang_eq hw.2.1 (by linarith) (by linarith) (by
      rw [flip_angle, hE]
      congr 2
      ring)
  have htj : ang (other i) w.treasure = 2 * Real.pi - ang i w.treasure :=
    ang_eq hw.1 (by linarith) (by linarith) (by rw [flip_angle_turn, hx])
  have hnt : ¬ Took w (other i) := by
    intro h
    have := h.2
    rw [hej, htj] at this
    linarith
  obtain ⟨hst, hg1⟩ := goals_exit hnt
  have hD : circlePoint (sign (other i) * (ang (other i) w.exit + w.α)) =
      circlePoint (sign i * (ang i w.treasure - 2 * w.α)) := by
    rw [hej, flip_angle]
    congr 2
    ring
  have hI : circlePoint (sign (other i) * (ang (other i) w.exit - w.α)) =
      circlePoint (sign i * ang i w.treasure) := by
    rw [hej, flip_angle]
    congr 2
    ring
  have dID := chord_double hw i (ang i w.treasure)
  have hne : ¬ (Sees w (other i) ∧
      w.treasure = circlePoint (sign (other i) * (ang (other i) w.exit + w.α))) := by
    rintro ⟨-, h⟩
    rw [hD] at h
    rw [hx, ← h, dist_self] at dID
    linarith
  have hg2 : (goals w (other i)).2.1 = circlePoint (sign i * ang i w.treasure) := by
    rw [← hI, goals, ite_eq_right hnt]
    simp only [ite_eq_right hne]
  have dB := chord_ahead hw (other i) (ang (other i) w.exit)
  have htime : 1 + meetAt w.α = 1 + stopAngle w (other i) + (2 * Real.sin (w.α / 2) +
      (2 * Real.sin w.α - (meetAt w.α - ang i w.treasure))) := by
    rw [hst, hej]
    unfold meetAt
    ring
  rw [htime, run_after hw _ (by linarith), hst, hg1, hg2, ← dB,
    route3_later _ _ _ _ (by linarith), hD, route_first _ _ _ (by rw [dist_comm, dID]; linarith),
    ← dID, travel_rev _ _ hy0 (by linarith)]
  rfl

/-- **If the exit is ahead, the other robot is not at the rendezvous.** -/
theorem not_meets_ahead (hw : w.WellFormed) {i : Fin 2} (hT : Took w i)
    (hR : Rendezvous w.α (ang i w.treasure))
    (hE : w.exit = circlePoint (sign i * (ang i w.treasure + w.α))) :
    f2fFetch.γ w (other i) (1 + meetAt w.α) ≠ meetPoint w.α i (ang i w.treasure) := by
  obtain ⟨hx0, hx2, hx⟩ := ang_spec i hw.1
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  obtain ⟨hs, hsα⟩ := sines hw
  obtain ⟨hlt, hxp, hy0, hy1⟩ := hR.facts hα0 hαπ
  have hS1 := add_sin_lt hlt
  obtain ⟨h2π, hfirst⟩ := took_ahead hw hT hE
  have hej : ang (other i) w.exit = 2 * Real.pi - (ang i w.treasure + w.α) :=
    ang_eq hw.2.1 (by linarith) (by linarith) (by rw [flip_angle_turn, hE])
  have htj : ang (other i) w.treasure = 2 * Real.pi - ang i w.treasure :=
    ang_eq hw.1 (by linarith) (by linarith) (by rw [flip_angle_turn, hx])
  have hnt : ¬ Took w (other i) := by
    intro h
    have := h.2
    rw [hej, htj] at this
    linarith [hR.2.2]
  obtain ⟨hst, hg1⟩ := goals_exit hnt
  have dID := chord_double hw i (ang i w.treasure)
  have hKI : dist (meetPoint w.α i (ang i w.treasure)) w.treasure =
      meetAt w.α - ang i w.treasure := by
    have h := dist_travel_start (circlePoint (sign i * ang i w.treasure))
      (circlePoint (sign i * (ang i w.treasure - 2 * w.α))) hy0 (by linarith)
    unfold meetPoint
    rw [hx] at h ⊢
    exact h
  have hm0 : 0 ≤ meetAt w.α := by linarith
  intro he
  by_cases hc : meetAt w.α ≤ ang (other i) w.exit
  · rw [run_before _ (by rw [hst]; linarith), baseline_add _ hm0] at he
    have hn := norm_travel_sq (norm_circlePoint (sign i * ang i w.treasure))
      (norm_circlePoint (sign i * (ang i w.treasure - 2 * w.α))) hy0 (by linarith)
    rw [dID] at hn
    have hn' : ‖meetPoint w.α i (ang i w.treasure)‖ = 1 := by rw [← he, norm_circlePoint]
    unfold meetPoint at hn'
    rw [hn'] at hn
    have hy : meetAt w.α - ang i w.treasure = 0 := by
      have hz : (meetAt w.α - ang i w.treasure) *
          (2 * Real.sin w.α - (meetAt w.α - ang i w.treasure)) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact h
      · linarith
    rw [hy] at hKI
    have hKT := dist_eq_zero.mp hKI
    rw [hKT] at he
    have h := ang_le hw.1 hm0 he
    linarith [hR.2.2]
  · have hc := not_le.mp hc
    have hTB : circlePoint (sign (other i) * (ang (other i) w.exit + w.α)) = w.treasure := by
      rw [hej, show 2 * Real.pi - (ang i w.treasure + w.α) + w.α = 2 * Real.pi - ang i w.treasure
        by ring, flip_angle_turn, hx]
    have dB := chord_ahead hw (other i) (ang (other i) w.exit)
    rw [hTB] at dB
    have hle : meetAt w.α - ang (other i) w.exit ≤ 2 * Real.sin (w.α / 2) := by
      by_contra hgt
      have hgt := not_le.mp hgt
      have hxm := hR.2.1
      rw [hej] at hgt
      unfold meetAt at hgt hxm
      linarith
    have htime : 1 + meetAt w.α = 1 + stopAngle w (other i) +
        (meetAt w.α - ang (other i) w.exit) := by
      rw [hst]
      ring
    rw [htime, run_after hw _ (by linarith), hst, hg1, hTB,
      route3_first _ _ _ _ (by linarith)] at he
    have hd := dist_travel_end (circlePoint (sign (other i) * ang (other i) w.exit)) w.treasure
      (u := meetAt w.α - ang (other i) w.exit) (by linarith) (by linarith)
    rw [he, hKI, dB, hej] at hd
    unfold meetAt at hd
    linarith

/-! ## Admissibility -/

/-- What robot `i` observes at a point of its search. -/
theorem search_treasure (hw : w.WellFormed) (i : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (hF : y ≤ stopAngle w i) :
    (f2fFetch.γ w i (1 + y) = w.treasure ∧ f2fFetch.TreasureAvailable w (1 + y)) ↔
      (Took w i ∧ ang i w.treasure = y) := by
  have hy2 : y < 2 * Real.pi := hF.trans_lt (stopAngle_spec hw i).2
  rw [run_before i (by linarith), baseline_add i hy]
  constructor
  · rintro ⟨h, hav⟩
    have ht := ang_eq hw.1 hy hy2 h
    have hle : ang i w.treasure ≤ ang i w.exit := by
      by_contra hgt
      rw [stopAngle, ite_eq_right (fun h => hgt h.2)] at hF
      exact hgt (by rw [ht]; exact hF)
    exact ⟨⟨sees_of_available hw (by rw [pickTime, ite_eq_left hle, ht]) hav, hle⟩, ht⟩
  · rintro ⟨hT, rfl⟩
    exact ⟨(ang_spec i hw.1).2.2,
      available_of_sees hw hT.1 (by rw [pickTime, ite_eq_left hT.2])⟩

/-- Robot `i` passes the exit in its search at the angle `ang i w.exit`. -/
theorem search_exit (hw : w.WellFormed) (i : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (hF : y ≤ stopAngle w i) : f2fFetch.γ w i (1 + y) = w.exit ↔ ang i w.exit = y := by
  have hy2 : y < 2 * Real.pi := hF.trans_lt (stopAngle_spec hw i).2
  rw [run_before i (by linarith), baseline_add i hy]
  constructor
  · exact ang_eq hw.2.1 hy hy2
  · rintro rfl
    exact (ang_spec i hw.2.1).2.2

/-- The run up to the first goal depends only on the first find and that goal. -/
theorem run_lead (hw : w.WellFormed) (i : Fin 2) {v : ℝ}
    (hv : v ≤ 1 + stopAngle w i + dist (circlePoint (sign i * stopAngle w i)) (goals w i).1) :
    f2fFetch.γ w i v = if v ≤ 1 + stopAngle w i then baseline i v
      else travel (circlePoint (sign i * stopAngle w i)) (goals w i).1
        (v - (1 + stopAngle w i)) := by
  by_cases h : v ≤ 1 + stopAngle w i
  · rw [ite_eq_left h, run_before i h]
  · have h' := not_le.mp h
    have hr := run_after hw i (u := v - (1 + stopAngle w i)) (by linarith)
    rw [add_sub_cancel] at hr
    rw [ite_eq_right h, hr, route3_first _ _ _ _ (by linarith)]

end Run

/-- An own observation or a meeting that tells two placements apart. -/
def OwnNews (A : FetchStrategy) (w w' : FetchInstance) (i : Fin 2) (s : ℝ) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ s ∧ A.Agree w w' i u ∧ (A.observe w i u ≠ A.observe w' i u ∨
    ∃ j, (A.γ w j u = A.γ w i u) ≠ (A.γ w' j u = A.γ w' i u))

/-- Own news is knowledge in the face-to-face model. -/
theorem OwnNews.learned {A : FetchStrategy} {w w' : FetchInstance} {i : Fin 2} {s : ℝ}
    (h : OwnNews A w w' i s) : A.Learned w w' i s := by
  obtain ⟨u, h0, hu, ha, h | ⟨j, h⟩⟩ := h
  · exact .sees h0 hu ha h
  · exact .meets h0 hu ha h

/-- News is symmetric in the two placements. -/
theorem OwnNews.symm {A : FetchStrategy} {w w' : FetchInstance} {i : Fin 2} {s : ℝ}
    (h : OwnNews A w w' i s) : OwnNews A w' w i s := by
  obtain ⟨u, h0, hu, ha, h⟩ := h
  refine ⟨u, h0, hu, fun v hv hvu => (ha v hv hvu).symm, ?_⟩
  rcases h with h | ⟨j, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨j, h.symm⟩

/-- If the runs of robot `i` differ by time `s`, it had news by then (the placement with its
earlier find first). -/
theorem f2f_news {w w' : FetchInstance} (hw : w.WellFormed) (hw' : w'.WellFormed)
    (hα : w.α = w'.α) {i : Fin 2} (hF : stopAngle w i ≤ stopAngle w' i) {s : ℝ}
    (hne : f2fFetch.γ w i s ≠ f2fFetch.γ w' i s) : OwnNews f2fFetch w w' i s := by
  classical
  have hF0 := (stopAngle_spec hw i).1
  have hs : 1 + stopAngle w i < s := by
    by_contra hle
    have hle := not_lt.mp hle
    exact hne (by rw [run_before i hle, run_before i (by linarith)])
  have hagF : f2fFetch.Agree w w' i (1 + stopAngle w i) := by
    intro v _ hv
    rw [run_before i hv, run_before i (by linarith)]
  by_contra hno
  have hobs : f2fFetch.observe w i (1 + stopAngle w i) =
      f2fFetch.observe w' i (1 + stopAngle w i) := by
    by_contra hd
    exact hno ⟨_, by linarith, hs.le, hagF, Or.inl hd⟩
  have hT : (Took w i ∧ ang i w.treasure = stopAngle w i) ↔
      (Took w' i ∧ ang i w'.treasure = stopAngle w i) := by
    rw [← search_treasure hw i hF0 le_rfl, ← search_treasure hw' i hF0 hF]
    have h := congrArg Prod.fst hobs
    simpa only [FetchStrategy.observe, decide_eq_decide] using h
  have hE : ang i w.exit = stopAngle w i ↔ ang i w'.exit = stopAngle w i := by
    rw [← search_exit hw i hF0 le_rfl, ← search_exit hw' i hF0 hF]
    have h := congrArg Prod.snd hobs
    simpa only [FetchStrategy.observe, decide_eq_decide] using h
  -- equal stops, goals give equal runs
  have hsame : stopAngle w' i = stopAngle w i → goals w' i = goals w i → False := by
    intro h1 h2
    apply hne
    change (if s ≤ 1 + stopAngle w i then _ else _) = (if s ≤ 1 + stopAngle w' i then _ else _)
    rw [h1, h2]
  -- equal stops and first goals give agreement up to the first goal
  have hlead : stopAngle w' i = stopAngle w i → (goals w' i).1 = (goals w i).1 → ∀ v,
      v ≤ 1 + stopAngle w i + dist (circlePoint (sign i * stopAngle w i)) (goals w i).1 →
      f2fFetch.γ w i v = f2fFetch.γ w' i v := by
    intro h1 h2 v hv
    rw [run_lead hw i hv, run_lead hw' i (by rw [h1, h2]; exact hv), h1, h2]
  by_cases hTk : Took w i
  · -- the treasure is found in both
    have hx : stopAngle w i = ang i w.treasure := by rw [stopAngle, ite_eq_left hTk]
    obtain ⟨hTk', hx'⟩ := hT.mp ⟨hTk, hx.symm⟩
    have hstop : stopAngle w' i = stopAngle w i := by rw [← hx', stopAngle, ite_eq_left hTk']
    have hxx : ang i w'.treasure = ang i w.treasure := hx'.trans hx
    by_cases hR : Rendezvous w.α (ang i w.treasure)
    · have hR' : Rendezvous w'.α (ang i w'.treasure) := by rw [← hα, hxx]; exact hR
      have hg : goals w i = (meetPoint w.α i (ang i w.treasure), w.exit, w.exit) := by
        rw [goals, ite_eq_left hTk, ite_eq_left hR]
      have hg' : goals w' i = (meetPoint w.α i (ang i w.treasure), w'.exit, w'.exit) := by
        rw [goals, ite_eq_left hTk', ite_eq_left hR', ← hα, hxx]
      by_cases hEE : w'.exit = w.exit
      · exact hsame hstop (by rw [hg, hg', hEE])
      obtain ⟨-, -, hy0, hy1⟩ := hR.facts hw.2.2.1 hw.2.2.2.1
      have hdK : dist (circlePoint (sign i * stopAngle w i)) (goals w i).1 =
          meetAt w.α - ang i w.treasure := by
        rw [hg, hx, dist_comm]
        exact dist_travel_start _ _ hy0 (by rw [chord_double hw]; exact hy1.le)
      have hlead' := hlead hstop (by rw [hg, hg'])
      rw [hdK, hx, show 1 + ang i w.treasure + (meetAt w.α - ang i w.treasure) =
        1 + meetAt w.α by ring] at hlead'
      have hsm : 1 + meetAt w.α < s := by
        by_contra hle
        exact hne (hlead' s (not_lt.mp hle))
      have hatK : f2fFetch.γ w i (1 + meetAt w.α) = meetPoint w.α i (ang i w.treasure) := by
        have h := run_after hw i (u := meetAt w.α - ang i w.treasure) hy0
        rw [route3_first _ _ _ _ hdK.ge, travel_eq_end _ _ hdK.le, hg, hx] at h
        rw [show 1 + meetAt w.α = 1 + ang i w.treasure + (meetAt w.α - ang i w.treasure) by ring]
        exact h
      have hatK' := (hlead' _ le_rfl).symm.trans hatK
      have hm0 : 0 ≤ 1 + meetAt w.α := by linarith [(ang_spec i hw.1).1]
      apply hno
      refine ⟨1 + meetAt w.α, hm0, hsm.le, fun v _ hv => hlead' v hv, Or.inr ⟨other i, ?_⟩⟩
      rw [hatK, hatK']
      intro heq
      rcases exit_place hw i with h | h <;> rcases exit_place hw' i with h' | h'
      · exact hEE (by rw [h, h', hxx, hα])
      · have hm := meets_behind hw' hR' h'
        rw [← hα, hxx] at hm
        exact not_meets_ahead hw hTk hR h (heq.mpr hm)
      · have hm := not_meets_ahead hw' hTk' hR' h'
        rw [← hα, hxx] at hm
        exact hm (heq.mp (meets_behind hw hR h))
      · exact hEE (by rw [h, h', hxx, hα])
    · have hR' : ¬ Rendezvous w'.α (ang i w'.treasure) := by rw [← hα, hxx]; exact hR
      refine hsame hstop ?_
      rw [goals, goals, ite_eq_left hTk, ite_eq_left hTk', ite_eq_right hR, ite_eq_right hR', ← hα, hxx]
  · -- the exit is found in both
    have hx : stopAngle w i = ang i w.exit := by rw [stopAngle, ite_eq_right hTk]
    have hx' := hE.mp hx.symm
    have hTk' : ¬ Took w' i := by
      intro h
      have h1 : stopAngle w' i = ang i w'.treasure := by rw [stopAngle, ite_eq_left h]
      exact hTk (hT.mpr ⟨h, by linarith [h.2]⟩).1
    have hstop : stopAngle w' i = stopAngle w i := by rw [← hx', stopAngle, ite_eq_right hTk']
    have hxx : ang i w'.exit = ang i w.exit := hx'.trans hx
    have hEE : w'.exit = w.exit := by
      rw [← (ang_spec i hw.2.1).2.2, ← (ang_spec i hw'.2.1).2.2, hxx]
    have hB : (goals w i).1 = circlePoint (sign i * (ang i w.exit + w.α)) := (goals_exit hTk).2
    have hB' : (goals w' i).1 = circlePoint (sign i * (ang i w.exit + w.α)) := by
      rw [(goals_exit hTk').2, hxx, hα]
    have hlead' := hlead hstop (by rw [hB, hB'])
    rw [hB, hx, chord_ahead hw] at hlead'
    -- the observation at the first goal
    have key : ∀ {z : FetchInstance}, z.WellFormed → ¬ Took z i →
        ((f2fFetch.γ z i (1 + ang i z.exit + 2 * Real.sin (z.α / 2)) = z.treasure ∧
          f2fFetch.TreasureAvailable z (1 + ang i z.exit + 2 * Real.sin (z.α / 2))) ↔
        (Sees z i ∧ z.treasure = circlePoint (sign i * (ang i z.exit + z.α)))) := by
      intro z hz hn
      obtain ⟨hs0, -⟩ := sines hz
      have dB := chord_ahead hz i (ang i z.exit)
      have hat : f2fFetch.γ z i (1 + ang i z.exit + 2 * Real.sin (z.α / 2)) =
          circlePoint (sign i * (ang i z.exit + z.α)) := by
        have h := run_after hz i (u := 2 * Real.sin (z.α / 2)) (by linarith)
        rwa [(goals_exit hn).1, (goals_exit hn).2, route3_first _ _ _ _ dB.ge,
          travel_eq_end _ _ dB.le] at h
      rw [hat]
      constructor
      · rintro ⟨h, hav⟩
        exact ⟨sees_of_available hz ((pickTime_le_near hz h.symm)) hav, h.symm⟩
      · rintro ⟨hS, h⟩
        have hgt : ¬ ang i z.treasure ≤ ang i z.exit := fun hle => hn ⟨hS, hle⟩
        exact ⟨h.symm, available_of_sees hz hS
          (by rw [pickTime, ite_eq_right hgt, ite_eq_left h])⟩
    have hk := key hw hTk
    have hk' := key hw' hTk'
    rw [hxx, ← hα] at hk'
    by_cases hiff : (Sees w i ∧ w.treasure = circlePoint (sign i * (ang i w.exit + w.α))) ↔
        (Sees w' i ∧ w'.treasure = circlePoint (sign i * (ang i w.exit + w.α)))
    · refine hsame hstop ?_
      rw [goals, goals, ite_eq_right hTk, ite_eq_right hTk', hxx, ← hα]
      simp only [hiff]
    · obtain ⟨hs0, -⟩ := sines hw
      have hsB : 1 + ang i w.exit + 2 * Real.sin (w.α / 2) < s := by
        by_contra hle
        exact hne (hlead' s (not_lt.mp hle))
      apply hno
      refine ⟨_, by linarith [(ang_spec i hw.2.1).1], hsB.le, fun v _ hv => hlead' v hv,
        Or.inl fun heq => hiff ?_⟩
      rw [← hk, ← hk']
      have h := congrArg Prod.fst heq
      simpa only [FetchStrategy.observe, decide_eq_decide] using h

/-- **The algorithm is admissible** for two face-to-face robots. -/
theorem f2fFetch_admissible : f2fFetch.Admissible .f2f := by
  have hsp : ∀ w : FetchInstance, w.WellFormed → ∀ i, SpeedBounded 1 (f2fFetch.γ w i) := by
    intro w hw i
    have h0 : 0 ≤ 1 + stopAngle w i := by linarith [(stopAngle_spec hw i).1]
    exact speedBounded_concat h0 (baseline_speedBounded i) (route3_speed _ _ _ _ h0)
      (by rw [sub_self, route3_zero])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw i
    rw [run_before i (by linarith [(stopAngle_spec hw i).1]), baseline_origin]
  · intro w hw i s t hs ht
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      simpa using hsp w hw i s t hs hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst), dist_comm]
      simpa using hsp w hw i t s ht hst
  · intro w hw i t ht
    by_cases h : t ≤ 1 + stopAngle w i
    · rw [run_before i h]
      exact norm_baseline_le i ht
    · obtain ⟨h1, h2, h3⟩ := norm_goals hw i
      have hr := run_after hw i (u := t - (1 + stopAngle w i)) (by linarith [not_le.mp h])
      rw [add_sub_cancel] at hr
      rw [hr]
      exact norm_route3_le (norm_circlePoint _).le h1 h2 h3 _
  · intro w w' hw hw' hα i s _ hne
    rcases le_total (stopAngle w i) (stopAngle w' i) with h | h
    · exact (f2f_news hw hw' hα h hne).learned
    · exact (f2f_news hw' hw hα.symm h (Ne.symm hne)).symm.learned

/-! ## Delivery -/

/-- The first robot at the treasure is at the exit by the bound of Theorem 3.1. -/
theorem f2f_carry {w : FetchInstance} (hw : w.WellFormed) {i : Fin 2} (hS : Sees w i) :
    ∃ t, pickTime w i ≤ t ∧ t ≤ f2fFetch.T w.α ∧ f2fFetch.γ w i t = w.exit := by
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hπ := Real.pi_pos
  obtain ⟨hs, hsα⟩ := sines hw
  have hTdef : f2fFetch.T w.α = 1 + Real.pi - w.α / 2 + 3 * Real.sin (w.α / 2) := rfl
  rw [hTdef]
  by_cases hle : ang i w.treasure ≤ ang i w.exit
  · have hTk : Took w i := ⟨hS, hle⟩
    have hst : stopAngle w i = ang i w.treasure := by rw [stopAngle, ite_eq_left hTk]
    rw [pickTime, ite_eq_left hle]
    by_cases hR : Rendezvous w.α (ang i w.treasure)
    · obtain ⟨-, -, hy0, hy1⟩ := hR.facts hα0 hαπ
      have hg : goals w i = (meetPoint w.α i (ang i w.treasure), w.exit, w.exit) := by
        rw [goals, ite_eq_left hTk, ite_eq_left hR]
      have dID := chord_double hw i (ang i w.treasure)
      have hdK : dist (circlePoint (sign i * ang i w.treasure))
          (meetPoint w.α i (ang i w.treasure)) = meetAt w.α - ang i w.treasure := by
        rw [dist_comm]
        exact dist_travel_start _ _ hy0 (by rw [dID]; exact hy1.le)
      -- the exit is near the rendezvous point
      have hball : ∀ r, dist (circlePoint (sign i * ang i w.treasure)) w.exit ≤ r →
          dist (circlePoint (sign i * (ang i w.treasure - 2 * w.α))) w.exit ≤ r →
          dist (meetPoint w.α i (ang i w.treasure)) w.exit ≤ r := by
        intro r h1 h2
        exact (convex_closedBall w.exit r).segment_subset (Metric.mem_closedBall.mpr h1)
          (Metric.mem_closedBall.mpr h2) (travel_mem_segment _ _ _)
      have hKE : meetAt w.α + dist (meetPoint w.α i (ang i w.treasure)) w.exit ≤
          Real.pi - w.α / 2 + 3 * Real.sin (w.α / 2) := by
        have hS1 := add_sin_le hαπ
        rcases exit_place hw i with hE | hE
        · have hc := ahead_cost hα0 hαπ
          have hBD : dist (circlePoint (sign i * (ang i w.treasure - 2 * w.α))) w.exit =
              2 * |Real.sin (3 * w.α / 2)| := by
            have hsq := dist_circlePoint_sq (sign i * (ang i w.treasure - 2 * w.α))
              (sign i * (ang i w.treasure + w.α))
            have hcos : Real.cos (sign i * (ang i w.treasure - 2 * w.α) -
                sign i * (ang i w.treasure + w.α)) = Real.cos (2 * (3 * w.α / 2)) := by
              rcases sign_eq_one_or_neg_one i with h | h <;> rw [h]
              · rw [← Real.cos_neg]
                congr 1
                ring
              · congr 1
                ring
            rw [hcos, Real.cos_two_mul, ← hE] at hsq
            have hsq' : dist (circlePoint (sign i * (ang i w.treasure - 2 * w.α))) w.exit ^ 2 =
                (2 * |Real.sin (3 * w.α / 2)|) ^ 2 := by
              rw [hsq, mul_pow, sq_abs]
              linarith [Real.sin_sq_add_cos_sq (3 * w.α / 2)]
            exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp hsq'
          have h := hball (Real.pi - w.α / 2 + 3 * Real.sin (w.α / 2) - meetAt w.α)
            (by rw [hE, chord_ahead hw]; unfold meetAt; linarith)
            (by rw [hBD]; unfold meetAt; linarith)
          linarith
        · have h := hball (2 * Real.sin (w.α / 2)) (by rw [hE, chord_behind hw])
            (by
              have hd := chord_ahead hw i (ang i w.treasure - 2 * w.α)
              rw [show ang i w.treasure - 2 * w.α + w.α = ang i w.treasure - w.α by ring,
                ← hE] at hd
              exact hd.le)
          unfold meetAt at h ⊢
          linarith
      have hd0 := dist_nonneg (x := meetPoint w.α i (ang i w.treasure)) (y := w.exit)
      refine ⟨1 + ang i w.treasure + ((meetAt w.α - ang i w.treasure) +
        dist (meetPoint w.α i (ang i w.treasure)) w.exit), by linarith, by linarith, ?_⟩
      have h := run_after hw i (u := (meetAt w.α - ang i w.treasure) +
        dist (meetPoint w.α i (ang i w.treasure)) w.exit) (by linarith)
      rw [hst, hg] at h
      rw [h]
      change route3 _ (meetPoint w.α i (ang i w.treasure)) w.exit w.exit _ = _
      rw [← hdK, route3_later _ _ _ _ hd0, route_mid]
    · have hg : goals w i = (circlePoint (sign i * (ang i w.treasure + w.α)),
          circlePoint (sign i * (ang i w.treasure - w.α)),
          circlePoint (sign i * (ang i w.treasure - w.α))) := by
        rw [goals, ite_eq_left hTk, ite_eq_right hR]
      have dB := chord_ahead hw i (ang i w.treasure)
      have dBC := chord_across hw i (ang i w.treasure)
      by_cases hE : w.exit = circlePoint (sign i * (ang i w.treasure + w.α))
      · obtain ⟨-, hfirst⟩ := took_ahead hw hTk hE
        refine ⟨1 + ang i w.treasure + 2 * Real.sin (w.α / 2), by linarith, by linarith, ?_⟩
        have h := run_after hw i (u := 2 * Real.sin (w.α / 2)) (by linarith)
        rw [hst, hg] at h
        rw [h, hE]
        exact (route3_first _ _ _ _ dB.ge).trans (travel_eq_end _ _ dB.le)
      · have hE' := (exit_place hw i).resolve_left hE
        have hαp : 0 < w.α := by
          rcases hα0.eq_or_lt with h0 | h0
          · exact absurd (by rw [hE', ← h0, sub_zero, add_zero]) hE
          · exact h0
        obtain ⟨hxα, hxm⟩ := took_behind hw hTk hαp hE'
        have hxa : ang i w.treasure ≤ aloneTill w.α := by
          by_contra hgt
          exact hR ⟨not_le.mp hgt, hxm, hxα⟩
        unfold aloneTill at hxa
        refine ⟨1 + ang i w.treasure + (2 * Real.sin (w.α / 2) + 2 * Real.sin w.α), by linarith,
          by linarith, ?_⟩
        have h := run_after hw i (u := 2 * Real.sin (w.α / 2) + 2 * Real.sin w.α) (by linarith)
        rw [hst, hg] at h
        rw [h, hE']
        change route3 _ (circlePoint (sign i * (ang i w.treasure + w.α)))
          (circlePoint (sign i * (ang i w.treasure - w.α))) _ _ = _
        rw [← dB, route3_later _ _ _ _ (by linarith), ← dBC, route_mid]
  · have hnt : ¬ Took w i := fun h => hle h.2
    have hlt := not_le.mp hle
    obtain ⟨hst, hg1⟩ := goals_exit hnt
    have hI := (ang_spec i hw.2.1).2.2
    have dB := chord_ahead hw i (ang i w.exit)
    have dBC := chord_across hw i (ang i w.exit)
    have dC := chord_behind hw i (ang i w.exit)
    by_cases hB : w.treasure = circlePoint (sign i * (ang i w.exit + w.α))
    · have hcost := exit_ahead hw hS hlt hB
      have hg2 : (goals w i).2 = (circlePoint (sign i * ang i w.exit),
          circlePoint (sign i * ang i w.exit)) := by
        rw [goals, ite_eq_right hnt]
        exact ite_eq_left ⟨hS, hB⟩
      rw [pickTime, ite_eq_right hle, ite_eq_left hB]
      refine ⟨1 + ang i w.exit + (2 * Real.sin (w.α / 2) + 2 * Real.sin (w.α / 2)), by linarith,
        by linarith, ?_⟩
      have h := run_after hw i (u := 2 * Real.sin (w.α / 2) + 2 * Real.sin (w.α / 2))
        (by linarith)
      rw [hst, hg1, hg2] at h
      rw [h, show 2 * Real.sin (w.α / 2) + 2 * Real.sin (w.α / 2) =
        dist (circlePoint (sign i * ang i w.exit))
          (circlePoint (sign i * (ang i w.exit + w.α))) + 2 * Real.sin (w.α / 2) by rw [dB],
        route3_later _ _ _ _ (by linarith),
        route_end _ _ _ (by rw [dist_self, dist_comm, dB]; linarith), hI]
    · have hcost := exit_behind hw hS hlt hB
      have hg2 : (goals w i).2 = (circlePoint (sign i * (ang i w.exit - w.α)),
          circlePoint (sign i * ang i w.exit)) := by
        rw [goals, ite_eq_right hnt]
        exact ite_eq_right (fun h => hB h.2)
      rw [pickTime, ite_eq_right hle, ite_eq_right hB]
      refine ⟨1 + ang i w.exit + (2 * Real.sin (w.α / 2) +
        (2 * Real.sin w.α + 2 * Real.sin (w.α / 2))), by linarith, by linarith, ?_⟩
      have h := run_after hw i (u := 2 * Real.sin (w.α / 2) +
        (2 * Real.sin w.α + 2 * Real.sin (w.α / 2))) (by linarith)
      rw [hst, hg1, hg2] at h
      rw [h, show 2 * Real.sin (w.α / 2) + (2 * Real.sin w.α + 2 * Real.sin (w.α / 2)) =
        dist (circlePoint (sign i * ang i w.exit))
          (circlePoint (sign i * (ang i w.exit + w.α))) +
          (2 * Real.sin w.α + 2 * Real.sin (w.α / 2)) by rw [dB],
        route3_later _ _ _ _ (by linarith),
        route_end _ _ _ (by
          rw [dBC, dist_comm (circlePoint (sign i * (ang i w.exit - w.α))), dC]), hI]

/-- **Every placement is solved by the bound of Theorem 3.1.** -/
theorem f2fFetch_delivers {w : FetchInstance} (hw : w.WellFormed) :
    f2fFetch.Delivers w (f2fFetch.T w.α) := by
  have main : ∀ i, Sees w i → f2fFetch.Delivers w (f2fFetch.T w.α) := by
    intro i hS
    obtain ⟨t, h1, h2, h3⟩ := f2f_carry hw hS
    have h0 : 0 ≤ pickTime w i := by
      obtain ⟨hs, hsα⟩ := sines hw
      have h1 := (ang_spec i hw.1).1
      have h2 := (ang_spec i hw.2.1).1
      unfold pickTime
      split_ifs <;> linarith
    exact ⟨i, pickTime w i, t, h0, h1, h2, run_pick hw hS, available_of_sees hw hS le_rfl, h3⟩
  rcases le_total (pickTime w 0) (pickTime w 1) with h | h
  · exact main 0 h
  · exact main 1 h

/-- **The face-to-face row**: Theorem 3.1 of [Georgiou2019SearchFetch] (p. 11). For every known arc
distance `α ∈ [0, π]` two face-to-face robots bring the treasure to the exit by time
`1 + π - α/2 + 3 sin (α/2)`. -/
theorem f2fRow : F2fRowUpTo Real.pi := by
  intro α h0 h1
  obtain ⟨w₀, hw₀⟩ := slice_nonempty α h0 h1
  refine ⟨⟨f2fFetch, f2fFetch_admissible⟩, trivial, trivial, trivial, ⟨w₀, trivial, hw₀⟩, ?_⟩
  intro w _ hw
  have hw : w.1.α = α := hw
  refine ⟨f2fFetch_delivers w.2, ?_⟩
  change 1 + Real.pi - w.1.α / 2 + 3 * Real.sin (w.1.α / 2) ≤ _
  rw [hw]

/-- The bound row `fetch_two_f2f_0`: [Georgiou2019SearchFetch] Theorem 3.1. -/
theorem obligation_Georgiou2019SearchFetch_fetch_two_f2f_0 :
    Claims.evacuation.obligation_Georgiou2019SearchFetch_fetch_two_f2f_0_at_model :=
  f2fRow

end MobilityMatters.Survey.EvacuationRows.Fetch
