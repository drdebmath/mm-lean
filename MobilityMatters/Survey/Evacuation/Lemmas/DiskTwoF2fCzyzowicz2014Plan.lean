module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fCzyzowicz2020Plan

@[expose] public section

/-!
# Two face-to-face robots on the disk: Czyzowicz2014

Czyzowicz2014Evacuating, Algorithm A1 and Theorem 1, PDF pp. 4–5 → `c14_meeting_plan` → PROVED.

The `MeetingPlan` of parent task #434 (`Lemmas/DiskTwoF2fPursuit.lean`) for the baselines of
Algorithm A1 at the deadline `T = 5.75` (the source's `∼ 5.74`, Theorem 1, rounded up; EF2: the
score is the absolute time; model and sources audited in task #223; f2f; SE-f2f-hop immaterial
with two robots and one exit).  The paper's maximisation (`cos (α/2) = -1/3`) is not assumed:
the inequality is certified here.

| source | Lean | status |
|---|---|---|
| Algorithm A1, steps 1–2, p. 4: radius `KA`, then the perimeter in opposite directions (continued past the semicircle through the meeting time) | `C14.path`, `C14.base` | DEFINED |
| unit speed of both baselines (segment, arc ≥ chord) | `C14.base_speed` | PROVED |
| the baselines stay in the disk | `C14.base_inside` | PROVED |
| Theorem 1, p. 5: the exit at angle `y` is found at `s = 1 + y`; at `m = (T + s)/2` the other robot is at chord distance `2|sin u|`, `u = (T - 1 + 3y)/4`, and `2|sin u| ≤ (T - s)/2` ⟺ `u + 3|sin u| ≤ 4.75` | `C14.key`, `C14.core` | PROVED |
| the maximisation `u + 3 sin u ≤ 4.75` for `u ≤ π` (`sin u = cos (u - π/2)`, `cos v ≤ 1 - v²/2 + v⁴/24`, polynomial margin `≈ 0.011`, maximum near `v = 0.34`) | `C14.max_lo` | PROVED |
| `u ≥ π`: `|sin u| ≤ u - π` and `y ≤ π` | `C14.max_hi` | PROVED |
| the plan, every exit by its angle `arccos` and side | `c14_meeting_plan` | PROVED |

Coordinates: `K = O = (0, 0)`, `A = (0, 1)`; robot `0` runs clockwise `(sin (t - 1), cos (t - 1))`,
robot `1` is the reflection `x ↦ -x`.  The fixed-midpoint inequality of `MeetingPlan` is the
paper's meeting at `D` (chord `BD` = arc `CD`) in the form `dist p (other m) ≤ (T - s)/2`.
Shared helpers (`C20.pt`, `C20.pt_dist_le`, `C20.arc_sq`, `C20.chord`, `C20.cos_le4`, `C20.pi_b`,
`C20.sphere_sq`) come from the lemma file `Lemmas/DiskTwoF2fCzyzowicz2020Plan.lean`.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

/-- The baseline of the robot exploring clockwise in Algorithm A1: the radius `OA` to
`A = (0, 1)` (angle `0`), then the circle clockwise at unit speed, indefinitely. -/
noncomputable def C14.path (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (0, t) else (Real.sin (t - 1), Real.cos (t - 1))

/-- On the radius segment (`t ≤ 1`) the baseline path is the point `(0, t)` on the `y`-axis. -/
private theorem C14.path_1 {t : ℝ} (h : t ≤ 1) : C14.path t = (0, t) := by
  simp [C14.path, h]

/-- On the circle part (`1 ≤ t`) the baseline path is `(sin (t - 1), cos (t - 1))`; the case `t = 1` agrees with both branches. -/
private theorem C14.path_2 {t : ℝ} (h : 1 ≤ t) : C14.path t = (Real.sin (t - 1), Real.cos (t - 1)) := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [C14.path]
  · simp [C14.path, not_le.2 h]

/-- The two baselines: robot `0` clockwise, robot `1` its reflection in the `y`-axis. -/
noncomputable def C14.base (i : Fin 2) (t : ℝ) : DiskPoint :=
  C20.pt ((if i = 0 then 1 else -1) * (C14.path t).1) (C14.path t).2

/-- The path is 1-Lipschitz: for `s ≤ t` the squared Euclidean distance between `path s` and `path t` is at most `(t - s)^2`. Cases: both on the segment, both on the arc (arc ≥ chord), or through the point `A` at time `1` by the triangle inequality. -/
private theorem C14.path_lip {s t : ℝ} (hst : s ≤ t) :
    ((C14.path s).1 - (C14.path t).1) ^ 2 + ((C14.path s).2 - (C14.path t).2) ^ 2 ≤ (t - s) ^ 2 := by
  rcases le_total t 1 with ht | ht
  · rw [C14.path_1 (hst.trans ht), C14.path_1 ht]; simp only; nlinarith
  rcases le_total s 1 with hs1 | hs1
  · -- through the point `A` at time `1`
    rw [C14.path_1 hs1, C14.path_2 ht]; simp only
    have h1 := Real.sin_sq_add_cos_sq (t - 1)
    have hc : Real.cos (t - 1) ≤ 1 := Real.cos_le_one _
    have ha := C20.arc_sq (t - 1) 0
    simp only [Real.sin_zero, Real.cos_zero, sub_zero] at ha
    -- `|P(s) - P(t)| ≤ |P(s) - A| + |A - P(t)| ≤ (1 - s) + (t - 1)`
    have hd : Real.sqrt ((0 - Real.sin (t - 1)) ^ 2 + (s - Real.cos (t - 1)) ^ 2) ≤ t - s := by
      have e1 : Real.sqrt ((0 - Real.sin (t - 1)) ^ 2 + (s - Real.cos (t - 1)) ^ 2) =
          dist (C20.pt 0 s) (C20.pt (Real.sin (t - 1)) (Real.cos (t - 1))) := (C20.pt_dist _ _ _ _).symm
      rw [e1]
      calc dist (C20.pt 0 s) (C20.pt (Real.sin (t - 1)) (Real.cos (t - 1)))
          ≤ dist (C20.pt 0 s) (C20.pt 0 1) + dist (C20.pt 0 1) (C20.pt (Real.sin (t - 1)) (Real.cos (t - 1))) :=
            dist_triangle _ _ _
        _ ≤ (1 - s) + (t - 1) := by
            refine add_le_add (C20.pt_dist_le (by linarith) (by nlinarith)) (C20.pt_dist_le (by linarith) ?_)
            nlinarith
        _ = t - s := by ring
    rw [Real.sqrt_le_left (by linarith)] at hd
    · exact hd
  · rw [C14.path_2 hs1, C14.path_2 ht]; simp only
    have := C20.arc_sq (s - 1) (t - 1)
    have e : (s - 1 - (t - 1)) ^ 2 = (t - s) ^ 2 := by ring
    linarith

/-- Both baselines have speed at most `1` (`SpeedBounded 1`): reflection in the `y`-axis preserves distances, so this follows from `C14.path_lip`. -/
private theorem C14.base_speed (i : Fin 2) : MobilityMatters.Search.SpeedBounded 1 (C14.base i) := by
  intro s t hs hst
  rw [C14.base, C14.base, one_mul]
  refine C20.pt_dist_le (by linarith) ?_
  have h := C14.path_lip hst
  have := C20.sgn_sq i
  linear_combination h + ((C14.path s).1 - (C14.path t).1) ^ 2 * this

/-- Both baselines start at the centre `0` of the disk at time `0`. -/
private theorem C14.base_start (i : Fin 2) : C14.base i 0 = 0 := by
  rw [C14.base, C14.path_1 (by norm_num)]
  simp [C20.pt_zero]

/-- For every time `t ≥ 0` each baseline stays in the unit disk: the path lies on the radius or on the unit circle, and reflection keeps the norm. -/
private theorem C14.base_inside (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    C14.base i t ∈ MobilityMatters.Search.unitDisk := by
  apply C20.pt_mem
  have := C20.sgn_sq i
  have h : (C14.path t).1 ^ 2 + (C14.path t).2 ^ 2 ≤ 1 := by
    rcases le_total t 1 with h1 | h1
    · rw [C14.path_1 h1]; simp only; nlinarith
    · rw [C14.path_2 h1]; simp only; nlinarith [Real.sin_sq_add_cos_sq (t - 1)]
  calc ((if i = 0 then (1:ℝ) else -1) * (C14.path t).1) ^ 2 + (C14.path t).2 ^ 2
      = ((if i = 0 then (1:ℝ) else -1)) ^ 2 * (C14.path t).1 ^ 2 + (C14.path t).2 ^ 2 := by ring
    _ ≤ 1 := by rw [this, one_mul]; exact h

/-- The maximisation of Theorem 1 on `u ≤ π`: `u + 3 sin u ≤ 4.75`, via
`sin u = cos (u - π/2)` and `cos v ≤ 1 - v²/2 + v⁴/24`. -/
private theorem C14.max_lo {u : ℝ} (h0 : (19 / 16 : ℝ) ≤ u) (h1 : u ≤ Real.pi) :
    3 * Real.sin u ≤ 19 / 4 - u := by
  have hpi := C20.pi_b
  set v := u - Real.pi / 2 with hv
  have hs : Real.sin u = Real.cos v := (Real.cos_sub_pi_div_two u).symm
  have hc : Real.cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 := by
    rw [← Real.cos_abs]
    have := C20.cos_le4 (abs_nonneg v)
    have e2 : |v| ^ 2 = v ^ 2 := sq_abs v
    have e4 : |v| ^ 4 = v ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, e2, ← pow_mul]
    rw [e2, e4] at this; exact this
  have hv0 : -(2 / 5 : ℝ) ≤ v := by rw [hv]; linarith
  have hv1 : v ≤ 8 / 5 := by rw [hv]; linarith
  have hp : v - 3 / 2 * v ^ 2 + v ^ 4 / 8 ≤ 1792 / 10000 := by
    nlinarith [sq_nonneg (v - 34/100), mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hv0),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hv0)) (sq_nonneg (v - 34/100)),
      mul_nonneg (sub_nonneg.2 hv1) (sq_nonneg (v - 34/100)),
      mul_nonneg (sub_nonneg.2 hv0) (sq_nonneg (v - 34/100))]
  rw [hs]
  have hu : u = v + Real.pi / 2 := by rw [hv]; ring
  rw [hu]
  linarith

/-- The case `u ≥ π`: `|sin u| = sin (u - π) ≤ u - π`. -/
private theorem C14.max_hi {u : ℝ} (h0 : Real.pi ≤ u) (h1 : u ≤ (19 / 4 + 3 * Real.pi) / 4) :
    3 * |Real.sin u| ≤ 19 / 4 - u := by
  have hpi := C20.pi_b
  have hs : Real.sin u = -Real.sin (u - Real.pi) := by rw [Real.sin_sub_pi]; ring
  have hn : 0 ≤ Real.sin (u - Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hl : Real.sin (u - Real.pi) ≤ u - Real.pi := Real.sin_le (by linarith)
  rw [hs, abs_neg, abs_of_nonneg hn]
  linarith

/-- Theorem 1 at an exit at angle `y ∈ [0, π]`: found at `s = 1 + y`, the other robot at
`m = (T + s)/2` is at chord distance `2 |sin u|`, `u = (T - 1 + 3y)/4`, and
`(T - s)/2 = (2/3)(T - 1 - u)`. -/
private theorem C14.key {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    2 - 2 * Real.cos (y + ((575 / 100 + (1 + y)) / 2 - 1)) ≤ ((575 / 100 - (1 + y)) / 2) ^ 2 := by
  have hpi := C20.pi_b
  set u := (19 / 4 + 3 * y) / 4 with hu
  have hw : y + ((575 / 100 + (1 + y)) / 2 - 1) = 2 * u := by rw [hu]; ring
  rw [hw, Real.cos_two_mul]
  have hb : 3 * |Real.sin u| ≤ 19 / 4 - u := by
    rcases le_total u Real.pi with h | h
    · have hn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h
      rw [abs_of_nonneg hn]
      exact C14.max_lo (by rw [hu]; linarith) h
    · exact C14.max_hi h (by rw [hu]; linarith)
  have hsq : (3 * Real.sin u) ^ 2 ≤ (19 / 4 - u) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have h1 := Real.sin_sq_add_cos_sq u
  have ey : y = (4 * u - 19 / 4) / 3 := by rw [hu]; ring
  rw [ey]
  nlinarith

/-- The pickup core for an exit at angle `y ∈ [0, π]`: at time `s = 1 + y ∈ [0, 5.75]` the clockwise baseline is at the exit `(sin y, cos y)`, and at the midpoint time `(5.75 + s)/2` the other baseline is within `(5.75 - s)/2` of the exit (squared-distance form), by `C14.key`. -/
private theorem C14.core {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    ∃ s, 0 ≤ s ∧ s ≤ 575 / 100 ∧ C14.path s = (Real.sin y, Real.cos y) ∧
      (Real.sin y + (C14.path ((575 / 100 + s) / 2)).1) ^ 2 +
          (Real.cos y - (C14.path ((575 / 100 + s) / 2)).2) ^ 2 ≤ ((575 / 100 - s) / 2) ^ 2 := by
  have hpi := C20.pi_b
  refine ⟨1 + y, by linarith, by linarith, ?_, ?_⟩
  · rw [C14.path_2 (by linarith)]; simp
  · rw [C14.path_2 (by linarith)]
    simp only
    rw [C20.chord]
    exact C14.key hy0 hyπ

/-- Theorem 1 of Czyzowicz2014Evacuating (Algorithm A1) as a `MeetingPlan` with deadline `T = 5.75`: the two baselines start at the centre, move at unit speed inside the disk, and for every exit the finder and the other robot can meet by the deadline. -/
theorem c14_meeting_plan : Nonempty (MeetingPlan ((575 : ℝ) / 100)) :=
  ⟨⟨C14.base, C14.base_start, C14.base_speed, C14.base_inside,
    pickup_of_core (fun _ _ => rfl) fun _ h0 h1 => C14.core h0 h1⟩⟩

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
