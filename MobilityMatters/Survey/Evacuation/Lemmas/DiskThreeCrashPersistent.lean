module

public import MobilityMatters.Survey.Evacuation.Models.DiskThreeCrash
public import MobilityMatters.Techniques.Trajectories.ExploreBroadcast
public import MobilityMatters.Survey.EvacuationDisk
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Evacuation of the disk, three wireless robots, one crash fault: the asymmetric-persistent algorithm

[Czyzowicz2017Faulty] Theorem 1 / Lemma 3 p. 161-166 (Fig. 3, `γ = 0`): the best
asymmetric-persistent algorithm evacuates by `1 + 2π - β₀ + 2 sin(β₀/2) ≈ 6.30946`, where
`β₀ ≈ 2.96603` is the root of `3β/2 + √3 = 4π/3 + 2 sin(β/2)`. Subtask of hub task 431: the
algorithm as an admissible strategy of the generated model `model_disk_three_crash`, solving
every admitted instance, of cost at most `6310/1000` (the survey's `≈ 6.309`, rounded up).

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2017Faulty] Theorem 1 and Lemma 3, pp. 161–166, rounded upper bound | `persistent_upper` | PROVED |

The strategy takes `β = 2.966` and `γ = 0`. Robots 1 and 2 start their arcs at
the same point and move in opposite directions. Robot 0 starts at angle `2π - β`
and moves counter-clockwise. When the first non-faulty robot reaches the exit,
wireless communication lets all three switch to a straight walk to the exit.

Each pair of non-faulty robots supplies a discovery time and a chord bound for
both members. The opposite-direction bounds use Lemma 2's maximum at half-angle
`π/3`. The same-direction pair stays a fixed chord apart, and the cosine Taylor
bound certifies the rounded deadline. Every non-faulty robot belongs to a
non-faulty pair, and any earlier discovery can only improve the pair's arrival
bound by the triangle inequality.
-/

namespace MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeCrashPersistent

open MobilityMatters.Survey.Evacuation


/-! ## Persistent exploration -/

/-- The plane in which the three robots move, represented as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev CrashPoint := EuclideanSpace ℝ (Fin 2)

/-- The angular parameter `β = 2966 / 1000`, the rounded value of `β₀ ≈ 2.96603` used by the asymmetric-persistent strategy. -/
noncomputable def beta : ℝ := 2966 / 1000

/-- The starting angle `θ = 2 * Real.pi - beta` of robot `0` on the circle; robot `0` then moves counter-clockwise from this angle. -/
noncomputable def theta : ℝ := 2 * Real.pi - beta

/-- The rounded deadline `6310 / 1000`, an upper bound on the strategy cost `1 + 2π - β₀ + 2 sin(β₀/2) ≈ 6.30946`. -/
noncomputable def deadline : ℝ := 6310 / 1000

/-- The angle on the circle at which robot `i` is after arc time `s`. Robot `0` starts at `theta` and increases by `s`; robot `1` starts at `0` and increases by `s`; robot `2` starts at `0` and decreases by `s`. -/
noncomputable def arcAngle (i : Fin 3) (s : ℝ) : ℝ :=
  (if i = 0 then theta else 0) + (if i = 2 then -s else s)

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- Walk from the centre to the circle, then follow the assigned direction. -/
noncomputable def base (i : Fin 3) : ℝ → CrashPoint :=
  glue 1 (go 0 (circlePoint (arcAngle i 0))) (fun s => circlePoint (arcAngle i s))

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- For every robot `i`, the radial leg `go 0 (circlePoint (arcAngle i 0))` reaches the circle point at angle `arcAngle i 0` at time `1`, so the radial and circular pieces of `base i` meet at time `1`. -/
private theorem base_join (i : Fin 3) :
    circlePoint (arcAngle i 0) = go 0 (circlePoint (arcAngle i 0)) 1 := by
  symm
  apply go_reach
  rw [dist_comm]
  exact (Metric.mem_sphere.mp (circlePoint_mem_sphere _)).le

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- For `0 ≤ s`, after the initial radial leg, robot `i` is on the circle at time `1 + s`, at the angle `arcAngle i s`. -/
private theorem base_arc (i : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    base i (1 + s) = circlePoint (arcAngle i s) := by
  unfold base
  exact glue_after (base_join i) hs

open MobilityMatters.Survey.EvacuationDisk in
/-- For `0 ≤ s`, robot `0` is on the circle at time `1 + s` at angle `theta + s`, the specialisation of `base_arc` to `i = 0`. -/
private theorem base_zero_arc {s : ℝ} (hs : 0 ≤ s) :
    base 0 (1 + s) = circlePoint (theta + s) := by
  simp [base_arc _ hs, arcAngle, show (0 : Fin 3) ≠ 2 by decide]

open MobilityMatters.Survey.EvacuationDisk in
/-- For `0 ≤ s`, robot `1` is on the circle at time `1 + s` at angle `s`, the specialisation of `base_arc` to `i = 1`. -/
private theorem base_one_arc {s : ℝ} (hs : 0 ≤ s) :
    base 1 (1 + s) = circlePoint s := by
  simp [base_arc _ hs, arcAngle, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]

open MobilityMatters.Survey.EvacuationDisk in
/-- For `0 ≤ s`, robot `2` is on the circle at time `1 + s` at angle `-s`, the specialisation of `base_arc` to `i = 2`. -/
private theorem base_two_arc {s : ℝ} (hs : 0 ≤ s) :
    base 2 (1 + s) = circlePoint (-s) := by
  simp [base_arc _ hs, arcAngle, show (2 : Fin 3) ≠ 0 by decide]

open MobilityMatters.Survey.EvacuationRows.Split in
/-- Every robot `i` starts at the centre `0` at time `0`. -/
private theorem base_at_start (i : Fin 3) : base i 0 = 0 := by
  unfold base
  rw [glue_before _ _ zero_le_one, go_zero]

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- The base trajectory `base i` of every robot `i` is `Lip1`: it moves at speed at most `1`. -/
private theorem base_lip (i : Fin 3) : Lip1 (base i) := by
  apply glue_lip zero_le_one (go_lip1 _ _) _ (base_join i)
  intro s t _ hst
  refine (dist_circlePoint_le _ _).trans ?_
  unfold arcAngle
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)

open MobilityMatters.Search MobilityMatters.Survey.EvacuationDisk
  MobilityMatters.Survey.EvacuationRows.Split in
/-- For every robot `i` and every time `t`, the base trajectory `base i t` stays in `unitDisk`: on the radial leg it joins `0` to a circle point, and afterwards it stays on the circle. -/
private theorem base_mem (i : Fin 3) (t : ℝ) : base i t ∈ unitDisk := by
  unfold base glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) (Metric.mem_closedBall_self zero_le_one)
      (Metric.sphere_subset_closedBall (circlePoint_mem_sphere _)) _
  · exact Metric.sphere_subset_closedBall (circlePoint_mem_sphere _)

/-! ## Pair deadlines (Lemmas 2 and 3) -/

open MobilityMatters.Survey.EvacuationDisk in
/-- Periodicity of `circlePoint` with period `2 * Real.pi`: subtracting `2 * Real.pi` from the angle does not change the circle point. -/
private theorem crash_circle_sub_period (a : ℝ) :
    circlePoint (a - 2 * Real.pi) = circlePoint a := by
  ext i
  fin_cases i
  · simp [Real.cos_sub_two_pi]
  · simp [Real.sin_sub_two_pi]

open MobilityMatters.Survey.EvacuationDisk in
/-- Chord length on the unit circle: if `a ≤ b` and `b - a ≤ 2 * Real.pi`, then the distance between `circlePoint a` and `circlePoint b` is `2 * Real.sin ((b - a) / 2)`. -/
private theorem crash_chord {a b : ℝ} (hab : a ≤ b) (hfull : b - a ≤ 2 * Real.pi) :
    dist (circlePoint a) (circlePoint b) = 2 * Real.sin ((b - a) / 2) := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (x := (b - a) / 2) (by linarith) (by linarith)
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hsin)).mp
  rw [dist_circlePoint_sq, show a - b = -(2 * ((b - a) / 2)) by ring,
    Real.cos_neg, Real.cos_two_mul_eq_one_sub]
  ring

/-- Lemma 2's objective is maximal at the chord half-angle π/3. -/
private theorem crash_sine_max {z : ℝ} (hz : z ∈ Set.Icc 0 Real.pi) :
    2 * Real.sin z - z ≤ Real.sqrt 3 - Real.pi / 3 := by
  let f : ℝ → ℝ := fun u => 2 * Real.sin u - u
  have hf (u : ℝ) : HasDerivAt f (2 * Real.cos u - 1) u := by
    exact ((Real.hasDerivAt_sin u).const_mul 2).sub (hasDerivAt_id u)
  have hc : Continuous f :=
    (continuous_const.mul Real.continuous_sin).sub continuous_id
  have hd : Differentiable ℝ f := fun u => (hf u).differentiableAt
  have hl : MonotoneOn f (Set.Icc 0 (Real.pi / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn hd.differentiableOn
    intro u hu
    have h := interior_subset hu
    rw [(hf u).deriv]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (Set.mem_Icc.mp h).1 (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi)
      (Set.mem_Icc.mp h).2
    rw [Real.cos_pi_div_three] at hcos
    linarith
  have hr : AntitoneOn f (Set.Icc (Real.pi / 3) Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn hd.differentiableOn
    intro u hu
    have h := interior_subset hu
    rw [(hf u).deriv]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ Real.pi / 3) (Set.mem_Icc.mp h).2 (Set.mem_Icc.mp h).1
    rw [Real.cos_pi_div_three] at hcos
    linarith
  have hmax : f z ≤ f (Real.pi / 3) := by
    by_cases h : z ≤ Real.pi / 3
    · exact hl ⟨hz.1, h⟩ ⟨by positivity, le_rfl⟩ h
    · exact hr ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_of_not_ge h, hz.2⟩ (le_of_not_ge h)
  dsimp [f] at hmax
  rw [Real.sin_pi_div_three] at hmax
  linarith

/-- The rounded angular parameter `beta = 2966 / 1000` is positive. -/
private theorem crash_beta_pos : 0 < beta := by norm_num [beta]

/-- `beta` is smaller than the starting angle `theta = 2 * Real.pi - beta` of robot `0`. -/
private theorem crash_beta_lt_theta : beta < theta := by
  unfold theta beta
  linarith [Real.pi_gt_d6]

/-- The opposite-direction deadline `1 + beta / 2 + 2 * Real.pi / 3 + Real.sqrt 3`, combining the half-arc `beta / 2`, the `2 * Real.pi / 3` sweep bound and Lemma 2's maximum `Real.sqrt 3`, is at most the rounded `deadline`. -/
private theorem crash_opposite_deadline :
    1 + beta / 2 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ deadline := by
  have hsqrt : Real.sqrt 3 < 1.73206 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.73206)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  unfold beta deadline
  linarith [Real.pi_lt_d6]

/-- The same-direction deadline `1 + theta + 2 * Real.sin (beta / 2)`, one radial unit plus the arc `theta` from robot `1`'s starting angle `0` to robot `0`'s starting angle, plus the constant chord `2 * Real.sin (beta / 2)`, is at most the rounded `deadline`. -/
private theorem crash_same_direction_deadline :
    1 + theta + 2 * Real.sin (beta / 2) ≤ deadline := by
  let u := Real.pi / 2 - beta / 2
  have hlo : 0.08779 ≤ u := by
    dsimp [u, beta]
    linarith [Real.pi_gt_d6]
  have hhi : u ≤ 0.088 := by
    dsimp [u, beta]
    linarith [Real.pi_lt_d6]
  have hu : 0 ≤ u := by linarith
  have hcos := (abs_sub_le_iff.mp (Real.cos_bound (x := u) (by rw [abs_of_nonneg hu]; linarith))).1
  rw [abs_of_nonneg hu] at hcos
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.08779) hlo (2 : ℕ)
  have hpow := pow_le_pow_left₀ hu hhi (4 : ℕ)
  rw [← Real.cos_pi_div_two_sub]
  change 1 + theta + 2 * Real.cos u ≤ deadline
  unfold theta beta deadline
  linarith [Real.pi_lt_d6]

/-- Either member's visit certifies both chord arrivals at the deadline. -/
private theorem crash_pair_hit {a b : Fin 3} {t : ℝ} {x : CrashPoint} (ht : 0 ≤ t)
    (hvisit : base a t = x ∨ base b t = x)
    (hbound : t + dist (base a t) (base b t) ≤ deadline) :
    ∃ t, 0 ≤ t ∧ (base a t = x ∨ base b t = x) ∧
      t + dist (base a t) x ≤ deadline ∧ t + dist (base b t) x ≤ deadline := by
  refine ⟨t, ht, hvisit, ?_, ?_⟩
  · rcases hvisit with h | h
    · rw [h, dist_self]
      linarith [dist_nonneg (x := base a t) (y := base b t)]
    · rwa [← h]
  · rcases hvisit with h | h
    · rwa [← h, dist_comm (base b t) (base a t)]
    · rw [h, dist_self]
      linarith [dist_nonneg (x := base a t) (y := base b t)]

open MobilityMatters.Survey.EvacuationDisk in
/-- Two robots advance from the ends of an arc towards one another, as in Lemma 2. -/
private theorem crash_opposite_sweep {a b : Fin 3} {start left right φ : ℝ}
    (ht : 0 ≤ start) (hleft : left ≤ φ) (hright : φ ≤ right)
    (hfull : right - left ≤ 2 * Real.pi)
    (ha : ∀ s, 0 ≤ s → base a (start + s) = circlePoint (left + s))
    (hb : ∀ s, 0 ≤ s → base b (start + s) = circlePoint (right - s))
    (hbound : start + (right - left) / 2 - Real.pi / 3 + Real.sqrt 3 ≤ deadline) :
    ∃ t, 0 ≤ t ∧ (base a t = circlePoint φ ∨ base b t = circlePoint φ) ∧
      t + dist (base a t) (circlePoint φ) ≤ deadline ∧
      t + dist (base b t) (circlePoint φ) ≤ deadline := by
  let s := min (φ - left) (right - φ)
  have hs : 0 ≤ s := le_min (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)
  have hsl : s ≤ φ - left := min_le_left _ _
  have hsr : s ≤ right - φ := min_le_right _ _
  have horder : left + s ≤ right - s := by linarith
  have hgap : right - s - (left + s) ≤ 2 * Real.pi := by linarith
  have hcost := crash_sine_max (z := (right - s - (left + s)) / 2)
    ⟨by linarith, by linarith⟩
  apply crash_pair_hit (t := start + s) (by linarith)
  · by_cases h : φ - left ≤ right - φ
    · left
      rw [ha s hs, show left + s = φ by dsimp [s]; rw [min_eq_left h]; ring]
    · right
      rw [hb s hs, show right - s = φ by dsimp [s]; rw [min_eq_right (le_of_not_ge h)]; ring]
  · rw [ha s hs, hb s hs, crash_chord horder hgap]
    linarith

open MobilityMatters.Survey.EvacuationDisk in
/-- For an exit `x` on the unit sphere (`hx`), robots `0` and `1` together discover it: some time `t ≥ 0` has `base 0 t = x` or `base 1 t = x`, and from that time each of the two robots reaches `x` by `deadline` (`t + dist (base i t) x ≤ deadline` for both). -/
private theorem pair_zero_one (x : CrashPoint) (hx : x ∈ Metric.sphere (0 : CrashPoint) 1) :
    ∃ t, 0 ≤ t ∧ (base 0 t = x ∨ base 1 t = x) ∧
      t + dist (base 0 t) x ≤ deadline ∧ t + dist (base 1 t) x ≤ deadline := by
  obtain ⟨φ, hφ0, hφfull, hφ⟩ := exists_angle ⟨x, hx⟩
  change circlePoint φ = x at hφ
  rw [← hφ]
  have hchord (s : ℝ) (hs : 0 ≤ s) :
      dist (base 0 (1 + s)) (base 1 (1 + s)) = 2 * Real.sin (beta / 2) := by
    rw [base_zero_arc hs, base_one_arc hs, dist_comm,
      crash_chord (show s ≤ theta + s by linarith [crash_beta_pos, crash_beta_lt_theta])
        (show theta + s - s ≤ 2 * Real.pi by unfold theta; linarith [crash_beta_pos]),
      show (theta + s - s) / 2 = Real.pi - beta / 2 by unfold theta; ring,
      Real.sin_pi_sub]
  by_cases h : φ ≤ theta
  · apply crash_pair_hit (t := 1 + φ) (by linarith)
    · exact Or.inr (base_one_arc hφ0)
    · rw [hchord φ hφ0]
      linarith [crash_same_direction_deadline]
  · have hs : 0 ≤ φ - theta := by linarith
    apply crash_pair_hit (t := 1 + (φ - theta)) (by linarith)
    · left
      rw [base_zero_arc hs, show theta + (φ - theta) = φ by ring]
    · rw [hchord _ hs]
      have hβ : φ - theta ≤ beta := by unfold theta; linarith
      linarith [crash_same_direction_deadline, crash_beta_lt_theta]

open MobilityMatters.Survey.EvacuationDisk in
/-- For an exit `x` on the unit sphere (`hx`), robots `0` and `2` together discover it: some time `t ≥ 0` has `base 0 t = x` or `base 2 t = x`, and from that time each of the two robots reaches `x` by `deadline` (`t + dist (base i t) x ≤ deadline` for both). -/
private theorem pair_zero_two (x : CrashPoint) (hx : x ∈ Metric.sphere (0 : CrashPoint) 1) :
    ∃ t, 0 ≤ t ∧ (base 0 t = x ∨ base 2 t = x) ∧
      t + dist (base 0 t) x ≤ deadline ∧ t + dist (base 2 t) x ≤ deadline := by
  obtain ⟨φ, hφ0, hφfull, hφ⟩ := exists_angle ⟨x, hx⟩
  change circlePoint φ = x at hφ
  rw [← hφ]
  by_cases h : φ ≤ theta
  · apply crash_opposite_sweep (start := 1 + beta) (left := 0) (right := theta)
      (by linarith [crash_beta_pos]) hφ0 h
    · unfold theta
      linarith [crash_beta_pos]
    · intro s hs
      rw [show 1 + beta + s = 1 + (beta + s) by ring,
        base_zero_arc (add_nonneg crash_beta_pos.le hs),
        show theta + (beta + s) = s + 2 * Real.pi by unfold theta; ring, zero_add]
      simpa only [add_sub_cancel_right] using crash_circle_sub_period (s + 2 * Real.pi) |>.symm
    · intro s hs
      rw [show 1 + beta + s = 1 + (beta + s) by ring,
        base_two_arc (add_nonneg crash_beta_pos.le hs),
        show -(beta + s) = (theta - s) - 2 * Real.pi by unfold theta; ring,
        crash_circle_sub_period]
    · unfold theta
      linarith [crash_opposite_deadline]
  · apply crash_opposite_sweep (start := 1) (left := theta) (right := 2 * Real.pi)
      (by norm_num) (le_of_not_ge h) hφfull
    · linarith [crash_beta_pos, crash_beta_lt_theta]
    · exact fun _ hs => base_zero_arc hs
    · intro s hs
      rw [base_two_arc hs, show -s = (2 * Real.pi - s) - 2 * Real.pi by ring,
        crash_circle_sub_period]
    · unfold theta
      linarith [crash_opposite_deadline, Real.pi_pos]

open MobilityMatters.Survey.EvacuationDisk in
/-- For an exit `x` on the unit sphere (`hx`), robots `1` and `2` together discover it: some time `t ≥ 0` has `base 1 t = x` or `base 2 t = x`, and from that time each of the two robots reaches `x` by `deadline` (`t + dist (base i t) x ≤ deadline` for both). -/
private theorem pair_one_two (x : CrashPoint) (hx : x ∈ Metric.sphere (0 : CrashPoint) 1) :
    ∃ t, 0 ≤ t ∧ (base 1 t = x ∨ base 2 t = x) ∧
      t + dist (base 1 t) x ≤ deadline ∧ t + dist (base 2 t) x ≤ deadline := by
  obtain ⟨φ, hφ0, hφfull, hφ⟩ := exists_angle ⟨x, hx⟩
  change circlePoint φ = x at hφ
  rw [← hφ]
  apply crash_opposite_sweep (start := 1) (left := 0) (right := 2 * Real.pi)
    (by norm_num) hφ0 hφfull
  · simp
  · intro s hs
    simpa only [zero_add] using base_one_arc hs
  · intro s hs
    rw [base_two_arc hs, show -s = (2 * Real.pi - s) - 2 * Real.pi by ring,
      crash_circle_sub_period]
  · linarith [crash_opposite_deadline, crash_beta_pos]

/-! ## First non-faulty discovery and wireless broadcast -/

open MobilityMatters.Assemble.Search in
/-- The set of discovery times for `w`: times `t ≥ 0` at which some non-faulty robot `j` (`j.val ∉ w.faulty`) is at the hidden exit, `base j t = w.hidden`. -/
def hitTimes (w : SearchInstance) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ j : Fin 3, j.val ∉ w.faulty ∧ base j t = w.hidden}

open MobilityMatters.Assemble.Search in
/-- The first non-faulty discovery time in `w`, defined as the infimum `sInf (hitTimes w)` of the discovery times in `hitTimes w`. -/
noncomputable def firstHit (w : SearchInstance) : ℝ := sInf (hitTimes w)

open MobilityMatters.Assemble.Search in
private theorem firstHit_nonneg (w : SearchInstance) : 0 ≤ firstHit w :=
  Real.sInf_nonneg (fun _ ht => ht.1)

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationDisk.WirelessLower
  MobilityMatters.Survey.EvacuationRows.Split in
private theorem firstHit_spec {w : SearchInstance} (hne : (hitTimes w).Nonempty) :
    IsLeast (hitTimes w) (firstHit w) := by
  classical
  choose! a ha0 hax hamin using
    fun (i : Fin 3) (hi : ∃ t, 0 ≤ t ∧ base i t = w.hidden) =>
      hit_spec (base_lip i).speedBounded hi
  let visitors := Finset.univ.filter
    (fun i : Fin 3 => i.val ∉ w.faulty ∧ ∃ t, 0 ≤ t ∧ base i t = w.hidden)
  obtain ⟨t, ht, j, hj, hjx⟩ := hne
  have hv : visitors.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, t, ht, hjx⟩⟩
  obtain ⟨i, hi, hmin⟩ := visitors.exists_min_image a hv
  obtain ⟨hif, hit⟩ := (Finset.mem_filter.mp hi).2
  have hleast : IsLeast (hitTimes w) (a i) := by
    refine ⟨⟨ha0 i hit, i, hif, hax i hit⟩, ?_⟩
    rintro u ⟨hu, k, hk, hkx⟩
    have hkv : k ∈ visitors :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, u, hu, hkx⟩
    exact (hmin k hkv).trans (hamin k ⟨u, hu, hkx⟩ u hu hkx)
  rw [firstHit, hleast.csInf_eq]
  exact hleast

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationRows.Split in
/-- A report comes from the first non-faulty robot at the exit. The robots then
take straight legs to the exit and stay there. -/
noncomputable def run (w : SearchInstance) (i : Fin 3) : ℝ → CrashPoint :=
  glue (firstHit w) (base i) (go (base i (firstHit w)) w.hidden)

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationRows.Split in
private theorem run_before (w : SearchInstance) (i : Fin 3) {t : ℝ} (ht : t ≤ firstHit w) :
    run w i t = base i t :=
  glue_before _ _ ht

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationRows.Split in
private theorem run_lip (w : SearchInstance) (i : Fin 3) : Lip1 (run w i) :=
  glue_lip (firstHit_nonneg w) (base_lip i) (go_lip1 _ _) (go_zero _ _)

open MobilityMatters.Search MobilityMatters.Assemble.Search
  MobilityMatters.Survey.EvacuationRows.Split in
private theorem run_mem {w : SearchInstance} (hx : w.hidden ∈ unitDisk)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) : run w i t ∈ unitDisk :=
  glue_mem (fun t _ => base_mem i t)
    (fun t _ => go_mem (convex_closedBall _ _) (base_mem i _) hx t) t ht

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationRows.Split in
/-- A deadline certificate at any non-faulty hit bounds the arrival time
after the actual first broadcast. -/
private theorem run_reach {w : SearchInstance} {i : Fin 3} {t : ℝ}
    (ht : t ∈ hitTimes w) (hcost : t + dist (base i t) w.hidden ≤ deadline) :
    run w i deadline = w.hidden := by
  have hF := firstHit_nonneg w
  have hFt := (firstHit_spec ⟨t, ht⟩).2 ht
  have hspeed := base_lip i (firstHit w) t hF hFt
  have htri := dist_triangle (base i (firstHit w)) (base i t) w.hidden
  have hleg : dist (base i (firstHit w)) w.hidden ≤ deadline - firstHit w := by
    linarith
  have htime : 0 ≤ deadline - firstHit w := dist_nonneg.trans hleg
  unfold run
  rw [← add_sub_cancel (firstHit w) deadline, glue_after (go_zero _ _) htime]
  exact go_reach _ _ hleg

open MobilityMatters.Assemble.Search in
noncomputable def alg : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => run w i t
  T := deadline
  reports := fun w i t =>
    if i.val ∈ w.faulty then none else if run w i t = w.hidden then some w.hidden else none

open MobilityMatters.Search MobilityMatters.Assemble.Search
  MobilityMatters.Assemble.Search.Compose in
private theorem disk_facts {w : SearchInstance} (hw : WellFormed Models.parts_disk_three_crash w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧
      w.hidden ∈ Metric.sphere (0 : CrashPoint) 1 := by
  obtain ⟨-, hex, hdom, -⟩ := hw
  obtain ⟨hS, hD, hstart, hhidden⟩ := hdom
  have hcard : w.exits.card = 1 := hex
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a = w.hidden := by
    rw [ha] at hhidden
    exact (Finset.mem_singleton.mp hhidden).symm
  exact ⟨by rw [ha, ha'], hstart, hD, hS⟩

open MobilityMatters.Assemble.Search in
private theorem firstHit_found {w : SearchInstance} (hne : (hitTimes w).Nonempty) :
    ∃ j : Fin 3, j.val ∉ w.faulty ∧ Found alg w j (firstHit w) := by
  obtain ⟨hF, j, hj, hjx⟩ := (firstHit_spec hne).1
  refine ⟨j, hj, firstHit w, hF, le_rfl, ?_⟩
  change run w j (firstHit w) = w.hidden
  rw [run_before w j le_rfl, hjx]

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose
  MobilityMatters.Assemble.Search.Assumptions MobilityMatters.Survey.EvacuationRows.Split in
private theorem alg_admissible
    (hfind : ∀ w, WellFormed Models.parts_disk_three_crash w → (hitTimes w).Nonempty) :
    Admissible Models.parts_disk_three_crash alg := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw r i
    exact (run_before w i (firstHit_nonneg w)).trans
      ((base_at_start i).trans (disk_facts hw).2.1.symm)
  · intro w _ i
    exact (run_lip w i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, -, hD, hS⟩ := disk_facts hw
    change run w i t ∈ w.domain
    rw [hD]
    exact run_mem (Metric.sphere_subset_closedBall hS) i t ht
  · intro w w' hw hw' _ r i s hdiff
    have hne : run w i s ≠ run w' i s := hdiff
    by_cases h : firstHit w < s
    · obtain ⟨j, hj, hfound⟩ := firstHit_found (hfind w hw)
      exact ⟨j, firstHit w, firstHit_nonneg w, h.le, Or.inl ⟨h.le, hj, hfound⟩⟩
    · have h' : firstHit w' < s := by
        by_contra! hs
        exact hne ((run_before w i (not_lt.mp h)).trans (run_before w' i hs).symm)
      obtain ⟨j, hj, hfound⟩ := firstHit_found (hfind w' hw')
      exact ⟨j, firstHit w', firstHit_nonneg w', h'.le, Or.inr ⟨h'.le, hj, hfound⟩⟩
  · intro w _
    change CrashFaultsOf (faultyRobots w) (fun i t => run w i t) w.hidden (alg.reports w)
    constructor
    · intro i hi
      have hif : i.val ∉ w.faulty := by simpa [faultyRobots] using hi
      exact reports_reliable (r := fun j t =>
        if run w j t = w.hidden then some w.hidden else none) (fun _ _ => rfl) i |>.imp
        (fun h t ht => by simpa [alg, hif] using h t ht)
        (fun h t y hy => h t y (by simpa [alg, hif] using hy))
    · intro i hi t y hy
      have hif : i.val ∈ w.faulty := by simpa [faultyRobots] using hi
      simp [alg, hif] at hy
  · exact Model.Algorithm.Deterministic.admitsCoinFree _ (fun _ _ _ _ _ => rfl)
  · intro w i
    rfl

/-! ## Deadline for every non-faulty robot -/

private theorem one_honest {F : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (hcard : F.card ≤ 1) :
    a ∉ F ∨ b ∉ F := by
  by_contra! h
  have hsub : ({a, b} : Finset ℕ) ⊆ F := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h.1
    · exact h.2
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hsize
  omega

open MobilityMatters.Assemble.Search in
private theorem hit_from_pair {w : SearchInstance} {a b i : Fin 3}
    (ha : a.val ∉ w.faulty) (hb : b.val ∉ w.faulty) (hi : i = a ∨ i = b)
    (h : ∃ t, 0 ≤ t ∧ (base a t = w.hidden ∨ base b t = w.hidden) ∧
      t + dist (base a t) w.hidden ≤ deadline ∧ t + dist (base b t) w.hidden ≤ deadline) :
    ∃ t ∈ hitTimes w, t + dist (base i t) w.hidden ≤ deadline := by
  obtain ⟨t, ht, hfind, hta, htb⟩ := h
  have hhit : t ∈ hitTimes w := by
    refine ⟨ht, ?_⟩
    rcases hfind with hax | hbx
    · exact ⟨a, ha, hax⟩
    · exact ⟨b, hb, hbx⟩
  refine ⟨t, hhit, ?_⟩
  rcases hi with rfl | rfl
  · exact hta
  · exact htb

open MobilityMatters.Assemble.Search in
private theorem timely_hit {w : SearchInstance} (hx : w.hidden ∈ Metric.sphere (0 : CrashPoint) 1)
    (hcard : w.faulty.card ≤ 1) (i : Fin 3) (hi : i.val ∉ w.faulty) :
    ∃ t ∈ hitTimes w, t + dist (base i t) w.hidden ≤ deadline := by
  fin_cases i
  · rcases one_honest (a := 1) (b := 2) (by decide) hcard with h1 | h2
    · exact hit_from_pair hi h1 (Or.inl rfl) (pair_zero_one _ hx)
    · exact hit_from_pair hi h2 (Or.inl rfl) (pair_zero_two _ hx)
  · rcases one_honest (a := 0) (b := 2) (by decide) hcard with h0 | h2
    · exact hit_from_pair h0 hi (Or.inr rfl) (pair_zero_one _ hx)
    · exact hit_from_pair hi h2 (Or.inl rfl) (pair_one_two _ hx)
  · rcases one_honest (a := 0) (b := 1) (by decide) hcard with h0 | h1
    · exact hit_from_pair h0 hi (Or.inr rfl) (pair_zero_two _ hx)
    · exact hit_from_pair h1 hi (Or.inr rfl) (pair_one_two _ hx)

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
private theorem hit_nonempty (w : SearchInstance) (hw : WellFormed Models.parts_disk_three_crash w) :
    (hitTimes w).Nonempty := by
  have hS := (disk_facts hw).2.2.2
  have hcard : w.faulty.card ≤ 1 := hw.2.2.2.2.2.1
  rcases one_honest (a := 0) (b := 1) (by decide) hcard with h0 | h1
  · obtain ⟨t, ht, -⟩ := timely_hit hS hcard 0 h0
    exact ⟨t, ht⟩
  · obtain ⟨t, ht, -⟩ := timely_hit hS hcard 1 h1
    exact ⟨t, ht⟩

/-- **[Czyzowicz2017Faulty] Theorem 1 (Lemma 3)** in the generated model: an admissible
algorithm of `disk_three_crash` of cost at most `6.310` in every instance, solving every
instance it admits. -/
theorem persistent_upper :
    ∃ A : Models.model_disk_three_crash.Algo,
      (∀ w, Models.model_disk_three_crash.cost A w ≤ (6310 : ℝ) / 1000) ∧
      ∀ w, Models.model_disk_three_crash.admits A w →
        Models.model_disk_three_crash.Solves A w := by
  refine ⟨⟨alg, alg_admissible hit_nonempty⟩, fun w => ?_, fun w _ => ?_⟩
  · change alg.dist.expect (fun _ => deadline) ≤ _
    rw [MobilityMatters.Assemble.Search.SearchDistribution.expect_const]
    exact le_rfl
  · show ∀ i : Fin 3, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ deadline ∧
      ∃ e ∈ w.1.exits, run w.1 i t = e
    intro i hi
    obtain ⟨hex, -, -, hS⟩ := disk_facts w.2
    have hcard : w.1.faulty.card ≤ 1 := w.2.2.2.2.2.2.1
    obtain ⟨t, ht, hcost⟩ := timely_hit hS hcard i hi
    refine ⟨deadline, by norm_num [deadline], le_rfl, w.1.hidden, ?_, run_reach ht hcost⟩
    rw [hex]
    exact Finset.mem_singleton_self _

end MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeCrashPersistent
