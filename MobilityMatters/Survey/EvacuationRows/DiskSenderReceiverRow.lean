module

public import MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoSr
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSr

@[expose] public section

/-!
# The sender/receiver disk evacuation in time `π + 2` over the generated model

[Georgiou2022Asymmetric], Theorem 4 (Algorithm 1, Lemmas 5, 10, 11): two unit-speed robots
start at the centre of the unit disk; robot `0` is a **Sender** (it transmits to the other at
any distance), robot `1` a **Receiver** (it tells the Sender only when they meet); both
communicate face to face.  They evacuate through an unknown exit of the boundary in time at
most `π + 2`.

## The statement

`Claims.evacuation.obligation_Georgiou2022Asymmetric_disk_two_sr_0 Models.model_disk_two_sr _`
unfolds to

`RClaim model_disk_two_sr finite finite finite (RBound.atMost (π + 2))`, that is:
there is a `SearchStrategy` `A` that is `Admissible parts_disk_two_sr` (two robots; start at
the centre; unit speed; in the unit disk; `CommOk .sr` for every pair of well-formed instances
— channel and discovery in the same run; reliable reports; deterministic; nominal speed `1`),
whose cost `A.dist.expect (fun _ => A.T)` is at most `π + 2`, which admits some instance, and
which solves every admitted instance: every robot is at the exit at some time
`t ∈ [0, A.T]`.  We take `A.T = π + 2` and show that both robots are at the exit **at the time
`π + 2` exactly**, for every exit.

## The strategy (`P = (1 - π/2, 0) = meetingPoint 0`, `M_t = meetingPoint t`)

Without news (the *base* runs, the same for every exit):

* Sender (`senderBase`): S1 the segment from `0` to `cycle 1` (time `[0, 1]`), S2 the arc
  `cycle t` counter-clockwise to `cycle π` (time `[1, π]`), S3 the segment from `cycle π` to
  `P` (time `[π, 2 + π/2]`, length `2 - π/2`), S4 the curve `senderCurve (t - (2 + π/2))`
  (time `[2 + π/2, 2 + π]`; at time `2 + π/2 + t/2` it is at `M_t`), then it stays at
  `cycle (-π)`.  Speed of S4: `DiskSenderSpeed.senderCurve_dist_le` (Lemma 11).
* Receiver (`receiverBase`): R1 the segment from `0` to `cycle 1`, R2 the arc `cycle (2 - t)`
  clockwise (time `t ≥ 1`).

The exit is `cycle θ` with `θ ∈ (-π, π]` (`exitAngle`).  Three cases:

* **(A) `1 ≤ θ ≤ π`** (Claim 7): the Sender is at the exit at time `θ` (S2) and stays there;
  it transmits at once; the Receiver goes straight from `cycle (2 - θ)` to the exit
  (distance `≤ 2`), arriving by `θ + 2 ≤ π + 2`.
* **(B) `0 ≤ θ < 1`** (Claim 8): the Receiver is at the exit at time `2 - θ` (R2), goes
  straight to `P` (distance `≤ π/2`), arriving by `2 + π/2`, waits there; the Sender
  reaches `P` at `2 + π/2` (end of S3), they meet, and both go straight to the exit,
  arriving by `2 + π/2 + π/2 = 2 + π`.
* **(C) `θ = -t`, `0 < t < π`** (Claim 9): the Receiver is at the exit at time `2 + t`,
  follows R4 (`DiskSenderReceiver.receiverR4`) to `M_t`, which it reaches at
  `meetingTime t = 2 + π/2 + t/2`, when the Sender (on S4) is there too; both return to the
  exit along the segment of length `travelTime t = (π - t)/2`, arriving at `π + 2`.

## The communication condition

For each well-formed instance `w` and each robot `i`: if `γ w i s` differs from the base run
at `s`, then *in the run of `w`* some robot `j` has found the exit by a time `u ≤ s` and `i`
learnt it from `j` between `u` and `s` (`deviation_witness`): `j = i` for the finder; the
Sender's wireless message for the Receiver in (A); the meeting at `P` (time `2 + π/2`) in
(B) and at `M_t` (time `meetingTime t`) in (C) for the Sender.  Two runs that differ at `s`
differ from the base run in one of them, which gives the witness of `CommOk` in that run.

No deviation from the paper: the paper's Sender "waits" at the exit in (A), and in (B) and
(C) "they return together"; we write exactly these trajectories.  The bound is exact.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSenderReceiverRow

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.TwoWireless
open MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Geometry -/

/-- The point `A₀ = (1 - π/2, 0)`, where S3 ends and S4 starts. -/
noncomputable def P : E := meetingPoint 0

/-- The coordinate form of `P`: since `P = meetingPoint 0`, it is the point with first coordinate `1 - π / 2` and second coordinate `0`, i.e. `(1 - π/2, 0)`. -/
theorem P_eq : P = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 1 - Real.pi / 2 else 0) :=
  meetingPoint_zero

/-- The first coordinate of `P` is `1 - π / 2`, as in `P_eq`. -/
theorem P_apply0 : P 0 = 1 - Real.pi / 2 := by rw [P_eq]; rfl
/-- The second coordinate of `P` is `0`, as in `P_eq`: `P` lies on the horizontal axis. -/
theorem P_apply1 : P 1 = 0 := by rw [P_eq]; rfl

/-- `|P - cycle θ| ≤ π/2` for **every** angle `θ`. -/
theorem dist_P_circle_le (θ : ℝ) : dist P (circlePoint θ) ≤ Real.pi / 2 := by
  have hp3 : 3 < Real.pi := Real.pi_gt_three
  have hsq : dist P (circlePoint θ) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, P_apply0, P_apply1, circlePoint_zero, circlePoint_one]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.cos_le_one θ
    nlinarith
  have hp : 0 ≤ Real.pi / 2 := by positivity
  exact (sq_le_sq₀ dist_nonneg hp).mp hsq

/-- The segment S3 has length `2 - π/2`. -/
theorem dist_circle_pi_P : dist (circlePoint Real.pi) P = 2 - Real.pi / 2 := by
  have hp4 : Real.pi < 4 := Real.pi_lt_four
  have hsq : dist (circlePoint Real.pi) P ^ 2 = (2 - Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, P_apply0, P_apply1, circlePoint_zero, circlePoint_one, Real.cos_pi,
      Real.sin_pi]
    ring
  have hp : 0 ≤ 2 - Real.pi / 2 := by linarith
  have := (sq_eq_sq₀ dist_nonneg hp).mp hsq
  exact this

/-- Every circle point `circlePoint θ` lies in the unit disk: it lies on the unit sphere, hence in the closed ball of radius `1` centred at `0`. -/
theorem circlePoint_mem_unitDisk (θ : ℝ) : circlePoint θ ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall]
  exact le_of_eq (Metric.mem_sphere.mp (circlePoint_mem_sphere θ))

/-- For `0 ≤ t ≤ π`, the meeting point `meetingPoint t` lies in the unit disk, since its norm is at most `1` (`DiskSenderSpeed.meetingPoint_norm_le_one`). -/
theorem meetingPoint_mem_unitDisk {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    meetingPoint t ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact DiskSenderSpeed.meetingPoint_norm_le_one ht0 htpi

/-- `P` lies in the unit disk: `P = meetingPoint 0`, and `0` satisfies `0 ≤ 0 ≤ π`. -/
theorem P_mem_unitDisk : P ∈ unitDisk :=
  meetingPoint_mem_unitDisk le_rfl Real.pi_pos.le

/-- The centre `0` lies in the unit disk, at distance `0` from itself. -/
theorem zero_mem_unitDisk : (0 : E) ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_self]; norm_num

/-- Two points of the unit disk are at distance at most `2`. -/
theorem dist_le_two {a b : E} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) : dist a b ≤ 2 := by
  rw [unitDisk, Metric.mem_closedBall] at ha hb
  have := dist_triangle_right a b 0
  linarith

/-- Every point of the unit circle is `cycle θ` for an angle `θ ∈ (-π, π]`. -/
theorem exists_angle_Ioc {p : E} (hp : p ∈ Metric.sphere (0 : E) 1) :
    ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ circlePoint θ = p := by
  obtain ⟨θ, h0, h2, hθ⟩ := exists_angle ⟨p, hp⟩
  by_cases hle : θ ≤ Real.pi
  · exact ⟨θ, by linarith [Real.pi_pos], hle, hθ⟩
  · refine ⟨θ - 2 * Real.pi, by linarith, by linarith, ?_⟩
    have hθ' : circlePoint θ = p := hθ
    rw [← hθ']
    unfold circlePoint
    rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- The angle of the exit in `(-π, π]` (`0` for a point off the circle, which no
well-formed instance has). -/
noncomputable def exitAngle (p : E) : ℝ :=
  open Classical in if h : ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ circlePoint θ = p then Classical.choose h
  else 0

/-- If `p` is on the unit sphere, then `exitAngle p` is an angle in `(-π, π]` whose circle point is `p`: the exit angle chosen by `exitAngle`. -/
theorem exitAngle_spec {p : E} (hp : p ∈ Metric.sphere (0 : E) 1) :
    -Real.pi < exitAngle p ∧ exitAngle p ≤ Real.pi ∧ circlePoint (exitAngle p) = p := by
  have h := exists_angle_Ioc hp
  have he : exitAngle p = Classical.choose h := by simp only [exitAngle, h, ↓reduceDIte]
  rw [he]
  exact Classical.choose_spec h

/-! ## The base runs (no news) -/

/-- S1 and R1: the segment from the centre to `cycle 1`. -/
noncomputable def radial (t : ℝ) : E := travel 0 (circlePoint 1) t

/-- S4: the curve of [Georgiou2022Asymmetric] §2.2, in physical time, clamped to its
interval `[2 + π/2, 2 + π]`. -/
noncomputable def senderS4 (t : ℝ) : E :=
  DiskSenderSpeed.senderCurve (min (max (t - (2 + Real.pi / 2)) 0) (Real.pi / 2))

/-- S3 then S4. -/
noncomputable def senderS3 (t : ℝ) : E :=
  if t ≤ 2 + Real.pi / 2 then travel (circlePoint Real.pi) P (t - Real.pi) else senderS4 t

/-- S2 then S3, S4. -/
noncomputable def senderS2 (t : ℝ) : E :=
  if t ≤ Real.pi then circlePoint t else senderS3 t

/-- The Sender's run when it has no news: S1, S2, S3, S4. -/
noncomputable def senderBase (t : ℝ) : E :=
  if t ≤ 1 then radial t else senderS2 t

/-- The Receiver's run when it has no news: R1, then R2 clockwise from `cycle 1`. -/
noncomputable def receiverBase (t : ℝ) : E :=
  if t ≤ 1 then radial t else circlePoint (2 - t)

/-- The centre `0` is at distance `1` from every circle point `circlePoint θ`, since the latter lies on the unit sphere. -/
theorem dist_zero_circle (θ : ℝ) : dist (0 : E) (circlePoint θ) = 1 := by
  rw [dist_comm]; exact Metric.mem_sphere.mp (circlePoint_mem_sphere θ)

/-- At time `0` the radial run `radial` is at its starting point, the centre `0`. -/
theorem radial_zero : radial 0 = 0 := Motion.travel_zero _ _

/-- At time `1` the radial run reaches `circlePoint 1`: the segment from `0` to `circlePoint 1` has length `1`, so the unit-speed travel arrives exactly at time `1`. -/
theorem radial_one : radial 1 = circlePoint 1 :=
  Motion.travel_eq_end _ _ (by rw [dist_zero_circle])

/-- The radial run is unit-speed: `SpeedBounded 1 radial`, as travel along a segment at speed `1` is. -/
theorem radial_speed : SpeedBounded 1 radial := Motion.travel_speedBounded _ _

/-- The radial run `radial` stays in the unit disk at every time `t`: `radial` is travel from the centre `0` to `circlePoint 1`, and both endpoints lie in the disk. -/
theorem radial_mem (t : ℝ) : radial t ∈ unitDisk :=
  Motion.travel_mem_unitDisk zero_mem_unitDisk (circlePoint_mem_unitDisk 1) t

/-- An arc of the circle at unit angular speed is `1`-Lipschitz. -/
theorem arc_speed (a σ : ℝ) (hσ : |σ| = 1) :
    SpeedBounded 1 (fun t : ℝ => circlePoint (a + σ * t)) := by
  intro s t _ hst
  have h := dist_circlePoint_le (a + σ * s) (a + σ * t)
  have hdiff : a + σ * s - (a + σ * t) = σ * (s - t) := by ring
  rw [hdiff, abs_mul, hσ, one_mul, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  linarith

/-- A constant trajectory at `p` is unit-speed: `SpeedBounded 1 (fun _ => p)`, since the distance between any two of its positions is `0`. -/
theorem const_speed (p : E) : SpeedBounded 1 (fun _ : ℝ => p) := by
  intro s t _ hst
  rw [dist_self]; linarith

/-- Clamping is monotone in its input: if `s ≤ t`, then the value `min (max (s - a) 0) b` clamped below at `0` and above at `b` is at most the corresponding clamped value at `t`, for every `a` and `b`. -/
theorem clamp_sub_le {a s t : ℝ} (hst : s ≤ t) (b : ℝ) :
    min (max (s - a) 0) b ≤ min (max (t - a) 0) b := by
  apply min_le_min_right
  exact max_le_max_right 0 (by linarith)

/-- The clamped value increases by at most the elapsed time: if `s ≤ t`, then `min (max (t - a) 0) b - min (max (s - a) 0) b ≤ t - s`, for every `a` and `b`. -/
theorem clamp_diff_le {a s t : ℝ} (hst : s ≤ t) (b : ℝ) :
    min (max (t - a) 0) b - min (max (s - a) 0) b ≤ t - s := by
  have h := Motion.clamp_dist_le b (t - a) (s - a)
  have h2 : (t - a) - (s - a) = t - s := by ring
  rw [h2, abs_of_nonneg (a := t - s) (by linarith)] at h
  exact (le_abs_self _).trans h

/-- The S4 run `senderS4` is unit-speed: `SpeedBounded 1 senderS4`. Its clamped parameter moves by at most the elapsed time (`clamp_diff_le`), and `senderCurve` is unit-speed on `[0, π/2]`. -/
theorem senderS4_speed : SpeedBounded 1 senderS4 := by
  intro s t _ hst
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have h0 : 0 ≤ min (max (s - (2 + Real.pi / 2)) 0) (Real.pi / 2) :=
    le_min (le_max_right _ _) hpi
  have h1 := clamp_sub_le (a := 2 + Real.pi / 2) hst (Real.pi / 2)
  have h2 : min (max (t - (2 + Real.pi / 2)) 0) (Real.pi / 2) ≤ Real.pi / 2 :=
    min_le_right _ _
  have h3 := clamp_diff_le (a := 2 + Real.pi / 2) hst (Real.pi / 2)
  have := DiskSenderSpeed.senderCurve_dist_le h0 h1 h2
  unfold senderS4
  linarith

/-- On S4 the Sender is at `M_t` at the time `meetingTime t = 2 + π/2 + t/2`. -/
theorem senderS4_meeting {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    senderS4 (meetingTime t) = meetingPoint t := by
  have h1 : meetingTime t - (2 + Real.pi / 2) = t / 2 := by unfold meetingTime; ring
  have h2 : min (max (t / 2) 0) (Real.pi / 2) = t / 2 := by
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  unfold senderS4
  rw [h1, h2, DiskSenderSpeed.senderCurve_meeting_closed (by linarith) (by linarith)]
  congr 1; ring

/-- S4 starts at `P`: at its starting time `2 + π/2` the clamped parameter of `senderS4` is `0`, where `senderCurve` is at `meetingPoint 0 = P`. -/
theorem senderS4_start : senderS4 (2 + Real.pi / 2) = P := by
  have h := senderS4_meeting (t := 0) le_rfl Real.pi_pos.le
  have h0 : meetingTime 0 = 2 + Real.pi / 2 := by unfold meetingTime; ring
  rw [h0] at h
  exact h

/-- The S4 run `senderS4` stays in the unit disk at every time `t`: its clamped parameter lies in `[0, π/2]`, where `senderCurve` is a meeting point, and every meeting point with parameter in `[0, π]` lies in the disk. -/
theorem senderS4_mem (t : ℝ) : senderS4 t ∈ unitDisk := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  set u := min (max (t - (2 + Real.pi / 2)) 0) (Real.pi / 2) with hu
  have hu0 : 0 ≤ u := le_min (le_max_right _ _) hpi
  have hu1 : u ≤ Real.pi / 2 := min_le_right _ _
  unfold senderS4
  rw [← hu, DiskSenderSpeed.senderCurve_meeting_closed hu0 hu1]
  exact meetingPoint_mem_unitDisk (by linarith) (by linarith)

/-- The S3 segment reaches `P`: travelling from `circlePoint π` to `P` for `2 + π/2 - π = 2 - π/2` time units, exactly the distance `dist (circlePoint π) P`, ends at `P`. -/
theorem segS3_end : travel (circlePoint Real.pi) P (2 + Real.pi / 2 - Real.pi) = P :=
  Motion.travel_eq_end _ _ (by rw [dist_circle_pi_P]; linarith)

/-- The combined S3-then-S4 run `senderS3` is unit-speed: `SpeedBounded 1 senderS3`. It concatenates the unit-speed travel along S3 with the unit-speed `senderS4`, which meet at `P` at time `2 + π/2`. -/
theorem senderS3_speed : SpeedBounded 1 senderS3 := by
  unfold senderS3
  apply MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion.speedBounded_concat
    (by positivity) (Motion.travel_shift_speedBounded _ _ _) senderS4_speed
  rw [segS3_end, senderS4_start]

/-- Once S3 has finished, `senderS3` agrees with S4: for every `t` with `2 + π/2 ≤ t`, `senderS3 t = senderS4 t`. At the junction time itself this uses `segS3_end` and `senderS4_start`; after it, it is the definition of `senderS3`. -/
theorem senderS3_of_ge {t : ℝ} (ht : 2 + Real.pi / 2 ≤ t) : senderS3 t = senderS4 t := by
  unfold senderS3
  split_ifs with h
  · have : t = 2 + Real.pi / 2 := le_antisymm h ht
    subst this
    rw [segS3_end, senderS4_start]
  · rfl

/-- The combined S2-then-S3 run `senderS2` is unit-speed: `SpeedBounded 1 senderS2`. It concatenates the unit-speed arc `circlePoint t` with the unit-speed `senderS3`, which meet at `circlePoint π` at time `π`. -/
theorem senderS2_speed : SpeedBounded 1 senderS2 := by
  unfold senderS2
  have h := arc_speed 0 1 (by norm_num)
  simp only [zero_add, one_mul] at h
  apply MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion.speedBounded_concat
    Real.pi_pos.le h senderS3_speed
  have hle : Real.pi ≤ 2 + Real.pi / 2 := by linarith [Real.pi_lt_four]
  simp only [senderS3, hle, ↓reduceIte, sub_self, Motion.travel_zero]

/-- The Sender's base run `senderBase` is unit-speed: `SpeedBounded 1 senderBase`. It concatenates the unit-speed radial run `radial` (S1) with the unit-speed `senderS2` (S2, S3, S4), which meet at `circlePoint 1` at time `1`. -/
theorem senderBase_speed : SpeedBounded 1 senderBase := by
  unfold senderBase
  apply MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion.speedBounded_concat
    zero_le_one radial_speed senderS2_speed
  have hle : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  simp only [senderS2, hle, ↓reduceIte, radial_one]

/-- The Receiver's base run `receiverBase` is unit-speed: `SpeedBounded 1 receiverBase`. It concatenates the unit-speed radial run `radial` (R1) with the unit-speed clockwise arc `circlePoint (2 - t)` (R2), which meet at `circlePoint 1` at time `1`. -/
theorem receiverBase_speed : SpeedBounded 1 receiverBase := by
  unfold receiverBase
  have h := arc_speed 2 (-1) (by norm_num)
  have h' : (fun t : ℝ => circlePoint (2 + -1 * t)) = fun t => circlePoint (2 - t) := by
    funext t; congr 1; ring
  rw [h'] at h
  apply MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion.speedBounded_concat
    zero_le_one radial_speed h
  rw [radial_one]; norm_num

/-- At time `0` the Sender's base run `senderBase` is at the centre `0`: since `0 ≤ 1`, it follows `radial`, and `radial 0 = 0`. -/
theorem senderBase_zero : senderBase 0 = 0 := by
  simp [senderBase, radial_zero]

/-- At time `0` the Receiver's base run `receiverBase` is at the centre `0`: since `0 ≤ 1`, it follows `radial`, and `radial 0 = 0`. -/
theorem receiverBase_zero : receiverBase 0 = 0 := by
  simp [receiverBase, radial_zero]

/-- On S2 the Sender is at `cycle θ` at the time `θ ∈ [1, π]`. -/
theorem senderBase_arc {θ : ℝ} (h1 : 1 ≤ θ) (hπ : θ ≤ Real.pi) :
    senderBase θ = circlePoint θ := by
  unfold senderBase
  split_ifs with h
  · have : θ = 1 := le_antisymm h h1
    subst this; exact radial_one
  · simp [senderS2, hπ]

/-- Once S3 has finished, the Sender's base run agrees with S4: for every `t` with `2 + π / 2 ≤ t`, `senderBase t = senderS4 t`. At the junction time itself both give `P`; after it, this is the definition of `senderBase` through `senderS2` and `senderS3`. -/
theorem senderBase_of_ge {t : ℝ} (ht : 2 + Real.pi / 2 ≤ t) : senderBase t = senderS4 t := by
  have h1 : ¬ t ≤ 1 := by linarith [Real.pi_pos]
  have h2 : ¬ t ≤ Real.pi := by linarith [Real.pi_lt_four]
  simp only [senderBase, h1, ↓reduceIte, senderS2, h2]
  exact senderS3_of_ge ht

/-- At the junction time `2 + π / 2`, the Sender's base run is at `P`: by `senderBase_of_ge` it is on S4 there, and S4 starts at `P`. -/
theorem senderBase_P : senderBase (2 + Real.pi / 2) = P := by
  rw [senderBase_of_ge le_rfl, senderS4_start]

/-- For `0 ≤ t ≤ π`, at the meeting time `meetingTime t = 2 + π / 2 + t / 2` the Sender's base run is at the meeting point `meetingPoint t` (`M_t`): it is on S4 at that time, by `senderBase_of_ge` and `senderS4_meeting`. -/
theorem senderBase_meeting {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    senderBase (meetingTime t) = meetingPoint t := by
  rw [senderBase_of_ge (by unfold meetingTime; linarith), senderS4_meeting ht0 htpi]

/-- On R2 the Receiver is at `cycle θ` at the time `2 - θ`, for `θ ≤ 1`. -/
theorem receiverBase_arc {θ : ℝ} (h1 : θ ≤ 1) : receiverBase (2 - θ) = circlePoint θ := by
  unfold receiverBase
  split_ifs with h
  · have : θ = 1 := by linarith
    subst this; rw [show (2 : ℝ) - 1 = 1 by norm_num]; exact radial_one
  · congr 1; ring

/-- The Sender's base run stays in the unit disk at every time `t`: in each phase it is a radial segment, a circle point, travel from `circlePoint π` to `P`, or a point of `senderS4`, all of which lie in the disk. -/
theorem senderBase_mem (t : ℝ) : senderBase t ∈ unitDisk := by
  unfold senderBase senderS2 senderS3
  split_ifs
  · exact radial_mem t
  · exact circlePoint_mem_unitDisk t
  · exact Motion.travel_mem_unitDisk (circlePoint_mem_unitDisk _) P_mem_unitDisk _
  · exact senderS4_mem t

/-- The Receiver's base run stays in the unit disk at every time `t`: in each phase it is a radial segment or a circle point, both of which lie in the disk. -/
theorem receiverBase_mem (t : ℝ) : receiverBase t ∈ unitDisk := by
  unfold receiverBase
  split_ifs
  · exact radial_mem t
  · exact circlePoint_mem_unitDisk _

/-! ## The runs, for each exit

`θ` is the angle of the exit (`exitAngle`), `p` the exit.  The three cases of the paper:
(A) `1 ≤ θ` (the Sender finds it), (B) `0 ≤ θ < 1` (the Receiver finds it on `cycle (1 - t)`
and waits at `P`), (C) `θ < 0` (the Receiver finds it at `cycle (-t)` and intercepts the
Sender at `M_t`). -/

/-- The Sender's run. -/
noncomputable def senderRun (θ : ℝ) (p : E) (t : ℝ) : E :=
  if 1 ≤ θ then (if t ≤ θ then senderBase t else p)
  else if 0 ≤ θ then
    (if t ≤ 2 + Real.pi / 2 then senderBase t else travel P p (t - (2 + Real.pi / 2)))
  else
    (if t ≤ meetingTime (-θ) then senderBase t
      else travel (meetingPoint (-θ)) p (t - meetingTime (-θ)))

/-- The Receiver's run after it found the exit in case (B): to `P`, wait, back to `p`. -/
noncomputable def receiverB (θ : ℝ) (p : E) (t : ℝ) : E :=
  if t ≤ 2 + Real.pi / 2 then travel p P (t - (2 - θ)) else travel P p (t - (2 + Real.pi / 2))

/-- The Receiver's run. -/
noncomputable def receiverRun (θ : ℝ) (p : E) (t : ℝ) : E :=
  if 1 ≤ θ then (if t ≤ θ then receiverBase t else travel (receiverBase θ) p (t - θ))
  else if 0 ≤ θ then (if t ≤ 2 - θ then receiverBase t else receiverB θ p t)
  else (if t ≤ 2 + -θ then receiverBase t else receiverR4 (-θ) t)

/-- The base run of robot `i`: robot `0` is the Sender, robot `1` the Receiver. -/
noncomputable def base (i : Fin 2) (t : ℝ) : E :=
  if i = 0 then senderBase t else receiverBase t

/-- The run of robot `i` in the instance `w`. -/
noncomputable def run (w : SearchInstance) (i : Fin 2) (t : ℝ) : E :=
  if i = 0 then senderRun (exitAngle w.hidden) w.hidden t
  else receiverRun (exitAngle w.hidden) w.hidden t

/-! ### (a) Start, speed and domain of the runs

Throughout, `θ ∈ (-π, π]` and `p = cycle θ`. -/

section Runs

variable {θ : ℝ} {p : E}

/-- The Sender's run for an exit at `p = circlePoint θ`, with `-π < θ ≤ π`, is unit-speed: `SpeedBounded 1 (senderRun θ p)`. In each case it concatenates the unit-speed `senderBase` with a unit-speed continuation: waiting at `p` when `1 ≤ θ`, travel from `P` to `p` when `0 ≤ θ`, or travel from `meetingPoint (-θ)` to `p` when `θ < 0`. -/
theorem senderRun_speed (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p) :
    SpeedBounded 1 (senderRun θ p) := by
  open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion in
  by_cases hA : 1 ≤ θ
  · unfold senderRun; simp only [hA, ↓reduceIte]
    apply speedBounded_concat (by linarith) senderBase_speed (const_speed p)
    rw [senderBase_arc hA hθ2, hp]
  · by_cases hB : 0 ≤ θ
    · unfold senderRun; simp only [hA, hB, ↓reduceIte]
      apply speedBounded_concat (by positivity) senderBase_speed
        (Motion.travel_shift_speedBounded _ _ _)
      rw [senderBase_P, sub_self, Motion.travel_zero]
    · unfold senderRun; simp only [hA, hB, ↓reduceIte]
      apply speedBounded_concat (by unfold meetingTime; linarith [Real.pi_pos])
        senderBase_speed (Motion.travel_shift_speedBounded _ _ _)
      rw [senderBase_meeting (by linarith) (by linarith), sub_self, Motion.travel_zero]

/-- For `0 ≤ θ` and `p = circlePoint θ`, the Receiver's case-(B) run `receiverB θ p` is unit-speed: it concatenates travel from `p` to `P`, starting at time `2 - θ`, with travel from `P` back to `p`, starting at time `2 + π / 2`. The first leg arrives at `P` because `dist p P ≤ π / 2`, by `dist_P_circle_le`. -/
theorem receiverB_speed (hθ0 : 0 ≤ θ) (hp : circlePoint θ = p) :
    SpeedBounded 1 (receiverB θ p) := by
  open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion in
  unfold receiverB
  apply speedBounded_concat (by positivity) (Motion.travel_shift_speedBounded _ _ _)
    (Motion.travel_shift_speedBounded _ _ _)
  rw [sub_self, Motion.travel_zero]
  apply Motion.travel_eq_end
  rw [dist_comm, ← hp]
  have := dist_P_circle_le θ
  linarith

/-- The Receiver's run for an exit at `p = circlePoint θ`, with `-π < θ ≤ π`, is unit-speed: `SpeedBounded 1 (receiverRun θ p)`. In each case it concatenates the unit-speed `receiverBase` with a unit-speed continuation: travel from `receiverBase θ` to `p` when `1 ≤ θ`, `receiverB θ p` when `0 ≤ θ`, or `receiverR4 (-θ)` when `θ < 0`. -/
theorem receiverRun_speed (hθ1 : -Real.pi < θ) (_hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p) :
    SpeedBounded 1 (receiverRun θ p) := by
  open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion in
  by_cases hA : 1 ≤ θ
  · unfold receiverRun; simp only [hA, ↓reduceIte]
    apply speedBounded_concat (by linarith) receiverBase_speed
      (Motion.travel_shift_speedBounded _ _ _)
    rw [sub_self, Motion.travel_zero]
  · by_cases hB : 0 ≤ θ
    · unfold receiverRun; simp only [hA, hB, ↓reduceIte]
      apply speedBounded_concat (by linarith) receiverBase_speed (receiverB_speed hB hp)
      have hle : 2 - θ ≤ 2 + Real.pi / 2 := by linarith [Real.pi_pos]
      simp only [receiverB, hle, ↓reduceIte, sub_self, Motion.travel_zero]
      rw [receiverBase_arc (by linarith), hp]
    · unfold receiverRun; simp only [hA, hB, ↓reduceIte]
      apply speedBounded_concat (by linarith) receiverBase_speed
        (receiverR4_speedBounded (by linarith) (by linarith))
      rw [receiverR4_discovery (by linarith)]
      have := receiverBase_arc (θ := θ) (by linarith)
      rw [show (2 : ℝ) - θ = 2 + -θ by ring] at this
      rw [this, neg_neg]

/-- For an exit at `p = circlePoint θ`, with `-π < θ ≤ π`, the Sender's run stays in the unit disk at every time `t`: in each case it is a point of `senderBase`, the exit `p` itself, or travel between two points of the disk (`P` to `p`, or `meetingPoint (-θ)` to `p`). -/
theorem senderRun_mem (hθ1 : -Real.pi < θ) (_hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p)
    (t : ℝ) : senderRun θ p t ∈ unitDisk := by
  have hpD : p ∈ unitDisk := hp ▸ circlePoint_mem_unitDisk θ
  unfold senderRun
  split_ifs with h1 h2 h3 h4 h5
  · exact senderBase_mem t
  · exact hpD
  · exact senderBase_mem t
  · exact Motion.travel_mem_unitDisk P_mem_unitDisk hpD _
  · exact senderBase_mem t
  · exact Motion.travel_mem_unitDisk (meetingPoint_mem_unitDisk (by linarith) (by linarith))
      hpD _

theorem receiverRun_mem (hθ1 : -Real.pi < θ) (_hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p)
    (t : ℝ) : receiverRun θ p t ∈ unitDisk := by
  have hpD : p ∈ unitDisk := hp ▸ circlePoint_mem_unitDisk θ
  unfold receiverRun receiverB receiverR4
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact receiverBase_mem t
  · exact Motion.travel_mem_unitDisk (receiverBase_mem θ) hpD _
  · exact receiverBase_mem t
  · exact Motion.travel_mem_unitDisk hpD P_mem_unitDisk _
  · exact Motion.travel_mem_unitDisk P_mem_unitDisk hpD _
  · exact receiverBase_mem t
  · exact Motion.travel_mem_unitDisk (circlePoint_mem_unitDisk _)
      (meetingPoint_mem_unitDisk (by linarith) (by linarith)) _
  · exact Motion.travel_mem_unitDisk (meetingPoint_mem_unitDisk (by linarith) (by linarith))
      (circlePoint_mem_unitDisk _) _

theorem senderRun_zero (hθ2 : θ ≤ Real.pi) : senderRun θ p 0 = 0 := by
  have hm : (0 : ℝ) ≤ meetingTime (-θ) := by unfold meetingTime; linarith [Real.pi_pos]
  unfold senderRun
  split_ifs <;> first | exact senderBase_zero | (exfalso; linarith [Real.pi_pos])

theorem receiverRun_zero : receiverRun θ p 0 = 0 := by
  unfold receiverRun
  split_ifs <;> first | exact receiverBase_zero | (exfalso; linarith [Real.pi_pos])

end Runs

/-! ### (b) Both robots are at the exit at the time `π + 2` -/

section Deadline

variable {θ : ℝ} {p : E}

theorem meetingTime_lt (hθ1 : -Real.pi < θ) : meetingTime (-θ) < Real.pi + 2 := by
  unfold meetingTime; linarith

theorem dist_meeting_exit (hθ1 : -Real.pi < θ) (hθ0 : θ < 0) (hp : circlePoint θ = p) :
    dist (meetingPoint (-θ)) p = travelTime (-θ) := by
  have h := meetingPoint_exit_distance_closed (t := -θ) (by linarith) (by linarith)
  rwa [neg_neg, hp] at h

theorem senderRun_deadline (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p) :
    senderRun θ p (Real.pi + 2) = p := by
  have hπ := Real.pi_pos
  by_cases hA : 1 ≤ θ
  · have h : ¬ Real.pi + 2 ≤ θ := by linarith
    simp only [senderRun, hA, h, ↓reduceIte]
  · by_cases hB : 0 ≤ θ
    · have h : ¬ Real.pi + 2 ≤ 2 + Real.pi / 2 := by linarith
      simp only [senderRun, hA, hB, h, ↓reduceIte]
      apply Motion.travel_eq_end
      rw [← hp]
      have := dist_P_circle_le θ
      linarith
    · have h : ¬ Real.pi + 2 ≤ meetingTime (-θ) := not_le.mpr (meetingTime_lt hθ1)
      simp only [senderRun, hA, hB, h, ↓reduceIte]
      apply Motion.travel_eq_end
      rw [dist_meeting_exit hθ1 (by linarith) hp]
      unfold travelTime meetingTime
      linarith

theorem receiverRun_deadline (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi)
    (hp : circlePoint θ = p) : receiverRun θ p (Real.pi + 2) = p := by
  have hπ := Real.pi_pos
  have hpD : p ∈ unitDisk := hp ▸ circlePoint_mem_unitDisk θ
  by_cases hA : 1 ≤ θ
  · have h : ¬ Real.pi + 2 ≤ θ := by linarith
    simp only [receiverRun, hA, h, ↓reduceIte]
    apply Motion.travel_eq_end
    have := dist_le_two (receiverBase_mem θ) hpD
    linarith
  · by_cases hB : 0 ≤ θ
    · have h : ¬ Real.pi + 2 ≤ 2 - θ := by linarith
      have h' : ¬ Real.pi + 2 ≤ 2 + Real.pi / 2 := by linarith
      simp only [receiverRun, receiverB, hA, hB, h, h', ↓reduceIte]
      apply Motion.travel_eq_end
      rw [← hp]
      have := dist_P_circle_le θ
      linarith
    · have h : ¬ Real.pi + 2 ≤ 2 + -θ := by linarith
      simp only [receiverRun, hA, hB, h, ↓reduceIte]
      rw [receiverR4_return (by linarith) (by linarith), neg_neg, hp]

end Deadline

/-! ### (c) A deviation from the base run is explained in its own run -/

section Deviation

variable {θ : ℝ} {p : E}

/-- The Sender is on the exit at the time `θ` in case (A). -/
theorem senderRun_found (hA : 1 ≤ θ) (hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p) :
    senderRun θ p θ = p := by
  simp only [senderRun, hA, le_refl, ↓reduceIte]
  rw [senderBase_arc hA hθ2, hp]

/-- The Receiver is on the exit at the time `2 - θ` in case (B). -/
theorem receiverRun_found_B (hA : ¬ 1 ≤ θ) (hB : 0 ≤ θ) (hp : circlePoint θ = p) :
    receiverRun θ p (2 - θ) = p := by
  simp only [receiverRun, hA, hB, le_refl, ↓reduceIte]
  rw [receiverBase_arc (by linarith), hp]

/-- The Receiver is on the exit at the time `2 + t`, `t = -θ`, in case (C). -/
theorem receiverRun_found_C (hA : ¬ 1 ≤ θ) (hB : ¬ 0 ≤ θ) (hp : circlePoint θ = p) :
    receiverRun θ p (2 + -θ) = p := by
  simp only [receiverRun, hA, hB, le_refl, ↓reduceIte]
  have := receiverBase_arc (θ := θ) (by linarith)
  rw [show (2 : ℝ) - θ = 2 + -θ by ring] at this
  rw [this, hp]

/-- **The Sender deviates only after news**: if it is off its base run at `s`, then it has
found the exit itself (case (A)), or the Receiver found it at `u` and they met at
`v ∈ [u, s]` (cases (B), (C)). -/
theorem sender_dev (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p) {s : ℝ}
    (hne : senderRun θ p s ≠ senderBase s) :
    (1 ≤ θ ∧ θ ≤ s ∧ senderRun θ p θ = p) ∨
      ∃ u v, 0 ≤ u ∧ u ≤ v ∧ v ≤ s ∧ receiverRun θ p u = p ∧
        receiverRun θ p v = senderRun θ p v := by
  have hπ := Real.pi_pos
  by_cases hA : 1 ≤ θ
  · refine Or.inl ⟨hA, ?_, senderRun_found hA hθ2 hp⟩
    by_contra h
    apply hne
    simp only [senderRun, hA, le_of_lt (not_le.mp h), ↓reduceIte]
  · by_cases hB : 0 ≤ θ
    · have hs : 2 + Real.pi / 2 < s := by
        by_contra h
        apply hne
        simp only [senderRun, hA, hB, not_lt.mp h, ↓reduceIte]
      refine Or.inr ⟨2 - θ, 2 + Real.pi / 2, by linarith, by linarith, hs.le,
        receiverRun_found_B hA hB hp, ?_⟩
      have h1 : ¬ 2 + Real.pi / 2 ≤ 2 - θ := by linarith
      simp only [receiverRun, receiverB, senderRun, hA, hB, h1, le_refl, ↓reduceIte]
      rw [senderBase_P]
      apply Motion.travel_eq_end
      rw [← hp, dist_comm]
      have := dist_P_circle_le θ
      linarith
    · have hs : meetingTime (-θ) < s := by
        by_contra h
        apply hne
        simp only [senderRun, hA, hB, not_lt.mp h, ↓reduceIte]
      have hlt : 2 + -θ < meetingTime (-θ) := by unfold meetingTime; linarith
      refine Or.inr ⟨2 + -θ, meetingTime (-θ), by linarith, hlt.le, hs.le,
        receiverRun_found_C hA hB hp, ?_⟩
      have h1 : ¬ meetingTime (-θ) ≤ 2 + -θ := not_le.mpr hlt
      simp only [receiverRun, senderRun, hA, hB, h1, le_refl, ↓reduceIte]
      rw [receiverR4_meeting (by linarith) (by linarith),
        senderBase_meeting (by linarith) (by linarith)]

/-- **The Receiver deviates only after news**: if it is off its base run at `s`, then the
Sender found the exit at `θ ≤ s` (case (A); the Sender transmits), or the Receiver found
it itself at `u ≤ s` (cases (B), (C)). -/
theorem receiver_dev (_hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hp : circlePoint θ = p)
    {s : ℝ} (hne : receiverRun θ p s ≠ receiverBase s) :
    (1 ≤ θ ∧ θ ≤ s ∧ senderRun θ p θ = p) ∨
      ∃ u, 0 ≤ u ∧ u ≤ s ∧ receiverRun θ p u = p := by
  by_cases hA : 1 ≤ θ
  · refine Or.inl ⟨hA, ?_, senderRun_found hA hθ2 hp⟩
    by_contra h
    apply hne
    simp only [receiverRun, hA, le_of_lt (not_le.mp h), ↓reduceIte]
  · by_cases hB : 0 ≤ θ
    · refine Or.inr ⟨2 - θ, by linarith, ?_, receiverRun_found_B hA hB hp⟩
      by_contra h
      apply hne
      simp only [receiverRun, hA, hB, le_of_lt (not_le.mp h), ↓reduceIte]
    · refine Or.inr ⟨2 + -θ, by linarith, ?_, receiverRun_found_C hA hB hp⟩
      by_contra h
      apply hne
      simp only [receiverRun, hA, hB, le_of_lt (not_le.mp h), ↓reduceIte]

end Deviation

/-! ## The strategy in the generated model -/

/-- **Algorithm 1 of [Georgiou2022Asymmetric]** as a `SearchStrategy`: robot `0` is the
Sender (the only sender), robot `1` the Receiver; the runs depend on the instance's exit
only; the claimed time is `π + 2`; every robot reports the exit truthfully. -/
noncomputable abbrev strategy : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := {0}
  coins := fun _ => 0
  γ := fun w _ i t => run w i t
  T := Real.pi + 2
  reports := fun w _ _ => some w.hidden

theorem strategy_γ (w : SearchInstance) (r : Fin strategy.k → ℝ) (i : Fin strategy.k)
    (t : ℝ) : strategy.γ w r i t = run w i t := rfl

theorem run_sender (w : SearchInstance) (t : ℝ) :
    run w 0 t = senderRun (exitAngle w.hidden) w.hidden t := by simp [run]

theorem run_receiver (w : SearchInstance) (t : ℝ) :
    run w 1 t = receiverRun (exitAngle w.hidden) w.hidden t := by simp [run]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- **(c) The witness in the run of `w`.**  For a well-formed exit, a robot that is off its
base run at `s` has received, in the run of `w`, the news of a discovery made in the run
of `w`: by itself, by the Sender's wireless message, or by meeting the Receiver. -/
theorem deviation_witness {w : SearchInstance} (hS : w.hidden ∈ Metric.sphere (0 : E) 1)
    (r : Fin strategy.k → ℝ) (i : Fin strategy.k) (s : ℝ)
    (hne : strategy.γ w r i s ≠ base i s) :
    ∃ (j : Fin strategy.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
      Learns .sr strategy.senders (strategy.γ w r) j i u s ∧ Found strategy w j u := by
  obtain ⟨h1, h2, hp⟩ := exitAngle_spec hS
  have hfound : ∀ (j : Fin strategy.k) (u : ℝ), 0 ≤ u → run w j u = w.hidden →
      Found strategy w j u := fun j u hu h => ⟨u, hu, le_rfl, h⟩
  rcases fin2_cases i with rfl | rfl
  · have hne' : senderRun (exitAngle w.hidden) w.hidden s ≠ senderBase s := by
      rw [strategy_γ, run_sender] at hne; simpa [base] using hne
    rcases sender_dev h1 h2 hp hne' with ⟨hA, hθs, hf⟩ | ⟨u, v, hu0, huv, hvs, hfu, hmeet⟩
    · refine ⟨0, exitAngle w.hidden, by linarith, hθs, Or.inl (Or.inl rfl),
        hfound 0 _ (by linarith) (by rw [run_sender]; exact hf)⟩
    · refine ⟨1, u, hu0, huv.trans hvs, Or.inl (Or.inr ⟨v, huv, hvs, ?_⟩),
        hfound 1 u hu0 (by rw [run_receiver]; exact hfu)⟩
      rw [strategy_γ, strategy_γ, run_sender, run_receiver]; exact hmeet
  · have hne' : receiverRun (exitAngle w.hidden) w.hidden s ≠ receiverBase s := by
      rw [strategy_γ, run_receiver] at hne; simpa [base] using hne
    rcases receiver_dev h1 h2 hp hne' with ⟨hA, hθs, hf⟩ | ⟨u, hu0, hus, hfu⟩
    · refine ⟨0, exitAngle w.hidden, by linarith, hθs,
        Or.inr ⟨rfl, by simp [strategy], hθs⟩,
        hfound 0 _ (by linarith) (by rw [run_sender]; exact hf)⟩
    · exact ⟨1, u, hu0, hus, Or.inl (Or.inl rfl),
        hfound 1 u hu0 (by rw [run_receiver]; exact hfu)⟩

/-! ### (d) Admissibility -/

theorem wf_facts {w : SearchInstance} (hw : WellFormed Models.parts_disk_two_sr w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧
      w.hidden ∈ Metric.sphere (0 : E) 1 :=
  Tour.disk_facts rfl rfl hw

theorem strategy_admissible : Admissible Models.parts_disk_two_sr strategy := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the start
    intro w hw r i
    obtain ⟨-, hstart, -, hS⟩ := wf_facts hw
    obtain ⟨h1, h2, -⟩ := exitAngle_spec hS
    rw [hstart, strategy_γ]
    rcases fin2_cases i with rfl | rfl
    · rw [run_sender, senderRun_zero h2]
    · rw [run_receiver, receiverRun_zero]
  · -- unit speed
    intro w hw i
    obtain ⟨-, -, -, hS⟩ := wf_facts hw
    obtain ⟨h1, h2, hp⟩ := exitAngle_spec hS
    rcases fin2_cases i with rfl | rfl
    · have h := senderRun_speed h1 h2 hp
      intro a b ha hab
      rw [strategy_γ, strategy_γ, run_sender, run_sender]
      exact h a b ha hab
    · have h := receiverRun_speed h1 h2 hp
      intro a b ha hab
      rw [strategy_γ, strategy_γ, run_receiver, run_receiver]
      exact h a b ha hab
  · -- the domain
    intro w hw r i t _
    obtain ⟨-, -, hdom, hS⟩ := wf_facts hw
    obtain ⟨h1, h2, hp⟩ := exitAngle_spec hS
    rw [hdom, strategy_γ]
    rcases fin2_cases i with rfl | rfl
    · rw [run_sender]; exact senderRun_mem h1 h2 hp t
    · rw [run_receiver]; exact receiverRun_mem h1 h2 hp t
  · -- the communication: channel and discovery in the same run
    intro w w' hw hw' _ r i s hne
    by_cases h : strategy.γ w r i s = base i s
    · have hne' : strategy.γ w' r i s ≠ base i s := fun h' => hne (h.trans h'.symm)
      obtain ⟨j, u, hu0, hus, hL, hF⟩ := deviation_witness (wf_facts hw').2.2.2 r i s hne'
      exact ⟨j, u, hu0, hus, Or.inr ⟨hL, hF⟩⟩
    · obtain ⟨j, u, hu0, hus, hL, hF⟩ := deviation_witness (wf_facts hw).2.2.2 r i s h
      exact ⟨j, u, hu0, hus, Or.inl ⟨hL, hF⟩⟩
  · -- no faults: every robot reports the exit, and only the exit
    intro w _ i
    exact ⟨fun _ _ => rfl, fun _ y hy => (Option.some.inj hy).symm⟩
  · -- deterministic
    intro _ w r r' i t
    rfl
  · -- nominal speed 1
    intro _ i
    rfl

/-! ### (e) The row -/

/-- The algorithm of the generated model. -/
noncomputable def solver : Models.model_disk_two_sr.Algo := ⟨strategy, strategy_admissible⟩

/-- **(b) Every exit is reached by both robots at the time `π + 2`.** -/
theorem strategy_at_deadline {w : SearchInstance} (hw : WellFormed Models.parts_disk_two_sr w)
    (r : Fin strategy.k → ℝ) (i : Fin strategy.k) :
    strategy.γ w r i (Real.pi + 2) = w.hidden := by
  obtain ⟨-, -, -, hS⟩ := wf_facts hw
  obtain ⟨h1, h2, hp⟩ := exitAngle_spec hS
  rw [strategy_γ]
  rcases fin2_cases i with rfl | rfl
  · rw [run_sender, senderRun_deadline h1 h2 hp]
  · rw [run_receiver, receiverRun_deadline h1 h2 hp]

theorem solver_solves (w : Models.model_disk_two_sr.World) :
    Models.model_disk_two_sr.Solves solver w := by
  change withinOf Models.parts_disk_two_sr (taskStrategyOf Models.parts_disk_two_sr strategy w.1) w.1
  intro i _
  have hπ := Real.pi_pos
  refine ⟨Real.pi + 2, by linarith, le_rfl, w.1.hidden, ?_, ?_⟩
  · rw [(wf_facts w.2).1]; exact Finset.mem_singleton_self _
  · exact strategy_at_deadline w.2 _ i

theorem solver_cost (w : Models.model_disk_two_sr.World) :
    Models.model_disk_two_sr.cost solver w = Real.pi + 2 := by
  change strategy.dist.expect (fun _ => strategy.T) = Real.pi + 2
  exact SearchDistribution.expect_const _ _

/-- **`obligation_Georgiou2022Asymmetric_disk_two_sr_0`**: a Sender and a Receiver evacuate the
unit disk in time `π + 2` ([Georgiou2022Asymmetric], Theorem 4), over the generated model. -/
theorem Georgiou2022Asymmetric_disk_two_sr_upper :
    Claims.evacuation.obligation_Georgiou2022Asymmetric_disk_two_sr_0
      Models.model_disk_two_sr Models.model_disk_two_sr_assumptions := by
  refine ⟨solver, trivial, trivial, trivial, ?_,
    admits_instanceOf_one _ _ _ .disk rfl (show 1 ≤ 2 by norm_num) rfl (disk_ok_instanceOf _ _)
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h), ?_⟩
  · intro w
    exact le_of_eq (solver_cost w)
  · intro w _
    exact solver_solves w

end MobilityMatters.Survey.EvacuationRows.DiskSenderReceiverRow

#print axioms MobilityMatters.Survey.EvacuationRows.DiskSenderReceiverRow.Georgiou2022Asymmetric_disk_two_sr_upper
