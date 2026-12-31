module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Sender/receiver disk evacuation: trajectory and communication checkpoint

Georgiou, Giachoudis and Kranakis, Algorithm 1 and §§2.2–2.4.  The sender's
partial trajectory is specified explicitly below; it is not yet proved to be
unit speed.  The communication lemmas use the generated model's actual `Learns`
relation.  They do not assert that the paper's strategy is already admissible,
or that the generated upper-bound obligation has been proved.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.EvacuationDisk

/-- Points of the plane: the two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`, indexed by `Fin 2`. Used for the positions returned by `meetingPoint`, `receiverR4` and `senderCurve`. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The reserved function from §2.4 of the paper. -/
noncomputable def alpha (t : ℝ) : ℝ :=
  1 - Real.pi / 2 + (-2 + Real.pi / 2) * Real.sin (t / 2)

/-- The time available to travel from the exit to the meeting point. -/
noncomputable def travelTime (t : ℝ) : ℝ := (Real.pi - t) / 2

/-- The point sought by the receiver after finding the exit at angle `-t`.
The final endpoint is defined separately because the displayed formula is 0/0 there. -/
noncomputable def meetingPoint (t : ℝ) : Point :=
  if t = Real.pi then circlePoint (-Real.pi) else
    let d := Real.sqrt (Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2)
    WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then Real.cos t + (alpha t - Real.cos t) * travelTime t / d
      else -Real.sin t + Real.sin t * travelTime t / d)

/-- Exact missing speed obligation for the paper's partial trajectory.  The
parameter `t` runs twice as fast as physical time during S4. -/
def SenderPhaseSpeedValid : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
    dist (meetingPoint a) (meetingPoint b) ≤ (b - a) / 2

/-- The sender reaches `meetingPoint t` at this global time in phase S4. -/
noncomputable def meetingTime (t : ℝ) : ℝ := 2 + Real.pi / 2 + t / 2

/-- The value of `alpha` at `0`. Since `sin 0 = 0`, the defining formula `1 - Real.pi / 2 + (-2 + Real.pi / 2) * Real.sin (t / 2)` reduces to `1 - Real.pi / 2`. No hypothesis is needed. -/
@[simp] theorem alpha_zero : alpha 0 = 1 - Real.pi / 2 := by
  simp [alpha]

/-- The value of `alpha` at `Real.pi`. Here `sin (Real.pi / 2) = 1`, so the defining formula `1 - Real.pi / 2 + (-2 + Real.pi / 2) * Real.sin (t / 2)` simplifies to `-1`. -/
@[simp] theorem alpha_pi : alpha Real.pi = -1 := by
  simp [alpha, Real.sin_pi_div_two]
  ring

/-- The endpoint case of `meetingPoint`: at `t = Real.pi` the displayed formula is `0/0`, so the definition takes the separate branch `circlePoint (-Real.pi)` instead. -/
@[simp] theorem meetingPoint_pi : meetingPoint Real.pi = circlePoint (-Real.pi) := by
  simp [meetingPoint]

/-- The receiver and the sender are scheduled to reach `M_t` simultaneously. -/
theorem receiver_arrival_time (t : ℝ) :
    (2 + t) + travelTime t = meetingTime t := by
  unfold travelTime meetingTime
  ring

/-- Returning along the same segment meets the exact claimed deadline. -/
theorem receiver_return_time (t : ℝ) :
    meetingTime t + travelTime t = Real.pi + 2 := by
  unfold meetingTime travelTime
  ring

/-- If `t ≤ Real.pi`, then the travel time `(Real.pi - t) / 2` from the exit to the meeting point is nonnegative. -/
theorem travelTime_nonneg {t : ℝ} (ht : t ≤ Real.pi) : 0 ≤ travelTime t := by
  unfold travelTime
  linarith

/-- Factoring the paper's denominator in the physical time variable exposes
the vanishing endpoint factor; this is exact and uses no numerical evaluation. -/
theorem alpha_sub_cos_two_mul (u : ℝ) :
    alpha (2 * u) - Real.cos (2 * u) =
      (Real.sin u - 1) * (2 * Real.sin u + Real.pi / 2) := by
  have h := Real.sin_sq_add_cos_sq u
  rw [alpha, Real.cos_two_mul]
  have heq : (2 * u) / 2 = u := by ring
  rw [heq]
  nlinarith

/-- Factorisation of the squared denominator of `meetingPoint` at the doubled parameter `2 * u`: `Real.sin (2 * u) ^ 2 + (alpha (2 * u) - Real.cos (2 * u)) ^ 2` equals `(1 - Real.sin u)` times the explicit bracket in the statement. No hypothesis on `u` is needed; the factor `1 - Real.sin u` exposes the vanishing endpoint. -/
theorem meeting_denominator_factor (u : ℝ) :
    Real.sin (2 * u) ^ 2 + (alpha (2 * u) - Real.cos (2 * u)) ^ 2 =
      (1 - Real.sin u) * (8 * (Real.sin u) ^ 2 + 2 * Real.pi * Real.sin u * (1 - Real.sin u) +
        (Real.pi ^ 2 / 4) * (1 - Real.sin u)) := by
  rw [Real.sin_two_mul, alpha_sub_cos_two_mul]
  have h := Real.sin_sq_add_cos_sq u
  nlinarith [mul_nonneg (sq_nonneg (Real.sin u)) (sq_nonneg (Real.cos u)),
    congrArg (fun x : ℝ => (4 * Real.sin u ^ 2) * x) h]

/-- For `0 ≤ t < Real.pi`, the denominator `Real.sqrt (Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2)` occurring in the definition of `meetingPoint t` is strictly positive, hence nonzero. At `t = 0` this uses `alpha_zero` and `Real.pi > 0`; for `t > 0` it uses `Real.sin t > 0`. -/
theorem denominator_pos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    0 < Real.sqrt (Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2) := by
  apply Real.sqrt_pos.2
  by_cases h : t = 0
  · subst t
    simp only [Real.sin_zero, alpha_zero, Real.cos_zero]
    have hp := Real.pi_pos
    nlinarith [sq_pos_of_pos hp]
  · have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ht0 (Ne.symm h)) htpi
    have hsq : 0 < Real.sin t ^ 2 := sq_pos_of_pos hs
    nlinarith [sq_nonneg (alpha t - Real.cos t)]

/-- The meeting point at `t = 0`, written out coordinatewise: the first coordinate is `1 - Real.pi / 2` (from `alpha_zero` and `travelTime 0 = Real.pi / 2`) and the second is `0`. The denominator at `t = 0` is `Real.pi / 2`. -/
theorem meetingPoint_zero : meetingPoint 0 =
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 1 - Real.pi / 2 else 0) := by
  have hp : 0 < Real.pi / 2 := by positivity
  have hs : Real.sqrt ((Real.pi / 2) ^ 2) = Real.pi / 2 := Real.sqrt_sq_eq_abs _ |>.trans (abs_of_pos hp)
  have hn : (0 : ℝ) ≠ Real.pi := ne_of_lt Real.pi_pos
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [meetingPoint, hn, ↓reduceIte, WithLp.ofLp_toLp]
    norm_num only [Fin.isValue, ↓reduceIte, Real.sin_zero, Real.cos_zero, alpha_zero,
      travelTime, sub_zero, zero_pow, zero_add]
    have heq : (1 - Real.pi / 2 - 1) ^ 2 = (Real.pi / 2) ^ 2 := by ring
    rw [heq, hs]
    have hne : Real.pi / 2 ≠ 0 := ne_of_gt hp
    field_simp <;> ring_nf
  · simp [meetingPoint, hn, travelTime]

/-- For `0 ≤ t < Real.pi`, the meeting point `meetingPoint t` lies at distance exactly `travelTime t` from the exit `circlePoint (-t)`, i.e. the point at angle `-t` on the circle. The hypothesis `t < Real.pi` keeps the denominator positive via `denominator_pos`. -/
theorem meetingPoint_exit_distance {t : ℝ} (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    dist (meetingPoint t) (circlePoint (-t)) = travelTime t := by
  have hd := denominator_pos ht0 htpi
  have hdne := ne_of_gt hd
  have hd2 : (Real.sqrt (Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2)) ^ 2 =
      Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  have hw : 0 ≤ travelTime t := travelTime_nonneg (le_of_lt htpi)
  have hsq : dist (meetingPoint t) (circlePoint (-t)) ^ 2 = travelTime t ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    have hne : t ≠ Real.pi := ne_of_lt htpi
    simp only [meetingPoint, hne, ↓reduceIte, WithLp.ofLp_toLp,
      circlePoint_zero, circlePoint_one, Real.cos_neg, Real.sin_neg, sq_abs]
    norm_num only [Fin.isValue, one_ne_zero, ↓reduceIte]
    field_simp
    rw [hd2]
    ring
  nlinarith [dist_nonneg (x := meetingPoint t) (y := circlePoint (-t))]

open MobilityMatters.Survey.EvacuationDisk.TwoWireless

/-- The closed-interval version of `meetingPoint_exit_distance`: for `0 ≤ t ≤ Real.pi` the distance from `meetingPoint t` to the exit `circlePoint (-t)` is `travelTime t`. The endpoint `t = Real.pi` is handled separately through `meetingPoint_pi` and the value of `travelTime` there; the interior case is `meetingPoint_exit_distance`. -/
theorem meetingPoint_exit_distance_closed {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    dist (meetingPoint t) (circlePoint (-t)) = travelTime t := by
  rcases lt_or_eq_of_le htpi with h | rfl
  · exact meetingPoint_exit_distance ht0 h
  · simp [meetingPoint_pi, travelTime]

/-- Receiver phase R4 after discovery, extended to earlier times by clamping.
This is a phase of the strategy, not a complete exit-dependent run. -/
noncomputable def receiverR4 (t s : ℝ) : Point :=
  if s ≤ meetingTime t then
    travel (circlePoint (-t)) (meetingPoint t) (s - (2 + t))
  else travel (meetingPoint t) (circlePoint (-t)) (s - meetingTime t)

/-- The receiver's phase-R4 position at the discovery time `2 + t` is the exit `circlePoint (-t)`, for `t ≤ Real.pi`. This is the starting point of the outbound `travel` segment in the definition of `receiverR4`, reached at elapsed time `0`. -/
theorem receiverR4_discovery {t : ℝ} (htpi : t ≤ Real.pi) :
    receiverR4 t (2 + t) = circlePoint (-t) := by
  have h : 2 + t ≤ meetingTime t := by unfold meetingTime; linarith
  simp [receiverR4, h, Motion.travel_zero]

/-- For `0 ≤ t ≤ Real.pi`, at the scheduled meeting time `meetingTime t` the phase-R4 receiver is at `meetingPoint t`. The outbound leg lasts `travelTime t`, which matches the distance from the exit via `meetingPoint_exit_distance_closed`. -/
theorem receiverR4_meeting {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    receiverR4 t (meetingTime t) = meetingPoint t := by
  simp only [receiverR4, le_rfl, ↓reduceIte]
  apply Motion.travel_eq_end
  rw [dist_comm, meetingPoint_exit_distance_closed ht0 htpi]
  have h := receiver_arrival_time t
  linarith

/-- For `0 ≤ t ≤ Real.pi`, at the deadline `Real.pi + 2` the phase-R4 receiver is back at the exit `circlePoint (-t)`. The return leg lasts `travelTime t` from `meetingTime t`, meeting the deadline exactly; the endpoint `t = Real.pi` is the degenerate case where the meeting point is the exit itself. -/
theorem receiverR4_return {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    receiverR4 t (Real.pi + 2) = circlePoint (-t) := by
  by_cases h : Real.pi + 2 ≤ meetingTime t
  · have hp : t = Real.pi := by unfold meetingTime at h; linarith
    subst t
    simp [receiverR4, meetingPoint_pi, Motion.travel_self]
  · simp only [receiverR4, h, ↓reduceIte]
    apply Motion.travel_eq_end
    rw [meetingPoint_exit_distance_closed ht0 htpi]
    have heq := receiver_return_time t
    linarith

/-- For `0 ≤ t ≤ Real.pi`, the phase-R4 receiver trajectory `receiverR4 t` is unit-speed bounded: `SpeedBounded 1 (receiverR4 t)`, i.e. for `0 ≤ s ≤ u`, `dist ((receiverR4 t) s) ((receiverR4 t) u) ≤ u - s`. The bounds on `t` are used to show the outbound and return `travel` legs have length `travelTime t` (`meetingPoint_exit_distance_closed`), so the two legs concatenate at `meetingTime t` without exceeding speed `1`. -/
theorem receiverR4_speedBounded {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    SpeedBounded 1 (receiverR4 t) := by
  unfold receiverR4
  apply MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion.speedBounded_concat
    (show 0 ≤ meetingTime t by unfold meetingTime; linarith [Real.pi_pos])
    (Motion.travel_shift_speedBounded _ _ _)
    (Motion.travel_shift_speedBounded _ _ _)
  simp only [sub_self, Motion.travel_zero]
  apply Motion.travel_eq_end
  rw [dist_comm, meetingPoint_exit_distance_closed ht0 htpi]
  have h := receiver_arrival_time t
  linarith

/-- A sender can immediately transmit an exit discovery to a receiver, including
when they are in different places. -/
theorem sender_to_receiver {alg : SearchStrategy} {w : SearchInstance}
    {sender receiver : Fin alg.k} {u s : ℝ}
    (hsender : sender ∈ alg.senders) (hreceiver : receiver ∉ alg.senders)
    (hu0 : 0 ≤ u) (hus : u ≤ s) (hfound : Found alg w sender u) :
    ∃ j v, 0 ≤ v ∧ v ≤ s ∧
      Learns .sr alg.senders (alg.γ w alg.coins) j receiver v s ∧ Found alg w j v := by
  refine ⟨sender, u, hu0, hus, ?_, hfound⟩
  exact Or.inr ⟨hsender, hreceiver, hus⟩

/-- Receiver discoveries reach the sender only when they meet.  The meeting is
on the actual run used by `CommOk`, not on a hypothetical comparison run. -/
theorem receiver_to_sender_at_meeting {alg : SearchStrategy} {w : SearchInstance}
    {sender receiver : Fin alg.k} {u v s : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hvs : v ≤ s)
    (hfound : Found alg w receiver u)
    (hmeet : alg.γ w alg.coins receiver v = alg.γ w alg.coins sender v) :
    ∃ j z, 0 ≤ z ∧ z ≤ s ∧
      Learns .sr alg.senders (alg.γ w alg.coins) j sender z s ∧ Found alg w j z := by
  refine ⟨receiver, u, hu0, le_trans huv hvs, ?_, hfound⟩
  exact Or.inl (Or.inr ⟨v, huv, hvs, hmeet⟩)

/-- Phase R4: when the actual sender and receiver paths reach the specified
meeting point, the receiver's discovery can reach the sender by that time,
and the scheduled return reaches the exact deadline.  Arrival at the point is
an explicit hypothesis, not a claim that the whole strategy is constructed. -/
theorem phaseR4_communication_and_schedule {alg : SearchStrategy} {w : SearchInstance}
    {sender receiver : Fin alg.k} {t : ℝ}
    (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi)
    (hfound : alg.γ w alg.coins receiver (2 + t) = w.hidden)
    (hreceiver : alg.γ w alg.coins receiver (meetingTime t) = meetingPoint t)
    (hsender : alg.γ w alg.coins sender (meetingTime t) = meetingPoint t) :
    (∃ j u, 0 ≤ u ∧ u ≤ meetingTime t ∧
      Learns .sr alg.senders (alg.γ w alg.coins) j sender u (meetingTime t) ∧
      Found alg w j u) ∧ meetingTime t + travelTime t = Real.pi + 2 := by
  have h0 : 0 ≤ 2 + t := by linarith
  have hle : 2 + t ≤ meetingTime t := by
    unfold meetingTime
    linarith
  have hf : Found alg w receiver (2 + t) := ⟨2 + t, h0, le_rfl, hfound⟩
  refine ⟨receiver_to_sender_at_meeting h0 hle le_rfl hf ?_, receiver_return_time t⟩
  exact hreceiver.trans hsender.symm

/-- In the absence of a meeting, a distinct receiver cannot transmit wirelessly
to a sender; this checks the orientation of the channel used above. -/
theorem receiver_cannot_transmit_without_meeting {alg : SearchStrategy} {w : SearchInstance}
    {sender receiver : Fin alg.k} {u s : ℝ}
    (hne : receiver ≠ sender) (hreceiver : receiver ∉ alg.senders)
    (hno : ∀ v, u ≤ v → v ≤ s →
      alg.γ w alg.coins receiver v ≠ alg.γ w alg.coins sender v) :
    ¬ Learns .sr alg.senders (alg.γ w alg.coins) receiver sender u s := by
  intro h
  rcases h with (heq | ⟨v, huv, hvs, hmeet⟩) | ⟨hmem, _, _⟩
  · exact hne heq
  · exact hno v huv hvs hmeet
  · exact hreceiver hmem

end MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver


/-!
# Sender speed: exact reduction

The phase is parametrised by physical time `u ∈ [0, π/2]`.  The definitions
below remove the endpoint singularity and calculate the exact velocity.  The
conditional theorems reduce `SenderPhaseSpeedValid` to three explicit
numerator inequalities; those interval inequalities remain unproved.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed

/-- `u` is physical time measured from the start of the sender's S4 phase. -/
noncomputable def k (u : ℝ) : ℝ :=
  (2 * Real.sin u + Real.pi / 2) / (1 + Real.sin u)
/-- The claimed derivative of `k` at `u`: `(2 - Real.pi / 2) * Real.cos u / (1 + Real.sin u) ^ 2`. This is the quotient-rule value for `k u = (2 * Real.sin u + Real.pi / 2) / (1 + Real.sin u)`; it is only asserted as a derivative when the denominator is nonzero, as in `hasDerivAt_k`. -/
noncomputable def kPrime (u : ℝ) : ℝ :=
  (2 - Real.pi / 2) * Real.cos u / (1 + Real.sin u) ^ 2
/-- First coordinate of the auxiliary pair `(x, y)` in the sender-speed calculation: `x u = -Real.cos u * k u`, where `k` is the regularised direction factor. Its claimed derivative is `xPrime`. -/
noncomputable def x (u : ℝ) : ℝ := -Real.cos u * k u
/-- Second coordinate of the auxiliary pair `(x, y)` in the sender-speed calculation: `y u = 2 * Real.sin u`. Its claimed derivative is `yPrime`. -/
noncomputable def y (u : ℝ) : ℝ := 2 * Real.sin u
/-- The claimed derivative of `x` at `u`: `Real.sin u * k u - Real.cos u * kPrime u`, obtained by the product rule applied to `x u = -Real.cos u * k u` (using `kPrime` for the derivative of `k`). It is only asserted as a derivative when `1 + Real.sin u ≠ 0`, as in `hasDerivAt_x`. -/
noncomputable def xPrime (u : ℝ) : ℝ := Real.sin u * k u - Real.cos u * kPrime u
/-- The claimed derivative of `y` at `u`: `2 * Real.cos u`, from differentiating `y u = 2 * Real.sin u`. -/
noncomputable def yPrime (u : ℝ) : ℝ := 2 * Real.cos u
/-- The Euclidean norm of the auxiliary pair `(x, y)`: `d u = Real.sqrt (x u ^ 2 + y u ^ 2)`. Positivity on `0 ≤ u ≤ Real.pi / 2` is proved separately in `d_pos`. -/
noncomputable def d (u : ℝ) : ℝ := Real.sqrt (x u ^ 2 + y u ^ 2)
/-- The signed turning rate of the auxiliary pair `(x, y)`: `(x u * yPrime u - y u * xPrime u) / (x u ^ 2 + y u ^ 2)`, i.e. the cross product of `(x, y)` with its claimed derivative `(xPrime, yPrime)`, divided by the squared norm `d u ^ 2`. As a definition it carries no nonvanishing hypothesis. -/
noncomputable def turn (u : ℝ) : ℝ :=
  (x u * yPrime u - y u * xPrime u) / (x u ^ 2 + y u ^ 2)
/-- The `x`-component of the exact velocity formula in the sender-speed reduction: `-2 * Real.sin (2 * u) - x u / d u - (Real.pi / 2 - u) * turn u * y u / d u`. The second term is the unit-direction component and the third the turning correction, both scaled by the remaining time `Real.pi / 2 - u`. -/
noncomputable def velX (u : ℝ) : ℝ :=
  -2 * Real.sin (2 * u) - x u / d u -
    (Real.pi / 2 - u) * turn u * y u / d u
/-- The `y`-component of the exact velocity formula in the sender-speed reduction: `-2 * Real.cos (2 * u) - y u / d u + (Real.pi / 2 - u) * turn u * x u / d u`. The second term is the unit-direction component and the third the turning correction, with the opposite sign to the correction in `velX`. -/
noncomputable def velY (u : ℝ) : ℝ :=
  -2 * Real.cos (2 * u) - y u / d u +
    (Real.pi / 2 - u) * turn u * x u / d u
/-- The squared speed of the velocity formula `(velX, velY)`: `speedSq u = velX u ^ 2 + velY u ^ 2`. Bounding this quantity by `1` is the exact speed obligation addressed by the conditional theorems in this section. -/
noncomputable def speedSq (u : ℝ) : ℝ := velX u ^ 2 + velY u ^ 2

/-- If `1 + Real.sin u ≠ 0` (the denominator of `k` is nonzero), then `k` is differentiable at `u` with derivative `kPrime u`: `HasDerivAt k (kPrime u) u`. The proof applies the quotient rule to `k u = (2 * Real.sin u + Real.pi / 2) / (1 + Real.sin u)`. -/
theorem hasDerivAt_k (u : ℝ) (hden : 1 + Real.sin u ≠ 0) :
    HasDerivAt k (kPrime u) u := by
  have hn : HasDerivAt (fun z : ℝ => 2 * Real.sin z + Real.pi / 2)
      (2 * Real.cos u) u := by
    convert ((hasDerivAt_const u (2 : ℝ)).mul (Real.hasDerivAt_sin u)).add
      (hasDerivAt_const u (Real.pi / 2)) using 1 <;> simp
  have hd : HasDerivAt (fun z : ℝ => 1 + Real.sin z) (Real.cos u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).add (Real.hasDerivAt_sin u) using 1 <;> simp
  convert hn.div hd hden using 1
  · rfl
  · simp only [kPrime]
    field_simp
    <;> ring

/-- If `1 + Real.sin u ≠ 0`, the denominator of `k` is nonzero, so `k` is differentiable at `u` by `hasDerivAt_k`. Hence `x`, defined as `-Real.cos u * k u`, is differentiable at `u` with derivative `xPrime u = Real.sin u * k u - Real.cos u * kPrime u`, by the product rule. -/
theorem hasDerivAt_x (u : ℝ) (hden : 1 + Real.sin u ≠ 0) :
    HasDerivAt x (xPrime u) u := by
  have hc := (Real.hasDerivAt_cos u).neg
  have hk := hasDerivAt_k u hden
  convert hc.mul hk using 1
  · funext z
    rfl
  · simp only [xPrime, Pi.neg_apply, neg_neg]
    ring

/-- With no hypothesis on `u`, `y`, defined as `2 * Real.sin u`, is differentiable at `u` with derivative `yPrime u = 2 * Real.cos u`. -/
theorem hasDerivAt_y (u : ℝ) : HasDerivAt y (yPrime u) u := by
  convert (hasDerivAt_const u (2 : ℝ)).mul (Real.hasDerivAt_sin u) using 1
  · funext z
    rfl
  · simp [yPrime]

/-- For `0 ≤ u ≤ Real.pi / 2`, the norm `d u = Real.sqrt (x u ^ 2 + y u ^ 2)` of the auxiliary pair `(x, y)` is strictly positive. On this interval `Real.sin u` is nonnegative and `k u` is positive, so at least one of `x u` and `y u` is nonzero: `y u` when `Real.sin u ≠ 0`, and `x u` when `Real.sin u = 0`. -/
theorem d_pos {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) : 0 < d u := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hp : 0 < Real.pi / 2 := by positivity
  have hk : 0 < k u := by unfold k; positivity
  have hkne : k u ≠ 0 := ne_of_gt hk
  unfold d
  apply Real.sqrt_pos.2
  by_cases h : Real.sin u = 0
  · have hc : Real.cos u ≠ 0 := by
      intro hc
      have he := Real.sin_sq_add_cos_sq u
      rw [h, hc] at he
      norm_num at he
    have hx : x u ≠ 0 := by
      unfold x
      exact mul_ne_zero (neg_ne_zero.mpr hc) hkne
    have hxp : 0 < x u ^ 2 := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg (y u)]
  · have hy : y u ≠ 0 := by unfold y; exact mul_ne_zero (by norm_num) h
    have hyp : 0 < y u ^ 2 := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg (x u)]

/-- The regularised direction stays uniformly away from the zero vector. -/
theorem k_bounds {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    1 ≤ k u ∧ k u ≤ 2 := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hp : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hp4 : Real.pi < 4 := Real.pi_lt_four
  have hden : 0 < 1 + Real.sin u := by positivity
  unfold k
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith

/-- For `0 ≤ u ≤ Real.pi / 2`, the norm `d u = Real.sqrt (x u ^ 2 + y u ^ 2)` satisfies `1 ≤ d u ∧ d u ≤ 2`. This follows from the bounds `1 ≤ k u ∧ k u ≤ 2` in `k_bounds`, together with `x u ^ 2 = Real.cos u ^ 2 * k u ^ 2` and `y u ^ 2 = 4 * Real.sin u ^ 2`. -/
theorem d_bounds {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    1 ≤ d u ∧ d u ≤ 2 := by
  have hk := k_bounds hu0 hupi
  have hk0 : 0 ≤ k u := by linarith [hk.1]
  have hklo : 1 ≤ k u ^ 2 := by nlinarith [hk.1]
  have hkhi : k u ^ 2 ≤ 4 := by nlinarith [hk.2]
  have hlo := mul_nonneg (sq_nonneg (Real.cos u)) (sub_nonneg.mpr hklo)
  have hhi := mul_nonneg (sq_nonneg (Real.cos u)) (sub_nonneg.mpr hkhi)
  have htrig := Real.sin_sq_add_cos_sq u
  have hd0 : 0 ≤ d u := le_of_lt (d_pos hu0 hupi)
  have hd2 : d u ^ 2 = x u ^ 2 + y u ^ 2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
  have hx : x u ^ 2 = Real.cos u ^ 2 * k u ^ 2 := by unfold x; ring
  have hy : y u ^ 2 = 4 * Real.sin u ^ 2 := by unfold y; ring
  rw [hx, hy] at hd2
  constructor <;> nlinarith

/-- If `1 + Real.sin u ≠ 0` (so `x` and `y` are differentiable, by `hasDerivAt_x` and `hasDerivAt_y`) and `d u ≠ 0`, then `d`, defined as `Real.sqrt (x u ^ 2 + y u ^ 2)`, is differentiable at `u` with derivative `(x u * xPrime u + y u * yPrime u) / d u`, by the chain rule for the square root. -/
theorem hasDerivAt_d (u : ℝ) (hden : 1 + Real.sin u ≠ 0)
    (hd : d u ≠ 0) : HasDerivAt d ((x u * xPrime u + y u * yPrime u) / d u) u := by
  have hx := hasDerivAt_x u hden
  have hy := hasDerivAt_y u
  have hp : x u ^ 2 + y u ^ 2 ≠ 0 := by
    intro h
    apply hd
    simp [d, h]
  have hraw := ((hx.pow 2).add (hy.pow 2)).sqrt hp
  simp only [Pi.add_apply, Pi.pow_apply] at hraw
  convert hraw using 1
  · funext z
    rfl
  · simp only [d]
    field_simp
    <;> ring

/-- If `1 + Real.sin u ≠ 0` and `d u ≠ 0`, the normalized first coordinate `fun z => x z / d z` is differentiable at `u` with derivative `-turn u * y u / d u`, where `turn u` is the signed turning rate defined from `x`, `y`, `xPrime` and `yPrime`. This is the quotient rule applied to `hasDerivAt_x` and `hasDerivAt_d`. -/
theorem normalized_x_deriv (u : ℝ) (hden : 1 + Real.sin u ≠ 0)
    (hd : d u ≠ 0) :
    HasDerivAt (fun z => x z / d z) (-turn u * y u / d u) u := by
  have hx := hasDerivAt_x u hden
  have hD := hasDerivAt_d u hden hd
  have hp : x u ^ 2 + y u ^ 2 ≠ 0 := by
    intro h
    apply hd
    simp [d, h]
  have hd2 : d u ^ 2 = x u ^ 2 + y u ^ 2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
  convert hx.div hD hd using 1
  dsimp only [turn]
  field_simp
  rw [hd2]
  ring

/-- If `1 + Real.sin u ≠ 0` and `d u ≠ 0`, the normalized second coordinate `fun z => y z / d z` is differentiable at `u` with derivative `turn u * x u / d u`, where `turn u` is the signed turning rate defined from `x`, `y`, `xPrime` and `yPrime`. This is the quotient rule applied to `hasDerivAt_y` and `hasDerivAt_d`, with the opposite sign to `normalized_x_deriv`. -/
theorem normalized_y_deriv (u : ℝ) (hden : 1 + Real.sin u ≠ 0)
    (hd : d u ≠ 0) :
    HasDerivAt (fun z => y z / d z) (turn u * x u / d u) u := by
  have hy := hasDerivAt_y u
  have hD := hasDerivAt_d u hden hd
  have hp : x u ^ 2 + y u ^ 2 ≠ 0 := by
    intro h
    apply hd
    simp [d, h]
  have hd2 : d u ^ 2 = x u ^ 2 + y u ^ 2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
  convert hy.div hD hd using 1
  dsimp only [turn]
  field_simp
  rw [hd2]
  ring

/-- The sender's S4 curve with the removable endpoint singularity cancelled. -/
noncomputable def senderX (u : ℝ) : ℝ :=
  Real.cos (2 * u) + (Real.pi / 2 - u) * x u / d u
/-- The second coordinate of the sender's regularised S4 curve: `-Real.sin (2 * u) + (Real.pi / 2 - u) * y u / d u`, parallel to `senderX`. The remaining time `Real.pi / 2 - u` scales the normalized direction `y u / d u` of the auxiliary pair `(x, y)`. -/
noncomputable def senderY (u : ℝ) : ℝ :=
  -Real.sin (2 * u) + (Real.pi / 2 - u) * y u / d u

/-- If `1 + Real.sin u ≠ 0` and `d u ≠ 0`, then `senderX` is differentiable at `u` with derivative `velX u`. This combines the derivative of `Real.cos (2 * u)` with the derivative of `(Real.pi / 2 - u) * (x u / d u)` from `normalized_x_deriv`. -/
theorem senderX_deriv (u : ℝ) (hden : 1 + Real.sin u ≠ 0) (hd : d u ≠ 0) :
    HasDerivAt senderX (velX u) u := by
  have ht := (hasDerivAt_const u (2 : ℝ)).mul (hasDerivAt_id u)
  have hc := (Real.hasDerivAt_cos (2 * u)).comp u ht
  have hw := (hasDerivAt_const u (Real.pi / 2)).sub (hasDerivAt_id u)
  have hv := normalized_x_deriv u hden hd
  have hp := hw.mul hv
  convert hc.add hp using 1
  · funext z
    dsimp [senderX]
    ring
  · dsimp [velX] at *
    ring

/-- If `1 + Real.sin u ≠ 0` and `d u ≠ 0`, then `senderY` is differentiable at `u` with derivative `velY u`. This combines the derivative of `-Real.sin (2 * u)` with the derivative of `(Real.pi / 2 - u) * (y u / d u)` from `normalized_y_deriv`. -/
theorem senderY_deriv (u : ℝ) (hden : 1 + Real.sin u ≠ 0) (hd : d u ≠ 0) :
    HasDerivAt senderY (velY u) u := by
  have ht := (hasDerivAt_const u (2 : ℝ)).mul (hasDerivAt_id u)
  have hs := ((Real.hasDerivAt_sin (2 * u)).comp u ht).neg
  have hw := (hasDerivAt_const u (Real.pi / 2)).sub (hasDerivAt_id u)
  have hv := normalized_y_deriv u hden hd
  have hp := hw.mul hv
  convert hs.add hp using 1
  · funext z
    dsimp [senderY]
    ring
  · dsimp [velY] at *
    ring

/-- If `1 + Real.sin u ≠ 0`, the first-coordinate difference in `meetingPoint` at the doubled parameter `2 * u` factors as `MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) - Real.cos (2 * u) = Real.cos u * x u`, using `alpha_sub_cos_two_mul` and the definition `x u = -Real.cos u * k u`. This exposes the common factor `Real.cos u` in the denominator of `meetingPoint`. -/
theorem direction_x_factor (u : ℝ) (hden : 1 + Real.sin u ≠ 0) :
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) -
      Real.cos (2 * u) = Real.cos u * x u := by
  rw [MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha_sub_cos_two_mul]
  unfold x k
  field_simp
  have h := Real.sin_sq_add_cos_sq u
  nlinarith [congrArg (fun z : ℝ => z * (2 * Real.sin u + Real.pi / 2)) h]

theorem direction_y_factor (u : ℝ) : Real.sin (2 * u) = Real.cos u * y u := by
  simp [Real.sin_two_mul, y]
  ring

theorem denominator_factor {u : ℝ} (hu0 : 0 ≤ u) (hupi : u < Real.pi / 2) :
    Real.sqrt (Real.sin (2 * u) ^ 2 +
      (MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) -
        Real.cos (2 * u)) ^ 2) = Real.cos u * d u := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hden : 1 + Real.sin u ≠ 0 := by positivity
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupi⟩
  rw [direction_x_factor u hden, direction_y_factor u]
  have heq : (Real.cos u * y u) ^ 2 + (Real.cos u * x u) ^ 2 =
      Real.cos u ^ 2 * (x u ^ 2 + y u ^ 2) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rfl

/-- The regularised S4 curve in Euclidean coordinates. -/
noncomputable def senderCurve (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then senderX u else senderY u)

theorem senderCurve_meeting {u : ℝ} (hu0 : 0 ≤ u) (hupi : u < Real.pi / 2) :
    senderCurve u =
      MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint (2 * u) := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hden : 1 + Real.sin u ≠ 0 := by positivity
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupi⟩
  have hcne : Real.cos u ≠ 0 := ne_of_gt hc
  have hune : 2 * u ≠ Real.pi := by linarith
  have hx := direction_x_factor u hden
  have hy := direction_y_factor u
  have hd := denominator_factor hu0 hupi
  have hw : MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.travelTime (2 * u) =
      Real.pi / 2 - u := by
    unfold MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.travelTime
    ring
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [senderCurve, MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint,
      hune, ↓reduceIte, WithLp.ofLp_toLp]
    change senderX u = Real.cos (2 * u) +
      (MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) - Real.cos (2 * u)) *
      MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.travelTime (2 * u) /
      Real.sqrt (Real.sin (2 * u) ^ 2 +
        (MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) - Real.cos (2 * u)) ^ 2)
    rw [hd, hx, hw]
    unfold senderX
    field_simp
  · simp only [senderCurve, MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint,
      hune, ↓reduceIte, WithLp.ofLp_toLp]
    change senderY u = -Real.sin (2 * u) + Real.sin (2 * u) *
      MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.travelTime (2 * u) /
      Real.sqrt (Real.sin (2 * u) ^ 2 +
        (MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.alpha (2 * u) - Real.cos (2 * u)) ^ 2)
    rw [hd, hw]
    unfold senderY
    rw [hy]
    field_simp

theorem senderCurve_endpoint : senderCurve (Real.pi / 2) =
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint Real.pi := by
  rw [MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint_pi]
  have heq : 2 * (Real.pi / 2) = Real.pi := by ring
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [senderCurve, senderX, MobilityMatters.Survey.EvacuationDisk.circlePoint, heq]
  · simp [senderCurve, senderY, MobilityMatters.Survey.EvacuationDisk.circlePoint, heq]

theorem senderCurve_meeting_closed {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    senderCurve u =
      MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.meetingPoint (2 * u) := by
  rcases lt_or_eq_of_le hupi with h | rfl
  · exact senderCurve_meeting hu0 h
  · convert senderCurve_endpoint using 1 <;> congr 1 <;> ring

noncomputable def senderVelocity (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then velX u else velY u)

theorem senderCurve_deriv (u : ℝ) (hden : 1 + Real.sin u ≠ 0) (hd : d u ≠ 0) :
    HasDerivAt senderCurve (senderVelocity u) u := by
  have hv : HasDerivAt (fun z : ℝ => fun i : Fin 2 =>
      if i = 0 then senderX z else senderY z)
      (fun i : Fin 2 => if i = 0 then velX u else velY u) u := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using senderX_deriv u hden hd
    · simpa using senderY_deriv u hden hd
  have he := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hv
  exact he

theorem senderVelocity_norm_sq (u : ℝ) : ‖senderVelocity u‖ ^ 2 = speedSq u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [senderVelocity, speedSq]

theorem senderPhase_of_speedSq
    (hbound : ∀ u, 0 ≤ u → u ≤ Real.pi / 2 → speedSq u ≤ 1) :
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.SenderPhaseSpeedValid := by
  intro a b ha hab hb
  have hb0 : 0 ≤ b := le_trans ha hab
  have hhalf : a / 2 ≤ b / 2 := by linarith
  have hder : ∀ u ∈ Set.Icc (a / 2) (b / 2),
      HasDerivWithinAt senderCurve (senderVelocity u) (Set.Icc (a / 2) (b / 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hupi : u ≤ Real.pi / 2 := by linarith [hu.2]
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
    have hn : 1 + Real.sin u ≠ 0 := by positivity
    have hd := ne_of_gt (d_pos hu0 hupi)
    exact (senderCurve_deriv u hn hd).hasDerivWithinAt
  have hnorm : ∀ u ∈ Set.Ico (a / 2) (b / 2), ‖senderVelocity u‖ ≤ 1 := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hupi : u ≤ Real.pi / 2 := by linarith [hu.2]
    have h := hbound u hu0 hupi
    rw [← senderVelocity_norm_sq] at h
    nlinarith [norm_nonneg (senderVelocity u)]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hder hnorm (b / 2) ⟨hhalf, le_rfl⟩
  have hea := senderCurve_meeting_closed (u := a / 2) (by linarith) (by linarith)
  have heb := senderCurve_meeting_closed (u := b / 2) (by linarith) (by linarith)
  have hA : 2 * (a / 2) = a := by ring
  have hB : 2 * (b / 2) = b := by ring
  rw [hA] at hea
  rw [hB] at heb
  rw [hea, heb] at hm
  rw [dist_eq_norm, norm_sub_rev]
  linarith

/-- Numerator of the horizontal physical-time velocity after clearing denominators. -/
noncomputable def numeratorX (u : ℝ) : ℝ :=
  let q := x u ^ 2 + y u ^ 2
  let h := x u * yPrime u - y u * xPrime u
  (-2 : ℝ) * Real.sin (2 * u) * d u * q - x u * q - (Real.pi / 2 - u) * h * y u

/-- Numerator of the vertical physical-time velocity after clearing denominators. -/
noncomputable def numeratorY (u : ℝ) : ℝ :=
  let q := x u ^ 2 + y u ^ 2
  let h := x u * yPrime u - y u * xPrime u
  (-2 : ℝ) * Real.cos (2 * u) * d u * q - y u * q + (Real.pi / 2 - u) * h * x u

theorem speedSq_iff_numerator {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    speedSq u ≤ 1 ↔
      numeratorX u ^ 2 + numeratorY u ^ 2 ≤
        (d u * (x u ^ 2 + y u ^ 2)) ^ 2 := by
  have hd := d_pos hu0 hupi
  have hdne := ne_of_gt hd
  have hq : 0 < x u ^ 2 + y u ^ 2 := by
    have hd2 : d u ^ 2 = x u ^ 2 + y u ^ 2 := by
      unfold d
      rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hqne := ne_of_gt hq
  have hp : 0 < (d u * (x u ^ 2 + y u ^ 2)) ^ 2 := sq_pos_of_pos (mul_pos hd hq)
  have heq : speedSq u = (numeratorX u ^ 2 + numeratorY u ^ 2) /
      (d u * (x u ^ 2 + y u ^ 2)) ^ 2 := by
    unfold speedSq velX velY turn numeratorX numeratorY
    field_simp
  rw [heq, div_le_one hp]

theorem senderPhase_of_numerator_bounds
    (hbound : ∀ u, 0 ≤ u → u ≤ Real.pi / 2 →
      numeratorX u ^ 2 + numeratorY u ^ 2 ≤
        (d u * (x u ^ 2 + y u ^ 2)) ^ 2) :
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.SenderPhaseSpeedValid := by
  apply senderPhase_of_speedSq
  intro u hu0 hupi
  exact (speedSq_iff_numerator hu0 hupi).2 (hbound u hu0 hupi)

/-- The three exact subinterval obligations used by the paper suffice. -/
theorem senderPhase_of_three_bounds
    (hleft : ∀ u, 0 ≤ u → u ≤ 1 / 10 →
      numeratorX u ^ 2 + numeratorY u ^ 2 ≤ (d u * (x u ^ 2 + y u ^ 2)) ^ 2)
    (hmiddle : ∀ u, 1 / 10 ≤ u → u ≤ 1 →
      numeratorX u ^ 2 + numeratorY u ^ 2 ≤ (d u * (x u ^ 2 + y u ^ 2)) ^ 2)
    (hright : ∀ u, 1 ≤ u → u ≤ Real.pi / 2 →
      numeratorX u ^ 2 + numeratorY u ^ 2 ≤ (d u * (x u ^ 2 + y u ^ 2)) ^ 2) :
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.SenderPhaseSpeedValid := by
  apply senderPhase_of_numerator_bounds
  intro u hu0 hupi
  by_cases h1 : u ≤ 1 / 10
  · exact hleft u hu0 h1
  · by_cases h2 : u ≤ 1
    · exact hmiddle u (le_of_not_ge h1) h2
    · exact hright u (le_of_not_ge h2) hupi

theorem speedSq_zero : speedSq 0 = 1 := by
  have hp : 0 < Real.pi / 2 := by positivity
  have hs : Real.sqrt ((Real.pi / 2) ^ 2) = Real.pi / 2 :=
    (Real.sqrt_sq_eq_abs _).trans (abs_of_pos hp)
  have hn : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [speedSq, velX, velY, x, y, d, turn, xPrime, yPrime, kPrime, k,
    Real.sin_zero, Real.cos_zero]
  norm_num only [mul_zero, zero_add, add_zero, zero_mul, sub_zero, zero_pow, one_pow,
    zero_div, neg_zero, one_mul, div_one]
  simp only [Real.sin_zero, Real.cos_zero, neg_one_mul]
  have heq : (-(Real.pi / 2)) ^ 2 = (Real.pi / 2) ^ 2 := by ring
  rw [heq, hs]
  field_simp
  <;> ring_nf

theorem speedSq_end : speedSq (Real.pi / 2) = 1 := by
  have h : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [speedSq, velX, velY, x, y, d, turn, xPrime, yPrime, kPrime, k, h,
    Real.sin_pi_div_two, Real.cos_pi_div_two] <;> norm_num

end MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed
