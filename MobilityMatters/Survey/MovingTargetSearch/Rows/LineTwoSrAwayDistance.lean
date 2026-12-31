module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwayDistance
public import MobilityMatters.Formalization.Claims.MovingTargetSearch.LineTwoSrAwayDistance
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A sender and a receiver on the line, target moving away, `d` known (`line_two_sr_away_distance`)

The row `obligation_Jawhar2025Linear_line_two_sr_away_distance_0` asks for a strategy of a sender
and a receiver that know the initial distance `d` of the target but not its speed `u`, with the
competitive ratio `1 + O(M^{10/3} log M)`, `M = 1/(1-u)` ([Jawhar2025Linear], Algorithm 5,
Theorem 6).  It is an O-bound; the strategy below meets it with the ratio `≤ 1 + 8 M²`.  It is
**not** the source's Algorithm 5 (as for the proved row `line_two_sr_away_none_0`, whose
mirrored excursions are not the source's either).

**The strategy** (`sdStrat`; robot `0` is the receiver, robot `1` the sender, `senders = {1}`):

* the receiver walks along `+x` at unit speed;
* the sender walks along `-x` with a growing lag: its distance from the origin is
  `max 0 (t - √(d t))` (`sdLag`), a unit-speed walk that falls behind by `√(d t)`;
* **target on `+x`**: the receiver meets it at `d M`, turns back, reaches the sender at `4 d M²`
  (there `√(d t) = 2 d M`), and both run down the target: capture at
  `(d - 2 d M + 8 d M²) M`, ratio `1 - 2M + 8M²`;
* **target on `-x`**: the sender meets it at `d s²`, `s = (1 + √(5-4u)) M / 2` (the root of
  `(1-u)s² - s - 1 = 0`), follows it and tells the receiver (communication `sr`), which runs to
  it: capture at `(2 d s² + d) M`, ratio `1 + 2 s² ≤ 1 + 8 M²`.

Before a meeting both robots follow a walk that depends on `d` only (`sdBase`); after it, the
robot that met the target, the receiver told by the sender, or the sender reached by the
receiver, deviate: the causality condition `CommOk` of the model.

**Model reading** (hub task 286, accepted): capture means both robots on the target
([Jawhar2025Linear] abstract); the sender is fixed per strategy; `SameKnown .distance` equates `d`
only.  No declared deviation of the audit is used beyond these readings.

`sdGlue` and `sdLin` restate `Proofs.lip_glue` and `Proofs.lip_lin` of
`Survey/MovingTargetSearch/Strategies.lean`: that file imports `Proofs.lean`, which imports every
model of the family, so its import closure is far above the budget of 60.

## Status

| source | Lean name | status |
|---|---|---|
| [Jawhar2025Linear] Thm 6 (Alg. 5), ratio `1 + O(M^{10/3} log M)`, `d` known | `obligation_Jawhar2025Linear_line_two_sr_away_distance_0` | **PROVED** (O-bound met by the lagging-sender strategy, ratio `≤ 1 + 8M²`, not Algorithm 5) |
| the strategy is admissible (unit speed, causal, sender `{1}`) | `sdStrat_admissible` | **PROVED** |
| it captures every target within `1 + 8M²` | `sdCaptures`, `sdRatio_le` | **PROVED** |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RowsLineTwoSrAwayDistance

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Learns dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## Unit-speed pieces -/

/-- Gluing two unit-speed pieces at the time `a` (restates `Proofs.lip_glue`). -/
lemma sdGlue {f g : ℝ → ℝ} {b a : ℝ}
    (hf : ∀ s t, b ≤ s → s ≤ t → t ≤ a → |f t - f s| ≤ t - s)
    (hg : ∀ s t, a ≤ s → s ≤ t → |g t - g s| ≤ t - s) (hfg : f a = g a) :
    ∀ s t, b ≤ s → s ≤ t →
      |(if t ≤ a then f t else g t) - (if s ≤ a then f s else g s)| ≤ t - s := by
  intro s t hs hst
  by_cases hta : t ≤ a
  · have hsa : s ≤ a := le_trans hst hta
    rw [ite_eq_left hta, ite_eq_left hsa]
    exact hf s t hs hst hta
  · have hta' : a < t := not_le.1 hta
    by_cases hsa : s ≤ a
    · rw [ite_eq_right hta, ite_eq_left hsa]
      have h1 := hf s a hs hsa le_rfl
      have h2 := hg a t le_rfl hta'.le
      rw [← hfg] at h2
      calc |g t - f s| = |(g t - f a) + (f a - f s)| := by
            rw [show (g t - f a) + (f a - f s) = g t - f s by ring]
        _ ≤ |g t - f a| + |f a - f s| := abs_add_le _ _
        _ ≤ (t - a) + (a - s) := add_le_add h2 h1
        _ = t - s := by ring
    · rw [ite_eq_right hta, ite_eq_right hsa]
      exact hg s t (not_le.1 hsa).le hst

/-- A piece of velocity `v`, `|v| ≤ 1`, moves at unit speed (restates `Proofs.lip_lin`). -/
lemma sdLin {f : ℝ → ℝ} (v : ℝ) (hv : |v| ≤ 1) (hf : ∀ s t, f t - f s = v * (t - s))
    (s t : ℝ) (hst : s ≤ t) : |f t - f s| ≤ t - s := by
  rw [hf, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
  exact mul_le_of_le_one_left (sub_nonneg.2 hst) hv

/-! ## The lag of the sender -/

/-- The sender's distance from the origin before any meeting: `max 0 (t - √(d t))`. -/
noncomputable def sdLag (d t : ℝ) : ℝ := max 0 (t - Real.sqrt (d * t))

/-- The sender lag `sdLag d t` is never negative, for any `d` and `t`: it is `max 0 (t - Real.sqrt (d * t))`, so the `0` branch bounds it below. -/
lemma sdLag_nonneg (d t : ℝ) : 0 ≤ sdLag d t := le_max_left _ _

/-- At time `0` the sender has no lag, for any `d`: `sdLag d 0 = 0`, since `Real.sqrt (d * 0) = 0`. -/
lemma sdLag_zero (d : ℝ) : sdLag d 0 = 0 := by simp [sdLag]

/-- The lag walk moves at unit speed. -/
lemma sdLag_lip {d s t : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) :
    |sdLag d t - sdLag d s| ≤ t - s := by
  have ht : 0 ≤ t := hs.trans hst
  have hsq : Real.sqrt (d * s) ≤ Real.sqrt (d * t) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst hd)
  have hls : s - Real.sqrt (d * s) ≤ sdLag d s := le_max_right _ _
  have hlt : t - Real.sqrt (d * t) ≤ sdLag d t := le_max_right _ _
  have hs0 := sdLag_nonneg d s
  have ht0 := sdLag_nonneg d t
  have up : sdLag d t ≤ sdLag d s + (t - s) := by
    show max 0 (t - Real.sqrt (d * t)) ≤ sdLag d s + (t - s)
    exact max_le (by linarith) (by linarith)
  have down : sdLag d s ≤ sdLag d t + (t - s) := by
    show max 0 (s - Real.sqrt (d * s)) ≤ sdLag d t + (t - s)
    refine max_le (by linarith) ?_
    rcases le_or_gt (s - Real.sqrt (d * s)) 0 with h | h
    · linarith
    · have e1 : Real.sqrt (d * s) = Real.sqrt d * Real.sqrt s := Real.sqrt_mul hd s
      have e2 : Real.sqrt (d * t) = Real.sqrt d * Real.sqrt t := Real.sqrt_mul hd t
      have es : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
      have et : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
      have ha := Real.sqrt_nonneg s
      have hb := Real.sqrt_nonneg t
      have hc := Real.sqrt_nonneg d
      have hab : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
      rw [e1] at h
      have hca : Real.sqrt d ≤ Real.sqrt s := by
        by_contra hn
        have hn' : Real.sqrt s < Real.sqrt d := not_le.1 hn
        nlinarith [mul_le_mul_of_nonneg_left hn'.le ha]
      have key : s - Real.sqrt d * Real.sqrt s ≤ t - Real.sqrt d * Real.sqrt t + (t - s) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hab)
          (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt t + 2 * Real.sqrt s - Real.sqrt d)]
      rw [e1]
      rw [e2] at hlt
      linarith
  rw [abs_le]
  constructor <;> linarith

/-! ## The times of the strategy -/

/-- `M = 1/(1-u)`. -/
noncomputable def sdM (w : MTInstance) : ℝ := 1 / (1 - w.u)

/-- The receiver meets a target on `+x` at `d M`. -/
noncomputable def sdTR (w : MTInstance) : ℝ := w.d * sdM w

/-- The receiver, back from the target, reaches the sender at `4 d M²`. -/
noncomputable def sdTF (w : MTInstance) : ℝ := 4 * w.d * sdM w ^ 2

/-- `√(5 - 4u)`. -/
noncomputable def sdQ (w : MTInstance) : ℝ := Real.sqrt (5 - 4 * w.u)

/-- `s = (1 + √(5-4u)) M / 2`, the root of `(1-u)s² - s - 1 = 0`. -/
noncomputable def sdS (w : MTInstance) : ℝ := (1 + sdQ w) * sdM w / 2

/-- The sender meets a target on `-x` at `d s²`. -/
noncomputable def sdTS (w : MTInstance) : ℝ := w.d * sdS w ^ 2

/-- The capture time. -/
noncomputable def sdTCap (w : MTInstance) : ℝ :=
  if w.ray = 0 then (w.d - 2 * sdTR w + 2 * sdTF w) * sdM w else (2 * sdTS w + w.d) * sdM w

/-! ## The plans -/

/-- The receiver's position. -/
noncomputable def sdPlanR (w : MTInstance) (t : ℝ) : ℝ :=
  if w.ray = 0 then
    (if t ≤ sdTR w then t else
      if t ≤ sdTF w then 2 * sdTR w - t else 2 * sdTR w - sdTF w + (t - sdTF w))
  else (if t ≤ sdTS w then t else 2 * sdTS w - t)

/-- The sender's position. -/
noncomputable def sdPlanS (w : MTInstance) (t : ℝ) : ℝ :=
  if w.ray = 0 then
    (if t ≤ sdTF w then -sdLag w.d t else 2 * sdTR w - sdTF w + (t - sdTF w))
  else (if t ≤ sdTS w then -sdLag w.d t else -(w.d + w.u * t))

/-- The positions of the two robots: robot `0` the receiver, robot `1` the sender. -/
noncomputable def sdPlan (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  if (i : ℕ) = 0 then sdPlanR w t else sdPlanS w t

/-- The common walk before any meeting: it depends on `d` only. -/
noncomputable def sdBase (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  if (i : ℕ) = 0 then t else -sdLag w.d t

/-- The strategy: the sender is robot `1`; the claimed ratio is the capture time over the
optimal time. -/
noncomputable def sdStrat : MTStrategy where
  k := 2
  senders := {1}
  γ w i t := !₂[sdPlan w i t, 0]
  T w := sdTCap w / optTime w

/-- Every index `i : Fin 2` is one of the two robots: robot `0` or robot `1`. -/
lemma sd_fin2 (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- Robot `0` is the receiver: for any instance `w` and time `t`, its plan `sdPlan w 0 t` is the receiver plan `sdPlanR w t`. -/
lemma sdPlan_zero (w : MTInstance) (t : ℝ) : sdPlan w 0 t = sdPlanR w t := ite_eq_left rfl

/-- Robot `1` is the sender: for any instance `w` and time `t`, its plan `sdPlan w 1 t` is the sender plan `sdPlanS w t`. -/
lemma sdPlan_one (w : MTInstance) (t : ℝ) : sdPlan w 1 t = sdPlanS w t := ite_eq_right (by decide)

/-- In the common walk before any meeting, robot `0` (the receiver) moves along `+x` at unit speed: `sdBase w 0 t = t` for any instance `w` and time `t`. -/
lemma sdBase_zero (w : MTInstance) (t : ℝ) : sdBase w 0 t = t := ite_eq_left rfl

/-- In the common walk before any meeting, robot `1` (the sender) moves along `-x` with the lag `sdLag w.d t`: `sdBase w 1 t = -sdLag w.d t` for any instance `w` and time `t`. -/
lemma sdBase_one (w : MTInstance) (t : ℝ) : sdBase w 1 t = -sdLag w.d t := ite_eq_right (by decide)

/-! ## The pieces of the plans -/

section pieces

variable {w : MTInstance} {t : ℝ}

/-- For a target on `+x` (`hr0 : w.ray = 0`), before the receiver meets it at `sdTR w` (`h : t ≤ sdTR w`), the receiver walks along `+x` at unit speed: `sdPlanR w t = t`. -/
lemma sdPlanR_r0_le (hr0 : w.ray = 0) (h : t ≤ sdTR w) : sdPlanR w t = t := by
  unfold sdPlanR; rw [ite_eq_left hr0, ite_eq_left h]

/-- For a target on `+x` (`hr0 : w.ray = 0`), after the meeting at `sdTR w` (`h1 : sdTR w < t`) and up to reaching the sender at `sdTF w` (`h2 : t ≤ sdTF w`), the receiver turns back along `-x`: `sdPlanR w t = 2 * sdTR w - t`. -/
lemma sdPlanR_r0_mid (hr0 : w.ray = 0) (h1 : sdTR w < t) (h2 : t ≤ sdTF w) :
    sdPlanR w t = 2 * sdTR w - t := by
  unfold sdPlanR; rw [ite_eq_left hr0, ite_eq_right (not_le.2 h1), ite_eq_left h2]

/-- For a target on `+x` (`hr0 : w.ray = 0`), after reaching the sender at `sdTF w` (`h1 : sdTR w < t`, `h2 : sdTF w < t`), the receiver (with the sender) runs along `+x` at unit speed from the meeting point `2 * sdTR w - sdTF w`: `sdPlanR w t = 2 * sdTR w - sdTF w + (t - sdTF w)`. -/
lemma sdPlanR_r0_gt (hr0 : w.ray = 0) (h1 : sdTR w < t) (h2 : sdTF w < t) :
    sdPlanR w t = 2 * sdTR w - sdTF w + (t - sdTF w) := by
  unfold sdPlanR; rw [ite_eq_left hr0, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]

/-- For a target not on `+x` (`hr0 : ¬ w.ray = 0`, hence on `-x`), before the sender meets it at `sdTS w` (`h : t ≤ sdTS w`), the receiver still walks along `+x` at unit speed: `sdPlanR w t = t`. -/
lemma sdPlanR_r1_le (hr0 : ¬ w.ray = 0) (h : t ≤ sdTS w) : sdPlanR w t = t := by
  unfold sdPlanR; rw [ite_eq_right hr0, ite_eq_left h]

/-- For a target not on `+x` (`hr0 : ¬ w.ray = 0`), after the sender meets it at `sdTS w` (`h : sdTS w < t`) and tells the receiver, the receiver turns back along `-x`: `sdPlanR w t = 2 * sdTS w - t`. -/
lemma sdPlanR_r1_gt (hr0 : ¬ w.ray = 0) (h : sdTS w < t) : sdPlanR w t = 2 * sdTS w - t := by
  unfold sdPlanR; rw [ite_eq_right hr0, ite_eq_right (not_le.2 h)]

/-- For a target on `+x` (`hr0 : w.ray = 0`), up to the receiver reaching the sender at `sdTF w` (`h : t ≤ sdTF w`), the sender still follows the lag walk along `-x`: `sdPlanS w t = -sdLag w.d t`. -/
lemma sdPlanS_r0_le (hr0 : w.ray = 0) (h : t ≤ sdTF w) : sdPlanS w t = -sdLag w.d t := by
  unfold sdPlanS; rw [ite_eq_left hr0, ite_eq_left h]

/-- For a target on `+x` (`hr0 : w.ray = 0`), after the receiver reaches the sender at `sdTF w` (`h : sdTF w < t`), the sender runs along `+x` at unit speed from the meeting point `2 * sdTR w - sdTF w`: `sdPlanS w t = 2 * sdTR w - sdTF w + (t - sdTF w)`. -/
lemma sdPlanS_r0_gt (hr0 : w.ray = 0) (h : sdTF w < t) :
    sdPlanS w t = 2 * sdTR w - sdTF w + (t - sdTF w) := by
  unfold sdPlanS; rw [ite_eq_left hr0, ite_eq_right (not_le.2 h)]

/-- For a target not on `+x` (`hr0 : ¬ w.ray = 0`, hence on `-x`), before the sender meets it at `sdTS w` (`h : t ≤ sdTS w`), the sender follows the lag walk along `-x`: `sdPlanS w t = -sdLag w.d t`. -/
lemma sdPlanS_r1_le (hr0 : ¬ w.ray = 0) (h : t ≤ sdTS w) : sdPlanS w t = -sdLag w.d t := by
  unfold sdPlanS; rw [ite_eq_right hr0, ite_eq_left h]

/-- For a target not on `+x` (`hr0 : ¬ w.ray = 0`, hence on `-x`), after the sender meets it at `sdTS w` (`h : sdTS w < t`), the sender follows the target along `-x` at speed `w.u` from distance `w.d`: `sdPlanS w t = -(w.d + w.u * t)`. -/
lemma sdPlanS_r1_gt (hr0 : ¬ w.ray = 0) (h : sdTS w < t) :
    sdPlanS w t = -(w.d + w.u * t) := by
  unfold sdPlanS; rw [ite_eq_right hr0, ite_eq_right (not_le.2 h)]

/-- For a target on `+x` (`hr0 : w.ray = 0`), the target's side is `1`: `side w = 1`. -/
lemma sdSide_r0 (hr0 : w.ray = 0) : side w = 1 := by simp [side, hr0]

/-- For a target not on `+x` (`hr0 : ¬ w.ray = 0`, hence on `-x`), the target's side is `-1`: `side w = -1`. -/
lemma sdSide_r1 (hr0 : ¬ w.ray = 0) : side w = -1 := by simp [side, hr0]

end pieces

/-! ## The facts of a well-formed instance -/

section facts

variable {w : MTInstance} (hw : WellFormed axes_line_two_sr_away_distance w)
include hw

/-- The facts `WellFormed axes_line_two_sr_away_distance w` (`hw`) unpacks to: two robots (`w.k = 2`), two rays (`w.m = 2`) with `w.ray < 2`, a target moving away (`w.toward = false`), initial distance at least `1` (`1 ≤ w.d`), and speed in `[0, 1)` (`0 ≤ w.u ∧ w.u < 1`). -/
lemma sd_wf : w.k = 2 ∧ w.m = 2 ∧ w.ray < 2 ∧ w.toward = false ∧ 1 ≤ w.d ∧ 0 ≤ w.u ∧
    w.u < 1 := by
  obtain ⟨hk, hdom, hdir, hd, hu, hu1⟩ := hw
  have hk' : w.k = 2 := hk
  have hdom' : w.m = 2 ∧ w.ray < 2 := hdom
  have hdir' : w.toward = false := hdir
  exact ⟨hk', hdom'.1, hdom'.2, hdir', hd, hu, hu1 hdir'⟩

/-- For a well-formed instance (`hw`), the scaled parameters satisfy: `(1 - w.u) * sdM w = 1` where `sdM w = 1 / (1 - w.u)`, so `1 ≤ sdM w`; and for `sdQ w = Real.sqrt (5 - 4 * w.u)`, the bounds `1 ≤ sdQ w ≤ 3` and `sdQ w ^ 2 = 5 - 4 * w.u`. -/
lemma sd_facts : (1 - w.u) * sdM w = 1 ∧ 1 ≤ sdM w ∧ 1 ≤ sdQ w ∧ sdQ w ≤ 3 ∧
    sdQ w ^ 2 = 5 - 4 * w.u := by
  obtain ⟨-, -, -, -, -, hu, hu1⟩ := sd_wf hw
  have hv : 0 < 1 - w.u := by linarith
  have hq2 : sdQ w ^ 2 = 5 - 4 * w.u := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ sdQ w := Real.sqrt_nonneg _
  refine ⟨by unfold sdM; field_simp, by unfold sdM; rw [le_div_iff₀ hv]; linarith,
    by nlinarith, by nlinarith, hq2⟩

/-- For a well-formed instance (`hw`), the meeting time `sdTR w = w.d * sdM w` of the receiver with a target on `+x` is nonnegative, since `1 ≤ w.d` and `1 ≤ sdM w`. -/
lemma sdTR_nonneg : 0 ≤ sdTR w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  obtain ⟨-, hM1, -⟩ := sd_facts hw
  unfold sdTR
  exact mul_nonneg (by linarith) (by linarith)

/-- For a well-formed instance (`hw`), the meeting time `sdTS w = w.d * sdS w ^ 2` of the sender with a target on `-x` is nonnegative, since `1 ≤ w.d` and `sdS w ^ 2` is a square. -/
lemma sdTS_nonneg : 0 ≤ sdTS w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  unfold sdTS
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- For a well-formed instance (`hw`), the receiver's meeting time `sdTR w = w.d * sdM w` is strictly before the time `sdTF w = 4 * w.d * sdM w ^ 2` at which it reaches the sender, since `1 ≤ w.d` and `1 ≤ sdM w`. -/
lemma sdTR_lt_TF : sdTR w < sdTF w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  obtain ⟨-, hM1, -⟩ := sd_facts hw
  unfold sdTR sdTF
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < w.d) (by linarith : (0 : ℝ) < sdM w))
    (by linarith : (0 : ℝ) < 4 * sdM w - 1)]

/-- At `4 d M²` the sender has fallen back to `2 d M - 4 d M²`, where the receiver is. -/
lemma sdLag_TF : sdLag w.d (sdTF w) = sdTF w - 2 * sdTR w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  obtain ⟨-, hM1, -⟩ := sd_facts hw
  have hd0 : (0 : ℝ) ≤ w.d := by linarith
  have hM0 : (0 : ℝ) ≤ sdM w := by linarith
  have e : w.d * sdTF w = (2 * w.d * sdM w) ^ 2 := by unfold sdTF; ring
  have hpos : 0 ≤ 2 * w.d * sdM w := mul_nonneg (mul_nonneg (by norm_num) hd0) hM0
  have hnn : 0 ≤ sdTF w - 2 * w.d * sdM w := by
    unfold sdTF
    nlinarith [mul_nonneg hd0 hM0, mul_nonneg (mul_nonneg hd0 hM0) (by linarith : (0 : ℝ) ≤ sdM w - 1)]
  unfold sdLag
  rw [e, Real.sqrt_sq hpos, max_eq_right hnn]
  unfold sdTR
  ring

/-- At `d s²` the sender stands on a target on `-x`. -/
lemma sdLag_TS : sdLag w.d (sdTS w) = w.d + w.u * sdTS w := by
  obtain ⟨-, -, -, -, hd, hu, hu1⟩ := sd_wf hw
  obtain ⟨hM, hM1, hq1, hq3, hq2⟩ := sd_facts hw
  have hs1 : 1 ≤ sdS w := by unfold sdS; nlinarith
  have e : w.d * sdTS w = (w.d * sdS w) ^ 2 := by unfold sdTS; ring
  have hpos : 0 ≤ w.d * sdS w := mul_nonneg (by linarith) (by linarith)
  have key : sdTS w - w.d * sdS w = w.d + w.u * sdTS w := by
    unfold sdTS sdS
    linear_combination (w.d * (sdM w * (1 + sdQ w) ^ 2 / 4 + 1)) * hM + (w.d * sdM w / 4) * hq2
  have hnn : 0 ≤ sdTS w - w.d * sdS w := by
    unfold sdTS
    nlinarith [mul_nonneg hpos (by linarith : (0 : ℝ) ≤ sdS w - 1)]
  unfold sdLag
  rw [e, Real.sqrt_sq hpos, max_eq_right hnn, key]

/-- For a well-formed instance (`hw`) and a target on `+x` (`hr0 : w.ray = 0`), the capture time `sdTCap w` is strictly after `sdTF w`, the time the receiver reaches the sender. -/
lemma sdTCap_r0 (hr0 : w.ray = 0) : sdTF w < sdTCap w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  obtain ⟨-, hM1, -⟩ := sd_facts hw
  unfold sdTCap sdTF sdTR
  rw [ite_eq_left hr0]
  have hdM : 0 < w.d * sdM w := mul_pos (by linarith) (by linarith)
  have hq : 0 < (2 * sdM w - 1) * (4 * sdM w - 1) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos hdM hq]

lemma sdTCap_r1 (hr0 : ¬ w.ray = 0) : sdTS w < sdTCap w := by
  obtain ⟨-, -, -, -, hd, -, -⟩ := sd_wf hw
  obtain ⟨-, hM1, -⟩ := sd_facts hw
  have hS := sdTS_nonneg hw
  unfold sdTCap
  rw [ite_eq_right hr0]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * sdTS w + w.d)
    (by linarith : (0 : ℝ) ≤ sdM w - 1)]

lemma sdTCap_nonneg : 0 ≤ sdTCap w := by
  by_cases hr0 : w.ray = 0
  · exact ((sdTR_nonneg hw).trans (sdTR_lt_TF hw).le).trans (sdTCap_r0 hw hr0).le
  · exact (sdTS_nonneg hw).trans (sdTCap_r1 hw hr0).le

end facts

/-! ## Unit speed and the start -/

section speed

variable {w : MTInstance} (hw : WellFormed axes_line_two_sr_away_distance w)
include hw

lemma sdPlanR_lip : ∀ s t, 0 ≤ s → s ≤ t → |sdPlanR w t - sdPlanR w s| ≤ t - s := by
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  have hneg : |(-1 : ℝ)| ≤ 1 := by norm_num
  by_cases hr0 : w.ray = 0
  · have hRF : sdTR w ≤ sdTF w := (sdTR_lt_TF hw).le
    have inner := sdGlue (b := sdTR w) (a := sdTF w) (f := fun t => 2 * sdTR w - t)
      (g := fun t => 2 * sdTR w - sdTF w + (t - sdTF w))
      (fun s t _ hst _ => sdLin (f := fun t => 2 * sdTR w - t) (-1) hneg
        (fun s t => by ring) s t hst)
      (fun s t _ hst => sdLin (f := fun t => 2 * sdTR w - sdTF w + (t - sdTF w)) 1 hone
        (fun s t => by ring) s t hst)
      (by ring)
    have outer := sdGlue (b := 0) (a := sdTR w) (f := fun t => t)
      (g := fun t => if t ≤ sdTF w then 2 * sdTR w - t else 2 * sdTR w - sdTF w + (t - sdTF w))
      (fun s t _ hst _ => sdLin (f := fun t => t) 1 hone (fun s t => by ring) s t hst) inner
      (by
        show sdTR w = (if sdTR w ≤ sdTF w then 2 * sdTR w - sdTR w
          else 2 * sdTR w - sdTF w + (sdTR w - sdTF w))
        rw [ite_eq_left hRF]; ring)
    intro s t hs hst
    simp only [sdPlanR, ite_eq_left hr0]
    exact outer s t hs hst
  · have outer := sdGlue (b := 0) (a := sdTS w) (f := fun t => t) (g := fun t => 2 * sdTS w - t)
      (fun s t _ hst _ => sdLin (f := fun t => t) 1 hone (fun s t => by ring) s t hst)
      (fun s t _ hst => sdLin (f := fun t => 2 * sdTS w - t) (-1) hneg
        (fun s t => by ring) s t hst)
      (by ring)
    intro s t hs hst
    simp only [sdPlanR, ite_eq_right hr0]
    exact outer s t hs hst

lemma sdPlanS_lip : ∀ s t, 0 ≤ s → s ≤ t → |sdPlanS w t - sdPlanS w s| ≤ t - s := by
  obtain ⟨-, -, -, -, hd, hu, hu1⟩ := sd_wf hw
  have hd0 : (0 : ℝ) ≤ w.d := by linarith
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  have hlag : ∀ s t, (0 : ℝ) ≤ s → s ≤ t → |-sdLag w.d t - -sdLag w.d s| ≤ t - s := by
    intro s t hs hst
    rw [neg_sub_neg, abs_sub_comm]
    exact sdLag_lip hd0 hs hst
  by_cases hr0 : w.ray = 0
  · have outer := sdGlue (b := 0) (a := sdTF w) (f := fun t => -sdLag w.d t)
      (g := fun t => 2 * sdTR w - sdTF w + (t - sdTF w))
      (fun s t hs hst _ => hlag s t hs hst)
      (fun s t _ hst => sdLin (f := fun t => 2 * sdTR w - sdTF w + (t - sdTF w)) 1 hone
        (fun s t => by ring) s t hst)
      (by
        show -sdLag w.d (sdTF w) = 2 * sdTR w - sdTF w + (sdTF w - sdTF w)
        rw [sdLag_TF hw]; ring)
    intro s t hs hst
    simp only [sdPlanS, ite_eq_left hr0]
    exact outer s t hs hst
  · have hvu : |-w.u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu]; linarith
    have outer := sdGlue (b := 0) (a := sdTS w) (f := fun t => -sdLag w.d t)
      (g := fun t => -(w.d + w.u * t))
      (fun s t hs hst _ => hlag s t hs hst)
      (fun s t _ hst => sdLin (f := fun t => -(w.d + w.u * t)) (-w.u) hvu
        (fun s t => by ring) s t hst)
      (by
        show -sdLag w.d (sdTS w) = -(w.d + w.u * sdTS w)
        rw [sdLag_TS hw])
    intro s t hs hst
    simp only [sdPlanS, ite_eq_right hr0]
    exact outer s t hs hst

lemma sdPlan_lip (i : Fin 2) :
    ∀ s t, 0 ≤ s → s ≤ t → |sdPlan w i t - sdPlan w i s| ≤ t - s := by
  rcases sd_fin2 i with rfl | rfl
  · intro s t hs hst
    rw [sdPlan_zero, sdPlan_zero]
    exact sdPlanR_lip hw s t hs hst
  · intro s t hs hst
    rw [sdPlan_one, sdPlan_one]
    exact sdPlanS_lip hw s t hs hst

lemma sdPlan_start (i : Fin 2) : sdPlan w i 0 = 0 := by
  have hR0 := sdTR_nonneg hw
  have hS0 := sdTS_nonneg hw
  have hF0 : 0 ≤ sdTF w := hR0.trans (sdTR_lt_TF hw).le
  rcases sd_fin2 i with rfl | rfl
  · rw [sdPlan_zero]
    by_cases hr0 : w.ray = 0
    · exact sdPlanR_r0_le hr0 hR0
    · exact sdPlanR_r1_le hr0 hS0
  · rw [sdPlan_one]
    by_cases hr0 : w.ray = 0
    · rw [sdPlanS_r0_le hr0 hF0, sdLag_zero, neg_zero]
    · rw [sdPlanS_r1_le hr0 hS0, sdLag_zero, neg_zero]

end speed

/-! ## Meetings and causality -/

lemma sdLearns_self (w : MTInstance) (i : Fin 2) (v s : ℝ) :
    Learns .sr sdStrat.senders (sdStrat.γ w) i i v s :=
  Or.inl (Or.inl rfl)

lemma sdLearns_sender (w : MTInstance) (v s : ℝ) (h : v ≤ s) :
    Learns .sr sdStrat.senders (sdStrat.γ w) (1 : Fin 2) (0 : Fin 2) v s :=
  Or.inr ⟨Set.mem_singleton (1 : Fin 2),
    fun h' => (by decide : (0 : Fin 2) ≠ 1) (Set.mem_singleton_iff.1 h'), h⟩

lemma sdLearns_meet (w : MTInstance) (v x s : ℝ) (hvx : v ≤ x) (hxs : x ≤ s)
    (h : sdStrat.γ w (0 : Fin 2) x = sdStrat.γ w (1 : Fin 2) x) :
    Learns .sr sdStrat.senders (sdStrat.γ w) (0 : Fin 2) (1 : Fin 2) v s :=
  Or.inl (Or.inr ⟨x, hvx, hxs, h⟩)

section meet

variable {w : MTInstance} (hw : WellFormed axes_line_two_sr_away_distance w)
include hw

lemma sdMet_of {j : Fin 2} {v : ℝ} (h : sdPlan w j v = side w * (w.d + w.u * v)) :
    Met sdStrat w j v := by
  obtain ⟨-, hm, hr, ht, -⟩ := sd_wf hw
  have htd : targetDist w v = w.d + w.u * v := by simp [targetDist, ht]
  show (!₂[sdPlan w j v, 0] : EuclideanSpace ℝ (Fin 2)) = targetPos w v
  rw [targetPos_line hm hr, htd, h]

lemma sdMet_TR (hr0 : w.ray = 0) : Met sdStrat w (0 : Fin 2) (sdTR w) := by
  obtain ⟨hM, -⟩ := sd_facts hw
  apply sdMet_of hw
  rw [sdPlan_zero, sdPlanR_r0_le hr0 le_rfl, sdSide_r0 hr0]
  unfold sdTR
  linear_combination w.d * hM

lemma sdMet_TS (hr0 : ¬ w.ray = 0) : Met sdStrat w (1 : Fin 2) (sdTS w) := by
  apply sdMet_of hw
  rw [sdPlan_one, sdPlanS_r1_le hr0 le_rfl, sdLag_TS hw, sdSide_r1 hr0]
  ring

/-- Every robot follows the common walk, or has learned of a meeting. -/
lemma sdPlan_or (i : Fin 2) (s : ℝ) :
    sdPlan w i s = sdBase w i s ∨ ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
      Learns .sr sdStrat.senders (sdStrat.γ w) j i v s ∧ Met sdStrat w j v := by
  have hRF := sdTR_lt_TF hw
  have hR0 := sdTR_nonneg hw
  have hS0 := sdTS_nonneg hw
  rcases sd_fin2 i with rfl | rfl
  · rw [sdPlan_zero, sdBase_zero]
    by_cases hr0 : w.ray = 0
    · by_cases hs : s ≤ sdTR w
      · exact Or.inl (sdPlanR_r0_le hr0 hs)
      · exact Or.inr ⟨0, sdTR w, hR0, (not_le.1 hs).le, sdLearns_self w 0 _ _,
          sdMet_TR hw hr0⟩
    · by_cases hs : s ≤ sdTS w
      · exact Or.inl (sdPlanR_r1_le hr0 hs)
      · exact Or.inr ⟨1, sdTS w, hS0, (not_le.1 hs).le,
          sdLearns_sender w _ _ (not_le.1 hs).le, sdMet_TS hw hr0⟩
  · rw [sdPlan_one, sdBase_one]
    by_cases hr0 : w.ray = 0
    · by_cases hs : s ≤ sdTF w
      · exact Or.inl (sdPlanS_r0_le hr0 hs)
      · have hs' := not_le.1 hs
        refine Or.inr ⟨0, sdTR w, hR0, (hRF.trans hs').le,
          sdLearns_meet w (sdTR w) (sdTF w) s hRF.le hs'.le ?_, sdMet_TR hw hr0⟩
        show (!₂[sdPlan w 0 (sdTF w), 0] : EuclideanSpace ℝ (Fin 2)) =
          !₂[sdPlan w 1 (sdTF w), 0]
        rw [sdPlan_zero, sdPlan_one, sdPlanR_r0_mid hr0 hRF le_rfl, sdPlanS_r0_le hr0 le_rfl,
          sdLag_TF hw, show -(sdTF w - 2 * sdTR w) = 2 * sdTR w - sdTF w by ring]
    · by_cases hs : s ≤ sdTS w
      · exact Or.inl (sdPlanS_r1_le hr0 hs)
      · exact Or.inr ⟨1, sdTS w, hS0, (not_le.1 hs).le, sdLearns_self w 1 _ _,
          sdMet_TS hw hr0⟩

end meet

/-- **The strategy is admissible**: both robots start at the origin, move at unit speed, stay
on the line, and leave the common walk only after a meeting they know of. -/
theorem sdStrat_admissible : Admissible axes_line_two_sr_away_distance sdStrat := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro w hw i
    show (!₂[sdPlan w i 0, 0] : EuclideanSpace ℝ (Fin 2)) = 0
    rw [sdPlan_start hw i, linePoint_zero]
  · intro w hw i s t hs hst
    show dist (!₂[sdPlan w i s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[sdPlan w i t, 0] ≤ 1 * (t - s)
    rw [dist_line, abs_sub_comm, one_mul]
    exact sdPlan_lip hw i s t hs hst
  · intro w hw i t _
    rw [(sd_wf hw).2.1]
    exact linePoint_mem_starPlane _
  · intro w w' hw hw' hsame i s _ hne
    have hdd : w.d = w'.d := hsame.2.2.1 rfl
    rcases sdPlan_or hw i s with h1 | ⟨j, v, hv0, hvs, hl, hmet⟩
    · rcases sdPlan_or hw' i s with h2 | ⟨j, v, hv0, hvs, hl, hmet⟩
      · exfalso
        apply hne
        show (!₂[sdPlan w i s, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[sdPlan w' i s, 0]
        rw [h1, h2]
        unfold sdBase
        rw [hdd]
      · exact ⟨j, v, hv0, hvs, Or.inr ⟨hl, hmet⟩⟩
    · exact ⟨j, v, hv0, hvs, Or.inl ⟨hl, hmet⟩⟩

/-! ## Capture and ratio -/

section capture

variable {w : MTInstance} (hw : WellFormed axes_line_two_sr_away_distance w)
include hw

lemma sdPlan_TCap (i : Fin 2) : sdPlan w i (sdTCap w) = side w * (w.d + w.u * sdTCap w) := by
  obtain ⟨hM, -⟩ := sd_facts hw
  have hRF := sdTR_lt_TF hw
  by_cases hr0 : w.ray = 0
  · have hF := sdTCap_r0 hw hr0
    have hT : sdTCap w = (w.d - 2 * sdTR w + 2 * sdTF w) * sdM w := by
      unfold sdTCap; rw [ite_eq_left hr0]
    have key : 2 * sdTR w - sdTF w + (sdTCap w - sdTF w) = 1 * (w.d + w.u * sdTCap w) := by
      rw [hT]; linear_combination (w.d - 2 * sdTR w + 2 * sdTF w) * hM
    rcases sd_fin2 i with rfl | rfl
    · rw [sdPlan_zero, sdPlanR_r0_gt hr0 (hRF.trans hF) hF, sdSide_r0 hr0, key]
    · rw [sdPlan_one, sdPlanS_r0_gt hr0 hF, sdSide_r0 hr0, key]
  · have hS := sdTCap_r1 hw hr0
    have hT : sdTCap w = (2 * sdTS w + w.d) * sdM w := by
      unfold sdTCap; rw [ite_eq_right hr0]
    rcases sd_fin2 i with rfl | rfl
    · rw [sdPlan_zero, sdPlanR_r1_gt hr0 hS, sdSide_r1 hr0, hT]
      linear_combination (-(2 * sdTS w + w.d)) * hM
    · rw [sdPlan_one, sdPlanS_r1_gt hr0 hS, sdSide_r1 hr0]
      ring

/-- **Capture**: both robots stand on the target at `sdTCap`. -/
lemma sdCaptures : CapturesWithin sdStrat w := by
  have hopt := optTime_pos hw
  refine ⟨sdTCap w, sdTCap_nonneg hw, ?_, fun i => sdMet_of hw (sdPlan_TCap hw i)⟩
  show sdTCap w ≤ sdTCap w / optTime w * optTime w
  rw [div_mul_cancel₀ _ hopt.ne']

/-- **The ratio is at most `1 + 8 M²`.** -/
lemma sdRatio_le : sdTCap w / optTime w ≤ 1 + 8 * sdM w ^ 2 := by
  obtain ⟨-, -, -, ht, hd, hu, hu1⟩ := sd_wf hw
  obtain ⟨hM, hM1, hq1, hq3, -⟩ := sd_facts hw
  have hd0 : (0 : ℝ) ≤ w.d := by linarith
  have hM0 : (0 : ℝ) ≤ sdM w := by linarith
  have hopt : optTime w = w.d * sdM w := by
    rw [optTime, ite_eq_right (by simp [ht])]; unfold sdM; ring
  have hpos : 0 < w.d * sdM w := mul_pos (by linarith) (by linarith)
  rw [hopt, div_le_iff₀ hpos]
  by_cases hr0 : w.ray = 0
  · unfold sdTCap sdTR sdTF
    rw [ite_eq_left hr0]
    nlinarith [mul_nonneg hd0 (sq_nonneg (sdM w)), mul_nonneg hd0 hM0]
  · have h0 : 0 ≤ sdS w := by unfold sdS; nlinarith
    have h1 : sdS w ≤ 2 * sdM w := by unfold sdS; nlinarith
    have hs2 : sdS w ^ 2 ≤ 4 * sdM w ^ 2 := by nlinarith [mul_le_mul h1 h1 h0 (by linarith)]
    unfold sdTCap sdTS
    rw [ite_eq_right hr0]
    nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg hd0 hM0)]

end capture

/-- `8 M² ≤ 72 · max 1 (M^(10/3) log M)` for `M ≥ 1`. -/
lemma sd_sq_le (M : ℝ) (hM : 1 ≤ M) :
    8 * M ^ 2 ≤ 72 * max 1 (M ^ ((10 : ℝ) / (3 : ℝ)) * Real.log M) := by
  have hmax := le_max_right 1 (M ^ ((10 : ℝ) / (3 : ℝ)) * Real.log M)
  have hone := le_max_left 1 (M ^ ((10 : ℝ) / (3 : ℝ)) * Real.log M)
  by_cases h : M ≤ 3
  · have : M ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · have h3 : 3 < M := not_le.1 h
    have hl : 1 ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h2 : M ^ (2 : ℕ) ≤ M ^ ((10 : ℝ) / (3 : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    have hpos : 0 ≤ M ^ ((10 : ℝ) / (3 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have : M ^ ((10 : ℝ) / (3 : ℝ)) ≤ M ^ ((10 : ℝ) / (3 : ℝ)) * Real.log M := by nlinarith
    nlinarith

/-- **[Jawhar2025Linear] Theorem 6, as an O-bound**: a sender and a receiver that know `d`
capture a target moving away within `1 + 72 · max 1 (M^(10/3) log M)`, `M = 1/(1-u)` (indeed
`1 + 8M²`, by the lagging-sender strategy, not the source's Algorithm 5). -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_away_distance_0
      model_line_two_sr_away_distance model_line_two_sr_away_distance_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_away_distance_0
    RClaimAt
  refine ⟨72, ⟨sdStrat, sdStrat_admissible⟩, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes_line_two_sr_away_distance 2 rfl rfl
    exact ⟨⟨w, hw⟩, hwk, trivial⟩
  · rintro ⟨w, hw⟩ _ _
    refine ⟨sdCaptures hw, ?_⟩
    show sdTCap w / optTime w ≤ 1 + 72 * max 1 ((1 / (1 - w.u)) ^ ((10 : ℝ) / (3 : ℝ)) *
      Real.log (1 / (1 - w.u)))
    have h1 := sdRatio_le hw
    have h2 := sd_sq_le (sdM w) (sd_facts hw).2.1
    unfold sdM at h1 h2
    linarith

end MobilityMatters.Survey.MovingTargetSearch.RowsLineTwoSrAwayDistance
