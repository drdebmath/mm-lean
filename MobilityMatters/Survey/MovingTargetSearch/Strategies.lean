module

public import MobilityMatters.Survey.MovingTargetSearch.Proofs
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardSpeed
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MobilityMatters.Techniques.Excursions.Rays
public import MobilityMatters.Survey.MovingTargetSearch.Shared.SourceInfdistLeg

@[expose] public section

/-!
# Moving-target search: the sources' adaptive strategies, with their exact ratios

The rows of `MobilityMatters/Survey/MovingTargetSearch/Proofs.lean` whose restored survey
ratio (11 Nov 2026, G7) is not met by the simple capture strategies there (kept as
`Rows.<name>_weakened`) need the sources' own strategies.  This file builds them in the
generated model (`Assemble/MovingTarget.lean`) and proves the exact ratios.

The strategies are for robots on the line.  In the coordinate along the target's side the
target is at `d + e t`, with the signed speed `e = u` (away) or `e = -u` (toward), and the
optimal time is `d/(1-e)`.

* **One robot, `u` known, away** [Alpern2003Theory]: the zigzag whose excursion `k` goes out
  to `q^k`, `q = 2(1+u)/(1-u)`, on the side `(-1)^k`; non-adaptive; ratio exactly
  `(3+u)²/(1-u)²` (`away_speed_zigzag_upper`).
* **One robot, `u` known, toward** [Coleman2022Line]: the same zigzag with the signed speed
  `-u` for `u < 1/3` (a target that crosses the origin first is met by the end of the robot's
  excursion on the other side), waiting above: `(3-u)²/(1+u)²` / `1+1/u`
  (`toward_speed_zigzag_upper`).
* **One robot, `d` known, away** [Coleman2022Line, Algorithm 5]: rounds guessing the speed
  `1 - 2^(-2^i)`: `5` for `u ≤ 1/2`, `1 + 16 log₂²(1/(1-u))/(1-u)⁴` above
  (`away_distance_guess_upper`).
* **Two face-to-face robots** [Jawhar2026Linear, Algorithm 5, Theorem 3.3 (away);
  Algorithm 7 (toward)]: both walk apart at the speed `s = (3e+1)/(3+e)`; the robot that meets
  the target turns, runs to the other robot, and both run down the target.  The ratio is
  exactly `(3+e)²/(1-e)²`: `(3+u)²/(1-u)²` away (`away_speed_fetch_upper`), `(3-u)²/(1+u)²`
  toward for `u < 1/3`, where waiting at the origin (ratio `1+1/u`) takes over
  (`toward_speed_fetch_upper`).
* **A sender and a receiver** [Jawhar2025Linear, Algorithms 1 and 3, Theorems 1 and 4]: the
  sender walks at the speed `a = q - (1-e)`, `q = √(e²-2e+2)`, the receiver at unit speed the
  other way.  If the sender meets the target it tells the receiver (at any distance), follows
  the target, and the receiver runs to it; if the receiver meets the target it fetches the
  sender.  The ratio is exactly `(q+1)/(q-1)`: `(√(u²-2u+2)+1)/(√(u²-2u+2)-1)` away
  (`away_speed_sr_upper`), `(√(u²+2u+2)+1)/(√(u²+2u+2)-1)` toward for `u ≤ 1/3`, where waiting
  takes over (`toward_speed_sr_upper`).

* **Mirrored excursions** (the robots do not know `u`; they know `d`, or nothing): both robots
  make the same excursions on the two sides, of lengths growing like `2^(2^k)` (in the unit
  `d`, or `1`); at the end of the first excursion in which the robot on the target's side met
  it, both are back at the origin, where they meet, and both run down the target
  (`excursion_claim`).  The ratio is `O(M⁴)`, `M = 1/(1-u)`, when `d` is known
  (`away_distance_excursion_upper`, within the survey's `O(M⁸ log² M)` for two face-to-face
  robots [Jawhar2026Linear]), and `O(max(d, M)⁴)` when nothing is known
  (`away_none_excursion_upper`, within the survey's `1 + O(N^(16/3) log N (log log N)^(3/2))`
  for a sender and a receiver [Jawhar2025Linear]).  These are not the sources' algorithms;
  the rows are O-bounds, which they meet.

The section *Evidence for the generator* proves that the per-speed lower bound `1 + 1/u`
(nothing known, target toward the origin) is false in the model (`toward_none_lb_false`,
namespace `Refuted`: the legacy statements, `not_legacy_lb_*`); those are not rows.  Since
11 Nov 2026 the generated rows read the speed as chosen by the adversary from the algorithm.

Causality: a robot leaves the common walk (a function of what the robots know) only once it
has met the target, or has learned of it through the communication model
(`lineTwo_admissible`).
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## The target along its side -/

/-- The **signed speed** of the target along its side: `u` away from the origin, `-u`
toward it. -/
noncomputable def sgnSpeed (w : MTInstance) : ℝ := if w.toward then -w.u else w.u

/-- The target's signed distance along its side is affine in time: it starts at `w.d`
and moves with the signed speed `sgnSpeed w`, i.e. `w.u` away from the origin and
`-w.u` toward it. This restates `targetDist` in terms of `sgnSpeed` for every `t`. -/
lemma targetDist_sgn (w : MTInstance) (t : ℝ) : targetDist w t = w.d + sgnSpeed w * t := by
  unfold targetDist sgnSpeed; split <;> ring

/-- The optimal capture time is `w.d / (1 - sgnSpeed w)`: the initial distance `w.d`
divided by the closing speed of a unit-speed robot chasing a target with signed
speed `sgnSpeed w` (`w.u` away, `-w.u` toward, so the denominator is `1 - w.u`
resp. `1 + w.u`). -/
lemma optTime_sgn (w : MTInstance) : optTime w = w.d / (1 - sgnSpeed w) := by
  unfold optTime sgnSpeed
  cases w.toward <;> simp [sub_neg_eq_add]

/-- When the target moves away from the origin (`w.toward = false`), its signed
speed `sgnSpeed w` is the non-negative speed `w.u`. -/
lemma sgnSpeed_away {w : MTInstance} (h : w.toward = false) : sgnSpeed w = w.u := by
  simp [sgnSpeed, h]

/-- When the target moves toward the origin (`w.toward = true`), its signed speed
`sgnSpeed w` is `-w.u`: negative, since the distance along the target's side
decreases at rate `w.u`. -/
lemma sgnSpeed_toward {w : MTInstance} (h : w.toward = true) : sgnSpeed w = -w.u := by
  simp [sgnSpeed, h]

/-! ## Piecewise unit-speed plans -/

/-- **Gluing two unit-speed pieces** at the time `a`. -/
lemma lip_glue {f g : ℝ → ℝ} {b a : ℝ}
    (hf : ∀ s t, b ≤ s → s ≤ t → t ≤ a → |f t - f s| ≤ t - s)
    (hg : ∀ s t, a ≤ s → s ≤ t → |g t - g s| ≤ t - s) (hfg : f a = g a) :
    ∀ s t, b ≤ s → s ≤ t →
      |(if t ≤ a then f t else g t) - (if s ≤ a then f s else g s)| ≤ t - s := by
  intro s t hs hst
  by_cases hta : t ≤ a
  · have hsa : s ≤ a := le_trans hst hta
    rw [ite_eq_left hta, ite_eq_left hsa]
    exact hf s t hs hst hta
  · by_cases hsa : s ≤ a
    · rw [ite_eq_right hta, ite_eq_left hsa]
      push Not at hta
      have h1 := hf s a hs hsa le_rfl
      have h2 := hg a t le_rfl hta.le
      rw [← hfg] at h2
      calc |g t - f s| = |(g t - f a) + (f a - f s)| := by
            rw [show (g t - f a) + (f a - f s) = g t - f s by ring]
        _ ≤ |g t - f a| + |f a - f s| := abs_add_le _ _
        _ ≤ (t - a) + (a - s) := add_le_add h2 h1
        _ = t - s := by ring
    · rw [ite_eq_right hta, ite_eq_right hsa]
      push Not at hsa
      exact hg s t hsa.le hst

/-- A piece of velocity `v`, `|v| ≤ 1`, moves at unit speed. -/
lemma lip_lin {f : ℝ → ℝ} (v : ℝ) (hv : |v| ≤ 1) (hf : ∀ s t, f t - f s = v * (t - s))
    (s t : ℝ) (hst : s ≤ t) : |f t - f s| ≤ t - s := by
  rw [hf, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
  exact mul_le_of_le_one_left (sub_nonneg.2 hst) hv

/-- Walk at the velocity `p` until `T`, then at the velocity `q`. -/
noncomputable def kinkY (p q T t : ℝ) : ℝ := if t ≤ T then p * t else p * T + q * (t - T)

/-- Walk at the velocity `p` until `T₁`, back at unit speed until `T₂`, then forward at unit
speed. -/
noncomputable def backY (p T₁ T₂ t : ℝ) : ℝ :=
  if t ≤ T₁ then p * t else if t ≤ T₂ then p * T₁ - (t - T₁) else p * T₁ - (T₂ - T₁) + (t - T₂)

section pieces

variable {p q T T₁ T₂ t : ℝ}

/-- The kinked plan `kinkY p q T` is 1-Lipschitz on `0 ≤ s ≤ t`: both pieces have
velocity of absolute value at most `1` (`hp` for the first piece, velocity `p`, and
`hq` for the second, velocity `q`), so the position never moves faster than unit
speed. -/
lemma kinkY_lip (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    ∀ s t, 0 ≤ s → s ≤ t → |kinkY p q T t - kinkY p q T s| ≤ t - s :=
  lip_glue (b := 0) (a := T) (f := fun t => p * t) (g := fun t => p * T + q * (t - T))
    (fun s t _ hst _ => lip_lin (f := fun t => p * t) p hp (fun s t => by ring) s t hst)
    (fun s t _ hst => lip_lin (f := fun t => p * T + q * (t - T)) q hq (fun s t => by ring) s t hst)
    (by ring)

/-- The out-and-back plan `backY p T₁ T₂` is 1-Lipschitz on `0 ≤ s ≤ t`: the first
piece has velocity `p` with `|p| ≤ 1` (`hp`), the return piece has velocity `-1`,
and the final piece velocity `1`, all of absolute value at most `1`; `h12` orders
the switch times `T₁ ≤ T₂` so the return piece is not skipped. -/
lemma backY_lip (hp : |p| ≤ 1) (h12 : T₁ ≤ T₂) :
    ∀ s t, 0 ≤ s → s ≤ t → |backY p T₁ T₂ t - backY p T₁ T₂ s| ≤ t - s := by
  have hneg : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  have inner := lip_glue (b := T₁) (a := T₂) (f := fun t => p * T₁ - (t - T₁))
    (g := fun t => p * T₁ - (T₂ - T₁) + (t - T₂))
    (fun s t _ hst _ => lip_lin (f := fun t => p * T₁ - (t - T₁)) (-1) hneg
      (fun s t => by ring) s t hst)
    (fun s t _ hst => lip_lin (f := fun t => p * T₁ - (T₂ - T₁) + (t - T₂)) 1 hone
      (fun s t => by ring) s t hst) (by ring)
  have outer := lip_glue (b := 0) (a := T₁) (f := fun t => p * t)
    (g := fun t => if t ≤ T₂ then p * T₁ - (t - T₁) else p * T₁ - (T₂ - T₁) + (t - T₂))
    (fun s t _ hst _ => lip_lin (f := fun t => p * t) p hp (fun s t => by ring) s t hst) inner
    (by rw [ite_eq_left h12]; ring)
  intro s t hs hst
  exact outer s t hs hst

/-- Before the kink time `T` (at time `t ≤ T`), `kinkY p q T` is still on its first
piece and equals `p * t`; the second velocity `q` does not apply yet. -/
lemma kinkY_of_le (h : t ≤ T) : kinkY p q T t = p * t := by
  unfold kinkY; rw [ite_eq_left h]

/-- At or after the kink time `T` (`T ≤ t`), `kinkY p q T` has covered `p * T` on
the first piece and then moves with velocity `q` for the remaining `t - T`, giving
`p * T + q * (t - T)`. -/
lemma kinkY_of_ge (h : T ≤ t) : kinkY p q T t = p * T + q * (t - T) := by
  unfold kinkY
  split_ifs with h'
  · rw [le_antisymm h' h]; ring
  · rfl

/-- Before the first switch time `T₁` (`t ≤ T₁`), `backY p T₁ T₂` is still on its
outward piece and equals `p * t`; the return and final pieces do not apply yet. -/
lemma backY_of_le (h : t ≤ T₁) : backY p T₁ T₂ t = p * t := by
  unfold backY; rw [ite_eq_left h]

/-- At or after the second switch time `T₂` (`T₂ ≤ t`, with `T₁ ≤ T₂` in `h12`),
`backY p T₁ T₂` is on its final piece: it reached `p * T₁`, returned at unit speed
over `T₂ - T₁`, and then moves forward at unit speed for `t - T₂`, giving
`p * T₁ - (T₂ - T₁) + (t - T₂)`. -/
lemma backY_of_ge (h12 : T₁ ≤ T₂) (h : T₂ ≤ t) :
    backY p T₁ T₂ t = p * T₁ - (T₂ - T₁) + (t - T₂) := by
  unfold backY
  split_ifs with h1 h2
  · have e1 : t = T₁ := le_antisymm h1 (le_trans h12 h)
    have e2 : T₂ = T₁ := le_antisymm (e1 ▸ h) h12
    rw [e1, e2]; ring
  · rw [le_antisymm h2 h]; ring
  · rfl

end pieces

/-! ## Two robots on the line

Robot `0` walks along `+x`, robot `1` along `-x`; each robot's position is `side · y`, with
`y` its coordinate along the target's side. -/

/-- The direction of robot `i`: robot `0` walks along `+x`, robot `1` along `-x`. -/
noncomputable def robotDir (i : Fin 2) : ℝ := if (i : ℕ) = 0 then 1 else -1

/-- Every robot direction is `1` or `-1`: robot `0` walks along `+x` and robot `1`
along `-x` (see `robotDir`). -/
lemma robotDir_cases (i : Fin 2) : robotDir i = 1 ∨ robotDir i = -1 := by
  unfold robotDir; split <;> simp

/-- A robot whose direction differs from the target's side `side w` walks the
other way: since both `robotDir i` and `side w` are `1` or `-1` (see
`robotDir_cases` and `side_cases`), the hypothesis `robotDir i ≠ side w` forces
`robotDir i = -side w`. -/
lemma robotDir_of_ne {w : MTInstance} {i : Fin 2} (h : robotDir i ≠ side w) :
    robotDir i = -side w := by
  rcases robotDir_cases i with h1 | h1 <;> rcases side_cases w with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> first | (exfalso; exact h rfl) | norm_num

/-- The target's side `side w` is `1` or `-1` (`side_cases`), so its absolute
value is `1`. -/
lemma abs_side (w : MTInstance) : |side w| = 1 := by
  rcases side_cases w with h | h <;> rw [h] <;> norm_num

/-- The robot on the target's side. -/
noncomputable def finderIdx (w : MTInstance) : Fin 2 := if side w = 1 then 0 else 1

/-- The finder robot `finderIdx w` is the robot walking on the target's side:
it is robot `0` when `side w = 1` and robot `1` otherwise, and `robotDir`
sends `0` to `1` and `1` to `-1`, so `robotDir (finderIdx w) = side w`. -/
lemma robotDir_finderIdx (w : MTInstance) : robotDir (finderIdx w) = side w := by
  unfold finderIdx
  rcases side_cases w with h | h
  · rw [ite_eq_left h, h]; simp [robotDir]
  · rw [ite_eq_right (by rw [h]; norm_num), h]; simp [robotDir]

/-- The strategy of two robots on the line following the plans `plan`, with the senders `S`
and the claimed ratio `T`. -/
noncomputable def lineTwo (S : Set (Fin 2)) (plan : MTInstance → Fin 2 → ℝ → ℝ)
    (T : MTInstance → ℝ) : MTStrategy where
  k := 2
  senders := S
  γ w i t := !₂[plan w i t, 0]
  T := T

/-- If robot `j`'s plan coordinate at time `v` equals `side w * (w.d + sgnSpeed w * v)`
— the target's signed distance along its side, by `targetDist_sgn` — then `j`
meets the target at `v` in the two-robot strategy `lineTwo`. The hypotheses
`hm : w.m = 2` and `hr : w.ray < 2` place the instance on the line, where
`targetPos` is that one-dimensional coordinate. -/
lemma lineTwo_met {S : Set (Fin 2)} {plan : MTInstance → Fin 2 → ℝ → ℝ} {T : MTInstance → ℝ}
    {w : MTInstance} (hm : w.m = 2) (hr : w.ray < 2) {j : Fin 2} {v : ℝ}
    (h : plan w j v = side w * (w.d + sgnSpeed w * v)) : Met (lineTwo S plan T) w j v := by
  show (!₂[plan w j v, 0] : EuclideanSpace ℝ (Fin 2)) = targetPos w v
  rw [targetPos_line hm hr, targetDist_sgn, h]

/-- Face-to-face contact is monotone in its upper time bound: if robots `j` and `i`
are at the same point at some time between `v` and `s` (or are the same robot),
then they are also at the same point at some time between `v` and any later
time `s'` with `s ≤ s'`. -/
lemma faceToFace_mono {k : ℕ} {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {j i : Fin k}
    {v s s' : ℝ} (h : FaceToFace γ j i v s) (hs : s ≤ s') : FaceToFace γ j i v s' := by
  rcases h with h | ⟨x, hvx, hxs, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hvx, le_trans hxs hs, hx⟩

/-- Face-to-face learning carries over to every communication model. -/
lemma learns_of_faceToFace (c : Communication) {k : ℕ} {S : Set (Fin k)}
    {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {j i : Fin k} {v s : ℝ}
    (h : FaceToFace γ j i v s) (hvs : v ≤ s) : Learns c S γ j i v s := by
  cases c
  · exact h
  · exact Or.inl h
  · exact hvs

/-- **The causality of two robots on the line**: plans that start at the origin, move at unit
speed, and at every time either follow a common walk that depends only on what the robots
know, or come after the robot learned that some robot met the target, are admissible. -/
theorem lineTwo_admissible (axes : MTAxes) (S : Set (Fin 2))
    (plan : MTInstance → Fin 2 → ℝ → ℝ) (T : MTInstance → ℝ)
    (hrob : RobotsOk axes.robots 2) (hdom : axes.domain = .line)
    (h0 : ∀ w, WellFormed axes w → ∀ i, plan w i 0 = 0)
    (hlip : ∀ w, WellFormed axes w → ∀ i s t, 0 ≤ s → s ≤ t →
      |plan w i t - plan w i s| ≤ t - s)
    (base : MTInstance → Fin 2 → ℝ → ℝ)
    (hbk : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → base w = base w')
    (hor : ∀ w, WellFormed axes w → ∀ i s, 0 ≤ s → plan w i s = base w i s ∨
      ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        Learns axes.communication S (fun i t => (!₂[plan w i t, 0] : EuclideanSpace ℝ (Fin 2)))
          j i v s ∧ plan w j v = side w * (w.d + sgnSpeed w * v)) :
    Admissible axes (lineTwo S plan T) := by
  have hline : ∀ w, WellFormed axes w → w.m = 2 ∧ w.ray < 2 := by
    intro w hw
    have h := hw.2.1
    rw [hdom] at h
    exact h
  refine ⟨hrob, ?_, ?_, ?_, ?_⟩
  · intro w hw i
    show (!₂[plan w i 0, 0] : EuclideanSpace ℝ (Fin 2)) = 0
    rw [h0 w hw i, linePoint_zero]
  · intro w hw i s t hs hst
    show dist (!₂[plan w i s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[plan w i t, 0] ≤ 1 * (t - s)
    rw [dist_line, abs_sub_comm, one_mul]
    exact hlip w hw i s t hs hst
  · intro w hw i t _
    rw [(hline w hw).1]
    exact linePoint_mem_starPlane _
  · intro w w' hw hw' hsame i s hs hne
    obtain ⟨hm, hr⟩ := hline w hw
    obtain ⟨hm', hr'⟩ := hline w' hw'
    rcases hor w hw i s hs with h1 | ⟨j, v, hv0, hvs, hl, hmet⟩
    · rcases hor w' hw' i s hs with h2 | ⟨j, v, hv0, hvs, hl, hmet⟩
      · exfalso
        apply hne
        show (!₂[plan w i s, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[plan w' i s, 0]
        rw [h1, h2, hbk w w' hw hw' hsame]
      · exact ⟨j, v, hv0, hvs, Or.inr ⟨hl, lineTwo_met hm' hr' hmet⟩⟩
    · exact ⟨j, v, hv0, hvs, Or.inl ⟨hl, lineTwo_met hm hr hmet⟩⟩

/-- **Capture** by `lineTwo`: both plans at the target at the time `t`. -/
lemma lineTwo_captured {S : Set (Fin 2)} {plan : MTInstance → Fin 2 → ℝ → ℝ}
    {T : MTInstance → ℝ} {w : MTInstance} (hm : w.m = 2) (hr : w.ray < 2) {t : ℝ}
    (h : ∀ i, plan w i t = side w * (w.d + sgnSpeed w * t)) :
    Captured (lineTwo S plan T) w t :=
  fun i => lineTwo_met hm hr (h i)

/-- The facts of a well-formed instance on the line. -/
lemma wf_line {axes : MTAxes} (hdom : axes.domain = .line) {w : MTInstance}
    (hw : WellFormed axes w) : w.m = 2 ∧ w.ray < 2 ∧ 0 < w.d ∧ 0 ≤ w.u := by
  have h := hw.2.1
  rw [hdom] at h
  exact ⟨h.1, h.2, by linarith [hw.2.2.2.1], hw.2.2.2.2.1⟩

/-- Two well-formed instances of a variant whose direction is known move the same way. -/
lemma toward_eq_of_wf {axes : MTAxes} (hdir : axes.direction ≠ .unknown) {w w' : MTInstance}
    (hw : WellFormed axes w) (hw' : WellFormed axes w') : w.toward = w'.toward := by
  have h := hw.2.2.1
  have h' := hw'.2.2.1
  cases hd : axes.direction with
  | unknown => exact absurd hd hdir
  | away => rw [hd] at h h'; exact h.trans h'.symm
  | toward => rw [hd] at h h'; exact h.trans h'.symm

/-- Waiting at the origin meets a target moving toward it at the speed `u > 0` at `d/u`. -/
lemma wait_at {w : MTInstance} (ht : w.toward = true) (hu : 0 < w.u) :
    (0 : ℝ) = side w * (w.d + sgnSpeed w * (w.d / w.u)) := by
  rw [sgnSpeed_toward ht]
  have : w.u * (w.d / w.u) = w.d := by field_simp
  rw [neg_mul, this]; ring

/-- Waiting at the origin is within `1 + 1/u` of the optimal time. -/
lemma wait_ratio {w : MTInstance} (ht : w.toward = true) (hu : 0 < w.u) :
    w.d / w.u ≤ (1 + 1 / w.u) * optTime w := by
  rw [optTime_toward ht]
  apply le_of_eq
  have h1 : 1 + w.u ≠ 0 := by linarith
  field_simp
  ring

/-! ## Two face-to-face robots [Jawhar2026Linear, Algorithms 5 and 7]

Both robots walk apart at the speed `s = (3e+1)/(3+e)`.  In the coordinate `y` along the
target's side:

* the **finder** walks `y = s t` until it meets the target at
  `t₁ = d(3+e)/((1-e)(1+e))`, then walks back at unit speed and meets the other robot at
  `t₂ = 2d(3+e)/(1-e)²`, at `y = -s t₂`, then walks forward at unit speed;
* the **other robot** walks `y = -s t` until `t₂`, then forward at unit speed;
* both stand on the target at `t₃ = d(3+e)²/(1-e)³ = (3+e)²/(1-e)² · d/(1-e)`.

It needs `-1/3 < e < 1`. -/

/-- The speed at which the robots walk apart. -/
noncomputable def apartSpeed (e : ℝ) : ℝ := (3 * e + 1) / (3 + e)

/-- The time the finder meets the target. -/
noncomputable def fT1 (d e : ℝ) : ℝ := d * (3 + e) / ((1 - e) * (1 + e))

/-- The time the finder meets the other robot. -/
noncomputable def fT2 (d e : ℝ) : ℝ := 2 * d * (3 + e) / (1 - e) ^ 2

/-- The capture time. -/
noncomputable def fT3 (d e : ℝ) : ℝ := d * (3 + e) ^ 2 / (1 - e) ^ 3

section fetchAlgebra

variable {d e : ℝ} (hd : 0 < d) (he : -1 / 3 < e) (he1 : e < 1)
include hd he he1

omit hd in
/-- The face-to-face walk speed `apartSpeed e = (3e + 1) / (3 + e)` has absolute
value at most `1` when `-1/3 < e < 1` (`he` and `he1`): both numerator and
denominator are then positive, and `3e + 1 ≤ 3 + e`. No positivity of `d`
(`hd`) is needed. -/
lemma abs_apartSpeed_le : |apartSpeed e| ≤ 1 := by
  unfold apartSpeed
  rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
  linarith

/-- The finder's meeting time `fT1 d e = d * (3 + e) / ((1 - e) * (1 + e))` is
positive when `0 < d` (`hd`) and `-1/3 < e < 1` (`he`, `he1`): then `d`,
`3 + e`, `1 - e` and `1 + e` are all positive. -/
lemma fT1_pos : 0 < fT1 d e := by
  unfold fT1
  have : 0 < 1 - e := by linarith
  have : 0 < 1 + e := by linarith
  have : 0 < 3 + e := by linarith
  positivity

/-- The finder meets the target before it meets the other robot: `fT1 d e ≤ fT2 d e`
when `0 < d` (`hd`) and `-1/3 < e < 1` (`he`, `he1`). -/
lemma fT1_le_T2 : fT1 d e ≤ fT2 d e := by
  unfold fT1 fT2
  have h1 : 0 < 1 - e := by linarith
  have h2 : 0 < 1 + e := by linarith
  have h3e : 0 < 3 + e := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < d * (3 + e) * (1 - e) := by positivity
  have : (1 - e) ≤ 2 * (1 + e) := by linarith
  nlinarith

/-- The finder meets the other robot before capture: `fT2 d e ≤ fT3 d e` when
`0 < d` (`hd`) and `-1/3 < e < 1` (`he`, `he1`). -/
lemma fT2_le_T3 : fT2 d e ≤ fT3 d e := by
  unfold fT2 fT3
  have h1 : 0 < 1 - e := by linarith
  have h3e : 0 < 3 + e := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < d * (3 + e) * (1 - e) ^ 2 := by positivity
  have : 2 * (1 - e) ≤ 3 + e := by linarith
  nlinarith

/-- The finder meets the target at `t₁`. -/
lemma fetch_meet1 : apartSpeed e * fT1 d e = d + e * fT1 d e := by
  unfold apartSpeed fT1
  have h1 : 1 - e ≠ 0 := by linarith
  have h2 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + e ≠ 0 := by linarith
  field_simp
  ring

/-- The finder meets the other robot at `t₂`. -/
lemma fetch_meet2 : apartSpeed e * fT1 d e - (fT2 d e - fT1 d e) = -apartSpeed e * fT2 d e := by
  unfold apartSpeed fT1 fT2
  have h1 : 1 - e ≠ 0 := by linarith
  have h2 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + e ≠ 0 := by linarith
  field_simp
  ring

/-- Both robots stand on the target at `t₃`. -/
lemma fetch_meet3 : -apartSpeed e * fT2 d e + 1 * (fT3 d e - fT2 d e) = d + e * fT3 d e := by
  unfold apartSpeed fT2 fT3
  have h1 : 1 - e ≠ 0 := by linarith
  have h3 : 3 + e ≠ 0 := by linarith
  field_simp
  ring

omit hd he in
/-- The capture time is the ratio `(3+e)²/(1-e)²` times the optimal time `d/(1-e)`. -/
lemma fT3_eq : fT3 d e = (3 + e) ^ 2 / (1 - e) ^ 2 * (d / (1 - e)) := by
  unfold fT3
  have h1 : 1 - e ≠ 0 := by linarith
  field_simp

end fetchAlgebra

/-- The plan of the face-to-face strategy. -/
noncomputable def fetchPlan (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  side w * (if robotDir i = side w then
      backY (apartSpeed (sgnSpeed w)) (fT1 w.d (sgnSpeed w)) (fT2 w.d (sgnSpeed w)) t
    else kinkY (-apartSpeed (sgnSpeed w)) 1 (fT2 w.d (sgnSpeed w)) t)

/-- The common walk of the face-to-face strategy. -/
noncomputable def fetchBase (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  robotDir i * apartSpeed (sgnSpeed w) * t

section fetchPlan

variable {w : MTInstance} (hd : 0 < w.d) (he : -1 / 3 < sgnSpeed w) (he1 : sgnSpeed w < 1)
include hd he he1

/-- The face-to-face plan `fetchPlan` moves at unit speed: for `0 ≤ s ≤ t` its
displacement is at most `t - s`. The hypotheses `hd : 0 < w.d`,
`he : -1/3 < sgnSpeed w` and `he1 : sgnSpeed w < 1` give `|apartSpeed| ≤ 1`
and `fT1 ≤ fT2`, so each piece (`backY` for the finder, `kinkY` for the other
robot) is 1-Lipschitz, and `|side w| = 1`. -/
lemma fetchPlan_lip (i : Fin 2) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |fetchPlan w i t - fetchPlan w i s| ≤ t - s := by
  unfold fetchPlan
  rw [← mul_sub, abs_mul, abs_side, one_mul]
  have hsp := abs_apartSpeed_le he he1
  split
  · exact backY_lip hsp (fT1_le_T2 hd he he1) s t hs hst
  · exact kinkY_lip (by rwa [abs_neg]) (by norm_num) s t hs hst

/-- Before `t₁` (the finder) or `t₂` (the other robot), the plan is the common walk; after,
the robot has learned that the finder met the target. -/
lemma fetchPlan_or (c : Communication) (S : Set (Fin 2)) (i : Fin 2) (s : ℝ) :
    fetchPlan w i s = fetchBase w i s ∨
      ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        Learns c S (fun i t => (!₂[fetchPlan w i t, 0] : EuclideanSpace ℝ (Fin 2))) j i v s ∧
        fetchPlan w j v = side w * (w.d + sgnSpeed w * v) := by
  have h1 := fT1_pos hd he he1
  have h12 := fT1_le_T2 hd he he1
  -- the finder meets the target at `t₁`
  have hmet : fetchPlan w (finderIdx w) (fT1 w.d (sgnSpeed w)) =
      side w * (w.d + sgnSpeed w * fT1 w.d (sgnSpeed w)) := by
    unfold fetchPlan
    rw [ite_eq_left (robotDir_finderIdx w), backY_of_le le_rfl, fetch_meet1 hd he he1]
  by_cases hf : robotDir i = side w
  · by_cases hs : s ≤ fT1 w.d (sgnSpeed w)
    · left
      unfold fetchPlan fetchBase
      rw [ite_eq_left hf, backY_of_le hs, hf]; ring
    · right
      push Not at hs
      have hj : finderIdx w = i := by
        fin_cases i <;> rcases side_cases w with hs' | hs' <;>
          first | (norm_num [finderIdx, hs']; done) | (norm_num [robotDir, hs'] at hf)
      refine ⟨i, fT1 w.d (sgnSpeed w), h1.le, hs.le,
        learns_of_faceToFace c (Or.inl rfl) hs.le, ?_⟩
      rw [← hj]; exact hmet
  · by_cases hs : s ≤ fT2 w.d (sgnSpeed w)
    · left
      unfold fetchPlan fetchBase
      rw [ite_eq_right hf, kinkY_of_le hs, robotDir_of_ne hf]; ring
    · right
      push Not at hs
      refine ⟨finderIdx w, fT1 w.d (sgnSpeed w), h1.le, h12.trans hs.le,
        learns_of_faceToFace c (Or.inr ⟨fT2 w.d (sgnSpeed w), h12, hs.le, ?_⟩) (h12.trans hs.le),
        hmet⟩
      show (!₂[fetchPlan w (finderIdx w) (fT2 w.d (sgnSpeed w)), 0] : EuclideanSpace ℝ (Fin 2)) =
        !₂[fetchPlan w i (fT2 w.d (sgnSpeed w)), 0]
      unfold fetchPlan
      rw [ite_eq_left (robotDir_finderIdx w), ite_eq_right hf, backY_of_ge h12 le_rfl,
        kinkY_of_le le_rfl, ← fetch_meet2 hd he he1, sub_self, add_zero]

/-- Both robots stand on the target at `t₃`. -/
lemma fetchPlan_capture (i : Fin 2) :
    fetchPlan w i (fT3 w.d (sgnSpeed w)) =
      side w * (w.d + sgnSpeed w * fT3 w.d (sgnSpeed w)) := by
  have h12 := fT1_le_T2 hd he he1
  have h23 := fT2_le_T3 hd he he1
  unfold fetchPlan
  congr 1
  rw [← fetch_meet3 hd he he1]
  split
  · rw [backY_of_ge h12 h23, fetch_meet2 hd he he1]; ring
  · rw [kinkY_of_ge h23]

/-- Every robot's face-to-face plan starts at the origin: `fetchPlan w i 0 = 0`.
Under `hd : 0 < w.d`, `he : -1/3 < sgnSpeed w` and `he1 : sgnSpeed w < 1`, the
time `0` lies before `fT1` (indeed `0 ≤ fT1 ≤ fT2`), so both pieces evaluate
to `0`. -/
lemma fetchPlan_zero (i : Fin 2) : fetchPlan w i 0 = 0 := by
  have h1 := fT1_pos hd he he1
  have h12 := fT1_le_T2 hd he he1
  unfold fetchPlan
  split
  · rw [backY_of_le h1.le]; ring
  · rw [kinkY_of_le (h1.le.trans h12)]; ring

/-- The capture time `fT3 w.d (sgnSpeed w)` is nonnegative under
`hd : 0 < w.d`, `he : -1/3 < sgnSpeed w` and `he1 : sgnSpeed w < 1`, by the
chain `0 < fT1 ≤ fT2 ≤ fT3` for the same distance and signed speed. -/
lemma fT3_nonneg : 0 ≤ fT3 w.d (sgnSpeed w) :=
  (fT1_pos hd he he1).le.trans ((fT1_le_T2 hd he he1).trans (fT2_le_T3 hd he he1))

end fetchPlan

/-- **The ratio `(3+u)²/(1-u)²`** [Jawhar2026Linear, Algorithm 5, Theorem 3.3]: two
face-to-face robots that know the speed `u` of a target moving away capture it within
`(3+u)²/(1-u)²` times the optimal time, whatever its distance and side. -/
theorem away_speed_fetch_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => ((((3 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ 2) /
        (((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 2))) := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  have hE : ∀ w, WellFormed axes w →
      0 < w.d ∧ -1 / 3 < sgnSpeed w ∧ sgnSpeed w < 1 ∧ sgnSpeed w = w.u := by
    intro w hw
    have ht := away_of_wf hdir hw
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    have hu1 := hw.2.2.2.2.2 ht
    rw [sgnSpeed_away ht]
    exact ⟨hd, by linarith, hu1, rfl⟩
  have hadm : Admissible axes
      (lineTwo ∅ fetchPlan (fun w => (3 + w.u) ^ 2 / (1 - w.u) ^ 2)) := by
    refine lineTwo_admissible axes ∅ fetchPlan _ hrk hdom ?_ ?_ fetchBase ?_ ?_
    · intro w hw i
      obtain ⟨hd, he, he1, -⟩ := hE w hw
      exact fetchPlan_zero hd he he1 i
    · intro w hw i s t hs hst
      obtain ⟨hd, he, he1, -⟩ := hE w hw
      exact fetchPlan_lip hd he he1 i s t hs hst
    · intro w w' hw hw' hsame
      have hu : w.u = w'.u := hsame.2.2.2 hkn
      funext i t
      simp only [fetchBase, (hE w hw).2.2.2, (hE w' hw').2.2.2, hu]
    · intro w hw i s _
      obtain ⟨hd, he, he1, -⟩ := hE w hw
      exact fetchPlan_or hd he he1 _ ∅ i s
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes 2 hrk hdom
    exact ⟨⟨w, hw⟩, hwk, trivial⟩
  rintro ⟨w, hw⟩ _ _
  obtain ⟨hm, hr, -, -⟩ := wf_line hdom hw
  obtain ⟨hd, he, he1, heu⟩ := hE w hw
  refine ⟨⟨fT3 w.d (sgnSpeed w), fT3_nonneg hd he he1, ?_,
      lineTwo_captured hm hr (fun i => fetchPlan_capture hd he he1 i)⟩, le_rfl⟩
  show fT3 w.d (sgnSpeed w) ≤ (3 + w.u) ^ 2 / (1 - w.u) ^ 2 * optTime w
  rw [optTime_sgn, fT3_eq he1, heu]

/-- The face-to-face strategy for a target moving toward the origin: walk apart and fetch
when `u < 1/3`, wait at the origin otherwise. -/
noncomputable def fetchWaitPlan (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  if w.u < 1 / 3 then fetchPlan w i t else 0

/-- Its common walk. -/
noncomputable def fetchWaitBase (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  if w.u < 1 / 3 then fetchBase w i t else 0

/-- Its claimed ratio: the survey's. -/
noncomputable def fetchWaitRatio (w : MTInstance) : ℝ :=
  if w.u < 1 / 3 then (3 - w.u) ^ 2 / (1 + w.u) ^ 2 else 1 + 1 / w.u

/-- **The ratio `(3-u)²/(1+u)²` for `u < 1/3`, `1 + 1/u` for `u ≥ 1/3`** [Jawhar2026Linear,
Algorithms 7 and 3]: two face-to-face robots that know the speed `u` of a target moving toward
the origin. -/
theorem toward_speed_fetch_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => ((assemble axes goal).realParam .targetSpeed w < ((1 : ℝ) / (3 : ℝ)) ∨
        (assemble axes goal).realParam .targetSpeed w ≥ ((1 : ℝ) / (3 : ℝ))))
      (fun w => if (assemble axes goal).realParam .targetSpeed w < ((1 : ℝ) / (3 : ℝ)) then
        ((((3 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 2) /
          (((1 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ 2))
        else (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))) := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  have hE : ∀ w, WellFormed axes w → w.u < 1 / 3 →
      0 < w.d ∧ -1 / 3 < sgnSpeed w ∧ sgnSpeed w < 1 := by
    intro w hw hu3
    have ht := toward_of_wf hdir hw
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    rw [sgnSpeed_toward ht]
    exact ⟨hd, by linarith, by linarith⟩
  have hplan : ∀ w : MTInstance, w.u < 1 / 3 → fetchWaitPlan w = fetchPlan w := by
    intro w hu3; funext i t; rw [fetchWaitPlan, ite_eq_left hu3]
  have hplan' : ∀ w : MTInstance, ¬ w.u < 1 / 3 → fetchWaitPlan w = fun _ _ => 0 := by
    intro w hu3; funext i t; rw [fetchWaitPlan, ite_eq_right hu3]
  have hadm : Admissible axes (lineTwo ∅ fetchWaitPlan fetchWaitRatio) := by
    refine lineTwo_admissible axes ∅ fetchWaitPlan _ hrk hdom ?_ ?_ fetchWaitBase ?_ ?_
    · intro w hw i
      by_cases hu3 : w.u < 1 / 3
      · obtain ⟨hd, he, he1⟩ := hE w hw hu3
        rw [hplan w hu3]
        exact fetchPlan_zero hd he he1 i
      · rw [hplan' w hu3]
    · intro w hw i s t hs hst
      by_cases hu3 : w.u < 1 / 3
      · obtain ⟨hd, he, he1⟩ := hE w hw hu3
        rw [hplan w hu3]
        exact fetchPlan_lip hd he he1 i s t hs hst
      · rw [hplan' w hu3]; simp only [sub_self, abs_zero]; linarith
    · intro w w' hw hw' hsame
      have hu : w.u = w'.u := hsame.2.2.2 hkn
      have ht : w.toward = w'.toward :=
        toward_eq_of_wf (by rw [hdir]; exact fun h => MTDirection.noConfusion h) hw hw'
      funext i t
      simp only [fetchWaitBase, fetchBase, sgnSpeed, hu, ht]
    · intro w hw i s _
      by_cases hu3 : w.u < 1 / 3
      · obtain ⟨hd, he, he1⟩ := hE w hw hu3
        have hb : fetchWaitBase w i s = fetchBase w i s := by
          rw [fetchWaitBase, ite_eq_left hu3]
        rw [hplan w hu3, hb]
        exact fetchPlan_or hd he he1 _ ∅ i s
      · left
        rw [hplan' w hu3, fetchWaitBase, ite_eq_right hu3]
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · have hw : WellFormed axes ⟨2, 2, 0, true, 1, 0⟩ :=
      ⟨hrk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, le_rfl,
        fun h => Bool.noConfusion h⟩
    exact ⟨⟨_, hw⟩, rfl, Or.inl (show (0 : ℝ) < 1 / 3 by norm_num)⟩
  rintro ⟨w, hw⟩ _ _
  obtain ⟨hm, hr, hd, hu⟩ := wf_line hdom hw
  have ht := toward_of_wf hdir hw
  refine ⟨?_, le_rfl⟩
  by_cases hu3 : w.u < 1 / 3
  · obtain ⟨hd, he, he1⟩ := hE w hw hu3
    refine ⟨fT3 w.d (sgnSpeed w), fT3_nonneg hd he he1, ?_, lineTwo_captured hm hr (fun i => ?_)⟩
    · show fT3 w.d (sgnSpeed w) ≤ fetchWaitRatio w * optTime w
      rw [fetchWaitRatio, ite_eq_left hu3, optTime_sgn, fT3_eq he1, sgnSpeed_toward ht]
      apply le_of_eq
      ring
    · rw [hplan w hu3]
      exact fetchPlan_capture hd he he1 i
  · have hu0 : 0 < w.u := by push Not at hu3; linarith
    refine ⟨w.d / w.u, by positivity, ?_, lineTwo_captured hm hr (fun i => ?_)⟩
    · show w.d / w.u ≤ fetchWaitRatio w * optTime w
      rw [fetchWaitRatio, ite_eq_right hu3]
      exact wait_ratio ht hu0
    · rw [hplan' w hu3]
      exact wait_at ht hu0

/-! ## A sender and a receiver [Jawhar2025Linear, Algorithms 1 and 3]

Robot `0` is the sender; it walks at the speed `a = q - (1-e)`, `q = √(e²-2e+2)`, along `+x`;
robot `1`, the receiver, walks at unit speed along `-x`.  With `W = 1 - e` (so `q² = W² + 1`):

* if the target is on the sender's side, the sender meets it at `s₁ = d(q+1)/W²`, tells the
  receiver, and follows the target; the receiver turns and runs to it;
* if it is on the receiver's side, the receiver meets it at `t₁ = d/W`, turns, meets the sender
  at `t₂ = d(1+W+q)/W²`, and both run down the target;
* in both cases both robots stand on the target at `t₃ = d(q+1)²/W³ = (q+1)/(q-1) · d/W`.

It needs `-1 ≤ e < 1`. -/

/-- `q = √(e² - 2e + 2)`. -/
noncomputable def srQ (e : ℝ) : ℝ := Real.sqrt (e ^ 2 - 2 * e + 2)

/-- The sender's speed. -/
noncomputable def srA (e : ℝ) : ℝ := srQ e - (1 - e)

/-- The receiver meets the target. -/
noncomputable def sT1 (d e : ℝ) : ℝ := d / (1 - e)

/-- The receiver meets the sender. -/
noncomputable def sT2 (d e : ℝ) : ℝ := d * (1 + (1 - e) + srQ e) / (1 - e) ^ 2

/-- The sender meets the target. -/
noncomputable def sS1 (d e : ℝ) : ℝ := d * (srQ e + 1) / (1 - e) ^ 2

/-- The capture time. -/
noncomputable def sT3 (d e : ℝ) : ℝ := d * (srQ e + 1) ^ 2 / (1 - e) ^ 3

section srAlgebra

variable {d e : ℝ}

/-- The sender/receiver parameter `srQ e = Real.sqrt (e ^ 2 - 2 * e + 2) squares to
`(1 - e)² + 1`: the radicand equals `(1 - e)² + 1`, hence is nonnegative, so
`Real.sq_sqrt` applies. No hypothesis on `e` is needed. -/
lemma srQ_sq : srQ e ^ 2 = (1 - e) ^ 2 + 1 := by
  unfold srQ
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg (e - 1)])]
  ring

/-- The parameter `srQ e = Real.sqrt (e ^ 2 - 2 * e + 2)` is nonnegative for every
signed speed `e`: it is a real square root. No hypothesis on `e` is needed. -/
lemma srQ_nonneg : 0 ≤ srQ e := Real.sqrt_nonneg _

variable (hd : 0 < d) (he : -1 ≤ e) (he1 : e < 1)
include he1

/-- With `e < 1`, the sender/receiver parameter satisfies `1 < srQ e`: since
`srQ e ^ 2 = (1 - e) ^ 2 + 1 > 1` and `srQ e ≥ 0`, it exceeds `1`. The hypothesis
`he1 : e < 1` makes `1 - e` positive, so the radicand is strictly greater than `1`. -/
lemma one_lt_srQ : 1 < srQ e := by
  have hq := srQ_sq (e := e)
  have h0 := srQ_nonneg (e := e)
  have hW : 0 < 1 - e := by linarith
  nlinarith

/-- The parameter `srQ e` is at least `1 - e`: from `srQ e ^ 2 = (1 - e) ^ 2 + 1`
and `srQ e ≥ 0`, squaring preserves the order, so `srQ e` dominates `1 - e`
(which may be negative). -/
lemma srQ_ge : 1 - e ≤ srQ e := by
  have hq := srQ_sq (e := e)
  have h0 := srQ_nonneg (e := e)
  nlinarith

/-- With `e < 1`, the parameter `srQ e` is at most `1 + (1 - e)`: both sides are
nonnegative and `(1 + (1 - e)) ^ 2` dominates `srQ e ^ 2 = (1 - e) ^ 2 + 1`. The
hypothesis `he1 : e < 1` makes `1 - e` positive. -/
lemma srQ_le : srQ e ≤ 1 + (1 - e) := by
  have hq := srQ_sq (e := e)
  have h0 := srQ_nonneg (e := e)
  have hW : 0 < 1 - e := by linarith
  nlinarith

/-- With `e < 1`, the sender's speed `srA e = srQ e - (1 - e)` has absolute value
at most `1`: the bounds `srQ_ge` and `srQ_le` give `0 ≤ srA e ≤ 1`. This is the
unit-speed bound used for the sender's plan. -/
lemma abs_srA_le : |srA e| ≤ 1 := by
  have h1 := srQ_ge he1
  have h2 := srQ_le he1
  unfold srA
  rw [abs_le]; constructor <;> linarith

include he in
/-- The signed speed `e` satisfies `|e| ≤ 1` under the section hypotheses
`-1 ≤ e` (`he`) and `e < 1` (`he1`): this is the range of speeds the
sender/receiver strategy is stated for. -/
lemma abs_e_le : |e| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

include hd

/-- The receiver's meeting time `sT1 d e = d / (1 - e)` is nonnegative when the
initial distance satisfies `0 < d` (`hd`) and `e < 1` (`he1`), so the denominator
`1 - e` is positive. -/
lemma sT1_nonneg : 0 ≤ sT1 d e := by
  unfold sT1; have : 0 < 1 - e := by linarith
  positivity

/-- The sender's meeting time `sS1 d e = d * (srQ e + 1) / (1 - e) ^ 2` is
nonnegative when `0 < d` (`hd`) and `e < 1` (`he1`): the numerator is a product
of nonnegative factors (`srQ e ≥ 0`) and the denominator is a square. -/
lemma sS1_nonneg : 0 ≤ sS1 d e := by
  unfold sS1; have := srQ_nonneg (e := e)
  positivity

/-- The receiver meets the target before (or at) the time it meets the sender:
`sT1 d e ≤ sT2 d e`. The difference is `d * (1 + srQ e) / (1 - e) ^ 2`, which is
nonnegative for `0 < d` (`hd`), `e < 1` (`he1`) and `srQ e ≥ 0`. -/
lemma sT1_le_T2 : sT1 d e ≤ sT2 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have h : sT2 d e - sT1 d e = d * (1 + srQ e) / (1 - e) ^ 2 := by
    unfold sT1 sT2; field_simp; ring
  have := srQ_nonneg (e := e)
  have : 0 ≤ d * (1 + srQ e) / (1 - e) ^ 2 := by positivity
  linarith

include he in
/-- The sender–receiver meeting time precedes the capture time:
`sT2 d e ≤ sT3 d e`. The difference is
`d * (1 + e) * (1 + srQ e) / (1 - e) ^ 3`, nonnegative for `0 < d` (`hd`),
`-1 ≤ e` (`he`, giving `1 + e ≥ 0`) and `e < 1` (`he1`). -/
lemma sT2_le_T3 : sT2 d e ≤ sT3 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have hq := srQ_sq (e := e)
  have h : sT3 d e - sT2 d e = d * (1 + e) * (1 + srQ e) / (1 - e) ^ 3 := by
    unfold sT2 sT3; field_simp; linear_combination hq
  have := srQ_nonneg (e := e)
  have : 0 ≤ d * (1 + e) * (1 + srQ e) / (1 - e) ^ 3 := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg hd.le (by linarith)) (by linarith)
    · exact pow_nonneg (by linarith) 3
  linarith

/-- The sender's meeting time precedes the capture time: `sS1 d e ≤ sT3 d e`.
The difference is `d * (srQ e + 1) * (srQ e + 1 - (1 - e)) / (1 - e) ^ 3`, with
the last factor nonnegative by `srQ_ge`; this uses `0 < d` (`hd`) and `e < 1`
(`he1`). -/
lemma sS1_le_T3 : sS1 d e ≤ sT3 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have h : sT3 d e - sS1 d e = d * (srQ e + 1) * (srQ e + 1 - (1 - e)) / (1 - e) ^ 3 := by
    unfold sS1 sT3; field_simp
  have h1 := srQ_ge he1
  have := srQ_nonneg (e := e)
  have : 0 ≤ d * (srQ e + 1) * (srQ e + 1 - (1 - e)) / (1 - e) ^ 3 := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg hd.le (by linarith)) (by linarith)
    · exact pow_nonneg (by linarith) 3
  linarith

omit hd in
/-- The receiver meets a target on its side at `t₁`. -/
lemma sr_meet1 : 1 * sT1 d e = d + e * sT1 d e := by
  unfold sT1
  have hW : 1 - e ≠ 0 := by linarith
  field_simp; ring

omit hd in
/-- The receiver meets the sender at `t₂`. -/
lemma sr_meet2 : 1 * sT1 d e - (sT2 d e - sT1 d e) = -srA e * sT2 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have hq := srQ_sq (e := e)
  unfold sT1 sT2 srA
  field_simp
  linear_combination d * hq

omit hd in
/-- Both robots stand on the target at `t₃` (the target on the receiver's side). -/
lemma sr_meet3 : -srA e * sT2 d e + 1 * (sT3 d e - sT2 d e) = d + e * sT3 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  unfold sT2 sT3 srA
  field_simp
  ring

omit hd in
/-- The sender meets a target on its side at `s₁`. -/
lemma sr_meetS : srA e * sS1 d e = d + e * sS1 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have hq := srQ_sq (e := e)
  unfold sS1 srA
  field_simp
  linear_combination d * hq

omit hd in
/-- The receiver reaches the target at `t₃` (the target on the sender's side). -/
lemma sr_meetR : -1 * sS1 d e + 1 * (sT3 d e - sS1 d e) = d + e * sT3 d e := by
  have hW : 1 - e ≠ 0 := by linarith
  have hq := srQ_sq (e := e)
  unfold sS1 sT3
  field_simp
  linear_combination (d - d * e) * hq

omit hd in
/-- The capture time is the ratio `(q+1)/(q-1)` times the optimal time `d/(1-e)`. -/
lemma sT3_eq : sT3 d e = (srQ e + 1) / (srQ e - 1) * (d / (1 - e)) := by
  have hW : 1 - e ≠ 0 := by linarith
  have hq1 : srQ e - 1 ≠ 0 := by have := one_lt_srQ he1; linarith
  have hq := srQ_sq (e := e)
  unfold sT3
  field_simp
  linear_combination (d + d * srQ e) * hq

end srAlgebra

/-- The plan of the sender/receiver strategy (robot `0` is the sender). -/
noncomputable def srPlan (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  side w * (if side w = 1 then
      (if i = 0 then kinkY (srA (sgnSpeed w)) (sgnSpeed w) (sS1 w.d (sgnSpeed w)) t
        else kinkY (-1) 1 (sS1 w.d (sgnSpeed w)) t)
    else (if i = 0 then kinkY (-srA (sgnSpeed w)) 1 (sT2 w.d (sgnSpeed w)) t
        else backY 1 (sT1 w.d (sgnSpeed w)) (sT2 w.d (sgnSpeed w)) t))

/-- The common walk of the sender/receiver strategy. -/
noncomputable def srBase (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then srA (sgnSpeed w) * t else -t

/-- The senders: robot `0`. -/
def srSenders : Set (Fin 2) := {0}

/-- If the target's side is `side w = -1` (`h`), then it is not `1`, since
`-1 ≠ 1` as real numbers. This distinguishes the two sides in the strategy
case split on `side w`. -/
lemma side_ne_one {w : MTInstance} (h : side w = -1) : side w ≠ 1 := by
  rw [h]; norm_num

section srPlan

variable {w : MTInstance} (hd : 0 < w.d) (he : -1 ≤ sgnSpeed w) (he1 : sgnSpeed w < 1)
include hd he he1

/-- The sender/receiver plan `srPlan` moves at speed at most `1` on `0 ≤ s ≤ t`: its displacement over `[s, t]` is at most `t - s`. The hypotheses `hd : 0 < w.d`, `he : -1 ≤ sgnSpeed w` and `he1 : sgnSpeed w < 1` place the signed speed in `[-1, 1)` and the starting distance `w.d` in the range the piecewise `kinkY`/`backY` pieces of `srPlan` are `1`-Lipschitz, with the side factor `side w` of absolute value `1`. -/
lemma srPlan_lip (i : Fin 2) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |srPlan w i t - srPlan w i s| ≤ t - s := by
  unfold srPlan
  rw [← mul_sub, abs_mul, abs_side, one_mul]
  have ha := abs_srA_le he1
  have he' := abs_e_le he he1
  have hneg : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  split
  · split
    · exact kinkY_lip ha he' s t hs hst
    · exact kinkY_lip hneg hone s t hs hst
  · split
    · exact kinkY_lip (by rwa [abs_neg]) hone s t hs hst
    · exact backY_lip hone (sT1_le_T2 hd he1) s t hs hst

omit he in
/-- The sender/receiver plan starts at the origin: `srPlan w i 0 = 0` for either robot `i`. The proof uses `hd : 0 < w.d` and `he1 : sgnSpeed w < 1` to know that all the meeting times (`sS1`, `sT1`, `sT2`) are nonnegative, so each piece of `srPlan` is still at `0` at time `0`. -/
lemma srPlan_zero (i : Fin 2) : srPlan w i 0 = 0 := by
  have h1 := sT1_nonneg hd he1
  have h12 := sT1_le_T2 hd he1
  have hs := sS1_nonneg hd he1
  unfold srPlan
  split
  · split
    · rw [kinkY_of_le hs]; ring
    · rw [kinkY_of_le hs]; ring
  · split
    · rw [kinkY_of_le (h1.trans h12)]; ring
    · rw [backY_of_le h1]; ring

omit hd he in
/-- The sender meets a target on its side at `s₁`. -/
lemma srPlan_metS (hs1 : side w = 1) :
    srPlan w 0 (sS1 w.d (sgnSpeed w)) = side w * (w.d + sgnSpeed w * sS1 w.d (sgnSpeed w)) := by
  unfold srPlan
  rw [ite_eq_left hs1, ite_eq_left rfl, kinkY_of_le le_rfl, sr_meetS he1]

omit hd he in
/-- The receiver meets a target on its side at `t₁`. -/
lemma srPlan_metR (hs1 : side w = -1) :
    srPlan w 1 (sT1 w.d (sgnSpeed w)) = side w * (w.d + sgnSpeed w * sT1 w.d (sgnSpeed w)) := by
  unfold srPlan
  rw [ite_eq_right (side_ne_one hs1), ite_eq_right (by decide), backY_of_le le_rfl, sr_meet1 he1]

omit he in
/-- Causality of the sender/receiver plan: at any time `s` (no sign hypothesis on `s`), robot `i` is either still on the common walk `srBase w i s`, or some robot `j` has already met the target at an earlier or equal time `v` with `0 ≤ v ≤ s`, has learned of it through the sender/receiver communication model (`Learns .sr srSenders … j i v s`), and stands at the target's position `side w * (w.d + sgnSpeed w * v)` at `v`. Uses `hd : 0 < w.d` and `he1 : sgnSpeed w < 1` for the nonnegativity and ordering of the meeting times. -/
lemma srPlan_or (i : Fin 2) (s : ℝ) :
    srPlan w i s = srBase w i s ∨
      ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        Learns .sr srSenders (fun i t => (!₂[srPlan w i t, 0] : EuclideanSpace ℝ (Fin 2)))
          j i v s ∧ srPlan w j v = side w * (w.d + sgnSpeed w * v) := by
  have h1 := sT1_nonneg hd he1
  have h12 := sT1_le_T2 hd he1
  have hS := sS1_nonneg hd he1
  rcases side_cases w with hs1 | hs1
  · -- the target is on the sender's side
    by_cases hs : s ≤ sS1 w.d (sgnSpeed w)
    · left
      fin_cases i
      · show srPlan w 0 s = srBase w 0 s
        unfold srPlan srBase
        rw [ite_eq_left hs1, ite_eq_left rfl, ite_eq_left rfl, kinkY_of_le hs, hs1]; ring
      · show srPlan w 1 s = srBase w 1 s
        unfold srPlan srBase
        rw [ite_eq_left hs1, ite_eq_right (by decide), ite_eq_right (by decide),
          kinkY_of_le hs, hs1]; ring
    · right
      push Not at hs
      refine ⟨0, sS1 w.d (sgnSpeed w), hS, hs.le, ?_, srPlan_metS he1 hs1⟩
      fin_cases i
      · exact learns_of_faceToFace .sr (Or.inl rfl) hs.le
      · exact Or.inr ⟨Set.mem_singleton 0, by simp [srSenders], hs.le⟩
  · -- the target is on the receiver's side
    fin_cases i
    · by_cases hs : s ≤ sT2 w.d (sgnSpeed w)
      · left
        show srPlan w 0 s = srBase w 0 s
        unfold srPlan srBase
        rw [ite_eq_right (side_ne_one hs1), ite_eq_left rfl, ite_eq_left rfl, kinkY_of_le hs,
          hs1]; ring
      · right
        push Not at hs
        refine ⟨1, sT1 w.d (sgnSpeed w), h1, h12.trans hs.le,
          learns_of_faceToFace .sr (Or.inr ⟨sT2 w.d (sgnSpeed w), h12, hs.le, ?_⟩)
            (h12.trans hs.le), srPlan_metR he1 hs1⟩
        show (!₂[srPlan w 1 (sT2 w.d (sgnSpeed w)), 0] : EuclideanSpace ℝ (Fin 2)) =
          !₂[srPlan w 0 (sT2 w.d (sgnSpeed w)), 0]
        unfold srPlan
        rw [ite_eq_right (side_ne_one hs1), ite_eq_right (side_ne_one hs1),
          ite_eq_right (by decide), ite_eq_left rfl, backY_of_ge h12 le_rfl, kinkY_of_le le_rfl, ← sr_meet2 he1, sub_self, add_zero]
    · by_cases hs : s ≤ sT1 w.d (sgnSpeed w)
      · left
        show srPlan w 1 s = srBase w 1 s
        unfold srPlan srBase
        rw [ite_eq_right (side_ne_one hs1), ite_eq_right (by decide), ite_eq_right (by decide),
          backY_of_le hs, hs1]; ring
      · right
        push Not at hs
        exact ⟨1, sT1 w.d (sgnSpeed w), h1, hs.le,
          learns_of_faceToFace .sr (Or.inl rfl) hs.le, srPlan_metR he1 hs1⟩

/-- Both robots stand on the target at `t₃`. -/
lemma srPlan_capture (i : Fin 2) :
    srPlan w i (sT3 w.d (sgnSpeed w)) = side w * (w.d + sgnSpeed w * sT3 w.d (sgnSpeed w)) := by
  have h12 := sT1_le_T2 hd he1
  have h23 := sT2_le_T3 hd he he1
  have hS3 := sS1_le_T3 hd he1
  unfold srPlan
  congr 1
  split
  · split
    · rw [kinkY_of_ge hS3]
      have := sr_meetS (d := w.d) he1
      rw [this]; ring
    · rw [kinkY_of_ge hS3, sr_meetR he1]
  · split
    · rw [kinkY_of_ge h23, sr_meet3 he1]
    · rw [backY_of_ge h12 h23, sr_meet2 he1, ← sr_meet3 he1]; ring

/-- The capture time `sT3 w.d (sgnSpeed w)` of the sender/receiver strategy is nonnegative. It follows from the chain `0 ≤ sT1 ≤ sT2 ≤ sT3`, which needs `hd : 0 < w.d`, `he : -1 ≤ sgnSpeed w` and `he1 : sgnSpeed w < 1`. -/
lemma sT3_nonneg : 0 ≤ sT3 w.d (sgnSpeed w) :=
  (sT1_nonneg hd he1).trans ((sT1_le_T2 hd he1).trans (sT2_le_T3 hd he he1))

end srPlan

/-- **The sender/receiver strategy is admissible** where `-1 ≤ e < 1` on every instance. -/
theorem srPlan_admissible (axes : MTAxes) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hcomm : axes.communication = .sr)
    (hkn : knowsSpeed axes.knowledge = true) (hdir : axes.direction ≠ .unknown)
    (plan base : MTInstance → Fin 2 → ℝ → ℝ) (T : MTInstance → ℝ)
    (C : ℝ → Prop) [DecidablePred C] (hE : ∀ w, WellFormed axes w → C w.u →
      0 < w.d ∧ -1 ≤ sgnSpeed w ∧ sgnSpeed w < 1)
    (hplan : ∀ w, plan w = if C w.u then srPlan w else fun _ _ => 0)
    (hbase : ∀ w, base w = if C w.u then srBase w else fun _ _ => 0) :
    Admissible axes (lineTwo srSenders plan T) := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  refine lineTwo_admissible axes srSenders plan T hrk hdom ?_ ?_ base ?_ ?_
  · intro w hw i
    rw [hplan w]
    split_ifs with hC
    · obtain ⟨hd, he, he1⟩ := hE w hw hC
      exact srPlan_zero hd he1 i
    · rfl
  · intro w hw i s t hs hst
    rw [hplan w]
    split_ifs with hC
    · obtain ⟨hd, he, he1⟩ := hE w hw hC
      exact srPlan_lip hd he he1 i s t hs hst
    · simp only [sub_self, abs_zero]; linarith
  · intro w w' hw hw' hsame
    have hu : w.u = w'.u := hsame.2.2.2 hkn
    have ht : w.toward = w'.toward := toward_eq_of_wf hdir hw hw'
    rw [hbase w, hbase w', hu]
    split_ifs
    · funext i t; simp only [srBase, sgnSpeed, hu, ht]
    · rfl
  · intro w hw i s _
    rw [hplan w, hbase w, hcomm]
    split_ifs with hC
    · obtain ⟨hd, he, he1⟩ := hE w hw hC
      exact srPlan_or hd he1 i s
    · exact Or.inl rfl

/-- **The ratio `(√(u²-2u+2)+1)/(√(u²-2u+2)-1)`** [Jawhar2025Linear, Algorithm 3, Theorem 4]: a
sender and a receiver that know the speed `u` of a target moving away. -/
theorem away_speed_sr_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hcomm : axes.communication = .sr) (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => (Real.sqrt ((assemble axes goal).realParam .targetSpeed w ^ 2 -
          2 * (assemble axes goal).realParam .targetSpeed w + 2) + 1) /
        (Real.sqrt ((assemble axes goal).realParam .targetSpeed w ^ 2 -
          2 * (assemble axes goal).realParam .targetSpeed w + 2) - 1)) := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  have hE : ∀ w, WellFormed axes w → True →
      0 < w.d ∧ -1 ≤ sgnSpeed w ∧ sgnSpeed w < 1 := by
    intro w hw _
    have ht := away_of_wf hdir hw
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    rw [sgnSpeed_away ht]
    exact ⟨hd, by linarith, hw.2.2.2.2.2 ht⟩
  have hadm := srPlan_admissible axes hrob hdom hcomm hkn
    (by rw [hdir]; exact fun h => MTDirection.noConfusion h) srPlan srBase
    (fun w => (srQ w.u + 1) / (srQ w.u - 1)) (fun _ => True) hE
    (fun w => by simp) (fun w => by simp)
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes 2 hrk hdom
    exact ⟨⟨w, hw⟩, hwk, trivial⟩
  rintro ⟨w, hw⟩ _ _
  obtain ⟨hm, hr, -, -⟩ := wf_line hdom hw
  obtain ⟨hd, he, he1⟩ := hE w hw trivial
  have heu := sgnSpeed_away (away_of_wf hdir hw)
  refine ⟨⟨sT3 w.d (sgnSpeed w), sT3_nonneg hd he he1, ?_,
      lineTwo_captured hm hr (fun i => srPlan_capture hd he he1 i)⟩, le_rfl⟩
  show sT3 w.d (sgnSpeed w) ≤ (srQ w.u + 1) / (srQ w.u - 1) * optTime w
  rw [optTime_sgn, sT3_eq he1, heu]

/-- The sender/receiver strategy for a target moving toward the origin: walk apart when
`u ≤ 1/3`, wait at the origin otherwise. -/
noncomputable def srWaitPlan (w : MTInstance) : Fin 2 → ℝ → ℝ :=
  if w.u ≤ 1 / 3 then srPlan w else fun _ _ => 0

/-- Its common walk. -/
noncomputable def srWaitBase (w : MTInstance) : Fin 2 → ℝ → ℝ :=
  if w.u ≤ 1 / 3 then srBase w else fun _ _ => 0

/-- Its claimed ratio: the survey's. -/
noncomputable def srWaitRatio (w : MTInstance) : ℝ :=
  if w.u ≤ 1 / 3 then
    (Real.sqrt (w.u ^ 2 + 2 * w.u + 2) + 1) / (Real.sqrt (w.u ^ 2 + 2 * w.u + 2) - 1)
  else 1 + 1 / w.u

/-- **The ratio `(√(u²+2u+2)+1)/(√(u²+2u+2)-1)` for `u ≤ 1/3`, `1 + 1/u` above**
[Jawhar2025Linear, Algorithm 1, Theorems 1 and 3]: a sender and a receiver that know the speed
`u` of a target moving toward the origin. -/
theorem toward_speed_sr_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    (hcomm : axes.communication = .sr) (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => (assemble axes goal).realParam .targetSpeed w ≤ 1 / 3 ∨
        (assemble axes goal).realParam .targetSpeed w ≥ 1 / 3)
      (fun w => if (assemble axes goal).realParam .targetSpeed w ≤ 1 / 3 then
        (Real.sqrt ((assemble axes goal).realParam .targetSpeed w ^ 2 +
          2 * (assemble axes goal).realParam .targetSpeed w + 2) + 1) /
        (Real.sqrt ((assemble axes goal).realParam .targetSpeed w ^ 2 +
          2 * (assemble axes goal).realParam .targetSpeed w + 2) - 1)
        else 1 + 1 / (assemble axes goal).realParam .targetSpeed w) := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  have hE : ∀ w, WellFormed axes w → w.u ≤ 1 / 3 →
      0 < w.d ∧ -1 ≤ sgnSpeed w ∧ sgnSpeed w < 1 := by
    intro w hw hu3
    have ht := toward_of_wf hdir hw
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    rw [sgnSpeed_toward ht]
    exact ⟨hd, by linarith, by linarith⟩
  have hadm := srPlan_admissible axes hrob hdom hcomm hkn
    (by rw [hdir]; exact fun h => MTDirection.noConfusion h) srWaitPlan srWaitBase srWaitRatio
    (fun u => u ≤ 1 / 3) hE (fun w => rfl) (fun w => rfl)
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · have hw : WellFormed axes ⟨2, 2, 0, true, 1, 0⟩ :=
      ⟨hrk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, le_rfl,
        fun h => Bool.noConfusion h⟩
    exact ⟨⟨_, hw⟩, rfl, Or.inl (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩
  rintro ⟨w, hw⟩ _ _
  obtain ⟨hm, hr, hd, hu⟩ := wf_line hdom hw
  have ht := toward_of_wf hdir hw
  refine ⟨?_, le_rfl⟩
  by_cases hu3 : w.u ≤ 1 / 3
  · obtain ⟨hd, he, he1⟩ := hE w hw hu3
    refine ⟨sT3 w.d (sgnSpeed w), sT3_nonneg hd he he1, ?_,
      lineTwo_captured hm hr (fun i => ?_)⟩
    · show sT3 w.d (sgnSpeed w) ≤ srWaitRatio w * optTime w
      have hq : srQ (sgnSpeed w) = Real.sqrt (w.u ^ 2 + 2 * w.u + 2) := by
        rw [srQ, sgnSpeed_toward ht]; congr 1; ring
      rw [srWaitRatio, ite_eq_left hu3, optTime_sgn, sT3_eq he1, hq]
    · show srWaitPlan w i _ = _
      rw [srWaitPlan, ite_eq_left hu3]
      exact srPlan_capture hd he he1 i
  · have hu0 : 0 < w.u := by push Not at hu3; linarith
    refine ⟨w.d / w.u, by positivity, ?_, lineTwo_captured hm hr (fun i => ?_)⟩
    · show w.d / w.u ≤ srWaitRatio w * optTime w
      rw [srWaitRatio, ite_eq_right hu3]
      exact wait_ratio ht hu0
    · show srWaitPlan w i _ = _
      rw [srWaitPlan, ite_eq_right hu3]
      exact wait_at ht hu0

/-! ## Mirrored excursions: a target moving away, `u` unknown

The robots do not know `u`.  Both make the same excursions, robot `0` along `+x`, robot `1`
along `-x`: excursion `k` goes from the origin out to `c·ℓ_k` and back, between the ends
`c (a_k - 2)` and `c (a_{k+1} - 2)`, `a_k = 2^(2^k)` (so `a_{k+1} = a_k²`), with the unit `c`
(`c = d` when the robots know `d`, `c = 1` otherwise).  The robot on the target's side meets
it on the way out of an excursion `K` as soon as `d + u e_K ≤ (1-u) ℓ_K`; both robots are
back at the origin at the end `D` of that excursion, where they meet (so the other robot
learns it), and both run down the target: capture at `(D + d)/(1-u)`, ratio `(D + d)/d`.
Choosing `K` as the first `k` with `a_k ≥ 2M + 2` (`M = 1/(1-u)`, `d` known) or
`a_k ≥ 4 max(d, M) + 1` (nothing known) gives the ratios `O(M⁴)` and `O(max(d, M)⁴)`. -/

-- `aSeq`, `exEnd` and their model-free lemmas live in `Techniques/Excursions/Rays.lean`
-- (moved verbatim, hub task 4699); re-exported so that every caller builds unchanged.
export MobilityMatters.Techniques.Excursions
  (aSeq aSeq_succ two_le_aSeq aSeq_mono exists_aSeq_ge aSeq_find_le exEnd exEnd_zero exEnd_mono)

/-- The distance from the origin on the excursions: the distance to the nearest end. -/
noncomputable def exPos (c t : ℝ) : ℝ := Metric.infDist t (Set.range (exEnd c))

/-- For a nonnegative unit `c`, every excursion end `exEnd c k` is nonnegative. The first end is `0` (`exEnd_zero`) and `exEnd c` is monotone in `k` when `c ≥ 0`. -/
lemma exEnd_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ exEnd c k := by
  rw [← exEnd_zero c]; exact exEnd_mono hc (Nat.zero_le k)

/-- At an excursion end `exEnd c k` the distance from the origin `exPos c` is `0`, for every unit `c` and excursion index `k`: the end belongs to the range of `exEnd c`, and `exPos c t` is the distance from `t` to that range. -/
lemma exPos_end (c : ℝ) (k : ℕ) : exPos c (exEnd c k) = 0 :=
  Metric.infDist_zero_of_mem ⟨k, rfl⟩

/-- The distance from the origin at time `0` is `0` for every unit `c`: `exEnd c 0 = 0` (since `aSeq 0 = 2`), so this is the special case `k = 0` of `exPos_end`. -/
lemma exPos_zero (c : ℝ) : exPos c 0 = 0 := by
  have := exPos_end c 0
  rwa [exEnd_zero] at this

/-- `exPos c` is `1`-Lipschitz in time, for every unit `c`: the distance from `t` to the set of excursion ends changes by at most `|t - s|` when the time changes from `s` to `t`. No hypothesis on `c`, `s` or `t` is needed. -/
lemma exPos_lip (c s t : ℝ) : |exPos c t - exPos c s| ≤ |t - s| := by
  have := (Metric.lipschitz_infDist_pt (Set.range (exEnd c))).dist_le_mul t s
  unfold exPos
  simpa [Real.dist_eq] using this

/-- On the way out of excursion `k`, the distance from the origin is the time since its
start. -/
lemma exPos_leg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {t : ℝ} (h1 : exEnd c k ≤ t)
    (h2 : t ≤ exEnd c k + (exEnd c (k + 1) - exEnd c k) / 2) : exPos c t = t - exEnd c k := by
  have hk := exEnd_mono hc (Nat.le_succ k)
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := t) (Set.mem_range_self (f := exEnd c) k)
    rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at this
  · rw [exPos, Metric.le_infDist ⟨_, Set.mem_range_self (f := exEnd c) 0⟩]
    rintro _ ⟨j, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt j k with hj | hj
    · have := exEnd_mono hc hj
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := exEnd_mono hc (Nat.succ_le_of_lt hj)
      rw [abs_of_nonpos (by linarith)]; linarith

/-- Every robot direction has absolute value `1`: `robotDir 0 = 1` (robot `0` walks along `+x`) and `robotDir 1 = -1` (robot `1` walks along `-x`). -/
lemma abs_robotDir (i : Fin 2) : |robotDir i| = 1 := by
  rcases robotDir_cases i with h | h <;> rw [h] <;> norm_num

/-- The plan of the excursion strategy, with the unit `sc w` and the last excursion `K w`. -/
noncomputable def exPlan (sc : MTInstance → ℝ) (K : MTInstance → ℕ) (w : MTInstance)
    (i : Fin 2) (t : ℝ) : ℝ :=
  if t ≤ exEnd (sc w) (K w + 1) then robotDir i * exPos (sc w) t
  else side w * (t - exEnd (sc w) (K w + 1))

/-- Its common walk. -/
noncomputable def exBase (sc : MTInstance → ℝ) (w : MTInstance) (i : Fin 2) (t : ℝ) : ℝ :=
  robotDir i * exPos (sc w) t

/-- Its claimed ratio. -/
noncomputable def exRatio (sc : MTInstance → ℝ) (K : MTInstance → ℕ) (w : MTInstance) : ℝ :=
  (exEnd (sc w) (K w + 1) + w.d) / w.d

/-- **The excursion strategy captures every target moving away within `exRatio`**, for two
robots on the line, as soon as the robot on the target's side meets it during excursion `K`. -/
theorem excursion_claim (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (sc : MTInstance → ℝ) (K : MTInstance → ℕ)
    (hsc : ∀ w, WellFormed axes w → 0 < sc w)
    (hknown : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → sc w = sc w')
    (hcatch : ∀ w, WellFormed axes w →
      w.d + w.u * exEnd (sc w) (K w) ≤
        (1 - w.u) * ((exEnd (sc w) (K w + 1) - exEnd (sc w) (K w)) / 2))
    (D : (assemble axes goal).World → Prop) (f : (assemble axes goal).World → ℝ)
    (hex : ∃ w : (assemble axes goal).World, D w)
    (hT : ∀ w : (assemble axes goal).World, D w → exRatio sc K w.1 ≤ f w) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite D f := by
  have hrk : RobotsOk axes.robots 2 := by rw [hrob]; rfl
  have hwf : ∀ w, WellFormed axes w → w.m = 2 ∧ w.ray < 2 ∧ 0 < w.d ∧ 0 ≤ w.u ∧ w.u < 1 ∧
      w.toward = false ∧ w.k = 2 := by
    intro w hw
    obtain ⟨hm, hr, hd, hu⟩ := wf_line hdom hw
    have ht := away_of_wf hdir hw
    have hk := hw.1
    rw [hrob] at hk
    exact ⟨hm, hr, hd, hu, hw.2.2.2.2.2 ht, ht, hk⟩
  -- the meeting time of the robot on the target's side, during excursion `K`
  have hleg : ∀ w, WellFormed axes w →
      let t₁ := (w.d + exEnd (sc w) (K w)) / (1 - w.u)
      exEnd (sc w) (K w) ≤ t₁ ∧
        t₁ ≤ exEnd (sc w) (K w) + (exEnd (sc w) (K w + 1) - exEnd (sc w) (K w)) / 2 ∧
        t₁ ≤ exEnd (sc w) (K w + 1) := by
    intro w hw
    obtain ⟨-, -, hd, hu, hu1, -, -⟩ := hwf w hw
    have hc := (hsc w hw).le
    have hv : 0 < 1 - w.u := by linarith
    have hE := exEnd_nonneg hc (K w)
    have hk := exEnd_mono hc (Nat.le_succ (K w))
    have hc' := hcatch w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hv]; nlinarith
    · rw [div_le_iff₀ hv]; nlinarith
    · have : (w.d + exEnd (sc w) (K w)) / (1 - w.u) ≤
          exEnd (sc w) (K w) + (exEnd (sc w) (K w + 1) - exEnd (sc w) (K w)) / 2 := by
        rw [div_le_iff₀ hv]; nlinarith
      linarith
  have hadm : Admissible axes (lineTwo ∅ (exPlan sc K) (exRatio sc K)) := by
    refine lineTwo_admissible axes ∅ (exPlan sc K) _ hrk hdom ?_ ?_ (exBase sc) ?_ ?_
    · intro w hw i
      have hD := exEnd_nonneg (hsc w hw).le (K w + 1)
      unfold exPlan
      rw [ite_eq_left hD, exPos_zero, mul_zero]
    · intro w hw i s t hs hst
      exact lip_glue (b := 0) (a := exEnd (sc w) (K w + 1))
        (f := fun t => robotDir i * exPos (sc w) t)
        (g := fun t => side w * (t - exEnd (sc w) (K w + 1)))
        (fun s t _ hst _ => by
          show |robotDir i * exPos (sc w) t - robotDir i * exPos (sc w) s| ≤ t - s
          rw [← mul_sub, abs_mul, abs_robotDir, one_mul]
          exact (exPos_lip _ s t).trans (le_of_eq (abs_of_nonneg (by linarith))))
        (fun s t _ hst => lip_lin (f := fun t => side w * (t - exEnd (sc w) (K w + 1)))
          (side w) (le_of_eq (abs_side w)) (fun s t => by ring) s t hst)
        (by show robotDir i * exPos (sc w) _ = side w * (_ - _); rw [exPos_end]; ring)
        s t hs hst
    · intro w w' hw hw' hsame
      funext i t
      show robotDir i * exPos (sc w) t = robotDir i * exPos (sc w') t
      rw [hknown w w' hw hw' hsame]
    · intro w hw i s _
      by_cases hs : s ≤ exEnd (sc w) (K w + 1)
      · left
        unfold exPlan exBase
        rw [ite_eq_left hs]
      · right
        push Not at hs
        obtain ⟨-, -, hd, hu, hu1, ht, -⟩ := hwf w hw
        obtain ⟨h1, h2, h3⟩ := hleg w hw
        have hc := (hsc w hw).le
        have hE := exEnd_nonneg hc (K w)
        have hv : (1 - w.u) ≠ 0 := by linarith
        refine ⟨finderIdx w, (w.d + exEnd (sc w) (K w)) / (1 - w.u), hE.trans h1,
          h3.trans hs.le, learns_of_faceToFace _
            (Or.inr ⟨exEnd (sc w) (K w + 1), h3, hs.le, ?_⟩) (h3.trans hs.le), ?_⟩
        · show (!₂[exPlan sc K w (finderIdx w) (exEnd (sc w) (K w + 1)), 0] :
              EuclideanSpace ℝ (Fin 2)) = !₂[exPlan sc K w i (exEnd (sc w) (K w + 1)), 0]
          unfold exPlan
          rw [ite_eq_left le_rfl, ite_eq_left le_rfl, exPos_end, mul_zero, mul_zero]
        · unfold exPlan
          rw [ite_eq_left h3, exPos_leg hc (K w) h1 h2, robotDir_finderIdx, sgnSpeed_away ht]
          congr 1
          field_simp
          ring
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hD⟩ := hex
    exact ⟨w, (hwf w.1 w.2).2.2.2.2.2.2, hD⟩
  rintro ⟨w, hw⟩ _ hD
  obtain ⟨hm, hr, hd, hu, hu1, ht, -⟩ := hwf w hw
  have hc := (hsc w hw).le
  have hv : 0 < 1 - w.u := by linarith
  have hE := exEnd_nonneg hc (K w + 1)
  have hgt : exEnd (sc w) (K w + 1) < (exEnd (sc w) (K w + 1) + w.d) / (1 - w.u) := by
    rw [lt_div_iff₀ hv]; nlinarith
  refine ⟨⟨(exEnd (sc w) (K w + 1) + w.d) / (1 - w.u), by positivity, ?_,
      lineTwo_captured hm hr (fun i => ?_)⟩, hT ⟨w, hw⟩ hD⟩
  · show (exEnd (sc w) (K w + 1) + w.d) / (1 - w.u) ≤ exRatio sc K w * optTime w
    rw [exRatio, optTime_away ht]
    apply le_of_eq
    field_simp
  · unfold exPlan
    rw [ite_eq_right (not_le.2 hgt), sgnSpeed_away ht]
    congr 1
    field_simp
    ring

/-- `M⁴ ≤ 81 · max 1 (M⁸ log² M)` for `M ≥ 1`. -/
lemma pow_four_le_log (M : ℝ) (hM : 1 ≤ M) : M ^ 4 ≤ 81 * max 1 (M ^ 8 * Real.log M ^ 2) := by
  have hmax := le_max_right 1 (M ^ 8 * Real.log M ^ 2)
  have hone := le_max_left 1 (M ^ 8 * Real.log M ^ 2)
  by_cases h : M ≤ 3
  · have : M ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (by linarith) h 4
    nlinarith
  · push Not at h
    have hl : 1 ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h8 : M ^ 4 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
    have hl2 : 1 ≤ Real.log M ^ 2 := by nlinarith
    have : M ^ 8 ≤ M ^ 8 * Real.log M ^ 2 := by
      have := pow_pos (by linarith : (0 : ℝ) < M) 8
      nlinarith
    nlinarith

/-- `N⁴ ≤ 27⁴ · max 1 (N^(16/3) log N (log log N)^(3/2))` for `N ≥ 1`. -/
lemma pow_four_le_loglog (N : ℝ) (hN : 1 ≤ N) :
    N ^ 4 ≤ 27 ^ 4 * max 1 (N ^ ((16 : ℝ) / 3) * Real.log N *
      Real.log (Real.log N) ^ ((3 : ℝ) / 2)) := by
  have hmax := le_max_right 1 (N ^ ((16 : ℝ) / 3) * Real.log N *
      Real.log (Real.log N) ^ ((3 : ℝ) / 2))
  have hone := le_max_left 1 (N ^ ((16 : ℝ) / 3) * Real.log N *
      Real.log (Real.log N) ^ ((3 : ℝ) / 2))
  by_cases h : N ≤ 27
  · have : N ^ 4 ≤ 27 ^ 4 := pow_le_pow_left₀ (by linarith) h 4
    nlinarith
  · push Not at h
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hee : Real.exp (Real.exp 1) ≤ 27 := by
      calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.2 he1
        _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
        _ = 27 := by norm_num
    have hl : Real.exp 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    have hl1 : 1 ≤ Real.log N := le_trans (by
      have := Real.add_one_le_exp (1 : ℝ); linarith) hl
    have hll : 1 ≤ Real.log (Real.log N) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hl
    have hr : 1 ≤ Real.log (Real.log N) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hll (by norm_num)
    have h4 : N ^ (4 : ℕ) ≤ N ^ ((16 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hpos : 0 ≤ N ^ ((16 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    have hA : N ^ 4 ≤ N ^ ((16 : ℝ) / 3) * Real.log N := by nlinarith
    have hB : N ^ ((16 : ℝ) / 3) * Real.log N ≤
        N ^ ((16 : ℝ) / 3) * Real.log N * Real.log (Real.log N) ^ ((3 : ℝ) / 2) := by
      have : 0 ≤ N ^ ((16 : ℝ) / 3) * Real.log N := by positivity
      nlinarith
    nlinarith

/-- The catch condition when the robots know `d` (unit `c = d`): `a ≥ 2M + 2`. -/
lemma catch_dist {d u a : ℝ} (hd : 0 < d) (_hu : 0 ≤ u) (hu1 : u < 1)
    (ha : 2 * (1 / (1 - u)) + 2 ≤ a) :
    d + u * (d * (a - 2)) ≤ (1 - u) * ((d * (a ^ 2 - 2) - d * (a - 2)) / 2) := by
  have hv : 0 < 1 - u := by linarith
  have e : (1 - u) * (1 / (1 - u)) = 1 := by field_simp
  have h2 : 2 ≤ a := by have : 0 ≤ 2 * (1 / (1 - u)) := by positivity
                        linarith
  have h1 : 2 + 2 * (1 - u) ≤ (1 - u) * a := by
    have := mul_le_mul_of_nonneg_left ha hv.le
    linarith
  have core : 2 + 2 * u * (a - 2) ≤ (1 - u) * (a ^ 2 - a) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a)]
  have key := mul_le_mul_of_nonneg_left core hd.le
  nlinarith [key]

/-- The catch condition when the robots know nothing (unit `1`): `a ≥ 4 max(d, M) + 1`. -/
lemma catch_none {d u a : ℝ} (hd : 1 ≤ d) (_hu : 0 ≤ u) (hu1 : u < 1)
    (ha : 4 * max d (1 / (1 - u)) + 1 ≤ a) :
    d + u * (1 * (a - 2)) ≤ (1 - u) * ((1 * (a ^ 2 - 2) - 1 * (a - 2)) / 2) := by
  have hv : 0 < 1 - u := by linarith
  have e : (1 - u) * (1 / (1 - u)) = 1 := by field_simp
  have hdN := le_max_left d (1 / (1 - u))
  have hMN := le_max_right d (1 / (1 - u))
  have hvN : 1 ≤ (1 - u) * max d (1 / (1 - u)) := by
    have := mul_le_mul_of_nonneg_left hMN hv.le
    linarith
  have h4 : 4 * max d (1 / (1 - u)) ≤ a - 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hint1 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hv.le ha0)
  have hint2 := mul_le_mul_of_nonneg_left hvN (by linarith : (0 : ℝ) ≤ 4 * a)
  have hint3 : u * (a - 2) ≤ a - 2 := mul_le_of_le_one_left (by linarith) (by linarith)
  nlinarith

/-- The robot on the target's side meets it on the way out of excursion `k` (unit `c`). -/
def CatchAt (c : ℝ) (w : MTInstance) (k : ℕ) : Prop :=
  w.d + w.u * exEnd c k ≤ (1 - w.u) * ((exEnd c (k + 1) - exEnd c k) / 2)

open Classical in
/-- **The first excursion in which the robot on the target's side meets it**: the robots go
back to the origin at its end, where the other robot learns the side.  (This needs neither
`u` nor `d`: the robot that met the target knows it.) -/
noncomputable def kFirst (sc : MTInstance → ℝ) (w : MTInstance) : ℕ :=
  if h : ∃ k, CatchAt (sc w) w k then Nat.find h else 0

/-- `kFirst sc w` is the first excursion in which the robot on the target's side meets the target, relative to the unit `sc w`: if some excursion `k` satisfies `CatchAt (sc w) w k` (the target is within reach on the way out of excursion `k`), then `kFirst sc w` itself satisfies `CatchAt`, and `kFirst sc w ≤ k`. The hypothesis `hk` supplies the existence needed to take the least such index. -/
lemma kFirst_spec {sc : MTInstance → ℝ} {w : MTInstance} {k : ℕ} (hk : CatchAt (sc w) w k) :
    CatchAt (sc w) w (kFirst sc w) ∧ kFirst sc w ≤ k := by
  classical
  have h : ∃ k, CatchAt (sc w) w k := ⟨k, hk⟩
  unfold kFirst
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h, Nat.find_min' h hk⟩

/-- A bound on the last excursion when the robots know `d`: the first `k` with
`a_k ≥ 2M + 2`. -/
noncomputable def kDist (w : MTInstance) : ℕ :=
  Nat.find (exists_aSeq_ge (2 * (1 / (1 - w.u)) + 2))

/-- A bound on the last excursion when the robots know nothing: the first `k` with
`a_k ≥ 4 max(d, M) + 1`. -/
noncomputable def kNone (w : MTInstance) : ℕ :=
  Nat.find (exists_aSeq_ge (4 * max w.d (1 / (1 - w.u)) + 1))

/-- **The ratio `O(M⁸ log² M)`, `M = 1/(1-u)`** (indeed `O(M⁴)`): two robots that know `d`
(any communication), a target moving away [Jawhar2026Linear, Algorithm 8, for the bound]. -/
theorem away_distance_excursion_upper (axes : MTAxes) (goal : MTGoal)
    (hrob : axes.robots = .two) (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hkn : knowsDistance axes.knowledge = true) :
    ∃ C : ℝ, RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => C * max 1 ((((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))
        ^ 8) * (Real.log (((1 : ℝ) / ((1 : ℝ) -
          ((assemble axes goal).realParam .targetSpeed w)))) ^ 2))) := by
  have hcat : ∀ w, WellFormed axes w → CatchAt w.d w (kDist w) := by
    intro w hw
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    have ha := Nat.find_spec (exists_aSeq_ge (2 * (1 / (1 - w.u)) + 2))
    unfold CatchAt
    simp only [exEnd, aSeq_succ]
    exact catch_dist hd hu hu1 ha
  refine ⟨256 * 81, excursion_claim axes goal hrob hdom hdir (fun w => w.d)
    (kFirst (fun w => w.d)) ?_ ?_ ?_ _ _ ?_ ?_⟩
  · intro w hw; exact (wf_line hdom hw).2.2.1
  · intro w w' _ _ hsame; exact hsame.2.2.1 hkn
  · intro w hw
    exact (kFirst_spec (sc := fun w => w.d) (hcat w hw)).1
  · obtain ⟨w, hw, -⟩ := exists_line_instance axes 2 (by rw [hrob]; rfl) hdom
    exact ⟨⟨w, hw⟩, trivial⟩
  · rintro ⟨w, hw⟩ _
    obtain ⟨-, -, hd, hu⟩ := wf_line hdom hw
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    have hv : 0 < 1 - w.u := by linarith
    show (exEnd w.d (kFirst (fun w => w.d) w + 1) + w.d) / w.d ≤
      256 * 81 * max 1 ((1 / (1 - w.u)) ^ 8 * Real.log (1 / (1 - w.u)) ^ 2)
    have hM : 1 ≤ 1 / (1 - w.u) := by rw [le_div_iff₀ hv]; linarith
    have hr : (exEnd w.d (kFirst (fun w => w.d) w + 1) + w.d) / w.d =
        aSeq (kFirst (fun w => w.d) w) ^ 2 - 1 := by
      rw [exEnd, aSeq_succ]; field_simp; ring
    have ha := aSeq_find_le (2 * (1 / (1 - w.u)) + 2) (by linarith)
    change aSeq (kDist w) ≤ _ at ha
    have hle := aSeq_mono (kFirst_spec (sc := fun w => w.d) (hcat w hw)).2
    have h2 := two_le_aSeq (kFirst (fun w => w.d) w)
    have hb : aSeq (kFirst (fun w => w.d) w) ≤ 16 * (1 / (1 - w.u)) ^ 2 :=
      hle.trans (ha.trans (by nlinarith))
    have hb2 : aSeq (kFirst (fun w => w.d) w) ^ 2 ≤ (16 * (1 / (1 - w.u)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hb 2
    have hP := pow_four_le_log (1 / (1 - w.u)) hM
    rw [hr]
    nlinarith

/-- **The ratio `1 + O(N^(16/3) log N (log log N)^(3/2))`, `N = max(d, 1/(1-u))`** (indeed
`O(N⁴)`): two robots that know nothing (any communication), a target moving away
[Jawhar2025Linear, Algorithm 6, for the bound]. -/
theorem away_none_excursion_upper (axes : MTAxes) (goal : MTGoal)
    (hrob : axes.robots = .two) (hdom : axes.domain = .line) (hdir : axes.direction = .away) :
    ∃ C : ℝ, RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => (1 : ℝ) + C * max 1 ((((max ((assemble axes goal).realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))) ^
            (((16 : ℝ) / (3 : ℝ)) : ℝ)) *
          Real.log ((max ((assemble axes goal).realParam .targetDist w)
            ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))))) *
        (Real.log (Real.log ((max ((assemble axes goal).realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w))))))) ^
            (((3 : ℝ) / (2 : ℝ)) : ℝ))) := by
  have hcat : ∀ w, WellFormed axes w → CatchAt 1 w (kNone w) := by
    intro w hw
    have hd := hw.2.2.2.1
    have hu := hw.2.2.2.2.1
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    have ha := Nat.find_spec (exists_aSeq_ge (4 * max w.d (1 / (1 - w.u)) + 1))
    unfold CatchAt
    simp only [exEnd, aSeq_succ]
    exact catch_none hd hu hu1 ha
  refine ⟨625 * 27 ^ 4, excursion_claim axes goal hrob hdom hdir (fun _ => 1)
    (kFirst (fun _ => 1)) ?_ ?_ ?_ _ _ ?_ ?_⟩
  · intro _ _; norm_num
  · intro _ _ _ _ _; rfl
  · intro w hw
    exact (kFirst_spec (sc := fun _ => 1) (hcat w hw)).1
  · obtain ⟨w, hw, -⟩ := exists_line_instance axes 2 (by rw [hrob]; rfl) hdom
    exact ⟨⟨w, hw⟩, trivial⟩
  · rintro ⟨w, hw⟩ _
    have hd := hw.2.2.2.1
    have hu := hw.2.2.2.2.1
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    have hv : 0 < 1 - w.u := by linarith
    show (exEnd 1 (kFirst (fun _ => 1) w + 1) + w.d) / w.d ≤ 1 + 625 * 27 ^ 4 *
      max 1 (max w.d (1 / (1 - w.u)) ^ ((16 : ℝ) / 3) * Real.log (max w.d (1 / (1 - w.u))) *
        Real.log (Real.log (max w.d (1 / (1 - w.u)))) ^ ((3 : ℝ) / 2))
    have hN : 1 ≤ max w.d (1 / (1 - w.u)) := hd.trans (le_max_left _ _)
    have hr : (exEnd 1 (kFirst (fun _ => 1) w + 1) + w.d) / w.d =
        (aSeq (kFirst (fun _ => 1) w) ^ 2 - 2) / w.d + 1 := by
      rw [exEnd, aSeq_succ]; field_simp
    have ha := aSeq_find_le (4 * max w.d (1 / (1 - w.u)) + 1) (by linarith)
    change aSeq (kNone w) ≤ _ at ha
    have hle := aSeq_mono (kFirst_spec (sc := fun _ => 1) (hcat w hw)).2
    have h2 := two_le_aSeq (kFirst (fun _ => 1) w)
    have hdiv : (aSeq (kFirst (fun _ => 1) w) ^ 2 - 2) / w.d ≤
        aSeq (kFirst (fun _ => 1) w) ^ 2 - 2 :=
      div_le_self (by nlinarith) hd
    have hb : aSeq (kFirst (fun _ => 1) w) ≤ 25 * max w.d (1 / (1 - w.u)) ^ 2 :=
      hle.trans (ha.trans (by nlinarith))
    have hb2 : aSeq (kFirst (fun _ => 1) w) ^ 2 ≤ (25 * max w.d (1 / (1 - w.u)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hb 2
    have hP := pow_four_le_loglog (max w.d (1 / (1 - w.u))) hN
    have hm := le_max_left 1 (max w.d (1 / (1 - w.u)) ^ ((16 : ℝ) / 3) *
      Real.log (max w.d (1 / (1 - w.u))) *
        Real.log (Real.log (max w.d (1 / (1 - w.u)))) ^ ((3 : ℝ) / 2))
    rw [hr]
    nlinarith

/-! ## One robot, a target moving away at a known speed: the zigzag [Alpern2003Theory]

Excursion `k` of the robot is on the side `(-1)^k`, from the origin out to `q^k` and back,
`q = 2(1+u)/(1-u)`; it runs between the ends `E_k = 2(q^k - 1)/(q - 1)` and `E_{k+1}`.  The
robot does not react to the target.  The first excursion `k` on the target's side on whose
way out the robot meets it gives the capture time `(d + E_k)/(1-u)`; if `k ≥ 2`, the target
escaped excursion `k - 2` (`d + u E_{k-2} > (1-u) q^{k-2}`), which gives
`E_k ≤ ((3+u)²/(1-u)² - 1) d`: the ratio `(3+u)²/(1-u)²`. -/

/-- The index of the excursion at the time `t`, for the ends `E`. -/
noncomputable def endIdx (E : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, t < E (k + 1) then Nat.find h else 0

section ends

variable {E : ℕ → ℝ} (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1))
include hunb

/-- Under unboundedness `hunb : ∀ x, ∃ k, x < E (k + 1)`, the excursion index `endIdx E t` of time `t` is the first index whose next end exceeds `t`: `t < E (endIdx E t + 1)`. The hypothesis `hunb` at `t` guarantees such an index exists. -/
lemma endIdx_lt (t : ℝ) : t < E (endIdx E t + 1) := by
  classical
  unfold endIdx
  rw [dite_eq_left (hunb t)]
  exact Nat.find_spec (hunb t)

/-- Minimality of `endIdx`: if `t < E (k + 1)` for some index `k`, then `endIdx E t ≤ k`, since `endIdx E t` is the first index whose next end exceeds `t`. Unboundedness `hunb` guarantees that first index exists. -/
lemma endIdx_le {t : ℝ} {k : ℕ} (h : t < E (k + 1)) : endIdx E t ≤ k := by
  classical
  unfold endIdx
  rw [dite_eq_left (hunb t)]
  exact Nat.find_min' (hunb t) h

/-- The excursion index `endIdx E t` does not overshoot time `t`: under unboundedness `hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)` (from the enclosing section), `hE0 : E 0 = 0`, and `ht : 0 ≤ t`, the current excursion has started by `t`, i.e. `E (endIdx E t) ≤ t`. -/
lemma endIdx_ge (hE0 : E 0 = 0) {t : ℝ} (ht : 0 ≤ t) : E (endIdx E t) ≤ t := by
  classical
  rcases Nat.eq_zero_or_pos (endIdx E t) with h | h
  · rw [h, hE0]; exact ht
  · have hmin : ¬ t < E (endIdx E t - 1 + 1) := by
      unfold endIdx
      rw [dite_eq_left (hunb t)]
      apply Nat.find_min (hunb t)
      have : endIdx E t = Nat.find (hunb t) := by unfold endIdx; rw [dite_eq_left (hunb t)]
      omega
    have he : endIdx E t - 1 + 1 = endIdx E t := by omega
    rw [he] at hmin
    exact not_lt.1 hmin

/-- Pinning the excursion index: under unboundedness `hunb` (from the enclosing section), if `hmono : Monotone E`, `h1 : E k ≤ t`, and `h2 : t < E (k + 1)`, then `t` lies in excursion `k`, so `endIdx E t = k`. -/
lemma endIdx_eq (hmono : Monotone E) {t : ℝ} {k : ℕ} (h1 : E k ≤ t) (h2 : t < E (k + 1)) :
    endIdx E t = k := by
  apply le_antisymm (endIdx_le hunb h2)
  by_contra hlt
  push Not at hlt
  have := hmono (Nat.succ_le_of_lt hlt)
  have := endIdx_lt hunb t
  linarith

end ends

/-- On the way out of excursion `k`, the distance to the nearest end is the time since its
start (any monotone ends). -/
lemma infDist_leg {E : ℕ → ℝ} (hmono : Monotone E) (k : ℕ) {t : ℝ} (h1 : E k ≤ t)
    (h2 : t ≤ E k + (E (k + 1) - E k) / 2) : Metric.infDist t (Set.range E) = t - E k := by
  exact MobilityMatters.Survey.MovingTargetSearch.Shared.infDist_leg_of_monotone hmono k h1 h2

/-- The zigzag: excursion `k` on the side `(-1)^k`. -/
noncomputable def zzPos (E : ℕ → ℝ) (t : ℝ) : ℝ :=
  (-1) ^ (endIdx E t) * Metric.infDist t (Set.range E)

/-- The zigzag `zzPos E` moves at unit speed on `0 ≤ s ≤ t`: `|zzPos E t - zzPos E s| ≤ t - s`. The hypotheses are `hE0 : E 0 = 0`, `hmono : Monotone E`, unboundedness `hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)`, `hs : 0 ≤ s`, and `hst : s ≤ t`. -/
lemma zzPos_lip {E : ℕ → ℝ} (hE0 : E 0 = 0) (hmono : Monotone E)
    (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |zzPos E t - zzPos E s| ≤ t - s := by
  have hij : endIdx E s ≤ endIdx E t := endIdx_le hunb (lt_of_le_of_lt hst (endIdx_lt hunb t))
  have hlipD : |Metric.infDist t (Set.range E) - Metric.infDist s (Set.range E)| ≤ t - s := by
    have := (Metric.lipschitz_infDist_pt (Set.range E)).dist_le_mul t s
    have h' : |Metric.infDist t (Set.range E) - Metric.infDist s (Set.range E)| ≤ |t - s| := by
      simpa [Real.dist_eq] using this
    exact h'.trans (le_of_eq (abs_of_nonneg (by linarith)))
  rcases eq_or_lt_of_le hij with h | h
  · unfold zzPos
    rw [h, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact hlipD
  · unfold zzPos
    have h1 := endIdx_ge hunb hE0 (hs.trans hst)
    have h2 := endIdx_lt hunb s
    have h3 := hmono (Nat.succ_le_of_lt h)
    have hbt : Metric.infDist t (Set.range E) ≤ t - E (endIdx E t) := by
      have := Metric.infDist_le_dist_of_mem (x := t) (Set.mem_range_self (f := E) (endIdx E t))
      rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at this
    have hbs : Metric.infDist s (Set.range E) ≤ E (endIdx E s + 1) - s := by
      have := Metric.infDist_le_dist_of_mem (x := s)
        (Set.mem_range_self (f := E) (endIdx E s + 1))
      rwa [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at this
    calc |(-1) ^ endIdx E t * Metric.infDist t (Set.range E) -
          (-1) ^ endIdx E s * Metric.infDist s (Set.range E)|
        ≤ |(-1) ^ endIdx E t * Metric.infDist t (Set.range E)| +
          |(-1) ^ endIdx E s * Metric.infDist s (Set.range E)| := abs_sub _ _
      _ = Metric.infDist t (Set.range E) + Metric.infDist s (Set.range E) := by
          rw [abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, one_mul, one_mul,
            abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
      _ ≤ t - s := by linarith

/-- The expansion factor `q = 2(1+u)/(1-u)`. -/
noncomputable def zzQ (u : ℝ) : ℝ := 2 * (1 + u) / (1 - u)

/-- The ends `E_k = 2(q^k - 1)/(q - 1)`. -/
noncomputable def zzEnd (u : ℝ) (k : ℕ) : ℝ := 2 * (zzQ u ^ k - 1) / (zzQ u - 1)

section zigzag

variable {u : ℝ} (hu : -1 / 3 < u) (hu1 : u < 1)
include hu hu1

/-- The expansion factor `zzQ u = 2 * (1 + u) / (1 - u)` exceeds `1` when `-1 / 3 < u` (`hu`) and `u < 1` (`hu1`), both from the enclosing section. -/
lemma zzQ_gt : 1 < zzQ u := by
  unfold zzQ; rw [lt_div_iff₀ (by linarith)]; linarith

omit hu in
/-- The shifted expansion factor satisfies `zzQ u - 1 = (1 + 3 * u) / (1 - u)`. Only `hu1 : u < 1` (from the enclosing section) is needed, since `1 - u ≠ 0`; the lower bound `hu` is omitted. -/
lemma zzQ_sub : zzQ u - 1 = (1 + 3 * u) / (1 - u) := by
  have hv : 1 - u ≠ 0 := by linarith
  unfold zzQ; field_simp; ring

omit hu hu1 in
/-- The first end is the origin: `zzEnd u 0 = 0`. No hypotheses on `u` are needed (`hu` and `hu1` are omitted). -/
lemma zzEnd_zero : zzEnd u 0 = 0 := by simp [zzEnd]

/-- The second end is `2`: `zzEnd u 1 = 2`, under `-1 / 3 < u` (`hu`) and `u < 1` (`hu1`) from the enclosing section. -/
lemma zzEnd_one : zzEnd u 1 = 2 := by
  have := zzQ_gt hu hu1
  have h : zzQ u - 1 ≠ 0 := by linarith
  unfold zzEnd; field_simp

/-- Consecutive ends differ by one excursion: `zzEnd u (k + 1) - zzEnd u k = 2 * zzQ u ^ k`, under `-1 / 3 < u` (`hu`) and `u < 1` (`hu1`) from the enclosing section. -/
lemma zzEnd_succ (k : ℕ) : zzEnd u (k + 1) - zzEnd u k = 2 * zzQ u ^ k := by
  have := zzQ_gt hu hu1
  have h : zzQ u - 1 ≠ 0 := by linarith
  unfold zzEnd; field_simp; ring

/-- The ends `zzEnd u` are monotone in the excursion index `k`, under `-1 / 3 < u` (`hu`) and `u < 1` (`hu1`) from the enclosing section. -/
lemma zzEnd_mono : Monotone (zzEnd u) := by
  apply monotone_nat_of_le_succ
  intro k
  have := zzEnd_succ hu hu1 k
  have := pow_pos (lt_trans one_pos (zzQ_gt hu hu1)) k
  linarith

/-- The ends `zzEnd u` are unbounded: for every real `x` there is an excursion index `k` with `x < zzEnd u (k + 1)`, under `-1 / 3 < u` (`hu`) and `u < 1` (`hu1`) from the enclosing section. -/
lemma zzEnd_unb : ∀ x : ℝ, ∃ k, x < zzEnd u (k + 1) := by
  intro x
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / 2) (zzQ_gt hu hu1)
  refine ⟨n, ?_⟩
  have h1 := zzEnd_succ hu hu1 n
  have h0 : 0 ≤ zzEnd u n := by
    rw [← zzEnd_zero (u := u)]; exact zzEnd_mono hu hu1 (Nat.zero_le n)
  linarith

/-- The key inequality: `E_k ≤ ((3+u)²/(1-u)² - 1) ((1-u) q^{k-2} - u E_{k-2})`, written
with `p = q^{k-2}`. -/
lemma zz_key (p : ℝ) :
    2 * (zzQ u ^ 2 * p - 1) / (zzQ u - 1) ≤
      ((3 + u) ^ 2 / (1 - u) ^ 2 - 1) * ((1 - u) * p - u * (2 * (p - 1) / (zzQ u - 1))) := by
  have hv : 0 < 1 - u := by linarith
  rw [zzQ_sub hu1, show zzQ u = 2 * (1 + u) / (1 - u) from rfl]
  have h3 : 0 < 1 + 3 * u := by linarith
  rw [← sub_nonneg]
  have : ((3 + u) ^ 2 / (1 - u) ^ 2 - 1) *
        ((1 - u) * p - u * (2 * (p - 1) / ((1 + 3 * u) / (1 - u)))) -
      2 * ((2 * (1 + u) / (1 - u)) ^ 2 * p - 1) / ((1 + 3 * u) / (1 - u)) =
      2 * (1 + 3 * u) / (1 - u) := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (by linarith) hv.le

/-- The second key inequality (used once the target has crossed the origin):
`(1-u) E_k ≤ (3+u)²/(1-u)² · ((1-u) q^{k-2} - u E_{k-2})`, with `p = q^{k-2} ≥ 0`. -/
lemma zz_key2 (p : ℝ) (hp : 0 ≤ p) :
    (1 - u) * (2 * (zzQ u ^ 2 * p - 1) / (zzQ u - 1)) ≤
      (3 + u) ^ 2 / (1 - u) ^ 2 * ((1 - u) * p - u * (2 * (p - 1) / (zzQ u - 1))) := by
  have hv : 0 < 1 - u := by linarith
  rw [zzQ_sub hu1, show zzQ u = 2 * (1 + u) / (1 - u) from rfl]
  have h3 : 0 < 1 + 3 * u := by linarith
  rw [← sub_nonneg]
  have : (3 + u) ^ 2 / (1 - u) ^ 2 *
        ((1 - u) * p - u * (2 * (p - 1) / ((1 + 3 * u) / (1 - u)))) -
      (1 - u) * (2 * ((2 * (1 + u) / (1 - u)) ^ 2 * p - 1) / ((1 + 3 * u) / (1 - u))) =
      (1 + 3 * u) * (p * (1 + u) + 2) / (1 - u) := by
    field_simp
    ring
  rw [this]
  apply div_nonneg _ hv.le
  apply mul_nonneg h3.le
  nlinarith

/-- The catching margin: `(1-u) p - u · 2(p - 1)/(q - 1) = c p + 2u/(q-1)`,
`c = (1-u)(1+u)/(1+3u)`. -/
lemma zz_margin (p : ℝ) :
    (1 - u) * p - u * (2 * (p - 1) / (zzQ u - 1)) =
      (1 - u) * (1 + u) / (1 + 3 * u) * p + 2 * u / (zzQ u - 1) := by
  have hv : 0 < 1 - u := by linarith
  rw [zzQ_sub hu1]
  have h3 : 1 + 3 * u ≠ 0 := by linarith
  have hi : (1 + 3 * u) * (1 + 3 * u)⁻¹ = 1 := mul_inv_cancel₀ h3
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (-(1 - u) * p) * hi

end zigzag

/-- The zigzag meets every target moving away at the known speed `u` within the ratio
`(3+u)²/(1-u)²`. -/
lemma zz_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u) (hu1 : w.u < 1)
    (ht : w.toward = false) :
    ∃ t, 0 ≤ t ∧ t ≤ (3 + w.u) ^ 2 / (1 - w.u) ^ 2 * optTime w ∧
      zzPos (zzEnd w.u) t = side w * targetDist w t := by
  classical
  have hv : 0 < 1 - w.u := by linarith
  have hu' : -1 / 3 < w.u := by linarith
  have hq := zzQ_gt hu' hu1
  have hq0 : 0 < zzQ w.u := lt_trans one_pos hq
  have hmono := zzEnd_mono hu' hu1
  have hunb := zzEnd_unb hu' hu1
  have hE : ∀ k, zzEnd w.u k = 2 * (zzQ w.u ^ k - 1) / (zzQ w.u - 1) := fun k => rfl
  -- the catch condition on the way out of excursion `k`, on the target's side
  let C : ℕ → Prop := fun k => (-1) ^ k = side w ∧
    w.d + w.u * zzEnd w.u k ≤ (1 - w.u) * zzQ w.u ^ k
  have hc : 0 < (1 - w.u) * (1 + w.u) / (1 + 3 * w.u) := by
    have : 0 < 1 + 3 * w.u := by linarith
    have : 0 < 1 + w.u := by linarith
    positivity
  have hgood : ∀ k, w.d / ((1 - w.u) * (1 + w.u) / (1 + 3 * w.u)) ≤ zzQ w.u ^ k →
      w.d + w.u * zzEnd w.u k ≤ (1 - w.u) * zzQ w.u ^ k := by
    intro k hk
    have hm := zz_margin hu' hu1 (zzQ w.u ^ k)
    have hdp : w.d ≤ (1 - w.u) * (1 + w.u) / (1 + 3 * w.u) * zzQ w.u ^ k := by
      rwa [div_le_iff₀ hc, mul_comm] at hk
    have h2 : 0 ≤ 2 * w.u / (zzQ w.u - 1) := div_nonneg (by linarith) (by linarith)
    rw [hE k]
    linarith
  have hex : ∃ k, C k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (w.d / ((1 - w.u) * (1 + w.u) / (1 + 3 * w.u))) hq
    have hn1 : zzQ w.u ^ n ≤ zzQ w.u ^ (n + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ n)
    by_cases hp : (-1 : ℝ) ^ n = side w
    · exact ⟨n, hp, hgood n hn.le⟩
    · refine ⟨n + 1, ?_, hgood (n + 1) (hn.le.trans hn1)⟩
      rw [pow_succ]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rcases side_cases w with hs | hs <;>
        rw [h, hs] at hp ⊢ <;> first | exact absurd rfl hp | norm_num
  obtain ⟨hpar, hcat⟩ := Nat.find_spec hex
  set k := Nat.find hex with hk
  set t₁ := (w.d + zzEnd w.u k) / (1 - w.u) with ht₁
  have hE0 : 0 ≤ zzEnd w.u k := by
    rw [← zzEnd_zero (u := w.u)]; exact hmono (Nat.zero_le k)
  have hsucc := zzEnd_succ hu' hu1 k
  have hpk := pow_pos hq0 k
  have h1 : zzEnd w.u k ≤ t₁ := by
    rw [ht₁, le_div_iff₀ hv]; nlinarith
  have h2 : t₁ ≤ zzEnd w.u k + (zzEnd w.u (k + 1) - zzEnd w.u k) / 2 := by
    rw [hsucc, ht₁, div_le_iff₀ hv]; nlinarith
  have h3 : t₁ < zzEnd w.u (k + 1) := by linarith
  refine ⟨t₁, by linarith, ?_, ?_⟩
  · -- the ratio
    rw [optTime_away ht, ht₁]
    have hf : 9 ≤ (3 + w.u) ^ 2 / (1 - w.u) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have key : w.d + zzEnd w.u k ≤ (3 + w.u) ^ 2 / (1 - w.u) ^ 2 * w.d := by
      by_cases hk2 : k < 2
      · have hle : zzEnd w.u k ≤ 2 := by
          rw [← zzEnd_one hu' hu1]; exact hmono (by omega)
        nlinarith
      · push Not at hk2
        have hmin : ¬ C (k - 2) := Nat.find_min hex (by omega)
        have hpar' : (-1 : ℝ) ^ (k - 2) = side w := by
          rw [← hpar]
          have : k = (k - 2) + 2 := by omega
          conv_rhs => rw [this, pow_add]
          norm_num
        have hfail : (1 - w.u) * zzQ w.u ^ (k - 2) < w.d + w.u * zzEnd w.u (k - 2) := by
          by_contra hc'
          exact hmin ⟨hpar', not_lt.1 hc'⟩
        have hkey := zz_key hu' hu1 (zzQ w.u ^ (k - 2))
        have hEk : zzEnd w.u k = 2 * (zzQ w.u ^ 2 * zzQ w.u ^ (k - 2) - 1) / (zzQ w.u - 1) := by
          rw [hE k, ← pow_add, show 2 + (k - 2) = k by omega]
        have hEk2 : zzEnd w.u (k - 2) = 2 * (zzQ w.u ^ (k - 2) - 1) / (zzQ w.u - 1) := hE _
        rw [← hEk, ← hEk2] at hkey
        have hf1 : 0 ≤ (3 + w.u) ^ 2 / (1 - w.u) ^ 2 - 1 := by linarith
        have := mul_le_mul_of_nonneg_left hfail.le hf1
        nlinarith
    rw [div_le_iff₀ hv]
    have : (3 + w.u) ^ 2 / (1 - w.u) ^ 2 * (w.d / (1 - w.u)) * (1 - w.u) =
        (3 + w.u) ^ 2 / (1 - w.u) ^ 2 * w.d := by field_simp
    linarith
  · -- the meeting
    unfold zzPos
    rw [endIdx_eq hunb hmono h1 h3, infDist_leg hmono k h1 h2, hpar, targetDist_away ht]
    congr 1
    rw [ht₁]
    field_simp
    ring

/-- **The ratio `(3+u)²/(1-u)²`** [Alpern2003Theory]: one robot that knows the speed `u` of a
target moving away captures it within `(3+u)²/(1-u)²` times the optimal time (the zigzag of
expansion `2(1+u)/(1-u)`, non-adaptive). -/
theorem away_speed_zigzag_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => ((((3 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ 2) /
        (((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 2))) := by
  apply claimAt_of_plan axes goal k hk hdom (fun w t => zzPos (zzEnd w.u) t)
    (fun w => (3 + w.u) ^ 2 / (1 - w.u) ^ 2)
  · intro w hw
    have hu := hw.2.2.2.2.1
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    show zzPos (zzEnd w.u) 0 = 0
    unfold zzPos
    rw [Metric.infDist_zero_of_mem (show (0 : ℝ) ∈ Set.range (zzEnd w.u) from ⟨0, zzEnd_zero⟩),
      mul_zero]
  · intro w hw s t hs hst
    have hu := hw.2.2.2.2.1
    have hu1 := hw.2.2.2.2.2 (away_of_wf hdir hw)
    exact zzPos_lip zzEnd_zero (zzEnd_mono (by linarith) hu1) (zzEnd_unb (by linarith) hu1)
      s t hs hst
  · intro w w' _ _ hsame
    have hu : w.u = w'.u := hsame.2.2.2 hkn
    funext t
    simp only [hu]
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes k hk hdom
    exact ⟨⟨w, hw⟩, hwk, trivial⟩
  · rintro ⟨w, hw⟩ _
    have ht := away_of_wf hdir hw
    exact zz_meets hw.2.2.2.1 hw.2.2.2.2.1 (hw.2.2.2.2.2 ht) ht
  · intro _ _; exact le_rfl

/-! ## One robot, a target moving toward the origin at a known speed `u < 1/3`

The same zigzag with the signed speed `e = -u`: excursion `k` out to `q^k` on the side
`(-1)^k`, `q = 2(1-u)/(1+u)`.  Take the first `k` on the target's side whose tip is beyond the
target: `d ≤ (1+u) q^k + u E_k`.  If the target has not reached the origin by `E_k`
(`u E_k ≤ d`), the robot meets it on the way out at `(d + E_k)/(1+u)`, and the escape from
excursion `k - 2` bounds `E_k` (`zz_key`).  Otherwise it crossed the origin before `E_k`; the
robot is at the origin at `E_k` and the target on the other side, so they met before `E_k`
(intermediate values), and `zz_key2` bounds `E_k`.  The ratio is `(3-u)²/(1+u)²`. -/

/-- At an excursion end the zigzag is at the origin: `zzPos E (E k) = 0` for every index `k`, with no hypotheses on `E`. The distance from `E k` to the nearest end is `0`, so the sign `(-1) ^ (endIdx E (E k))` does not matter. -/
lemma zzPos_end {E : ℕ → ℝ} (k : ℕ) : zzPos E (E k) = 0 := by
  unfold zzPos
  rw [Metric.infDist_zero_of_mem (Set.mem_range_self (f := E) k), mul_zero]

/-- Meeting a target moving toward the origin: for an instance `w` with `hd : 1 ≤ w.d`, `hu : 0 ≤ w.u`, `hu3 : w.u < 1 / 3`, and `ht : w.toward = true`, the zigzag for the signed speed `-w.u`, namely `zzPos (zzEnd (-w.u))`, meets the target at some time `t` with `0 ≤ t`, `t ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * optTime w`, and `zzPos (zzEnd (-w.u)) t = side w * targetDist w t`. -/
lemma zz_meets_toward {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u) (hu3 : w.u < 1 / 3)
    (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ t ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * optTime w ∧
      zzPos (zzEnd (-w.u)) t = side w * targetDist w t := by
  classical
  have he : -1 / 3 < -w.u := by linarith
  have he1 : -w.u < 1 := by linarith
  have hv : 0 < 1 + w.u := by linarith
  have hq := zzQ_gt he he1
  have hq0 : 0 < zzQ (-w.u) := lt_trans one_pos hq
  have hmono := zzEnd_mono he he1
  have hunb := zzEnd_unb he he1
  have hE : ∀ k, zzEnd (-w.u) k = 2 * (zzQ (-w.u) ^ k - 1) / (zzQ (-w.u) - 1) := fun k => rfl
  have hf : (3 + -w.u) ^ 2 / (1 - -w.u) ^ 2 = (3 - w.u) ^ 2 / (1 + w.u) ^ 2 := by ring
  have hf3 : 3 ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [optTime_toward ht]
  simp only [targetDist_toward ht]
  -- the tip of excursion `k`, on the target's side, is beyond the target
  let C : ℕ → Prop := fun k => (-1) ^ k = side w ∧
    w.d ≤ (1 + w.u) * zzQ (-w.u) ^ k + w.u * zzEnd (-w.u) k
  have hex : ∃ k, C k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w.d / (1 + w.u)) hq
    have hn1 : zzQ (-w.u) ^ n ≤ zzQ (-w.u) ^ (n + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ n)
    have hgood : ∀ m, w.d / (1 + w.u) ≤ zzQ (-w.u) ^ m →
        w.d ≤ (1 + w.u) * zzQ (-w.u) ^ m + w.u * zzEnd (-w.u) m := by
      intro m hm
      rw [div_le_iff₀ hv] at hm
      have : 0 ≤ zzEnd (-w.u) m := by
        rw [← zzEnd_zero (u := -w.u)]; exact hmono (Nat.zero_le m)
      nlinarith
    by_cases hp : (-1 : ℝ) ^ n = side w
    · exact ⟨n, hp, hgood n hn.le⟩
    · refine ⟨n + 1, ?_, hgood (n + 1) (hn.le.trans hn1)⟩
      rw [pow_succ]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rcases side_cases w with hs | hs <;>
        rw [h, hs] at hp ⊢ <;> first | exact absurd rfl hp | norm_num
  obtain ⟨hpar, hcat⟩ := Nat.find_spec hex
  set k := Nat.find hex with hk
  have hE0 : 0 ≤ zzEnd (-w.u) k := by
    rw [← zzEnd_zero (u := -w.u)]; exact hmono (Nat.zero_le k)
  have hsucc := zzEnd_succ he he1 k
  have hpk := pow_pos hq0 k
  -- the escape from excursion `k - 2`, when `k ≥ 2`
  have hesc : 2 ≤ k → (1 - -w.u) * zzQ (-w.u) ^ (k - 2) -
      -w.u * (2 * (zzQ (-w.u) ^ (k - 2) - 1) / (zzQ (-w.u) - 1)) < w.d := by
    intro hk2
    have hmin : ¬ C (k - 2) := Nat.find_min hex (by omega)
    have hpar' : (-1 : ℝ) ^ (k - 2) = side w := by
      rw [← hpar]
      have : k = (k - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]
      norm_num
    have hfail : (1 + w.u) * zzQ (-w.u) ^ (k - 2) + w.u * zzEnd (-w.u) (k - 2) < w.d := by
      by_contra hc'
      exact hmin ⟨hpar', not_lt.1 hc'⟩
    rw [hE (k - 2)] at hfail
    linarith
  have hEk : 2 ≤ k → zzEnd (-w.u) k =
      2 * (zzQ (-w.u) ^ 2 * zzQ (-w.u) ^ (k - 2) - 1) / (zzQ (-w.u) - 1) := by
    intro hk2
    rw [hE k, ← pow_add, show 2 + (k - 2) = k by omega]
  have hp0 : 2 ≤ k → 0 ≤ zzQ (-w.u) ^ (k - 2) := fun _ => (pow_pos hq0 _).le
  by_cases hA : w.u * zzEnd (-w.u) k ≤ w.d
  · -- the robot meets the target on the way out of excursion `k`
    set t₁ := (w.d + zzEnd (-w.u) k) / (1 + w.u) with ht₁
    have h1 : zzEnd (-w.u) k ≤ t₁ := by rw [ht₁, le_div_iff₀ hv]; nlinarith
    have h2 : t₁ ≤ zzEnd (-w.u) k + (zzEnd (-w.u) (k + 1) - zzEnd (-w.u) k) / 2 := by
      rw [hsucc, ht₁, div_le_iff₀ hv]; nlinarith
    have h3 : t₁ < zzEnd (-w.u) (k + 1) := by linarith
    refine ⟨t₁, by linarith, ?_, ?_⟩
    · have key : w.d + zzEnd (-w.u) k ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * w.d := by
        by_cases hk2 : k < 2
        · have hle : zzEnd (-w.u) k ≤ 2 := by
            rw [← zzEnd_one he he1]; exact hmono (by omega)
          nlinarith
        · push Not at hk2
          have hkey := zz_key he he1 (zzQ (-w.u) ^ (k - 2))
          rw [← hEk hk2, hf] at hkey
          have hF : 0 ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 - 1 := by linarith
          have := mul_le_mul_of_nonneg_left (hesc hk2).le hF
          nlinarith
      rw [ht₁, div_le_iff₀ hv]
      have : (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * (w.d / (1 + w.u)) * (1 + w.u) =
          (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * w.d := by field_simp
      linarith
    · unfold zzPos
      rw [endIdx_eq hunb hmono h1 h3, infDist_leg hmono k h1 h2, hpar]
      congr 1
      rw [ht₁]
      field_simp
      ring
  · -- the target crossed the origin before `E_k`: they met before `E_k`
    push Not at hA
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have hle : zzEnd (-w.u) k ≤ 2 := by
        rw [← zzEnd_one he he1]; exact hmono (by omega)
      nlinarith
    have hcont : ContinuousOn (fun t => side w * zzPos (zzEnd (-w.u)) t - (w.d - w.u * t))
        (Set.Icc 0 (zzEnd (-w.u) k)) := by
      have hz : ContinuousOn (zzPos (zzEnd (-w.u))) (Set.Ici 0) :=
        continuousOn_of_lip _ (fun s t hs hst =>
          zzPos_lip zzEnd_zero hmono hunb s t hs hst)
      apply ContinuousOn.sub
      · exact (hz.mono Set.Icc_subset_Ici_self).const_smul (side w)
      · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    have hz0 : zzPos (zzEnd (-w.u)) 0 = 0 := by
      have := zzPos_end (E := zzEnd (-w.u)) 0
      rwa [zzEnd_zero] at this
    have hmem : (0 : ℝ) ∈ Set.Icc
        (side w * zzPos (zzEnd (-w.u)) 0 - (w.d - w.u * 0))
        (side w * zzPos (zzEnd (-w.u)) (zzEnd (-w.u) k) - (w.d - w.u * zzEnd (-w.u) k)) := by
      rw [hz0, zzPos_end]
      constructor <;> linarith
    obtain ⟨t, htI, htz⟩ := intermediate_value_Icc hE0 hcont hmem
    simp only at htz
    refine ⟨t, htI.1, ?_, ?_⟩
    · have hkey := zz_key2 he he1 (zzQ (-w.u) ^ (k - 2)) (hp0 hk2)
      rw [← hEk hk2, hf] at hkey
      have hf0 : 0 ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (hesc hk2).le hf0
      have hb : (1 + w.u) * zzEnd (-w.u) k ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * w.d := by
        have : (1 - -w.u) * zzEnd (-w.u) k = (1 + w.u) * zzEnd (-w.u) k := by ring
        linarith
      have : zzEnd (-w.u) k ≤ (3 - w.u) ^ 2 / (1 + w.u) ^ 2 * (w.d / (1 + w.u)) := by
        rw [mul_div_assoc', le_div_iff₀ hv]; linarith
      linarith [htI.2]
    · exact eq_side_mul (by linarith)

/-- The plan of one robot that knows the speed `u` of a target moving toward the origin:
the zigzag when `u < 1/3`, wait at the origin otherwise. -/
noncomputable def zzTowardPlan (w : MTInstance) (t : ℝ) : ℝ :=
  if w.u < 1 / 3 then zzPos (zzEnd (-w.u)) t else 0

/-- **The ratio `1 + 1/u` for `u ≥ 1/3`, `(3-u)²/(1+u)²` below** [Coleman2022Line]: one robot
that knows the speed `u` of a target moving toward the origin. -/
theorem toward_speed_zigzag_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => ((assemble axes goal).realParam .targetSpeed w ≥ ((1 : ℝ) / (3 : ℝ)) ∨
        (assemble axes goal).realParam .targetSpeed w < ((1 : ℝ) / (3 : ℝ))))
      (fun w => if (assemble axes goal).realParam .targetSpeed w ≥ ((1 : ℝ) / (3 : ℝ)) then
        (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))
        else ((((3 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 2) /
          (((1 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ 2))) := by
  apply claimAt_of_plan axes goal k hk hdom zzTowardPlan
    (fun w => if w.u ≥ 1 / 3 then 1 + 1 / w.u else (3 - w.u) ^ 2 / (1 + w.u) ^ 2)
  · intro w _
    unfold zzTowardPlan
    split_ifs
    · have := zzPos_end (E := zzEnd (-w.u)) 0
      rwa [zzEnd_zero] at this
    · rfl
  · intro w hw s t hs hst
    have hu := hw.2.2.2.2.1
    unfold zzTowardPlan
    split_ifs with hu3
    · exact zzPos_lip zzEnd_zero (zzEnd_mono (by linarith) (by linarith))
        (zzEnd_unb (by linarith) (by linarith)) s t hs hst
    · simp only [sub_self, abs_zero]; linarith
  · intro w w' _ _ hsame
    have hu : w.u = w'.u := hsame.2.2.2 hkn
    funext t
    simp only [zzTowardPlan, hu]
  · have hw : WellFormed axes ⟨k, 2, 0, true, 1, 1⟩ :=
      ⟨hk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, zero_le_one,
        fun h => Bool.noConfusion h⟩
    exact ⟨⟨_, hw⟩, rfl, Or.inl (show (1 : ℝ) ≥ 1 / 3 by norm_num)⟩
  · rintro ⟨w, hw⟩ _
    have ht := toward_of_wf hdir hw
    have hd := hw.2.2.2.1
    have hu := hw.2.2.2.2.1
    show ∃ t, 0 ≤ t ∧ t ≤ (if w.u ≥ 1 / 3 then 1 + 1 / w.u else (3 - w.u) ^ 2 / (1 + w.u) ^ 2) *
      optTime w ∧ zzTowardPlan w t = side w * targetDist w t
    by_cases hu3 : w.u < 1 / 3
    · rw [ite_eq_right (not_le.2 hu3)]
      simp only [zzTowardPlan, hu3, ↓reduceIte]
      exact zz_meets_toward hd hu hu3 ht
    · push Not at hu3
      rw [ite_eq_left hu3]
      simp only [zzTowardPlan, not_lt.2 hu3, ↓reduceIte]
      exact wait_meets hd (by linarith) ht
  · intro _ _; exact le_rfl

/-! ## Evidence for the generator: the lower bound `1 + 1/u` "for every `u`" is false

The rows `obligation_lb_..._toward_none_0` (one robot, two face-to-face robots, a sender and a
receiver; nothing known, target toward the origin) read `RNeedsAt … (1 + 1/u)` with the
parameter `u`: **for every** speed `u > 0`, every strategy has targets of speed `u` with ratio
close to `1 + 1/u`.  [Coleman2022Line, Theorem 18] proves less: for every strategy **some**
speed (`v = d/(t + d₀)`, chosen from the strategy) is bad.  The per-speed reading is false: the
zigzag tuned to `u₀ = 1/100` meets every target moving toward the origin (whatever its speed and
distance, `zz_meets_any`), and at the speed `u₀` within `(3-u₀)²/(1+u₀)² < 9 < 101`.  This is
not a row; it is the counterexample for the generator lane. -/

/-- A fixed zigzag (expansion `2(1+e₀)/(1-e₀) > 1`) meets every target moving toward the
origin. -/
lemma zz_meets_any {e₀ : ℝ} (he : -1 / 3 < e₀) (he1 : e₀ < 1) {w : MTInstance} (hd : 1 ≤ w.d)
    (hu : 0 ≤ w.u) (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ zzPos (zzEnd e₀) t = side w * targetDist w t := by
  have hq := zzQ_gt he he1
  have hq0 : 0 < zzQ e₀ := lt_trans one_pos hq
  have hmono := zzEnd_mono he he1
  have hunb := zzEnd_unb he he1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt w.d hq
  have hn1 : zzQ e₀ ^ n ≤ zzQ e₀ ^ (n + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ n)
  obtain ⟨k, hpar, hk⟩ : ∃ k, (-1 : ℝ) ^ k = side w ∧ w.d ≤ zzQ e₀ ^ k := by
    by_cases hp : (-1 : ℝ) ^ n = side w
    · exact ⟨n, hp, hn.le⟩
    · refine ⟨n + 1, ?_, hn.le.trans hn1⟩
      rw [pow_succ]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rcases side_cases w with hs | hs <;>
        rw [h, hs] at hp ⊢ <;> first | exact absurd rfl hp | norm_num
  have hE0 : 0 ≤ zzEnd e₀ k := by
    rw [← zzEnd_zero (u := e₀)]; exact hmono (Nat.zero_le k)
  have hsucc := zzEnd_succ he he1 k
  have hpk := pow_pos hq0 k
  set T := zzEnd e₀ k + zzQ e₀ ^ k with hT
  have h1 : zzEnd e₀ k ≤ T := by linarith
  have h2 : T ≤ zzEnd e₀ k + (zzEnd e₀ (k + 1) - zzEnd e₀ k) / 2 := by rw [hsucc]; linarith
  have h3 : T < zzEnd e₀ (k + 1) := by linarith
  have htip : zzPos (zzEnd e₀) T = side w * zzQ e₀ ^ k := by
    unfold zzPos
    rw [endIdx_eq hunb hmono h1 h3, infDist_leg hmono k h1 h2, hpar, hT]; ring
  have hz : ContinuousOn (zzPos (zzEnd e₀)) (Set.Ici 0) :=
    continuousOn_of_lip _ (fun s t hs hst => zzPos_lip zzEnd_zero hmono hunb s t hs hst)
  have hcont : ContinuousOn (fun t => side w * zzPos (zzEnd e₀) t - (w.d - w.u * t))
      (Set.Icc 0 T) := by
    apply ContinuousOn.sub
    · exact (hz.mono Set.Icc_subset_Ici_self).const_smul (side w)
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hz0 : zzPos (zzEnd e₀) 0 = 0 := by
    have := zzPos_end (E := zzEnd e₀) 0
    rwa [zzEnd_zero] at this
  have hmem : (0 : ℝ) ∈ Set.Icc (side w * zzPos (zzEnd e₀) 0 - (w.d - w.u * 0))
      (side w * zzPos (zzEnd e₀) T - (w.d - w.u * T)) := by
    rw [hz0, htip, ← mul_assoc, side_sq, one_mul]
    constructor <;> nlinarith
  obtain ⟨t, htI, htz⟩ := intermediate_value_Icc (by linarith) hcont hmem
  simp only at htz
  refine ⟨t, htI.1, ?_⟩
  rw [targetDist_toward ht]
  exact eq_side_mul (by linarith)

/-- The plan of the counterexample: the zigzag tuned to the speed `1/100`. -/
noncomputable def cePlan (_w : MTInstance) (t : ℝ) : ℝ := zzPos (zzEnd (-(1 / 100))) t

/-- Its claimed ratio: `(3 - 1/100)²/(1 + 1/100)²` at the speed `1/100`, the capture ratio
otherwise. -/
noncomputable def ceRatio (w : MTInstance) : ℝ :=
  if w.u = 1 / 100 then (3 - 1 / 100) ^ 2 / (1 + 1 / 100) ^ 2 else captureRatio cePlan w

/-- **The per-speed lower bound `1 + 1/u` is false** for every team on the line, target toward
the origin, whatever the robots know and whatever the communication: all robots follow the
zigzag tuned to `1/100`. -/
theorem toward_none_lb_false (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    ¬ RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun w => (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w)
      (fun w => (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))) := by
  intro h
  have he : (-1 / 3 : ℝ) < -(1 / 100) := by norm_num
  have he1 : -(1 / 100 : ℝ) < 1 := by norm_num
  have hadm : Admissible axes (lineStrategy k cePlan ceRatio) := by
    apply lineStrategy_admissible axes k hk hdom cePlan ceRatio
    · intro w _
      have := zzPos_end (E := zzEnd (-(1 / 100 : ℝ))) 0
      rwa [zzEnd_zero] at this
    · intro w _ s t hs hst
      exact zzPos_lip zzEnd_zero (zzEnd_mono he he1) (zzEnd_unb he he1) s t hs hst
    · intro _ _ _ _ _; rfl
  have hsolve : ∀ w : (assemble axes goal).World,
      (assemble axes goal).admits ⟨_, hadm⟩ w → (assemble axes goal).Solves ⟨_, hadm⟩ w := by
    rintro ⟨w, hw⟩ _
    have ht := toward_of_wf hdir hw
    have hd := hw.2.2.2.1
    have hu := hw.2.2.2.2.1
    have hdw := hw.2.1
    rw [hdom] at hdw
    have hcap : ∀ t, cePlan w t = side w * targetDist w t →
        Captured (lineStrategy k cePlan ceRatio) w t := by
      intro t ht' i
      show (!₂[cePlan w t, 0] : EuclideanSpace ℝ (Fin 2)) = _
      rw [targetPos_line hdw.1 hdw.2, ht']
    show CapturesWithin (lineStrategy k cePlan ceRatio) w
    by_cases h100 : w.u = 1 / 100
    · obtain ⟨t, ht0, htT, htm⟩ := zz_meets_toward hd hu (by rw [h100]; norm_num) ht
      refine ⟨t, ht0, ?_, hcap t ?_⟩
      · show t ≤ ceRatio w * optTime w
        rw [ceRatio, ite_eq_left h100]
        rw [h100] at htT
        exact htT
      · show zzPos (zzEnd (-(1 / 100))) t = _
        rw [← h100]; exact htm
    · have hmeet : ∃ t, 0 ≤ t ∧ cePlan w t = side w * targetDist w t :=
        zz_meets_any he he1 hd hu ht
      have hopt := optTime_pos hw
      refine ⟨Classical.choose hmeet, (Classical.choose_spec hmeet).1, ?_,
        hcap _ (Classical.choose_spec hmeet).2⟩
      show Classical.choose hmeet ≤ ceRatio w * optTime w
      rw [ceRatio, ite_eq_right h100]
      unfold captureRatio
      rw [dite_eq_left hmeet, div_mul_cancel₀ _ (ne_of_gt hopt)]
  have hw0 : WellFormed axes ⟨k, 2, 0, true, 1, 1 / 100⟩ :=
    ⟨hk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, by norm_num,
      fun h => Bool.noConfusion h⟩
  obtain ⟨w, -, hp, hle⟩ := h ⟨_, hadm⟩ hsolve ⟨_, hw0⟩ rfl
    (show (0 : ℝ) < 1 / 100 by norm_num) 1 one_pos
  change w.1.u = 1 / 100 at hp
  change (1 : ℝ) + 1 / (1 / 100) - 1 ≤ ceRatio w.1 at hle
  rw [ceRatio, ite_eq_left hp] at hle
  norm_num at hle

/-! ## One robot that knows `d`, a target moving away: guessing the speed
[Coleman2022Line, Algorithm 5, Theorem 12]

Round `i` guesses the speed `v_i = 1 - 1/g_i`, `g_i = a_i = 2^(2^i)`: it starts at the origin at
`T_i = d τ_i` and goes out to `x_i = g_i (d + v_i T_i)` on the side `(-1)^i`, far enough to
catch a target of speed `≤ v_i` on that side, then comes back.  So `τ_0 = 0`,
`τ_{i+1} = τ_i + 2 x_i / d = 2 g_i + (2 g_i - 1) τ_i`.  A target of speed `u ≤ v_k` on the side
of round `k` is met at `(d + T_k)/(1-u)`, ratio `1 + τ_k`.  With `i` the first round whose guess
is at least `u`, the target is met in round `i` or `i + 1`: ratio `≤ 1 + τ_{i+1}`, which is
`1 + τ_1 = 5` when `u ≤ 1/2`, and at most `(5/4) 2^i g_{i+1} ≤ (5/2) log₂ M · M⁴`
(`M = 1/(1-u) > g_{i-1}`) otherwise. -/

/-- The start of round `i`, in the unit `d`. -/
noncomputable def nsTau : ℕ → ℝ
  | 0 => 0
  | i + 1 => 2 * aSeq i + (2 * aSeq i - 1) * nsTau i

lemma nsTau_nonneg (i : ℕ) : 0 ≤ nsTau i := by
  induction i with
  | zero => simp [nsTau]
  | succ i ih =>
    have := two_le_aSeq i
    simp only [nsTau]
    nlinarith

lemma nsTau_succ_sub (i : ℕ) :
    nsTau (i + 1) - nsTau i = 2 * (aSeq i + (aSeq i - 1) * nsTau i) := by
  simp only [nsTau]; ring

lemma nsTau_mono : Monotone nsTau := by
  apply monotone_nat_of_le_succ
  intro i
  have h := nsTau_succ_sub i
  have := two_le_aSeq i
  have := nsTau_nonneg i
  nlinarith

lemma nsTau_one : nsTau 1 = 4 := by
  simp only [nsTau, show aSeq 0 = 2 by norm_num [aSeq]]; ring

lemma nsTau_bound (i : ℕ) (hi : 1 ≤ i) :
    nsTau (i + 1) + 1 ≤ 5 / 4 * 2 ^ i * aSeq (i + 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [nsTau, show aSeq 0 = 2 by norm_num [aSeq],
      show aSeq 1 = 4 by norm_num [aSeq], show aSeq (1 + 1) = 16 by norm_num [aSeq]]
    norm_num
  | succ i hi ih =>
    have h1 : 1 ≤ nsTau (i + 1) := by
      have := nsTau_mono (show 1 ≤ i + 1 by omega); rw [nsTau_one] at this; linarith
    have ha := two_le_aSeq (i + 1)
    have hs : nsTau (i + 1 + 1) = 2 * aSeq (i + 1) + (2 * aSeq (i + 1) - 1) * nsTau (i + 1) :=
      rfl
    rw [hs, aSeq_succ (i + 1), pow_succ]
    nlinarith

lemma logb_aSeq (n : ℕ) : Real.logb 2 (aSeq n) = 2 ^ n := by
  unfold aSeq
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- A target of speed `u ≤ v_k` on the side of round `k` is met within `1 + τ_k`. -/
lemma ns_meet {w : MTInstance} (hd : 0 < w.d) (hu : 0 ≤ w.u) (hu1 : w.u < 1)
    (ht : w.toward = false) (k : ℕ) (hpar : (-1 : ℝ) ^ k = side w)
    (hk : 1 ≤ (1 - w.u) * aSeq k) :
    ∃ t, 0 ≤ t ∧ t ≤ (1 + nsTau k) * optTime w ∧
      zzPos (fun i => w.d * nsTau i) t = side w * targetDist w t := by
  have hv : 0 < 1 - w.u := by linarith
  have hmono : Monotone (fun i => w.d * nsTau i) :=
    fun a b hab => mul_le_mul_of_nonneg_left (nsTau_mono hab) hd.le
  have hunb : ∀ x : ℝ, ∃ i, x < (fun i => w.d * nsTau i) (i + 1) := by
    intro x
    obtain ⟨i, hi⟩ := exists_aSeq_ge (x / w.d + 1)
    refine ⟨i, ?_⟩
    show x < w.d * nsTau (i + 1)
    have h := nsTau_succ_sub i
    have := two_le_aSeq i
    have := nsTau_nonneg i
    have hx : x / w.d < nsTau (i + 1) := by nlinarith
    rwa [div_lt_iff₀ hd, mul_comm] at hx
  have hτ := nsTau_nonneg k
  have hsub := nsTau_succ_sub k
  have ha := two_le_aSeq k
  set t₁ := (w.d + w.d * nsTau k) / (1 - w.u) with ht₁
  have h1 : w.d * nsTau k ≤ t₁ := by
    rw [ht₁, le_div_iff₀ hv]; nlinarith [mul_nonneg hd.le hτ]
  have h2 : t₁ ≤ w.d * nsTau k + (w.d * nsTau (k + 1) - w.d * nsTau k) / 2 := by
    rw [ht₁, div_le_iff₀ hv, ← mul_sub, hsub]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg hd.le (by linarith : (0 : ℝ) ≤ 1 + nsTau k))
    nlinarith [mul_nonneg hd.le hτ, mul_nonneg (mul_nonneg hd.le hτ) hu]
  have h3 : t₁ < w.d * nsTau (k + 1) := by
    have : 0 < w.d * (aSeq k + (aSeq k - 1) * nsTau k) := by
      apply mul_pos hd; nlinarith
    nlinarith
  refine ⟨t₁, by linarith [mul_nonneg hd.le hτ], ?_, ?_⟩
  · rw [optTime_away ht, ht₁]
    apply le_of_eq; field_simp
  · unfold zzPos
    rw [endIdx_eq hunb hmono h1 h3, infDist_leg hmono k h1 h2, hpar, targetDist_away ht]
    congr 1
    rw [ht₁]
    field_simp
    ring

/-- **The ratio `5` for `u ≤ 1/2`, `1 + 16 log₂²(1/(1-u))/(1-u)⁴` above**
[Coleman2022Line, Theorem 12]: one robot that knows `d`, a target moving away. -/
theorem away_distance_guess_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hkn : knowsDistance axes.knowledge = true) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => ((assemble axes goal).realParam .targetSpeed w ≤ ((1 : ℝ) / (2 : ℝ)) ∨
        (assemble axes goal).realParam .targetSpeed w > ((1 : ℝ) / (2 : ℝ))))
      (fun w => if (assemble axes goal).realParam .targetSpeed w ≤ ((1 : ℝ) / (2 : ℝ)) then
        (5 : ℝ) else (1 : ℝ) + (((16 : ℝ) * (Real.logb 2 (((1 : ℝ) / ((1 : ℝ) -
          ((assemble axes goal).realParam .targetSpeed w)))) ^ 2)) /
          (((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 4))) := by
  classical
  apply claimAt_of_plan axes goal k hk hdom (fun w t => zzPos (fun i => w.d * nsTau i) t)
    (fun w => if w.u ≤ 1 / 2 then 5 else
      1 + 16 * Real.logb 2 (1 / (1 - w.u)) ^ 2 / (1 - w.u) ^ 4)
  · intro w hw
    have := zzPos_end (E := fun i => w.d * nsTau i) 0
    simp only [nsTau, mul_zero] at this
    exact this
  · intro w hw s t hs hst
    have hd : 0 < w.d := by linarith [hw.2.2.2.1]
    have hmono : Monotone (fun i => w.d * nsTau i) :=
      fun a b hab => mul_le_mul_of_nonneg_left (nsTau_mono hab) hd.le
    have hunb : ∀ x : ℝ, ∃ i, x < (fun i => w.d * nsTau i) (i + 1) := by
      intro x
      obtain ⟨i, hi⟩ := exists_aSeq_ge (x / w.d + 1)
      refine ⟨i, ?_⟩
      show x < w.d * nsTau (i + 1)
      have h := nsTau_succ_sub i
      have := two_le_aSeq i
      have := nsTau_nonneg i
      have hx : x / w.d < nsTau (i + 1) := by nlinarith
      rwa [div_lt_iff₀ hd, mul_comm] at hx
    exact zzPos_lip (by simp [nsTau]) hmono hunb s t hs hst
  · intro w w' _ _ hsame
    have h : w.d = w'.d := hsame.2.2.1 hkn
    funext t
    simp only [h]
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes k hk hdom
    refine ⟨⟨w, hw⟩, hwk, ?_⟩
    show w.u ≤ 1 / 2 ∨ w.u > 1 / 2
    exact le_or_gt _ _
  · rintro ⟨w, hw⟩ _
    have ht := away_of_wf hdir hw
    have hd : 0 < w.d := by linarith [hw.2.2.2.1]
    have hu := hw.2.2.2.2.1
    have hu1 := hw.2.2.2.2.2 ht
    have hv : 0 < 1 - w.u := by linarith
    have hex : ∃ i, 1 ≤ (1 - w.u) * aSeq i := by
      obtain ⟨i, hi⟩ := exists_aSeq_ge (1 / (1 - w.u))
      refine ⟨i, ?_⟩
      rw [div_le_iff₀ hv] at hi; linarith
    have hspec := Nat.find_spec hex
    set i := Nat.find hex with hi
    -- the round on the target's side: `i` or `i + 1`
    obtain ⟨k, hpar, hkk, hki⟩ : ∃ k, (-1 : ℝ) ^ k = side w ∧ 1 ≤ (1 - w.u) * aSeq k ∧
        k ≤ i + 1 := by
      by_cases hp : (-1 : ℝ) ^ i = side w
      · exact ⟨i, hp, hspec, by omega⟩
      · refine ⟨i + 1, ?_, ?_, le_rfl⟩
        · rw [pow_succ]
          rcases neg_one_pow_eq_or ℝ i with h | h <;> rcases side_cases w with hs | hs <;>
            rw [h, hs] at hp ⊢ <;> first | exact absurd rfl hp | norm_num
        · have := aSeq_mono (Nat.le_succ i)
          nlinarith
    obtain ⟨t, ht0, htT, htm⟩ := ns_meet hd hu hu1 ht k hpar hkk
    refine ⟨t, ht0, le_trans htT ?_, htm⟩
    apply mul_le_mul_of_nonneg_right _ (optTime_pos hw).le
    have hmono := nsTau_mono hki
    by_cases h2 : w.u ≤ 1 / 2
    · rw [ite_eq_left h2]
      have hi0 : i = 0 := by
        have : Nat.find hex ≤ 0 := Nat.find_min' hex (by
          show 1 ≤ (1 - w.u) * aSeq 0
          rw [show aSeq 0 = 2 by norm_num [aSeq]]; linarith)
        omega
      rw [hi0, zero_add, nsTau_one] at hmono
      linarith
    · rw [ite_eq_right h2]
      push Not at h2
      have hi1 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        rw [this, show aSeq 0 = 2 by norm_num [aSeq]] at hspec
        linarith
      have hmin : ¬ 1 ≤ (1 - w.u) * aSeq (i - 1) := Nat.find_min hex (by omega)
      push Not at hmin
      set M := 1 / (1 - w.u) with hM
      have hgM : aSeq (i - 1) < M := by
        rw [hM, lt_div_iff₀ hv]; linarith
      have hg2 := two_le_aSeq (i - 1)
      have hai : aSeq (i + 1) = aSeq (i - 1) ^ 4 := by
        have e : i + 1 = (i - 1) + 1 + 1 := by omega
        rw [e, aSeq_succ, aSeq_succ]; ring
      have hL : (2 : ℝ) ^ (i - 1) < Real.logb 2 M := by
        rw [← logb_aSeq]
        exact Real.logb_lt_logb (by norm_num) (by linarith) hgM
      have h2i : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hL1 : 1 ≤ Real.logb 2 M := by
        have : (1 : ℝ) ≤ 2 ^ (i - 1) := one_le_pow₀ (by norm_num)
        linarith
      have hM4 : aSeq (i + 1) ≤ M ^ 4 := by
        rw [hai]; exact pow_le_pow_left₀ (by linarith) hgM.le 4
      have hb := nsTau_bound i hi1
      have hM1 : 0 ≤ M := by positivity
      have hpow : (1 - w.u) ^ 4 * M ^ 4 = 1 := by
        rw [hM, ← mul_pow]; field_simp
      have key : 1 + nsTau (i + 1) ≤ 16 * Real.logb 2 M ^ 2 * M ^ 4 := by
        have e1 : 5 / 4 * 2 ^ i * aSeq (i + 1) ≤ 5 / 4 * (2 * Real.logb 2 M) * M ^ 4 := by
          rw [h2i]
          apply mul_le_mul _ hM4 (by linarith [two_le_aSeq (i + 1)]) (by positivity)
          nlinarith
        have e2 : 5 / 4 * (2 * Real.logb 2 M) * M ^ 4 ≤ 16 * Real.logb 2 M ^ 2 * M ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
        linarith
      have : 16 * Real.logb 2 M ^ 2 * M ^ 4 = 16 * Real.logb 2 M ^ 2 / (1 - w.u) ^ 4 := by
        rw [eq_div_iff (by positivity)]
        calc 16 * Real.logb 2 M ^ 2 * M ^ 4 * (1 - w.u) ^ 4
            = 16 * Real.logb 2 M ^ 2 * ((1 - w.u) ^ 4 * M ^ 4) := by ring
          _ = _ := by rw [hpow, mul_one]
      linarith
  · intro _ _; exact le_rfl

namespace Refuted

/-! **The legacy per-speed reading** of the lower bound `1 + 1/u` (nothing known, target toward
the origin), as `scripts/formalize.py` generated the rows `obligation_lb_*_toward_none_0` and
the lower halves of `obligation_optimal_time_*_toward_none` before 11 Nov 2026: "for **every**
speed `u > 0` every algorithm has instances at that speed with ratio close to `1 + 1/u`".  It
is false (`toward_none_lb_false`).  The sources pick the speed **from the algorithm**
([Coleman2022Line] Theorem 18, [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8),
and the generator now states the rows that way (`adversary` of `REAL_PARAM_VARIANTS`); these
theorems are evidence about the legacy statements, not rows. -/

theorem not_legacy_lb_Coleman2022Line_line_one_toward_none_0 :
    ¬ RNeedsAt model_line_one_toward_none (fun w => model_line_one_toward_none.realParam .targetSpeed w)
      (fun w => (0 : ℝ) < model_line_one_toward_none.realParam .targetSpeed w)
      (fun w => (1 : ℝ) + ((1 : ℝ) / model_line_one_toward_none.realParam .targetSpeed w)) :=
  toward_none_lb_false axes_line_one_toward_none familyGoal 1 rfl rfl rfl

theorem not_legacy_lb_Jawhar2026Linear_line_two_f2f_toward_none_0 :
    ¬ RNeedsAt model_line_two_f2f_toward_none (fun w => model_line_two_f2f_toward_none.realParam .targetSpeed w)
      (fun w => (0 : ℝ) < model_line_two_f2f_toward_none.realParam .targetSpeed w)
      (fun w => (1 : ℝ) + ((1 : ℝ) / model_line_two_f2f_toward_none.realParam .targetSpeed w)) :=
  toward_none_lb_false axes_line_two_f2f_toward_none familyGoal 2 rfl rfl rfl

theorem not_legacy_lb_Jawhar2025Linear_line_two_sr_toward_none_0 :
    ¬ RNeedsAt model_line_two_sr_toward_none (fun w => model_line_two_sr_toward_none.realParam .targetSpeed w)
      (fun w => (0 : ℝ) < model_line_two_sr_toward_none.realParam .targetSpeed w)
      (fun w => (1 : ℝ) + ((1 : ℝ) / model_line_two_sr_toward_none.realParam .targetSpeed w)) :=
  toward_none_lb_false axes_line_two_sr_toward_none familyGoal 2 rfl rfl rfl

end Refuted

namespace Rows

/-- **[Jawhar2026Linear, Algorithm 5, Theorem 3.3]**: the ratio `(3+u)²/(1-u)²`, exactly. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_speed_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_away_speed_0
      model_line_two_f2f_away_speed model_line_two_f2f_away_speed_assumptions :=
  away_speed_fetch_upper axes_line_two_f2f_away_speed familyGoal rfl rfl rfl rfl

/-- **[Jawhar2026Linear, Algorithms 7 and 3]**: `(3-u)²/(1+u)²` for `u < 1/3`, `1+1/u` above,
exactly. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0
      model_line_two_f2f_toward_speed model_line_two_f2f_toward_speed_assumptions :=
  toward_speed_fetch_upper axes_line_two_f2f_toward_speed familyGoal rfl rfl rfl rfl

/-- **[Jawhar2025Linear, Algorithm 3, Theorem 4]**: `(√(u²-2u+2)+1)/(√(u²-2u+2)-1)`, exactly. -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_speed_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_away_speed_0
      model_line_two_sr_away_speed model_line_two_sr_away_speed_assumptions :=
  away_speed_sr_upper axes_line_two_sr_away_speed familyGoal rfl rfl rfl rfl rfl

/-- **[Jawhar2025Linear, Algorithm 1 and the waiting algorithm, Theorems 1 and 3]**:
`(√(u²+2u+2)+1)/(√(u²+2u+2)-1)` for `u ≤ 1/3`, `1+1/u` above, exactly. -/
theorem obligation_Jawhar2025Linear_line_two_sr_toward_speed_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_toward_speed_0
      model_line_two_sr_toward_speed model_line_two_sr_toward_speed_assumptions :=
  toward_speed_sr_upper axes_line_two_sr_toward_speed familyGoal rfl rfl rfl rfl rfl

/-- **[Jawhar2026Linear, Algorithm 8 (bound)]**: `O(M⁸ log² M)` (the excursion strategy gives
`O(M⁴)`). -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_away_distance_0
      model_line_two_f2f_away_distance model_line_two_f2f_away_distance_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_away_distance_0
  exact away_distance_excursion_upper axes_line_two_f2f_away_distance familyGoal rfl rfl rfl rfl

/-- **[Jawhar2025Linear, Algorithm 6 (bound)]**: `1 + O(N^(16/3) log N (log log N)^(3/2))`
(the excursion strategy gives `O(N⁴)`). -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_none_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_away_none_0
      model_line_two_sr_away_none model_line_two_sr_away_none_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_away_none_0
  exact away_none_excursion_upper axes_line_two_sr_away_none familyGoal rfl rfl rfl

/-- **[Alpern2003Theory]**: one robot, the ratio `(3+u)²/(1-u)²`, exactly. -/
theorem obligation_Alpern2003Theory_line_one_away_speed_0 :
    Claims.moving_target_search.obligation_Alpern2003Theory_line_one_away_speed_0
      model_line_one_away_speed model_line_one_away_speed_assumptions :=
  away_speed_zigzag_upper axes_line_one_away_speed familyGoal 1 rfl rfl rfl rfl

/-- **[Coleman2022Line]**: one robot, `1 + 1/u` for `u ≥ 1/3`, `(3-u)²/(1+u)²` below, exactly. -/
theorem obligation_Coleman2022Line_line_one_toward_speed_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_toward_speed_0
      model_line_one_toward_speed model_line_one_toward_speed_assumptions :=
  toward_speed_zigzag_upper axes_line_one_toward_speed familyGoal 1 rfl rfl rfl rfl

/-- **[Coleman2022Line, Algorithm 5, Theorem 12]**: one robot that knows `d`: `5` for
`u ≤ 1/2`, `1 + 16 log₂²(1/(1-u))/(1-u)⁴` above, exactly. -/
theorem obligation_Coleman2022Line_line_one_away_distance_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_away_distance_0
      model_line_one_away_distance model_line_one_away_distance_assumptions :=
  away_distance_guess_upper axes_line_one_away_distance familyGoal 1 rfl rfl rfl rfl

end Rows

end MobilityMatters.Survey.MovingTargetSearch.Proofs
