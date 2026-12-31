module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFive
public import MobilityMatters.Survey.Separation.Opaque.ThreeDistinct

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the fifth revision never brings two robots to one point

Hub task #7092.  `RevisedFive.Distinct5` is **true**: for every choice `χ` with `Chooser χ`, every number of robots, every palette,
every set of active robots and every sign of the frames, a step of `step5 χ` keeps distinct robots distinct.  Source:
[Pyati2026Separation], Theorem 1 with its words "without collision", p. 23 (arXiv version 2510.22434, pp. 17-23; the journal
version was not read).  **This is a result about our revised program, `RevisedFive.rule5By`, never about the algorithm as printed.**
Theorem 1 is not proved here, no stage lemma is, and no survey row is booked.

| source | Lean name | status |
|---|---|---|
| "without collision", p. 23, at the ends of the moves, for our fifth revision | `distinct5`, `keepsDistinct_step5` | PROVED, hypotheses: `Chooser χ`, and those inside `KeepsDistinct`: every colour is on two robots (not used), signs `1` or `-1`, distinct robots |
| every target of the rule is of one of five kinds | `Kind5`, `rule5_kind`, `dest5_kind` | PROVED, hypotheses: the palette is not empty, `Chooser χ`, distinct robots; for `dest5_kind` also a sign `1` or `-1` |
| two robots with one target are one robot | `kind5_ne` | PROVED, hypotheses: the palette is not empty, distinct robots, both targets are of a kind |
| (a) no way down onto a semicircle meets a long move | `down_avoids` | PROVED, hypotheses: distinct robots; `j` is on the semicircle over the level pair `a b`, sees only robots of it, and those between are lower than the ends; `A`, `B` are on one higher level, `A` left of `b` and `B` right of `a`; the target is on the semicircle, lower than its ends, and not the place of `j` |
| its two inequalities | `wedge`, `wide_disc` | PROVED, hypotheses: the places are on a circle of positive radius, the observer is below the diameter (for `wide_disc`), the hidden ends above it |
| (b) a long move ends at least two thirds of the radius deep | `act_deep`, `go_deep` | PROVED, hypotheses: for `act_deep` the palette is not empty, `Reads`, robots lower than the ends, fewer robots than grid points; for `go_deep` a palette of two colours or more, ends in order, a target at half a grid step or deeper |
| (b), (d) a short move down goes less than a third of the way to the next column and to the next robot below | `sink5_kind` | PROVED, hypotheses: distinct robots, `Chooser χ`, two robots in sight in two columns |
| (c) the shift `.project` of `act3` meets no long move | `project_avoids`, `project5_kind` | PROVED, hypotheses: distinct robots, on the semicircle over two robots in sight, lower than they are; for `project_avoids` the two robots of the long move are level |
| a robot that sees only its semicircle has nobody strictly inside the disc | `nobody_inside` | PROVED, hypotheses: distinct robots, the observer is on the semicircle |
| the kinds do not depend on the sign of the frame | `kind5_mirror` | PROVED, hypothesis: the palette is not empty |
| collisions on the way, not at the ends of the moves | none | NOT CLAIMED: `KeepsDistinct` is about the positions after a round |
| the other fields of `Remaining5` | `Lifts5` to `UnledDrops5` | STATED ONLY, in `RevisedFive` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The proof

A target is put into one of five kinds, in global terms (`Kind5`), and all pairs are compared (`kind5_ne`), as in `ThreeDistinct`.

* *An end that goes up* ends strictly outside all columns.  A robot in an outer column that makes a short move goes inwards.
* *Two short moves* (d): in different columns they are separated by the thirds of the way between the columns.  In one column they
  are separated by the heights: a robot goes up by less than a third of the way to the next robot above (a shift by less than a
  quarter; at a dive nobody is above, by general position), and down by less than a third of the way to the next robot below.
  `Good5` is not used for this.
* *Two long moves*: `ThreeDistinct.kind3_ne`, since the stages 3 to 5 are those of the third revision.
* *A short and a long move*, the long one by `j` over the level pair `a b`.  By `Good5` the short mover is on the level of `a` and
  goes down.  It is not strictly between them (`nobody_inside`), and not outside (thirds).  So it is `a` or `b`.
  - `sinkBy`: it goes down by less than a third of `b 0 - a 0`, which is two thirds of the radius.  The long move ends deeper: its
    target in the chart is at half a grid step or more, so its distance from the middle column is less than `4 / (5 m)` of the
    radius, and `m ≥ 2`, since `act3` stays with fewer than two colours in sight.
  - `downBy`: it goes onto the semicircle over two robots `A`, `B` of a higher level.  Both are hidden from `j`, by robots of the
    semicircle over `a b`.  Take its centre as `0`, its radius as `R`, `j = (c, -s)`, the level of `A B` as `h`, and the common target
    as `(y, -d)`.  Then `s A ≤ -s R - h (R + c)` and `s B ≥ s R + h (R - c)` (`wedge`), and so
    `s² (y - A) (B - y) ≥ s² (h + d)² + s h ((y - c)² + (s - d)²)` (`wide_disc`).  So the target of `j` is strictly inside the disc
    over `A B`, not on its circle.  No bound on the angle is needed.

`nobody_inside`, `long_ray`, `down_avoids` name no rule, and `act_deep`, `go_deep` only `act3` and `perform3`; they survive a further
revision that keeps the stages 3 to 5.

## Search before the proof (scratch programs in `ownscratch/lane3/s7092`; no proof)

* Case (a) in **exact rational arithmetic**: 300000 samples, the target never on the circle over `A B` and always strictly inside.
  Control: with the place of `j` itself as target and `a`, `b` as the hiding robots the same quantity is `0`, in all 181062 samples.
* One round of the rule with 1500 bits (**not exact**), 55193 states: built for the open cases, aimed at the targets of other robots,
  or reached by runs.  No meeting.  Controls with the same detector: `rule5` without `sinkBy` has 216 meetings in 13538 states, and
  the start of #6977 gives the known meeting on the rule of the second revision, and none on `rule5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveDistinct

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (side_pm flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)

noncomputable section

/-! ## The geometry of hidden ends -/

section Geometry

/-- **The wedge of a hidden robot.**  The semicircle has centre `0` and radius `R`; the observer is at `(c, -s)` on it, and
`(v, -w)` is another place of the lower semicircle.  A place behind it, at the height `h`, is outside the wedge
from the observer over the two ends. -/
theorem wedge {R c s v w h Y T : ℝ} (hj : c ^ 2 + s ^ 2 = R ^ 2) (hR : 0 < R)
    (hv : v ^ 2 + w ^ 2 = R ^ 2) (hw : 0 ≤ w) (hT : 1 ≤ T) (hY : Y = c + T * (v - c)) (hh : h = -s + T * (s - w)) :
    s * Y ≤ -(s * R) - h * (R + c) ∨ s * R + h * (R - c) ≤ s * Y := by
  by_contra hc
  obtain ⟨p1, p2⟩ := not_or.1 hc
  have hT0 : 0 < T := by linarith
  have e1 : s * Y + s * R + h * (R + c) = T * (s * (v + R) - w * (R + c)) := by rw [hY, hh]; ring
  have e2 : s * R + h * (R - c) - s * Y = T * (s * (R - v) - w * (R - c)) := by rw [hY, hh]; ring
  have q1 : 0 < s * (v + R) - w * (R + c) := (mul_pos_iff_of_pos_left hT0).1 (by linarith [not_le.1 p1])
  have q2 : 0 < s * (R - v) - w * (R - c) := (mul_pos_iff_of_pos_left hT0).1 (by linarith [not_le.1 p2])
  have hcR := abs_le_of_sq_le_sq' (show c ^ 2 ≤ R ^ 2 by nlinarith) hR.le
  have h3 := mul_lt_mul'' (sub_pos.1 q1) (sub_pos.1 q2) (mul_nonneg hw (by linarith [hcR.1]))
    (mul_nonneg hw (by linarith [hcR.2]))
  have e3 : s * (v + R) * (s * (R - v)) = w * (R + c) * (w * (R - c)) := by
    linear_combination (-s ^ 2) * hv + w ^ 2 * hj
  linarith

/-- **A semicircle over two hidden ends is wide** (Cauchy and Schwarz): if both ends, on the level `h`, are outside the wedge of
the observer `(c, -s)`, then every other place `(y, -d)` of its circle is strictly inside the disc over them. -/
theorem wide_disc {R c s y d h A B : ℝ} (hj : c ^ 2 + s ^ 2 = R ^ 2) (hs : 0 < s) (hR : 0 < R) (hh : 0 < h)
    (hx : y ^ 2 + d ^ 2 = R ^ 2) (hne : y ≠ c) (hA : s * A ≤ -(s * R) - h * (R + c))
    (hB : s * R + h * (R - c) ≤ s * B) : (h + d) ^ 2 < (y - A) * (B - y) := by
  have hcR := abs_le_of_sq_le_sq' (show c ^ 2 ≤ R ^ 2 by nlinarith) hR.le
  have hyR := abs_le_of_sq_le_sq' (show y ^ 2 ≤ R ^ 2 by nlinarith) hR.le
  have hP : 0 ≤ s * (y + R) + h * (R + c) :=
    add_nonneg (mul_nonneg hs.le (by linarith [hyR.1])) (mul_nonneg hh.le (by linarith [hcR.1]))
  have hQ : 0 ≤ s * (R - y) + h * (R - c) :=
    add_nonneg (mul_nonneg hs.le (by linarith [hyR.2])) (mul_nonneg hh.le (by linarith [hcR.2]))
  have h1 : (s * (y + R) + h * (R + c)) * (s * (R - y) + h * (R - c)) ≤ s * (y - A) * (s * (B - y)) :=
    mul_le_mul (by linarith) (by linarith) hQ (by linarith)
  have h2 : 0 < s * h * ((y - c) ^ 2 + (s - d) ^ 2) := by
    have : 0 < (y - c) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    positivity
  have e : (s * (y + R) + h * (R + c)) * (s * (R - y) + h * (R - c)) =
      s ^ 2 * (h + d) ^ 2 + s * h * ((y - c) ^ 2 + (s - d) ^ 2) := by
    linear_combination (-s ^ 2 - s * h) * hx + (-h ^ 2 - s * h) * hj
  refine lt_of_mul_lt_mul_left (a := s ^ 2) ?_ (sq_nonneg s)
  calc s ^ 2 * (h + d) ^ 2 < s * (y - A) * (s * (B - y)) := by linarith
    _ = s ^ 2 * ((y - A) * (B - y)) := by ring

variable {n m : ℕ} {q : Config n} {a b j r : Fin n}

/-- All robots of the circle are not higher than its ends. -/
theorem circ_level (hl : q a 1 = q b 1) (hlow : ∀ k ∈ Bod q a b, q k 1 < q a 1) {k : Fin n}
    (hk : OnCirc (q a) (q b) (q k)) : q k 1 ≤ q a 1 := by
  by_cases ha : k = a
  · rw [ha]
  by_cases hb : k = b
  · rw [hb, hl]
  · exact (hlow k (mem_bod.2 ⟨ha, hb, hk⟩)).le

/-- Every robot other than the observer is behind a robot in sight. -/
theorem behind_other (hq : Function.Injective q) (hr : r ≠ j) : ∃ k, k ≠ j ∧ SeesOpaque q j k ∧ ∃ T : ℝ, 1 ≤ T ∧
    q r 0 = q j 0 + T * (q k 0 - q j 0) ∧ q r 1 = q j 1 + T * (q k 1 - q j 1) := by
  obtain ⟨k, hk, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hq hr
  refine ⟨k, hk, hv, 1 / t, (one_le_div t0).2 t1, ?_, ?_⟩
  · rw [e0]; field_simp; ring
  · rw [e1]; field_simp; ring

/-- **A robot that sees only robots of its semicircle has nobody strictly inside the disc**, hidden or not. -/
theorem nobody_inside (hq : Function.Injective q) (hj : OnCirc (q a) (q b) (q j))
    (sj : ∀ k, k ≠ j → SeesOpaque q j k → OnCirc (q a) (q b) (q k)) (r : Fin n) :
    radius (q a) (q b) ^ 2 ≤ (q r 0 - midX (q a) (q b)) ^ 2 + (q r 1 - q a 1) ^ 2 := by
  by_cases h : r = j
  · rw [h]; exact hj.ge
  obtain ⟨k, hk, hv, T, hT, e0, e1⟩ := behind_other hq h
  have h2 := sj k hk hv
  unfold OnCirc at hj h2
  rw [e0, e1]
  have e : (q j 0 + T * (q k 0 - q j 0) - midX (q a) (q b)) ^ 2 + (q j 1 + T * (q k 1 - q j 1) - q a 1) ^ 2 =
      radius (q a) (q b) ^ 2 + (T ^ 2 - T) * ((q k 0 - q j 0) ^ 2 + (q k 1 - q j 1) ^ 2) := by
    linear_combination (1 - T) * hj + T * h2
  rw [e]
  have : 0 ≤ T ^ 2 - T := by nlinarith
  have := mul_nonneg this (add_nonneg (sq_nonneg (q k 0 - q j 0)) (sq_nonneg (q k 1 - q j 1)))
  linarith

/-- **Where a robot higher than the ends can hide** from a robot `j` that sees only robots of its semicircle over `a b`. -/
theorem long_ray (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hj : OnCirc (q a) (q b) (q j)) (sj : ∀ k, k ≠ j → SeesOpaque q j k → OnCirc (q a) (q b) (q k))
    (hlow : ∀ k ∈ Bod q a b, q k 1 < q a 1) (hr : q a 1 < q r 1) :
    0 < q a 1 - q j 1 ∧
      ((q a 1 - q j 1) * (q r 0 - midX (q a) (q b)) ≤ -((q a 1 - q j 1) * radius (q a) (q b)) -
          (q r 1 - q a 1) * (radius (q a) (q b) + (q j 0 - midX (q a) (q b))) ∨
        (q a 1 - q j 1) * radius (q a) (q b) +
          (q r 1 - q a 1) * (radius (q a) (q b) - (q j 0 - midX (q a) (q b))) ≤
            (q a 1 - q j 1) * (q r 0 - midX (q a) (q b))) := by
  have lj := circ_level hl hlow hj
  have h : r ≠ j := fun e => by rw [e] at hr; linarith
  obtain ⟨k, hk, hv, T, hT, e0, e1⟩ := behind_other hq h
  have h2 := sj k hk hv
  have lk := circ_level hl hlow h2
  have hs : 0 < q a 1 - q j 1 := by
    refine lt_of_le_of_ne (by linarith) fun e => ?_
    have : T * (q k 1 - q j 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  unfold OnCirc at hj h2
  exact ⟨hs, wedge (v := q k 0 - midX (q a) (q b)) (w := q a 1 - q k 1) (T := T) (by linear_combination hj)
    (radius_pos' hab) (by linear_combination h2) (by linarith) hT (by rw [e0]; ring) (by rw [e1]; ring)⟩

/-- **No way down onto a semicircle meets a long move** (hole (a) of #7046).  `A`, `B` are two robots of one level, higher than
the ends `a`, `b` of the long move of `j`, with a column of an end between them.  Then the target `x` of `j` is not on the
semicircle over them.  This holds for every place `x` of the circle other than that of `j`. -/
theorem down_avoids (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hj : OnCirc (q a) (q b) (q j)) (sj : ∀ k, k ≠ j → SeesOpaque q j k → OnCirc (q a) (q b) (q k))
    (hlow : ∀ k ∈ Bod q a b, q k 1 < q a 1) {A B : Fin n} (hAB : q A 1 = q B 1) (hA : q a 1 < q A 1)
    (h0 : q A 0 < q b 0) (h1 : q a 0 < q B 0) {x : P} (hx : OnCirc (q a) (q b) x) (hx1 : x 1 < q a 1)
    (hne : x ≠ q j) : ¬ OnCirc (q A) (q B) x := by
  intro hC
  have hR := radius_pos' hab
  have hr : radius (q a) (q b) = (q b 0 - q a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  obtain ⟨hs, wA⟩ := long_ray hq hl hab hj sj hlow hA
  obtain ⟨-, wB⟩ := long_ray hq hl hab hj sj hlow (r := B) (by rw [← hAB]; exact hA)
  have hh : 0 < q A 1 - q a 1 := by linarith
  rw [← hAB] at wB
  have hj' := hj
  have hx' := hx
  unfold OnCirc at hj' hx' hC
  have hcR := abs_le_of_sq_le_sq' (show (q j 0 - midX (q a) (q b)) ^ 2 ≤ radius (q a) (q b) ^ 2 by nlinarith) hR.le
  have hm0 : q b 0 - midX (q a) (q b) = radius (q a) (q b) := by rw [hr]; unfold midX; ring
  have hm1 : q a 0 - midX (q a) (q b) = -radius (q a) (q b) := by rw [hr]; unfold midX; ring
  have wA' := wA.resolve_right fun h => by
    have h2 : (q a 1 - q j 1) * (q A 0 - midX (q a) (q b)) < (q a 1 - q j 1) * radius (q a) (q b) :=
      mul_lt_mul_of_pos_left (by linarith) hs
    have h3 := mul_nonneg hh.le (sub_nonneg.2 hcR.2)
    linarith
  have wB' := wB.resolve_left fun h => by
    have h2 : (q a 1 - q j 1) * (-radius (q a) (q b)) < (q a 1 - q j 1) * (q B 0 - midX (q a) (q b)) :=
      mul_lt_mul_of_pos_left (by linarith) hs
    have h3 := mul_nonneg hh.le (show 0 ≤ radius (q a) (q b) + (q j 0 - midX (q a) (q b)) by linarith [hcR.1])
    linarith
  have hc : x 0 - midX (q a) (q b) ≠ q j 0 - midX (q a) (q b) := fun e => hne (by
    have e0 : x 0 = q j 0 := by linarith
    refine P_ext e0 ?_
    have h2 : (q a 1 - x 1) ^ 2 = (q a 1 - q j 1) ^ 2 := by rw [e0] at hx'; linear_combination hx' - hj'
    have := (sq_eq_sq₀ (by linarith) hs.le).1 h2
    linarith)
  have key := wide_disc (d := q a 1 - x 1) (by linear_combination hj') hs hR hh (by linear_combination hx') hc wA' wB'
  unfold radius at hC
  rw [div_pow, sq_abs] at hC
  generalize midX (q a) (q b) = M at key
  unfold midX at hC
  nlinarith

end Geometry

/-! ## The kinds of targets -/

section Kinds

variable {n m : ℕ}

/-- **What the target `x` of robot `i` is**, in global terms: its own place; outside all columns, for an end of the whole
configuration; a short move, by less than a third of the way to every other column and, in the own column, to the next robot
on the way, which goes down either by less than a third of the way to every other column, or onto a semicircle over two
robots of a higher level; or a long move, at least two thirds of the radius deep. -/
inductive Kind5 (m : ℕ) (q : Config n) (col : Fin n → Fin m) (i : Fin n) (x : P) : Prop
  | stay (h : x = q i)
  | left (h : ∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : x 0 < q i 0)
  | right (h : ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : q i 0 < x 0)
  | short (h0 : x 0 ≠ q i 0) (h1 : ∀ r, q r 0 ≠ q i 0 → |x 0 - q i 0| < |q r 0 - q i 0| / 3)
      (h2 : (q i 1 < x 1 ∧ ∀ r, q r 0 = q i 0 → q i 1 < q r 1 → x 1 - q i 1 < (q r 1 - q i 1) / 3) ∨
        (x 1 < q i 1 ∧ ∀ r, q r 0 = q i 0 → q r 1 < q i 1 → q i 1 - x 1 < (q i 1 - q r 1) / 3))
      (hL : (∀ r, q i 0 ≤ q r 0) → q i 0 < x 0) (hR : (∀ r, q r 0 ≤ q i 0) → x 0 < q i 0)
      (h3 : ∀ c d, q c 1 = q d 1 → q c 0 < q d 0 → (q c 1 ≠ q i 1 ∨ q i 1 < x 1) → ¬ RatPt (q c) (q d) x)
      (h4 : q i 1 < x 1 ∨ (∀ r, q r 0 ≠ q i 0 → q i 1 - x 1 < |q r 0 - q i 0| / 3) ∨
        ∃ A B, q A 1 = q B 1 ∧ q i 1 < q A 1 ∧ q A 0 < q i 0 ∧ q i 0 < q B 0 ∧ OnCirc (q A) (q B) x)
  | long (a b : Fin n) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hi : OnCirc (q a) (q b) (q i))
      (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1)
      (hx : OnCirc (q a) (q b) x) (hx1 : x 1 < q a 1) (hr : RatPt (q a) (q b) x)
      (hd : 2 / 3 * radius (q a) (q b) ≤ q a 1 - x 1) (K : Kind3 m q col i x)

variable {q : Config n} {col : Fin n → Fin m} {i j : Fin n} {x : P}

theorem stay5_ne (hm : 0 < m) (hq : Function.Injective q) (hij : i ≠ j) (h : x = q i) (h' : Kind5 m q col j x) :
    False := by
  rcases h' with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, -⟩ | ⟨a, b, -, -, -, -, -, -, -, -, -, K⟩
  · exact hij (hq (h.symm.trans h'))
  · rw [h] at h2; rcases h1 i hij with h | ⟨h, -⟩ <;> linarith
  · rw [h] at h2; rcases h1 i hij with h | ⟨h, -⟩ <;> linarith
  · by_cases e : q i 0 = q j 0
    · exact h0 (by rw [h, e])
    · have := h1 i e
      rw [h] at this; linarith [abs_nonneg (q i 0 - q j 0)]
  · exact kind3_ne hm hq hij (.stay h) K

theorem left5_ne (hq : Function.Injective q) (hij : i ≠ j)
    (h : ∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : x 0 < q i 0)
    (h' : Kind5 m q col j x) (hs : x ≠ q j) : False := by
  have hle : ∀ r, q i 0 ≤ q r 0 := fun r => by
    by_cases e : r = i
    · rw [e]
    · rcases h r e with h | ⟨h, -⟩ <;> linarith
  rcases h' with h' | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k0, k1, -, kL, -⟩ | ⟨a, b, hl, hab, -, -, -, hx, hx1, -⟩
  · exact hs h'
  · rcases k1 i hij with k | ⟨k, k'⟩
    · linarith [hle j]
    · rcases h j hij.symm with h | ⟨-, h''⟩
      · linarith
      · exact hij (hq (P_ext k (le_antisymm h'' k')))
  · linarith [hle j]
  · by_cases e : q i 0 = q j 0
    · linarith [kL fun r => e ▸ hle r]
    · have := k1 i e
      have h2 := lt_of_le_of_ne (hle j) e
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
      linarith
  · linarith [(circ_between hab hx hx1).1, hle a]

theorem right5_ne (hq : Function.Injective q) (hij : i ≠ j)
    (h : ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : q i 0 < x 0)
    (h' : Kind5 m q col j x) (hs : x ≠ q j) : False := by
  have hle : ∀ r, q r 0 ≤ q i 0 := fun r => by
    by_cases e : r = i
    · rw [e]
    · rcases h r e with h | ⟨h, -⟩ <;> linarith
  rcases h' with h' | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k0, k1, -, -, kR, -⟩ | ⟨a, b, hl, hab, -, -, -, hx, hx1, -⟩
  · exact hs h'
  · linarith [hle j]
  · rcases k1 i hij with k | ⟨k, k'⟩
    · linarith [hle j]
    · rcases h j hij.symm with h | ⟨-, h''⟩
      · linarith
      · exact hij (hq (P_ext k (le_antisymm h'' k')))
  · by_cases e : q i 0 = q j 0
    · linarith [kR fun r => e ▸ hle r]
    · have := k1 i e
      have h2 := lt_of_le_of_ne (hle j) (Ne.symm e)
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
      linarith
  · linarith [(circ_between hab hx hx1).2, hle b]

/-- **A short move and a long one never meet.** -/
theorem short_long_ne (hq : Function.Injective q) {a b : Fin n}
    (h1 : ∀ r, q r 0 ≠ q i 0 → |x 0 - q i 0| < |q r 0 - q i 0| / 3)
    (h3 : ∀ c d, q c 1 = q d 1 → q c 0 < q d 0 → (q c 1 ≠ q i 1 ∨ q i 1 < x 1) → ¬ RatPt (q c) (q d) x)
    (h4 : q i 1 < x 1 ∨ (∀ r, q r 0 ≠ q i 0 → q i 1 - x 1 < |q r 0 - q i 0| / 3) ∨
        ∃ A B, q A 1 = q B 1 ∧ q i 1 < q A 1 ∧ q A 0 < q i 0 ∧ q i 0 < q B 0 ∧ OnCirc (q A) (q B) x)
    (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hj : OnCirc (q a) (q b) (q j))
    (sj : ∀ k, k ≠ j → SeesOpaque q j k → OnCirc (q a) (q b) (q k)) (hlow : ∀ k ∈ Bod q a b, q k 1 < q a 1)
    (hx : OnCirc (q a) (q b) x) (hx1 : x 1 < q a 1) (hr : RatPt (q a) (q b) x)
    (hd : 2 / 3 * radius (q a) (q b) ≤ q a 1 - x 1) (hne : x ≠ q j) : False := by
  have hv : q a 1 = q i 1 := by
    by_contra h; exact h3 a b hl hab (Or.inl h) hr
  have hup : ¬ q i 1 < x 1 := fun h => by linarith
  obtain ⟨x0, x1⟩ := circ_between hab hx hx1
  have hrad : radius (q a) (q b) = (q b 0 - q a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hends : i = a ∨ i = b := by
    rcases lt_trichotomy (q i 0) (q a 0) with h | h | h
    · have := h1 a h.ne'
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this; linarith
    · exact Or.inl (hq (P_ext h hv.symm))
    rcases lt_trichotomy (q i 0) (q b 0) with h' | h' | h'
    · have := nobody_inside hq hj sj i
      rw [hrad, ← hv] at this
      unfold midX at this
      nlinarith
    · exact Or.inr (hq (P_ext h' (hv.symm.trans hl)))
    · have := h1 b h'.ne
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this; linarith
  rcases h4.resolve_left hup with h | ⟨A, B, hAB, hA, hA0, hB0, hC⟩
  · unfold radius at hd
    rcases hends with rfl | rfl
    · have := h b hab.ne'; linarith
    · have := h a hab.ne
      rw [abs_sub_comm] at this; linarith
  · refine down_avoids hq hl hab hj sj hlow hAB (by rw [hv]; exact hA) ?_ ?_ hx hx1 hne hC
    · rcases hends with rfl | rfl <;> linarith
    · rcases hends with rfl | rfl <;> linarith

/-- **Two robots with different places never have one target.** -/
theorem kind5_ne (hm : 0 < m) (hq : Function.Injective q) (hij : i ≠ j) (h : Kind5 m q col i x)
    (h' : Kind5 m q col j x) : False := by
  by_cases s : x = q i
  · exact stay5_ne hm hq hij s h'
  by_cases s' : x = q j
  · exact stay5_ne hm hq hij.symm s' h
  have hc := h
  have hc' := h'
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2, -, -, h3, h4⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, hr, hd, K⟩
  · exact s h
  · exact left5_ne hq hij h1 h2 hc' s'
  · exact right5_ne hq hij h1 h2 hc' s'
  all_goals
    rcases h' with h' | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k0, k1, k2, -, -, k3, k4⟩ |
      ⟨a', b', hl', hab', hi', si', hlow', hx', hx1', hr', hd', K'⟩
  · exact s' h'
  · exact left5_ne hq hij.symm k1 k2 hc s
  · exact right5_ne hq hij.symm k1 k2 hc s
  · by_cases e : q i 0 = q j 0
    · have hy : q i 1 ≠ q j 1 := fun h => hij (hq (P_ext e h))
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rcases lt_or_gt_of_ne hy with h | h
      · linarith [a2 j e.symm h]
      · linarith [b2 i e h]
      · linarith [a2 j e.symm h, b2 i e h]
      · linarith
      · linarith
      · linarith [a2 j e.symm h, b2 i e h]
      · linarith [b2 i e h]
      · linarith [a2 j e.symm h]
    · have u1 := h1 j (Ne.symm e)
      have u2 := k1 i e
      have u3 := abs_sub_le (q i 0) (x 0) (q j 0)
      rw [abs_sub_comm (q i 0) (x 0)] at u3
      rw [abs_sub_comm (q j 0) (q i 0)] at u1
      linarith [abs_nonneg (q i 0 - q j 0)]
  · exact short_long_ne hq h1 h3 h4 hl' hab' hi' si' hlow' hx' hx1' hr' hd' s'
  · exact s' h'
  · exact left5_ne hq hij.symm k1 k2 hc s
  · exact right5_ne hq hij.symm k1 k2 hc s
  · exact short_long_ne hq k1 k3 k4 hl hab hi si hlow hx hx1 hr hd s
  · exact kind3_ne hm hq hij K K'

/-- **The kinds do not depend on the sign of the frame.** -/
theorem kind5_mirror (hm : 0 < m) {p : Config n} (h : Kind5 m (fun j => flip (-1) (p j)) col i (flip (-1) x)) :
    Kind5 m p col i x := by
  have e : ∀ u v : ℝ, |(-1) * u - (-1) * v| = |u - v| := fun u v => by
    rw [show (-1) * u - (-1) * v = -(u - v) by ring, abs_neg]
  have e2 : ∀ u v : ℝ, (-1) * u = (-1) * v ↔ u = v := fun u v => by constructor <;> intro h <;> linarith
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2, hL, hR, h3, h4⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, hr, hd, K⟩
  · exact .stay (Distinct.flip_injective neg_pm h)
  · simp only [flip_fst, flip_snd] at h1 h2
    refine .right (fun r hr => ?_) (by linarith)
    rcases h1 r hr with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, h'⟩
  · simp only [flip_fst, flip_snd] at h1 h2
    refine .left (fun r hr => ?_) (by linarith)
    rcases h1 r hr with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, h'⟩
  · simp only [flip_fst, flip_snd, e, e2, ne_eq] at h0 h1 h2 hL hR h3 h4
    refine .short h0 h1 h2 (fun h => ?_) (fun h => ?_) (fun c d k1 k2 k3 k4 => ?_) ?_
    · linarith [hR fun r => by linarith [h r]]
    · linarith [hL fun r => by linarith [h r]]
    · exact h3 d c k1.symm (by linarith) (by rw [← k1]; exact k3) (rat_flip k1.symm k4)
    · refine h4.imp id (Or.imp id ?_)
      rintro ⟨A, B, h5, h6, h7, h8, h9⟩
      exact ⟨B, A, h5.symm, by rw [← h5]; exact h6, by linarith, by linarith, (circ_flip h5).1 h9⟩
  · simp only [flip_fst, flip_snd] at hl hab hx1 hd
    have hab' : p b 0 < p a 0 := by linarith
    have hB : Bod (fun j => flip (-1) (p j)) a b = Bod p b a := by
      ext j; rw [mem_bod, mem_bod, circ_flip hl]; tauto
    have hlow' : ∀ j ∈ Bod p b a, p j 1 < p b 1 := fun j hj => by
      have := hlow j (hB ▸ hj); simp only [flip_snd] at this; rw [← hl]; exact this
    have hrad : radius (flip (-1) (p a)) (flip (-1) (p b)) = radius (p b) (p a) := by
      unfold radius; rw [flip_fst, flip_fst, e, abs_sub_comm]
    refine .long b a hl.symm hab' ((circ_flip hl).1 hi)
      (fun j h1 h2 => (circ_flip hl).1 (si j h1 ((sees_flip neg_pm p i j).2 h2)))
      hlow' ((circ_flip hl).1 hx) (by rw [← hl]; exact hx1) ?_ (by rw [← hrad, ← hl]; exact hd) (kind3_mirror hm K)
    have := rat_flip (a := flip (-1) (p b)) (b := flip (-1) (p a)) (y := flip (-1) x)
      (by simp only [flip_snd]; exact hl.symm) hr
    rwa [flip_neg, flip_neg, flip_neg] at this

end Kinds

/-! ## Long moves end deep -/

section Deep

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}
  {u : ℝ × ℝ}

theorem deep_sin (hm : 0 < m) {t : ℝ} (h0 : E.alpha / 2 ≤ t) (h1 : t ≤ Real.pi / 2) :
    -Real.sin t ≤ -Real.sin (E.alpha / 2) := by
  have := RevisedThree.alpha_bounds (D := E) hm
  exact neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h0)

theorem deep_grid (hm : 0 < m) (e : ℝ) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ E.I) :
    (E.grid e f).2 ≤ -Real.sin (E.alpha / 2) := by
  rw [grid_snd]
  refine deep_sin hm ?_ (grid_ang hm h2).2
  have : (1 : ℝ) ≤ f := by exact_mod_cast h1
  nlinarith [alpha_pos (D := E) hm]

theorem deep_arc (hm : 0 < m) (h : E.Arc u) : u.2 ≤ -Real.sin (E.alpha / 2) := by
  have hI : (2 : ℝ) ≤ E.I := by exact_mod_cast two_le_I (E := E) hm
  have ha := alpha_pos (D := E) hm
  have h2 := I_alpha (D := E) hm
  exact h.2.le.trans (deep_sin hm (by nlinarith) (by nlinarith))

/-- **Every long move of the stages 3 to 5 goes at least half a grid step below the diameter**, in the chart. -/
theorem act_deep (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I)
    (hu : act3 E g = .go u) : u = w i ∨ u.2 ≤ -Real.sin (E.alpha / 2) := by
  have cmd : ∀ (two : Prop) v, v = cmd2 E two → v = w i ∨ v.2 ≤ -Real.sin (E.alpha / 2) := by
    rintro two v rfl
    exact (H.cmd2_spec hm two).imp id fun h => deep_arc hm h.1
  rcases H.act_prot hm hN hB hu with h | ⟨-, -, hP⟩
  · exact Or.inl h
  rcases hP with ⟨h, -⟩ | ⟨hi, -, -, e, he, -, h2⟩ | ⟨hi, h0, hG, hA, l, hl, hli, hlA, -, -⟩ |
    ⟨hi, h0, hG, hA, hn, h⟩ | ⟨hi, h0, hG, hA, l, hl, hlA, hs, t, ht, hc, h⟩ |
    ⟨hi, h0, hG, hA, l, hl, hlA, hn, hc, hlow, hs, f, h1, h2, h3, -⟩ | ⟨hi, h0, hG, hn, -, -, -⟩
  · unfold act3 at hu
    split_ifs at hu <;> exact absurd (H.heir_of h) ‹_›
  · refine Or.inr ?_
    rw [h2]
    refine deep_grid hm e (Nat.succ_pos _) (le_trans ?_ hB.le)
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, fun h => lt_irrefl _ h.2⟩)
  · have hu' : lead3 E = .go u := by
      have hA' : E.Arc E.me := by rw [H.me]; exact hA
      have hG' := H.gridOK.2 hG
      unfold act3 at hu
      split_ifs at hu
      exact hu
    have hne : E.arcs.Nonempty := ⟨_, H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩⟩
    have hs : side (w i) = 1 ∨ side (w i) = -1 := by
      have h1 := hG.1 i H.own l hl hli.symm hA hlA
      exact side_pm (z := w i) (fun h => by
        have : side (w i) = 0 := by unfold side; rw [h]; simp
        rw [this, zero_mul] at h1; norm_num at h1)
    have hme : side E.me = side (w i) := by rw [H.me]
    unfold lead3 at hu'
    split_ifs at hu' with c1 c2 c3 c4
    · injection hu' with hu'; exact cmd _ _ hu'.symm
    · injection hu' with hu'
      rw [hme] at hu'
      rw [← hu']
      exact (H.nothing_spec hm hs).imp id fun h => deep_arc hm h.1
    · injection hu' with hu'
      obtain ⟨f1, f2, -⟩ := H.free_target hm (side E.me) le_rfl hm
      rw [← hu']; exact Or.inr (deep_grid hm _ f1 f2.le)
    · unfold leadTwo3 at hu'
      split_ifs at hu' with d1 d2
      · injection hu' with hu'
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        have hkn := k_lt_n (E := E)
        unfold View.leaveTo at hu'
        split_ifs at hu' with d3
        · obtain ⟨f1, f2, -⟩ := H.free_target hm (side E.me) (j := E.code d1.choose.1 - 1) (by omega) (by omega)
          rw [← hu']; exact Or.inr (deep_grid hm _ f1 f2.le)
        · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := E.code d1.choose.1 - 1) (t := E.n + E.rank d1.choose.2)
            (by omega) (by omega) (by omega) (by omega)
          rw [← add_assoc] at f1 f2
          change 1 ≤ E.markSlot _ _ at f1
          change E.markSlot _ _ < _ at f2
          rw [← hu']; exact Or.inr (deep_grid hm _ f1 f2.le)
      · injection hu' with hu'
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        rw [← hu', hme]
        exact Or.inr (deep_arc hm (Reads.codePt_spec (E := E) hm hs (Reads.small_lt_G (by omega))).1)
    · injection hu' with hu'; exact cmd _ _ hu'.symm
  · rcases h with h | ⟨-, f, h1, h2, h3, -⟩
    · exact Or.inr (deep_arc hm h)
    · rw [h3]; exact Or.inr (deep_grid hm _ h1 h2.le)
  · rcases h with ⟨-, -, f, h1, h2, h3⟩ | ⟨-, h3⟩
    · rw [h3]; exact Or.inr (deep_grid hm _ h1 h2.le)
    · rw [h3, heir_snd]; exact Or.inr le_rfl
  · rw [h3]; exact Or.inr (deep_grid hm _ h1 h2.le)
  · have hu' : unled3 E g = .go u := by
      have hA' : ¬ E.Arc E.me := by rw [H.me]; exact hn i hi
      have hne : ¬ E.arcs.Nonempty := fun ⟨o, ho⟩ => by
        obtain ⟨j, h1, -, h3, -⟩ := H.mem_arcs.1 ho; exact hn j h1 h3
      have hG' := H.gridOK.2 hG
      unfold act3 at hu
      split_ifs at hu
      exact hu
    unfold unled3 at hu'
    split_ifs at hu' with c1 c2 c3
    · unfold goIn3 at hu'; split_ifs at hu'
    · injection hu' with hu'; exact cmd _ _ hu'.symm

/-- **In the plane a long move ends at least two thirds of the radius below the diameter**, for a palette of two colours or
more. -/
theorem go_deep (hm : 2 ≤ m) {D : View m} {a b z : P} (S : Finset P) (hab : a 0 < b 0) (hT : Target u)
    (hu : u.2 ≤ -Real.sin (D.alpha / 2)) : 2 / 3 * radius a b ≤ a 1 - perform3 D a b z S (.go u) 1 := by
  have hm0 : 0 < m := by omega
  have hR := radius_pos' hab
  obtain ⟨e, he, q, h0, h1, rfl⟩ := hT
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm0
  have h2 : D.alpha / 2 ≤ q * Real.pi := by
    by_contra h
    have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) a1.le (not_le.1 h)
    have h4 : (polar e (q * Real.pi) 1).2 = -Real.sin (q * Real.pi) := by simp [polar]
    rw [h4] at hu; linarith
  obtain ⟨c0, c1⟩ := warp_low hm0 h2 h1
  obtain ⟨-, -, k2, k3, -⟩ := warp_rat (D := D) hm0 h0 h1
  have x1 : perform3 D a b z S (.go (polar e (q * Real.pi) 1)) 1 = a 1 - radius a b * Real.sin (warp D (q * Real.pi)) := by
    simp only [perform3]
    rw [bend_polar (warp_half hm0) he h0 h1]
    simp [Program.perform, polar]; ring
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi k2.le (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq (warp D (q * Real.pi))
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have c2 : (4 / 5 : ℝ) / m ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h5 : 2 / 3 ≤ Real.sin (warp D (q * Real.pi)) := by nlinarith
  rw [x1]
  nlinarith

end Deep

/-! ## Every target of the rule is of one of the kinds -/

section Local

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {i : Fin n} {x : P} {χ : Choice}

theorem horiz_all (hq : Function.Injective q) {r : Fin n} (hr : q r 0 ≠ q i 0) :
    horiz (q i) ((globalView col q i).image Prod.fst) ≤ |q r 0 - q i 0| := by
  obtain ⟨y, hy, t, t0, t1, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => hr (by rw [e]))
  have hy0 : y 0 ≠ q i 0 := fun e => by
    rw [e, sub_self] at e0
    exact (mul_ne_zero t0.ne' (sub_ne_zero.2 hr)) e0.symm
  have h3 := horiz_le hy hy0
  rw [e0, abs_mul, abs_of_pos t0] at h3
  exact h3.trans (by nlinarith [abs_nonneg (q r 0 - q i 0)])

/-- A short move, as the observer sees it. -/
theorem short5_kind (hq : Function.Injective q) (hG : Good5 ((globalView col q i).image Prod.fst) (q i) x)
    (h0 : x 0 ≠ q i 0) (h1 : |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3)
    (h2 : (q i 1 < x 1 ∧ ∀ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 → q i 1 < y 1 →
        x 1 - q i 1 < (y 1 - q i 1) / 3) ∨
      (x 1 < q i 1 ∧ ∀ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 → y 1 < q i 1 →
        q i 1 - x 1 < (q i 1 - y 1) / 3))
    (hL : (∀ r, q i 0 ≤ q r 0) → q i 0 < x 0) (hR : (∀ r, q r 0 ≤ q i 0) → x 0 < q i 0)
    (h4 : q i 1 < x 1 ∨ q i 1 - x 1 < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∨
        ∃ A B, q A 1 = q B 1 ∧ q i 1 < q A 1 ∧ q A 0 < q i 0 ∧ q i 0 < q B 0 ∧ OnCirc (q A) (q B) x) :
    Kind5 m q col i x := by
  refine .short h0 (fun r hr => ?_) ?_ hL hR (fun c d k1 k2 k3 => good5_avoids hq hG k1 k2 k3)
    (h4.imp id (Or.imp (fun h r hr => ?_) id))
  · linarith [horiz_all (col := col) hq hr]
  · refine h2.imp (fun h => ⟨h.1, fun r hr hr1 => ?_⟩) fun h => ⟨h.1, fun r hr hr1 => ?_⟩
    · obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr1))
      rw [hr, sub_self, mul_zero] at e0
      have h5 := mul_pos t0 (sub_pos.2 hr1)
      have := h.2 y hy (by linarith) (by linarith)
      nlinarith
    · obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr1))
      rw [hr, sub_self, mul_zero] at e0
      have h5 := mul_pos t0 (sub_pos.2 hr1)
      have := h.2 y hy (by linarith) (by linarith)
      nlinarith
  · linarith [horiz_all (col := col) hq hr]

variable {S : Finset P} {z a b : P}

theorem aim5_eq (hχ : Chooser χ) (f : ℝ × ℝ → P) : ∃ w, Unit2 w ∧ aim5 χ S z f = f w := ⟨_, hχ.unit _, rfl⟩

theorem near_below {r : P} (hr : r ∈ S) (h0 : r 0 = z 0) (h1 : r 1 < z 1) : near z S ≤ z 1 - r 1 := by
  have h := Distinct.lowOf_le hr fun q => dist q z
  have e : dist r z = z 1 - r 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h0, sub_self, abs_zero,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _), abs_of_neg (by linarith)]
    ring
  rw [e] at h; exact h

/-- A step sideways by a share of at most a third of the way to the next column, inwards. -/
theorem inward_step {w k : ℝ} (w0 : 0 < w) (w1 : w < 1) (k0 : 0 < k) (hk : k ≤ horiz z S / 3)
    (hx : x 0 = z 0 + w * (inward a b z * k)) :
    x 0 ≠ z 0 ∧ |x 0 - z 0| < horiz z S / 3 ∧ (z 0 ≤ midX a b → z 0 < x 0) ∧ (midX a b < z 0 → x 0 < z 0) := by
  have h2 : 0 < w * k := mul_pos w0 k0
  have h3 : w * k < k := by nlinarith
  unfold inward at hx
  split_ifs at hx with h
  · have e : x 0 - z 0 = -(w * k) := by rw [hx]; ring
    refine ⟨fun h' => by linarith, ?_, fun h' => absurd h (not_lt.2 h'), fun _ => by linarith⟩
    rw [e, abs_neg, abs_of_pos h2]; linarith
  · have e : x 0 - z 0 = w * k := by rw [hx]; ring
    refine ⟨fun h' => by linarith, ?_, fun _ => by linarith, fun h' => absurd h' h⟩
    rw [e, abs_of_pos h2]; linarith

/-- **A shift along the semicircle**, for every choice: the step is short, and the rise less than a quarter of the distance
to the nearest robot.  The argument is that of `RevisedThree.slide_up`. -/
theorem slide5_short (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z)
    (hlt : z 1 < a 1) : slide5By χ a b z S 0 ≠ z 0 ∧ |slide5By χ a b z S 0 - z 0| < horiz z S / 3 ∧
      z 1 < slide5By χ a b z S 1 ∧ slide5By χ a b z S 1 < z 1 + near z S / 4 := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have h4 := slideStep_pos hab ha hz h1 hlt
  have hR := radius_pos' hab
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have ha' := horiz_le ha h1.ne
  have hb' := horiz_le hb h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  refine ⟨?_, ?_, slide5_up hχ hab ha hz hC hlt, ?_⟩
  all_goals
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := S) (z := z) hχ
      fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
    have e' : slide5By χ a b z S = lower a b (z 0 + away a b z * (w.1 * slideStep a b z S)) := by
      unfold slide5By; rw [e]; congr 1; ring
    have d0 : 0 < w.1 * slideStep a b z S := mul_pos w0 h4
    have d1 : w.1 * slideStep a b z S < slideStep a b z S := by nlinarith
    have d2 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
    have d3 : slideStep a b z S * (12 * radius a b) ≤ near z S * (a 1 - z 1) := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    generalize w.1 * slideStep a b z S = d at *
    rw [e']
  · show z 0 + away a b z * d ≠ z 0
    rcases away_pm a b z with h | h <;> rw [h] <;> intro h' <;> linarith
  · show |z 0 + away a b z * d - z 0| < _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos d0]
    rcases away_pm a b z with h | h <;> rw [h] <;> norm_num <;> linarith
  · have hx : (z 0 + away a b z * d - midX a b) ^ 2 ≤ (z 0 - midX a b) ^ 2 + 3 * radius a b * d ∧
        (z 0 + away a b z * d - midX a b) ^ 2 ≤ radius a b ^ 2 := by
      unfold midX
      rcases away_cases a b z with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> unfold midX at h' <;> rw [hr] <;>
        constructor <;> nlinarith
    have hs := Real.sq_sqrt (sub_nonneg.2 hx.2)
    have hs0 := Real.sqrt_nonneg (radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2)
    show a 1 - √(radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2) < z 1 + near z S / 4
    set p := √(radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2)
    have hD : 0 < a 1 - z 1 := by linarith
    have hC' : (z 0 - midX a b) ^ 2 + (a 1 - z 1) ^ 2 = radius a b ^ 2 := by
      unfold OnCirc at hC; linear_combination hC
    have h7 := away_sq (a := a) (b := b) (z := z) d0
    have k1 : p < a 1 - z 1 := by nlinarith
    have k2 : (a 1 - z 1 - p) * (a 1 - z 1) ≤ 3 * radius a b * d := by nlinarith
    have k3 : (a 1 - z 1 - p) * (a 1 - z 1) < near z S / 4 * (a 1 - z 1) := by nlinarith
    linarith [lt_of_mul_lt_mul_right k3 hD.le]

/-- **At a dive nobody in sight is above the robot in its column**, by general position; from the proof of
`ThreeDistinct.dive_short`. -/
theorem dive_alone {a b : P} (hab : a 0 < b 0) (V : Finset (P × Fin m)) (hA : ∀ q, ¬ Above a b (V.image Prod.fst) q)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) {r : ℝ}
    (h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = .jump r) {y : P} (hy : y ∈ V.image Prod.fst)
    (h0 : y 0 = z 0) (h3 : z 1 < y 1) : False := by
  obtain ⟨hL, -, -⟩ := act3_jump h
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hR := radius_pos' hab
  have q1 : y 1 < a 1 := by
    by_contra h'
    exact hA y ⟨hy, fun e => by rw [e] at h0; linarith, fun e => by rw [e] at h0; linarith, not_lt.1 h'⟩
  obtain ⟨o, ho, hoq⟩ := Finset.mem_image.1 hy
  have hmem : Program.unit a b y ∈ insert (viewAt a b z V).me ((viewAt a b z V).seen.image Prod.fst) := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(Program.unit a b o.1, o.2), ?_, by rw [hoq]⟩)
    exact Finset.mem_image_of_mem (fun o : P × Fin m => (Program.unit a b o.1, o.2)) ho
  have hno : ¬ OnC (Program.unit a b y) := by
    rw [unit_onC hab]
    intro h'
    unfold OnCirc at hC h'
    rw [h0] at h'
    nlinarith
  have h4 := hL.2.2.1 (Program.unit a b y) hmem hno (Program.unit a b z) (Finset.mem_insert_self _ _)
    (fun e => by rw [unit_inj hab e] at h3; exact lt_irrefl _ h3)
  refine h4.1 ?_
  unfold Program.unit; simp only; rw [h0]

theorem span_pos {A : Finset P} {y y' : P} (h : y ∈ A) (h' : y' ∈ A) (hne : y 1 < y' 1) : 0 < span A := by
  have h1 := Distinct.le_highOf h fun q : P => q 0
  have h2 := Distinct.lowOf_le h fun q : P => q 0
  have h3 := Distinct.le_highOf h' fun q : P => q 1
  have h4 := Distinct.lowOf_le h fun q : P => q 1
  simp only at h1 h2 h3 h4
  unfold span; linarith

theorem far_out {A : Finset P} (hz : z ∈ A) (h : 0 < span A) : farL A 0 < z 0 ∧ z 0 < farR A 0 := by
  have h1 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨z, hz⟩
  have h2 := mul_pos h1 h
  have h3 := Distinct.lowOf_le hz fun q : P => q 0
  have h4 := Distinct.le_highOf hz fun q : P => q 0
  simp only at h3 h4
  constructor
  · show lowOf A (fun q => q 0) - A.card * span A < z 0
    linarith
  · show z 0 < highOf A (fun q => q 0) + A.card * span A
    linarith

variable (hq : Function.Injective q)
include hq

/-- **A short move down.** -/
theorem sink5_kind (hχ : Chooser χ) {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hb : q b ∈ (globalView col q i).image Prod.fst) (hab : q a 0 < q b 0) :
    Kind5 m q col i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := by
  have hz := own_not (col := col) (i := i) hq
  set S := (globalView col q i).image Prod.fst
  have hc : ∃ y ∈ S, y 0 ≠ q i 0 := by
    by_cases h : q a 0 = q i 0
    · exact ⟨q b, hb, fun h' => by linarith⟩
    · exact ⟨q a, ha, h⟩
  have hh := horiz_pos hc
  obtain ⟨l1, l2⟩ := sink_low (a := q a) (b := q b) hχ hc hz
  obtain ⟨s0, s1, s2, s3⟩ : sinkBy χ (q a) (q b) (q i) S 0 ≠ q i 0 ∧ _ ∧ _ ∧ _ := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := S) (z := q i) hχ fun w =>
      !₂[q i 0 + w.1 * (inward (q a) (q b) (q i) * (horiz (q i) S / 3)),
        q i 1 - w.2 * (min (near (q i) S) (horiz (q i) S) / 3)]
    exact inward_step (x := sinkBy χ (q a) (q b) (q i) S) (S := S) (a := q a) (b := q b) w0 w1
      (by positivity : 0 < horiz (q i) S / 3) le_rfl (by unfold sinkBy; rw [e]; rfl)
  refine short5_kind hq (sink_good5 hχ hc hz) s0 s1 (Or.inr ⟨l1, fun y hy y0 y1 => ?_⟩) (fun h => s2 ?_)
    (fun h => s3 ?_) (Or.inr (Or.inl ?_))
  · have := near_below hy y0 y1
    linarith [min_le_left (near (q i) S) (horiz (q i) S)]
  · unfold midX; linarith [h a]
  · unfold midX; linarith [h b]
  · linarith [min_le_right (near (q i) S) (horiz (q i) S)]

/-- **The way down onto the semicircle.** -/
theorem down5_kind (hχ : Chooser χ) {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hlt : q i 1 < q a 1) (hD : InDisc (q a) (q b) (q i)) (hC : ¬ OnCirc (q a) (q b) (q i))
    (hcol : ¬ ∃ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 ∧ y 1 < q i 1) :
    Kind5 m q col i (downBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := by
  have hz := own_not (col := col) (i := i) hq
  set S := (globalView col q i).image Prod.fst
  have hbt : q a 0 < q i 0 ∧ q i 0 < q b 0 := by
    have hr : radius (q a) (q b) = (q b 0 - q a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    have h3 : 0 < (q i 1 - q a 1) ^ 2 := by have := sub_ne_zero.2 hlt.ne; positivity
    unfold InDisc midX at hD
    rw [hr] at hD
    have h4 := abs_lt_of_sq_lt_sq' (show (q i 0 - (q a 0 + q b 0) / 2) ^ 2 < ((q b 0 - q a 0) / 2) ^ 2 by linarith)
      (by linarith)
    constructor <;> linarith [h4.1, h4.2]
  have hc : ∃ y ∈ S, y 0 ≠ q i 0 := ⟨q a, ha, hbt.1.ne⟩
  have hh := horiz_pos hc
  have hg := gap_pos hab hD hC
  obtain ⟨l1, l2⟩ := down_low hχ hc hab hD hC hlt
  obtain ⟨s0, s1, -, -⟩ : downBy χ (q a) (q b) (q i) S 0 ≠ q i 0 ∧ _ ∧ _ ∧ _ := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := S) (z := q i) hχ fun w =>
      lower (q a) (q b) (q i 0 + w.1 * (inward (q a) (q b) (q i) * min (horiz (q i) S / 3) (gap (q a) (q b) (q i))))
    exact inward_step (x := downBy χ (q a) (q b) (q i) S) (S := S) (a := q a) (b := q b) w0 w1
      (lt_min (by positivity) hg) (min_le_left _ _) (by unfold downBy; rw [e]; rfl)
  exact short5_kind hq (down_good5 hχ hc hab hD hC) s0 s1 (Or.inr ⟨l2, fun y hy y0 y1 => absurd ⟨y, hy, y0, y1⟩ hcol⟩)
    (fun h => absurd (h a) (not_le.2 hbt.1)) (fun h => absurd (h b) (not_le.2 hbt.2))
    (Or.inr (Or.inr ⟨a, b, hl, hlt, hbt.1, hbt.2, l1⟩))

/-- A short move up from the semicircle. -/
theorem up5_kind {a b : Fin n} (hab : q a 0 < q b 0) (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1)
    (hG : Good5 ((globalView col q i).image Prod.fst) (q i) x) (h0 : x 0 ≠ q i 0)
    (h1 : |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3) (h2 : q i 1 < x 1)
    (h3 : ∀ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 → q i 1 < y 1 → x 1 - q i 1 < (y 1 - q i 1) / 3) :
    Kind5 m q col i x := by
  have hbt := circ_between hab hC hlt
  exact short5_kind hq hG h0 h1 (Or.inl ⟨h2, h3⟩) (fun h => absurd (h a) (not_le.2 hbt.1))
    (fun h => absurd (h b) (not_le.2 hbt.2)) (Or.inl h2)

/-- **A shift with the choice `χ`.** -/
theorem slide5_kind (hχ : Chooser χ) {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hb : q b ∈ (globalView col q i).image Prod.fst) (hab : q a 0 < q b 0) (hC : OnCirc (q a) (q b) (q i))
    (hlt : q i 1 < q a 1) : Kind5 m q col i (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := by
  have hz := own_not (col := col) (i := i) hq
  obtain ⟨s0, s1, s2, s3⟩ := slide5_short hχ hab ha hb hz hC hlt
  refine up5_kind hq hab hC hlt (slide5_good5 hχ hab ha hb hz hC hlt) s0 s1 s2 fun y hy y0 y1 => ?_
  linarith [near_column hy y0 y1, near_pos (z := q i) ⟨_, ha⟩ hz]

/-- **The shift `.project` of the stages 3 to 5**, with the choice of the library. -/
theorem project5_kind {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hb : q b ∈ (globalView col q i).image Prod.fst) (hab : q a 0 < q b 0) (hC : OnCirc (q a) (q b) (q i))
    (hlt : q i 1 < q a 1) : Kind5 m q col i (slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := by
  have hz := own_not (col := col) (i := i) hq
  obtain ⟨hG, s0, s1, -⟩ := slide_short hab ha hb hz hC hlt
  obtain ⟨s2, s3⟩ := slide_up hab ha hb hz hC hlt
  refine up5_kind hq hab hC hlt (good5_of_good hG) s0 s1 s2 fun y hy y0 y1 => ?_
  linarith [near_column hy y0 y1, near_pos (z := q i) ⟨_, ha⟩ hz]

/-- **No shift `.project` meets a long move**, whoever is hidden: `RevisedFive.slide5_avoids` for the shift that keeps the choice
of the library. -/
theorem project_avoids {a b : P} {r r' : Fin n} (hab : a 0 < b 0) (ha : a ∈ (globalView col q i).image Prod.fst)
    (hb : b ∈ (globalView col q i).image Prod.fst) (hC : OnCirc a b (q i)) (hlt : q i 1 < a 1) (hl : q r 1 = q r' 1)
    (hr : q r 0 < q r' 0) : ¬ RatPt (q r) (q r') (slide a b (q i) ((globalView col q i).image Prod.fst)) :=
  good5_avoids hq (good5_of_good (slide_good hab ha hb (own_not hq) hC hlt)) hl hr
    (Or.inr (slide_up hab ha hb (own_not hq) hC hlt).1)

omit hq in
/-- **A long move**, from its kind in the third revision and its depth in the chart. -/
theorem go5_kind (hm : 2 ≤ m) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1)
    {u : ℝ × ℝ} (hT : Target u) (hd : u.2 ≤ -Real.sin ((cv q col a b i).alpha / 2))
    (K : Kind3 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
      ((globalView col q i).image Prod.fst) (.go u))) :
    Kind5 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
      ((globalView col q i).image Prod.fst) (.go u)) := by
  have hm0 : 0 < m := by omega
  obtain ⟨g1, g2, g3, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm0 (z := q i)
    ((globalView col q i).image Prod.fst) hab hT
  have e : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm0)
  rw [e] at hd
  exact .long a b hl hab hi si hlow g1 g2 g3 (go_deep hm _ hab hT hd) K

/-- **An end goes inside.** -/
theorem leave5_kind (hm : 0 < m) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) {s : ℝ}
    (hs : (i = a ∧ s = -1) ∨ (i = b ∧ s = 1))
    (hL : Leaves3 (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) s) :
    Kind5 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
      ((globalView col q i).image Prod.fst) (.go ((cv q col a b i).grid s (freeIdx (cv q col a b i) s)))) := by
  have K := leave_kind (col := col) (i := i) hm hq hl hab hs hL
  have hm2 : 2 ≤ m := le_trans hL.2.2.1 (k_le _)
  have hC := hL.2.1
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have hi : OnCirc (q a) (q b) (q i) := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ca
    · exact cb
  have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    by_cases ha : q j = q a
    · rw [ha]; exact ca
    by_cases hb : q j = q b
    · rw [hb]; exact cb
    exact (hC _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) ha hb).2
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := mem_bod.1 hj
    have hji : j ≠ i := fun e => by
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 (e.trans h)
      · exact h2 (e.trans h)
    exact (hC _ (mem_vis.2 ⟨j, hji, long_sees_circ hq hi si h3 hji, rfl⟩) (fun e => h1 (hq e))
      fun e => h2 (hq e)).1
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := cv q col a b i) hm s
  exact go5_kind hm2 hl hab hi si hlow (target_grid hm (hs.symm.imp (fun h => h.2) fun h => h.2) f1 f2.le)
    (deep_grid hm s f1 f2.le) K

/-- **A robot between two robots `a`, `b` in sight.** -/
theorem between5_kind (hm : 0 < m) (hχ : Chooser χ) {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hb : q b ∈ (globalView col q i).image Prod.fst) (h1 : q a 0 ≤ q i 0) (h2 : q i 0 ≤ q b 0) :
    Kind5 m q col i
      (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  have K3 := between_kind (col := col) (i := i) hm hq ha hb h1 h2
  have ia : i ≠ a := fun e => hown (by rw [e] at ha ⊢; exact ha)
  have ib : i ≠ b := fun e => hown (by rw [e] at hb ⊢; exact hb)
  have hlev : (q i 1 = q a 1 ∨ q i 1 = q b 1) → q a 0 < q b 0 := fun h => by
    refine lt_of_le_of_ne (h1.trans h2) fun e => ?_
    rcases h with h | h
    · exact ia (hq (P_ext (by linarith) h))
    · exact ib (hq (P_ext (by linarith) h))
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with c2
    · exact sink5_kind hq hχ ha hb (hlev c2.1)
    · exact .stay rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact sink5_kind hq hχ ha hb hab
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact .stay rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact .stay rfl
    · exact sink5_kind hq hχ ha hb hab
    · exact down5_kind hq hχ ha hl hab hlt d1 c5 fun h => d3 (Or.inl h)
    · exact .stay rfl
  rw [ite_eq_left c5]
  have hS := slide5_kind hq hχ ha hb hab c5 hlt
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact .stay rfl
    | project => exact project5_kind hq ha hb hab c5 hlt
    | jump r =>
      obtain ⟨hG, s0, s1, s2⟩ := dive_short hm hab (globalView col q i) ha hb c6 c5 hlt h
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, -⟩ := dive_strip hm hab (globalView col q i) hL hU
      rw [← hr] at r0 r1
      exact up5_kind hq hab c5 hlt (good5_of_good hG) s0 s1 (dive_up hm hab ha hb c5 hlt r0 r1)
        fun y hy y0 y1 => (dive_alone hab (globalView col q i) c6 c5 hlt h hy y0 y1).elim
    | go u =>
      have hall := long_circ (globalView col q i) hab c6 d1 h
      have e : midRule3 (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) =
          perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
            ((globalView col q i).image Prod.fst) (.go u) := by
        unfold midRule3
        rw [ite_eq_right c1, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
        unfold circleRule3
        rw [ite_eq_left ⟨c6, d1⟩, h]
      rw [e] at K3
      obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
      have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, c5⟩
      have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
        rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
        · rw [h]; exact ca
        · rw [h]; exact cb
        · exact h.1
      have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
        by_cases e : j = i
        · rw [e]; exact hlt
        obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
        rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq c5 si j3 e, rfl⟩) with h | h | h
        · exact absurd (hq h) j1
        · exact absurd (hq h) j2
        · exact h.2
      have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab c5 si)
      have H := reads_cv (col := col) hm hq hl hab hi si hlow
      have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 :=
        fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
      have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
      have hme : u = cp (Num q m a b) (q a) (q b) (q i) →
          Kind5 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
            ((globalView col q i).image Prod.fst) (.go u)) := fun h => by
        refine .stay ?_
        rw [← cp_num (view_num (col := col) hm hq hl hab c5 si)] at h
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h]; exact bend_back hm _
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      rcases act_deep H hm hN0 hB h with h' | hd
      · exact hme h'
      rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
      · exact hme h'
      have hm2 : 2 ≤ m := by
        by_contra hm2
        have hk : (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k ≤ 1 := (k_le _).trans (by omega)
        unfold act3 at h
        rw [ite_eq_left hk] at h
        exact absurd h (by simp)
      exact go5_kind hm2 hl hab c5 si hlow hT hd K3
  · exact hS
  · exact .stay rfl
  · exact hS
  · exact .stay rfl

/-- **A terminal robot.** -/
theorem end5_kind (hm : 0 < m) (hT : LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
    RightTerm (q i) ((globalView col q i).image Prod.fst)) :
    Kind5 m q col i (endRule5 (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  have hsi := sight (col := col) (i := i) hq
  have hvis : ∀ y ∈ (globalView col q i).image Prod.fst, ∃ j, q j = y := fun y hy => by
    obtain ⟨j, -, -, h⟩ := mem_vis.1 hy; exact ⟨j, h⟩
  have hLK := fun a b => leave5_kind (col := col) (i := i) (a := a) (b := b) hq hm
  have hne : ∀ a b s, Leaves3 a b (q i) (globalView col q i) ((globalView col q i).image Prod.fst) s →
      ((globalView col q i).image Prod.fst).Nonempty := fun a b s h => by
    by_contra h'
    have h1 := h.2.2.1
    rw [Finset.image_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h')] at h1
    simp [View.k, viewAt] at h1
  set S := (globalView col q i).image Prod.fst with hS
  have hz := Finset.mem_insert_self (q i) S
  have hleft : LeftTerm (q i) S → 0 < span (insert (q i) S) → Kind5 m q col i (farL (insert (q i) S)) := fun h h' =>
    .left (fun r hr => Distinct.leftTerm_all hsi h _ ⟨r, hr, rfl⟩) (far_out hz h').1
  have hright : RightTerm (q i) S → 0 < span (insert (q i) S) → Kind5 m q col i (farR (insert (q i) S)) := fun h h' =>
    .right (fun r hr => Distinct.rightTerm_all hsi h _ ⟨r, hr, rfl⟩) (far_out hz h').2
  unfold endRule5
  split_ifs with c1 c2 c3 c4 c5
  · obtain ⟨-, y, hy, h1, -⟩ := c3
    exact hleft c2 (span_pos (Finset.mem_insert_of_mem hy) hz h1)
  · unfold endDest3
    split_ifs with d
    · obtain ⟨hbS, -⟩ := right_mem (hne _ _ _ d)
      obtain ⟨b, hb⟩ := hvis _ hbS
      have hab : q i 0 < q b 0 := by
        rw [hb]; rcases c2 _ hbS with h | ⟨h, -⟩
        · exact h
        · exact absurd h (c1.1 _ hbS)
      rw [← hb] at d ⊢
      exact hLK i b d.1 hab (Or.inl ⟨rfl, rfl⟩) d
    · exact .stay rfl
  · obtain ⟨hlv, y, hy, h1, -⟩ := c4
    exact hright (hT.resolve_left c2) (span_pos (Finset.mem_insert_of_mem hy) hz (by rw [← hlv]; exact h1))
  · have c5 := hT.resolve_left c2
    unfold endDest3
    split_ifs with d
    · obtain ⟨haS, -⟩ := left_mem (hne _ _ _ d)
      obtain ⟨a, ha⟩ := hvis _ haS
      have hab : q a 0 < q i 0 := by
        rw [ha]; rcases c5 _ haS with h | ⟨h, -⟩
        · exact h
        · exact absurd h (c1.1 _ haS)
      rw [← ha] at d ⊢
      exact hLK a i d.1 hab (Or.inr ⟨rfl, rfl⟩) d
    · exact .stay rfl
  all_goals
    have hsp : 0 < span (insert (q i) S) := by
      by_contra hsp
      refine c1 ⟨fun y hy h0 => ?_, fun y hy => ?_⟩
      · rcases lt_trichotomy (y 1) (q i 1) with h | h | h
        · exact hsp (span_pos (Finset.mem_insert_of_mem hy) hz h)
        · exact hown (P_ext h0 h ▸ hy)
        · exact hsp (span_pos hz (Finset.mem_insert_of_mem hy) h)
      · by_contra h
        exact hsp (span_pos hz (Finset.mem_insert_of_mem hy) (not_le.1 h))
  · exact hleft c5 hsp
  · exact hright (hT.resolve_left c5) hsp

/-- **Every target of the rule is of one of the kinds**, for every choice. -/
theorem rule5_kind (hm : 0 < m) (hχ : Chooser χ) : Kind5 m q col i (rule5By χ (q i) (globalView col q i)) := by
  unfold rule5By
  split_ifs with hT
  · exact end5_kind hq hm hT
  · obtain ⟨hL, hR⟩ := not_or.1 hT
    unfold LeftTerm at hL
    unfold RightTerm at hR
    push Not at hL hR
    obtain ⟨y, hy, h1, -⟩ := hL
    obtain ⟨y', hy', h1', -⟩ := hR
    obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
    obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
    obtain ⟨a, -, -, ea⟩ := mem_vis.1 haS
    obtain ⟨b, -, -, eb⟩ := mem_vis.1 hbS
    have := between5_kind (a := a) (b := b) (col := col) (i := i) hq hm hχ (by rw [ea]; exact haS)
      (by rw [eb]; exact hbS) (by rw [ea]; exact (ha y hy).trans h1) (by rw [eb]; exact h1'.trans (hb y' hy'))
    rwa [ea, eb] at this

end Local

/-! ## The statement -/

section Result

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice}

/-- **Every target of the fifth revision is of one of the kinds**, for every choice and every sign of the frame. -/
theorem dest5_kind (hm : 0 < m) (hχ : Chooser χ) {p : Config n} (hp : Function.Injective p) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (i : Fin n) : Kind5 m p col i (destOf (revisedFive χ) col s p i) := by
  have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
  have h := rule5_kind (col := col) (i := i) hq hm hχ
  have e : destOf (revisedFive χ) col s p i =
      flip s (rule5By χ (flip s (p i)) (globalView col (fun j => flip s (p j)) i)) := by
    unfold destOf; rw [view_flip hs]; rfl
  rw [e]
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id] at h ⊢; exact h
  · exact kind5_mirror hm (by rw [flip_neg]; exact h)

/-- **No two robots end a round of the fifth revision at one point**, for one choice. -/
theorem keepsDistinct_step5 (hχ : Chooser χ) : KeepsDistinct (step5 χ) := by
  intro n m col _ σ s p hs hp i j h
  by_contra hij
  have hm : 0 < m := Fin.pos (col i)
  have K : ∀ i, Kind5 m p col i (step5 χ n m col σ s p i) := fun i => by
    show Kind5 m p col i (stepOf (revisedFive χ) col σ s p i)
    unfold stepOf
    split_ifs
    · exact dest5_kind hm hχ hp (hs i) i
    · exact .stay rfl
  have hi := K i
  rw [h] at hi
  exact kind5_ne hm hp hij hi (K j)

/-- **`Distinct5` is true**: "without collision" (Theorem 1, p. 23), at the ends of the moves, for our fifth revision and for every
choice of the free places. -/
theorem distinct5 : Distinct5 := fun _ hχ => keepsDistinct_step5 hχ

end Result

end

end MobilityMatters.Survey.Separation.Opaque.FiveDistinct
