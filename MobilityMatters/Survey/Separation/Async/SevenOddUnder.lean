module

public import MobilityMatters.Survey.Separation.Async.SevenOddRising

/-!
# Seventh revision, seven robots, two colours: a signal for `f` with nobody at rest on the level

`SevenOddRising.rising_ends` ends a run after a signal for `f` under a level `v` if one other follower rests on `v`, or two rest on their rows.  `SevenOddRising.rising_none_rests` is a run after an `Entry` in which **nobody** else rests at the signal.
Then the level itself can fall while the others come down.  This file ends such runs **under hypotheses on the band of the pending targets, on the target of `f` and on the colours; the run of `rising_none_rests` meets them all** (`under_none_rests`).
The question without these hypotheses is **open**.

**Results.**

* `under_signal`: after an `Entry`, `f` obeys a signal, right or wrong, under `v`.  Every other follower is on `v` with a target between `B` and `v` (nobody has to rest), or rests on its row.  Within `261 * epochs` the start is over or all robots
  rest, or `f` is served (`RisingServed`) under `v` **or a lower level**.  The hypotheses are listed under *Status*.
* `under_signal_ends`: the same from the state `UnderAim` at any time of a frame, with no `Entry`, within `9 + SevenOddEqual.time n (δ / α)` epochs.
* `under_reach`, `under_sine`: how far the level can fall, and what a fall costs.
* `under_table`, `under_cost`, `under_second`, `under_three_falls`: the least cost of a fall from each signal point; after a fall from `N = 2` or `3` the only second fall that fits into the band `1/10` is from `6` to `5`; three falls from signal points of three different
  followers never fit.  These are statements on the signal points, not on runs.
* `under_band_num`: `UnderBand` in numbers for each of the six signals.
* `under_none_rests`: the run of `rising_none_rests` meets the hypotheses of `under_signal`, and so many epochs do pass.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states and the numbers here are ours and are not in the paper.

## How often the level can fall, and what a fall costs

The signal point for the column `u` and the rank `k` has the angle `N π/14` with `N = 2 (|u| - 1) + k`, from `1` to `6`; it is `sin (N π/14) / 3` under its level: about `.0742, .1446, .2078, .2606, .3003, .3250`.  A leader that leaves a signal point goes
only outwards, and not up while it is nearer than `2/5`.  So if it is later on the ray to a signal point with the angle `j π/14` under a level `Ξ`, then `j ≤ N`; for `j = N` it is the signal point of the same follower and the same rank, and for
`j < N` the level has fallen by at least the difference of the two depths (`under_reach`).  This is the cost of a fall:

| from `N` to `N - 1` | `2` to `1` | `3` to `2` | `4` to `3` | `5` to `4` | `6` to `5` |
|---|---|---|---|---|---|
| cost, about | `.0705` | `.0632` | `.0528` | `.0397` | `.0247` |

Every fall costs more than `3/125 = .024` (`under_sine`); `under_cost` proves the bounds `.0704, .0631, .0526, .0396, .0246` for `N = 2, …, 6`.  By rule W the band is at most `1/10`.  So there is no fall from `N = 1`, and from `N = 2` or `3` one fall and then
at most one more, from `6` to `5` (`under_second`).  Three falls from signal points of different followers cost more than `1/10` (`under_three_falls`), since only two followers are in the outermost columns.  The hypothesis `UnderBand` says that after a fall
from the signal point of `f` there is no room for a second one.

*The run of `rising_none_rests` by hand.*  `f = 2` obeys the wrong call (`N = 2`) and gets the target `-5/2`.  The others come down to `Z = -.0705`, the leader goes sideways to the point with `N = 1` under `Z`: the level has fallen once.  The targets of the
others are not lower than `W = Z - 1/100`, so there is no second fall.  Now `f` goes on to `-5/2`, which is `.0705` above the lowest row for `Z`: this is no level and no row.  From then on no view of the leader is good and only `f` can be called; its call for
the rank `2` ends the run by `rising_ends`.

## Why

*After a fall the target of `f` fits no level* (`UnderOff`): it is that of a call for the rank `k` under a level that is higher by more than `0` and at most `1/10`.  When `f` has come there, it is not good for any level in the band, and no pattern of last
signals contains it (`under_pat`).  So nobody else is called any more.

*Before that at most one other follower at a time is called.*  From the signal point of another follower `c` no fall is possible.  So the leader leaves for ever, or calls `c` again, or `c` comes to its row and rests, and the leader serves on (`UnderFree`).

*The end.*  In the first epoch all others *Look* once and rest, unless they are called.  If `f` is called after that, `rising_ends` applies: some follower rests on the level, or two rest on their rows.  If not, `f` rests after two epochs, nobody is called
from then on, all followers rest after three, and all robots at the next *Look* of the leader.  If all others are on their rows while `f` is on its way to a target below its row, the state is `SevenOddFresh.Called`.

## Status

`Run`: `0 < δ`, admitted run, two colours or more, an `Entry` at `s`, `l` leads the middle column at `s`.  `Frame`: the same with a frame in place of the `Entry`.  `Team` (`UnderTeam`): `n = 7`, `palette` of size `2`, `f ≠ l`, **every colour of a follower has
two followers besides `f`** (so no follower is `Alone`).  `Near f`: from `s` to `t` `f` is at most `1/10` lower than at `s`.  `Open`: the start is not `Over` from `s` to `t`.  `At`: at `t` `f` *Looks*, it is on `v` or lower, and the leader is on the signal point
of `f` for the rank `k` (`1` or `2`) under `v`.  `Band` (`UnderBand`): `v - B ≤ 1/10`, and `v - B` is less than `3/125` plus the cost of any fall from this signal point.  It is `v - B ≤ 1/10` for `N = 1` (`under_band_one`), and it follows from
`v - B < 6/125` for every signal (`under_band_low`).  `Whole`: the new target of `f` is at most `1/10` above the row of the signal.  `Others`: every follower but `f` is on `v` with a target from `B` to `v`, or rests on its row; `f` or another follower is on
`v`; if somebody rests on its row, the target of the leader is not lower than its place.  `Fix` is the hypothesis on places of `SevenOddHeld`.

| statement | status | hypotheses |
|---|---|---|
| `under_sine`, `under_reach` | PROVED | angles below `π/2`; for `under_reach` the place of the leader |
| `under_table`, `under_cost`, `under_cost_ge` | PROVED | `1 ≤ j < N`, the angle of `N` below `π/2` |
| `under_second` | PROVED | the first fall from `2` or `3`; both falls together at most `1/10` |
| `under_three_falls` | PROVED | `Fix`, `n = 7`; three different followers, ranks at most `2`; one fall from a signal point of each |
| `under_band_num` | PROVED | `v ≤ B + 1/10`, and for `N = 2, …, 6` the band less than `.0944, .0871, .0766, .0636, .0486` |
| `under_pat` | PROVED | `Team`, `Fix`, `UnderCrew`, `UnderOff`; `i` rests in reach of a last signal |
| `UnderAim.move`, `.foll`, `.lead`, `UnderFree.move`, `.foll`, `.lead` | PROVED | the state, `Fix`, one event; for a *Look* `Team` and no complete break |
| `under_late` | PROVED | `Team`, `Fix`, `UnderCall` for `f`, all other followers rest |
| `under_state` | PROVED | `Team`, `Fix`, `RisingBase`, `Band`, `Whole`, `B ≤ v`; the leader on the signal point, at rest or outwards; the others in the band or at rest on their rows, and then the target of the leader at most `1/3` under `v` |
| `under_signal_ends` | PROVED | `Frame`, `Team`, `UnderAim` for `f` at `s`, `9 + SevenOddEqual.time n (δ / α)` epochs; **alternative in the conclusion**: `RisingServed` |
| `under_signal` | PROVED | `Run`, `Team`, `Near f`, `Open`, `At`, `Band`, `Whole`, `Others`, `B ≤ v`, `261 * epochs` from `t + 1`; the same alternative |
| `under_none_rests` | PROVED | `n = 7`, the colours `hue`, spacing `1`, `0 < δ ≤ 1/100` |
| the same without `Band`, `Whole`, `Team` or `Others` | OPEN | |
| `SevenOddLeft.LooseTwo` for `n = 7` | OPEN, not attempted | |

`Band`, `Whole`, `Team` and `Others` are **not** derived from an `Entry`.  That the height of the others at the signal gives `Side` of `SevenOddRising` uses `Team`.

**Search, not a proof.**  Before the proof a program with exact arithmetic ran the literal rules from an entry (about 19,000 states at a signal with every other follower pending) and from about 266,000 planted states, also with low old targets and one rising follower.  Every run that ended did so within three epochs; more than a thousand runs were cut at 500 steps and say nothing.
No run was found in which the alternative fails.

## Open

1. `Band`: from `N = 2` with the whole band of `1/10` a second fall, from `6` to `5`, is not excluded; then two called followers can be pending at once.  For `N = 2` only bands from `.0944` to `.1` are left.
   By hand, not in Lean: with two such followers `f` and `g` two steps of this file need more than bookkeeping.  `under_pat` finds the level from two free followers of different ranks, and besides `f`, `g` and the robot that looks all others can have one colour.
   And if both obeyed a call for the rank `2` and have the rank `1`, both can be on their rows with targets below them; `SevenOddFresh.Called` allows one such robot only.  By the costs alone this is possible for `f` with `N = 6` and `g` with `N = 4`.
2. `Whole`: if the adversary stops `f` more than `1/10` above the row of the signal, `f` can come to rest on a row, or in reach of a last signal, for a lower level.
3. `Others`: followers with old targets below the band, or with targets above their places.
4. `Team`: with a follower that is `Alone` a last signal can raise it, and `Side` of `SevenOddRising` is open if only this follower is on `v`.
5. The way on after `RisingServed`, and `LooseTwo` for `n = 7`.

Import closure: 151 files of `MobilityMatters`, this one included.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenOddUnder

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out)
open SevenSpanMid (rr row_eq rr_one Gd Mv Pat two_ranks)
open SevenMixed (Turn)
open SevenOddHeld (Fix Brk Dn rad rad_eq rad_ge out_step way_ray lead_see event look_turn)
open SevenOddCalm (tau tau_sin sig_seven abs_col)
open SevenOddRising

/-! ## Numbers -/

section numbers

variable {N j : ℕ} {X H Λ Ξ t : ℝ}

/-- For seven robots and two colours the heights of two signal points under one level differ by at least `3/125`. -/
theorem under_sine (j1 : 1 ≤ j) (hj : j < N) (hN : N * tau < Real.pi / 2) : 9 / 125 ≤ Real.sin (N * tau) - Real.sin (j * tau) := by
  obtain ⟨t0, t7, s1, s2⟩ := tau_sin
  norm_num at s1 s2
  have hN7 : (N : ℝ) < 7 := by by_contra h; rw [not_lt] at h; nlinarith
  have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have m1 : Real.sin (j * tau) ≤ Real.sin ((N - 1) * tau) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  set θ := (7 - N) * tau with hθ
  have e1 : Real.sin (N * tau) = Real.cos θ := by rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hθ]; linarith
  have e2 : Real.sin ((N - 1) * tau) = Real.cos (θ + tau) := by rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hθ]; linarith
  have c0 : 0 < Real.cos tau := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cs := Real.sin_sq_add_cos_sq tau
  have c1 : 0.974 ≤ Real.cos tau := by norm_num; nlinarith
  have c2 : Real.cos tau ≤ 0.9753 := by norm_num; nlinarith
  norm_num at c1 c2
  rw [e2, Real.cos_add] at m1
  rw [e1]
  have hN6 : N ≤ 6 := by have : N < 7 := by exact_mod_cast hN7
                         omega
  rcases hN6.eq_or_lt with h | h
  · have : θ = tau := by rw [hθ, h]; norm_num
    rw [this] at m1 ⊢
    nlinarith
  · have h5 : (N : ℝ) ≤ 5 := by exact_mod_cast (by omega : N ≤ 5)
    have hθ2 : 2 * tau ≤ θ := by rw [hθ]; nlinarith
    have hθ7 : θ ≤ Real.pi / 2 := by rw [hθ, ← t7]; nlinarith
    have s3 : Real.sin (2 * tau) ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ7 hθ2
    rw [Real.sin_two_mul] at s3
    have c3 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ7⟩
    have s4 : 2 / 5 ≤ Real.sin θ := by nlinarith
    nlinarith [mul_nonneg c3 (by linarith : 0 ≤ 1 - Real.cos tau)]

/-- **How far the level can fall.**  The leader has left the signal point with the angle `N τ` under `Λ`, only outwards and not up.  If it is on the ray to a signal point with the angle `j τ` under `Ξ`, then this is the same point and `Ξ` is
not higher; or `j < N` and `Ξ` is lower by at least the difference of the heights of the two points. -/
theorem under_reach (hN : N * tau < Real.pi / 2) (hj : j * tau < Real.pi / 2) (hr : 2 / 5 ≤ |X| ∨ Real.cos (N * tau) / 3 ≤ |X| ∧ H ≤ Λ - Real.sin (N * tau) / 3)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (hX : |X| = t * (Real.cos (j * tau) / 3)) (hH : H = Ξ - t * (Real.sin (j * tau) / 3)) :
    (j = N ∧ t = 1 ∧ Ξ ≤ Λ) ∨ (j < N ∧ Ξ ≤ Λ - (Real.sin (N * tau) - Real.sin (j * tau)) / 3) := by
  obtain ⟨p0, p7, -, -⟩ := tau_sin
  have cj := Real.cos_le_one (j * tau)
  have c0 : ∀ {i : ℕ}, i * tau < Real.pi / 2 → 0 < Real.cos (i * tau) ∧ 0 ≤ Real.sin (i * tau) := fun {i} hi => by
    have : 0 ≤ i * tau := by positivity
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hi⟩, Real.sin_nonneg_of_nonneg_of_le_pi this (by linarith [Real.pi_pos])⟩
  obtain ⟨a1, a2⟩ := c0 hN
  obtain ⟨b1, b2⟩ := c0 hj
  obtain ⟨r1, r2⟩ := hr.resolve_left fun h => by nlinarith
  rcases lt_trichotomy j N with h | h | h
  · right; exact ⟨h, by nlinarith⟩
  · subst h
    left
    have : t = 1 := le_antisymm t1 (by by_contra h; rw [not_le] at h; nlinarith)
    subst this
    exact ⟨rfl, rfl, by linarith⟩
  · exfalso
    have hlt : (N : ℝ) < j := by exact_mod_cast h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity : 0 ≤ N * tau) hj.le (by nlinarith)
    nlinarith

/-- The sines of the angles of the six signal points; `sin (π/14)` is a root of `8 s³ - 4 s² - 4 s + 1`. -/
theorem under_table : (2225 / 10000 ≤ Real.sin (1 * tau) ∧ Real.sin (1 * tau) ≤ 2226 / 10000) ∧ (43383 / 100000 ≤ Real.sin (2 * tau) ∧ Real.sin (2 * tau) ≤ 43405 / 100000) ∧
    (62343 / 100000 ≤ Real.sin (3 * tau) ∧ Real.sin (3 * tau) ≤ 62369 / 100000) ∧ (78166 / 100000 ≤ Real.sin (4 * tau) ∧ Real.sin (4 * tau) ≤ 78189 / 100000) ∧
    (90089 / 100000 ≤ Real.sin (5 * tau) ∧ Real.sin (5 * tau) ≤ 90099 / 100000) ∧ 9749 / 10000 ≤ Real.sin (6 * tau) := by
  obtain ⟨t0, t7, s1, s2⟩ := tau_sin
  norm_num at s1 s2
  have cs := Real.sin_sq_add_cos_sq tau
  have c0 : 0 < Real.cos tau := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e4 : Real.sin (4 * tau) = Real.cos (3 * tau) := by rw [← Real.cos_pi_div_two_sub]; congr 1; linarith
  have e5 : Real.sin (5 * tau) = Real.cos (2 * tau) := by rw [← Real.cos_pi_div_two_sub]; congr 1; linarith
  have e6 : Real.sin (6 * tau) = Real.cos tau := by rw [← Real.cos_pi_div_two_sub]; congr 1; linarith
  have e4' : Real.sin (4 * tau) = 2 * (2 * Real.sin tau * Real.cos tau) * (2 * Real.cos tau ^ 2 - 1) := by
    rw [show 4 * tau = 2 * (2 * tau) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  rw [Real.cos_three_mul] at e4
  rw [Real.cos_two_mul] at e5
  rw [e5, e6, e4, Real.sin_three_mul, Real.sin_two_mul, one_mul]
  have e := e4'.symm.trans e4
  set s := Real.sin tau
  set c := Real.cos tau
  have cub : 8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1 = 0 := by
    have : c * (8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1) = 0 := by linear_combination (-1) * e + c * (8 * s - 4) * cs
    exact (mul_eq_zero.1 this).resolve_left c0.ne'
  have a1 : 2225 / 10000 ≤ s := by
    by_contra h
    rw [not_le] at h
    have : 0 < 4 + 4 * (s + 2225 / 10000) - 8 * (s ^ 2 + s * (2225 / 10000) + (2225 / 10000) ^ 2) := by nlinarith
    nlinarith [mul_pos (sub_pos.2 h) this]
  have a2 : s ≤ 2226 / 10000 := by
    by_contra h
    rw [not_le] at h
    have : 0 < 4 + 4 * (s + 2226 / 10000) - 8 * (s ^ 2 + s * (2226 / 10000) + (2226 / 10000) ^ 2) := by nlinarith
    nlinarith [mul_pos (sub_pos.2 h) this]
  have q1 : (2225 / 10000) ^ 2 ≤ s ^ 2 := by gcongr
  have q2 : s ^ 2 ≤ (2226 / 10000) ^ 2 := by gcongr
  have b1 : 9749 / 10000 ≤ c := by by_contra h; rw [not_le] at h; nlinarith
  have b2 : c ≤ 97494 / 100000 := by by_contra h; rw [not_le] at h; nlinarith
  have q3 : 4 * c ^ 3 - 3 * c = c * (1 - 4 * s ^ 2) := by linear_combination 4 * c * cs
  have q4 : 3 * s - 4 * s ^ 3 = s * (3 - 4 * s ^ 2) := by ring
  rw [q3, q4]
  norm_num at q1 q2
  refine ⟨⟨a1, a2⟩, ⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith⟩, b1⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 a1) (by linarith : 0 ≤ 3 - 4 * s ^ 2 - 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 a2) (by linarith : 0 ≤ 3 - 4 * s ^ 2 - 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ 1 - 4 * s ^ 2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 b2) (by linarith : 0 ≤ 1 - 4 * s ^ 2)]

/-- **What a fall costs at least**, from a signal point with the angle `N π/14` for `N` from `2` to `6`. -/
def underCost (N : ℕ) : ℝ := if N = 2 then 44 / 625 else if N = 3 then 631 / 10000 else if N = 4 then 263 / 5000 else if N = 5 then 99 / 2500 else 123 / 5000

theorem under_cost_eq : underCost 2 = 44 / 625 ∧ underCost 3 = 631 / 10000 ∧ underCost 4 = 263 / 5000 ∧ underCost 5 = 99 / 2500 ∧ underCost 6 = 123 / 5000 := by
  unfold underCost; norm_num

theorem under_six (hN : N * tau < Real.pi / 2) : N ≤ 6 := by
  obtain ⟨t0, t7, -, -⟩ := tau_sin
  by_contra h
  have h : (7 : ℝ) ≤ N := by exact_mod_cast (by omega : 7 ≤ N)
  nlinarith

/-- A fall from the angle `N π/14` to `j π/14` costs at least `underCost N`. -/
theorem under_cost (j1 : 1 ≤ j) (hj : j < N) (hN : N * tau < Real.pi / 2) : underCost N ≤ (Real.sin (N * tau) - Real.sin (j * tau)) / 3 := by
  have h6 := under_six hN
  have h2 : 2 ≤ N := by omega
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨f1, f2⟩, g1⟩ := under_table
  obtain ⟨u2, u3, u4, u5, u6⟩ := under_cost_eq
  clear hN
  interval_cases N <;> interval_cases j <;> simp only [Nat.cast_one, Nat.cast_ofNat, u2, u3, u4, u5, u6] <;> linarith

/-- Every fall costs at least `.0246`, and at least `.0526` if it is not from a signal point of an outermost column. -/
theorem under_cost_ge (h2 : 2 ≤ N) (h6 : N ≤ 6) : 123 / 5000 ≤ underCost N ∧ (N ≤ 4 → 263 / 5000 ≤ underCost N) := by
  obtain ⟨u2, u3, u4, u5, u6⟩ := under_cost_eq
  interval_cases N <;> simp only [u2, u3, u4, u5, u6] <;> norm_num

/-- **The second fall.**  If the first fall is from the angle `2 π/14` or `3 π/14` and both together cost at most `1/10`, the second one is from `6` to `5`: from the signal point of an outermost column for the rank `2`. -/
theorem under_second {N₀ j₀ : ℕ} (h0 : N₀ = 2 ∨ N₀ = 3) (i1 : 1 ≤ j₀) (i2 : j₀ < N₀) (j1 : 1 ≤ j) (hj : j < N) (hN : N * tau < Real.pi / 2)
    (h : (Real.sin (N₀ * tau) - Real.sin (j₀ * tau)) / 3 + (Real.sin (N * tau) - Real.sin (j * tau)) / 3 ≤ 1 / 10) : N = 6 ∧ j = 5 := by
  have h6 := under_six hN
  have h2 : 2 ≤ N := by omega
  obtain ⟨t0, t7, -, -⟩ := tau_sin
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨f1, f2⟩, g1⟩ := under_table
  obtain ⟨u2, u3, -, -, -⟩ := under_cost_eq
  have hf : 631 / 10000 ≤ (Real.sin (N₀ * tau) - Real.sin (j₀ * tau)) / 3 := by
    have hc := under_cost i1 i2 (by rcases h0 with rfl | rfl <;> push_cast <;> linarith)
    rcases h0 with rfl | rfl
    · rw [u2] at hc; linarith
    · rw [u3] at hc; exact hc
  have h : (Real.sin (N * tau) - Real.sin (j * tau)) / 3 ≤ 369 / 10000 := by linarith
  clear hN hf h0 i1 i2
  interval_cases N <;> interval_cases j <;> simp only [Nat.cast_one, Nat.cast_ofNat] at h <;> first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)

end numbers

section grid

variable {n m k N : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f i j c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v B Λ M : ℝ}

/-! ## The team -/

/-- Seven robots, two colours, `f` is a follower, and **apart from `f` and any one other robot there is still a follower of every colour that a follower has**: every colour has two followers besides `f`. -/
structure UnderTeam (col : Fin n → Fin m) (l f : Fin n) : Prop where
  h7 : n = 7
  hκ : (palette col).card = 2
  fl : f ≠ l
  many : ∀ i j, j ≠ l → ∃ p, p ≠ l ∧ p ≠ f ∧ p ≠ i ∧ col p = col j

theorem UnderTeam.other (T : UnderTeam col l f) (i j k : Fin n) : ∃ p, p ≠ l ∧ p ≠ f ∧ p ≠ i ∧ p ≠ j ∧ p ≠ k := by
  by_contra hno
  push Not at hno
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ {l, f, i, j, k} := fun p _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    exact h.2.2.2.2 (hno p h.1 h.2.1 h.2.2.1 h.2.2.2.1)
  have h2 := Finset.card_le_card h1
  have h3 : ({l, f, i, j, k} : Finset (Fin n)).card ≤ 5 := Finset.card_le_five
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have := T.h7
  omega

theorem UnderTeam.ranks (T : UnderTeam col l f) (C : Fix col x y e l) (i : Fin n) :
    ∃ p q, (p ≠ l ∧ p ≠ f ∧ p ≠ i) ∧ (q ≠ l ∧ q ≠ f ∧ q ≠ i) ∧ rr col p = 1 ∧ rr col q = 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := two_ranks C.h2 C.tw l
  obtain ⟨p, p1, p2, p3, p4⟩ := T.many i a ha
  obtain ⟨q, q1, q2, q3, q4⟩ := T.many i b hb
  have ep : rr col p = rr col a := by unfold rr; rw [p4]
  have eq : rr col q = rr col b := by unfold rr; rw [q4]
  rcases SevenOddFresh.two_or T.hκ a with h | h <;> rcases SevenOddFresh.two_or T.hκ b with h' | h'
  · exact absurd (h.trans h'.symm) hab
  · exact ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, ep.trans h, eq.trans h'⟩
  · exact ⟨q, p, ⟨q1, q2, q3⟩, ⟨p1, p2, p3⟩, eq.trans h', ep.trans h⟩
  · exact absurd (h.trans h'.symm) hab

/-! ## The followers -/

/-- **The followers.**  All but `f` and `c` are in the band from `B` to the level `Λ`, with their targets, or rest on their rows for `Λ`; `f` and `c` are between the lowest row and `Λ`.  Nobody rises. -/
structure UnderCrew (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f c : Fin n) (B Λ : ℝ) : Prop where
  b0 : B ≤ Λ
  b1 : Λ ≤ B + 1 / 10
  ot : ∀ j, j ≠ l → j ≠ f → j ≠ c → (B ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ) ∨ Dn col x y Λ j
  fo : ∀ j, j = f ∨ j = c → Λ - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ

/-- **The target of `f` is on no level and on no row**: it is that of a call for the rank `k` under a level higher than `Λ`. -/
def UnderOff (y : Fin n → ℝ × ℝ) (f : Fin n) (B Λ : ℝ) : Prop := ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ Λ - k - 1 / 2 < (y f).2 ∧ (y f).2 ≤ B - k - 3 / 10

theorem under_rr (T : UnderTeam col l f) (j : Fin n) : (rr col j : ℝ) = 1 ∨ (rr col j : ℝ) = 2 := by
  rcases SevenOddFresh.two_or T.hκ j with h | h <;> rw [h] <;> norm_num

theorem UnderOff.no (O : UnderOff y f B Λ) (T : UnderTeam col l f) (h0 : B ≤ Λ) (hr : y f = x f) (hg : Gd col x Λ f) : False := by
  obtain ⟨k, hk, a1, a2⟩ := O
  unfold Gd at hg
  rw [row_eq, ← hr] at hg
  rcases hk with rfl | rfl <;> rcases under_rr T f with h | h <;> rw [h] at hg <;> push_cast at a1 a2 <;> rcases hg with hg | hg <;> linarith

namespace UnderCrew

variable (U : UnderCrew col x y l f c B Λ)
include U

theorem move (h : Mv x y x') : UnderCrew col x' y l f c B Λ := by
  refine ⟨U.b0, U.b1, fun j j1 j2 j3 => ?_, fun j hj => ?_⟩
  · rcases U.ot j j1 j2 j3 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h.ge h2 le_rfl, h.le h3 (h2.trans h3)⟩
    · exact .inr ⟨by rw [h.fix h1]; exact h1, by rw [h.fix h1]; exact h2⟩
  · obtain ⟨h1, h2, h3⟩ := U.fo j hj
    exact ⟨h1, h.ge h2 le_rfl, h.le h3 (h2.trans h3)⟩

/-- A follower on its row fixes the level. -/
theorem dn (hB : B ≤ Ξ) (hg : Gd col x Ξ j) (hd : Dn col x y Λ j) : Ξ = Λ := by
  have r := rr_one col j
  have := U.b1
  rcases hg with hg | hg
  · have h := hd.2; rw [row_eq] at h; linarith
  · have h := hd.2; rw [row_eq] at h hg; linarith

/-- One of the other followers fixes the level, if the leader is near. -/
theorem lev (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ c) (hg : Gd col x Ξ j) {Y : ℝ} (h1 : Ξ - 1 / 3 ≤ Y) (h2 : Y ≤ Ξ) (h3 : Y ≤ B + 1 / 10)
    (h4 : Dn col x y Λ j → Λ - 1 / 3 ≤ Y) : B ≤ Ξ ∧ Ξ ≤ Λ := by
  have r := rr_one col j
  rcases U.ot j j1 j2 j3 with ⟨a1, a2, a3⟩ | hd
  · rcases hg with hg | hg
    · rw [← hg]; exact ⟨a1.trans a2, a3⟩
    · rw [row_eq] at hg; linarith
  · have h5 := hd.2
    have h6 := h4 hd
    rw [row_eq] at h5
    have : Ξ = Λ := by
      rcases hg with hg | hg
      · linarith
      · rw [row_eq] at hg; linarith
    exact ⟨this ▸ U.b0, this.le⟩

/-- Two of the other followers with different ranks fix the level. -/
theorem lev_two (p1 : p ≠ l ∧ p ≠ f ∧ p ≠ c) (q1 : q ≠ l ∧ q ≠ f ∧ q ≠ c) (hp : rr col p = 1) (hq : rr col q = 2) (gp : Gd col x Ξ p) (gq : Gd col x Ξ q) : B ≤ Ξ ∧ Ξ ≤ Λ := by
  have b0 := U.b0
  have b1 := U.b1
  have a := U.ot p p1.1 p1.2.1 p1.2.2
  have b := U.ot q q1.1 q1.2.1 q1.2.2
  simp only [Dn, Gd, row_eq, hp, hq] at a b gp gq
  push_cast at a b gp gq
  rcases a with a | a <;> rcases b with b | b <;> rcases gp with gp | gp <;> rcases gq with gq | gq <;> constructor <;> linarith [a.2, b.2]

/-- **The next level**: all followers but `i` are good for `Ξ`, and only `i` gets a target. -/
theorem next (hc : c = f ∨ c = i) (hy : ∀ j, j ≠ l → j ≠ i → y' j = y j) (hB : B ≤ Ξ) (hΛ : Ξ ≤ Λ) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (fl : f ≠ l)
    (hi : Ξ - 5 / 2 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2 ∧ (x i).2 ≤ Ξ) : UnderCrew col x y' l f i B Ξ := by
  refine ⟨hB, by linarith [U.b1], fun j j1 j2 j3 => ?_, fun j hj => ?_⟩
  · have jc : j ≠ c := by rcases hc with h | h <;> rw [h] <;> assumption
    have hg := hG j j1 j3
    have r := rr_one col j
    unfold Dn
    rw [hy j j1 j3]
    rcases U.ot j j1 j2 jc with ⟨a1, a2, a3⟩ | hd
    · rcases hg with hg | hg
      · exact .inl ⟨a1, a2, hg.le⟩
      · rw [row_eq] at hg; linarith [U.b1]
    · rw [U.dn hB hg hd]; exact .inr hd
  · by_cases h : j = i
    · rw [h]; exact hi
    · obtain rfl := hj.resolve_right h
      rw [hy j fl h]
      obtain ⟨h1, h2, -⟩ := U.fo j (.inl rfl)
      exact ⟨by linarith, h2, SevenOddPrice.gd_le (hG j fl h)⟩

end UnderCrew

/-- **No pattern of last signals.**  If all followers but `i` make a pattern, all rest on their rows for `Λ`, `f` has a target below its row, and its place is on this row. -/
theorem under_pat (U : UnderCrew col x y l f f B Λ) (T : UnderTeam col l f) (C : Fix col x y e l) (O : UnderOff y f B Λ) (P : Pat col x (fun j => j ≠ l ∧ j ≠ i) M)
    (hi : i ≠ l → y i = x i ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) :
    i ≠ f ∧ (∀ j, j ≠ l → j ≠ f → Dn col x y Λ j) ∧ (y f).2 < rowOf col Λ f := by
  have b0 := U.b0
  have b1 := U.b1
  obtain ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hp, hq⟩ := T.ranks C i
  have hM : Λ - 1 / 2 ≤ M ∧ M ≤ Λ - 1 / 4 := by
    have a := U.ot p p1 p2 p2
    have b := U.ot q q1 q2 q2
    have a' := P.1 p ⟨p1, p3⟩
    have b' := P.1 q ⟨q1, q3⟩
    simp only [Dn, row_eq, hp, hq] at a b a' b'
    push_cast at a b a' b'
    rcases a with a | a <;> rcases b with b | b <;> constructor <;> linarith [a.2, b.2, a'.1, a'.2, b'.1, b'.2]
  have hd : ∀ j, j ≠ l → j ≠ f → j ≠ i → Dn col x y Λ j := fun j j1 j2 j3 => (U.ot j j1 j2 j2).resolve_left fun h => by
    linarith [(P.1 j ⟨j1, j3⟩).2, rr_one col j, h.1, h.2.1]
  have hM : M = Λ - 1 / 2 := by
    by_contra hne
    have off : ∀ j, j ≠ l → j ≠ f → j ≠ i → (x j).2 ≠ M - rr col j := fun j j1 j2 j3 h => hne (by
      have := (hd j j1 j2 j3).2; rw [row_eq] at this; linarith)
    obtain ⟨a, a1, a2, a3, -, -⟩ := T.other i i i
    obtain ⟨b, b1, b2, b3, b4, -⟩ := T.other i a a
    obtain ⟨d, d1, d2, d3, d4, d5⟩ := T.other i a b
    have e1 := P.2 a b ⟨a1, a3⟩ ⟨b1, b3⟩ (off a a1 a2 a3) (off b b1 b2 b3)
    have e2 := P.2 a d ⟨a1, a3⟩ ⟨d1, d3⟩ (off a a1 a2 a3) (off d d1 d2 d3)
    have ne : ∀ {i j : Fin n}, i ≠ l → j ≠ l → i ≠ j → (x i).1 ≠ (x j).1 := fun hi hj h h' => h (SevenSpanOdd.same_col C.hc (C.inn hi) (C.inn hj) h')
    have n1 := ne a1 b1 b4.symm
    have n2 := ne a1 d1 d4.symm
    have n3 := ne b1 d1 d5.symm
    rcases abs_eq_abs.1 e1 with h | h
    · exact n1 h
    rcases abs_eq_abs.1 e2 with h' | h'
    · exact n2 h'
    · exact n3 (by linarith)
  subst hM
  have hdi : i ≠ l → i ≠ f → Dn col x y Λ i := fun i1 i2 => (U.ot i i1 i2 i2).resolve_left fun h => by
    obtain ⟨-, k, k1, -, -, k3⟩ := hi i1
    have : (1 : ℝ) ≤ k := by exact_mod_cast k1
    linarith [h.1, h.2.1]
  obtain ⟨k, hk, a1, a2⟩ := O
  obtain ⟨-, f2, f3⟩ := U.fo f (.inl rfl)
  have hif : i ≠ f := fun h => by
    subst h
    obtain ⟨h1, k', k1, k2, k3, k4⟩ := hi T.fl
    rw [← h1] at k3 k4
    interval_cases k' <;> rcases hk with rfl | rfl <;> push_cast at * <;> linarith
  refine ⟨hif, fun j j1 j2 => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; exact hdi j1 j2
    · exact hd j j1 j2 h
  · have h1 := (P.1 f ⟨T.fl, hif.symm⟩).2
    rw [row_eq]
    rcases hk with rfl | rfl <;> rcases under_rr T f with h | h <;> rw [h] at h1 ⊢ <;> push_cast at * <;> linarith

namespace UnderCrew

variable (U : UnderCrew col x y l f c B Λ)
include U

theorem dn_back (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ c) (hd : Dn col x' y Λ j) : Dn col x y Λ j := by
  refine (U.ot j j1 j2 j3).resolve_left fun ⟨a1, _, _⟩ => ?_
  have h1 := hd.2
  rw [← hd.1, row_eq] at h1
  linarith [rr_one col j, U.b1]

/-- Who is on its row for the next level was so before, and then the level is the same. -/
theorem dn_next (hc : c = f ∨ c = i) (hB : B ≤ Ξ) (hΛ : Ξ ≤ Λ) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ i) (hd : Dn col x y' Ξ j) : Dn col x y Λ j ∧ Ξ = Λ := by
  have jc : j ≠ c := by rcases hc with h | h <;> rw [h] <;> assumption
  have h := (U.ot j j1 j2 jc).resolve_left fun ⟨a1, a2, a3⟩ => by
    have h1 := hd.2
    rw [row_eq] at h1
    linarith [rr_one col j, U.b1]
  exact ⟨h, U.dn hB (hG j j1 j3) h⟩

end UnderCrew

/-! ## The leader -/

/-- The new target of a leader at home or near it. -/
theorem under_near (B₁ : RisingBase col x y l v) (hy : ∀ j, j ≠ l → y' j = y j) (h1 : |(x l).1| < 2 / 5) (h2 : |(y' l).1| < 2 / 5) (h3 : 0 ≤ (x l).1 * (y' l).1)
    (h4 : v - 3 * (palette col).card - 3 ≤ (y' l).2 ∧ (y' l).2 ≤ v) : RisingBase col x y' l v :=
  ⟨fun j hj => by rw [hy j hj]; exact B₁.lo j hj, fun j hj => by rw [hy j hj]; exact B₁.hi j hj, fun j hj => by rw [hy j hj]; exact B₁.up j hj, B₁.xl, h4, h3,
    fun h => absurd h (not_le.2 h1), fun _ => .inl h2⟩

/-- **The new target of a homecoming.** -/
theorem under_home (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) {V : ℝ} (h1 : ∀ j, j ≠ l → (x j).2 = V) (h2 : |(x l).1| ≤ 2 / 5) (h3 : (x l).2 = V + |(x l).1| / 4)
    (hT : Turn col x l ρ z) : ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, V) β := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hH : HomeAt n (pts Q (x l).1) (V - (x l).2) := by
    refine (SevenSpan.home_iff hA).2 ⟨fun j hj => ?_, fun b l' hb => ?_, 0, l, C.hl, h0⟩
    · rw [h1 j ((SevenSpanOdd.foll_iff C.ho C.hn C.hc C.hl).1 hj)]
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      rw [SevenSpanOdd.offs_mid]
      exact ⟨⟨abs_nonneg _, h2⟩, by linarith⟩
  rcases hs with ⟨-, H, hH', hs⟩ | ⟨hno, -⟩
  · obtain ⟨j, hj, -⟩ := C.tw l
    have e1 := ((SevenSpan.home_iff hA).1 hH').1 j (C.inn hj)
    rw [h1 j hj] at e1
    rcases hs with ⟨hi, -⟩ | ⟨-, b, hb, -, ht⟩
    · exact absurd C.hl (SevenSpan.not_lead hi)
    · obtain rfl := (base_odd C.ho).1 hb
      exact ⟨β, b0, b1, by rw [hz, ht, ← e1]; simp⟩
  · exact absurd ⟨_, hH⟩ hno

/-- **What is left of the band.**  If `f` is the called one: less than one more fall is left; or `f` has almost its whole target, and after a fall from its signal point no second one is left.  If another follower is called: no fall is left, and
the target of `f` is on no level and no row. -/
def UnderBd (y : Fin n → ℝ × ℝ) (f c : Fin n) (B v Λ : ℝ) (k N : ℕ) : Prop :=
  (c = f ∧ (Λ - B < 3 / 125 ∨ ((y f).2 ≤ v - k - 2 / 5 ∧ ∀ j : ℕ, 1 ≤ j → j < N → Λ - B < 3 / 125 + (Real.sin (N * tau) - Real.sin (j * tau)) / 3))) ∨
    (c ≠ f ∧ Λ - B < 3 / 125 ∧ UnderOff y f B Λ)

/-- **The leader was on the signal point of `c`** for the rank `k` under `Λ`, with the angle `N π/14`, and has since gone only outwards, and not up inside `2/5`. -/
structure UnderAim (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f c : Fin n) (B v Λ : ℝ) (k N : ℕ) : Prop where
  ba : RisingBase col x y l v
  hv : v ≤ B + 1 / 10
  cr : UnderCrew col x y l f c B Λ
  cl : c ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ 2
  N1 : 1 ≤ N
  Nl : N * tau < Real.pi / 2
  Nc : (N : ℝ) = (|(x c).1| - 1) * 2 + k
  x0 : 0 < (x l).1 * (x c).1
  rg : 2 / 5 ≤ |(x l).1| ∨ Real.cos (N * tau) / 3 ≤ |(x l).1| ∧ (x l).2 ≤ Λ - Real.sin (N * tau) / 3
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  rk : Λ - k - 1 / 2 ≤ (y c).2
  dp : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ c ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2 ∧ Λ - 1 / 3 ≤ (y l).2
  bd : UnderBd y f c B v Λ k N

/-- **Nobody is called.**  All followers but `f` are in the band or rest on their rows; `f` has a target on no level and no row.  The leader is on its way outwards, or on the ray of a service, or not lower than `Λ`, or on the middle column. -/
structure UnderFree (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) (B v Λ : ℝ) : Prop where
  ba : RisingBase col x y l v
  hv : v ≤ B + 1 / 10
  cr : UnderCrew col x y l f f B Λ
  of : UnderOff y f B Λ
  nw : (∀ j, j ≠ l → j ≠ f → Dn col x y Λ j) → rowOf col Λ f ≤ (y f).2
  hb : Λ - B < 3 / 125
  dp : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2 ∧ Λ - 1 / 3 ≤ (y l).2
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨
    (∃ q, q ≠ l ∧ ∃ L t t', Λ ≤ L ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 L (signalFor col x 0 L q) t ∧
      y l = onWay 0 L (signalFor col x 0 L q) t' ∧ (t = 1 → t' = 1 ∨ (x q).2 ≤ rowOf col L q)) ∨
    (Λ ≤ (x l).2 ∧ Λ ≤ (y l).2) ∨ ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

/-- **A call of `i`** has just been obeyed. -/
def UnderCall (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f i : Fin n) (B v : ℝ) : Prop :=
  ∃ Λ k N, Λ ≤ v ∧ UnderAim col x y l f i B v Λ k N ∧ x l = sig n (palette col).card 0 Λ (x i).1 k ∧ ∀ j, j ≠ l → j ≠ i → Gd col x Λ j

/-- **The state `Called` of `SevenOddFresh`**: all rest but `f`, which has a target below its row. -/
def UnderEnd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) (Λ : ℝ) : Prop :=
  Srv col x l Λ ∧ (∀ j, j ≠ f → y j = x j) ∧ Λ - 5 / 2 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (y f).2 < rowOf col Λ f

/-- From `2/5` a move does not come nearer. -/
theorem under_far (B₁ : RisingBase col x y l v) (h : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  by_contra hx
  rw [not_lt] at hx
  have hy := B₁.fa hx
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hx; linarith
  have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hy; linarith
  have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne B₁.sd (mul_ne_zero p1 p2).symm
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  rw [e1, (SevenSpanOdd.mix_abs hs b0 b1).1] at hlt
  nlinarith

theorem under_out {a b : ℝ × ℝ} {F : Fin n → Prop} {s : Fin n → ℝ × ℝ} (h : 2 / 5 ≤ |a.1| ∨ Real.cos (N * tau) / 3 ≤ |a.1| ∧ a.2 ≤ Λ - Real.sin (N * tau) / 3) (ho : Out a b F s) :
    2 / 5 ≤ |b.1| ∨ Real.cos (N * tau) / 3 ≤ |b.1| ∧ b.2 ≤ Λ - Real.sin (N * tau) / 3 := by
  by_cases ha : 2 / 5 ≤ |a.1|
  · exact .inl (ho.far ha)
  · obtain ⟨h1, h2, -⟩ := ho.near (not_le.1 ha)
    obtain ⟨h3, h4⟩ := h.resolve_left ha
    exact .inr ⟨h3.trans h1, h2.trans h4⟩

theorem under_side {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < a * c) : 0 < b * c := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨p', q'⟩ | ⟨p', q'⟩
  · exact mul_pos q q'
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg q q'

/-- **The new state after a call.** -/
theorem under_new (hΞ : Ξ ≤ v) (T : UnderTeam col l f) (C : Fix col x y e l) (hB : RisingBase col x y' l v) (hv : v ≤ B + 1 / 10) (U : UnderCrew col x y' l f i B Ξ) (hi : i ≠ l)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k) (ho : Out (x l) (y' l) (fun _ : Fin n => False) x) (hr : Ξ - k - 1 / 2 ≤ (y' i).2)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ i ∧ Dn col x y' Ξ j) → |(x l).1| < 2 / 5 → Ξ - 1 / 3 ≤ (y' l).2)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hb : ∀ N : ℕ, (N : ℝ) = (|(x i).1| - 1) * 2 + k → UnderBd y' f i B v Ξ k N) : UnderCall col x y' l f i B v := by
  obtain ⟨N, N1, N2, N3, N4, N5, N6⟩ := sig_seven C T.h7 T.hκ hi k1 k2 hs
  obtain ⟨-, -, c3, -, -⟩ := C.facts hi k1 (by rw [T.hκ]; exact k2) hs
  exact ⟨Ξ, k, N, hΞ, ⟨hB, hv, U, hi, k1, k2, N1, N2, N3, N6, .inr ⟨N4.ge, N5.le⟩, ho, hr, fun h h' => ⟨c3.le, hd h h'⟩, hb N N3⟩, hs, hG⟩

namespace UnderAim

variable (A : UnderAim col x y l f c B v Λ k N)
include A

/-- **A move keeps the state.** -/
theorem move (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : UnderAim col x' y l f c B v Λ k N := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) A.ou b0 b1
  have hm := A.ou.move b0 b1
  rw [← hβ] at hs hm
  have hc := C.same C' A.cl
  refine ⟨A.ba.move h, A.hv, A.cr.move h, A.cl, A.k1, A.k2, A.N1, A.Nl, by rw [hc]; exact A.Nc, by rw [hc]; exact under_side hs.side A.x0, under_out A.rg hs,
    hm.mono fun _ h => h.elim, A.rk, fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_, A.bd⟩
  obtain ⟨p1, p2⟩ := A.dp ⟨j, j1, j2, j3, A.cr.dn_back j1 j2 j3 hd⟩ (under_far A.ba h hlt)
  exact ⟨h.ge p1 p2, p2⟩

/-- The leader is on the ray to a signal point of `q`: it is the point of `c` under a level not higher, or the level has fallen. -/
theorem reach (T : UnderTeam col l f) (C : Fix col x y e l) {t : ℝ} {k' : ℕ} (hq : q ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hx : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x q).1 k') t) : (q = c ∧ k' = k ∧ t = 1 ∧ Ξ ≤ Λ) ∨
      ∃ N' : ℕ, 1 ≤ N' ∧ N' < N ∧ (N' : ℝ) = (|(x q).1| - 1) * 2 + k' ∧ Ξ ≤ Λ - (Real.sin (N * tau) - Real.sin (N' * tau)) / 3 := by
  obtain ⟨N', n1, n2, n3, n4, n5, n6⟩ := sig_seven C T.h7 T.hκ hq k1 k2 (rfl : sig n (palette col).card 0 Ξ (x q).1 k' = _)
  set S := sig n (palette col).card 0 Ξ (x q).1 k'
  have e1 : (x l).1 = t * S.1 := by rw [hx]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ - t * (Real.sin (N' * tau) / 3) := by
    have : (x l).2 = Ξ + t * (S.2 - Ξ) := by rw [hx]; rfl
    rw [this, n5]; ring
  rcases under_reach A.Nl n2 A.rg t0 t1 (by rw [e1, abs_mul, abs_of_nonneg t0, n4]) e2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left
    have hx0 := A.x0
    rw [e1, h2, one_mul] at hx0
    have hs := under_side n6 hx0
    have hN : (|(x q).1| - 1) * 2 + (k' : ℝ) = (|(x c).1| - 1) * 2 + k := by rw [← n3, ← A.Nc, h1]
    have ck : k' = k ∧ |(x q).1| = |(x c).1| := by
      have a1 := A.k1
      have a2 := A.k2
      have h4 : k' = k := by
        rcases abs_col C T.h7 hq with h | h | h <;> rcases abs_col C T.h7 A.cl with h' | h' | h' <;> rw [h, h'] at hN <;> interval_cases k' <;> interval_cases k <;>
          first | rfl | (exfalso; norm_num at hN)
      exact ⟨h4, by rw [h4] at hN; linarith⟩
    refine ⟨SevenSpanOdd.same_col C.hc (C.inn hq) (C.inn A.cl) ?_, ck.1, h2, h3⟩
    rcases abs_eq_abs.1 ck.2 with h | h
    · exact h
    · rw [h] at hs; nlinarith [sq_nonneg (x c).1]
  · exact .inr ⟨N', n1, h1, n3, h2⟩

/-- **A fall is only possible from the signal point of `f`, and then it uses up the band.** -/
theorem fall {N' : ℕ} (hB : B ≤ Ξ) (n1 : 1 ≤ N') (n2 : N' < N) (h : Ξ ≤ Λ - (Real.sin (N * tau) - Real.sin (N' * tau)) / 3) :
    c = f ∧ (y f).2 ≤ v - k - 2 / 5 ∧ Ξ - B < 3 / 125 ∧ UnderOff y f B Ξ ∧ Ξ < Λ := by
  have hs := under_sine n1 n2 A.Nl
  rcases A.bd with ⟨h1, h2 | ⟨h2, h3⟩⟩ | ⟨-, h2, -⟩
  · linarith
  · have hk := A.rk
    rw [h1] at hk
    refine ⟨h1, h2, by linarith [h3 N' n1 n2], ⟨k, ?_, by linarith, by linarith [A.hv]⟩, by linarith⟩
    have := A.k1; have := A.k2; omega
  · linarith

/-- **A follower looks**: nothing changes, or it obeys a call; if the called one is not `f`, only it is called again. -/
theorem foll (hv : Λ ≤ v) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : y' = y ∨ ((c = f ∨ i = c) ∧ UnderCall col x y' l f i B v) := by
  have h0 : (x l).1 ≠ 0 := fun h => by have := A.x0; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj)
  right
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 k3
  rw [T.hκ] at k2
  obtain ⟨j, j1, j2, j3, j4, -⟩ := T.other i c c
  have hxv := A.ba.xl.2.trans A.hv
  obtain ⟨hB, hΛ⟩ := A.cr.lev j1 j2 j4 (hG j j1 j3) c3.le c2.le hxv fun hd => (A.dp ⟨j, j1, j2, j4, hd⟩ (by linarith)).1
  have hyl := hy l hi.symm
  have hy' : ∀ j, j ≠ l → j ≠ i → y' j = y j := fun j _ h => hy j h
  unfold row at r1 z2
  have kk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2
  have hvB : v - 1 / 10 ≤ B := by linarith [A.hv]
  have hBa : RisingBase col x y' l v := A.ba.follow hi hy (by rw [hK]; linarith) z3
  have hOu : Out (x l) (y' l) (fun _ : Fin n => False) x := by rw [hyl]; exact A.ou
  have new : (c = f ∨ c = i) → (∀ N : ℕ, (N : ℝ) = (|(x i).1| - 1) * 2 + k' → UnderBd y' f i B v Ξ k' N) → UnderCall col x y' l f i B v := fun hc hb => by
    refine under_new (hΛ.trans hv) T C hBa A.hv (A.cr.next hc hy' hB hΛ hG T.fl ⟨by linarith, z3, r2⟩) hi k1 k2 k3 hOu (by linarith) (fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_) hG hb
    obtain ⟨hd, he⟩ := A.cr.dn_next hc hB hΛ hG j1 j2 j3 hd
    rw [he, hyl]
    exact (A.dp ⟨j, j1, j2, by rcases hc with h | h <;> rw [h] <;> assumption, hd⟩ hlt).2
  rcases A.reach T C (t := 1) hi k1 k2 zero_le_one le_rfl (by rw [onWay_one]; exact k3) with ⟨rfl, rfl, -, -⟩ | ⟨N', n1, n2, n3, n4⟩
  · refine ⟨.inr rfl, new (.inr rfl) fun N₁ hN₁ => ?_⟩
    obtain rfl : N₁ = N := by exact_mod_cast hN₁.trans A.Nc.symm
    rcases A.bd with ⟨rfl, h | ⟨h2, h3⟩⟩ | ⟨h1, h2, k₀, h3, h4, h5⟩
    · exact .inl ⟨rfl, .inl (by linarith)⟩
    · exact .inl ⟨rfl, .inr ⟨by rw [hyi] at h2; linarith, fun j j1 j2 => by linarith [h3 j j1 j2]⟩⟩
    · exact .inr ⟨h1, by linarith, k₀, h3, by rw [hy f h1.symm]; linarith, by rw [hy f h1.symm]; exact h5⟩
  · obtain ⟨rfl, h2, h3, ho, -⟩ := A.fall hB n1 n2 n4
    refine ⟨.inl rfl, new (.inl rfl) fun _ _ => ?_⟩
    by_cases hic : i = c
    · exact .inl ⟨hic, .inl h3⟩
    · obtain ⟨k₀, h⟩ := ho
      exact .inr ⟨hic, h3, k₀, by rw [hy c (Ne.symm hic)]; exact h⟩

end UnderAim

/-- **The leader serves**: all followers are good for `Λ`, and the leader takes a new target. -/
theorem under_good (T : UnderTeam col l f) (C : Fix col x y e l) (B₁ : RisingBase col x y l v) (hv : v ≤ B + 1 / 10) (hΛ : Λ ≤ v) (U : UnderCrew col x y l f f B Λ) (O : UnderOff y f B Λ)
    (nw : (∀ j, j ≠ l → j ≠ f → Dn col x y Λ j) → rowOf col Λ f ≤ (y f).2) (hb : Λ - B < 3 / 125)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2) (hG : ∀ j, j ≠ l → Gd col x Λ j) (hy : ∀ j, j ≠ l → y' j = y j)
    (hz : y' l ≠ x l) (hS : SevenOddHeld.Sd col x l (y' l)) (hr : (x l).1 ≠ 0 → ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Λ (signalFor col x 0 Λ q) t) :
    UnderFree col x y' l f B v Λ := by
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := U.b0
  have b1 := U.b1
  have yf := hy f T.fl
  have dn : ∀ {j}, j ≠ l → Dn col x y' Λ j → Dn col x y Λ j := fun {j} hj h => ⟨by rw [← hy j hj]; exact h.1, h.2⟩
  have U' : UnderCrew col x y' l f f B Λ := ⟨U.b0, U.b1, fun j j1 j2 j3 => by unfold Dn; rw [hy j j1]; exact U.ot j j1 j2 j3,
    fun j hj => by have hj : j = f := hj.elim id id
                   rw [hj, yf]; exact U.fo f (.inl rfl)⟩
  have hx := B₁.xl
  -- the new state from the new base, the heights and the way of the leader
  have build : |(x l).1| < 2 / 5 → |(y' l).1| < 2 / 5 → 0 ≤ (x l).1 * (y' l).1 → (v - 9 ≤ (y' l).2 ∧ (y' l).2 ≤ v) →
      ((∃ j, j ≠ l ∧ j ≠ f ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (y' l).2) → _ → UnderFree col x y' l f B v Λ := fun h1 h2 h3 h4 h5 h6 =>
    ⟨under_near B₁ hy h1 h2 h3 ⟨by rw [hK]; linarith [h4.1], h4.2⟩, hv, U', by obtain ⟨k₀, h⟩ := O; exact ⟨k₀, by rw [yf]; exact h⟩,
      fun h => by rw [yf]; exact nw fun j j1 j2 => dn j1 (h j j1 j2), hb,
      fun ⟨j, j1, j2, h⟩ hlt => ⟨hd ⟨j, j1, j2, dn j1 h⟩ hlt, h5 ⟨j, j1, j2, dn j1 h⟩ hlt⟩, h6⟩
  obtain ⟨-, hSd⟩ := hS.resolve_left hz
  by_cases h0 : (x l).1 = 0
  · have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0', b1', h⟩
    · exfalso
      obtain ⟨-, h1, h2⟩ := under_pat U T C O (i := l) ⟨fun j hj => hP.1 j hj.1, fun j g hj hg => hP.2 j g hj.1 hg.1⟩ fun h => absurd rfl h
      linarith [nw h1]
    obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
    obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
    rcases h with ⟨-, h1, g, hg, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · obtain ⟨-, r1, r2, r3⟩ := C.ray hg b0' b1' h3
      refine build a0 (by linarith) (by rw [h0, zero_mul]) ⟨by linarith, by linarith⟩ (fun _ _ => r1)
        (.inr (.inl ⟨g, hg, Ξ, 0, β, le_rfl, le_rfl, zero_le_one, b0', b1', ?_, h3, fun h => absurd h zero_ne_one⟩))
      rw [onWay_zero]; exact Prod.ext h0 h1
    · exact absurd h0 h1
    · have e1 : (y' l).1 = 0 := by rw [h1]; show (x l).1 + β * (0 - (x l).1) = 0; rw [h0]; ring
      have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h1]; rfl
      rw [hK] at hx
      refine build a0 (by rw [e1, abs_zero]; norm_num) (by rw [h0, zero_mul]) ⟨by rw [e2]; nlinarith, by rw [e2]; nlinarith⟩ (fun h hlt => ?_) (.inr (.inr (.inr ⟨h0, .inl e1⟩)))
      have := hd h hlt
      rw [e2]; nlinarith
  · obtain ⟨q, hq, t, t0, t1, ht⟩ := hr h0
    obtain ⟨r0, -, -, r3⟩ := C.ray hq t0 t1 ht
    obtain ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', hrow⟩ : ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
        x l = onWay 0 Λ (signalFor col x 0 Λ q) t ∧ y' l = onWay 0 Λ (signalFor col x 0 Λ q) t' ∧ (t = 1 → (x q).2 = rowOf col Λ q) := by
      have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Λ) β →
          ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ y' l = onWay 0 Λ (signalFor col x 0 Λ q) t' := fun {β} b0 b1 h =>
        ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
      rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG', β, b0', b1', h⟩
      · obtain ⟨β, b0', b1', h⟩ := h h0
        obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hG
        rw [← e1] at h
        obtain ⟨t', c1, c2, c3⟩ := home b0' b1' h
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
      obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
      obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, g, hg, s, s0, h1, h3⟩ | ⟨h1, h3⟩
      · exact absurd h1 h0
      · have s1 : s ≤ 1 := by
          have := SevenOddPrice.ray_rad C hg h1
          rw [r0] at this
          nlinarith
        have e : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' g) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
        refine ⟨g, hg, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
        rw [e, h1, hs]; congr 1; ring
      · obtain ⟨t', c1, c2, c3⟩ := home b0' b1' h3
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩
    obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    obtain ⟨-, r1', r2', r3'⟩ := C.ray hq t0' t1' ht'
    have hside : 0 ≤ (x l).1 * (y' l).1 := by
      rw [ht, ht']; unfold onWay; simp only
      have : (0 + t * ((signalFor col x 0 Λ q).1 - 0)) * (0 + t' * ((signalFor col x 0 Λ q).1 - 0)) = t * t' * (signalFor col x 0 Λ q).1 ^ 2 := by ring
      rw [this]; positivity
    exact build (by linarith) (by linarith) hside ⟨by linarith, by linarith⟩ (fun _ _ => r1')
      (.inr (.inl ⟨q, hq, Λ, t, t', le_rfl, t0, t1, t0', t1', ht, ht', fun h => .inr (hrow h).le⟩))

/-- A break at `2/5` with all followers on one height is complete. -/
theorem under_wait (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) {V : ℝ} (h1 : ∀ j, j ≠ l → (x j).2 = V) (h2 : |(x l).1| ≤ 2 / 5)
    (h3 : (x l).2 = V + |(x l).1| / 4) : |(x l).1| < 2 / 5 := by
  refine lt_of_le_of_ne h2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
  · obtain ⟨rfl, rfl⟩ := C.ld hb
    exact ⟨by rw [SevenSpanOdd.offs_mid]; exact h, rfl⟩
  · rw [h1 g ((SevenSpanOdd.foll_iff C.ho C.hn C.hc C.hl).1 hg), h3, h]; linarith

/-- A leader that breaks near a follower on its row does not go below `Λ - 1/3`. -/
theorem under_brk (K : Brk col x l (y' l)) (hj : j ≠ l) (hd : Dn col x y Λ j) (h1 : Λ - 1 / 3 ≤ (x l).2) (hlt : |(x l).1| < 2 / 5) :
    Λ - 1 / 3 ≤ (y' l).2 := by
  have : ¬ (y' l).2 < (x l).2 := fun h => by
    have h3 := K.dn hlt h j hj
    have h4 := hd.2
    rw [row_eq] at h4
    linarith [rr_one col j]
  linarith [not_lt.1 this]

/-- **The leader looks**: it goes on outwards; or it serves and nobody is called any more, and then `c`, if it is not `f`, has come to its row; or `f` is served; or all rest but `f`, which has a target below its row. -/
theorem UnderAim.lead (A : UnderAim col x y l f c B v Λ k N) (hΛ : Λ ≤ v) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    UnderAim col x y' l f c B v Λ k N ∨ ((∃ Ξ, Ξ ≤ v ∧ UnderFree col x y' l f B v Ξ) ∧ (c ≠ f → y c = x c)) ∨ (c = f ∧ RisingServed col x y l Λ f) ∨ UnderEnd col x y l f Λ := by
  by_cases hz : y' l = x l
  · left
    have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact A
  have h0 : (x l).1 ≠ 0 := fun h => by have := A.x0; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := A.cr.b0
  have b1 := A.cr.b1
  obtain ⟨a, a1, a2, a3, -, -⟩ := T.other c c c
  have hxv := A.ba.xl.2.trans A.hv
  have hot := A.cr.ot a a1 a2 a3
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exfalso
    have hlt := under_wait C hW h1 h2 h3
    obtain ⟨-, r2⟩ := A.rg.resolve_left (not_le.2 hlt)
    obtain ⟨r1, -⟩ := A.rg.resolve_left (not_le.2 hlt)
    have hh := SevenOddCalm.home A.N1 A.Nl
    have hV := h1 a a1
    rcases hot with ⟨h4, h5, -⟩ | hd
    · linarith
    · have := (A.dp ⟨a, a1, a2, a3, hd⟩ hlt).1
      have h4 := hd.2
      rw [row_eq] at h4
      linarith [rr_one col a]
  · left
    have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K.out h0).mono fun _ h => h.elim
    have hav : (x a).2 ≤ v := by
      rcases hot with ⟨-, -, h⟩ | hd
      · exact h.trans hΛ
      · have h4 := hd.2; rw [row_eq] at h4; linarith [rr_one col a]
    have hyc := hy c A.cl
    have hyf := hy f T.fl
    refine ⟨A.ba.brk a1 hav hy K, A.hv, ⟨b0, b1, fun j j1 j2 j3 => by unfold Dn; rw [hy j j1]; exact A.cr.ot j j1 j2 j3, fun j hj => ?_⟩, A.cl, A.k1, A.k2, A.N1, A.Nl, A.Nc, A.x0, A.rg, hO,
      by rw [hyc]; exact A.rk, fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_, by unfold UnderBd UnderOff; rw [hyf]; exact A.bd⟩
    · rw [hy j (by rcases hj with h | h <;> rw [h]; exacts [T.fl, A.cl])]; exact A.cr.fo j hj
    · have hd : Dn col x y Λ j := ⟨by rw [← hy j j1]; exact hd.1, hd.2⟩
      have := (A.dp ⟨j, j1, j2, j3, hd⟩ hlt).1
      exact ⟨this, under_brk K j1 hd this hlt⟩
  right
  obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
  have hG := (hSd.resolve_left hz).1 Ξ h0 hS
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain ⟨hB, hΛ'⟩ := A.cr.lev a1 a2 a3 (hG a a1) r1 r2 hxv fun hd => (A.dp ⟨a, a1, a2, a3, hd⟩ (by linarith)).1
  have fo := A.cr.fo f (.inl rfl)
  have fg := SevenOddPrice.gd_le (hG f T.fl)
  rcases A.reach T C hq (rk_pos (mem_palette col q)) (by rw [← T.hκ]; exact rk_le _ _) t0 t1 ht with ⟨rfl, hk, rfl, -⟩ | ⟨N', n1, n2, n3, n4⟩
  · -- the leader is on the signal point of `q`, which has the right rank
    rw [onWay_one] at ht
    have hrow : (x q).2 = rowOf col Ξ q := by
      rcases (hSd.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ', hG', β, b0', b1', h⟩
      · exact (SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hG).2 q hq
      obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
      obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, g, hg, s, s0, h1, h3⟩ | ⟨h1, -⟩
      · exact absurd h1 h0
      · exfalso
        have es : s = 1 := by
          have := SevenOddPrice.ray_rad C hg h1
          rw [r0] at this
          nlinarith
        rw [es, onWay_one] at h1
        refine hz ?_
        rw [h3, ← h1]
        unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      · exact h1 q hq h0 ht
    have hk' : (rr col q : ℝ) = k := by exact_mod_cast hk
    have fq := A.cr.fo q (.inr rfl)
    have rk := A.rk
    have hrow' := hrow
    rw [row_eq, hk'] at hrow'
    obtain rfl : Ξ = Λ := by linarith
    have hyq : y q = x q := Prod.ext (C.yx hq) (by linarith)
    by_cases hqf : q = f
    · subst hqf
      refine .inr (.inl ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, by rw [hyl]; exact mul_self_nonneg _, fun h => by rw [hyl]; exact h,
        fun _ => .inl (by rw [hyl]; linarith)⟩, hS, hG, hrow, hyq, hyl, ht⟩)
      · by_cases h : j = q
        · rw [h, hK]; constructor <;> linarith
        · rw [hK]
          rcases A.cr.ot j hj h h with ⟨h1, h2, h3⟩ | hd
          · constructor <;> linarith
          · have h4 := hd.2; rw [hd.1, h4, row_eq]
            rcases under_rr T j with h | h <;> rw [h] <;> constructor <;> linarith
      · by_cases h : j = q
        · rw [h]; constructor <;> linarith
        · rcases A.cr.ot j hj h h with ⟨h1, h2, h3⟩ | hd
          · constructor <;> linarith
          · have h4 := hd.2; rw [hd.1, h4, row_eq]
            constructor <;> linarith [rr_one col j]
      · by_cases h : j = q
        · rw [h]; exact .inl fq.2.1
        · rcases A.cr.ot j hj h h with ⟨h1, h2, h3⟩ | hd
          · exact .inl h2
          · rw [hd.1]; exact .inl le_rfl
      · rw [hK]; constructor <;> linarith
      · rw [hyl, hK]; constructor <;> linarith
    obtain ⟨hb, ho⟩ := (A.bd.resolve_left fun h => hqf h.1).2
    have hdq : Dn col x y Ξ q := ⟨hyq, hrow⟩
    have U : UnderCrew col x y l f f B Ξ := ⟨b0, b1, fun j j1 j2 _ => by
      by_cases h : j = q
      · rw [h]; exact .inr hdq
      · exact A.cr.ot j j1 j2 h, fun j hj => by rw [hj.elim id id]; exact fo⟩
    by_cases hw : (∀ j, j ≠ l → j ≠ f → Dn col x y Ξ j) ∧ (y f).2 < rowOf col Ξ f
    · refine .inr (.inr ⟨hS, fun j hj => ?_, fo.1, fo.2.1, hw.2⟩)
      by_cases h : j = l
      · rw [h, hyl]
      · exact (hw.1 j h hj).1
    exact .inl ⟨⟨Ξ, hΛ, under_good T C A.ba A.hv hΛ U ho (fun h => not_lt.1 fun h' => hw ⟨h, h'⟩) hb (fun _ _ => r1) hG hy hz hSd
      fun _ => ⟨q, hq, 1, zero_le_one, le_rfl, by rw [onWay_one]; exact ht⟩⟩, fun _ => hyq⟩
  · -- the level has fallen
    obtain ⟨rfl, -, h3, ho, hlt⟩ := A.fall hB n1 n2 n4
    have U : UnderCrew col x y l c c B Ξ := A.cr.next (i := c) (.inl rfl) (fun _ _ _ => rfl) hB hΛ' (fun j j1 _ => hG j j1) T.fl ⟨by linarith, fo.2.1, fg⟩
    have no : ∀ j, j ≠ l → j ≠ c → ¬ Dn col x y Ξ j := fun j j1 j2 hd =>
      hlt.ne (A.cr.dn_next (i := c) (y' := y) (.inl rfl) hB hΛ' (fun j j1 _ => hG j j1) j1 j2 j2 hd).2
    exact .inl ⟨⟨Ξ, hΛ'.trans hΛ, under_good T C A.ba A.hv (hΛ'.trans hΛ) U ho (fun h => absurd (h a a1 a2) (no a a1 a2)) h3 (fun ⟨j, j1, j2, hd⟩ => absurd hd (no j j1 j2)) hG hy hz hSd
      fun _ => ⟨q, hq, t, t0, t1, ht⟩⟩, fun h => absurd rfl h⟩

namespace UnderFree

variable (F : UnderFree col x y l f B v Λ)
include F

/-- **A move keeps the state.** -/
theorem move (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : UnderFree col x' y l f B v Λ := by
  have hs : ∀ {q L}, q ≠ l → signalFor col x' 0 L q = signalFor col x 0 L q := fun {q L} hq => by unfold signalFor; rw [C.same C' hq]
  have back : ∀ {j}, j ≠ l → j ≠ f → Dn col x' y Λ j → Dn col x y Λ j := fun j1 j2 hd => F.cr.dn_back j1 j2 j2 hd
  have fo := F.cr.fo f (.inl rfl)
  refine ⟨F.ba.move h, F.hv, F.cr.move h, F.of, fun hd => F.nw fun j j1 j2 => back j1 j2 (hd j j1 j2), F.hb, fun ⟨j, j1, j2, hd⟩ hlt => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := F.dp ⟨j, j1, j2, back j1 j2 hd⟩ (under_far F.ba h hlt)
    exact ⟨h.ge p1 p2, p2⟩
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  rcases F.ld with ⟨-, h1⟩ | ⟨q, hq, L, t, t', hL, t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h1, h3⟩ | ⟨h0, h1⟩
  · left
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun _ h => h.elim⟩
  · refine .inr (.inl ⟨q, hq, L, t + β * (t' - t), t', hL, ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
    · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
    · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
    · rw [hs hq]; exact h3
    · rcases t1.lt_or_eq with ht1 | ht1
      · left
        rcases b1.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
        · rw [hb] at ht; linarith
      · refine (h4 ht1).imp_right fun h5 => h.le h5 (le_trans ?_ h5)
        by_cases hqf : q = f
        · rw [hqf]; exact fo.2.1
        · rcases F.cr.ot q hq hqf hqf with ⟨-, h6, -⟩ | hd
          · exact h6
          · rw [hd.1]
  · exact .inr (.inr (.inl ⟨h.ge h1 h3, h3⟩))
  · by_cases h0' : (x' l).1 = 0
    · refine .inr (.inr (.inr ⟨h0', h1.imp_right fun h1 => ?_⟩))
      rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
    · left
      refine ⟨h0', ?_⟩
      have h1 := h1.resolve_left fun h2 => h0' (by rw [e1, h0, h2]; ring)
      rw [hβ] at h0' ⊢
      exact SevenSpanMid.out_of_col b0 b1 h0 h1 h0'

/-- **A follower looks**: nothing changes, or it obeys a call. -/
theorem foll (hv : Λ ≤ v) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : y' = y ∨ UnderCall col x y' l f i B v := by
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have still : y' i = x i → y' = y := fun h => funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact .inl (still h)
    · exfalso
      obtain ⟨-, h1, h2⟩ := under_pat F.cr T C F.of h.pat fun _ => ⟨hyi, k, h.k1, by rw [← T.hκ]; exact h.k2, h.own⟩
      linarith [F.nw h1]
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 k3
  have k2' := k2
  rw [T.hκ] at k2
  obtain ⟨j, j1, j2, j3, -, -⟩ := T.other i i i
  have hxv := F.ba.xl.2.trans F.hv
  obtain ⟨hB, hΛ⟩ := F.cr.lev j1 j2 j2 (hG j j1 j3) c3.le c2.le hxv fun hd => (F.dp ⟨j, j1, j2, hd⟩ (by linarith)).1
  have hyl := hy l hi.symm
  have hy' : ∀ j, j ≠ l → j ≠ i → y' j = y j := fun j _ h => hy j h
  unfold row at r1 z2
  have kk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2
  have hvB : v - 1 / 10 ≤ B := by linarith [F.hv]
  by_cases hO : Out (x l) (y l) (fun _ : Fin n => False) x
  · right
    refine under_new (hΛ.trans hv) T C (F.ba.follow hi hy (by rw [hK]; linarith) z3) F.hv (F.cr.next (.inl rfl) hy' hB hΛ hG T.fl ⟨by linarith, z3, r2⟩) hi k1 k2 k3 (by rw [hyl]; exact hO) (by linarith)
      (fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_) hG fun _ _ => ?_
    · obtain ⟨hd, he⟩ := F.cr.dn_next (.inl rfl) hB hΛ hG j1 j2 j3 hd
      rw [he, hyl]
      exact (F.dp ⟨j, j1, j2, hd⟩ hlt).2
    · by_cases hif : i = f
      · exact .inl ⟨hif, .inl (by linarith [F.hb])⟩
      · obtain ⟨k₀, h1, h2, h3⟩ := F.of
        exact .inr ⟨hif, by linarith [F.hb], k₀, h1, by rw [hy f (Ne.symm hif)]; linarith, by rw [hy f (Ne.symm hif)]; exact h3⟩
  left
  rcases F.ld with ⟨-, h⟩ | ⟨q, hq, L, t, t', hL, t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h hO
  · -- on a ray: only at its end, under the same level
    have r0 := (C.ray hq t0 t1 h1).1
    have hLe : Ξ = L := by
      refine le_antisymm (hΛ.trans hL) (not_lt.1 fun hlt => ?_)
      unfold rad at r0 c1
      nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < L + Ξ - 2 * (x l).2 by linarith)]
    subst hLe
    have ht : t = 1 := by rw [c1] at r0; nlinarith
    rw [ht, onWay_one] at h1
    obtain ⟨rfl, rfl⟩ := C.dec hi hq k1 k2' (rk_pos (mem_palette col q)) (rk_le _ _) k3 h1
    rcases h4 ht with h4 | h4
    · refine absurd ?_ hO
      rw [h3, h4, onWay_one, ← h1]
      exact Out.self c4
    · refine still (Prod.ext z1 (le_antisymm z3 (h4.trans ?_)))
      rw [row_eq]; linarith
  · linarith
  · exact absurd h h0

/-- **The leader looks.** -/
theorem lead (hΛ : Λ ≤ v) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : ∃ Ξ, Ξ ≤ v ∧ UnderFree col x y' l f B v Ξ := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact ⟨Λ, hΛ, F⟩
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := F.cr.b0
  have b1 := F.cr.b1
  have hvB := F.hv
  have yf := hy f T.fl
  have fo := F.cr.fo f (.inl rfl)
  obtain ⟨a, a1, a2, -, -, -⟩ := T.other l l l
  have hxv := F.ba.xl.2.trans F.hv
  have hot := F.cr.ot a a1 a2 a2
  have hof : ∀ {Ξ}, Ξ ≤ Λ → UnderOff y f B Ξ := fun {Ξ} h => by
    obtain ⟨k₀, h1, h2, h3⟩ := F.of
    exact ⟨k₀, h1, by linarith, h3⟩
  -- all followers are good for a level `Ξ`
  have crew : ∀ {Ξ}, B ≤ Ξ → Ξ ≤ Λ → (∀ j, j ≠ l → Gd col x Ξ j) → UnderCrew col x y l f f B Ξ ∧
      ∀ j, j ≠ l → j ≠ f → Dn col x y Ξ j → Dn col x y Λ j ∧ Ξ = Λ := fun {Ξ} hB h hG =>
    ⟨F.cr.next (i := f) (.inl rfl) (fun _ _ _ => rfl) hB h (fun j j1 _ => hG j j1) T.fl ⟨by linarith, fo.2.1, SevenOddPrice.gd_le (hG f T.fl)⟩,
      fun j j1 j2 hd => F.cr.dn_next (i := f) (y' := y) (.inl rfl) hB h (fun j j1 _ => hG j j1) j1 j2 j2 hd⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · -- a homecoming
    have hlt := under_wait C hW h1 h2 h3
    have hV := h1 a a1
    have hpos := abs_nonneg (x l).1
    have hBV : B ≤ V ∧ V ≤ Λ := by
      rcases hot with ⟨h4, h5, h6⟩ | hd
      · constructor <;> linarith
      · have := (F.dp ⟨a, a1, a2, hd⟩ hlt).1
        have h4 := hd.2
        rw [row_eq] at h4
        linarith [rr_one col a]
    obtain ⟨U, -⟩ := crew hBV.1 hBV.2 fun j hj => .inl (h1 j hj)
    obtain ⟨β, b0', b1', h4⟩ := under_home C h0 h1 h2 h3 hT
    have no : ∀ j, j ≠ l → ¬ (x j).2 = rowOf col V j := fun j hj hd => by
      rw [h1 j hj, row_eq] at hd; linarith [rr_one col j]
    have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [h4]; show (x l).1 + β * (0 - (x l).1) = _; ring
    have e2 : (y' l).2 = (x l).2 + β * (V - (x l).2) := by rw [h4]; rfl
    have h5 : V ≤ (y' l).2 ∧ (y' l).2 ≤ (x l).2 := by constructor <;> rw [e2] <;> nlinarith
    refine ⟨V, hBV.2.trans hΛ, under_near F.ba hy hlt ?_ ?_ ⟨by rw [hK]; linarith, h5.2.trans F.ba.xl.2⟩, F.hv, ⟨U.b0, U.b1, fun j j1 j2 j3 => ?_, fun j hj => ?_⟩, ?_,
      fun h => absurd (h a a1 a2).2 (no a a1), by linarith [F.hb], fun ⟨j, j1, _, hd⟩ => absurd hd.2 (no j j1), .inr (.inr (.inl ⟨by linarith, h5.1⟩))⟩
    · rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1')]; nlinarith
    · rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1') (sq_nonneg (x l).1)]
    · unfold Dn; rw [hy j j1]; exact U.ot j j1 j2 j3
    · rw [hj.elim id id, yf]; exact U.fo f (.inl rfl)
    · obtain ⟨k₀, h⟩ := hof hBV.2
      exact ⟨k₀, by rw [yf]; exact h⟩
  · -- a break
    have hav : (x a).2 ≤ v := by
      rcases hot with ⟨-, -, h⟩ | hd
      · exact h.trans hΛ
      · have h4 := hd.2; rw [row_eq] at h4; linarith [rr_one col a]
    have back : ∀ {j}, j ≠ l → Dn col x y' Λ j → Dn col x y Λ j := fun {j} hj hd => ⟨by rw [← hy j hj]; exact hd.1, hd.2⟩
    refine ⟨Λ, hΛ, F.ba.brk a1 hav hy K, F.hv, ⟨b0, b1, fun j j1 j2 j3 => ?_, fun j hj => ?_⟩, ?_, fun h => ?_, F.hb, fun ⟨j, j1, j2, hd⟩ hlt => ?_, ?_⟩
    · unfold Dn; rw [hy j j1]; exact F.cr.ot j j1 j2 j3
    · rw [hj.elim id id, yf]; exact fo
    · obtain ⟨k₀, h⟩ := F.of
      exact ⟨k₀, by rw [yf]; exact h⟩
    · rw [yf]; exact F.nw fun j j1 j2 => back j1 (h j j1 j2)
    · have := (F.dp ⟨j, j1, j2, back j1 hd⟩ hlt).1
      exact ⟨this, under_brk K j1 (back j1 hd) this hlt⟩
    · by_cases h0 : (x l).1 = 0
      · exact .inr (.inr (.inr ⟨h0, K.mid h0⟩))
      · exact .inl ⟨h0, (K.out h0).mono fun _ h => h.elim⟩
  · -- a good view
    have go : ∀ {Ξ}, B ≤ Ξ → Ξ ≤ Λ → (∀ j, j ≠ l → Gd col x Ξ j) →
        ((x l).1 ≠ 0 → ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t) → ∃ Ξ, Ξ ≤ v ∧ UnderFree col x y' l f B v Ξ := fun {Ξ} hB h hG hr => by
      obtain ⟨U, hU⟩ := crew hB h hG
      refine ⟨Ξ, h.trans hΛ, under_good T C F.ba F.hv (h.trans hΛ) U (hof h) (fun hd => ?_) (by linarith [F.hb]) (fun ⟨j, j1, j2, hd⟩ hlt => ?_) hG hy hz hSd hr⟩
      · rw [(hU a a1 a2 (hd a a1 a2)).2]
        exact F.nw fun j j1 j2 => (hU j j1 j2 (hd j j1 j2)).1
      · obtain ⟨h1, h2⟩ := hU j j1 j2 hd
        rw [h2]; exact (F.dp ⟨j, j1, j2, h1⟩ hlt).1
    by_cases h0 : (x l).1 = 0
    · rcases (hSd.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ, hG, -⟩
      · exfalso
        obtain ⟨-, h1, h2⟩ := under_pat F.cr T C F.of (i := l) ⟨fun j hj => hP.1 j hj.1, fun j g hj hg => hP.2 j g hj.1 hg.1⟩ fun h => absurd rfl h
        linarith [F.nw h1]
      · obtain ⟨p, q, p1, q1, hp, hq⟩ := T.ranks C f
        obtain ⟨hB, h⟩ := F.cr.lev_two p1 q1 hp hq (hG p p1.1) (hG q q1.1)
        exact go hB h hG fun h => absurd h0 h
    · obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
      have hG := (hSd.resolve_left hz).1 Ξ h0 hS
      obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
      obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
      obtain ⟨hB, h⟩ := F.cr.lev a1 a2 a2 (hG a a1) r1 r2 hxv fun hd => (F.dp ⟨a, a1, a2, hd⟩ (by linarith)).1
      exact go hB h hG fun _ => ⟨q, hq, t, t0, t1, ht⟩

end UnderFree

/-- **A late call of `f`**: if all other followers rest, the state is `RisingShown` or `RisingOut`. -/
theorem under_late (T : UnderTeam col l f) (C : Fix col x y e l) (H : UnderCall col x y l f f B v) (hr : ∀ j, j ≠ l → j ≠ f → y j = x j) :
    ∃ Λ a b k, Λ ≤ v ∧ (RisingShown col x y l Λ f a b k ∨ RisingOut col x y l Λ f a b) := by
  obtain ⟨Λ, k, N, hΛ, A, hs, hG⟩ := H
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have k2 : k ≤ (palette col).card := by rw [T.hκ]; exact A.k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts T.fl A.k1 k2 hs
  have b1 := A.cr.b1
  have b0 := A.cr.b0
  have fo := A.cr.fo f (.inl rfl)
  have hv := A.hv
  obtain ⟨a, b, hP⟩ : ∃ a b, RisingPin col x y l Λ f a b := by
    by_cases h : ∃ a, a ≠ l ∧ a ≠ f ∧ (x a).2 = Λ
    · obtain ⟨a, a1, a2, a3⟩ := h
      exact ⟨a, a, a1, a2, hr a a1 a2, .inl a3⟩
    · push Not at h
      obtain ⟨a, a1, a2, -, -, -⟩ := T.other l l l
      obtain ⟨b, b1, b2, b3, -, -⟩ := T.other a a a
      exact ⟨a, b, a1, a2, hr a a1 a2, .inr ⟨(hG a a1 a2).resolve_left (h a a1 a2), b1, b2, b3.symm, hr b b1 b2, (hG b b1 b2).resolve_left (h b b1 b2)⟩⟩
  have hB : ∀ j, j ≠ l → Λ - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ := fun j hj => by
    by_cases h : j = f
    · rw [h]; exact fo
    · rw [hr j hj h]
      have := SevenOddPrice.gd_le (hG j hj h)
      refine ⟨?_, le_rfl, this⟩
      rcases hG j hj h with h | h
      · linarith
      · rw [h, row_eq]; rcases under_rr T j with h | h <;> rw [h] <;> linarith
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have yl : (y l).2 ≤ (x l).2 := (A.ou.near hlt).2.1
  have hxl := A.ba.xl
  have hyl := A.ba.yl
  rw [hK] at hxl hyl
  have ba : RisingBase col x y l Λ := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => .inl (hB j hj).2.1, ?_, ?_, A.ba.sd, A.ba.fa, fun h => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hB j hj
      rw [hK]; constructor <;> linarith
    · obtain ⟨h1, h2, h3⟩ := hB j hj
      constructor <;> linarith
    · rw [hK]; constructor <;> linarith
    · rw [hK]; constructor <;> linarith
    · rcases A.ba.bk h with h | h | ⟨-, -, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hK] at h; linarith
  refine ⟨Λ, a, b, k, hΛ, ?_⟩
  by_cases hyx : y l = x l
  · exact .inl ⟨ba, T.fl, hP, hyx, A.k1, k2, hs, by unfold row; linarith [A.rk], fo.2.1, fo.2.2⟩
  · refine .inr ⟨ba, T.fl, hP, c4, A.ou, c1.ge, not_le.1 fun h => hyx (rad_eq A.ou c2 c1 h), fun _ => ⟨k, A.k1, k2, hs⟩, fun hd h => ?_⟩
    exact A.dp ⟨a, hP.1, hP.2.1, hP.2.1, hP.2.2.1, hd⟩ h

/-- **How many falls fit into the band** from `B` to `v`, for a signal with the angle `N π/14` (`N = 2 (|u| - 1) + k` for the column `u` and the rank `k`): after a fall from this signal point there is no room for a second fall. -/
def UnderBand (u : ℝ) (k : ℕ) (B v : ℝ) : Prop :=
  v ≤ B + 1 / 10 ∧ ∀ N j : ℕ, (N : ℝ) = (|u| - 1) * 2 + k → 1 ≤ j → j < N → v - B < 3 / 125 + (Real.sin (N * tau) - Real.sin (j * tau)) / 3

/-- For the first rank and a follower next to the middle column the whole band of rule W is allowed: the level cannot fall. -/
theorem under_band_one {u : ℝ} (hu : |u| = 1) (h : v ≤ B + 1 / 10) : UnderBand u 1 B v := ⟨h, fun N j hN j1 hj => by
  rw [hu] at hN
  have : N = 1 := by exact_mod_cast (by rw [hN]; norm_num : (N : ℝ) = (1 : ℕ))
  omega⟩

/-- For every signal a band of less than `6/125` is allowed. -/
theorem under_band_low (T : UnderTeam col l f) (C : Fix col x y e l) (k1 : 1 ≤ k) (k2 : k ≤ 2) (h : v < B + 6 / 125) : UnderBand (x f).1 k B v := ⟨by linarith, fun N j hN j1 hj => by
  obtain ⟨N', -, n2, n3, -⟩ := sig_seven (L := v) C T.h7 T.hκ T.fl k1 k2 rfl
  obtain rfl : N = N' := by exact_mod_cast hN.trans n3.symm
  linarith [under_sine j1 hj n2]⟩

/-- **The band in numbers**: for each of the six signals the band that `UnderBand` allows, up to rounding.  Compare with the whole band `1/10` of rule W. -/
theorem under_band_num {u : ℝ} (h : v ≤ B + 1 / 10)
    (hu : (|u| = 1 ∧ k = 1) ∨ (|u| = 1 ∧ k = 2 ∧ v < B + 59 / 625) ∨ (|u| = 2 ∧ k = 1 ∧ v < B + 871 / 10000) ∨ (|u| = 2 ∧ k = 2 ∧ v < B + 383 / 5000) ∨
      (|u| = 3 ∧ k = 1 ∧ v < B + 159 / 2500) ∨ (|u| = 3 ∧ k = 2 ∧ v < B + 243 / 5000)) : UnderBand u k B v := by
  obtain ⟨t0, t7, -, -⟩ := tau_sin
  obtain ⟨u2, u3, u4, u5, u6⟩ := under_cost_eq
  have key : ∀ N₀ : ℕ, N₀ ≤ 6 → (|u| - 1) * 2 + (k : ℝ) = N₀ → v - B < 3 / 125 + underCost N₀ → UnderBand u k B v := fun N₀ h6 h1 h2 => ⟨h, fun N j hN j1 hj => by
    obtain rfl : N = N₀ := by exact_mod_cast hN.trans h1
    have h6 : (N : ℝ) ≤ 6 := by exact_mod_cast h6
    linarith [under_cost j1 hj (by nlinarith)]⟩
  rcases hu with ⟨h1, rfl⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩
  · exact under_band_one h1 h
  · exact key 2 (by norm_num) (by rw [h1]; norm_num) (by rw [u2]; linarith)
  · exact key 3 (by norm_num) (by rw [h1]; norm_num) (by rw [u3]; linarith)
  · exact key 4 (by norm_num) (by rw [h1]; norm_num) (by rw [u4]; linarith)
  · exact key 5 (by norm_num) (by rw [h1]; norm_num) (by rw [u5]; linarith)
  · exact key 6 (by norm_num) (by rw [h1]; norm_num) (by rw [u6]; linarith)

/-- **Never three falls of three different followers.**  (Repeated falls of one follower are not excluded.)  Three falls from signal points of three different followers cost more than the whole band `1/10` of rule W: only two followers are in the outermost columns. -/
theorem under_three_falls (C : Fix col x y e l) (h7 : n = 7) (hi : i ≠ l) (hp : p ≠ l) (hq : q ≠ l) (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) {k₁ k₂ k₃ N₁ N₂ N₃ j₁ j₂ j₃ : ℕ}
    (k1 : k₁ ≤ 2) (k2 : k₂ ≤ 2) (k3 : k₃ ≤ 2) (n1 : (N₁ : ℝ) = (|(x i).1| - 1) * 2 + k₁) (n2 : (N₂ : ℝ) = (|(x p).1| - 1) * 2 + k₂) (n3 : (N₃ : ℝ) = (|(x q).1| - 1) * 2 + k₃)
    (i1 : 1 ≤ j₁) (i2 : 1 ≤ j₂) (i3 : 1 ≤ j₃) (l1 : j₁ < N₁) (l2 : j₂ < N₂) (l3 : j₃ < N₃) :
    1 / 10 < (Real.sin (N₁ * tau) - Real.sin (j₁ * tau)) / 3 + (Real.sin (N₂ * tau) - Real.sin (j₂ * tau)) / 3 + (Real.sin (N₃ * tau) - Real.sin (j₃ * tau)) / 3 := by
  obtain ⟨t0, t7, -, -⟩ := tau_sin
  -- one fall: its cost, and the cost if the column is not an outermost one
  have one : ∀ {g : Fin n} {k N j : ℕ}, g ≠ l → k ≤ 2 → (N : ℝ) = (|(x g).1| - 1) * 2 + k → 1 ≤ j → j < N →
      123 / 5000 ≤ (Real.sin (N * tau) - Real.sin (j * tau)) / 3 ∧ (|(x g).1| ≠ 3 → 263 / 5000 ≤ (Real.sin (N * tau) - Real.sin (j * tau)) / 3) := fun {g k N j} hg hk hN j1 hj => by
    have hk : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hc := abs_col C h7 hg
    have h6 : (N : ℝ) ≤ 6 := by rcases hc with h | h | h <;> rw [h] at hN <;> linarith
    have hcost := under_cost j1 hj (by nlinarith)
    obtain ⟨g1, g2⟩ := under_cost_ge (N := N) (by omega) (by exact_mod_cast h6)
    refine ⟨g1.trans hcost, fun h3 => (g2 ?_).trans hcost⟩
    have : (N : ℝ) ≤ 4 := by rcases hc.imp_right fun h => h.resolve_right h3 with h | h <;> rw [h] at hN <;> linarith
    exact_mod_cast this
  obtain ⟨a1, a2⟩ := one hi k1 n1 i1 l1
  obtain ⟨b1, b2⟩ := one hp k2 n2 i2 l2
  obtain ⟨c1, c2⟩ := one hq k3 n3 i3 l3
  by_cases h1 : |(x i).1| = 3
  · by_cases h2 : |(x p).1| = 3
    · by_cases h3 : |(x q).1| = 3
      · exfalso
        have ne : ∀ {a b : Fin n}, a ≠ l → b ≠ l → a ≠ b → (x a).1 ≠ (x b).1 := fun ha hb h h' => h (SevenSpanOdd.same_col C.hc (C.inn ha) (C.inn hb) h')
        have m1 := ne hi hp hip
        have m2 := ne hi hq hiq
        have m3 := ne hp hq hpq
        rcases abs_eq_abs.1 (h1.trans h2.symm) with h | h
        · exact m1 h
        rcases abs_eq_abs.1 (h1.trans h3.symm) with h' | h'
        · exact m2 h'
        · exact m3 (by linarith)
      · linarith [c2 h3]
    · linarith [b2 h2]
  · linarith [a2 h1]

/-- **The state at the signal.**  The leader is on the signal point of `f` under `v`, at rest or on its way outwards; `f` has all but at most `1/10` of its way to the row of the signal; every other follower has a target in the band, not above its place, or rests on its row, and then the leader does not go lower than `v - 1/3`. -/
theorem under_state (T : UnderTeam col l f) (C : Fix col x y e l) (hB : RisingBase col x y l v) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n (palette col).card 0 v (x f).1 k)
    (ho : Out (x l) (y l) (fun _ : Fin n => False) x) (hf : v - k - 1 / 2 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ v) (hw : (y f).2 ≤ v - k - 2 / 5) (hb : UnderBand (x f).1 k B v)
    (hot : ∀ j, j ≠ l → j ≠ f → (B ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v) ∨ Dn col x y v j)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn col x y v j) → v - 1 / 3 ≤ (y l).2) (hBv : B ≤ v) : ∃ N, UnderAim col x y l f f B v v k N := by
  obtain ⟨N, N1, N2, N3, N4, N5, N6⟩ := sig_seven C T.h7 T.hκ T.fl k1 k2 hs
  have c3 := (C.facts T.fl k1 (by rw [T.hκ]; exact k2) hs).2.2.1
  have kk : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  refine ⟨N, hB, hb.1, ⟨hBv, hb.1, fun j j1 j2 _ => hot j j1 j2, fun j hj => ?_⟩, T.fl, k1, k2, N1, N2, N3, N6, .inr ⟨N4.ge, N5.le⟩, ho, hf.1, fun ⟨j, j1, j2, _, h⟩ _ => ⟨c3.le, hd ⟨j, j1, j2, h⟩⟩,
    .inl ⟨rfl, .inr ⟨hw, fun j => hb.2 N j N3⟩⟩⟩
  rw [hj.elim id id]; exact ⟨by linarith, hf.2⟩

end grid

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddEnter (Entry Soon)
open SevenOddPrice (entry_fix)
open SevenOddCalm (Alone)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c B v : ℝ} {l f g i j : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k s t u T : ℕ}

/-- The leader was on the signal point of `g` (`UnderAim`), for some level not above `v`. -/
def UnderAimAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c B v : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Λ k N, Λ ≤ v ∧ UnderAim w.1.col (plc r α c t) (tgt r α c t) l f g B v Λ k N

/-- Nobody is called (`UnderFree`), for some level not above `v`. -/
def UnderFreeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c B v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Λ, Λ ≤ v ∧ UnderFree w.1.col (plc r α c t) (tgt r α c t) l f B v Λ

/-- `f` is served under a level not above `v`, or all rest but `f`, which has a target below its row. -/
def UnderDone (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Λ, Λ ≤ v ∧ (RisingServedAt r α c Λ l f t ∨ UnderEnd w.1.col (plc r α c t) (tgt r α c t) l f Λ)

/-- At the time `t` the robot `i` obeys a call. -/
def UnderObeys (r : SepERun (axesAt δ) program w.1 w.junk) (α c B v : ℝ) (l f i : Fin w.1.n) (t : ℕ) : Prop :=
  i ≠ l ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧ (∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∧
    UnderCall w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l f i B v

theorem UnderObeys.aim (H : UnderObeys r α c B v l f i t) : UnderAimAt r α c B v l f i (t + 1) := by
  obtain ⟨-, -, -, -, Λ, k, N, h1, h2, -⟩ := H
  exact ⟨Λ, k, N, h1, h2⟩

/-- **One event** after a call of `g`. -/
theorem under_aim_step (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (ht : s ≤ t) (hT : t ≤ T) (A : UnderAimAt r α c B v l f g t) :
    UnderDone r α c v l f t ∨ (∃ i, (g = f ∨ i = g) ∧ UnderObeys r α c B v l f i t) ∨
      ((∀ j, j ≠ l → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) ∧
        (UnderAimAt r α c B v l f g (t + 1) ∨ (UnderFreeAt r α c B v l f (t + 1) ∧ (g ≠ f → tgt r α c (t + 1) g = plc r α c (t + 1) g)))) := by
  obtain ⟨Λ, k, N, hΛ, A⟩ := A
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT A.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · refine .inr (.inr ⟨fun j _ h => by rw [h1, h3.fix h]; exact h, .inl ⟨Λ, k, N, hΛ, ?_⟩⟩)
    rw [h1] at C' ⊢
    exact A.move C h3 C'
  by_cases hi : i = l
  · subst hi
    have keep : ∀ j, j ≠ i → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j := fun j hj h => by rw [h3, h4 j hj]; exact h
    rcases A.lead hΛ Q C hW h1 h4 hT with h | ⟨⟨Ξ, h5, h⟩, h6⟩ | ⟨rfl, h⟩ | h
    · exact .inr (.inr ⟨keep, .inl ⟨Λ, k, N, hΛ, by rw [h3]; exact h⟩⟩)
    · exact .inr (.inr ⟨keep, .inr ⟨⟨Ξ, h5, by rw [h3]; exact h⟩, fun h => keep g A.cl (h6 h)⟩⟩)
    · exact .inl ⟨Λ, hΛ, .inl h⟩
    · exact .inl ⟨Λ, hΛ, .inr h⟩
  · obtain ⟨S, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases A.foll hΛ Q C hW hi h1 h4 ⟨S, σ, β, s', hQ, hs, b0, b1, hz⟩ with h | ⟨h5, h⟩
    · exact .inr (.inr ⟨fun j _ hj => by rw [h, h3]; exact hj, .inl ⟨Λ, k, N, hΛ, by rw [h, h3]; exact A⟩⟩)
    · exact .inr (.inl ⟨i, h5, hi, h1, h3, h4, by rw [h3]; exact h⟩)

/-- **One event** while nobody is called. -/
theorem under_free_step (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (ht : s ≤ t) (hT : t ≤ T) (F : UnderFreeAt r α c B v l f t) :
    (∃ i, UnderObeys r α c B v l f i t) ∨
      ((∀ j, j ≠ l → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) ∧ UnderFreeAt r α c B v l f (t + 1)) := by
  obtain ⟨Λ, hΛ, F⟩ := F
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT F.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · refine .inr ⟨fun j _ h => by rw [h1, h3.fix h]; exact h, Λ, hΛ, ?_⟩
    rw [h1] at C' ⊢
    exact F.move C h3 C'
  by_cases hi : i = l
  · subst hi
    obtain ⟨Ξ, h5, h⟩ := F.lead hΛ Q C hW h1 h4 hT
    exact .inr ⟨fun j hj h => by rw [h3, h4 j hj]; exact h, Ξ, h5, by rw [h3]; exact h⟩
  · obtain ⟨S, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases F.foll hΛ Q C hW hi h1 h4 ⟨S, σ, β, s', hQ, hs, b0, b1, hz⟩ with h | h
    · exact .inr ⟨fun j _ hj => by rw [h, h3]; exact hj, Λ, hΛ, by rw [h, h3]; exact F⟩
    · exact .inl ⟨i, hi, h1, h3, h4, by rw [h3]; exact h⟩

/-- `f` rests: nobody else is called. -/
theorem UnderObeys.pending (H : UnderObeys r α c B v l f i t) (Q : UnderTeam w.1.col l f) (hi : i ≠ f) : tgt r α c t f ≠ plc r α c t f := fun hf => by
  obtain ⟨-, -, h3, h4, Λ, k, N, h1, A, -, hG⟩ := H
  obtain ⟨-, -, hO⟩ := A.bd.resolve_left fun h => hi h.1
  exact hO.no Q A.cr.b0 (by rw [h3, h4 f hi.symm]; exact hf) (hG f Q.fl hi.symm)

/-- **From a signal for `f` with nobody at rest on the level, seven robots, two colours**: within `9` epochs and the time of `SevenOddFresh.called` the start is over or all robots rest, or `f` is served, under `v` or a lower level. -/
theorem under_signal_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hl : Leads (plc r α c s) 0 l) (Q : UnderTeam w.1.col l f) (H : UnderAimAt r α c B v l f f s) (hE : r.EpochsBetween (4 + (5 + SevenOddEqual.time w.1.n (δ / α))) s T) :
    (∃ Y, Soon r α c Y s T) ∨ ∃ Λ t, Λ ≤ v ∧ s ≤ t ∧ t ≤ T ∧ RisingServedAt r α c Λ l f t := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hA⟩ := hno
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨e, G⟩ := rising_of hδ hr ho hn h2 hFr hl (hno (v * α))
  obtain ⟨u4, e4, e5⟩ := epochs_add 4 hE
  obtain ⟨u1, e1, e4⟩ := epochs_add 1 (b := 3) e4
  obtain ⟨u2, e2, e4⟩ := epochs_add 1 (b := 2) e4
  obtain ⟨u3, e3, e4⟩ := epochs_add 1 (b := 1) e4
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have rest : ∀ {t j}, s ≤ t → r.Looks t j → tgt r α c t j = plc r α c t j := fun ht h => G.rest ht h
  have nd : ∀ t, s ≤ t → t ≤ u4 → ¬ UnderDone r α c v l f t := fun t t1 t2 ⟨Λ, hΛ, h⟩ => by
    rcases h with h | ⟨h1, h3, h4, h5, h6⟩
    · exact hA Λ t hΛ t1 (t2.trans l5) h
    · obtain ⟨Y, p, p1, p2, h⟩ := SevenOddFresh.called hδ hr ho hn h2 Q.hκ (G.stay t t1).framed (G.fix t t1).hl
        ⟨Λ, f, Q.fl, h1, h3, by rw [Q.hκ]; unfold row; push_cast; linarith, h5, h6⟩ (epochs_earlier t2 (epochs_fewer e5 (by omega)))
      exact hno Y ⟨p, t1.trans p1, p2, h⟩
  -- the state at every time, and who has looked rests, if it is not the one that is called
  let L : ℕ → Fin w.1.n → ℕ → Prop := fun a j t => ∃ p, a ≤ p ∧ p < t ∧ r.Looks p j
  let X : ℕ → Prop := fun t => (∃ g, UnderAimAt r α c B v l f g t ∧ ∀ j, j ≠ l → j ≠ f → j ≠ g → L s j t → tgt r α c t j = plc r α c t j) ∨
    (UnderFreeAt r α c B v l f t ∧ ∀ j, j ≠ l → j ≠ f → L s j t → tgt r α c t j = plc r α c t j)
  have grow : ∀ {a j t}, s ≤ a → (L a j t → tgt r α c t j = plc r α c t j) → L a j (t + 1) → tgt r α c t j = plc r α c t j := fun {a j t} ha h ⟨p, p1, p2, p3⟩ => by
    rcases (Nat.lt_succ_iff.1 p2).lt_or_eq with h' | h'
    · exact h ⟨p, p1, h', p3⟩
    · rw [← h']; exact rest (ha.trans p1) p3
  have step : ∀ t, s ≤ t → t ≤ u4 → X t → X (t + 1) ∧ ((∃ i, UnderObeys r α c B v l f i t ∧ (i = f → ∀ j, j ≠ l → j ≠ f → L s j (t + 1) → tgt r α c t j = plc r α c t j)) ∨
      ∀ j, j ≠ l → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) := fun t h1 h3 hX => by
    rcases hX with ⟨g, h, hR⟩ | ⟨h, hR⟩
    · rcases under_aim_step G Q h1 (h3.trans l5) h with h | ⟨i, h4, h⟩ | ⟨h4, h⟩
      · exact absurd h (nd t h1 h3)
      · refine ⟨.inl ⟨i, h.aim, fun j j1 j2 j3 hj => ?_⟩, .inl ⟨i, h, fun hi j j1 j2 hj => ?_⟩⟩
        · obtain ⟨-, -, a1, a2, -⟩ := h
          rw [a1, a2 j j3]
          exact grow le_rfl (hR j j1 j2 (by rcases h4 with h | h <;> [rw [h]; rw [← h]] <;> assumption)) hj
        · exact grow le_rfl (hR j j1 j2 (by rcases h4 with h | h <;> [rw [h]; rw [← h, hi]] <;> assumption)) hj
      · refine ⟨?_, .inr h4⟩
        rcases h with h | ⟨h, h5⟩
        · exact .inl ⟨g, h, fun j j1 j2 j3 hj => h4 j j1 (grow le_rfl (hR j j1 j2 j3) hj)⟩
        · refine .inr ⟨h, fun j j1 j2 hj => ?_⟩
          by_cases hjg : j = g
          · subst hjg; exact h5 j2
          · exact h4 j j1 (grow le_rfl (hR j j1 j2 hjg) hj)
    · rcases under_free_step G Q h1 (h3.trans l5) h with ⟨i, h⟩ | ⟨h4, h⟩
      · refine ⟨.inl ⟨i, h.aim, fun j j1 j2 j3 hj => ?_⟩, .inl ⟨i, h, fun _ j j1 j2 hj => grow le_rfl (hR j j1 j2) hj⟩⟩
        obtain ⟨-, -, a1, a2, -⟩ := h
        rw [a1, a2 j j3]
        exact grow le_rfl (hR j j1 j2) hj
      · exact ⟨.inr ⟨h, fun j j1 j2 hj => h4 j j1 (grow le_rfl (hR j j1 j2) hj)⟩, .inr h4⟩
  have hX : ∀ t, s ≤ t → t ≤ u4 → X t := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨f, H, fun j _ _ _ ⟨p, p1, p2, _⟩ => absurd p1 (not_le.2 p2)⟩
    | succ t h1 ih => exact fun h3 => (step t h1 (by omega) (ih (by omega))).1
  -- after one epoch `f` is not called any more
  have noF : ∀ t, u1 ≤ t → t < u4 → ∀ i, UnderObeys r α c B v l f i t → (i = f → ∀ j, j ≠ l → j ≠ f → L s j (t + 1) → tgt r α c t j = plc r α c t j) → i ≠ f := fun t t1 t2 i h h' hi => by
    subst hi
    have hq := h' rfl
    obtain ⟨-, -, a1, a2, h⟩ := h
    have ht : s ≤ t + 1 := by omega
    obtain ⟨Λ, a, b, k, hΛ, h⟩ := under_late Q (G.fix (t + 1) ht) h fun j j1 j2 => by
      rw [a1, a2 j j2]
      obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
      exact hq j j1 j2 ⟨p, p1, by omega, p3⟩
    rcases rising_ends hδ hr ho hn h2 (G.stay _ ht).framed (G.fix _ ht).hl h (epochs_earlier t2 (epochs_fewer e5 (by omega))) with ⟨p, p1, p2, h⟩ | ⟨-, p, p1, p2, h, -⟩
    · exact hno _ ⟨p, ht.trans p1, p2, h⟩
    · exact hA Λ p hΛ (ht.trans p1) p2 h
  have hF : ∀ t, u1 ≤ t → t ≤ u4 → L u1 f t → tgt r α c t f = plc r α c t f := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ ⟨p, p1, p2, _⟩ => absurd p1 (not_le.2 p2)
    | succ t h1 ih =>
      intro h3 hl
      have h4 := grow l1 (ih (by omega)) hl
      rcases (step t (by omega) (by omega) (hX t (by omega) (by omega))).2 with ⟨i, h, h'⟩ | h
      · have hi := noF t h1 (by omega) i h h'
        obtain ⟨-, -, a1, a2, -⟩ := h
        rw [a1, a2 f hi.symm]; exact h4
      · exact h f Q.fl h4
  -- after two epochs nobody is called any more
  have hAll : ∀ t, u2 ≤ t → t ≤ u4 → ∀ j, j ≠ l → L u2 j t → tgt r α c t j = plc r α c t j := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ _ _ ⟨p, p1, p2, _⟩ => absurd p1 (not_le.2 p2)
    | succ t h1 ih =>
      intro h3 j j1 hl
      have h4 := grow (by omega) (ih (by omega) j j1) hl
      rcases (step t (by omega) (by omega) (hX t (by omega) (by omega))).2 with ⟨i, h, h'⟩ | h
      · exfalso
        obtain ⟨p, p1, p2, p3⟩ := looks_in e2 f
        exact h.pending Q (noF t (by omega) (by omega) i h h') (hF t (by omega) (by omega) ⟨p, p1, by omega, p3⟩)
      · exact h j j1 h4
  obtain ⟨t, t1, t2, t3⟩ := looks_in e4 l
  have ba : RisingBase w.1.col (plc r α c t) (tgt r α c t) l v := by
    rcases hX t (by omega) (by omega) with ⟨_, ⟨_, _, _, _, A⟩, _⟩ | ⟨⟨_, _, A⟩, _⟩ <;> exact A.ba
  refine (G.goes t (by omega) (by omega) ba).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact rest (by omega) t3
  · obtain ⟨p, p1, p2, p3⟩ := looks_in e3 j
    exact hAll t (by omega) (by omega) j hj ⟨p, p1, by omega, p3⟩

/-- **The time in terms of the budget**: `261` times `epochs`. -/
theorem under_time (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    4 + (5 + SevenOddEqual.time w.1.n (δ / α)) ≤ 261 * epochs δ w.1 := by
  have h1 := SevenOddEqual.time_le hδ hα hn hsp
  have h3 : 1 ≤ epochs δ w.1 := by
    by_contra h
    have h : epochs δ w.1 = 0 := by omega
    unfold epochs at h
    rcases Nat.mul_eq_zero.1 h with h | h
    · omega
    obtain ⟨a1, a2⟩ := Nat.add_eq_zero_iff.1 h
    have b1 := Nat.ceil_eq_zero.1 a1
    have b2 := Nat.ceil_eq_zero.1 a2
    rw [div_le_iff₀ hδ, zero_mul] at b1 b2
    have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
    have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
    rw [hh] at hsp
    nlinarith
  omega

/-- **After an `Entry`, a signal for `f` while nobody has to rest** (seven robots, two colours).  See the docstring of this file for the hypotheses. -/
theorem under_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (st : s ≤ t) (hN : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hL : r.Looks t f) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k) (hx : (plc r α c t f).2 ≤ v)
    (hBv : B ≤ v)
    (hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ B ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j)
    (hv : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ g ≠ f ∧ (plc r α c t g).2 = v)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2) (hb : UnderBand (plc r α c t f).1 k B v)
    (hw : (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5) (hT : r.EpochsBetween (261 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ v ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  have hf := Q.fl
  have hκ := Q.hκ
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have hB' := fun u (u1 : s ≤ u) (u2 : u < t) => hN u u1 u2.le
  have hO' := fun u (u1 : s ≤ u) (u2 : u < t) => hO u u1 u2.le
  have P := SevenOddWait.pre_run hδ hr Q.h7 h2 hκ hE hl hf st hB' fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr Q.h7 h2 hκ hE hl hf u1 (fun u' a1 a2 => hN u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have I := SevenOddCalm.inv_run hδ hr Q.h7 h2 hκ hE hl hf st hB'
  have rf : tgt r α c t f = plc r α c t f := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  have k2' : k ≤ (palette w.1.col).card := by rw [hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 k2' hs
  -- no follower is alone
  have al : ∀ {g}, g ≠ l → ¬ Alone w.1.col l g := fun {g} hg h => by
    obtain ⟨p, p1, -, p2, p3⟩ := Q.many g g hg
    exact h p p1 p2 p3
  have ha := al hf
  have hR : v ≤ (plc r α c s f).2 := by
    rcases hv with h | ⟨g, g1, -, h⟩
    · rw [← h]; exact (I.top f hf).1
    · rw [← h]; exact (I.top g g1).1
  have hxf := hN t st le_rfl
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  -- the leader rests or goes outwards and not up
  obtain ⟨hO1, hO2⟩ : Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    have key : tgt r α c t l = plc r α c t l ∨ (Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2) := by
      rcases hv with h | ⟨g, g1, -, hgv⟩
      · exact (SevenOddSignal.course_run hδ hr Q.h7 h2 hκ hE hl hf ha st hB').signal F hf k1 k2' (by rw [h]; exact hs)
      have esf : (plc r α c s g).2 = (plc r α c s f).2 := by
        show (r.posAt s g 1 - 0) / α = (r.posAt s f 1 - 0) / α
        rw [(SevenOddEnter.entry_shape ho hn hE.framed hE.row hl).1 g f]
      have hG : ∀ u, s ≤ u → u < t → (plc r α c s g).2 ≤ (plc r α c u g).2 + 1 / 10 := fun u u1 u2 => by
        have h1 := SevenOddPended.not_up hδ hr Q.h7 h2 hκ hE hl hf ha g1 (al g1) st hB' hO' u u1 u2.le
        rw [esf]; linarith
      exact (SevenOddPended.road_run hδ hr Q.h7 h2 hκ hE hl hf ha g1 (al g1) st hB' hG).signal F hf k1 k2' (by rw [hgv]; exact hs) (by rw [hgv]; linarith)
    rcases key with h | h
    · rw [h]; exact ⟨Out.self c4, le_rfl⟩
    · exact h
  -- the *Look* of `f`
  have hlow : (tgt r α c (t + 1) f).2 < (plc r α c t f).2 := by linarith
  obtain ⟨h3, h4, hT'⟩ : plc r α c (t + 1) = plc r α c t ∧ (∀ j, j ≠ f → tgt r α c (t + 1) j = tgt r α c t j) ∧ Turn w.1.col (plc r α c t) f (δ / α) (tgt r α c (t + 1) f) := by
    rcases event hδ hr hn h2 (C t st).1 with ⟨h1, -⟩ | ⟨i, -, h3, h4, h5⟩
    · rw [h1, rf] at hlow; exact absurd hlow (lt_irrefl _)
    · by_cases hi : f = i
      · subst hi; exact ⟨h3, h4, h5⟩
      · rw [h4 f hi, rf] at hlow; exact absurd hlow (lt_irrefl _)
  have hWt : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => by
    have := SevenOddWait.wait_high hδ hr Q.h7 h2 hκ hE hl hf st hN hO h
    linarith
  obtain ⟨hz2, hz3⟩ : v - k - 1 / 2 ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 := by
    obtain ⟨S, σ, β, s', -, hQ, hs', b0, b1, hz, -⟩ := hT'
    rcases SevenSpanMid.call_look F.ho F.hn F.hc F.hl c4 hf hWt ⟨S, σ, β, s', hQ, hs', b0, b1, hz⟩ with h | ⟨Ξ, k', a1, a2, a3, hG, -, -, -, z2, z3⟩
    · rw [h] at hlow; exact absurd hlow (lt_irrefl _)
    · obtain ⟨-, rfl⟩ := F.dec hf hf k1 k2' a1 a2 hs a3
      obtain ⟨-, d2, d3, -, -⟩ := F.facts hf a1 a2 a3
      obtain ⟨g, g1, g2, -, -, -⟩ := Q.other l l l
      have hv : Ξ = v := SevenOddHeld.lev ((hot g g1 g2).imp And.left And.right) (hG g g1 g2) d3.le d2.le c2.le fun _ => c3.le
      rw [hv] at z2
      unfold row at z2
      exact ⟨by linarith, z3⟩
  have eo : ∀ j, j ≠ l → j ≠ f → (B ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ v) ∨
      Dn w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) v j := fun j j1 j2 => by
    unfold Dn
    rw [h3, h4 j j2]
    exact (hot j j1 j2).imp (fun ⟨a1, a2, a3⟩ => ⟨a2, by rw [a1]; exact a3, a1.le⟩) id
  have kr : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have hbv := hb.1
  have hlo : ∀ j, j ≠ l → v - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ v := fun j j1 => by
    by_cases h : j = f
    · rw [h, h3]; exact ⟨by linarith, hz3, hx⟩
    · rcases eo j j1 h with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
      · exact ⟨by linarith, a2, a3⟩
      · rw [row_eq] at a2
        rw [a1, a2]
        refine ⟨?_, le_rfl, ?_⟩ <;> rcases under_rr Q j with h | h <;> rw [h] <;> linarith
  have ba : RisingBase w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v := by
    have hyl := h4 l hf.symm
    have hdeep := P.deep.2
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => .inl (hlo j hj).2.1, ?_, ?_, by rw [h3, hyl]; exact hO1.side.le, fun h => ?_, fun _ => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      rw [hK]; constructor <;> linarith
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      constructor <;> linarith
    · rw [h3, hK]; constructor <;> linarith
    · rw [hyl, hK]; constructor <;> linarith
    · rw [h3] at h; linarith
    · rw [h3, hyl]
      rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
      · linarith
      · rcases p1.lt_or_eq with h | h
        · exact .inl h
        · linarith [p3 h]
      · exact .inr (.inl ⟨p1, j, hj, p2⟩)
      · linarith
      · linarith
  have st' : s ≤ t + 1 := by omega
  have hdn : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) v j) → v - 1 / 3 ≤ (tgt r α c (t + 1) l).2 := fun ⟨j, j1, j2, h⟩ => by
    unfold Dn at h
    rw [h3, h4 j j2] at h
    rw [h4 l hf.symm]
    exact c3.le.trans (hd ⟨j, j1, j2, h⟩)
  obtain ⟨N, A⟩ := under_state Q (C (t + 1) st').2 ba k1 k2 (by rw [h3]; exact hs) (by rw [h3, h4 l hf.symm]; exact hO1) (by rw [h3]; exact ⟨hz2, hz3, hx⟩) hw (by rw [h3]; exact hb) eo hdn hBv
  exact under_signal_ends hδ hr h2 (C (t + 1) st').1.framed (C (t + 1) st').2.hl Q ⟨v, k, N, le_rfl, A⟩ (epochs_fewer hT (under_time hδ hE.framed.1 hn hE.size))

end runs

/-! ## The run of `rising_none_rests` -/

section run

open SevenSpanMid (nat_near)
open SevenOddEnter (Entry Soon)
open SevenOddCalm (Alone)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (toward_down goes_down move_full)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go plane World Run vis Fr look_ext chain_ext dest_grid fair_run)
open SevenOddEntry (odd7 seven hue twice two_hues card_hue rk_hue seat st hts st_l st_f st_cells st_leads upd_st upd_lead C D Z W numbers sig_two seat_two hts_g near_two rk_low
  all level level_f level_hts passing first first_inj first_no_frame olds_all Runs opened_ex)

/-- All followers are on the row `0`, two of them have pending targets, and the target of the leader is nearer than `2/5` to the middle column. -/
def UnderFlat (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  ∃ L M k, p = (st L (hts 0 0 0), st M k) ∧ |L.1| ≤ 1 / 2 ∧ |M.1| < 2 / 5 ∧ k 0 ≠ 0 ∧ k 1 ≠ 0

variable {δ : ℝ}

/-- The team of this run: apart from robot `2` every colour has two followers. -/
theorem under_hue : UnderTeam hue 3 2 := ⟨rfl, card_hue, by decide, by decide⟩

/-- **The run of `SevenOddRising.rising_none_rests` meets the hypotheses of `under_signal`, and ends.**  Robot `2` *Looks* at `t` at the signal for the wrong rank `2` under `0` and gets its whole target; the leader rests and every other follower
is on `0` with a pending target in the band from `W` to `0`.  Within `261` times `epochs` from there the start is over or all robots rest, or robot `2` is served under `0` or a lower level; and so many epochs do pass. -/
theorem under_none_rests (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧ Entry r 1 0 s ∧ Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0) ∧ r.Looks t (2 : Fin 7) ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 0 (plc r 1 0 t (2 : Fin 7)).1 2 ∧ tgt r 1 0 t (3 : Fin 7) = plc r 1 0 t (3 : Fin 7) ∧
      (∀ j : Fin 7, j ≠ 3 → j ≠ 2 → tgt r 1 0 t j ≠ plc r 1 0 t j) ∧ (tgt r 1 0 (t + 1) (2 : Fin 7)).2 = row 0 2 ∧
      (∃ T, r.EpochsBetween (261 * epochs δ (World seven twice first_inj).1) (t + 1) T) ∧
      ∀ T, r.EpochsBetween (261 * epochs δ (World seven twice first_inj).1) (t + 1) T →
        (∃ Y, Soon r 1 0 Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ 0 ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r 1 0 Λ (3 : Fin 7) (2 : Fin 7) t' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  have q0 := h0.le
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r2 : row 0 2 = 0 - 5 / 2 := by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  rw [level_hts, olds_all] at m₁
  have flat : ∀ {L M : ℝ × ℝ} {a : ℝ}, |L.1| = C 2 → |M.1| = C 2 → UnderFlat (st L (hts 0 0 0), st M (hts a Z W)) := fun {L M a} hL hM =>
    ⟨L, M, _, rfl, by rw [hL]; linarith, by rw [hM]; linarith, by show W ≠ 0; linarith, by show W ≠ 0; linarith⟩
  -- the leader goes down to the wrong signal point of robot 2
  have ch : Relation.ReflTransGen (Go hue δ UnderFlat) (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W)) (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by
    obtain ⟨Q, hQ⟩ := sight_ex (st (-C 2, 0) (hts 0 0 0)) hue 3 (st (-C 2, 0) (hts 0 0 0) 3).2
    have hs := goes_down (σ := 1) (f := 0) (g := 1) odd7 seven (st_cells (by rw [a2]; linarith)) (st_leads (by rw [a2]; linarith)) (by rw [st_l, a2]; linarith)
      (by rw [st_l]; show -C 2 ≠ 0; linarith) (by decide) (by decide) (by decide) (fun j hj => by rw [st_f hj, st_l]; exact zero j hj) hQ
    refine (Relation.ReflTransGen.single ⟨look_act (z := (-C 2, 0 - D 2)) rfl hQ hs upd_lead.symm ?_, flat a2 c2⟩).tail ⟨?_, flat c2 c2⟩
    · have := move_full (col := hue) (q := δ) (st (-C 2, 0) (hts 0 0 0)) (st (-C 2, 0 - D 2) (hts 0 Z W)) 3 (t := (-C 2, 0 - D 2)) rfl
      rwa [upd_lead] at this
    · have := toward_down (q := δ) (p := (-C 2, (0 : ℝ))) (D := 0 - 2 * ((palette hue).card : ℝ) - 2) (w := 0 - D 2) (by rw [card_hue]; norm_num)
        (by rw [card_hue]; push_cast; linarith) (by linarith) q0 (by linarith)
      rwa [show ((-C 2, (0 : ℝ)).1, (-C 2, (0 : ℝ)).2 + (0 - D 2)) = (-C 2, 0 - D 2) from Prod.ext rfl (by simp)] at this
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_hues h0 ch (flat a2 a2) g₁ iN F₁ m₁
  -- the *Look* of robot 2
  have hc := st_cells (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have hl := st_leads (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have e2 : st (-C 2, 0 - D 2) (hts 0 0 0) 2 = (seat 2, 0) := st_f (by decide)
  obtain ⟨Q, hQ⟩ := sight_ex (st (-C 2, 0 - D 2) (hts 0 0 0)) hue 2 (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2
  have hg := obeys_any (σ := 1) (Ξ := 0) (k := 2) odd7 seven hc hl (f := 2) (by decide) ⟨by norm_num, by rw [card_hue]⟩
    (by rw [st_l, e2]; exact (sig_two 0 2).symm) (by rw [e2, r2]; exact ⟨by norm_num, le_rfl⟩)
    (fun j hj hj2 => by
      rw [st_f hj, e2]
      exact .inr ⟨zero j hj, by show ¬ |seat j| < |seat 2|; rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
    ⟨4, by decide, by decide, by rw [rk_low (.inr (.inl rfl))]; norm_num⟩ hQ
  have go := (dest_grid odd7 seven two_hues twice hc hQ hg).trans (congrArg (pt _) (sub_add_cancel (row 0 2) (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2))
  have u2 : Function.update (st (-C 2, 0 - D 2) (hts 0 Z W)) 2 (seat 2, row 0 2) = st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W) := by
    rw [r2]
    refine upd_st (by decide) rfl fun j h2 h3 => ?_
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  obtain ⟨r₃, N₆, g₃, E₃, m₃, t, t1, t2, tL, tv, -, tb, ta⟩ := look_ext (O := UnderFlat) odd7 g₂ m₂ (i := 2) (show st (-C 2, 0 - D 2) (hts 0 Z W) 2 = st (-C 2, 0 - D 2) (hts 0 0 0) 2 from rfl)
    (d := (seat 2, row 0 2)) (z := (seat 2, row 0 2)) go (β := 1) zero_le_one le_rfl (by show _ = partWay (seat 2, 0) _ 1; unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) u2 d2 (flat c2 c2)
  have j2 := E₂.le
  have j3 := E₃.le
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₃ N₆
  have s2 : ∀ u ≤ N₅, r.state u = r₂.state u := fun u h => (sr u (h.trans j3)).trans (E₃.old u h)
  have s1 : ∀ u ≤ N₄, r.state u = r₁.state u := fun u h => (s2 u (h.trans j2)).trans (E₂.old u h)
  have O := O₁.congr s1
  obtain ⟨s, sN, hE, hρ, hl0, -⟩ := O.entry h0 hr
  have Vt : vis (r.state t) = (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by rw [sr t t2.le]; exact tv
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven twice first_inj) hr odd7 seven two_hues hE hl0
  have p25 : |(-(2 / 5) : ℝ)| = 2 / 5 := passing
  -- no state before `t` is over
  have opened : ∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun u u1 u2 => by
    have fromFlat : UnderFlat (vis (r.state u)) → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := by
      rintro ⟨L, M, k, e', -, hM, k0, k1⟩
      have ex : plc r 1 0 u = st L (hts 0 0 0) := congrArg Prod.fst e'
      have ey : tgt r 1 0 u = st M k := congrArg Prod.snd e'
      have hx : ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun j hj => by rw [ex, st_f hj]; exact zero j hj
      have pd : ∀ j : Fin 7, j ≠ 3 → k j ≠ 0 → tgt r 1 0 u j ≠ plc r 1 0 u j := fun j hj hk h => by
        rw [ex, ey, st_f hj, st_f hj, zero j hj] at h; exact hk (congrArg Prod.snd h)
      exact ⟨rising_flat_open (l := (3 : Fin 7)) (Fx u u1).2 hx (by rw [ey]; exact hM) (.inr ⟨(0 : Fin 7), (1 : Fin 7), by decide, ⟨by decide, pd 0 (by decide) k0⟩, by decide, pd 1 (by decide) k1⟩), hx⟩
    have fromLevel : (vis (r.state u)).1 = level (-(2 / 5)) → (vis (r.state u)).2 3 = (-C 2, 0) → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun ex ey => by
      have ex : plc r 1 0 u = level (-(2 / 5)) := ex
      have ey : tgt r 1 0 u (3 : Fin 7) = (-C 2, 0) := ey
      have hx : ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun j hj => by rw [ex, level_f _ hj]
      exact ⟨rising_flat_open (l := (3 : Fin 7)) (Fx u u1).2 hx (by rw [ey, a2]; linarith) (.inl ⟨by rw [ex]; show 1 / 3 ≤ |(-(2 / 5) : ℝ)|; rw [p25]; norm_num, by rw [ex]; rfl⟩), hx⟩
    rcases le_total u N₂ with h | h
    · rcases O.one u h with h' | h'
      · exact absurd (p2_frame δ h0 _ r hr seven two_hues 1 0 _ hE.framed u u1).isFrame fun hF => by
          have e' : r.posAt u = plane first := (SevenOddLoose.plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane h')
          rw [e'] at hF; exact first_no_frame hF
      · exact fromLevel (by rw [h']) (by rw [h']; rfl)
    rcases le_total u N₃ with h' | h'
    · exact fromLevel (O.two u h h').1 (O.two u h h').2
    rcases le_total u N₄ with h2 | h2
    · rcases O.three u h' h2 with h3 | h3
      · exact fromLevel (by rw [h3]) (by rw [h3, olds_all]; rfl)
      · refine fromFlat ?_
        rw [h3, level_hts, olds_all]; exact flat a2 a2
    rcases le_total u N₅ with h3 | h3
    · refine fromFlat ?_
      rw [s2 u h3]; exact E₂.ok u h2 h3
    · refine fromFlat ?_
      rw [sr u (u2.trans t2.le)]; exact E₃.ok u h3 (u2.trans t2.le)
  have hx2 : plc r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 0 (plc r 1 0 t (2 : Fin 7)).1 2 := by
    show (vis (r.state t)).1 3 = sig 7 _ 0 0 ((vis (r.state t)).1 2).1 2
    rw [Vt]; exact (sig_two 0 2).symm
  have hr2 : tgt r 1 0 t (3 : Fin 7) = plc r 1 0 t (3 : Fin 7) := by
    show (vis (r.state t)).2 3 = (vis (r.state t)).1 3
    rw [Vt]; rfl
  have hc2 : (plc r 1 0 t (2 : Fin 7)).1 = -1 := by
    show ((vis (r.state t)).1 2).1 = -1
    rw [Vt]; exact seat_two
  have hy2 : (tgt r 1 0 (t + 1) (2 : Fin 7)).2 = row 0 2 := by
    show ((vis (r.state (t + 1))).2 2).2 = _
    rw [sr (t + 1) t2, ta (t + 1) (Nat.lt_succ_self t) t2, r2]; rfl
  have hoth : ∀ j : Fin 7, j ≠ 3 → j ≠ 2 → (plc r 1 0 t j).2 = 0 ∧ W ≤ (tgt r 1 0 t j).2 ∧ (tgt r 1 0 t j).2 < 0 := fun j j3 j2 => by
    show ((vis (r.state t)).1 j).2 = 0 ∧ W ≤ ((vis (r.state t)).2 j).2 ∧ ((vis (r.state t)).2 j).2 < 0
    rw [Vt]
    simp only
    rw [st_f j3, st_f j3]
    refine ⟨zero j j3, ?_, neg (by linarith) j j3 j2⟩
    by_cases h4 : j = 4
    · subst h4; show W ≤ Z; linarith
    · rw [hts_g j j2 j3 h4]
  have hL : r.Looks t (2 : Fin 7) := ⟨(ev t t2).trans tL.1, by rw [sr t t2.le]; exact tL.2⟩
  have st' : s ≤ t := by omega
  refine ⟨r, hr, s, t, st', hE, hl0, opened, hL, hx2, hr2, fun j j3 j2 h => ?_, hy2, epochs_exist hr.2.1 _ _, fun T hT => ?_⟩
  · obtain ⟨a1, -, a3⟩ := hoth j j3 j2
    rw [h, a1] at a3; exact lt_irrefl _ a3
  refine under_signal (w := World seven twice first_inj) (l := (3 : Fin 7)) (f := (2 : Fin 7)) (k := 2) (B := W) (v := 0) h0 hr two_hues hE hl0 under_hue st' (fun u u1 u2 => ?_)
    (fun u u1 u2 => (opened u u1 u2).1) hL (by norm_num) le_rfl hx2 ((opened t st' le_rfl).2 2 (by decide)).le (by linarith) (fun j j3 j2 => .inl ?_) (.inl ((opened t st' le_rfl).2 2 (by decide)))
    (fun ⟨j, j3, j2, hd⟩ => ?_) ⟨by linarith, fun N j hN j1 hj => ?_⟩ ?_ hT
  · rw [(opened s le_rfl st').2 2 (by decide), (opened u u1 u2).2 2 (by decide)]; norm_num
  · obtain ⟨a1, a2, a3⟩ := hoth j j3 j2
    exact ⟨a1, a2, a3.le⟩
  · rw [hr2]
  · rw [hc2] at hN
    have hN : N = 2 := by exact_mod_cast (by rw [hN]; norm_num : (N : ℝ) = (2 : ℕ))
    subst hN
    obtain rfl : j = 1 := by omega
    have e : (Real.sin ((2 : ℕ) * tau) - Real.sin ((1 : ℕ) * tau)) / 3 = D 2 - D 1 := by unfold D SevenOddEntry.tau tau; ring
    rw [e, hW, show Z = D 1 - D 2 from rfl]; linarith
  · rw [hy2, r2]; norm_num

end run

end SevenOddUnder

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
