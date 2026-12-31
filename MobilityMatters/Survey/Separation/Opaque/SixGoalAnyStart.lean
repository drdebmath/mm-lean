module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, ways into the disc from more starts

Hub task #7644 (continues #7642), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the
step from the circle into the disc, here called a dive, is our version of stage 5).

**PARTIAL.  For every choice and all colours, so also for ends of one colour and a second colour in the team: from EVERY start with nobody strictly inside the disc and at least one of the four robots outside it, each robot comes in at most
once while the ends rest; nobody who is in the disc leaves it; one robot stays outside in all rounds; and each robot moves at most 32 times outside.**  These are the bounds of `sixGoalComeBack_threeIns` and `_outAll` without
`SixGoalComeBackPlain`, with better constants, for these starts.  **From ANY start they stay OPEN**: starts with somebody strictly inside, and starts with all four on the circle, are not covered.  No run without a bound was found either.
`FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, and every robot has its view as it is or turned over (`s i = ±1`).  "The circle" is the circle over the ends, "the disc" its closed disc.
"Between the ends": every robot but the ends.  "Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside the disc.  "Rational" is `FiveSingleBlindRat`: the angle of the place on the circle is a rational multiple of `π`.
"Dive": on the circle in a round and loose after it.  "Window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `u` (the ends are level, all others strictly lower and between their columns),
and the ends rest from `u` to `T`.  "Shape" (`SixGoalSecondShape`): the places of the four before a move of the outside robot `z`; the columns are in the order `k`, `z`, `h`, `g`, and `g`, `k` are level and are the ends of the view of `z`.

## The kinds of start

Of the four robots between the ends let `O` be outside the disc, `C` on the circle and `L` loose, `O + C + L = 4`.

| start | ways in while the ends rest, for all colours | source |
|---|---|---|
| `L = 0`, `O = 1` | none, and at most one dive | PROVED in `SixGoalAfterDive` |
| `L = 0`, `O ≥ 1` (so also `O = 2`, `3`, `4`) | at most one for each robot | PROVED here, `sixGoalAnyStart_oneIn` |
| `L ≥ 1`, the state `SixGoalAnyStartLow` | at most one for each robot | PROVED here, `sixGoalAnyStart_stateIns` |
| `L ≥ 1`, the state `SixGoalAnyStartTwoIn` (Two) | at most one for each robot | PROVED here, `sixGoalAnyStart_twoDive`, `sixGoalAnyStart_stateIns` |
| `L ≥ 1`, a phase of `SixGoalAfterDive` (`SixGoalComeBackOne` or `SixGoalAfterDiveState`) | at most one dive | PROVED in `SixGoalAfterDive`: `sixGoalAfterDive_step`, `sixGoalAfterDive_run` |
| `L ≥ 1`, the states `SixGoalComeBackSettled` and `SixGoalComeBackRow` | bounded, while somebody is loose | PROVED in `SixGoalComeBack`: `sixGoalComeBack_once`, `sixGoalComeBack_twoInsRow`, `sixGoalComeBack_allOutRow`; moves outside: `sixGoalComeBack_outByIns` |
| `L = 0`, every round empty | at most one way in and at most 32 moves outside | PROVED in `SixGoalComeBack`: `sixGoalComeBack_noneOnly` |
| `L ≥ 1`, any other places | OPEN; with `SixGoalComeBackPlain` at most three | `SixGoalComeBack` |
| `L = 0`, `O = 0` (all four on the circle) | OPEN; with `SixGoalComeBackPlain` at most three | `SixGoalComeBack` |

## Status

| source | Lean name | status |
|---|---|---|
| **at most one way in for each robot** | `sixGoalAnyStart_oneIn` | PROVED, hypotheses: Window; in the round `u` nobody is loose and somebody between the ends is outside; `j` is between the ends |
| **at most 32 moves of one robot outside** | `sixGoalAnyStart_outMoves` | PROVED, hypotheses: those of `_oneIn`, `u ≤ T` |
| **one robot is outside in all rounds, and nobody leaves the disc** | `sixGoalAnyStart_places` | PROVED, hypotheses: Window; in the round `u` nobody is loose and somebody between the ends is outside; `u ≤ T` |
| the same from every state of the run (`SixGoalAnyStartEmpty`, `SixGoalAnyStartLow`, Two, or a phase of `SixGoalAfterDive`) | `sixGoalAnyStart_run`, `sixGoalAnyStart_stays`, `sixGoalAnyStart_oneOut`, `sixGoalAnyStart_stateIns` | PROVED, hypotheses: Window, `SixGoalAnyStartState` in the round `u`; the ranges of `t` and `j` are in the statements |
| ways in from any start, for ends of one colour and a second colour | no name | OPEN |
| one round of the run | `sixGoalAnyStart_next`, `sixGoalAnyStart_emptyNext`, `SixGoalAnyStartState.someOut` | PROVED, hypotheses: `Chooser χ`, four robots between the ends, the state, `Pair (-1)` after the round, the ends rest in it; `_next`: `Run`; `_emptyNext`: Round, Empty, not exactly one robot outside; `.someOut`: the state only |
| **a way in leads to Low** | `sixGoalAnyStart_wayIn` | PROVED, hypotheses: Shape for the step of `z`, `Chooser χ`, Round, `Pair` after the round, the ends rest, `z` is in the disc after it, `k` and `g` are not loose, and if `h` is loose: it has no reason to sink, is not level with `g`, and is deep |
| Low: nobody leaves the disc, nobody dives, the moves, and Low stays | `SixGoalAnyStartLow.swap`, `.noExit`, `.circ`, `.kMove`, `.shape`, `.zMove`, `.nextIn`, `.lzNext`, `.next` | PROVED, hypotheses: Low; but for `.swap` also `Chooser χ`, Round; `.circ`, `.kMove`, `.zMove`, `.lzNext`, `.next`: somebody is loose; `.nextIn`, `.lzNext`, `.next`: the ends rest; `.nextIn`, `.next`: `Pair` after the round; `.nextIn`: `z` comes in; `.lzNext`: it does not; `.shape`: `z` is outside the disc and moves; `.noExit`: `j` is in the disc |
| the step of a way in: lower than `g` and `k`, on no rational place of the circle, a slide or a dive over `k`, `g` | `sixGoalAnyStart_wayStep` | PROVED, hypotheses: Shape for the step of `z`, `Chooser χ`, Round, `z` moves and is in the disc after it |
| the newcomer is deep; `g` and `k` are not both on the circle | `sixGoalAnyStart_newDeep`, `sixGoalAnyStart_notBoth` | PROVED, hypotheses: Shape, `z` on the circle over `k` and `g`, the kind of its step, it ends lower than `g`; `_newDeep`: distinct positions, `k` is not loose, two colours in the model, a robot of the middle of the circle; `_notBoth`: `z` sees only `g`, `h`, `k` and ends in the disc |
| who sees somebody deep or outside does not dive | `sixGoalAnyStart_stay`, `sixGoalAnyStart_seesOut`, `sixGoalAnyStart_far`, `sixGoalAnyStart_blindDive` | PROVED, hypotheses: `Pair`, and but for `_far` also `Chooser χ`, Round; the places and who is seen are in the statements; `_stay`: the quiet-step alternative `qu` (`j` rests, or sees both ends and takes a quiet move) |
| **a dive with two robots outside** leads to Two | `sixGoalAnyStart_twoDive`, `sixGoalAnyStart_behind`, `sixGoalAnyStart_seesDisc` | PROVED, hypotheses: `Pair`, distinct positions, nobody is loose; `_behind`: `d` sees nobody outside; `_twoDive`: `Chooser χ`, Round, four robots between the ends, `Pair (-1)` after the round, the ends rest, `d` is on the circle before the round and off it after, `z` and `z'` are outside |
| Two: the diver is the highest and the only one loose; `z` and `z'` rest; the state stays or nobody is loose | `SixGoalAnyStartTwoIn.swap`, `.high`, `.out`, `.onY`, `.only`, `.seesEnd`, `.seesOne`, `.restZ`, `.noReason`, `.moveD`, `.moveY`, `.noExit`, `.next` | PROVED, hypotheses: `SixGoalAnyStartTwoBase` (not for `.swap`, `.onY`), `SixGoalAnyStartTwoIn`; where a round is made `Chooser χ`, Round; `.restZ`, `.next`: four robots between the ends |
| Two: the fourth robot hides no outside robot from an end after a short step | `SixGoalAnyStartTwoBase.unblocked`, `.kept`, `.swap`, `.pos`, `.colDY`, `.colZY` | PROVED, hypotheses: `SixGoalAnyStartTwoBase`, the place is on the circle and near the old one |
| the step from a circle, in the frame and in the plane | `sixGoalAnyStart_frame`, `sixGoalAnyStart_diveAt`, `sixGoalAnyStart_rise`, `sixGoalAnyStart_near`, `sixGoalAnyStart_place`, `sixGoalAnyStart_big`, `sixGoalAnyStart_view`, `sixGoalAnyStart_irr`, `SixGoalAnyStartStep.swap` | PROVED, hypotheses in the statements |
| estimates, coordinates, order on a line | `sixGoalAnyStart_level`, `_under`, `_flat`, `_landsOut`, `_leftDown`, `_leftUp`, `_unblockedRight`, `_unblockedLeft`, `_unblocked`, `_rad`, `_mid`, `_midAbs`, `_midSq`, `_line`, `_oneBetween`, `_betweenSymm` | PROVED, hypotheses in the statements |

## The mirrored case

The bounds are stated for `Pair (-1)`, the end `a` on the left.  This is no loss: a `Pair 1` with the ends `a`, `b` is a `Pair (-1)` with the ends `b`, `a` (`Pair.swap`), and the disc is the same.  The states Low and the way in are proved
for both directions, because an outside robot can have its shape from either side.  `SixGoalAfterDive` is used only for `Pair (-1)`, after this exchange if need be.

## The argument

Let `m` be the number of colours of the model, `R` the radius of the disc and `w = 4 / (5 m)`; depth is measured from the line of the ends, in radii.  A dive needs `m ≥ 2`, and `1 - 1/m = 1 - 5w/4`.  Who dives is on a rational place nearer
than `w` to the middle column, and everybody it sees off the circle is at most `1 - 1/m` from the centre (`sixGoalAnyStart_big`).  So who sees an outside robot does not dive.

*A way in.*  All others see the outside robot `z` when it moves, so nobody dives in this round, and at most one robot comes in.  Before it `z` is on the circle over `k` and `g` (`sixGoalComeBack_shape`).  If `k` and `g` were both on the big
circle, `z` would end outside the disc (`sixGoalAnyStart_landsOut`; for a dive of `z` this uses that its view has at most two colours, so that it ends at half the small radius or more).  So `k` or `g` is outside; it sees the end of its side and
rests from then on.  The newcomer is lower than `k` and `g`, and on no rational place of the circle.  It is deeper than `1 - 1/m` if somebody of the middle of the circle rests: this is clear for `k` and `g`; for `h`, a slide of `z` stays below
`h` (`_under`), and a dive of `z` is possible only if `k` and `g` are deeper than `1 - w` (`_level`).

*Low.*  So in Low nobody dives: each robot of the circle sees somebody loose, who is too deep.  The two outer robots are not loose, the inner ones have no reason to sink, so nobody leaves the disc, and Low stays also when the second inner robot
comes in.

*A dive without a way in.*  The diver `d` sees nobody outside, so behind each outside robot is a robot of the circle in its sight.  With three robots outside there is none, so nobody dives.  With one outside this is `SixGoalAfterDive`.  With two,
`z` and `z'`, the fourth robot `y` hides both, all four are on one line, and `z`, `z'` are deeper than `1 - 5w/4`, while `d` ends at most so deep.  So `d` is the highest until it is back on the circle, `z` and `z'` rest, and `d` has no reason to sink.
The robot `y` sees `z` or `z'`, so it does not dive, and after one step it is on an irrational place and hides neither from an end (`sixGoalAnyStart_unblocked`), so it rests.  When `d` is back, nobody is loose and `z` is outside: the start again.

## What is not covered

* Starts with somebody loose, except those in the states Low and Two, a phase of `SixGoalAfterDive`, and what `SixGoalComeBack` has for Settled and Row.  In particular, starts with exactly one robot outside and somebody strictly inside, outside the states named above, are open.  By hand, not in Lean: with a loose robot in sight of `k`, less deep than `1 - 1/m`, a dive of
  `k` can bring it on the line through the end and `z`, so Row is not kept there.  This is no run without a bound.
* Starts with all four robots on the circle, where the first dive can be one of several in the same round.
* So: the bounds from ANY start, for ends of one colour and a second colour; and an admitted fair run without a bound.
* A round in which the ends move, and so any bound over a whole run; `FiveCircleFlagGoal χ 6 K` for every `K`; Departure and Goal3 are not concluded.
* A bound on the number of dives with two robots outside, on the time a robot stays loose, and on the moves inside the disc.
* That the bounds are reached; other numbers of robots between the ends than four; fairness is not used.

Nothing here rests on a computation, and no search was made; all rows marked PROVED are proofs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
open MobilityMatters.Survey.Separation.Opaque.SixGoalDives
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive

noncomputable section

open Classical

/-! ## The way in and the middle column: estimates -/

section Estimates

/-- **The level of a way in.**  `F` is the column of an end, `K`, `Z`, `G` those of `k`, `z`, `g`, and `D`, `Y` the depths of `k` and `z`; `R` is the radius of the disc.  If `k` is not strictly inside, `z` is on the line through the end
and `k` and on the circle over `k` and `g`, nearer than `w` radii of this circle to its middle, then `k` is deeper than `1 - w` radii. -/
theorem sixGoalAnyStart_level {F K Z G D Y R w : ℝ} (hR : 0 < R) (w0 : 0 < w) (w1 : w ≤ 2 / 5) (c0 : F < K) (c1 : K < Z) (c2 : Z < G) (D0 : 0 < D) (out : 2 * R * (K - F) ≤ (K - F) ^ 2 + D ^ 2)
    (ln : (K - F) * Y = D * (Z - F)) (ci : (Z - (K + G) / 2) ^ 2 + (Y - D) ^ 2 = ((G - K) / 2) ^ 2) (hw : |Z - (K + G) / 2| < w * ((G - K) / 2)) : (1 - w) * R < D := by
  obtain ⟨A, hA⟩ : ∃ A, A = K - F := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Z - K := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (G - K) / 2 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; linarith
  have u0 : 0 < u := by rw [hu]; linarith
  have r0 : 0 < r := by rw [hr]; linarith
  have e1 : A * (Y - D) = D * u := by rw [hA, hu]; linear_combination ln
  have e2 : (u - r) ^ 2 + (Y - D) ^ 2 = r ^ 2 := by rw [hu, hr]; linear_combination ci
  rw [← hA] at out
  rw [← hr, show Z - (K + G) / 2 = u - r by rw [hu, hr]; ring, abs_lt] at hw
  have e3 : u * (A ^ 2 + D ^ 2) = 2 * r * A ^ 2 := by
    have : u * (u * (A ^ 2 + D ^ 2)) = u * (2 * r * A ^ 2) := by linear_combination A ^ 2 * e2 - (A * (Y - D) + D * u) * e1
    exact mul_left_cancel₀ u0.ne' this
  obtain ⟨N, hN⟩ : ∃ N, N = A ^ 2 + D ^ 2 := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  rw [← hN] at e3 out
  have f1 : (1 - w) * N < 2 * A ^ 2 := by
    have : r * ((1 - w) * N) < r * (2 * A ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left this r0.le
  have f2 : 2 * A ^ 2 < (1 + w) * N := by
    have : r * (2 * A ^ 2) < r * ((1 + w) * N) := by nlinarith
    exact lt_of_mul_lt_mul_left this r0.le
  have f3 : (2 * R * A) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) out 2
  have f4 : 2 * (1 - w) * R ^ 2 < N := by
    have h1 : 2 * R ^ 2 * ((1 - w) * N) < 2 * R ^ 2 * (2 * A ^ 2) := mul_lt_mul_of_pos_left f1 (by positivity)
    have : N * (2 * (1 - w) * R ^ 2) < N * N := by nlinarith
    exact lt_of_mul_lt_mul_left this N0.le
  have f5 : ((1 - w) * R) ^ 2 < D ^ 2 := by
    have h1 : (1 - w) * N < 2 * D ^ 2 := by nlinarith
    have h2 : (1 - w) * (2 * (1 - w) * R ^ 2) < (1 - w) * N := mul_lt_mul_of_pos_left f4 (by linarith)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 D0.le f5

/-- **A slide does not pass the hider.**  `H`, `B` are the column (from the middle) and depth of `h` on the circle of radius `R`, nearer than `w` radii to the middle; `E = ± R` is an end; `z` at `Z`, `Y` is on the line through the end and `h`, beyond `h`.
If `z` rises to `X` by less than a quarter of its distance to `h`, it is still deeper than `h`. -/
theorem sixGoalAnyStart_under {E H B Z Y X R w : ℝ} (hR : 0 < R) (w1 : w ≤ 2 / 5) (hE : E ^ 2 = R ^ 2) (c : H ^ 2 + B ^ 2 = R ^ 2) (B0 : 0 < B) (hH : |H| < w * R) (bt : (E - H) * (H - Z) > 0)
    (ln : (E - H) * Y = B * (E - Z)) (q : 16 * (X - Y) ^ 2 < (Z - H) ^ 2 + (Y - B) ^ 2) : B < X := by
  by_contra hX
  have hX := not_lt.1 hX
  have a1 := abs_lt.1 hH
  have H2 : H ^ 2 < (2 / 5 * R) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (hH.trans_le (mul_le_mul_of_nonneg_right w1 hR.le)) (abs_nonneg _) two_ne_zero
  have e1 : (E - H) * (Y - B) = B * (H - Z) := by linear_combination ln
  have ne : (E - H) ≠ 0 := fun h => by rw [h] at bt; linarith
  have p2 : 0 < (E - H) ^ 2 := by positivity
  have pos : 0 < Y - B := by
    have : 0 < (E - H) ^ 2 * (Y - B) := by
      have : (E - H) ^ 2 * (Y - B) = B * ((E - H) * (H - Z)) := by linear_combination (E - H) * e1
      rw [this]; exact mul_pos B0 bt
    exact (mul_pos_iff_of_pos_left p2).1 this
  have q2 : 15 * (Y - B) ^ 2 < (Z - H) ^ 2 := by nlinarith
  have q3 : 15 * B ^ 2 * (H - Z) ^ 2 < (E - H) ^ 2 * (H - Z) ^ 2 := by
    have h1 : (E - H) ^ 2 * (Y - B) ^ 2 = B ^ 2 * (H - Z) ^ 2 := by linear_combination ((E - H) * (Y - B) + B * (H - Z)) * e1
    have h2 := mul_lt_mul_of_pos_left q2 p2
    nlinarith
  have q4 : 15 * B ^ 2 < (E - H) ^ 2 := lt_of_mul_lt_mul_right q3 (sq_nonneg _)
  nlinarith [sq_nonneg (E + H)]

/-- A place of the circle nearer than `w` radii to the middle is deeper than `1 - 5 w / 4` radii. -/
theorem sixGoalAnyStart_flat {H B R w : ℝ} (w0 : 0 < w) (w1 : w ≤ 2 / 5) (c : H ^ 2 + B ^ 2 = R ^ 2) (B0 : 0 < B) (hH : |H| < w * R) : (1 - 5 / 4 * w) * R < B := by
  have H2 : H ^ 2 < (w * R) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hH (abs_nonneg _) two_ne_zero
  refine lt_of_pow_lt_pow_left₀ 2 B0.le ?_
  have : ((1 - 5 / 4 * w) * R) ^ 2 ≤ (1 - w ^ 2) * R ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

end Estimates

/-! ## A step that starts on a circle, with somebody in sight off it -/

section Frame

variable {n m : ℕ} {χ : Choice} {col : Fin n → Fin m} {i : Fin n} {a b z : P} {S : Finset P}

/-- **A shift along the circle rises by less than a quarter of the distance to the nearest robot in sight**, for every choice. -/
theorem sixGoalAnyStart_rise (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    slide5By χ a b z S 1 < z 1 + near z S / 4 := by
  have hR := radius_pos' hab
  obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
  have e' : slide5By χ a b z S = lower a b (z 0 + away a b z * w.1 * slideStep a b z S) := e
  have h4 := slideStep_pos hab ha hz (RevisedThree.circ_between hab hC hlt).1 hlt
  obtain ⟨h1, h2, -⟩ := fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt
  have h3 := slide5_up hχ hab ha hz hC hlt
  have hd : slide5By χ a b z S 0 - z 0 = away a b z * (w.1 * slideStep a b z S) := by rw [e']; simp [lower]; ring
  have d3 : slideStep a b z S * (12 * radius a b) ≤ near z S * (a 1 - z 1) := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have np := near_pos ⟨a, ha⟩ hz
  obtain ⟨X, hX⟩ : ∃ X, X = slide5By χ a b z S := ⟨_, rfl⟩
  obtain ⟨d, hD⟩ : ∃ d, d = w.1 * slideStep a b z S := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hD]; exact mul_pos hw.1.1 h4
  have d1 : d ≤ slideStep a b z S := by rw [hD]; nlinarith [hw.1.2]
  rw [← hX] at h1 h2 h3 hd ⊢
  rw [← hD] at hd
  have aw : away a b z = 1 ∨ away a b z = -1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  unfold OnCirc at h1 hC
  have x1 := abs_le_of_sq_le_sq (show (X 0 - midX a b) ^ 2 ≤ radius a b ^ 2 by nlinarith [sq_nonneg (X 1 - a 1)]) hR.le
  have z1 := abs_le_of_sq_le_sq (show (z 0 - midX a b) ^ 2 ≤ radius a b ^ 2 by nlinarith [sq_nonneg (z 1 - a 1)]) hR.le
  have a1 := abs_le.1 x1
  have a2 := abs_le.1 z1
  have k1 : (a 1 - z 1) ^ 2 - (a 1 - X 1) ^ 2 ≤ 2 * radius a b * d := by
    have : (a 1 - z 1) ^ 2 - (a 1 - X 1) ^ 2 = (X 0 - z 0) * ((X 0 - midX a b) + (z 0 - midX a b)) := by linear_combination hC - h1
    rw [this, hd]
    rcases aw with h | h <;> rw [h] <;> nlinarith
  have k2 : (X 1 - z 1) * (a 1 - z 1) ≤ 2 * radius a b * d := by nlinarith
  have k3 : (X 1 - z 1) * (a 1 - z 1) < near z S / 4 * (a 1 - z 1) := by
    have : 0 < near z S * (a 1 - z 1) := mul_pos np (by linarith)
    nlinarith
  have := lt_of_mul_lt_mul_right k3 (by linarith)
  linarith

theorem sixGoalAnyStart_near {v : P} (hv : v ∈ S) : near z S ≤ dist v z := by
  unfold near lowOf
  rw [dite_eq_left ⟨v, hv⟩]
  exact Finset.inf'_le _ hv

/-- **Where a dive ends**: on the semicircle of `r` times the radius, at most `1 / (8 m)` of the radius to the side. -/
theorem sixGoalAnyStart_diveAt (hm : 0 < m) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) {r : ℝ} (r0 : 0 < r) (hin : |z 0 - midX a b| + radius a b / (8 * m) < r * radius a b) {X : P} (eX : dive m a b z S r = X) :
    (X 0 - midX a b) ^ 2 + (X 1 - a 1) ^ 2 = (r * radius a b) ^ 2 ∧ |X 0 - z 0| ≤ radius a b / (8 * m) := by
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hR' : 0 < radius a b / (8 * m) := by positivity
  have ps : ∀ x, 0 < horiz x (insert z S) := fun x => by
    by_cases h : a 0 = x 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by
    have := lt_min (ps z) (ps (mir a b z))
    unfold diveStep; exact lt_min (by positivity) hR'
  have p5 : diveStep m a b z (insert z S) ≤ radius a b / (8 * m) := min_le_right _ _
  obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z S) r)
  obtain ⟨v, hv⟩ : ∃ v, v = chooseTwo (DiveOK m a b z (insert z S) r) := ⟨_, rfl⟩
  rw [← hv] at w0 w1
  obtain ⟨T, hT⟩ : ∃ T, T = diveStep m a b z (insert z S) := ⟨_, rfl⟩
  rw [← hT] at p4 p5
  have eX' : X = lower (inL a b r) (inR a b r) (z 0 + away a b z * v.1 * T) := by rw [← eX, hv, hT]; rfl
  have k1 : |away a b z * v.1 * T| ≤ radius a b / (8 * m) := by
    have : |away a b z| = 1 := by unfold away; split_ifs <;> norm_num
    rw [abs_mul, abs_mul, this, one_mul, abs_of_pos w0, abs_of_pos p4]; nlinarith
  have hi : |z 0 + away a b z * v.1 * T - midX a b| ≤ r * radius a b := by
    have := abs_add_le (z 0 - midX a b) (away a b z * v.1 * T)
    rw [show z 0 + away a b z * v.1 * T - midX a b = z 0 - midX a b + away a b z * v.1 * T by ring]
    linarith
  have sq : 0 ≤ (r * radius a b) ^ 2 - (z 0 + away a b z * v.1 * T - midX a b) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at this; linarith
  have x0 : X 0 = z 0 + away a b z * v.1 * T := by rw [eX']; simp [lower]
  have x1 : X 1 = a 1 - √((r * radius a b) ^ 2 - (z 0 + away a b z * v.1 * T - midX a b) ^ 2) := by
    rw [eX']; simp only [lower, mid_in, radius_in (show 0 ≤ r * radius a b by positivity), in_level]; simp
  refine ⟨by rw [x0, x1, sub_sub_cancel_left, neg_sq, Real.sq_sqrt sq]; ring, by rw [x0, add_sub_cancel_left]; exact k1⟩

/-- **A step from the circle over the ends `a`, `b` of the view, with somebody in sight off it**, for every choice: the destination is `Good5`; and it goes up along the circle, by less than a quarter of the distance to every robot in
sight, or it is a dive: then the robot is nearer than `4 / (5 m)` radii to the middle column, and everybody in sight off the circle is at most `1 - 1 / m` radii from the centre; it ends on a concentric circle, of at least half the radius if only one robot besides the ends is in sight. -/
theorem sixGoalAnyStart_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hw : ∃ w, Loose (q a) (q b) ((globalView col q i).image Prod.fst) w) {X : P} (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) (hne : X ≠ q i) :
    Good5 ((globalView col q i).image Prod.fst) (q i) X ∧ X 1 < q a 1 ∧
      ((OnCirc (q a) (q b) X ∧ q i 1 < X 1 ∧ ∀ v, v ≠ i → SeesOpaque q i v → 16 * (X 1 - q i 1) ^ 2 < (q v 0 - q i 0) ^ 2 + (q v 1 - q i 1) ^ 2) ∨
        (2 ≤ m ∧ |q i 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) ∧
          (∀ v, v ≠ i → SeesOpaque q i v → q v 1 < q a 1 → ¬ OnCirc (q a) (q b) (q v) → (q v 0 - midX (q a) (q b)) ^ 2 + (q v 1 - q a 1) ^ 2 ≤ ((1 - 1 / m) * radius (q a) (q b)) ^ 2) ∧
          ∃ r : ℝ, (X 0 - midX (q a) (q b)) ^ 2 + (X 1 - q a 1) ^ 2 = (r * radius (q a) (q b)) ^ 2 ∧ |X 0 - q i 0| ≤ radius (q a) (q b) / (8 * m) ∧
            ∀ w, (∀ v, v ≠ i → SeesOpaque q i v → v = a ∨ v = b ∨ v = w) → 1 / 2 ≤ r)) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hR := radius_pos' hab
  obtain ⟨w, hw⟩ := hw
  have slide : X = slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) →
    Good5 ((globalView col q i).image Prod.fst) (q i) X ∧ X 1 < q a 1 ∧
      ((OnCirc (q a) (q b) X ∧ q i 1 < X 1 ∧ ∀ v, v ≠ i → SeesOpaque q i v → 16 * (X 1 - q i 1) ^ 2 < (q v 0 - q i 0) ^ 2 + (q v 1 - q i 1) ^ 2) ∨
        (2 ≤ m ∧ |q i 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) ∧
          (∀ v, v ≠ i → SeesOpaque q i v → q v 1 < q a 1 → ¬ OnCirc (q a) (q b) (q v) → (q v 0 - midX (q a) (q b)) ^ 2 + (q v 1 - q a 1) ^ 2 ≤ ((1 - 1 / m) * radius (q a) (q b)) ^ 2) ∧
          ∃ r : ℝ, (X 0 - midX (q a) (q b)) ^ 2 + (X 1 - q a 1) ^ 2 = (r * radius (q a) (q b)) ^ 2 ∧ |X 0 - q i 0| ≤ radius (q a) (q b) / (8 * m) ∧
            ∀ w, (∀ v, v ≠ i → SeesOpaque q i v → v = a ∨ v = b ∨ v = w) → 1 / 2 ≤ r)) := fun e => by
    have s1 := fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt
    have s2 := slide5_up hχ hab ha hz hC hlt
    have s3 := sixGoalAnyStart_rise hχ hl hab ha hb hz hC hlt
    have s4 := slide5_good5 hχ hab ha hb hz hC hlt
    rw [← e] at s1 s2 s3 s4
    refine And.intro s4 (And.intro s1.2.1 (Or.inl (And.intro s1.1 (And.intro s2 fun v vi sv => ?_))))
    · have h1 := sixGoalAnyStart_near (z := q i) (mem_vis.2 ⟨v, vi, sv, rfl⟩ : q v ∈ (globalView col q i).image Prod.fst)
      have h2 : 4 * (X 1 - q i 1) < dist (q v) (q i) := by linarith
      have h3 := pow_lt_pow_left₀ h2 (by linarith) two_ne_zero
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h3
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at h3
      linarith
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at eX
  by_cases c1 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c1] at eX; exact absurd eX.symm hne
  rw [ite_eq_right c1, ite_eq_left hC] at eX
  unfold circleRule5By at eX
  by_cases d1 : (∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y) ∨ (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))
  swap
  · rw [ite_eq_right d1] at eX
    split_ifs at eX
    · exact slide eX.symm
    · exact absurd eX.symm hne
    · exact slide eX.symm
    · exact absurd eX.symm hne
  rw [ite_eq_left d1] at eX
  obtain ⟨-, hL⟩ := d1.resolve_left fun h => h w hw
  obtain ⟨E, hE⟩ : ∃ E, E = chart (viewAt (q a) (q b) (q i) (globalView col q i)) := ⟨_, rfl⟩
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact absurd eX.symm hne
  | project => exact absurd h (fiveSingleBlind_project hL)
  | go u =>
    rcases long_circ (globalView col q i) hab (not_exists.1 (not_or.1 c1).2) d1 h w hw.1 with e | e | e
    · exact absurd e hw.2.1
    · exact absurd e hw.2.2.1
    · exact absurd e.1 hw.2.2.2.2
  | jump r =>
    rw [h] at eX
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab (globalView col q i) hL' hU
    have G := (dive_good hm hab ha hb hC hlt r0 r1 r2).1
    have dl := (fiveSingleBlind_dive hm hab ha hb hC hlt r0 r1 r2).1
    rw [← hr] at G dl
    rw [← hE] at hL' hU
    have eX' : dive m (q a) (q b) (q i) ((globalView col q i).image Prod.fst) r = X := eX
    have G5 : Good5 ((globalView col q i).image Prod.fst) (q i) X := by
      have G' := good5_of_good G
      rw [← eX']
      exact ⟨fun v hv w hw => G'.1 v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw), fun v hv => G'.2.1 v (Finset.mem_insert_of_mem hv), fun v hv w hw => G'.2.2 v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw)⟩
    have hk : 1 < E.k := by
      have : 0 < E.sect (E.idx E.me) := Nat.succ_pos _
      have := hU.2; omega
    have hkm : E.k ≤ m := k_le E
    have hK : (0 : ℝ) < E.k := by exact_mod_cast (show 0 < E.k by omega)
    have a0 := alpha_pos (D := E) hm
    have ec : ∀ y, cp E (q a) (q b) y = bend (unwarp (viewAt (q a) (q b) (q i) (globalView col q i))) (Program.unit (q a) (q b) y) := fun y => by
      rw [hE]; exact (cp_num (chart_n hm).symm _ _ y).symm
    refine ⟨G5, by rw [← eX']; exact dl, Or.inr ⟨by omega, ?_, fun v vi sv lv nv => ?_, r, ?_, ?_, fun w only => ?_⟩⟩
    · have i0 : 0 < E.idx (cp E (q a) (q b) (q i)) := by
        obtain ⟨⟨h1, h2⟩, -⟩ := hU
        have := hL'.1.1.2.2 h1 h2
        rw [ec]; rw [hE] at this ⊢; exact this
      obtain ⟨i1, i2⟩ := idx_spec i0
      have i3 : (1 : ℝ) ≤ E.idx (cp E (q a) (q b) (q i)) := by exact_mod_cast i0
      exact sixGoalAfterDive_column hm hab hC hlt (by nlinarith) (grid_ang (D := E) hm i1.le).2 i2
    · have nu : ¬ OnC (Program.unit (q a) (q b) (q v)) := fun h => nv ((unit_onC hab).1 h)
      have u2 : (Program.unit (q a) (q b) (q v)).2 < 0 := div_neg_of_neg_of_pos (by linarith) hR
      have cv : cp E (q a) (q b) (q v) = Program.unit (q a) (q b) (q v) := by
        unfold cp bend; rw [ite_eq_right fun h => nu h.1]
      have mem : (Program.unit (q a) (q b) (q v), col v) ∈ E.seen := by
        rw [← cv, ec, hE]
        refine Finset.mem_image.2 ⟨(Program.unit (q a) (q b) (q v), col v), Finset.mem_image.2 ⟨(q v, col v), ?_, rfl⟩, rfl⟩
        simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, ⟨vi, sv⟩, rfl⟩
      have oth : (Program.unit (q a) (q b) (q v), col v) ∈ E.others := Finset.mem_filter.2 ⟨mem, And.intro (fun h => absurd (congrArg Prod.snd h) u2.ne) fun h => absurd (congrArg Prod.snd h) u2.ne⟩
      have inn : (Program.unit (q a) (q b) (q v), col v) ∈ E.inner := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨oth, fun h => nu h.1⟩, nu⟩
      obtain ⟨s1, s2⟩ := hL'.1.2.2.2 _ inn
      simp only at s1 s2
      have rk : (E.rank (col v) : ℝ) / E.k ≤ 1 - 1 / m := by
        have h1 : (E.rank (col v) : ℝ) + 1 ≤ E.k := by exact_mod_cast s1
        have h2 : (E.rank (col v) : ℝ) / E.k ≤ 1 - 1 / E.k := by rw [div_le_iff₀ hK, sub_mul, one_div, inv_mul_cancel₀ hK.ne']; linarith
        have h3 : 1 / (m : ℝ) ≤ 1 / E.k := one_div_le_one_div_of_le hK (by exact_mod_cast hkm)
        linarith
      have e : (q v 0 - midX (q a) (q b)) ^ 2 + (q v 1 - q a 1) ^ 2 = ((E.rank (col v) : ℝ) / E.k * radius (q a) (q b)) ^ 2 := by
        rw [mul_pow, ← s2]; unfold Program.unit; field_simp
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right rk hR.le) 2
    · exact (sixGoalAnyStart_diveAt hm hab ha hb (by rw [hr]; exact r0) (by rw [hr]; exact r2) eX').1
    · exact (sixGoalAnyStart_diveAt hm hab ha hb (by rw [hr]; exact r0) (by rw [hr]; exact r2) eX').2
    · obtain ⟨c, c1, c2⟩ := sixGoalComeBack_sameEnds hm hl hab (show (chart (viewAt (q a) (q b) (q i) (globalView col q i))).SameEnds by rw [← hE]; exact hL'.1.2.1)
      have k1 := sixGoalComeBack_colour hq c1
      have k2 := sixGoalComeBack_colour hq c2
      have kk : E.k ≤ 2 := by
        refine (Finset.card_le_card (show E.seen.image Prod.snd ⊆ {col a, col w} from fun y hy => ?_)).trans Finset.card_le_two
        rw [hE] at hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
        simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
        obtain ⟨t, ⟨t1, t2⟩, rfl⟩ := hv'
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases only t t1 t2 with h | h | h
        · left; rw [h]
        · left; rw [h, ← k2, k1]
        · right; rw [h]
      have s1 : (1 : ℝ) ≤ E.sect (E.idx E.me) := by exact_mod_cast (show 1 ≤ E.sect (E.idx E.me) from Nat.le_add_left _ _)
      have k2' : (E.k : ℝ) ≤ 2 := by exact_mod_cast kk
      rw [hr, ← hE, div_le_div_iff₀ two_pos hK]; linarith

end Frame

/-! ## Where a way in ends: estimates -/

section Ends

/-- **A dive over two robots of the big circle ends outside the big disc.**  The centre of the big circle is the origin, its radius `R`; `k` and `g` are at the columns `-r`, `r` and the depth `D`; `z` at `Z`, `Y` is on the line through
the left end and `k` and on the circle over `k`, `g`, nearer than `2 / 5` of its radius to the middle; the step of `z` ends at `X`, `V`, on the concentric circle of `t ≥ 1 / 2` times the radius, at most `r / 16` to the side. -/
theorem sixGoalAnyStart_landsOut {R r D Z Y X V t : ℝ} (r0 : 0 < r) (D0 : 0 < D) (rR : r < R) (ck : r ^ 2 + D ^ 2 = R ^ 2) (ln : (R - r) * Y = D * (Z + R)) (kz : -r < Z) (cz : Z ^ 2 + (Y - D) ^ 2 = r ^ 2)
    (hw : |Z| < 2 / 5 * r) (cx : X ^ 2 + (V - D) ^ 2 = (t * r) ^ 2) (ht : 1 / 2 ≤ t) (hx : |X - Z| ≤ r / 16) (lv : D < V) : R ^ 2 < X ^ 2 + V ^ 2 := by
  have e1 : (R - r) * (Y - D) = D * (Z + r) := by linear_combination ln
  have R0 : 0 < R := r0.trans rR
  have zp : 0 < Z + r := by linarith
  have e2 : Z * R = -r ^ 2 := by
    have h1 : (Z + r) * (2 * R * (R - r) * (Z + r) - 2 * r * (R - r) ^ 2) = 0 := by
      linear_combination (R - r) ^ 2 * cz - ((R - r) * (Y - D) + D * (Z + r)) * e1 - (Z + r) ^ 2 * ck
    have h2 := (mul_eq_zero.1 h1).resolve_left zp.ne'
    have h3 : 2 * (R - r) * (Z * R + r ^ 2) = 0 := by linear_combination h2
    have := (mul_eq_zero.1 h3).resolve_left (by have := sub_pos.2 rR; positivity)
    linarith
  have hz := abs_lt.1 hw
  have r2 : r < 2 / 5 * R := by
    have : r * r < r * (2 / 5 * R) := by nlinarith
    exact lt_of_mul_lt_mul_left this r0.le
  have hx' := abs_le.1 hx
  have x2 : X ^ 2 < (37 / 80 * r) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) two_ne_zero
  have t2 : (1 / 2 * r) ^ 2 ≤ (t * r) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht r0.le) 2
  have s1 : 189 / 1000 * r < V - D := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
  have d1 : 229 / 100 * r < D := lt_of_pow_lt_pow_left₀ 2 D0.le (by nlinarith)
  have : 189 / 1000 * r * (229 / 100 * r) < (V - D) * D := mul_lt_mul'' s1 d1 (by positivity) (by positivity)
  nlinarith

/-- The radius and the column of the middle in the coordinate along the direction `o`. -/
theorem sixGoalAnyStart_rad {A B : P} {o : ℝ} (ho : o = 1 ∨ o = -1) (h : o * B 0 < o * A 0) : radius A B = (o * A 0 - o * B 0) / 2 := by
  unfold radius
  rcases ho with rfl | rfl
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem sixGoalAnyStart_mid {A B : P} {o x : ℝ} (ho : o = 1 ∨ o = -1) : x - midX A B = o * (o * x - (o * A 0 + o * B 0) / 2) := by
  unfold midX
  rcases ho with rfl | rfl <;> ring

theorem sixGoalAnyStart_midAbs {A B : P} {o x : ℝ} (ho : o = 1 ∨ o = -1) : |x - midX A B| = |o * x - (o * A 0 + o * B 0) / 2| := by
  rw [sixGoalAnyStart_mid ho, abs_mul]
  rcases ho with rfl | rfl <;> norm_num

theorem sixGoalAnyStart_midSq {A B : P} {o x : ℝ} (ho : o = 1 ∨ o = -1) : (x - midX A B) ^ 2 = (o * x - (o * A 0 + o * B 0) / 2) ^ 2 := by
  rw [← sq_abs, sixGoalAnyStart_midAbs ho, sq_abs]

end Ends

/-! ## The fourth robot does not hide an outside robot from an end: an estimate -/

section Unblocked

/-- `a < b < u` are the columns of the diving robot, of the other robot of the circle and of the outside robot, in this order on one line; `C` is the depth of the place at the column `c` of the unit circle, less than a third of the way from `b` to `u`
to the side of `b`.  It is not on the line through the outside robot and the end at `1`. -/
theorem sixGoalAnyStart_unblockedRight {a b c u A B C V : ℝ} (ha : a ^ 2 + A ^ 2 = 1) (hb : b ^ 2 + B ^ 2 = 1) (hc : c ^ 2 + C ^ 2 = 1) (A0 : 0 < A) (B0 : 0 < B) (a1 : -(2 / 5) < a) (ab : a < b) (b1 : b < 2 / 5)
    (bu : b < u) (u1 : u < 1) (ln : (A + B) * (V - B) = -((a + b) * (u - b))) (s1 : 3 * (c - b) < u - b) : V * (1 - c) ≠ C * (1 - u) := by
  have G0 : 0 < u - b := by linarith
  have cb := sixGoalComeBack_unitOne hb hc
  have b2 : b ^ 2 < 4 / 25 := by nlinarith
  have B9 : 9 / 10 < B := lt_of_pow_lt_pow_left₀ 2 B0.le (by nlinarith)
  have c1 : c < 1 := by linarith
  · intro h
    rcases le_or_gt 0 b with b0 | b0
    · have k := sixGoalComeBack_unitCross ha hb A0.le B0.le ab.le
      have hV : -(b * (u - b)) ≤ B * (V - B) := by
        have : (A + B) * -(b * (u - b)) ≤ (A + B) * (B * (V - B)) := by
          have h1 : (A + B) * (B * (V - B)) = -(B * (a + b) * (u - b)) := by linear_combination B * ln
          have h2 : B * (a + b) * (u - b) ≤ b * (A + B) * (u - b) := mul_le_mul_of_nonneg_right (by linarith) G0.le
          linarith
        exact le_of_mul_le_mul_left this (by linarith)
      have h1 : (B * B - b * (u - b)) * (1 - c) ≤ B * V * (1 - c) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : B * C * (1 - u) ≤ (1 - b * c) * (1 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : B * V * (1 - c) = B * C * (1 - u) := by linear_combination B * h
      have h4 : 0 < (u - c) * (1 - b) := mul_pos (by linarith) (by linarith)
      have h5 : (B * B - b * (u - b)) * (1 - c) - (1 - b * c) * (1 - u) = (u - c) * (1 - b) := by linear_combination (1 - c) * hb
      linarith
    · have hV : B ≤ V := by
        have : 0 ≤ (A + B) * (V - B) := by rw [ln]; nlinarith
        have := nonneg_of_mul_nonneg_right this (by linarith)
        linarith
      have h1 : B * B * (1 - c) ≤ B * V * (1 - c) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV B0.le) (by linarith)
      have h2 : B * C * (1 - u) ≤ (1 - b * c) * (1 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : B * V * (1 - c) = B * C * (1 - u) := by linear_combination B * h
      have h5 : B * B * (1 - c) - (1 - b * c) * (1 - u) = (1 - b ^ 2) * (u - c) + (1 - u) * (b * (c - b)) := by linear_combination (1 - c) * hb
      have h6 : -(2 / 15 * (u - b)) ≤ b * (c - b) := by
        rcases le_total c b with k | k
        · have := mul_nonneg_of_nonpos_of_nonpos b0.le (sub_nonpos.2 k); linarith
        · nlinarith
      have h7 : (1 - u) * -(2 / 15 * (u - b)) ≤ (1 - u) * (b * (c - b)) := mul_le_mul_of_nonneg_left h6 (by linarith)
      have h8 : 21 / 25 * (2 / 3 * (u - b)) ≤ (1 - b ^ 2) * (u - c) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h9 : (1 - u) * (u - b) ≤ 7 / 5 * (u - b) := mul_le_mul_of_nonneg_right (by linarith) G0.le
      linarith

/-- The end at `-1`, a step away from the outside robot. -/
theorem sixGoalAnyStart_leftDown {b c u B C V : ℝ} (hb : b ^ 2 + B ^ 2 = 1) (hc : c ^ 2 + C ^ 2 = 1) (B9 : 9 / 10 < B) (C0 : 0 < C) (b0 : -(2 / 5) < b) (bu : b < u) (u1 : u < 1) (cm : 0 < 1 + c)
    (hV : V - B ≤ (2 / 5 - b) / (9 / 5) * (u - b)) (h : V * (1 + c) = C * (1 + u)) (k : c ≤ b) : False := by
  have G0 : 0 < u - b := by linarith
  have B0 : 0 < B := by linarith
  have k1 : B * (1 + c) ≤ C * (1 + b) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg C0.le (by linarith))
    have e1 : (C * (1 + b)) ^ 2 - (B * (1 + c)) ^ 2 = 2 * (1 + b) * (1 + c) * (b - c) := by linear_combination (1 + b) ^ 2 * hc - (1 + c) ^ 2 * hb
    have : 0 ≤ 2 * (1 + b) * (1 + c) * (b - c) := mul_nonneg (mul_nonneg (by linarith) cm.le) (by linarith)
    linarith
  have k2 : B * (1 + c) * (1 + u) ≤ C * (1 + b) * (1 + u) := mul_le_mul_of_nonneg_right k1 (by linarith)
  have k3 : (1 + c) * (V * (1 + b)) = C * (1 + b) * (1 + u) := by linear_combination (1 + b) * h
  have k4 : B * (1 + u) ≤ V * (1 + b) := le_of_mul_le_mul_left (by linarith) cm
  have k5 : (V - B) * (1 + b) ≤ (2 / 5 - b) / (9 / 5) * (u - b) * (1 + b) := mul_le_mul_of_nonneg_right hV (by linarith)
  have k6 : (2 / 5 - b) / (9 / 5) * (1 + b) < 9 / 10 := by nlinarith
  have k7 := mul_lt_mul_of_pos_right k6 G0
  have k8 := mul_lt_mul_of_pos_right B9 G0
  have k9 : B * (u - b) ≤ (V - B) * (1 + b) := by linarith
  have k10 : (2 / 5 - b) / (9 / 5) * (u - b) * (1 + b) = (2 / 5 - b) / (9 / 5) * (1 + b) * (u - b) := by ring
  linarith

/-- The end at `-1`, a step towards the outside robot. -/
theorem sixGoalAnyStart_leftUp {b c u B C V : ℝ} (hb : b ^ 2 + B ^ 2 = 1) (hc : c ^ 2 + C ^ 2 = 1) (B9 : 9 / 10 < B) (C0 : 0 < C) (b0 : -(2 / 5) < b) (b1 : b < 2 / 5) (bu : b < u) (u1 : u < 1) (cm : 0 < 1 + c)
    (hV : V - B ≤ (2 / 5 - b) / (9 / 5) * (u - b)) (h : V * (1 + c) = C * (1 + u)) (s1 : 3 * (c - b) < u - b) (k : b < c) : False := by
  have G0 : 0 < u - b := by linarith
  have B0 : 0 < B := by linarith
  have cb := sixGoalComeBack_unitOne hb hc
  have k5 : (V - B) * (1 + c) ≤ (2 / 5 - b) / (9 / 5) * (u - b) * (1 + c) := mul_le_mul_of_nonneg_right hV cm.le
  have k8 : 9 / 10 * (2 / 3 * (u - b)) ≤ B * (u - c) := mul_le_mul B9.le (by linarith) (by linarith) B0.le
  have e : B * (u - c) - (V - B) * (1 + c) = (B - C) * (1 + u) := by linear_combination -h
  rcases le_or_gt c 0 with c0 | c0
  · have k1 : B ≤ C := le_of_sq_le_sq (by nlinarith) C0.le
    have k2 : (B - C) * (1 + u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have k3 : (2 / 5 - b) / (9 / 5) * (1 + c) ≤ 4 / 9 * 1 := mul_le_mul (by linarith) (by linarith) cm.le (by norm_num)
    have k4 := mul_le_mul_of_nonneg_right k3 G0.le
    have k10 : (2 / 5 - b) / (9 / 5) * (u - b) * (1 + c) = (2 / 5 - b) / (9 / 5) * (1 + c) * (u - b) := by ring
    linarith
  · have c6 : c < 3 / 5 := by linarith
    have C8 : 4 / 5 < C := lt_of_pow_lt_pow_left₀ 2 C0.le (by nlinarith)
    have k1 : B - C ≤ 5 / 4 * (c * (c - b)) := by
      have h1 : C * (B - C) ≤ c * (c - b) := by linarith
      have h2 : 0 ≤ c * (c - b) := mul_nonneg c0.le (by linarith)
      by_cases n : B - C ≤ 0
      · linarith
      · have h3 := mul_le_mul_of_nonneg_right C8.le (not_le.1 n).le
        linarith
    have k2 : c * (c - b) ≤ (1 + 2 * b) / 3 * ((u - b) / 3) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k3 : (B - C) * (1 + u) ≤ 5 / 4 * ((1 + 2 * b) / 3 * ((u - b) / 3)) * 2 := by
      have h1 : (B - C) * (1 + u) ≤ 5 / 4 * ((1 + 2 * b) / 3 * ((u - b) / 3)) * (1 + u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by have := mul_nonneg c0.le (sub_pos.2 k).le; linarith))
    have k4 : (2 / 5 - b) / (9 / 5) * (1 + c) ≤ (2 / 5 - b) / (9 / 5) * ((4 + 2 * b) / 3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k6 : 5 / 18 * (1 + 2 * b) + (2 / 5 - b) / (9 / 5) * ((4 + 2 * b) / 3) < 3 / 5 := by nlinarith [sq_nonneg (b + 1 / 20)]
    have k7 := mul_lt_mul_of_pos_right k6 G0
    have k9 := mul_le_mul_of_nonneg_right k4 G0.le
    have k10 : (2 / 5 - b) / (9 / 5) * (u - b) * (1 + c) = (2 / 5 - b) / (9 / 5) * (1 + c) * (u - b) := by ring
    have k11 : 5 / 4 * ((1 + 2 * b) / 3 * ((u - b) / 3)) * 2 = 5 / 18 * (1 + 2 * b) * (u - b) := by ring
    linarith

/-- The same for the end at `-1`. -/
theorem sixGoalAnyStart_unblockedLeft {a b c u A B C V : ℝ} (ha : a ^ 2 + A ^ 2 = 1) (hb : b ^ 2 + B ^ 2 = 1) (hc : c ^ 2 + C ^ 2 = 1) (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (a1 : -(2 / 5) < a) (ab : a < b) (b1 : b < 2 / 5)
    (bu : b < u) (u1 : u < 1) (ln : (A + B) * (V - B) = -((a + b) * (u - b))) (s1 : 3 * (c - b) < u - b) (s2 : 3 * (b - c) < u - b) : V * (1 + c) ≠ C * (1 + u) := by
  have G0 : 0 < u - b := by linarith
  have cb := sixGoalComeBack_unitOne hb hc
  have b2 : b ^ 2 < 4 / 25 := by nlinarith
  have B9 : 9 / 10 < B := lt_of_pow_lt_pow_left₀ 2 B0.le (by nlinarith)
  have A9 : 9 / 10 < A := lt_of_pow_lt_pow_left₀ 2 A0.le (by nlinarith)
  · intro h
    have hV : V - B ≤ (2 / 5 - b) / (9 / 5) * (u - b) := by
      have h1 : 0 ≤ (2 / 5 - b) * (u - b) := mul_nonneg (by linarith) G0.le
      have h2 : (A + B) * (V - B) ≤ (2 / 5 - b) * (u - b) := by rw [ln, ← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) G0.le
      by_cases n : V - B ≤ 0
      · exact n.trans (mul_nonneg (by linarith) G0.le)
      · have h3 := mul_le_mul_of_nonneg_right (show 9 / 5 ≤ A + B by linarith) (not_le.1 n).le
        linarith
    have cm : 0 < 1 + c := by linarith
    rcases le_or_gt c b with k | k
    · exact sixGoalAnyStart_leftDown hb hc B9 C0 (by linarith) bu u1 cm hV h k
    · exact sixGoalAnyStart_leftUp hb hc B9 C0 (by linarith) b1 bu u1 cm hV h s1 k

/-- **The fourth robot hides the outside robot from no end after a short step**: `(a, A)` and `(b, B)` are places of the unit circle nearer than `2 / 5` to the middle column, `(u, V)` is beyond `(b, B)` on the line through them, and `(c, C)` is
a place of the circle less than a third of the way to the column `u` from `(b, B)`. -/
theorem sixGoalAnyStart_unblocked {a b c u A B C V t : ℝ} (ha : a ^ 2 + A ^ 2 = 1) (hb : b ^ 2 + B ^ 2 = 1) (hc : c ^ 2 + C ^ 2 = 1) (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (a1 : |a| < 2 / 5) (b1 : |b| < 2 / 5) (ne : a ≠ b)
    (u1 : |u| < 1) (t0 : 0 < t) (t1 : t < 1) (e0 : b = a + t * (u - a)) (e1 : B = A + t * (V - A)) (sh : 3 * |c - b| < |u - b|) : V * (1 - c) ≠ C * (1 - u) ∧ V * (1 + c) ≠ C * (1 + u) := by
  obtain ⟨a2, a3⟩ := abs_lt.1 a1
  obtain ⟨b2, b3⟩ := abs_lt.1 b1
  obtain ⟨u2, u3⟩ := abs_lt.1 u1
  have ln : (A + B) * (V - B) = -((a + b) * (u - b)) := by
    have : t * ((A + B) * (V - B) + (a + b) * (u - b)) = 0 := by
      have q1 : t * (V - B) = (1 - t) * (B - A) := by linear_combination (-1 : ℝ) * e1
      have q2 : t * (u - b) = (1 - t) * (b - a) := by linear_combination (-1 : ℝ) * e0
      linear_combination (A + B) * q1 + (a + b) * q2 + (1 - t) * (hb - ha)
    have := (mul_eq_zero.1 this).resolve_left t0.ne'
    linarith
  have s1 := le_abs_self (c - b)
  have s2 := neg_abs_le (c - b)
  have e2 : t * (u - b) = (1 - t) * (b - a) := by linear_combination (-1 : ℝ) * e0
  rcases lt_or_gt_of_ne ne with l | l
  · have bu : b < u := by
      have : 0 < t * (u - b) := by rw [e2]; exact mul_pos (by linarith) (by linarith)
      have := (mul_pos_iff_of_pos_left t0).1 this
      linarith
    rw [abs_of_pos (sub_pos.2 bu)] at sh
    exact ⟨sixGoalAnyStart_unblockedRight ha hb hc A0 B0 a2 l b3 bu u3 ln (by linarith), sixGoalAnyStart_unblockedLeft ha hb hc A0 B0 C0 a2 l b3 bu u3 ln (by linarith) (by linarith)⟩
  · have bu : u < b := by
      have : 0 < t * (b - u) := by rw [show t * (b - u) = (1 - t) * (a - b) by linear_combination (-1 : ℝ) * e2]; exact mul_pos (by linarith) (by linarith)
      have := (mul_pos_iff_of_pos_left t0).1 this
      linarith
    rw [abs_of_neg (sub_neg.2 bu)] at sh
    have R := sixGoalAnyStart_unblockedRight (C := C) (a := -a) (b := -b) (c := -c) (u := -u) (V := V) (by rw [neg_sq]; exact ha) (by rw [neg_sq]; exact hb) (by rw [neg_sq]; exact hc) A0 B0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linear_combination ln) (by linarith)
    have L := sixGoalAnyStart_unblockedLeft (a := -a) (b := -b) (c := -c) (u := -u) (V := V) (by rw [neg_sq]; exact ha) (by rw [neg_sq]; exact hb) (by rw [neg_sq]; exact hc) A0 B0 C0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linear_combination ln) (by linarith) (by linarith)
    exact ⟨fun h => L (by linear_combination h), fun h => R (by linear_combination h)⟩

end Unblocked

/-! ## The same in the plane, over the ends and over the two robots that are the ends of the view -/

section Plane

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k v w z : Fin n} {X : P}

/-- **A step of `j` to `X` from the circle over `a`, `b`**, for a model with `m` colours: up along this circle, by less than a quarter of the distance to every robot in sight; or a dive. -/
def SixGoalAnyStartStep (m : ℕ) (p : Config n) (a b j : Fin n) (X : P) : Prop :=
  (OnCirc (p a) (p b) X ∧ p j 1 < X 1 ∧ ∀ v, v ≠ j → SeesOpaque p j v → 16 * (X 1 - p j 1) ^ 2 < (p v 0 - p j 0) ^ 2 + (p v 1 - p j 1) ^ 2) ∨
    (2 ≤ m ∧ |p j 0 - midX (p a) (p b)| < 4 / 5 / m * radius (p a) (p b) ∧
      (∀ v, v ≠ j → SeesOpaque p j v → p v 1 < p a 1 → ¬ OnCirc (p a) (p b) (p v) → (p v 0 - midX (p a) (p b)) ^ 2 + (p v 1 - p a 1) ^ 2 ≤ ((1 - 1 / m) * radius (p a) (p b)) ^ 2) ∧
      ∃ r : ℝ, (X 0 - midX (p a) (p b)) ^ 2 + (X 1 - p a 1) ^ 2 = (r * radius (p a) (p b)) ^ 2 ∧ |X 0 - p j 0| ≤ radius (p a) (p b) / (8 * m) ∧
        ∀ w, (∀ v, v ≠ j → SeesOpaque p j v → v = a ∨ v = b ∨ v = w) → 1 / 2 ≤ r)

theorem SixGoalAnyStartStep.swap (T : SixGoalAnyStartStep m p a b j X) (l : p a 1 = p b 1) : SixGoalAnyStartStep m p b a j X := by
  have c := fun y => fiveEndlessRun_circ_swap (Y := y) l
  have hm : midX (p b) (p a) = midX (p a) (p b) := by unfold midX; ring
  have hr : radius (p b) (p a) = radius (p a) (p b) := by unfold radius; rw [abs_sub_comm]
  unfold SixGoalAnyStartStep
  rw [hm, hr, ← l]
  refine T.imp (fun h => ⟨(c _).1 h.1, h.2⟩) fun ⟨h1, h2, h3, r, h4, h5, h6⟩ => ⟨h1, h2, fun v v1 v2 v3 v4 => h3 v v1 v2 v3 fun h => v4 ((c _).1 h), r, h4, h5, fun w hw => h6 w fun v v1 v2 => by
    rcases hw v v1 v2 with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]⟩

/-- The step in the plane, if the rule reads the ends `a`, `b`. -/
theorem sixGoalAnyStart_place (hχ : Chooser χ) (hp : Function.Injective p) (hs : s j = 1 ∨ s j = -1) (sa : a ≠ j ∧ SeesOpaque p j a) (sb : b ≠ j ∧ SeesOpaque p j b) (cab : s j * p a 0 < s j * p b 0) (lab : p a 1 = p b 1)
    (low : p j 1 < p a 1) (C : OnCirc (p a) (p b) (p j)) (wj : w ≠ j) (sw : SeesOpaque p j w) (wa : w ≠ a) (wb : w ≠ b) (lw : p w 1 < p a 1) (nw : ¬ OnCirc (p a) (p b) (p w))
    (hr : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) =
      midRule5By χ (fl (s j) p a) (fl (s j) p b) (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst))
    (hm : step5 χ n m col τ s p j ≠ p j) :
    Good5 ((globalView col (fl (s j) p) j).image Prod.fst) (fl (s j) p j) (Program.flip (s j) (step5 χ n m col τ s p j)) ∧ step5 χ n m col τ s p j 1 < p a 1 ∧ SixGoalAnyStartStep m p a b j (step5 χ n m col τ s p j) := by
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  have hq := fl_inj hs hp
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip hs p j i
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have g1 : fl (s j) p a 1 = fl (s j) p b 1 := by simpa only [flip_one'] using lab
  have g2 : fl (s j) p a 0 < fl (s j) p b 0 := by simp only [flip_zero']; exact cab
  have g3 : fl (s j) p j 1 < fl (s j) p a 1 := by simp only [flip_one']; exact low
  have cf : ∀ y, OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => fiveEndlessRun_circ_flip hs _ _ _
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by rw [e1]; exact Program.flip_flip hs _
  have ab : |s j| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s2 : s j ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have mid : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p a) (p b) := by rw [k0, k0]; unfold midX; simp only [flip_zero']; ring
  have rad : radius (fl (s j) p a) (fl (s j) p b) = radius (p a) (p b) := by
    rw [k0, k0]; unfold radius; simp only [flip_zero']; rw [← mul_sub, abs_mul, ab, one_mul]
  have d0 : ∀ y y' : P, (Program.flip (s j) y 0 - Program.flip (s j) y' 0) = s j * (y 0 - y' 0) := fun y y' => by simp only [flip_zero']; ring
  have dm : ∀ y : P, Program.flip (s j) y 0 - s j * midX (p a) (p b) = s j * (y 0 - midX (p a) (p b)) := fun y => by simp only [flip_zero']; ring
  obtain ⟨G, L, T⟩ := sixGoalAnyStart_frame (col := col) (Fin.pos (col j)) hχ hq g1 g2 sa.1.symm sb.1.symm ((sv a).2 sa.2) ((sv b).2 sb.2) g3 ((cf _).2 C)
    ⟨_, mem w wj sw, hq.ne wa, hq.ne wb, by simp only [flip_one']; exact lw, fun h => nw ((cf _).1 h)⟩ (hr.symm.trans hx.symm) (fun h => hm (by
      have := congrArg (Program.flip (s j)) h
      rwa [Program.flip_flip hs, k0, Program.flip_flip hs] at this))
  rw [mid, rad] at T
  simp only [k0, d0, dm, flip_one', mul_pow, s2, one_mul, abs_mul, ab, cf] at T L
  refine ⟨G, L, T.imp (fun h => ⟨h.1, h.2.1, fun v v1 v2 => h.2.2 v v1 ((sv v).2 v2)⟩) fun ⟨h1, h2, h3, r, h4, h5, h6⟩ => ⟨h1, h2, fun v v1 v2 v3 v4 => ?_, r, ?_, h5, fun w hw => h6 w fun v v1 v2 => hw v v1 ((sv v).1 v2)⟩⟩
  · rw [mul_pow]; exact h3 v v1 ((sv v).2 v2) v3 v4
  · rw [mul_pow]; exact h4

/-- **A `Good5` destination is on no rational place of the circle over the ends**, seen or hidden. -/
theorem sixGoalAnyStart_irr (hp : Function.Injective p) (hs : s j = 1 ∨ s j = -1) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f)
    (G : Good5 ((globalView col (fl (s j) p) j).image Prod.fst) (fl (s j) p j) (Program.flip (s j) X)) (lX : X 1 < p e 1) (C : OnCirc (p e) (p f) X) : ¬ FiveSingleBlindRat (p e) (p f) X := by
  obtain ⟨a, b, hAB, B, low⟩ := fiveQuiet_base H hs
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have ja : j ≠ a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have la : fl (s j) p a 1 = p e 1 := by rw [k0, flip_one']; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]; exact H.lev
  have C' : OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) X) := by
    rw [k0, k0, fiveEndlessRun_circ_flip hs]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [(fiveEndlessRun_circ_swap H.lev.symm).1 C, C]
  rintro R
  have R' : FiveSingleBlindRat (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) X) := by
    rw [k0, k0, fiveQuiet_rat_flip hs]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [(fiveQuiet_rat_swap H.lev.symm).1 R, R]
  obtain ⟨r, hr⟩ := R'
  exact good5_avoids (fl_inj hs hp) G B.level B.lt (Or.inl (low j ja jb).ne') (FourRise.ratPt_of B.lt C' (by rw [la, flip_one']; exact lX) hr)

/-- **A step from the circle over the ends**, with somebody in sight off it, for every choice. -/
theorem sixGoalAnyStart_big (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : s j = 1 ∨ s j = -1) (je : j ≠ e) (jf : j ≠ f) (se : SeesOpaque p j e) (sf : SeesOpaque p j f)
    (C : OnCirc (p e) (p f) (p j)) (we : w ≠ e) (wf : w ≠ f) (wj : w ≠ j) (sw : SeesOpaque p j w) (nw : ¬ OnCirc (p e) (p f) (p w)) (hm : step5 χ n m col τ s p j ≠ p j) :
    step5 χ n m col τ s p j 1 < p e 1 ∧ SixGoalAnyStartStep m p e f j (step5 χ n m col τ s p j) := by
  obtain ⟨a, b, hAB, B, -⟩ := fiveQuiet_base H hs
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip hs p j i
  have lt := B.lt
  simp only [flip_zero'] at lt
  rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at B lt
  · have hr := (mid5_sees (col := col) (χ := χ) B jf je ((sv f).2 sf) ((sv e).2 se)).1
    obtain ⟨-, L, T⟩ := sixGoalAnyStart_place (τ := τ) hχ hp hs ⟨jf.symm, sf⟩ ⟨je.symm, se⟩ lt H.lev (by rw [H.lev]; exact H.low j je jf) ((fiveEndlessRun_circ_swap H.lev.symm).1 C) wj sw wf we (by rw [H.lev]; exact H.low w we wf)
      (fun h => nw ((fiveEndlessRun_circ_swap H.lev.symm).2 h)) hr hm
    exact ⟨by rw [← H.lev]; exact L, T.swap H.lev⟩
  · have hr := (mid5_sees (col := col) (χ := χ) B je jf ((sv e).2 se) ((sv f).2 sf)).1
    exact (sixGoalAnyStart_place (τ := τ) hχ hp hs ⟨je.symm, se⟩ ⟨jf.symm, sf⟩ lt H.lev.symm (H.low j je jf) C wj sw we wf (H.low w we wf) nw hr hm).2

/-- **A step from the circle over the two robots `a`, `b` that are the ends of the view**, with somebody in sight off it, for every choice. -/
theorem sixGoalAnyStart_view (hχ : Chooser χ) (hp : Function.Injective p) (hs : s z = 1 ∨ s z = -1) (sa : a ≠ z ∧ SeesOpaque p z a) (sb : b ≠ z ∧ SeesOpaque p z b)
    (ca : s z * p a 0 < s z * p z 0) (cb : s z * p z 0 < s z * p b 0) (lab : p a 1 = p b 1)
    (oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ y = a) (ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ y = b)
    (low : p z 1 < p a 1) (C : OnCirc (p a) (p b) (p z)) (wz : w ≠ z) (sw : SeesOpaque p z w) (wa : w ≠ a) (wb : w ≠ b) (lw : p w 1 < p a 1) (nw : ¬ OnCirc (p a) (p b) (p w)) (hm : step5 χ n m col τ s p z ≠ p z) :
    Good5 ((globalView col (fl (s z) p) z).image Prod.fst) (fl (s z) p z) (Program.flip (s z) (step5 χ n m col τ s p z)) ∧ step5 χ n m col τ s p z 1 < p a 1 ∧ SixGoalAnyStartStep m p a b z (step5 χ n m col τ s p z) := by
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip hs p z i
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have eL : leftEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p a := InnerPoint.leftEnd_eq (mem a sa.1 sa.2) fun y hy hne => by
    obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 hy
    simp only [flip_zero']
    exact (oa i i1 ((sv i).1 i2)).resolve_right fun h => hne (by rw [h])
  have eR : rightEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p b := InnerPoint.rightEnd_eq (mem b sb.1 sb.2) fun y hy hne => by
    obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 hy
    simp only [flip_zero']
    exact (ob i i1 ((sv i).1 i2)).resolve_right fun h => hne (by rw [h])
  have hT : ¬ (LeftTerm (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ∨ RightTerm (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst)) := by
    rintro (h | h)
    · have := h _ (mem a sa.1 sa.2)
      simp only [flip_zero'] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
    · have := h _ (mem b sb.1 sb.2)
      simp only [flip_zero'] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
  exact sixGoalAnyStart_place (τ := τ) hχ hp hs sa sb (ca.trans cb) lab low C wz sw wa wb lw nw (by unfold rule5By; rw [ite_eq_right hT, eL, eR]) hm

end Plane

/-! ## A way in -/

section WayIn

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k u v w z : Fin n}

/-- **A robot of the circle over the ends rests or goes up along this circle to an irrational place**, for every choice, if it sees a robot off the circle that is more than `1 - 1 / m` radii from the centre. -/
theorem sixGoalAnyStart_stay (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j)) (we : w ≠ e) (wf : w ≠ f) (wj : w ≠ j)
    (sw : SeesOpaque p j w) (nw : ¬ OnCirc (p e) (p f) (p w))
    (far : 2 ≤ m → FiveSingleBlindRat (p e) (p f) (p j) → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → ((1 - 1 / m) * radius (p e) (p f)) ^ 2 < (p w 0 - midX (p e) (p f)) ^ 2 + (p w 1 - p e 1) ^ 2)
    (qu : step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j))) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧
      ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p j) ∧ p j 1 < step5 χ n m col τ s p j 1) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  obtain ⟨se, sf, M⟩ := qu.resolve_left hm
  obtain ⟨-, T⟩ := sixGoalAnyStart_big (τ := τ) hχ hp H (hs j) je jf se sf C we wf wj sw nw hm
  rcases T with ⟨h1, h2, -⟩ | ⟨h1, h2, h3, -⟩
  · exact Or.inr ⟨se, sf, M, h1, M.rat h1, h2⟩
  exfalso
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast h1
  have hR : 0 < radius (p e) (p f) := by rw [sixGoalAnyStart_rad H.ho H.lt]; linarith [H.lt]
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  obtain ⟨-, -, -, K⟩ := M.kind.resolve_left fun h => h.1 C
  rcases K with R | ⟨u, uj, su, ou, -⟩
  · exact absurd (h3 w wj sw (H.low w we wf) nw) (not_le.2 (far h1 R h2))
  · have h4 := h3 u uj su (H.low u (fun h => ou (by rw [h]; exact le_of_eq ce)) fun h => ou (by rw [h]; exact le_of_eq cf)) fun h => ou (le_of_eq h)
    refine ou (h4.trans (pow_le_pow_left₀ (mul_nonneg ?_ hR.le) (mul_le_of_le_one_left hR.le ?_) 2))
    · have : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have : (0 : ℝ) < 1 / m := by positivity
      linarith

/-- An outside robot is more than `1 - 1 / m` radii from the centre. -/
theorem sixGoalAnyStart_far (H : Pair o p e f) (out : ¬ InDisc (p e) (p f) (p w)) (m2 : 2 ≤ m) : ((1 - 1 / m) * radius (p e) (p f)) ^ 2 < (p w 0 - midX (p e) (p f)) ^ 2 + (p w 1 - p e 1) ^ 2 := by
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have hR : 0 < radius (p e) (p f) := by rw [sixGoalAnyStart_rad H.ho H.lt]; linarith [H.lt]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (mul_nonneg ?_ hR.le) (mul_le_of_le_one_left hR.le ?_) 2) (not_le.1 out)
  · have : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · have : (0 : ℝ) < 1 / m := by positivity
    linarith

/-- **Who sees an outside robot and an end** rests or goes to an irrational place of the circle, for every choice, if it has no reason to sink when it is strictly inside. -/
theorem sixGoalAnyStart_seesOut (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (uj : u ≠ j) (ui : u ≠ e ∧ u ≠ f)
    (su : SeesOpaque p j u) (ou : ¬ InDisc (p e) (p f) (p u)) (nr : SixGoalReturnsLoose p e f j → ¬ FiveQuietReason p j) :
    step5 χ n m col τ s p j = p j ∨ (InDisc (p e) (p f) (p j) ∧ SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧
      ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p j) ∧ (OnCirc (p e) (p f) (p j) → p j 1 < step5 χ n m col τ s p j 1)) := by
  have qu := sixGoalSecond_quiet (m := m) (col := col) (τ := τ) hχ hp H hs je jf so uj ui su ou
  by_cases C : OnCirc (p e) (p f) (p j)
  · refine (sixGoalAnyStart_stay hχ hp H hs je jf C ui.1 ui.2 uj su (fun h => ou (le_of_eq h)) (fun m2 _ _ => sixGoalAnyStart_far H ou m2) qu).imp id ?_
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨le_of_eq C, h1, h2, h3, h4, h5, fun _ => h6⟩
  · refine qu.imp id ?_
    rintro ⟨h1, h2, M⟩
    have h4 : OnCirc (p e) (p f) (step5 χ n m col τ s p j) := by
      rcases M.kind with ⟨-, -, h | ⟨R, -⟩⟩ | ⟨h, -⟩
      exacts [h, absurd R (nr ⟨⟨je, jf⟩, M.disc, C⟩), absurd h C]
    exact ⟨M.disc, h1, h2, M, h4, M.rat h4, fun h => absurd h C⟩

/-- The order of a shape as a `Line`, with one colour for all robots: the lemmas on `Line` that do not speak of a round can then be used for all colours. -/
theorem sixGoalAnyStart_line {y : P} (Q : SixGoalSecondShape o p e f z g h k y) : SixGoalComeBackLine (fun _ => (0 : Fin 1)) o p e f k z h g :=
  ⟨Q.pair, Q.ci, Q.zi, Q.bi, Q.ai, fun i h1 h2 => by have := Q.all i h1 h2; clear * - this; tauto, Q.c1, Q.c2, Q.c3, Or.inl (Or.inr fun _ _ => rfl), Or.inl (Or.inr fun _ _ => rfl)⟩

/-- **The step of a way in**, for every choice and all colours: it ends lower than `g` and `k`, on no rational place of the circle over the ends, and it is a slide up along the circle over `k` and `g` or a dive there. -/
theorem sixGoalAnyStart_wayStep (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z)
    (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) :
    step5 χ n m col τ s p z 1 < p g 1 ∧ (OnCirc (p e) (p f) (step5 χ n m col τ s p z) → ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p z)) ∧ SixGoalAnyStartStep m p k g z (step5 χ n m col τ s p z) ∧
      ∀ v, v ≠ z → SeesOpaque p z v → v = k ∨ v = g ∨ v = h := by
  have S := sixGoalAnyStart_line Q
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into
  have sk := StageInside.sees_symm (S.kz hp)
  have lo := S.pair.low z S.zi.1 S.zi.2
  have lev := S.pair.lev
  have nh : ¬ OnCirc (p k) (p g) (p h) := by
    obtain ⟨x1, x2⟩ := S.pair.strict S.zi.1 S.zi.2
    obtain ⟨t, t0, -, a0, a1⟩ := sixGoalCircle_betweenOf (p := p) (o := -o) (i := z) (l := k) (j := f) (by have := Q.tf; unfold turn at this ⊢; linarith) (by linarith) (by linarith [(S.pair.strict S.ki.1 S.ki.2).1])
    obtain ⟨t', t0', -, b0, b1⟩ := sixGoalCircle_betweenOf (p := p) (o := o) (i := z) (l := h) (j := e) (by have := Q.te; unfold turn at this ⊢; linarith) (by linarith) (S.pair.strict S.hi.1 S.hi.2).2
    exact sixGoalInside_loose lev (by rw [lev]; exact lo) (by rw [mul_comm]; exact sixGoalInside_opp S.pair S.zi.1 S.zi.2) t0 a0 a1 t0' b0 b1 Q.lev.symm (by rw [← Q.lev]; exact Q.hl)
      (fun h => Q.out ((fiveQuiet_disc_swap lev).1 h)) ((fiveEndlessRun_circ_swap Q.lev).1 C)
  have nh' : ¬ OnCirc (p g) (p k) (p h) := fun h => nh ((fiveEndlessRun_circ_swap Q.lev).1 h)
  obtain ⟨na, nb⟩ := Q.toSixGoalInsideBase.blind hχ hp hs hm
  have all : ∀ v, v ≠ z → SeesOpaque p z v → v = g ∨ v = h ∨ v = k := fun v vz sv => (Q.all v (fun h => na (h ▸ sv)) fun h => nb (h ▸ sv)).resolve_left vz
  have lk : ∀ v, v ≠ z → SeesOpaque p z v → o * p k 0 < o * p v 0 ∨ v = k := fun v vz sv => by
    rcases all v vz sv with rfl | rfl | rfl
    exacts [Or.inl (by linarith), Or.inl (by linarith), Or.inr rfl]
  have lg : ∀ v, v ≠ z → SeesOpaque p z v → o * p v 0 < o * p g 0 ∨ v = g := fun v vz sv => by
    rcases all v vz sv with rfl | rfl | rfl
    exacts [Or.inr rfl, Or.inl (by linarith), Or.inl (by linarith)]
  have low : p z 1 < p g 1 := Q.zl.trans Q.hl
  have hz := (sixGoalComeBack_ne c2).symm
  have hk := (sixGoalComeBack_ne (c1.trans c2)).symm
  have hg := sixGoalComeBack_ne c3
  have so : s z = o ∨ s z = -o := by rcases hs z with h | h <;> rcases S.pair.ho with h' | h' <;> rw [h, h'] <;> norm_num
  have fin : ∀ v, v ≠ z → SeesOpaque p z v → v = k ∨ v = g ∨ v = h := fun v h1 h2 => by have := all v h1 h2; clear * - this; tauto
  rcases so with e1 | e1
  · obtain ⟨G, L, T⟩ := sixGoalAnyStart_view (τ := τ) hχ hp (hs z) ⟨Q.cz, sk⟩ ⟨Q.az, Q.sg⟩ (by rw [e1]; exact c1) (by rw [e1]; linarith) Q.lev.symm (fun v h1 h2 => by rw [e1]; exact lk v h1 h2)
        (fun v h1 h2 => by rw [e1]; exact lg v h1 h2) (by rw [← Q.lev]; exact low) ((fiveEndlessRun_circ_swap Q.lev).1 C) hz (S.zh hp) hk hg (by rw [← Q.lev]; exact Q.hl) nh hm
    rw [← Q.lev] at L
    exact ⟨L, sixGoalAnyStart_irr hp (hs z) Q.pair Q.zi.1 Q.zi.2 G (L.trans (Q.pair.low g Q.ai.1 Q.ai.2)), T, fin⟩
  · obtain ⟨G, L, T⟩ := sixGoalAnyStart_view (τ := τ) hχ hp (hs z) ⟨Q.az, Q.sg⟩ ⟨Q.cz, sk⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) Q.lev (fun v h1 h2 => by rw [e1]; exact (lg v h1 h2).imp (fun h => by linarith) id)
        (fun v h1 h2 => by rw [e1]; exact (lk v h1 h2).imp (fun h => by linarith) id) low C hz (S.zh hp) hg hk Q.hl nh' hm
    exact ⟨L, sixGoalAnyStart_irr hp (hs z) Q.pair Q.zi.1 Q.zi.2 G (L.trans (Q.pair.low g Q.ai.1 Q.ai.2)), T.swap Q.lev, fin⟩

/-- **After a way in the newcomer is deep below every robot of the middle of the circle that rests.** -/
theorem sixGoalAnyStart_newDeep {y X : P} (Q : SixGoalSecondShape o p e f z g h k y) (hp : Function.Injective p) (C : OnCirc (p k) (p g) (p z)) (T : SixGoalAnyStartStep m p k g z X) (lX : X 1 < p g 1)
    (nk : ¬ SixGoalReturnsLoose p e f k) (m2 : 2 ≤ m) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (Cj : OnCirc (p e) (p f) (p j)) (hj : |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f)) :
    (1 - 1 / m) * radius (p e) (p f) < p e 1 - X 1 := by
  have S := sixGoalAnyStart_line Q
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have ho := Q.pair.ho
  have lt := Q.pair.lt
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have w0 : (0 : ℝ) < 4 / 5 / m := by positivity
  have w1 : (4 : ℝ) / 5 / m ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have wm : (1 : ℝ) - 5 / 4 * (4 / 5 / m) = 1 - 1 / m := by field_simp
  have eR := sixGoalAnyStart_rad (A := p e) (B := p f) ho lt
  have hR : 0 < radius (p e) (p f) := by rw [eR]; linarith
  have lj := Q.pair.low j je jf
  have Fl : (1 - 1 / m) * radius (p e) (p f) < p e 1 - p j 1 := by
    rw [← wm]
    exact sixGoalAnyStart_flat w0 w1 (H := p j 0 - midX (p e) (p f)) (by unfold OnCirc at Cj; linear_combination Cj) (by linarith) hj
  have above : j = g ∨ j = h ∨ j = k := (Q.all j je jf).resolve_left jz
  rcases above with rfl | rfl | rfl
  · linarith
  swap
  · have := Q.lev; linarith
  rcases T with ⟨-, -, q⟩ | ⟨-, hz, -⟩
  · refine Fl.trans (sixGoalAnyStart_under (E := o * p e 0 - (o * p e 0 + o * p f 0) / 2) (H := o * p j 0 - (o * p e 0 + o * p f 0) / 2) (Z := o * p z 0 - (o * p e 0 + o * p f 0) / 2) (Y := p e 1 - p z 1) (R := radius (p e) (p f)) (w := 4 / 5 / m)
      hR w1 (by rw [eR]; ring) ?_ (by linarith) (by rw [← sixGoalAnyStart_midAbs ho]; exact hj) (mul_pos (by have := (Q.pair.strict je jf).2; linarith) (by linarith)) ?_ ?_)
    · unfold OnCirc at Cj; rw [sixGoalAnyStart_midSq ho] at Cj; linear_combination Cj
    · have := Q.te; unfold turn at this; linear_combination o * this
    · have h1 := q j jz (S.zh hp)
      have o2 : o ^ 2 = 1 := by rcases ho with h | h <;> rw [h] <;> norm_num
      have h2 : (o * p z 0 - (o * p e 0 + o * p f 0) / 2 - (o * p j 0 - (o * p e 0 + o * p f 0) / 2)) ^ 2 = (p j 0 - p z 0) ^ 2 := by linear_combination (p j 0 - p z 0) ^ 2 * o2
      rw [h2]; linear_combination h1
  · have eg := sixGoalAnyStart_rad (A := p g) (B := p k) ho (by linarith)
    have er : radius (p k) (p g) = radius (p g) (p k) := by unfold radius; rw [abs_sub_comm]
    have lk := Q.pair.low k Q.ci.1 Q.ci.2
    have lev := Q.pair.lev
    have h1 := sixGoalAnyStart_level (F := o * p f 0) (K := o * p k 0) (Z := o * p z 0) (G := o * p g 0) (D := p e 1 - p k 1) (Y := p e 1 - p z 1) (w := 4 / 5 / m) hR w0 w1 (Q.pair.strict Q.ci.1 Q.ci.2).1 c1 (by linarith) (by linarith) ?_ ?_ ?_ ?_
    · have h2 : (1 - 1 / (m : ℝ)) ≤ 1 - 4 / 5 / m := by
        have : (4 : ℝ) / 5 / m = 4 / 5 * (1 / m) := by ring
        have : (0 : ℝ) < 1 / m := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right h2 hR.le
      have := Q.lev
      linarith
    · have h3 : radius (p e) (p f) ^ 2 ≤ (p k 0 - midX (p e) (p f)) ^ 2 + (p k 1 - p e 1) ^ 2 := by
        by_contra h
        exact nk ⟨Q.ci, (not_le.1 h).le, fun h' => h (le_of_eq h'.symm)⟩
      rw [sixGoalAnyStart_midSq ho, eR] at h3
      rw [eR]; linear_combination h3
    · have := Q.tf; unfold turn at this; rw [lev] at this; linear_combination (-o) * this
    · unfold OnCirc at C; rw [sixGoalAnyStart_midSq ho, er, eg] at C; linear_combination C
    · rw [sixGoalAnyStart_midAbs ho, er, eg] at hz; exact hz

/-- **The two robots over which `z` comes in are not both on the circle.** -/
theorem sixGoalAnyStart_notBoth {y X : P} (Q : SixGoalSecondShape o p e f z g h k y) (C : OnCirc (p k) (p g) (p z)) (T : SixGoalAnyStartStep m p k g z X) (lX : X 1 < p g 1)
    (all : ∀ v, v ≠ z → SeesOpaque p z v → v = k ∨ v = g ∨ v = h) (into : InDisc (p e) (p f) X) (Ck : OnCirc (p e) (p f) (p k)) (Cg : OnCirc (p e) (p f) (p g)) : False := by
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  have ho := Q.pair.ho
  have lt := Q.pair.lt
  have eR := sixGoalAnyStart_rad (A := p e) (B := p f) ho lt
  have eg := sixGoalAnyStart_rad (A := p g) (B := p k) ho (by linarith)
  have er : radius (p k) (p g) = radius (p g) (p k) := by unfold radius; rw [abs_sub_comm]
  have lk := Q.pair.low k Q.ci.1 Q.ci.2
  have lev := Q.lev
  have x1 := (Q.pair.strict Q.ci.1 Q.ci.2).1
  obtain ⟨M, hM⟩ : ∃ M, M = (o * p e 0 + o * p f 0) / 2 := ⟨_, rfl⟩
  unfold OnCirc at Ck Cg C
  unfold InDisc at into
  rw [sixGoalAnyStart_midSq ho, ← hM] at Ck Cg into
  rw [sixGoalAnyStart_midSq ho, er] at C
  have sym : o * p k 0 + o * p g 0 = 2 * M := by
    have h1 : (o * p g 0 - o * p k 0) * (o * p k 0 + o * p g 0 - 2 * M) = 0 := by rw [lev] at Cg; linear_combination Cg - Ck
    have := (mul_eq_zero.1 h1).resolve_left (by linarith)
    linarith
  have rk : radius (p g) (p k) = M - o * p k 0 := by rw [eg]; linarith
  have key : ∀ t : ℝ, 0 ≤ t → (o * X 0 - M) ^ 2 + (X 1 - p k 1) ^ 2 = (t * radius (p g) (p k)) ^ 2 → 1 ≤ t → False := fun t t0 h1 h2 => by
    have h3 : (1 * radius (p g) (p k)) ^ 2 ≤ (t * radius (p g) (p k)) ^ 2 := pow_le_pow_left₀ (by rw [eg]; linarith) (mul_le_mul_of_nonneg_right h2 (by rw [eg]; linarith)) 2
    rw [rk] at h1 h3
    have : 0 < (p e 1 - p k 1) * (p k 1 - X 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  rcases T with ⟨h1, -⟩ | ⟨m2, hz, -, t, h1, h2, h3⟩
  · unfold OnCirc at h1
    rw [sixGoalAnyStart_midSq ho, er, show (o * p k 0 + o * p g 0) / 2 = M by linarith] at h1
    exact key 1 zero_le_one (by rw [h1]; ring) le_rfl
  · have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
    have w1 : (4 : ℝ) / 5 / m ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    have r0 : 0 < radius (p g) (p k) := by rw [eg]; linarith
    rw [sixGoalAnyStart_midSq ho, er, show (o * p k 0 + o * p g 0) / 2 = M by linarith] at h1
    rw [show (o * p k 0 + o * p g 0) / 2 = M by linarith] at C
    rw [sixGoalAnyStart_midAbs ho, er, show (o * p k 0 + o * p g 0) / 2 = M by linarith] at hz
    rw [er] at h2
    refine absurd into (not_le.2 ?_)
    have h4 := sixGoalAnyStart_landsOut (R := radius (p e) (p f)) (r := radius (p g) (p k)) (D := p e 1 - p k 1) (Z := o * p z 0 - M) (Y := p e 1 - p z 1) (X := o * X 0 - M) (V := p e 1 - X 1) (t := t) r0 (by linarith)
      (by rw [rk, eR]; linarith) (by rw [← Ck, rk]; ring) ?_ (by rw [rk]; linarith) (by linear_combination C) (hz.trans_le (mul_le_mul_of_nonneg_right w1 r0.le)) (by linear_combination h1) (h3 h all) ?_ (by linarith)
    · linear_combination h4
    · have := Q.tf; unfold turn at this; rw [Q.pair.lev] at this
      have h5 : radius (p e) (p f) = M - o * p f 0 := by rw [eR, hM]; ring
      rw [rk, h5]; linear_combination (-o) * this
    · have h6 : |o * X 0 - M - (o * p z 0 - M)| = |X 0 - p z 0| := by
        rw [show o * X 0 - M - (o * p z 0 - M) = o * (X 0 - p z 0) by ring, abs_mul]
        rcases ho with h | h <;> rw [h] <;> norm_num
      rw [h6]
      refine h2.trans (div_le_div_of_nonneg_left r0.le (by norm_num) (by linarith))

end WayIn

/-! ## The state after a way in -/

section Low

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k u v w z : Fin n}

/-- **The state after a way in, for all colours**: `SixGoalComeBackLow` without a condition on the colours (there it is only in the two fields that say `Firm`; here they are empty, by one colour for all robots); an outer robot is outside
the disc; and whoever is strictly inside is deeper than `1 - 1 / m` radii if somebody rests on a rational place of the middle of the circle. -/
structure SixGoalAnyStartLow (m : ℕ) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop extends SixGoalComeBackLow (fun _ => (0 : Fin 1)) o p e f k z h g where
  out : ¬ InDisc (p e) (p f) (p k) ∨ ¬ InDisc (p e) (p f) (p g)
  deep : 2 ≤ m → ∀ v, SixGoalReturnsLoose p e f v → ∀ j, j ≠ e → j ≠ f → OnCirc (p e) (p f) (p j) → FiveSingleBlindRat (p e) (p f) (p j) → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) →
    (1 - 1 / m) * radius (p e) (p f) < p e 1 - p v 1

/-- **From a way in to Low**, for every choice and all colours; before the round the outer robots `k`, `g` are not strictly inside, and what is asked of `h` is empty if nobody is strictly inside. -/
theorem sixGoalAnyStart_wayIn (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (nk : ¬ SixGoalReturnsLoose p e f k) (ng : ¬ SixGoalReturnsLoose p e f g) (nr : SixGoalReturnsLoose p e f h → ¬ FiveQuietReason p h) (lh : SixGoalReturnsLoose p e f h → p h 1 ≠ p g 1)
    (dp : 2 ≤ m → SixGoalReturnsLoose p e f h → ∀ j, j ≠ e → j ≠ f → OnCirc (p e) (p f) (p j) → FiveSingleBlindRat (p e) (p f) (p j) → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) →
      (1 - 1 / m) * radius (p e) (p f) < p e 1 - p h 1)
    (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (into : InDisc (p e) (p f) (q z)) : SixGoalAnyStartLow m o q e f k z h g := by
  have S := sixGoalAnyStart_line Q
  have into' := into
  rw [es] at into'
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => Q.out (by rw [h] at into'; exact into')
  obtain ⟨o1, o2, o3⟩ := sixGoalReturns_order Q hχ hp hs es
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into'
  have C := (fiveEndlessRun_circ_swap Q.lev).1 C
  obtain ⟨L, I, T, all⟩ := sixGoalAnyStart_wayStep Q hχ hp hs hm into'
  rw [← es] at L I T
  have mv : ∀ j, j ≠ e → j ≠ f → j ≠ z → (SixGoalReturnsLoose p e f j → ¬ FiveQuietReason p j) → q j = p j ∨ (InDisc (p e) (p f) (p j) ∧ SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j) ∧
      OnCirc (p e) (p f) (q j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q j) ∧ (OnCirc (p e) (p f) (p j) → p j 1 < q j 1)) := fun j je jf jz nr => by
    obtain ⟨sz, so⟩ := sixGoalReturns_seers Q hp je jf jz
    rw [es]
    exact sixGoalAnyStart_seesOut hχ hp Q.pair hs je jf so jz.symm Q.zi sz Q.out nr
  have mk := mv k Q.ci.1 Q.ci.2 Q.cz fun h => absurd h nk
  have mg := mv g Q.ai.1 Q.ai.2 Q.az fun h => absurd h ng
  have mh := mv h Q.bi.1 Q.bi.2 Q.bz nr
  have on : ∀ {j}, j ≠ e → j ≠ f → ¬ SixGoalReturnsLoose p e f j → InDisc (p e) (p f) (p j) → OnCirc (p e) (p f) (p j) := fun je jf nl D => by
    by_contra h; exact nl ⟨⟨je, jf⟩, D, h⟩
  have lo : ∀ v, SixGoalReturnsLoose q e f v → v = z ∨ (v = h ∧ q h = p h ∧ SixGoalReturnsLoose p e f h) := fun v ⟨vi, L1, L2⟩ => by
    rw [ee, ef] at L1 L2
    rcases Q.all v vi.1 vi.2 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases mg with r | r
      · rw [r] at L1 L2; exact absurd ⟨vi, L1, L2⟩ ng
      · exact absurd r.2.2.2.2.1 L2
    · rcases mh with r | r
      · refine Or.inr ⟨rfl, r, ?_⟩; rw [r] at L1 L2; exact ⟨vi, L1, L2⟩
      · exact absurd r.2.2.2.2.1 L2
    · rcases mk with r | r
      · rw [r] at L1 L2; exact absurd ⟨vi, L1, L2⟩ nk
      · exact absurd r.2.2.2.2.1 L2
  have kz := Q.cz; have gz := Q.az; have hz := Q.bz
  refine ⟨⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, o1, o2, o3, Or.inl (Or.inr fun _ _ => rfl), Or.inl (Or.inr fun _ _ => rfl)⟩, fun l => ?_, fun l => ?_, fun _ => ?_, fun l => ?_⟩, ?_, ?_⟩
  · rcases lo k l with h | ⟨h, -⟩
    exacts [kz h, Q.bc h.symm]
  · rcases lo g l with h | ⟨h, -⟩
    exacts [gz h, Q.ab h]
  · have : p k 1 ≤ q k 1 := by
      rcases mk with r | r
      · rw [r]
      · exact (r.2.2.2.2.2.2 (on Q.ci.1 Q.ci.2 nk r.1)).le
    have := Q.lev
    exact (show q z 1 < q k 1 by linarith).ne
  · obtain ⟨-, r, l'⟩ := (lo h l).resolve_left hz
    rw [r]
    rcases mg with r' | r'
    · rw [r']; exact lh l'
    · exact r'.2.2.2.1.lev h Q.ab.symm (S.swap.kz hp)
  · rw [ee, ef]
    by_cases Dk : InDisc (p e) (p f) (p k)
    swap
    · left; rw [mk.resolve_right fun r => Dk r.1]; exact Dk
    by_cases Dg : InDisc (p e) (p f) (p g)
    swap
    · right; rw [mg.resolve_right fun r => Dg r.1]; exact Dg
    exact (sixGoalAnyStart_notBoth Q C T L all into (on Q.ci.1 Q.ci.2 nk Dk) (on Q.ai.1 Q.ai.2 ng Dg)).elim
  · intro m2 v l j je jf Cj Rj hj
    rw [ee, ef] at Cj Rj hj ⊢
    by_cases jz : j = z
    · rw [jz] at Cj Rj; exact absurd Rj (I Cj)
    have rj : q j = p j := by
      have : q j = p j ∨ ¬ FiveSingleBlindRat (p e) (p f) (q j) := by
        rcases (Q.all j je jf).resolve_left jz with rfl | rfl | rfl
        exacts [mg.imp id fun r => r.2.2.2.2.2.1, mh.imp id fun r => r.2.2.2.2.2.1, mk.imp id fun r => r.2.2.2.2.2.1]
      exact this.resolve_right fun h => h Rj
    rw [rj] at Cj Rj hj
    rcases lo v l with rfl | ⟨rfl, r, l'⟩
    · exact sixGoalAnyStart_newDeep Q hp C T L nk m2 je jf jz Cj hj
    · rw [r]; exact dp m2 l' j je jf Cj Rj hj

namespace SixGoalAnyStartLow

theorem swap (S : SixGoalAnyStartLow m o p e f k z h g) : SixGoalAnyStartLow m (-o) p f e g h z k := by
  have lev := S.pair.lev
  have d := fun y => fiveQuiet_disc_swap (y := y) lev
  have hm : midX (p f) (p e) = midX (p e) (p f) := by unfold midX; ring
  have hr : radius (p f) (p e) = radius (p e) (p f) := by unfold radius; rw [abs_sub_comm]
  refine ⟨S.toSixGoalComeBackLow.swap, S.out.symm.imp (fun h h' => h ((d _).1 h')) fun h h' => h ((d _).1 h'), fun m2 v l j jf je Cj Rj hj => ?_⟩
  rw [hm, hr] at hj
  rw [hr, lev]
  exact S.deep m2 v (sixGoalComeBack_looseSwap (Pair.swap S.pair) l) j je jf ((fiveEndlessRun_circ_swap lev).1 Cj) ((fiveQuiet_rat_swap lev).1 Rj) hj

variable (S : SixGoalAnyStartLow m o p e f k z h g)
include S

/-- **From Low nobody leaves the disc**, for every choice and all colours. -/
theorem noExit (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) :
    InDisc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_contra out
  obtain ⟨-, L, -, R⟩ := sixGoalReturns_exitSees hχ hp S.pair hs je jf (S.row.seesEnd hp je jf D) D out
  rcases S.all j je jf with e1 | e1 | e1 | e1 <;> rw [e1] at L R
  · exact S.nk L
  · exact S.noReason L R
  · exact S.toSixGoalComeBackLow.swap.noReason (sixGoalComeBack_looseSwap S.pair L) R
  · exact S.ng L

/-- **Nobody dives in Low**: a robot of the circle rests, or goes up along the circle to an irrational place. -/
theorem circ (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j)) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧
      ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p j) ∧ p j 1 < step5 χ n m col τ s p j 1) := by
  obtain ⟨w, hw, wj, sw⟩ := sixGoalReturns_seesLoose hp S.pair (le_of_eq C) hv fun h => hv.2.2 (by rw [h]; exact C)
  refine sixGoalAnyStart_stay hχ hp S.pair hs je jf C hw.1.1 hw.1.2 wj sw hw.2.2 (fun m2 R hj => ?_) (sixGoalReturns_quiet hχ hp S.pair hs je jf (S.row.seesEnd hp je jf (le_of_eq C)) hv)
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have h1 := S.deep m2 w hw j je jf C R hj
  have hR : 0 < radius (p e) (p f) := by rw [sixGoalAnyStart_rad S.pair.ho S.pair.lt]; linarith [S.pair.lt]
  have h2 : (0 : ℝ) ≤ 1 - 1 / m := by
    have : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have := pow_lt_pow_left₀ h1 (mul_nonneg h2 hR.le) two_ne_zero
  nlinarith [sq_nonneg (p w 0 - midX (p e) (p f))]

/-- The outer robot rests, or goes from the circle to an irrational place of the circle. -/
theorem kMove (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p k = p k ∨ (InDisc (p e) (p f) (p k) ∧ FiveQuietMove p e f k (step5 χ n m col τ s p k) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p k) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p k)) := by
  by_cases D : InDisc (p e) (p f) (p k)
  · have C : OnCirc (p e) (p f) (p k) := by by_contra h; exact S.nk ⟨S.ki, D, h⟩
    exact (S.circ hχ hp hs hv S.ki.1 S.ki.2 C).imp id fun h => ⟨D, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · exact Or.inl (sixGoalSecond_rests hχ hp S.pair hs S.ki.1 S.ki.2 (Or.inr (S.kf hp)) D)

/-- **The shape of a move of `z` outside the disc** has the order of the columns, for all colours. -/
theorem shape (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (out : ¬ InDisc (p e) (p f) (p z)) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) := 
  sixGoalComeBack_shape_of (S.base out) S.c1 S.c2 S.c3 S.all hχ hp hs hm

/-- The inner robot `z` rests, or goes to an irrational place of the circle, or is outside and makes a step of the shape. -/
theorem zMove (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p z = p z ∨ (FiveQuietMove p e f z (step5 χ n m col τ s p z) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p z) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p z)) ∨
      (¬ InDisc (p e) (p f) (p z) ∧ SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) := by
  by_cases D : InDisc (p e) (p f) (p z)
  swap
  · by_cases hm : step5 χ n m col τ s p z = p z
    · exact Or.inl hm
    · exact Or.inr (Or.inr ⟨D, S.shape hχ hp hs D hm⟩)
  by_cases C : OnCirc (p e) (p f) (p z)
  · exact (S.circ hχ hp hs hv S.zi.1 S.zi.2 C).imp id fun h => Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  refine (sixGoalReturns_quiet hχ hp S.pair hs S.zi.1 S.zi.2 (S.row.seesEnd hp S.zi.1 S.zi.2 D) hv).imp id fun ⟨_, _, M⟩ => Or.inl ?_
  have h4 : OnCirc (p e) (p f) (step5 χ n m col τ s p z) := by
    rcases M.kind with ⟨-, -, h | ⟨R, -⟩⟩ | ⟨h, -⟩
    exacts [h, absurd R (S.noReason ⟨S.zi, D, C⟩), absurd h C]
  exact ⟨M, h4, M.rat h4⟩

/-- Low stays if `z` comes in. -/
theorem nextIn (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f)
    (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (q z)) : SixGoalAnyStartLow m o q e f k z h g := by
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [es, h] at into; exact into)
  exact sixGoalAnyStart_wayIn (S.shape hχ hp hs out hm) hχ hp hs S.nk S.ng (fun L => S.toSixGoalComeBackLow.swap.noReason (sixGoalComeBack_looseSwap S.pair L)) S.lh (fun m2 l => S.deep m2 h l) es H ee ef into

/-- The level of `z`, if it does not come in. -/
theorem lzNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f)
    (nz : ¬ InDisc (p e) (p f) (p z) → ¬ InDisc (p e) (p f) (q z)) (L : SixGoalReturnsLoose q e f z) : q z 1 ≠ q k 1 := by
  obtain ⟨-, L1, L2⟩ := L
  rw [ee, ef] at L1 L2
  have mz := S.zMove (col := col) (τ := τ) hχ hp hs hv
  have mk := S.kMove (col := col) (τ := τ) hχ hp hs hv
  rw [← es] at mz mk
  rcases mz with r | ⟨-, C, -⟩ | ⟨h, -⟩
  · rw [r] at L1 L2 ⊢
    rcases mk with r' | r'
    · rw [r']; exact S.lz ⟨S.zi, L1, L2⟩
    · exact r'.2.1.lev z (sixGoalComeBack_ne S.c1).symm (S.kz hp)
  · exact absurd C L2
  · exact absurd L1 (nz h)

/-- **Low stays**, for every choice and all colours, in a round in which the ends rest and before which somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f)
    (ee : q e = p e) (ef : q f = p f) : SixGoalAnyStartLow m o q e f k z h g := by
  have lev := S.pair.lev
  have d := fun y => fiveQuiet_disc_swap (y := y) lev
  by_cases A : ¬ InDisc (p e) (p f) (p z) ∧ InDisc (p e) (p f) (q z)
  · exact S.nextIn hχ hp hs es H ee ef A.1 A.2
  by_cases B : ¬ InDisc (p e) (p f) (p h) ∧ InDisc (p e) (p f) (q h)
  · have := (S.swap.nextIn hχ hp hs es (Pair.swap H) ef ee (fun h => B.1 ((d _).1 h)) ((d _).2 B.2)).swap
    rw [neg_neg] at this; exact this
  have nz : ¬ InDisc (p e) (p f) (p z) → ¬ InDisc (p e) (p f) (q z) := fun h h' => A ⟨h, h'⟩
  have nh : ¬ InDisc (p e) (p f) (p h) → ¬ InDisc (p e) (p f) (q h) := fun h h' => B ⟨h, h'⟩
  have hv' := sixGoalComeBack_looseSwap S.pair hv
  have ho := S.pair.ho
  have c := fun y => fiveEndlessRun_circ_swap (Y := y) lev
  have r := fun y => fiveQuiet_rat_swap (y := y) lev
  have mz := S.zMove (col := col) (τ := τ) hχ hp hs hv
  have mk := S.kMove (col := col) (τ := τ) hχ hp hs hv
  have mh := S.swap.zMove (col := col) (τ := τ) hχ hp hs hv'
  have mg := S.swap.kMove (col := col) (τ := τ) hχ hp hs hv'
  rw [← es] at mz mk mh mg
  have Nk : SixGoalInsideNear p k (q k) := mk.imp id fun h => h.2.1.short
  have Ng : SixGoalInsideNear p g (q g) := mg.imp id fun h => h.2.1.short
  have Nz : SixGoalInsideNear p z (q z) := by rcases mz with h | h | h; exacts [Or.inl h, Or.inr h.1.short, Or.inr h.2.go.short]
  have Nh : SixGoalInsideNear p h (q h) := by rcases mh with h | h | h; exacts [Or.inl h, Or.inr h.1.short, Or.inr h.2.go.short]
  have mv : ∀ j, j ≠ e → j ≠ f → q j = p j ∨ (OnCirc (p e) (p f) (q j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q j)) ∨ ¬ InDisc (p e) (p f) (q j) := fun j je jf => by
    rcases S.all j je jf with rfl | rfl | rfl | rfl
    · exact mk.imp id fun h => Or.inl h.2.2
    · exact mz.imp id fun h => h.imp (fun h => h.2) fun h => nz h.1
    · exact mh.imp id fun h => h.imp (fun h => ⟨(c _).1 h.2.1, fun h' => h.2.2 ((r _).2 h')⟩) fun h => nh fun h' => h.1 ((d _).2 h')
    · exact mg.imp id fun h => Or.inl ⟨(c _).1 h.2.2.1, fun h' => h.2.2.2 ((r _).2 h')⟩
  have rest : ∀ j, SixGoalReturnsLoose q e f j → q j = p j ∧ SixGoalReturnsLoose p e f j := fun j ⟨ji, L1, L2⟩ => by
    rw [ee, ef] at L1 L2
    rcases mv j ji.1 ji.2 with h | h | h
    · refine ⟨h, ?_⟩; rw [h] at L1 L2; exact ⟨ji, L1, L2⟩
    · exact absurd h.1 L2
    · exact absurd L1 h
  refine ⟨⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, sixGoalInside_order ho Nk Nz S.c1, sixGoalInside_order ho Nz Nh S.c2, sixGoalInside_order ho Nh Ng S.c3, Or.inl (Or.inr fun _ _ => rfl), Or.inl (Or.inr fun _ _ => rfl)⟩,
    fun l => S.nk (rest k l).2, fun l => S.ng (rest g l).2, S.lzNext hχ hp hs hv es ee ef nz,
    fun l => S.swap.lzNext hχ hp hs hv' es ef ee (fun h h' => nh (fun h'' => h ((d _).2 h'')) ((d _).1 h')) (sixGoalComeBack_looseSwap H l)⟩, ?_, ?_⟩
  · rw [ee, ef]
    refine S.out.imp (fun h => ?_) fun h => ?_
    · rw [mk.resolve_right fun h' => h h'.1]; exact h
    · rw [mg.resolve_right fun h' => h ((d _).1 h'.1)]; exact h
  · intro m2 v l j je jf Cj Rj hj
    rw [ee, ef] at Cj Rj hj ⊢
    obtain ⟨e1, l'⟩ := rest v l
    have e2 : q j = p j := by
      rcases mv j je jf with h | h | h
      exacts [h, absurd Rj h.2, absurd (le_of_eq Cj) h]
    rw [e2] at Cj Rj hj
    rw [e1]; exact S.deep m2 v l' j je jf Cj Rj hj

end SixGoalAnyStartLow

end Low

/-! ## A dive with two robots outside -/

section Two

variable {n m : ℕ} {p0 p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {d e f i j l u v y z z' : Fin n} {w : ℝ}

/-- Of two robots only one is between the other and a third one. -/
theorem sixGoalAnyStart_oneBetween (hp : Function.Injective p) (ij : i ≠ j) (B : StageInside.Between p i l j) (B' : StageInside.Between p l i j) : False := by
  obtain ⟨t, t0, t1, a0, a1⟩ := B
  obtain ⟨r, r0, r1, b0, b1⟩ := B'
  have k : 0 < 1 - (1 - r) * (1 - t) := by nlinarith
  refine ij (hp (P_ext ?_ ?_))
  · have : (1 - (1 - r) * (1 - t)) * (p i 0 - p j 0) = 0 := by linear_combination b0 + (1 - r) * a0
    linarith [(mul_eq_zero.1 this).resolve_left k.ne']
  · have : (1 - (1 - r) * (1 - t)) * (p i 1 - p j 1) = 0 := by linear_combination b1 + (1 - r) * a1
    linarith [(mul_eq_zero.1 this).resolve_left k.ne']

theorem sixGoalAnyStart_betweenSymm (B : StageInside.Between p i l j) : StageInside.Between p j l i := by
  obtain ⟨t, t0, t1, a0, a1⟩ := B
  exact ⟨1 - t, by linarith, by linarith, by rw [a0]; ring, by rw [a1]; ring⟩

/-- **The round of a dive with two robots outside**: `d` and `y` are on the circle, nearer than `w` radii to the middle column, `z` and `z'` are outside, and `y` is between `d` and each of them; both are deeper than `1 - 5 w / 4` radii. -/
structure SixGoalAnyStartTwoBase (p0 : Config n) (e f d y z z' : Fin n) (w : ℝ) : Prop where
  pair : Pair (-1) p0 e f
  inj : Function.Injective p0
  di : d ≠ e ∧ d ≠ f
  yi : y ≠ e ∧ y ≠ f
  zi : z ≠ e ∧ z ≠ f
  zi' : z' ≠ e ∧ z' ≠ f
  dy : d ≠ y
  dz : d ≠ z
  dz' : d ≠ z'
  yz : y ≠ z
  yz' : y ≠ z'
  zz : z ≠ z'
  all : ∀ j, j ≠ e → j ≠ f → j = d ∨ j = y ∨ j = z ∨ j = z'
  cd : OnCirc (p0 e) (p0 f) (p0 d)
  cy : OnCirc (p0 e) (p0 f) (p0 y)
  oz : ¬ InDisc (p0 e) (p0 f) (p0 z)
  oz' : ¬ InDisc (p0 e) (p0 f) (p0 z')
  bz : StageInside.Between p0 d y z
  bz' : StageInside.Between p0 d y z'
  w0 : 0 < w
  w1 : w ≤ 2 / 5
  ud : |sixGoalComeBackU (p0 e) (p0 f) (p0 d)| < w
  uy : |sixGoalComeBackU (p0 e) (p0 f) (p0 y)| < w
  zv : 1 - 5 / 4 * w < sixGoalComeBackV (p0 e) (p0 f) (p0 z)
  zv' : 1 - 5 / 4 * w < sixGoalComeBackV (p0 e) (p0 f) (p0 z')

/-- **While the diver is strictly inside, with two robots outside**: the ends, `z` and `z'` have not moved; `d` is less deep than `1 - 5 w / 4` radii and in no other column; `y` is on the circle, at its old place, or on an irrational place on
which it hides `z` and `z'` from no end. -/
structure SixGoalAnyStartTwoIn (p0 p : Config n) (e f d y z z' : Fin n) (w : ℝ) : Prop where
  pair : Pair (-1) p e f
  ee : p e = p0 e
  ef : p f = p0 f
  hz : p z = p0 z
  hz' : p z' = p0 z'
  loose : SixGoalReturnsLoose p e f d
  dv : sixGoalComeBackV (p0 e) (p0 f) (p d) ≤ 1 - 5 / 4 * w
  du : |sixGoalComeBackU (p0 e) (p0 f) (p d)| ≤ 2 * w
  cy : p d 0 ≠ p y 0
  cz : p d 0 ≠ p z 0
  cz' : p d 0 ≠ p z' 0
  on : OnCirc (p0 e) (p0 f) (p y)
  ky : p y = p0 y ∨ (|sixGoalComeBackU (p0 e) (p0 f) (p y)| ≤ 2 * w ∧ ¬ FiveSingleBlindRat (p0 e) (p0 f) (p y) ∧ ∀ E u, E = e ∨ E = f → u = z ∨ u = z' → turn (p0 E) (p0 u) (p y) ≠ 0)

namespace SixGoalAnyStartTwoBase

theorem swap (B : SixGoalAnyStartTwoBase p0 e f d y z z' w) : SixGoalAnyStartTwoBase p0 e f d y z' z w :=
  ⟨B.pair, B.inj, B.di, B.yi, B.zi', B.zi, B.dy, B.dz', B.dz, B.yz', B.yz, B.zz.symm, fun j h1 h2 => by have := B.all j h1 h2; clear * - this; tauto, B.cd, B.cy, B.oz', B.oz, B.bz', B.bz, B.w0, B.w1, B.ud, B.uy, B.zv', B.zv⟩

variable (B : SixGoalAnyStartTwoBase p0 e f d y z z' w)
include B

theorem pos : 0 < radius (p0 e) (p0 f) := by
  rw [sixGoalAnyStart_rad B.pair.ho B.pair.lt]; linarith [B.pair.lt]

theorem colDY : p0 d 0 ≠ p0 y 0 := fun h => B.dy (B.inj (sixGoalUnseen_column B.cd B.cy (B.pair.low d B.di.1 B.di.2) (B.pair.low y B.yi.1 B.yi.2) h))

theorem colZY : p0 z 0 ≠ p0 y 0 := fun h => by
  obtain ⟨t, t0, t1, a0, -⟩ := B.bz
  have : (1 - t) * (p0 z 0 - p0 d 0) = 0 := by linear_combination h + a0
  have := (mul_eq_zero.1 this).resolve_left (by linarith)
  exact B.colDY (by linarith)

/-- **A short step of `y` along the circle does not end between `z` and an end.** -/
theorem unblocked {x : P} {E : Fin n} (hE : E = e ∨ E = f) (cx : OnCirc (p0 e) (p0 f) x) (lx : x 1 < p0 e 1) (sh : |x 0 - p0 y 0| < |p0 z 0 - p0 y 0| / 3) : turn (p0 E) (p0 z) x ≠ 0 := by
  intro h
  have hR := B.pos
  have eR := sixGoalAnyStart_rad B.pair.ho B.pair.lt
  have lev := B.pair.lev
  obtain ⟨t, t0, t1, a0, a1⟩ := B.bz
  obtain ⟨x1, x2⟩ := B.pair.strict B.zi.1 B.zi.2
  have uz : |sixGoalComeBackU (p0 e) (p0 f) (p0 z)| < 1 := by
    unfold sixGoalComeBackU
    rw [abs_div, abs_of_pos hR, div_lt_one hR, eR, abs_lt]; unfold midX; constructor <;> linarith
  obtain ⟨n1, n2⟩ := sixGoalAnyStart_unblocked (sixGoalComeBack_uvCirc hR B.cd) (sixGoalComeBack_uvCirc hR B.cy) (sixGoalComeBack_uvCirc hR cx) (sixGoalComeBack_uvLow hR (B.pair.low d B.di.1 B.di.2))
    (sixGoalComeBack_uvLow hR (B.pair.low y B.yi.1 B.yi.2)) (sixGoalComeBack_uvLow hR lx) (B.ud.trans_le B.w1) (B.uy.trans_le B.w1)
    (fun h => B.colDY (by unfold sixGoalComeBackU at h; have := (div_left_inj' hR.ne').1 h; linarith)) uz t0 t1 (by unfold sixGoalComeBackU; rw [a0]; ring) (V := sixGoalComeBackV (p0 e) (p0 f) (p0 z))
    (by unfold sixGoalComeBackV; rw [a1]; ring) (sixGoalComeBack_uvShort hR sh)
  have k := sixGoalComeBack_uvTurn hR h
  rcases hE with rfl | rfl
  · have e1 : sixGoalComeBackU (p0 E) (p0 f) (p0 E) = -1 := by unfold sixGoalComeBackU; rw [div_eq_iff hR.ne', eR]; unfold midX; ring
    have e2 : sixGoalComeBackV (p0 E) (p0 f) (p0 E) = 0 := by unfold sixGoalComeBackV; simp
    rw [e1, e2] at k; exact n2 (by linear_combination -k)
  · have e1 : sixGoalComeBackU (p0 e) (p0 E) (p0 E) = 1 := by unfold sixGoalComeBackU; rw [div_eq_iff hR.ne', eR]; unfold midX; ring
    have e2 : sixGoalComeBackV (p0 e) (p0 E) (p0 E) = 0 := by unfold sixGoalComeBackV; simp [lev]
    rw [e1, e2] at k; exact n1 (by linear_combination k)

/-- The place of `y` after a short step from its old place. -/
theorem kept {x : P} (cx : OnCirc (p0 e) (p0 f) x) (lx : x 1 < p0 e 1) (ir : ¬ FiveSingleBlindRat (p0 e) (p0 f) x) (sh : |x 0 - p0 y 0| < |p0 z 0 - p0 y 0| / 3) (sh' : |x 0 - p0 y 0| < |p0 z' 0 - p0 y 0| / 3)
    {D : P} (hD : |sixGoalComeBackU (p0 e) (p0 f) D| ≤ 2 * w) (sd : |x 0 - p0 y 0| < |D 0 - p0 y 0| / 3) :
    |sixGoalComeBackU (p0 e) (p0 f) x| ≤ 2 * w ∧ ¬ FiveSingleBlindRat (p0 e) (p0 f) x ∧ ∀ E u, E = e ∨ E = f → u = z ∨ u = z' → turn (p0 E) (p0 u) x ≠ 0 := by
  refine ⟨?_, ir, fun E u hE hu => ?_⟩
  · have h1 := sixGoalComeBack_uvShort B.pos sd
    have h2 := B.uy
    have h3 := abs_sub (sixGoalComeBackU (p0 e) (p0 f) D) (sixGoalComeBackU (p0 e) (p0 f) (p0 y))
    have h4 := abs_sub_abs_le_abs_sub (sixGoalComeBackU (p0 e) (p0 f) x) (sixGoalComeBackU (p0 e) (p0 f) (p0 y))
    linarith
  · rcases hu with rfl | rfl
    · exact B.unblocked hE cx lx sh
    · exact B.swap.unblocked hE cx lx sh'

end SixGoalAnyStartTwoBase

namespace SixGoalAnyStartTwoIn

theorem swap (S : SixGoalAnyStartTwoIn p0 p e f d y z z' w) : SixGoalAnyStartTwoIn p0 p e f d y z' z w :=
  ⟨S.pair, S.ee, S.ef, S.hz', S.hz, S.loose, S.dv, S.du, S.cy, S.cz', S.cz, S.on, S.ky.imp id fun h => ⟨h.1, h.2.1, fun E u h1 h2 => h.2.2 E u h1 h2.symm⟩⟩

variable (B : SixGoalAnyStartTwoBase p0 e f d y z z' w) (S : SixGoalAnyStartTwoIn p0 p e f d y z z' w)
include B S

/-- **`d` is strictly higher than the three others.** -/
theorem high (je : j ≠ e) (jf : j ≠ f) (jd : j ≠ d) : p j 1 < p d 1 := by
  have hR := B.pos
  rcases (B.all j je jf).resolve_left jd with rfl | rfl | rfl
  · have l : p j 1 < p0 e 1 := by rw [← S.ee]; exact S.pair.low j je jf
    refine sixGoalAfterDive_higher hR (S.dv.trans_lt (sixGoalAfterDive_unitDeep (sixGoalComeBack_uvCirc hR S.on) (sixGoalComeBack_uvLow hR l) B.w0 B.w1 ?_))
    rcases S.ky with h | h
    · rw [h]; have := B.uy; have := B.w0; linarith
    · exact h.1
  · exact sixGoalAfterDive_higher hR (S.dv.trans_lt (by rw [S.hz]; exact B.zv))
  · exact sixGoalAfterDive_higher hR (S.dv.trans_lt (by rw [S.hz']; exact B.zv'))

theorem out : ¬ InDisc (p e) (p f) (p z) := by rw [S.ee, S.ef, S.hz]; exact B.oz

omit B in
theorem onY : OnCirc (p e) (p f) (p y) := by rw [S.ee, S.ef]; exact S.on

theorem only (h : SixGoalReturnsLoose p e f v) : v = d := by
  rcases B.all v h.1.1 h.1.2 with r | r | r | r
  · exact r
  · exact absurd (by rw [r]; exact S.onY) h.2.2
  · exact absurd (by rw [← r]; exact h.2.1) (S.out B)
  · exact absurd (by rw [← r]; exact h.2.1) (S.swap.out B.swap)

theorem seesEnd (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : SeesOpaque p j e ∨ SeesOpaque p j f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  obtain ⟨a, b, h1, h2, -, -, h5, -⟩ := sixGoalReturns_blind hp S.pair je jf na nb D
  exact h5 ((S.only B h1).trans (S.only B h2).symm)

/-- `y` sees `z` or `z'`: `d` is higher than all three. -/
theorem seesOne (hp : Function.Injective p) : SeesOpaque p y z ∨ SeesOpaque p y z' := by
  have key : ∀ {z z' : Fin n}, SixGoalAnyStartTwoBase p0 e f d y z z' w → SixGoalAnyStartTwoIn p0 p e f d y z z' w → ¬ SeesOpaque p y z → StageInside.Between p y z' z := fun {z z'} B S hn => by
    obtain ⟨l, le, lf, ly, lz, K⟩ := sixGoalCircle_hider hp S.pair (S.pair.low y B.yi.1 B.yi.2) hn
    rcases B.all l le lf with h | h | h | h
    · exfalso
      obtain ⟨t, t0, t1, -, h2⟩ := K
      have a1 := S.high B B.yi.1 B.yi.2 B.dy.symm
      have a2 := S.high B B.zi.1 B.zi.2 B.dz.symm
      rw [h] at h2
      nlinarith
    · exact absurd h ly
    · exact absurd h lz
    · exact h ▸ K
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  exact sixGoalAnyStart_oneBetween hp B.yz.symm (sixGoalAnyStart_betweenSymm (key B S n1)) (sixGoalAnyStart_betweenSymm (key B.swap S.swap n2))

/-- **`z` rests**: to move it needs the two highest robots that it sees between the ends on one level. -/
theorem restZ (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p z = p z := by
  by_contra hm
  obtain ⟨g', h', k', B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 B.zi) S.pair (S.out B)
  have key : ∀ {g h k : Fin n}, (g ≠ e ∧ g ≠ f) → (h ≠ e ∧ h ≠ f) → (k ≠ e ∧ k ≠ f) → (d = z ∨ d = g ∨ d = h ∨ d = k) → g ≠ k → p g 1 = p k 1 → p h 1 < p g 1 → False := fun {g h k} hg hh hk hd gk lev hl => by
    rcases hd with h1 | h1 | h1 | h1
    · exact B.dz h1
    · have := S.high B hk.1 hk.2 (fun h2 => gk (h1.symm.trans h2.symm)); rw [h1] at this; linarith
    · have := S.high B hg.1 hg.2 (fun h2 => by rw [h2, h1] at hl; exact lt_irrefl _ hl); rw [h1] at this; linarith
    · have := S.high B hg.1 hg.2 (fun h2 => gk (h2.trans h1)); rw [h1] at this; linarith
  rcases sixGoalSecond_shape B' hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact key Q.ai Q.bi Q.ci (Q.all d B.di.1 B.di.2) Q.ac Q.lev Q.hl
  · exact key Q.ai.symm Q.bi.symm Q.ci.symm (Q.all d B.di.2 B.di.1) Q.ac Q.lev Q.hl

/-- `d` has no reason to sink. -/
theorem noReason : ¬ FiveQuietReason p d := fun R => by
  have lo := S.pair.low d B.di.1 B.di.2
  obtain ⟨x1, x2⟩ := S.pair.strict B.di.1 B.di.2
  have lev := S.pair.lev
  rcases R with ⟨k, kd, -, k1, k2⟩ | ⟨k, l, -, -, k1, k2, k3, k4⟩
  · by_cases ke : k = e
    · rw [ke] at k1; linarith
    by_cases kf : k = f
    · rw [kf] at k1; linarith
    rcases B.all k ke kf with h | h | h | h
    · exact kd h
    · exact S.cy (h ▸ k1.symm)
    · exact S.cz (h ▸ k1.symm)
    · exact S.cz' (h ▸ k1.symm)
  · by_cases ke : k = e
    · rw [ke] at k1; linarith
    by_cases kf : k = f
    · rw [kf] at k1; linarith
    have := S.high B ke kf (fun h => by rw [h] at k3; exact lt_irrefl _ k3)
    linarith

/-- **`d` rests or goes to the circle.** -/
theorem moveD (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p d = p d ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p d) := by
  refine (sixGoalReturns_quiet hχ hp S.pair hs B.di.1 B.di.2 (S.seesEnd B hp B.di.1 B.di.2 S.loose.2.1) S.loose).imp id fun ⟨_, _, M⟩ => ?_
  rcases M.kind with ⟨-, -, h | ⟨R, -⟩⟩ | ⟨h1, -⟩
  exacts [h, absurd R (S.noReason B), absurd h1 S.loose.2.2]

/-- **`y` rests, or goes along the circle to an irrational place, and this only from its old place.** -/
theorem moveY (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p y = p y ∨ (p y = p0 y ∧ FiveQuietMove p e f y (step5 χ n m col τ s p y) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p y)) := by
  have cx := S.onY
  refine (sixGoalReturns_quiet hχ hp S.pair hs B.yi.1 B.yi.2 (S.seesEnd B hp B.yi.1 B.yi.2 (le_of_eq cx)) S.loose).imp id fun ⟨_, _, M⟩ => ?_
  obtain ⟨-, -, K2, K3⟩ := M.kind.resolve_left fun h => h.1 cx
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  refine ⟨?_, M, K2.resolve_right fun h => ?_⟩
  · refine S.ky.resolve_right fun ⟨_, h2, h3⟩ => ?_
    rcases K3 with h | ⟨u, ux, -, ou, tu⟩
    · rw [S.ee, S.ef] at h; exact h2 h
    have uz : u = z ∨ u = z' := by
      by_contra uz
      refine ou ?_
      by_cases ue : u = e
      · rw [ue]; exact le_of_eq ce
      by_cases uf : u = f
      · rw [uf]; exact le_of_eq cf
      rcases B.all u ue uf with h | h | h
      · rw [h]; exact S.loose.2.1
      · exact absurd h ux
      · exact absurd h uz
    have hu : p u = p0 u := by rcases uz with h | h <;> rw [h]; exacts [S.hz, S.hz']
    rw [hu, S.ee, S.ef] at tu
    exact tu.elim (h3 e u (Or.inl rfl) uz) (h3 f u (Or.inr rfl) uz)
  · rcases S.seesOne B hp with sz | sz
    · exact S.out B (h z B.yz.symm sz B.zi.1 B.zi.2)
    · exact S.swap.out B.swap (h z' B.yz'.symm sz B.zi'.1 B.zi'.2)

/-- **Nobody leaves the disc.** -/
theorem noExit (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : InDisc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_contra out
  rcases sixGoalReturns_exit hχ hp S.pair hs je jf D out with ⟨h, R⟩ | ⟨a, b, h1, h2, -, -, h5⟩
  · rw [S.only B h] at R; exact S.noReason B R
  · exact h5 ((S.only B h1).trans (S.only B h2).symm)

/-- **One round with `d` strictly inside and two robots outside**, for every choice and all colours: the state stays, or nobody is strictly inside; `z` rests. -/
theorem next (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (H : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) :
    q z = p z ∧ (SixGoalAnyStartTwoIn p0 q e f d y z z' w ∨ ∀ v, ¬ SixGoalReturnsLoose q e f v) := by
  have rz := S.restZ B (col := col) (τ := τ) four hχ hp hs
  have rz' := S.swap.restZ B.swap (col := col) (τ := τ) four hχ hp hs
  have md := S.moveD B (col := col) (τ := τ) hχ hp hs
  have my := S.moveY B (col := col) (τ := τ) hχ hp hs
  rw [← es] at rz rz' md my
  refine ⟨rz, ?_⟩
  have cq : OnCirc (p e) (p f) (q y) := by
    rcases my with r | r
    · rw [r]; exact S.onY
    · exact r.2.2
  rcases md with r | C
  swap
  · refine Or.inr fun v ⟨vi, L1, L2⟩ => ?_
    rw [ee, ef] at L1 L2
    rcases B.all v vi.1 vi.2 with h | h | h | h <;> rw [h] at L1 L2
    · exact L2 C
    · exact L2 cq
    · rw [rz] at L1; exact S.out B L1
    · rw [rz'] at L1; exact S.swap.out B.swap L1
  refine Or.inl ⟨H, ee.trans S.ee, ef.trans S.ef, rz.trans S.hz, rz'.trans S.hz', ?_, by rw [r]; exact S.dv, by rw [r]; exact S.du, ?_, by rw [r, rz]; exact S.cz, by rw [r, rz']; exact S.cz', by rw [← S.ee, ← S.ef]; exact cq, ?_⟩
  · unfold SixGoalReturnsLoose; rw [ee, ef, r]; exact S.loose
  · rw [r]
    rcases my with h | ⟨-, M, -⟩
    · rw [h]; exact S.cy
    · intro h
      have h1 := M.short d S.cy
      rw [← h] at h1
      have := abs_nonneg (p d 0 - p y 0)
      linarith
  · rcases my with h | ⟨h0, M, C⟩
    · rw [h]; exact S.ky
    · right
      have cz := B.colZY
      have cz' := B.swap.colZY
      rw [← S.hz, ← h0] at cz
      rw [← S.hz', ← h0] at cz'
      have ir := M.rat C
      rw [S.ee, S.ef] at ir C
      refine B.kept C (by rw [← S.ee]; exact M.low) ir ?_ ?_ S.du ?_ <;> rw [← h0]
      · rw [← S.hz]; exact M.short z cz
      · rw [← S.hz']; exact M.short z' cz'
      · exact M.short d S.cy

end SixGoalAnyStartTwoIn

end Two

/-! ## The round of the dive with two robots outside -/

section TwoFirst

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {d e f i j l u v y z z' : Fin n} {w : ℝ}

/-- While nobody is strictly inside, a robot of the circle sees everybody in the disc. -/
theorem sixGoalAnyStart_seesDisc (hp : Function.Injective p) (H : Pair o p e f) (no : ∀ v, ¬ SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j)) (uj : u ≠ j) (D : InDisc (p e) (p f) (p u)) :
    SeesOpaque p j u := by
  by_contra hn
  obtain ⟨l, -, -, -, -, K⟩ := sixGoalCircle_hider hp H (H.low j je jf) hn
  exact no l (sixGoalReturns_between hp H (le_of_eq C) D uj.symm K)

/-- **Who dives sees nobody outside**, for every choice: nobody is strictly inside, and `d` leaves the circle to the inside. -/
theorem sixGoalAnyStart_blindDive (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (no : ∀ v, ¬ SixGoalReturnsLoose p e f v) (de : d ≠ e) (df : d ≠ f) (cd : OnCirc (p e) (p f) (p d))
    (dv : ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p d)) (ue : u ≠ e) (uf : u ≠ f) (ou : ¬ InDisc (p e) (p f) (p u)) : ¬ SeesOpaque p d u := fun su => by
  obtain ⟨ce, -⟩ := circ_ends H.lev.symm
  have se := sixGoalAnyStart_seesDisc hp H no de df cd de.symm (le_of_eq ce)
  rcases sixGoalAnyStart_seesOut (m := m) (col := col) (τ := τ) hχ hp H hs de df (Or.inl se) (fun h => ou (by rw [h]; exact le_of_eq cd)) ⟨ue, uf⟩ su ou (fun h => absurd h (no d)) with r | r
  · exact dv (by rw [r]; exact cd)
  · exact dv r.2.2.2.2.1

/-- **Behind a robot of the circle**: if `d` sees nobody outside, every outside robot is behind another robot of the circle that is in sight. -/
theorem sixGoalAnyStart_behind (hp : Function.Injective p) (H : Pair o p e f) (no : ∀ v, ¬ SixGoalReturnsLoose p e f v) (de : d ≠ e) (df : d ≠ f)
    (bl : ∀ u, u ≠ e → u ≠ f → ¬ InDisc (p e) (p f) (p u) → ¬ SeesOpaque p d u) (ze : z ≠ e) (zf : z ≠ f) (oz : ¬ InDisc (p e) (p f) (p z)) :
    ∃ l, (l ≠ e ∧ l ≠ f) ∧ l ≠ d ∧ OnCirc (p e) (p f) (p l) ∧ SeesOpaque p d l ∧ StageInside.Between p d l z := by
  obtain ⟨l, ld, -, K, sl⟩ := StageInside.nearest hp (bl z ze zf oz)
  have hl : p l 1 < p e 1 := by
    obtain ⟨t, t0, t1, -, a1⟩ := K
    have h1 := H.low d de df
    have h2 := H.low z ze zf
    rw [a1]; nlinarith
  have le : l ≠ e := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  have lf : l ≠ f := fun h => by rw [h, H.lev] at hl; exact lt_irrefl _ hl
  refine ⟨l, ⟨le, lf⟩, ld, ?_, sl, K⟩
  by_contra C
  by_cases D : InDisc (p e) (p f) (p l)
  · exact no l ⟨⟨le, lf⟩, D, C⟩
  · exact bl l le lf D sl

/-- **The state after a dive with two robots outside**, for every choice and all colours. -/
theorem sixGoalAnyStart_twoDive (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (no : ∀ v, ¬ SixGoalReturnsLoose p e f v)
    (es : q = step5 χ n m col τ s p) (H' : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) (di : d ≠ e ∧ d ≠ f) (cd : OnCirc (p e) (p f) (p d)) (dv : ¬ OnCirc (p e) (p f) (q d)) (zi : z ≠ e ∧ z ≠ f)
    (oz : ¬ InDisc (p e) (p f) (p z)) (zi' : z' ≠ e ∧ z' ≠ f) (oz' : ¬ InDisc (p e) (p f) (p z')) (zz : z ≠ z') : ∃ y w, SixGoalAnyStartTwoBase p e f d y z z' w ∧ SixGoalAnyStartTwoIn p q e f d y z z' w := by
  have dv' := dv
  rw [es] at dv'
  have bl : ∀ u, u ≠ e → u ≠ f → ¬ InDisc (p e) (p f) (p u) → ¬ SeesOpaque p d u := fun u ue uf ou => sixGoalAnyStart_blindDive hχ hp H hs no di.1 di.2 cd dv' ue uf ou
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have sees := fun {j u : Fin n} (je : j ≠ e) (jf : j ≠ f) => sixGoalAnyStart_seesDisc (j := j) (u := u) hp H no je jf
  have sde := sees di.1 di.2 cd di.1.symm (le_of_eq ce)
  have sdf := sees di.1 di.2 cd di.2.symm (le_of_eq cf)
  have on : ∀ {j}, j ≠ e → j ≠ f → InDisc (p e) (p f) (p j) → OnCirc (p e) (p f) (p j) := fun je jf D => by
    by_contra h; exact no _ ⟨⟨je, jf⟩, D, h⟩
  have hR : 0 < radius (p e) (p f) := by rw [sixGoalAnyStart_rad H.ho H.lt]; linarith [H.lt]
  obtain ⟨m2, ud, near, rad⟩ := ((sixGoalAfterDive_plane (χ := χ) (col := col) (τ := τ) hp H hs di.1 di.2 sde sdf cd (fun k ke kf _ sk => on ke kf (by by_contra h; exact bl k ke kf h sk))).resolve_left
    fun h => dv' (by rw [h]; exact cd)).resolve_left dv'
  obtain ⟨y, yi, yd, cy, sy, K⟩ := sixGoalAnyStart_behind hp H no di.1 di.2 bl zi.1 zi.2 oz
  obtain ⟨y', yi', yd', cy', -, K'⟩ := sixGoalAnyStart_behind hp H no di.1 di.2 bl zi'.1 zi'.2 oz'
  have dz : d ≠ z := fun h => oz (h ▸ le_of_eq cd)
  have dz' : d ≠ z' := fun h => oz' (h ▸ le_of_eq cd)
  have yz : y ≠ z := fun h => oz (h ▸ le_of_eq cy)
  have yz' : y ≠ z' := fun h => oz' (h ▸ le_of_eq cy)
  have all : ∀ j, j ≠ e → j ≠ f → j = d ∨ j = y ∨ j = z ∨ j = z' := fun j je jf => by
    have h1 : ({d, y, z, z'} : Finset (Fin n)) ⊆ fiveQuietInner e f := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      exacts [fiveQuiet_inner.2 di, fiveQuiet_inner.2 yi, fiveQuiet_inner.2 zi, fiveQuiet_inner.2 zi']
    have h2 : ({d, y, z, z'} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [yd.symm, dz, dz']), Finset.card_insert_of_notMem (by simp [yz, yz']), Finset.card_insert_of_notMem (by simp [zz]), Finset.card_singleton]
    have h3 := Finset.eq_of_subset_of_card_le h1 (by rw [four, h2])
    have h4 := fiveQuiet_inner.2 ⟨je, jf⟩
    rw [← h3] at h4
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h4
  have yy : y' = y := by
    rcases all y' yi'.1 yi'.2 with h | h | h | h
    · exact absurd h yd'
    · exact h
    · exact absurd (h ▸ le_of_eq cy') oz
    · exact absurd (h ▸ le_of_eq cy') oz'
  rw [yy] at K'
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 / 5 / m := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 2 / 5 := by rw [hw, div_le_iff₀ (by linarith)]; linarith
  have w5 : 1 - 5 / 4 * w = 1 - 1 / m := by rw [hw]; ring
  have toU : ∀ {X : P}, |X 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → |sixGoalComeBackU (p e) (p f) X| < w := fun h => by
    unfold sixGoalComeBackU
    rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR, hw]; exact h
  have uy := toU (near y yi.1 yi.2 yd sy).1
  have deep : ∀ {z}, z ≠ e → z ≠ f → StageInside.Between p d y z → 1 - 5 / 4 * w < sixGoalComeBackV (p e) (p f) (p z) := fun {z} ze zf ⟨t, t0, t1, a0, a1⟩ => by
    obtain ⟨x1, x2⟩ := H.strict ze zf
    refine sixGoalAfterDive_unitLine (u := sixGoalComeBackU (p e) (p f) (p z)) (t := t) (sixGoalComeBack_uvCirc hR cd) (sixGoalComeBack_uvCirc hR cy) (sixGoalComeBack_uvLow hR (H.low d di.1 di.2))
      (sixGoalComeBack_uvLow hR (H.low y yi.1 yi.2)) w0 w1 (toU ud) uy ?_ t0 t1 ?_ ?_
    · unfold sixGoalComeBackU
      rw [abs_div, abs_of_pos hR, div_lt_one hR, sixGoalAnyStart_rad H.ho H.lt, abs_lt]; unfold midX; constructor <;> linarith
    · unfold sixGoalComeBackU; rw [a0]; ring
    · unfold sixGoalComeBackV; rw [a1]; ring
  have B : SixGoalAnyStartTwoBase p e f d y z z' w :=
    ⟨H, hp, di, yi, zi, zi', yd.symm, dz, dz', yz, yz', zz, all, cd, cy, oz, oz', K, K', w0, w1, toU ud, uy, deep zi.1 zi.2 K, deep zi'.1 zi'.2 K'⟩
  have moved : step5 χ n m col τ s p d ≠ p d := fun h => dv' (by rw [h]; exact cd)
  have sh : ∀ r, p r 0 ≠ p d 0 → |q d 0 - p d 0| < |p r 0 - p d 0| / 3 := by
    rw [es]
    rcases sixGoalUnseen_kind hχ hp H hs di.1 di.2 (Or.inl sde) moved with ⟨-, -, M⟩ | ⟨-, -, -, h | h⟩
    · exact M.short
    · exact h
    · exact absurd h.1 dv'
  have rest : ∀ {z}, z ≠ e → z ≠ f → ¬ InDisc (p e) (p f) (p z) → d ≠ z → q z = p z := fun {z} ze zf oz dz => by
    rw [es]
    by_contra hm
    obtain ⟨g', h', k', B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 ⟨ze, zf⟩) H oz
    rcases sixGoalSecond_shape B' hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
    · exact bl z ze zf oz (sixGoalReturns_seers Q hp di.1 di.2 dz).1
    · exact bl z ze zf oz (sixGoalReturns_seers Q hp di.2 di.1 dz).1
  have rz := rest zi.1 zi.2 oz dz
  have rz' := rest zi'.1 zi'.2 oz' dz'
  -- `y` sees one of the two outside robots
  have sy1 : SeesOpaque p y z ∨ SeesOpaque p y z' := by
    have key : ∀ {z z' : Fin n}, z ≠ e → z ≠ f → (∀ j, j ≠ e → j ≠ f → j = d ∨ j = y ∨ j = z ∨ j = z') → d ≠ z → StageInside.Between p d y z → ¬ SeesOpaque p y z → StageInside.Between p y z' z := fun {z z'} ze zf all dz K hn => by
      obtain ⟨l, le, lf, ly, lz, K1⟩ := sixGoalCircle_hider hp H (H.low y yi.1 yi.2) hn
      rcases all l le lf with h | h | h | h
      · rw [h] at K1; exact (sixGoalAnyStart_oneBetween hp dz K K1).elim
      · exact absurd h ly
      · exact absurd h lz
      · exact h ▸ K1
    by_contra hn
    obtain ⟨n1, n2⟩ := not_or.1 hn
    exact sixGoalAnyStart_oneBetween hp yz.symm (sixGoalAnyStart_betweenSymm (key zi.1 zi.2 all dz K n1))
      (sixGoalAnyStart_betweenSymm (key zi'.1 zi'.2 (fun j h1 h2 => by have := all j h1 h2; clear * - this; tauto) dz' K' n2))
  have sye := sees yi.1 yi.2 cy yi.1.symm (le_of_eq ce)
  have my : q y = p y ∨ (FiveQuietMove p e f y (q y) ∧ OnCirc (p e) (p f) (q y) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q y)) := by
    rw [es]
    rcases sy1 with sz | sz
    · exact (sixGoalAnyStart_seesOut hχ hp H hs yi.1 yi.2 (Or.inl sye) yz.symm zi sz oz fun h => absurd h (no y)).imp id fun r => ⟨r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩
    · exact (sixGoalAnyStart_seesOut hχ hp H hs yi.1 yi.2 (Or.inl sye) yz'.symm zi' sz oz' fun h => absurd h (no y)).imp id fun r => ⟨r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩
  have im : (0 : ℝ) < 1 - 1 / m := by rw [← w5]; linarith
  have im1 : (1 : ℝ) - 1 / m ≤ 1 := by rw [← w5]; linarith
  rw [← es] at rad
  have dc := B.colDY
  have s1 := sh y dc.symm
  have colZ : ∀ {z}, StageInside.Between p d y z → p z 0 ≠ p d 0 := fun ⟨t, _, _, a0, _⟩ h => dc (by rw [a0, h]; ring)
  have offCol : ∀ {z}, StageInside.Between p d y z → q z = p z → q d 0 ≠ q z 0 := fun K r h => by
    have h1 := sh _ (colZ K)
    rw [← r, ← h] at h1
    have := abs_nonneg (q d 0 - p d 0)
    linarith
  refine ⟨y, w, B, H', ee, ef, rz, rz', ⟨di, ?_, by rw [ee, ef]; exact dv⟩, ?_, ?_, ?_, offCol K rz, offCol K' rz', ?_, ?_⟩
  · rw [ee, ef]
    exact rad.trans (pow_le_pow_left₀ (mul_nonneg im.le hR.le) (mul_le_of_le_one_left hR.le im1) 2)
  · rw [w5]
    unfold sixGoalComeBackV
    rw [div_le_iff₀ hR]
    have h1 : (q d 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2 := by have := sq_nonneg (q d 0 - midX (p e) (p f)); linarith
    have h2 := neg_abs_le (q d 1 - p e 1)
    have h3 := abs_le_of_sq_le_sq h1 (mul_nonneg im.le hR.le)
    linarith
  · have h1 := sixGoalComeBack_uvShort hR s1
    have h2 := B.uy
    have h3 := B.ud
    have h4 := abs_sub (sixGoalComeBackU (p e) (p f) (p y)) (sixGoalComeBackU (p e) (p f) (p d))
    have h5 := abs_sub_abs_le_abs_sub (sixGoalComeBackU (p e) (p f) (q d)) (sixGoalComeBackU (p e) (p f) (p d))
    linarith
  · have pos : 0 < |p y 0 - p d 0| := abs_pos.2 (sub_ne_zero.2 dc.symm)
    rcases my with r | ⟨M, -, -⟩
    · intro h; rw [h, r] at s1; linarith
    · intro h
      have s2 := M.short d dc
      rw [← h] at s2
      have h1 := abs_sub_le (p y 0) (q d 0) (p d 0)
      rw [abs_sub_comm (p y 0) (q d 0)] at h1
      rw [abs_sub_comm (p d 0) (p y 0)] at s2
      linarith
  · rcases my with r | ⟨-, C, -⟩
    · rw [r]; exact cy
    · exact C
  · refine my.imp id fun ⟨M, C, ir⟩ => ?_
    exact B.kept C M.low ir (M.short z B.colZY) (M.short z' B.swap.colZY) (D := p d) (by have := B.ud; linarith) (M.short d dc)

end TwoFirst

/-! ## The run -/

section Run

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b d i j k v z : Fin n} {t u T : ℕ}

/-- **Empty**: nobody is strictly inside, and somebody between the ends is outside the disc. -/
structure SixGoalAnyStartEmpty (p : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  no : ∀ v, ¬ SixGoalReturnsLoose p a b v
  out : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (p a) (p b) (p z)

/-- **The states from an Empty start on**: Empty; or Low, after a way in; or a diver is strictly inside and two robots are outside; or the state is a phase of `SixGoalAfterDive`, with one robot outside. -/
def SixGoalAnyStartState (m : ℕ) (p : Config n) (a b : Fin n) : Prop :=
  SixGoalAnyStartEmpty p a b ∨ (∃ k z h g, SixGoalAnyStartLow m (-1) p a b k z h g) ∨ (∃ p0 d y z z' w, SixGoalAnyStartTwoBase p0 a b d y z z' w ∧ SixGoalAnyStartTwoIn p0 p a b d y z z' w) ∨
    ∃ z, SixGoalAfterDivePhase p a b z

/-- **One round from Empty with not exactly one robot outside**, for every choice and all colours. -/
theorem sixGoalAnyStart_emptyNext (four : (fiveQuietInner a b).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (E : SixGoalAnyStartEmpty p a b) (n1 : ∀ z, ¬ SixGoalComeBackOne (-1) p a b z)
    (es : q = step5 χ n m col τ s p) (H : Pair (-1) q a b) (ea : q a = p a) (eb : q b = p b) : SixGoalAnyStartState m q a b := by
  have H0 := E.pair
  have no := E.no
  by_cases A : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (p a) (p b) (p z) ∧ InDisc (p a) (p b) (q z)
  · obtain ⟨z, zi, oz, into⟩ := A
    right; left
    have hm : step5 χ n m col τ s p z ≠ p z := fun h => oz (by rw [es, h] at into; exact into)
    obtain ⟨g', h', k', B⟩ := sixGoalInside_base four (fiveQuiet_inner.2 zi) H0 oz
    rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
    · exact ⟨k, z, h, g, sixGoalAnyStart_wayIn Q hχ hp hs (no k) (no g) (fun L => absurd L (no h)) (fun L => absurd L (no h)) (fun _ L => absurd L (no h)) es H ea eb into⟩
    · have no' : ∀ v, ¬ SixGoalReturnsLoose p b a v := fun v h => no v (sixGoalComeBack_looseSwap Q.pair h)
      have X := (sixGoalAnyStart_wayIn Q hχ hp hs (no' k) (no' g) (fun L => absurd L (no' h)) (fun L => absurd L (no' h)) (fun _ L => absurd L (no' h)) es (Pair.swap H) eb ea ((fiveQuiet_disc_swap H0.lev.symm).1 into)).swap
      rw [neg_neg] at X
      exact ⟨g, h, z, k, X⟩
  have stay : ∀ z, z ≠ a → z ≠ b → ¬ InDisc (p a) (p b) (p z) → ¬ InDisc (p a) (p b) (q z) := fun z za zb h h' => A ⟨z, ⟨za, zb⟩, h, h'⟩
  obtain ⟨z, zi, oz⟩ := E.out
  by_cases hv : ∃ v, SixGoalReturnsLoose q a b v
  swap
  · exact Or.inl ⟨H, not_exists.1 hv, z, zi, by rw [ea, eb]; exact stay z zi.1 zi.2 oz⟩
  obtain ⟨d, di, L1, L2⟩ := hv
  rw [ea, eb] at L1 L2
  have on : ∀ {j}, j ≠ a → j ≠ b → InDisc (p a) (p b) (p j) → OnCirc (p a) (p b) (p j) := fun ja jb D => by
    by_contra h; exact no _ ⟨⟨ja, jb⟩, D, h⟩
  have cd : OnCirc (p a) (p b) (p d) := on di.1 di.2 (by by_contra h; exact stay d di.1 di.2 h L1)
  by_cases hz : ∃ z', (z' ≠ a ∧ z' ≠ b) ∧ ¬ InDisc (p a) (p b) (p z') ∧ z ≠ z'
  · obtain ⟨z', zi', oz', zz⟩ := hz
    obtain ⟨y, w, B, S⟩ := sixGoalAnyStart_twoDive four hχ hp H0 hs no es H ea eb di cd L2 zi oz zi' oz' zz
    exact Or.inr (Or.inr (Or.inl ⟨p, d, y, z, z', w, B, S⟩))
  · exact absurd ⟨H0, zi, oz, fun j ja jb jz => on ja jb (by by_contra h; exact hz ⟨j, ⟨ja, jb⟩, h, jz.symm⟩)⟩ (n1 z)

/-- **The states stay, and nobody leaves the disc**, for every choice and all colours, in a round in which the ends rest. -/
theorem sixGoalAnyStart_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c (t + 1)) a b) (ee : c (t + 1) a = c t a ∧ c (t + 1) b = c t b) (S : SixGoalAnyStartState m (c t) a b) :
    SixGoalAnyStartState m (c (t + 1)) a b ∧ ∀ j, j ≠ a → j ≠ b → InDisc (c t a) (c t b) (c t j) → InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j) := by
  obtain ⟨s, hs, es⟩ := hr.step t
  have hp := hr.inj t
  have phase : ∀ z, SixGoalAfterDivePhase (c t) a b z → SixGoalAnyStartState m (c (t + 1)) a b ∧ ∀ j, j ≠ a → j ≠ b → InDisc (c t a) (c t b) (c t j) → InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j) := fun z P => by
    obtain ⟨h1, h2⟩ := sixGoalAfterDive_step (z := z) hχ hr four H ee
    have P' : SixGoalAfterDivePhase (c (t + 1)) a b z := by
      rcases P with O | ⟨p0, d, x, y, w, B, S'⟩
      · rcases h1 O with O' | ⟨d, x, y, w, B, S', -⟩
        · exact Or.inl O'
        · exact Or.inr ⟨_, d, x, y, w, B, S'⟩
      · exact Or.inr ⟨p0, d, x, y, w, B, (h2 B S').1⟩
    exact ⟨Or.inr (Or.inr (Or.inr ⟨z, P'⟩)), fun j ja jb D => P'.places.2 j ja jb fun h => P.places.1 (h ▸ D)⟩
  have empty : SixGoalAnyStartEmpty (c t) a b → SixGoalAnyStartState m (c (t + 1)) a b ∧ ∀ j, j ≠ a → j ≠ b → InDisc (c t a) (c t b) (c t j) → InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j) := fun E => by
    by_cases n1 : ∃ z, SixGoalComeBackOne (-1) (c t) a b z
    · obtain ⟨z, O⟩ := n1; exact phase z (Or.inl O)
    · exact ⟨sixGoalAnyStart_emptyNext four hχ hp hs E (not_exists.1 n1) es H ee.1 ee.2, fun j ja jb D => by rw [ee.1, ee.2, es]; exact sixGoalReturns_noExit hχ hp E.pair hs ja jb D E.no⟩
  rcases S with E | ⟨k, z, h, g, S⟩ | ⟨p0, d, y, z, z', w, B, S⟩ | ⟨z, P⟩
  · exact empty E
  · by_cases hv : ∃ v, SixGoalReturnsLoose (c t) a b v
    · obtain ⟨v, hv⟩ := hv
      exact ⟨Or.inr (Or.inl ⟨k, z, h, g, S.next hχ hp hs hv es H ee.1 ee.2⟩), fun j ja jb D => by rw [ee.1, ee.2, es]; exact S.noExit hχ hp hs ja jb D⟩
    · exact empty ⟨S.pair, not_exists.1 hv, S.out.elim (fun h => ⟨k, S.ki, h⟩) fun h => ⟨g, S.gi, h⟩⟩
  · obtain ⟨r, N⟩ := S.next B four hχ hp hs es H ee.1 ee.2
    refine ⟨?_, fun j ja jb D => by rw [ee.1, ee.2, es]; exact S.noExit B hχ hp hs ja jb D⟩
    rcases N with N | N
    · exact Or.inr (Or.inr (Or.inl ⟨p0, d, y, z, z', w, B, N⟩))
    · exact Or.inl ⟨H, N, z, B.zi, by rw [ee.1, ee.2, r]; exact S.out B⟩
  · exact phase z P

/-- In every state somebody between the ends is outside. -/
theorem SixGoalAnyStartState.someOut (S : SixGoalAnyStartState m p a b) : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (p a) (p b) (p z) := by
  rcases S with E | ⟨k, z, h, g, S⟩ | ⟨p0, d, y, z, z', w, B, S⟩ | ⟨z, P⟩
  · exact E.out
  · exact S.out.elim (fun h => ⟨k, S.ki, h⟩) fun h => ⟨g, S.gi, h⟩
  · exact ⟨z, B.zi, S.out B⟩
  · refine ⟨z, ?_, P.places.1⟩
    rcases P with O | ⟨p0, d, x, y, w, B, -⟩
    exacts [O.zi, B.one.zi]

/-- **From a state on, every later round has a state, and who is in the disc stays in it**, for every choice and all colours, while the ends rest. -/
theorem sixGoalAnyStart_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (S : SixGoalAnyStartState m (c u) a b) (ut : u ≤ t) (tT : t ≤ T) :
    SixGoalAnyStartState m (c t) a b ∧ ∀ j, j ≠ a → j ≠ b → InDisc (c u a) (c u b) (c u j) → InDisc (c t a) (c t b) (c t j) := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  induction t, ut using Nat.le_induction with
  | base => exact ⟨S, fun _ _ _ => id⟩
  | succ t ut ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := sixGoalAnyStart_next hχ hr four (pr (t + 1) (by omega) tT) (still t ut (by omega)) h1
    exact ⟨h3, fun j ja jb D => h4 j ja jb (h2 j ja jb D)⟩

/-- **Nobody leaves the disc**, for every choice and all colours: from a state in the round `u` on, whoever is in the disc in a round `t` is in it up to `T`, while the ends rest. -/
theorem sixGoalAnyStart_stays (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (S : SixGoalAnyStartState m (c u) a b) (hj : j ∈ fiveQuietInner a b) (ut : u ≤ t) (tT : t ≤ T) (D : InDisc (c t a) (c t b) (c t j)) : InDisc (c T a) (c T b) (c T j) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
  have rt := rest t ut tT
  exact (sixGoalAnyStart_run (T := T) hχ hr four (pr t ut tT) (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans rt.1.symm, (rest r (by omega) a2).2.trans rt.2.symm⟩)
    (sixGoalAnyStart_run hχ hr four H rest S ut tT).1 tT le_rfl).2 j ja jb D

/-- **One robot is outside in all rounds**, for every choice and all colours, from a state on, while the ends rest. -/
theorem sixGoalAnyStart_oneOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (S : SixGoalAnyStartState m (c u) a b) (uT : u ≤ T) : ∃ z ∈ fiveQuietInner a b, ∀ t, u ≤ t → t ≤ T → ¬ InDisc (c t a) (c t b) (c t z) := by
  obtain ⟨z, zi, oz⟩ := (sixGoalAnyStart_run hχ hr four H rest S uT le_rfl).1.someOut
  exact ⟨z, fiveQuiet_inner.2 zi, fun t ut tT D => oz (sixGoalAnyStart_stays hχ hr four H rest S (fiveQuiet_inner.2 zi) ut tT D)⟩

/-- **At most one way in for each robot**, for every choice and all colours, from a state on, while the ends rest. -/
theorem sixGoalAnyStart_stateIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (S : SixGoalAnyStartState m (c u) a b) (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 1 := by
  have key : ∀ x y, x ∈ sixGoalComeBackIns c a b j u T → y ∈ sixGoalComeBackIns c a b j u T → x < y → False := fun x y hx hy xy => by
    obtain ⟨x0, -, x2⟩ := Finset.mem_filter.1 hx
    obtain ⟨y0, y1, -⟩ := Finset.mem_filter.1 hy
    have x0 := Finset.mem_Ico.1 x0
    have y0 := Finset.mem_Ico.1 y0
    exact y1 (sixGoalAnyStart_stays (T := y) (t := x + 1) hχ hr four H (fun r a1 a2 => rest r a1 (by omega)) S hj (by omega) (by omega) x2)
  by_contra hc
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  rcases Nat.lt_or_gt_of_ne xy with h | h
  · exact key x y hx hy h
  · exact key y x hy hx h

/-- **At most one way in for each robot, from every start with nobody strictly inside and somebody outside**, for every choice and all colours: six robots or more with four between the ends, which rest from `u` to `T`.  Nothing is asked of the
colours, of the places of the robots on the circle or outside, or of the run after the start, except that the ends rest. -/
theorem sixGoalAnyStart_oneIn (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (no : ∀ v, ¬ SixGoalReturnsLoose (c u) a b v) (hz : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (c u a) (c u b) (c u z)) (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 1 :=
  sixGoalAnyStart_stateIns hχ hr four H rest (Or.inl ⟨H, no, hz⟩) hj

/-- **At most thirty-two rounds in which one robot moves while it is outside the disc**, for every choice and all colours, from the starts of `sixGoalAnyStart_oneIn`. -/
theorem sixGoalAnyStart_outMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (no : ∀ v, ¬ SixGoalReturnsLoose (c u) a b v) (hz : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (c u a) (c u b) (c u z)) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) : (sixGoalComeBackOut c a b j u T).card ≤ 32 := by
  have h1 := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  have h2 := sixGoalAnyStart_oneIn hχ hr four H rest no hz hj
  omega

/-- **The disc never holds all four**, for every choice and all colours, from the starts of `sixGoalAnyStart_oneIn`: one robot between the ends is outside in all rounds from `u` to `T`, and nobody who is in the disc leaves it. -/
theorem sixGoalAnyStart_places (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (no : ∀ v, ¬ SixGoalReturnsLoose (c u) a b v) (hz : ∃ z, (z ≠ a ∧ z ≠ b) ∧ ¬ InDisc (c u a) (c u b) (c u z)) (uT : u ≤ T) :
    (∃ z ∈ fiveQuietInner a b, ∀ t, u ≤ t → t ≤ T → ¬ InDisc (c t a) (c t b) (c t z)) ∧ ∀ j ∈ fiveQuietInner a b, ∀ t, u ≤ t → t ≤ T → InDisc (c t a) (c t b) (c t j) → InDisc (c T a) (c T b) (c T j) :=
  ⟨sixGoalAnyStart_oneOut hχ hr four H rest (Or.inl ⟨H, no, hz⟩) uT, fun _ hj _ ut tT D => sixGoalAnyStart_stays hχ hr four H rest (Or.inl ⟨H, no, hz⟩) hj ut tT D⟩

end Run

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart
