module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalPassing

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the two sides go inwards in turn

Hub task #7467 (continues #7459, `Opaque/SixGoalPassing.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is a bound for one class of runs: as long as the same robot `z` is the lone top robot
after every departure in which it moves, with at most three robots on each side of it, **at most two rounds have a departure before the ends are level** (by the proof one of each side; the theorem states only the number).  So the two sides do not go inwards in turn
without end there.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round (a departure).  "On a side" means: strictly further out than `z`.  "Lone": all others are lower than `z`.
`SixGoalSteepIn` (#7452) is the state of a side after the climb of its end to `z`; `SixGoalPassingIn o p h z g b e i` (#7459) the state after its departure: `h` is the end, `g` the robot closest to `z`.
`SixGoalTurnsRound χ col τ s p q`: `q` is the configuration after a round from `p`, with `Chooser χ`, distinct positions before and after, not all robots in one column, every view as it is or turned over, and not `Level p`.
`SixGoalTurnsBase p z`: `z` is a highest robot, nobody else is in its column, on each side there are one, two or three robots.
`SixGoalTurnsNum κ o p h z g`: the numbers of a side after its departure; `κ = 2 / 3` when `z` can still drop once, `κ = 1` when not.  `SixGoalTurnsOpen`, `SixGoalTurnsShut`: a side before and after its departure.
`SixGoalPassingAlone p f` (#7459): the end `f` is alone on top.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| a low end that climbs goes outwards by three times its distance from `g` | `SixGoalTurnsRound.climb` | PROVED for every `n`, hypotheses: Round, `h` the end, nobody higher than `z`, the robots of the side lower, somebody on the other side, only `b`, `e`, `i` on the side, `g ≠ h` on the side |
| the state just after a departure, `z` rests or drops | `sixGoalTurns_start` | PROVED for every `n`, hypotheses: Round, `SixGoalSteepIn`, the departure, `z` rests or sinks; afterwards nobody is higher than `z` and the robots of the side are lower |
| the state lasts while `z` rests | `SixGoalTurnsNum.rest` | PROVED for every `n`, hypotheses: Round, the state with its numbers, `z` rests |
| `g` does not sink in a round in which the other end is on the level of `z` | `sixGoalTurns_hold` | PROVED for `n ≤ 6`, hypotheses: Round, the state, `h` on the level of `g`, a third robot on the side |
| **(1) the state of the side `o` is carried through a round in which the other end goes inwards and `z` drops** | `SixGoalTurnsNum.drop` | PROVED for `n ≤ 6`, hypotheses: Round, the state with `κ = 2 / 3`, `SixGoalSteepIn` on the other side, its departure, `z` sinks and is lone after the round |
| in the state no end goes inwards | `SixGoalTurnsNum.stays`, `sixGoalTurns_last` | PROVED for every `n`, hypotheses: Round, the state (for `sixGoalTurns_last`: of both sides, or one end alone on top) |
| **(1) at most two departures before level ends** | `sixGoalTurns_two` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`; in round `r` `SixGoalTurnsBase` and `z` lone; after every departure before `T` in which `z` moves, `z` is lone again (`lone`); no level ends in the rounds from `r` to `T - 1` |
| the same as a count of top levels | `sixGoalTurns_levels` | PROVED for `n ≤ 6`, the same hypotheses |
| fewer than `6 (2 n + 3)` epochs without level ends (90 for six robots) | `sixGoalTurns_epochs` | PROVED for `n ≤ 6`, the same hypotheses for the rounds of these epochs |
| such a round exists as a configuration, six robots | `sixGoalTurns_example` | PROVED (a configuration, not a run with departures) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

1. *What the state must survive.*  By `sixGoalPassing_turns` (#7459) the side `o` can go inwards again only after a round in which the other end does and `z` moves.  After that round the other side is in the state as well.  So if the
   state of the side `o` survives one more drop of `z`, both sides are blocked, and a move of `z` without a departure leaves one end alone on top.
2. *The numbers.*  Let `v`, `Q` be the distance and the depth of `g` below `z`, `G` the way from `g` to `h` and `E` the depth of `h`.  A climb of `h` to `z` ends at least `4 (v + G) + 3 E` from `z`, so `g` is strictly inside the
   disc after it if `Q² < v (4 G + 3 v + 3 E)`.  A drop of `z` takes at most a third of `v`.
3. *When `g` sinks.*  It sinks only when `h` is on its level, and then it is lower than `h` for good.  Just after the departure both are on one circle of width `W`, with `h` in the outer half.  So when `h` is on the level of `g`, it
   is at the mirror place or further out: a climb takes it outwards by three times its distance from `g`.  This pays for the step of `g` (`sixGoalTurns_sunk`).
4. *Not both in one round.*  A sink of `g` and a drop of `z` in one round would cost more than these numbers allow.  For `n ≤ 6` this does not occur: `g` would see a robot on its own level as the last one on the other side, and
   the end there, which is on the level of `z`, would be hidden by a further robot.  With `z` and three robots on the side of `g` these are seven robots.

## The search before the proof

The scratch program of #7452 and #7459 with a count of the departures of both sides before level ends (four seeds of 60 seconds, 4 CPU-minutes; NOT exact: 1500 bits, the free places are samples), six robots, about 14700 fresh starts
and 19300 continued runs.  1182 departures before level ends were counted, and each was the only one of its run: **the longest alternation found is 1**.  The proof allows 2; whether 2 occurs is not known.  The inequalities of
"The numbers" were sampled at 1.5 million points before the proof.  This is evidence, not a proof.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Runs in which, after a departure with a drop, another robot is higher than `z` or on its level (item (2) of the task): the hypothesis `lone` excludes them.  A bound on how often the top robot changes is missing.
* Four robots on one side of `z` (item (3)), another robot in the column of `z`, or `z` an end.
* A run in Lean with a departure that meets all hypotheses of `sixGoalTurns_two`; a run with two departures.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalTurns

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
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
open MobilityMatters.Survey.Separation.Opaque.SixGoalSteep

open MobilityMatters.Survey.Separation.Opaque.SixGoalPassing

noncomputable section

open Classical

/-! ## The numbers -/

/-- A depth of more than three halves of `a` pays for the terms linear in a drop. -/
theorem sixGoalTurns_sq {Q a : ℝ} (hQ : 0 ≤ Q) (h : 9 * a ^ 2 / 4 < Q ^ 2) : 3 * a ≤ 2 * Q := by
  by_contra h'
  have h' := not_le.1 h'
  nlinarith [mul_pos (show 0 < 3 * a - 2 * Q by linarith) (show 0 < 3 * a + 2 * Q by linarith)]

/-- While `g` rests, the numbers of the circle give the margin. -/
theorem sixGoalTurns_open {W s η Q w G E : ℝ} (s0 : 0 < s) (hW : 2 * s ≤ W) (η0 : 0 ≤ η) (Q0 : 0 < Q) (E0 : 0 ≤ E) (G0 : 0 < G) (hQ : (Q + η) ^ 2 = s * (W - s))
    (hw : 4 * s / 9 ≤ w) (hF : 7 * W / 2 - 4 * s ≤ 4 * G + 3 * E + 3 * η) : Q ^ 2 < w * (4 * G + 3 * w + 3 * E) := by
  have w0 : 0 < w := by linarith
  have h1 := mul_pos w0 G0
  have h2 := mul_nonneg w0.le E0
  by_cases h : 9 * w ^ 2 / 4 < Q ^ 2
  swap
  · nlinarith [mul_pos w0 w0]
  have h3 := mul_nonneg η0 (sub_nonneg.2 (sixGoalTurns_sq Q0.le h))
  have h4 := mul_le_mul_of_nonneg_left hF w0.le
  have h5 : s * (W - s) < w * (7 * W / 2 - 4 * s + 3 * w) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hw) (show 0 ≤ 7 * W / 2 - 4 * s + 3 * w + 4 * s / 3 by linarith), mul_pos s0 s0, mul_nonneg s0.le (sub_nonneg.2 hW)]
  nlinarith [mul_nonneg η0 η0]

/-- In the outer half of the disc a robot on the circle is at least as deep as it is far from the edge. -/
theorem sixGoalTurns_deep {W x H : ℝ} (h1 : W ≤ 2 * x) (h2 : x ≤ W) (H0 : 0 < H) (hH : H ^ 2 = x * (W - x)) : W - x ≤ H := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ 2 * x - W by linarith)]

/-- The margin just after the departure if `g` is in the outer half of the disc. -/
theorem sixGoalTurns_outer {W s x v η d H : ℝ} (hs : W < 2 * s) (sx : s < x) (xW : x ≤ W) (hd : d ^ 2 = s * (W - s)) (hH : H ^ 2 = x * (W - x)) (H0 : 0 < H) (η0 : 0 ≤ η)
    (dη : 0 < d - η) (Hη : 0 < H - η) (hv : s - W / 4 ≤ v) : (d - η) ^ 2 < 2 / 3 * v * (4 * (x - s) + 3 * (2 / 3 * v) + 3 * (H - η)) := by
  have v0 : 0 < v := by linarith
  have h1 := mul_pos v0 (sub_pos.2 sx)
  have h2 := mul_pos v0 Hη
  by_cases h : 9 * (2 / 3 * v) ^ 2 / 4 < (d - η) ^ 2
  swap
  · nlinarith [mul_pos v0 v0]
  have h3 := mul_nonneg η0 (sub_nonneg.2 (sixGoalTurns_sq dη.le h))
  have h4 : W - x ≤ H := sixGoalTurns_deep (by linarith) xW H0 hH
  have h5 := mul_le_mul_of_nonneg_left h4 v0.le
  have h6 : 3 * (s * (W - s)) < 2 * v * (3 * W - 3 * s + 2 * v) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hv) (show 0 ≤ 3 * W - 3 * s + 2 * v + 2 * (s - W / 4) by linarith), mul_pos (show 0 < 2 * s - W by linarith) (show 0 < s by linarith), mul_pos (show 0 < 2 * s - W by linarith) (show 0 < W by linarith)]
  nlinarith [mul_nonneg η0 η0]

/-- The margin with `2 / 3` survives one drop of `z` by `η`, with the new distance `v'`. -/
theorem sixGoalTurns_moves {v v' G E Q η : ℝ} (v0 : 0 < v) (hv : 2 * v / 3 ≤ v') (G0 : 0 < G) (η0 : 0 ≤ η) (Q0 : 0 < Q - η) (E0 : 0 < E - η)
    (h : Q ^ 2 < 2 / 3 * v * (4 * G + 3 * (2 / 3 * v) + 3 * E)) : (Q - η) ^ 2 < v' * (4 * G + 3 * v' + 3 * (E - η)) := by
  have w0 : 0 < v' := by linarith
  have h1 := mul_pos w0 G0
  have h2 := mul_pos w0 E0
  by_cases h' : 9 * v' ^ 2 / 4 < (Q - η) ^ 2
  swap
  · nlinarith [mul_pos w0 w0]
  have h3 := mul_nonneg η0 (sub_nonneg.2 (sixGoalTurns_sq Q0.le h'))
  nlinarith [mul_nonneg η0 η0, mul_nonneg (sub_nonneg.2 hv) (show 0 ≤ 4 * G + 3 * E + 3 * v' + 2 * v by linarith)]

/-- The margin with `2 / 3` after a sink of `g` by at most `m`, a third of the way to `z` and to `h`. -/
theorem sixGoalTurns_sunkOne {W s d m v G : ℝ} (s0 : 0 < s) (hW : 2 * s ≤ W) (d0 : 0 < d) (hd : d ^ 2 = s * (W - s)) (m0 : 0 ≤ m) (mv : 3 * m ≤ v) (mG : 3 * m ≤ G) (hv : 2 * s / 3 ≤ v)
    (hG : W - 2 * s ≤ G) : 3 * (d + m) ^ 2 < 2 * (v - m) * (4 * G + 2 * v + 2 * m + 3 * d) := by
  have ds : s ≤ d := by nlinarith
  have hg : 17 / 20 * (W - 2 * s) + 3 / 20 * (3 * m) ≤ G := by linarith
  by_cases h : m ≤ 2 * s / 9
  · have a1 := mul_nonneg (sub_nonneg.2 hv) (show 0 ≤ 4 * G + 2 * v + 3 * d + 4 * s / 3 by linarith)
    have a2 := mul_nonneg (show 0 ≤ 2 * s / 3 - m by linarith) (sub_nonneg.2 hg)
    have a3 := mul_nonneg (sub_nonneg.2 ds) (show 0 ≤ 4 * s - 12 * m by linarith)
    have a4 := mul_nonneg m0 (sub_nonneg.2 h)
    have a5 := mul_nonneg s0.le (sub_nonneg.2 h)
    have a6 := mul_nonneg s0.le m0
    have a7 := mul_nonneg (sub_nonneg.2 hW) (sub_nonneg.2 h)
    have a8 := mul_nonneg (sub_nonneg.2 hW) m0
    have a9 := mul_pos s0 s0
    have a10 := mul_nonneg s0.le (sub_nonneg.2 hW)
    nlinarith
  · have h := (not_le.1 h).le
    have a1 := mul_nonneg (sub_nonneg.2 mv) (show 0 ≤ 4 * G + 2 * v + 6 * m + 3 * d by linarith)
    have a2 := mul_nonneg m0 (sub_nonneg.2 hg)
    have a3 := mul_nonneg (sub_nonneg.2 ds) m0
    have a4 := mul_nonneg m0 (sub_nonneg.2 h)
    have a5 := mul_nonneg s0.le (sub_nonneg.2 h)
    have a7 := mul_nonneg (sub_nonneg.2 hW) (sub_nonneg.2 h)
    have a9 := mul_pos s0 s0
    have a10 := mul_nonneg s0.le (sub_nonneg.2 hW)
    nlinarith

/-- The margin with `1` after such a sink. -/
theorem sixGoalTurns_sunkTwo {W s d m v G : ℝ} (s0 : 0 < s) (hW : 2 * s ≤ W) (d0 : 0 < d) (hd : d ^ 2 = s * (W - s)) (m0 : 0 ≤ m) (mv : 3 * m ≤ v) (mG : 3 * m ≤ G) (hv : 4 * s / 9 ≤ v)
    (hG : W - 2 * s ≤ G) : (d + m) ^ 2 < (v - m) * (4 * G + 3 * v + m + 3 * d) := by
  have ds : s ≤ d := by nlinarith
  have hg : 17 / 20 * (W - 2 * s) + 3 / 20 * (3 * m) ≤ G := by linarith
  by_cases h : m ≤ 4 * s / 27
  · have a1 := mul_nonneg (sub_nonneg.2 hv) (show 0 ≤ 4 * G + 3 * v - 2 * m + 3 * d + 4 * s / 3 by linarith)
    have a2 := mul_nonneg (show 0 ≤ 4 * s / 9 - m by linarith) (sub_nonneg.2 hg)
    have a3 := mul_nonneg (sub_nonneg.2 ds) (show 0 ≤ 4 * s / 3 - 5 * m by linarith)
    have a4 := mul_nonneg m0 (sub_nonneg.2 h)
    have a5 := mul_nonneg s0.le (sub_nonneg.2 h)
    have a6 := mul_nonneg s0.le m0
    have a7 := mul_nonneg (sub_nonneg.2 hW) (sub_nonneg.2 h)
    have a8 := mul_nonneg (sub_nonneg.2 hW) m0
    have a9 := mul_pos s0 s0
    have a10 := mul_nonneg s0.le (sub_nonneg.2 hW)
    nlinarith
  · have h := (not_le.1 h).le
    have a1 := mul_nonneg (sub_nonneg.2 mv) (show 0 ≤ 4 * G + 3 * v + 7 * m + 3 * d by linarith)
    have a2 := mul_nonneg m0 (sub_nonneg.2 hg)
    have a3 := mul_nonneg (sub_nonneg.2 ds) m0
    have a4 := mul_nonneg m0 (sub_nonneg.2 h)
    have a5 := mul_nonneg s0.le (sub_nonneg.2 h)
    have a7 := mul_nonneg (sub_nonneg.2 hW) (sub_nonneg.2 h)
    have a9 := mul_pos s0 s0
    have a10 := mul_nonneg s0.le (sub_nonneg.2 hW)
    nlinarith

/-- **The margin after `g` sank** from the level of `h`, by `σ` towards `z` and by `δ` down, when `h` is at the mirror place or further out. -/
theorem sixGoalTurns_sunk {W s η Q m v G κ σ δ : ℝ} (hκ : κ = 2 / 3 ∨ κ = 1) (s0 : 0 < s) (hW : 2 * s ≤ W) (η0 : 0 ≤ η) (Q0 : 0 < Q) (hQ : (Q + η) ^ 2 = s * (W - s))
    (hv : 4 * s / 9 ≤ κ * v) (hG : W - 2 * s ≤ G) (mv : 3 * m ≤ v) (mG : 3 * m ≤ G) (h1 : σ ≤ m) (h2 : -m ≤ σ) (h3 : δ ≤ m) (h4 : 0 ≤ δ) :
    (Q + δ) ^ 2 < κ * (v - σ) * (4 * (G + σ) + 3 * (κ * (v - σ)) + 3 * Q) := by
  have m0 : 0 ≤ m := by linarith
  have v0 : 0 < v := by rcases hκ with rfl | rfl <;> linarith
  have b1 : (Q + δ) ^ 2 ≤ (Q + m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b2 : κ * (v - m) * (4 * (G + m) + 3 * (κ * (v - m)) + 3 * Q) ≤ κ * (v - σ) * (4 * (G + σ) + 3 * (κ * (v - σ)) + 3 * Q) := by
    rcases hκ with rfl | rfl
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 4 * G + 3 * Q + 2 * (σ + m) by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 4 * G + 3 * Q + 2 * v + (σ + m) by linarith)]
  refine b1.trans_lt (lt_of_lt_of_le ?_ b2)
  have a0 : 0 < κ * (v - m) := by rcases hκ with rfl | rfl <;> linarith
  by_cases h : 9 * (κ * (v - m)) ^ 2 / 4 < (Q + m) ^ 2
  swap
  · nlinarith [mul_pos a0 a0, mul_pos a0 Q0, mul_nonneg a0.le (show 0 ≤ G + m by linarith)]
  have b3 := mul_nonneg η0 (sub_nonneg.2 (sixGoalTurns_sq (by linarith) h))
  have b4 : (Q + η + m) ^ 2 < κ * (v - m) * (4 * (G + m) + 3 * (κ * (v - m)) + 3 * (Q + η)) := by
    rcases hκ with rfl | rfl
    · linarith [sixGoalTurns_sunkOne s0 hW (by linarith) hQ m0 mv mG (by linarith) hG]
    · linarith [sixGoalTurns_sunkTwo s0 hW (by linarith) hQ m0 mv mG (by linarith) hG]
  nlinarith [mul_nonneg η0 η0]

/-! ## One round -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o κ : ℝ} {b e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **A round of the program from `p` to `q`** in a run before level ends: the hypotheses "Round" of `Opaque/SixGoalPassing.lean`, not `Level p`, and distinct positions after it. -/
structure SixGoalTurnsRound (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (p q : Config n) : Prop where
  ch : Chooser χ
  hp : Function.Injective p
  hq : Function.Injective q
  hb : Broad p
  hs : ∀ i, s i = 1 ∨ s i = -1
  hL : ¬ Level p
  eq : q = step5 χ n m col τ s p

/-- Every robot that is on a side of `z` is on the same side after the round. -/
def SixGoalTurnsStay (p q : Config n) (z : Fin n) : Prop := ∀ o : ℝ, (o = 1 ∨ o = -1) → ∀ l, o * p z 0 < o * p l 0 → o * q z 0 < o * q l 0

theorem SixGoalTurnsStay.back (S : SixGoalTurnsStay p q z) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (ho : o = 1 ∨ o = -1) (hl : o * q z 0 < o * q l 0) : o * p z 0 < o * p l 0 := by
  have lz : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  rcases lt_or_gt_of_ne (show o * p l 0 ≠ o * p z 0 from fun h => hc l lz (by rcases ho with rfl | rfl <;> linarith)) with h | h
  · linarith [S (-o) (fiveInside_neg ho) l (by linarith)]
  · exact h

theorem SixGoalTurnsStay.column (S : SixGoalTurnsStay p q z) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (l : Fin n) (lz : l ≠ z) : q l 0 ≠ q z 0 := fun h => by
  rcases lt_or_gt_of_ne (hc l lz) with h1 | h1
  · have := S (-1) (Or.inr rfl) l (by linarith); rw [h] at this; exact lt_irrefl _ this
  · have := S 1 (Or.inl rfl) l (by linarith); rw [h] at this; exact lt_irrefl _ this

theorem SixGoalTurnsRound.round (V : SixGoalTurnsRound χ col τ s p q) : Round τ p q := by rw [V.eq]; exact round5 V.ch V.hp V.hs

theorem SixGoalTurnsRound.stay (V : SixGoalTurnsRound χ col τ s p q) (top : ∀ l, p l 1 ≤ p z 1) (hz : q z = p z) : SixGoalTurnsStay p q z := fun o ho l hl => by
  rw [hz, V.eq]; exact sixGoal_side V.ch V.hp V.hb V.hs top ho hl

theorem SixGoalTurnsRound.leaves (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hd : FiveLosses.DepartsAt o p q) :
    (∀ l, p l 1 ≤ p e 1) ∧ q e 1 < p e 1 ∧ o * q e 0 < o * p e 0 := by
  obtain ⟨e', he', hlt⟩ := hd
  obtain rfl := outer_unique he' he
  have h := hlt
  rw [V.eq] at h
  obtain ⟨h1, h2⟩ := sixGoalFewRounds_leaves V.ch V.hp V.hb V.hs V.hL ho he' h
  rw [← V.eq] at h2
  exact ⟨h1, h2, hlt⟩

theorem SixGoalTurnsRound.inner (V : SixGoalTurnsRound χ col τ s p q) (top : ∀ l, p l 1 ≤ p z 1) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hf : Outer (-o) p f) (le : l ≠ e) (lf : l ≠ f) :
    q l = p l ∨ q l 1 < p z 1 := by
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf le lf
  rw [V.eq]; exact sixGoal_inner V.ch V.hp V.hb V.hs top n1 n2

/-- **A climb of the low end `h`** (`sixGoalPassing_climb`), with one more number: it goes outwards by three times its distance from the robot `g`, wherever it climbs to. -/
theorem SixGoalTurnsRound.climb (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p h) (xh : o * p z 0 < o * p h 0) (top : ∀ l, p l 1 ≤ p z 1)
    (low : ∀ l, o * p z 0 < o * p l 0 → p l 1 < p z 1) (lft : ∃ a, o * p a 0 < o * p z 0) (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i)
    (xg : o * p z 0 < o * p g 0) (gh : g ≠ h) :
    q h = p h ∨ (p h 1 < q h 1 ∧ o * p h 0 + 3 * (q h 1 - p h 1) ≤ o * q h 0 ∧ (q h 1 = p z 1 → 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ o * q h 0 - o * p z 0) ∧
      o * p h 0 + 3 * (o * p h 0 - o * p g 0) ≤ o * q h 0) := by
  have hp := V.hp
  have C := sixGoalPassing_climb (col := col) (τ := τ) V.ch hp V.hb V.hs ho he xh top low lft
  rw [← V.eq] at C
  rcases C with C | ⟨c1, c2, c3⟩
  · exact Or.inl C
  refine Or.inr ⟨c1, c2, c3, ?_⟩
  have hz : z ≠ h := fun h' => by rw [h'] at xh; exact lt_irrefl _ xh
  have lh := low h xh
  obtain ⟨a, ha⟩ := lft
  have far : ∀ j l, j ≠ h → l ≠ h → j ≠ l → SeesOpaque p h j → SeesOpaque p h l → 3 * (|p h 0 - p j 0| + |p h 1 - p j 1|) ≤ o * q h 0 - o * p h 0 := by
    have F := fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp V.hb ho he hz V.hs
    rw [← V.eq] at F
    rcases F with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1] at c1; exact absurd c1 (lt_irrefl _)
    · exfalso; linarith
    · exact h1
  have other : ∀ y, ∃ k, k ≠ h ∧ k ≠ y ∧ SeesOpaque p h k := fun y => by
    obtain ⟨k, k1, k2, t, t0, -, e0, e1⟩ := Distinct.exists_sees hp hz
    obtain ⟨k', k1', k2', t', t0', -, e0', e1'⟩ := Distinct.exists_sees hp (show a ≠ h from fun h' => by rw [h'] at ha; exact lt_asymm ha xh)
    by_cases h3 : k = y
    swap
    · exact ⟨k, k1, h3, k2⟩
    by_cases h4 : k' = y
    swap
    · exact ⟨k', k1', h4, k2'⟩
    exfalso
    rw [h3] at e0 e1
    rw [h4] at e0' e1'
    have f0 : t * (o * p h 0 - o * p z 0) = t' * (o * p h 0 - o * p a 0) := by linear_combination o * e0 - o * e0'
    have f1 : t * (p z 1 - p h 1) = t' * (p a 1 - p h 1) := by linarith
    have g0 : t' < t := by
      by_contra hno
      nlinarith [mul_pos t0' (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 xh).le]
    nlinarith [mul_nonneg t0'.le (sub_nonneg.2 (top a)), mul_pos (sub_pos.2 g0) (sub_pos.2 lh)]
  obtain ⟨k, k1, -, sk⟩ := other h
  obtain ⟨k', k1', kk, sk'⟩ := other k
  have width : ∀ j, o * p j 0 ≤ o * p g 0 → 3 * (|p h 0 - p j 0| + |p h 1 - p j 1|) ≤ o * q h 0 - o * p h 0 → o * p h 0 + 3 * (o * p h 0 - o * p g 0) ≤ o * q h 0 := fun j h1 h2 => by
    have h3 : o * p h 0 - o * p j 0 ≤ |p h 0 - p j 0| := by
      rcases ho with rfl | rfl
      · linarith [le_abs_self (p h 0 - p j 0)]
      · linarith [neg_abs_le (p h 0 - p j 0)]
    linarith [abs_nonneg (p h 1 - p j 1)]
  by_cases h1 : o * p k 0 ≤ o * p g 0
  · exact width k h1 (far k k' k1 k1' (Ne.symm kk) sk sk')
  by_cases h2 : o * p k' 0 ≤ o * p g 0
  · exact width k' h2 (far k' k k1' k1 kk sk' sk)
  exfalso
  have h1 := not_le.1 h1
  have h2 := not_le.1 h2
  rcases sixGoalSteep_third three xg xh (xg.trans h1) (xg.trans h2) gh (fun h' => by rw [h'] at h1; exact lt_irrefl _ h1) k1.symm with h' | h' | h'
  · rw [h'] at h2; exact lt_irrefl _ h2
  · exact k1' h'
  · exact kk h'

/-- **The side after a round**, whether `z` rests or drops: if everybody keeps its side of `z`, `h` stays the end and the robots of the side are lower than `z`, then `g` is still the closest. -/
theorem SixGoalTurnsRound.side (V : SixGoalTurnsRound χ col τ s p q) (H : SixGoalPassingIn o p h z g b e i) (ho : o = 1 ∨ o = -1)
    (N : p h 1 < p z 1 ∨ (p h 1 = p z 1 ∧ (p z 1 - p g 1) ^ 2 < (o * p g 0 - o * p z 0) * (o * p h 0 - o * p g 0))) (S : SixGoalTurnsStay p q z) (oh : Outer o q h)
    (top : ∀ l, q l 1 ≤ q z 1) (low : ∀ l, o * p z 0 < o * p l 0 → l ≠ h → q l 1 < q z 1) : SixGoalPassingIn o q h z g b e i := by
  have back : ∀ l, o * q z 0 < o * q l 0 → o * p z 0 < o * p l 0 := fun l => S.back H.hc ho
  have hp := V.hp
  have K := sixGoalPassing_sink (col := col) (τ := τ) V.ch hp V.hb V.hs ho H.he H.top H.hc H.lft H.three H.xg (H.low g H.xg H.gh) H.gh H.ord
  rw [← V.eq] at K
  obtain ⟨a, ha⟩ := H.lft
  refine ⟨oh, top, fun l hl => low l (back l hl), S.column H.hc, ⟨a, by linarith [S (-o) (fiveInside_neg ho) a (by linarith)]⟩, fun l hl => H.three l (back l hl), S o ho g H.xg, H.gh, fun l hl lg => ?_⟩
  have hl := back l hl
  have gl := H.ord l hl lg
  have h1 : 3 * (o * q g 0 - o * p g 0) < o * p l 0 - o * p g 0 := by
    rcases K with h' | ⟨S, -⟩
    · rw [h']; linarith
    · exact (sixGoalSteep_sunk ho S gl).1
  by_cases lh : l = h
  · rw [lh] at h1 ⊢
    obtain ⟨-, h2⟩ := sixGoal_outer V.round V.hb ho H.he fun hd => by
      obtain ⟨t, -, h2⟩ := V.leaves ho H.he hd
      rcases N with N | ⟨N, ins⟩
      · exact absurd (t z) (not_le.2 N)
      · rw [V.eq] at hd
        exact H.stays (P := 0) (D := 0) (F := 0) (Or.inr ⟨N, ins⟩) V.ch hp V.hb V.hs V.hL ho hd
    linarith [H.ord h H.xh H.gh.symm]
  have ll := H.low l hl lh
  have T := sixGoalPassing_third (col := col) (τ := τ) V.ch hp V.hs ho H.top H.hc H.lft H.he H.three H.xg H.gh H.ord hl lg lh ll
  rw [← V.eq] at T
  rcases T with h2 | ⟨B, h2, h3, h4⟩
  · linarith
  · exfalso
    have Bh : B = h := by
      by_contra hne
      exact (H.low B (hl.trans_le h3) hne).ne h2.symm
    rw [Bh] at h2 h4
    rcases N with N | ⟨-, ins⟩
    · exact N.ne h2.symm
    · obtain ⟨k, kl, hk, h5⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p h 0) hp lg.symm (h4 l (Or.inl rfl)).le ins
      exact h5.ne (h4 k (Or.inr ⟨kl, hk⟩))

/-! ## The numbers of a side after its departure -/

/-- The margin: `v`, `Q` are the distance and the depth of `g` below `z`, `G` the way from `g` to the end `h` and `E` the depth of `h`.  With `κ = 1` the robot `g` is strictly inside the disc after every climb of `h`
to `z`; with `κ = 2 / 3` this lasts through one more drop of `z`. -/
def SixGoalTurnsRob (κ v G E Q : ℝ) : Prop := Q ^ 2 < κ * v * (4 * G + 3 * (κ * v) + 3 * E)

/-- The numbers as long as `g` rests and can still sink, that is, `h` is not higher than `g`: `W` is the width of the disc of the departure, `s` the distance of `g` from the old place of `z`, `η` what `z` has sunk since. -/
def SixGoalTurnsFree (κ v G E Q : ℝ) : Prop := ∃ W s η : ℝ, 0 < s ∧ 2 * s ≤ W ∧ 0 ≤ η ∧ (Q + η) ^ 2 = s * (W - s) ∧ 4 * s / 9 ≤ κ * v ∧ Q ≤ E ∧ (E = Q → W - 2 * s ≤ G) ∧ W / 2 - s ≤ G ∧
  7 * W / 2 - 4 * s ≤ 4 * G + 3 * E + 3 * η

section Reals

variable {v v' G G' E E' Q η : ℝ}

theorem SixGoalTurnsRob.mono (R : SixGoalTurnsRob κ v G E Q) (h0 : 0 < κ * v) (h : 4 * G + 3 * E ≤ 4 * G' + 3 * E') : SixGoalTurnsRob κ v G' E' Q :=
  lt_of_lt_of_le R (mul_le_mul_of_nonneg_left (by linarith) h0.le)

theorem SixGoalTurnsFree.rob (F : SixGoalTurnsFree κ v G E Q) (Q0 : 0 < Q) (G0 : 0 < G) : SixGoalTurnsRob κ v G E Q := by
  obtain ⟨W, s, η, s0, sW, η0, h1, h2, h3, -, -, h4⟩ := F
  exact sixGoalTurns_open s0 sW η0 Q0 (by linarith) G0 h1 h2 h4

theorem SixGoalTurnsFree.climb (F : SixGoalTurnsFree κ v G E Q) (hE : Q ≤ E') (h : 4 * G + 3 * E ≤ 4 * G' + 3 * E') (hG : 4 * G ≤ G') : SixGoalTurnsFree κ v G' E' Q := by
  obtain ⟨W, s, η, s0, sW, η0, h1, h2, h3, -, h5, h4⟩ := F
  exact ⟨W, s, η, s0, sW, η0, h1, h2, hE, fun _ => by linarith, by linarith, by linarith⟩

theorem SixGoalTurnsFree.move (F : SixGoalTurnsFree (2 / 3) v G E Q) (hv : 2 * v / 3 ≤ v') (hη : 0 ≤ η) : SixGoalTurnsFree 1 v' G (E - η) (Q - η) := by
  obtain ⟨W, s, η', s0, sW, η0, h1, h2, h3, h6, h5, h4⟩ := F
  exact ⟨W, s, η' + η, s0, sW, by linarith, by rw [← h1]; ring, by linarith, by linarith, fun h => h6 (by linarith), h5, by linarith⟩

end Reals

/-- The numbers of the side `o`: `h` is low, with one of the two sets of numbers, or `h` is on the level of `z` and `g` is strictly inside the disc over both. -/
def SixGoalTurnsNum (κ o : ℝ) (p : Config n) (h z g : Fin n) : Prop :=
  (p h 1 < p z 1 ∧ ((p g 1 < p h 1 ∧ SixGoalTurnsRob κ (o * p g 0 - o * p z 0) (o * p h 0 - o * p g 0) (p z 1 - p h 1) (p z 1 - p g 1)) ∨
    (SixGoalTurnsFree κ (o * p g 0 - o * p z 0) (o * p h 0 - o * p g 0) (p z 1 - p h 1) (p z 1 - p g 1) ∧ ∃ w, w ≠ g ∧ w ≠ h ∧ o * p z 0 < o * p w 0))) ∨
  (p h 1 = p z 1 ∧ (p z 1 - p g 1) ^ 2 < (o * p g 0 - o * p z 0) * (o * p h 0 - o * p g 0))

theorem SixGoalTurnsNum.circ (N : SixGoalTurnsNum κ o p h z g) : p h 1 < p z 1 ∨ (p h 1 = p z 1 ∧ (p z 1 - p g 1) ^ 2 < (o * p g 0 - o * p z 0) * (o * p h 0 - o * p g 0)) := N.imp And.left id

/-- **In this state the end does not go inwards.** -/
theorem SixGoalTurnsNum.stays (N : SixGoalTurnsNum κ o p h z g) (H : SixGoalPassingIn o p h z g b e i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := fun hd => by
  rcases N.circ with N | N
  · exact absurd ((V.leaves ho H.he hd).1 z) (not_le.2 N)
  · rw [V.eq] at hd
    exact H.stays (P := 0) (D := 0) (F := 0) (Or.inr N) V.ch V.hp V.hb V.hs V.hL ho hd

/-- **A round in which `z` rests**: the state of a side after its departure lasts, with the same `g`. -/
theorem SixGoalTurnsNum.rest (N : SixGoalTurnsNum κ o p h z g) (hκ : κ = 2 / 3 ∨ κ = 1) (H : SixGoalPassingIn o p h z g b e i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z) :
    SixGoalPassingIn o q h z g b e i ∧ SixGoalTurnsNum κ o q h z g := by
  have S := V.stay H.top hz
  obtain ⟨oh, hout⟩ := sixGoal_outer V.round V.hb ho H.he (N.stays H V ho)
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  have below : ∀ l, q l 1 ≤ p z 1 := by rw [V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL H.top
  have low : ∀ l, o * p z 0 < o * p l 0 → l ≠ h → q l 1 < q z 1 := fun l hl lh => by
    rw [hz]
    rcases V.inner H.top ho H.he hf lh fun h' => by rw [h'] at hl; linarith [hf.le z] with h' | h'
    · rw [h']; exact H.low l hl lh
    · exact h'
  refine ⟨V.side H ho N.circ S oh (by rw [hz]; exact below) low, ?_⟩
  have K := sixGoalPassing_sink (col := col) (τ := τ) V.ch V.hp V.hb V.hs ho H.he H.top H.hc H.lft H.three H.xg (H.low g H.xg H.gh) H.gh H.ord
  rw [← V.eq] at K
  have v0 := sub_pos.2 H.xg
  have G0 := sub_pos.2 (H.ord h H.xh H.gh.symm)
  have Q0 := sub_pos.2 (H.low g H.xg H.gh)
  have v0' : 0 < o * q g 0 - o * p z 0 := by have := S o ho g H.xg; rw [hz] at this; linarith
  unfold SixGoalTurnsNum
  rw [hz]
  rcases N with ⟨lh, N⟩ | ⟨lh, ins⟩
  swap
  · right
    have rg : q g = p g := K.resolve_right fun h' => (sub_pos.1 Q0).ne (h'.2.symm.trans lh)
    have lh' : q h 1 = p z 1 := by
      rcases V.round.top o h ho V.hb H.he (fun ⟨j, h⟩ => not_le.2 h (by rw [lh]; exact H.top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
      · rw [h', lh]
      · rw [h', lh]
      · linarith
    rw [rg]
    exact ⟨lh', ins.trans_le (mul_le_mul_of_nonneg_left (by linarith) v0.le)⟩
  have k0 : 0 < κ := by rcases hκ with rfl | rfl <;> norm_num
  have k1 : κ ≤ 1 := by rcases hκ with rfl | rfl <;> norm_num
  have C := V.climb ho H.he H.xh H.top (fun l hl => by
    by_cases h' : l = h
    · rw [h']; exact lh
    · exact H.low l hl h') H.lft H.three H.xg H.gh
  have c1 : p h 1 ≤ q h 1 ∧ 4 * o * p h 0 - 3 * p h 1 ≤ 4 * o * q h 0 - 3 * q h 1 := by
    rcases C with h' | ⟨h1, h2, -⟩
    · rw [h']; exact ⟨le_rfl, le_rfl⟩
    · exact ⟨h1.le, by linarith⟩
  -- the numbers for the new place of `g` and the old one of `h`
  obtain ⟨M, hM⟩ : SixGoalTurnsRob κ (o * q g 0 - o * p z 0) (o * p h 0 - o * q g 0) (p z 1 - p h 1) (p z 1 - q g 1) ∧ (q g 1 < p h 1 ∨ (q g = p g ∧
      SixGoalTurnsFree κ (o * p g 0 - o * p z 0) (o * p h 0 - o * p g 0) (p z 1 - p h 1) (p z 1 - p g 1) ∧ ∃ w, w ≠ g ∧ w ≠ h ∧ o * p z 0 < o * p w 0)) := by
    rcases N with ⟨gh, R⟩ | ⟨F, hw⟩
    · have rg : q g = p g := K.resolve_right fun h' => gh.ne h'.2.symm
      rw [rg]; exact ⟨R, Or.inl gh⟩
    rcases K with rg | ⟨T, lg⟩
    · rw [rg]; exact ⟨F.rob Q0 G0, Or.inr ⟨rfl, F, hw⟩⟩
    refine ⟨?_, Or.inl (by rw [lg]; exact T.1)⟩
    obtain ⟨W, s', η, s0, sW, η0, h1, h2, -, h3, -, -⟩ := F
    have h3 := h3 (by rw [lg])
    obtain ⟨u1, u2, u3⟩ := sixGoalSteep_sunk ho T (sub_pos.1 G0)
    obtain ⟨w1, w2, w3⟩ := sixGoalSteep_sunk (o := -o) (k := z) (fiveInside_neg ho) T (by linarith)
    have T1 := T.1
    have hm : ∃ r, 3 * r ≤ o * p g 0 - o * p z 0 ∧ 3 * r ≤ o * p h 0 - o * p g 0 ∧ o * p g 0 - o * q g 0 ≤ r ∧ -r ≤ o * p g 0 - o * q g 0 ∧ p g 1 - q g 1 ≤ r := by
      refine ⟨max (max (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0)) (p g 1 - q g 1), ?_, ?_, (le_max_left _ _).trans (le_max_left _ _), ?_, le_max_right _ _⟩
      · rcases max_choice (max (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0)) (p g 1 - q g 1) with h | h <;> rw [h]
        · rcases max_choice (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0) with h | h <;> rw [h] <;> linarith
        · linarith
      · rcases max_choice (max (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0)) (p g 1 - q g 1) with h | h <;> rw [h]
        · rcases max_choice (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0) with h | h <;> rw [h] <;> linarith
        · linarith
      · linarith [(le_max_right (o * p g 0 - o * q g 0) (o * q g 0 - o * p g 0)).trans (le_max_left _ (p g 1 - q g 1))]
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := hm
    have := sixGoalTurns_sunk hκ s0 sW η0 Q0 h1 h2 h3 r1 r2 r3 r4 r5 (by linarith)
    unfold SixGoalTurnsRob
    rw [lg]
    ring_nf at this ⊢; exact this
  have kv := mul_pos k0 v0'
  rcases lt_or_eq_of_le (below h) with lh' | lh'
  swap
  · right
    refine ⟨lh', lt_of_lt_of_le M ?_⟩
    have h4 : 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ o * q h 0 - o * p z 0 := by
      rcases C with h' | ⟨-, -, h', -⟩
      · rw [h'] at lh'; exact absurd lh' lh.ne
      · exact h' lh'
    have h5 : κ * (o * q g 0 - o * p z 0) ≤ o * q g 0 - o * p z 0 := by nlinarith
    have h6 : 0 ≤ 4 * (o * p h 0 - o * q g 0) + 3 * (κ * (o * q g 0 - o * p z 0)) + 3 * (p z 1 - p h 1) := by
      by_contra hno
      have := mul_neg_of_pos_of_neg kv (not_le.1 hno)
      unfold SixGoalTurnsRob at M
      nlinarith [sq_nonneg (p z 1 - q g 1)]
    exact mul_le_mul h5 (by linarith) h6 v0'.le
  left
  refine ⟨lh', ?_⟩
  rcases hM with h1 | ⟨rg, F, w, w1, w2, w3⟩
  · exact Or.inl ⟨h1.trans_le c1.1, M.mono kv (by linarith)⟩
  have hw : ∃ w, w ≠ g ∧ w ≠ h ∧ o * p z 0 < o * q w 0 := ⟨w, w1, w2, by have := S o ho w w3; rwa [hz] at this⟩
  by_cases h1 : q g 1 < q h 1
  · exact Or.inl ⟨h1, M.mono kv (by linarith)⟩
  right
  refine ⟨?_, hw⟩
  rw [rg] at h1 ⊢
  rcases C with h' | ⟨-, -, -, h'⟩
  · rw [h']; exact F
  · exact F.climb (by linarith) (by linarith) (by linarith)

/-- **The robot `g` does not sink in a round in which the other end `f` is on the level of `z`**, for at most six robots, if `g` is on the level of its end `h` and a third robot is on the side: then only one robot besides `f` is on the other side,
so if `g` sees somebody on its level there, it sees `f` as well. -/
theorem sixGoalTurns_hold (n6 : n ≤ 6) (H : SixGoalPassingIn o p h z g b e i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (lg : p h 1 = p g 1) (wg : w ≠ g) (wh : w ≠ h)
    (xw : o * p z 0 < o * p w 0) (hf : Outer (-o) p f) (lf : p f 1 = p z 1) : q g = p g := by
  have hp := V.hp
  by_cases hσ : g ∈ τ
  swap
  · exact V.round.idle g hσ
  have gz : g ≠ z := fun h' => by have := H.xg; rw [h'] at this; exact lt_irrefl _ this
  have gz1 := H.low g H.xg H.gh
  obtain ⟨a0, ha0⟩ := H.lft
  have xf : o * p f 0 < o * p z 0 := by linarith [hf.le a0]
  have gf : g ≠ f := fun h' => by have := H.xg; rw [h'] at this; exact lt_asymm this xf
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he hf H.gh gf
  have near : ∀ k, k ≠ g → o * p z 0 < o * p k 0 → o * p g 0 < o * p k 0 := fun k h1 h2 => H.ord k h2 h1
  have sz : SeesOpaque p g z := by
    by_contra hno
    obtain ⟨k, k1, -, x1, x2, -⟩ := sixGoalSteep_hider (o := -o) hp (by linarith [H.xg]) hno
    linarith [near k k1 (by linarith)]
  obtain ⟨k, kg, sk, xk⟩ : ∃ k, k ≠ g ∧ SeesOpaque p g k ∧ o * p g 0 < o * p k 0 := by
    have gh := H.ord h H.xh H.gh.symm
    by_cases sh : SeesOpaque p g h
    · exact ⟨h, H.gh.symm, sh, gh⟩
    · obtain ⟨k, k1, -, x1, -, sk, -⟩ := sixGoalSteep_hider hp gh sh
      exact ⟨k, k1, sk, x1⟩
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have xc : o * p z 0 < o * p c 0 := by
    have := H.xg
    rcases K.right k kg sk with h' | ⟨h', -⟩
    · linarith
    · rw [← h']; linarith
  have lc : p c 1 < p z 1 := by
    by_cases ch : c = h
    · rw [ch, lg]; exact gz1
    · exact H.low c xc ch
  rcases hK with ⟨-, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -, -, h2⟩
  · exfalso
    have af : a ≠ f := fun h' => by rw [h', lf] at h1; exact gz1.ne h1
    by_cases sf : SeesOpaque p g f
    · rcases K.left f gf.symm sf with h2 | ⟨h2, h3⟩
      · linarith [hf.le a]
      · rcases hf a af with h4 | ⟨-, h4⟩
        · rw [h2] at h4; exact lt_irrefl _ h4
        · rw [← h1, lf] at h4; exact lt_asymm h4 gz1
    obtain ⟨k, k1, k2, x1, -, sk, t, t0, t1, -, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith [H.xg]) sf
    rw [lf] at e1
    have y1 : p g 1 < p k 1 := by nlinarith [mul_pos t0 (sub_pos.2 gz1)]
    have y2 : p k 1 < p z 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 gz1)]
    have kz : k ≠ z := fun h' => by rw [h'] at y2; exact lt_irrefl _ y2
    have xk : o * p k 0 < o * p z 0 := by
      by_contra hno
      rcases lt_or_eq_of_le (not_lt.1 hno) with h' | h'
      · linarith [near k k1 h']
      · exact H.hc k kz (by rcases ho with rfl | rfl <;> linarith)
    have xa : o * p a 0 < o * p z 0 := by
      rcases K.left k k1 sk with h' | ⟨h', -⟩
      · linarith
      · rw [← h']; exact xk
    have ak : a ≠ k := fun h' => by rw [← h', ← h1] at y1; exact lt_irrefl _ y1
    have ne : ∀ {x y : Fin n}, o * p x 0 < o * p z 0 → o * p z 0 < o * p y 0 → x ≠ y := fun h1 h2 h' => by rw [h'] at h1; exact lt_asymm h1 h2
    have nz : ∀ {x : Fin n}, o * p x 0 < o * p z 0 → x ≠ z := fun h1 h' => by rw [h'] at h1; exact lt_irrefl _ h1
    have nz' : ∀ {x : Fin n}, o * p z 0 < o * p x 0 → x ≠ z := fun h1 h' => by rw [h'] at h1; exact lt_irrefl _ h1
    have hcard : ({a, k, f, z, g, h, w} : Finset (Fin n)).card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using wh.symm
      · simpa using ⟨H.gh, wg.symm⟩
      · simpa using ⟨(nz' H.xg).symm, (nz' H.xh).symm, (nz' xw).symm⟩
      · simpa using ⟨nz xf, ne xf H.xg, ne xf H.xh, ne xf xw⟩
      · simpa using ⟨k2, nz xk, ne xk H.xg, ne xk H.xh, ne xk xw⟩
      · simpa using ⟨ak, af, nz xa, ne xa H.xg, ne xa H.xh, ne xa xw⟩
    have := hcard ▸ Finset.card_le_univ ({a, k, f, z, g, h, w} : Finset (Fin n))
    rw [Fintype.card_fin] at this
    omega
  · exact absurd (h1 z gz.symm sz) (not_le.2 gz1)
  · exact h1
  · exfalso
    rcases h2 z gz.symm sz with h3 | h3 | h3
    · rw [h3] at lc; exact lc.ne h1.symm
    · rw [h3] at lc; exact lt_irrefl _ lc
    · exact absurd (H.top a) (not_le.2 h3)

/-! ## The round of a departure -/

/-- **In the round in which an end goes inwards everybody keeps its side of `z`**, whether `z` rests or sinks. -/
theorem SixGoalTurnsRound.stayDeparts (V : SixGoalTurnsRound χ col τ s p q) (H : SixGoalSteepIn m o p e z b i) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q)
    (hz : q z = p z ∨ FiveFirstPairSunk p z (q z)) : SixGoalTurnsStay p q z := by
  rcases hz with hz | T
  · exact V.stay H.top hz
  have right : ∀ l, o * p z 0 < o * p l 0 → o * q z 0 < o * q l 0 := fun l hl => by
    have hd' := hd
    rw [V.eq] at hd'
    obtain ⟨-, -, e3, e4⟩ := H.leave V.ch V.hp V.hb V.hs V.hL ho hd' hl
    rw [← V.eq] at e3 e4
    by_cases le : l = e
    · linarith [e3 le, (sixGoalSteep_sunk ho T H.xe).1, H.xe]
    · obtain ⟨r, r1, r2⟩ := e4 le
      linarith [(sixGoalSteep_sunk ho T r1).1]
  have left : ∀ l, o * p l 0 < o * p z 0 → o * q l 0 < o * q z 0 := fun l hl => by
    have T' := T
    rw [V.eq] at T'
    rw [V.eq]; exact sixGoalPassing_left H V.ch V.hp V.hs ho T' hl
  intro o' ho' l hl
  have : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> simp
  rcases this with rfl | rfl
  · exact right l hl
  · linarith [left l (by linarith)]

/-- **The side `o` in a round in which the other end `f` goes inwards and `z` drops**, for at most six robots: `z` is again higher than the robots of the side; then the state lasts, with the margin for one drop less. -/
theorem SixGoalTurnsNum.drop {b' i' : Fin n} (n6 : n ≤ 6) (N : SixGoalTurnsNum (2 / 3) o p h z g) (H : SixGoalPassingIn o p h z g b e i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (St : SixGoalSteepIn m (-o) p f z b' i') (hd : FiveLosses.DepartsAt (-o) p q) (T : FiveFirstPairSunk p z (q z)) (lone : ∀ l, l ≠ z → q l 1 < q z 1) :
    SixGoalPassingIn o q h z g b e i ∧ SixGoalTurnsNum 1 o q h z g := by
  have hs : ∀ {l}, o * p z 0 < o * p l 0 → l ≠ z := fun h1 h' => by rw [h'] at h1; exact lt_irrefl _ h1
  have hf : ∀ {l}, o * p z 0 < o * p l 0 → l ≠ f := fun h1 h' => by rw [h'] at h1; linarith [St.xe]
  have lh := St.low h (hs H.xh) (hf H.xh)
  have S := V.stayDeparts St (fiveInside_neg ho) hd (Or.inr T)
  obtain ⟨oh, -⟩ := sixGoal_outer V.round V.hb ho H.he (N.stays H V ho)
  have I := V.side H ho N.circ S oh (fun l => by
    by_cases h' : l = z
    · rw [h']
    · exact (lone l h').le) fun l hl _ => lone l (hs hl)
  refine ⟨I, ?_⟩
  have K := sixGoalPassing_sink (col := col) (τ := τ) V.ch V.hp V.hb V.hs ho H.he H.top H.hc H.lft H.three H.xg (H.low g H.xg H.gh) H.gh H.ord
  rw [← V.eq] at K
  have N := N.resolve_right fun h' => lh.ne h'.1
  have rg : q g = p g := by
    rcases K with K | ⟨-, K⟩
    · exact K
    rcases N.2 with ⟨h', -⟩ | ⟨-, w, w1, w2, w3⟩
    · exact absurd K h'.ne'
    · exact sixGoalTurns_hold n6 H V ho K w1 w2 w3 St.he St.le
  have C := V.climb ho H.he H.xh H.top (fun l hl => St.low l (hs hl) (hf hl)) H.lft H.three H.xg H.gh
  have v0 := sub_pos.2 H.xg
  have G0 := sub_pos.2 (H.ord h H.xh H.gh.symm)
  have G0' := sub_pos.2 (I.ord h I.xh I.gh.symm)
  have Q0 := sub_pos.2 (H.low g H.xg H.gh)
  have Q0' := sub_pos.2 (lone g (hs H.xg))
  have E0' := sub_pos.2 (lone h (hs H.xh))
  have T1 := T.1
  have hv := (sixGoalSteep_sunk ho T H.xg).1
  have c1 : 4 * o * p h 0 - 3 * p h 1 ≤ 4 * o * q h 0 - 3 * q h 1 := by
    rcases C with h' | ⟨h1, h2, -⟩
    · rw [h']
    · linarith
  rw [rg] at Q0' G0'
  have M : SixGoalTurnsRob 1 (o * p g 0 - o * q z 0) (o * q h 0 - o * p g 0) (q z 1 - q h 1) (q z 1 - p g 1) := by
    have M : SixGoalTurnsRob (2 / 3) (o * p g 0 - o * p z 0) (o * p h 0 - o * p g 0) (p z 1 - p h 1) (p z 1 - p g 1) := by
      rcases N.2 with ⟨-, R⟩ | ⟨F, -⟩
      · exact R
      · exact F.rob Q0 G0
    have M := M.mono (G' := o * q h 0 - o * p g 0) (E' := p z 1 - q h 1) (by linarith) (by linarith)
    have := sixGoalTurns_moves (v' := o * p g 0 - o * q z 0) (η := p z 1 - q z 1) v0 (by linarith) G0' (by linarith) (by linarith) (by linarith) M
    unfold SixGoalTurnsRob
    ring_nf at this ⊢; exact this
  refine Or.inl ⟨lone h (hs H.xh), ?_⟩
  rw [rg]
  by_cases h1 : p g 1 < q h 1
  · exact Or.inl ⟨h1, M⟩
  rcases N.2 with ⟨h2, -⟩ | ⟨F, w, w1, w2, w3⟩
  · refine absurd (lt_of_lt_of_le h2 ?_) h1
    rcases C with h' | ⟨h', -⟩
    · rw [h']
    · exact h'.le
  refine Or.inr ⟨?_, w, w1, w2, S o ho w w3⟩
  have F' : SixGoalTurnsFree (2 / 3) (o * p g 0 - o * p z 0) (o * q h 0 - o * p g 0) (p z 1 - q h 1) (p z 1 - p g 1) := by
    rcases C with h' | ⟨-, -, -, h'⟩
    · rw [h']; exact F
    · exact F.climb (by linarith) (by linarith) (by linarith)
  have := F'.move (v' := o * p g 0 - o * q z 0) (η := p z 1 - q z 1) (by linarith) (by linarith)
  rwa [show p z 1 - q h 1 - (p z 1 - q z 1) = q z 1 - q h 1 by ring, show p z 1 - p g 1 - (p z 1 - q z 1) = q z 1 - p g 1 by ring] at this

/-- **The state of a side just after its departure**, whether `z` rests or drops in this round; afterwards nobody is higher than `z` and the robots of the side are lower. -/
theorem sixGoalTurns_start (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q)
    (hz : q z = p z ∨ FiveFirstPairSunk p z (q z)) (top : ∀ l, q l 1 ≤ q z 1) (low : ∀ l, o * p z 0 < o * p l 0 → q l 1 < q z 1) :
    ∃ g h, SixGoalPassingIn o q h z g b e i ∧ SixGoalTurnsNum (2 / 3) o q h z g := by
  have S := V.stayDeparts H ho hd hz
  have injq := V.hq
  have hd' := hd
  rw [V.eq] at hd'
  obtain ⟨f, G, xf, -⟩ := H.all V.ch V.hp V.hb V.hs V.hL ho hd'
  have leave := fun l (hl : o * p z 0 < o * p l 0) => H.leave V.ch V.hp V.hb V.hs V.hL ho hd' hl
  rw [← V.eq] at leave
  have old : ∀ l, o * q z 0 < o * q l 0 → o * p z 0 < o * p l 0 := fun l => S.back H.hc ho
  have diff : ∀ k l, o * p z 0 < o * p k 0 → o * p z 0 < o * p l 0 → o * q k 0 = o * q l 0 → k = l := fun k l hk hl h => injq (by
    obtain ⟨k1, k2, -⟩ := leave k hk
    obtain ⟨l1, l2, -⟩ := leave l hl
    rw [h] at k1
    have h1 : q k 1 = q l 1 := by nlinarith [k1.trans l1.symm]
    have h0 : q k 0 = q l 0 := by rcases ho with rfl | rfl <;> linarith
    ext t; fin_cases t <;> assumption)
  obtain ⟨g, hg, hm⟩ := (Finset.univ.filter fun l => o * p z 0 < o * p l 0).exists_min_image (fun l => o * q l 0) ⟨e, by simpa using H.xe⟩
  have pg : o * p z 0 < o * p g 0 := by simpa using hg
  have hm : ∀ l, o * p z 0 < o * p l 0 → o * q g 0 ≤ o * q l 0 := fun l hl => hm l (by simpa using hl)
  obtain ⟨h, oh⟩ := exists_outer injq z ho
  have qh := (S o ho e H.xe).trans_le (oh.le e)
  have ph := old h qh
  have gh : g ≠ h := fun h' => G.he (diff f e xf H.xe (le_antisymm ((oh.le f).trans (by rw [← h']; exact hm e H.xe)) ((oh.le e).trans (by rw [← h']; exact hm f xf))))
  have qg := S o ho g pg
  obtain ⟨a, ha⟩ := H.lft
  refine ⟨g, h, ⟨oh, top, fun l hl _ => low l (old l hl), S.column H.hc, ⟨a, by linarith [S (-o) (fiveInside_neg ho) a (by linarith)]⟩, fun l hl => H.three l (old l hl), qg, gh,
    fun l hl lg => lt_of_le_of_ne (hm l (old l hl)) fun h' => lg (diff g l pg (old l hl) h').symm⟩, Or.inl ⟨low h ph, ?_⟩⟩
  -- the numbers
  have heir := G.heir.1
  unfold fiveFarWidth at heir
  obtain ⟨c0, c1, -⟩ := fiveFourWhole_cos G.hm
  have W0 : 0 < o * p e 0 - o * p z 0 := sub_pos.2 H.xe
  have f1 : (o * p e 0 - o * p z 0) / 2 < o * p f 0 - o * p z 0 := by linarith [mul_pos (half_pos W0) c0]
  have f2 : o * p f 0 - o * p z 0 < 3 / 4 * (o * p e 0 - o * p z 0) := by linarith [mul_lt_mul_of_pos_left c1 (half_pos W0)]
  have zr : 0 ≤ p z 1 - q z 1 ∧ ∀ r, o * p z 0 < o * p r 0 → 3 * (o * q z 0 - o * p z 0) < o * p r 0 - o * p z 0 ∧ 3 * (p z 1 - q z 1) < o * p r 0 - o * p z 0 := by
    rcases hz with hz | T
    · rw [hz]; exact ⟨by linarith, fun r hr => ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith [T.1], fun r hr => ⟨(sixGoalSteep_sunk ho T hr).1, (sixGoalSteep_sunk ho T hr).2.2⟩⟩
  obtain ⟨η0, zr⟩ := zr
  obtain ⟨g1, g2, -, g4⟩ := leave g pg
  obtain ⟨h1, h2, -, h4⟩ := leave h ph
  obtain ⟨-, -, e3, -⟩ := leave e H.xe
  have e3 := e3 rfl
  have xgh : o * q g 0 < o * q h 0 := lt_of_le_of_ne (hm h ph) fun h' => gh (diff g h pg ph h')
  have xh := oh.le e
  have lg' := low g pg
  have lh' := low h ph
  have hW : o * q h 0 ≤ o * p e 0 := by
    by_contra h'
    have h' := not_le.1 h'
    nlinarith [sq_nonneg (p z 1 - q h 1), mul_pos (show 0 < o * q h 0 - o * p z 0 by linarith) (sub_pos.2 h')]
  have gq : (p z 1 - q g 1) ^ 2 = (o * q g 0 - o * p z 0) * ((o * p e 0 - o * p z 0) - (o * q g 0 - o * p z 0)) := by rw [g1]; ring
  have hq : (p z 1 - q h 1) ^ 2 = (o * q h 0 - o * p z 0) * ((o * p e 0 - o * p z 0) - (o * q h 0 - o * p z 0)) := by rw [h1]; ring
  have E0 : 0 < p z 1 - q h 1 := sub_pos.2 h2
  have D0 : 0 < p z 1 - q g 1 := sub_pos.2 g2
  by_cases hs : o * p e 0 - o * p z 0 < 2 * (o * q g 0 - o * p z 0)
  · left
    refine ⟨?_, ?_⟩
    · by_contra hno
      nlinarith [mul_pos (sub_pos.2 xgh) (show 0 < (o * q g 0 - o * p z 0) + (o * q h 0 - o * p z 0) - (o * p e 0 - o * p z 0) by linarith)]
    · have := sixGoalTurns_outer (v := o * q g 0 - o * q z 0) (η := p z 1 - q z 1) hs (by linarith) (by linarith) gq hq E0 η0 (by linarith) (by linarith) (by linarith [(zr f xf).1])
      unfold SixGoalTurnsRob
      ring_nf at this ⊢; exact this
  have hs := not_lt.1 hs
  have ge : g ≠ e := fun h' => by rw [h'] at hs; linarith
  obtain ⟨r, r1, r2⟩ := g4 ge
  have s0 : 0 < o * q g 0 - o * p z 0 := by linarith
  have h5 : (o * p e 0 - o * p z 0) - (o * q h 0 - o * p z 0) ≤ p z 1 - q h 1 := sixGoalTurns_deep (by linarith) (by linarith) E0 hq
  by_cases hE : q g 1 < q h 1
  · refine Or.inl ⟨hE, ?_⟩
    have := sixGoalTurns_open (W := o * p e 0 - o * p z 0) (s := o * q g 0 - o * p z 0) (η := p z 1 - q z 1) (Q := q z 1 - q g 1) (w := 2 / 3 * (o * q g 0 - o * q z 0)) (G := o * q h 0 - o * q g 0) (E := q z 1 - q h 1)
      s0 hs η0 (by linarith) (by linarith) (by linarith) (by rw [← gq]; ring) (by linarith [(zr r r1).1]) (by linarith)
    exact this
  refine Or.inr ⟨⟨o * p e 0 - o * p z 0, o * q g 0 - o * p z 0, p z 1 - q z 1, s0, hs, η0, by rw [← gq]; ring, by linarith [(zr r r1).1], by linarith, fun h' => ?_, by linarith, by linarith⟩, ?_⟩
  · have h6 : p z 1 - q h 1 = p z 1 - q g 1 := by linarith
    rw [h6, gq] at hq
    have h7 : (o * q h 0 - o * q g 0) * ((o * p e 0 - o * p z 0) - (o * q g 0 - o * p z 0) - (o * q h 0 - o * p z 0)) = 0 := by linear_combination -hq
    linarith [(mul_eq_zero.1 h7).resolve_left (sub_pos.2 xgh).ne']
  · -- a third robot: otherwise the one on the heir place is the closest
    by_contra hno
    have two : ∀ l, o * p z 0 < o * p l 0 → l = g ∨ l = h := fun l hl => by
      by_contra h'
      obtain ⟨a1, a2⟩ := not_or.1 h'
      exact hno ⟨l, a1, a2, S o ho l hl⟩
    have eh := (two e H.xe).resolve_left ge.symm
    have fg := (two f xf).resolve_right fun h' => G.he (h'.trans eh.symm)
    have : o * p f 0 ≤ o * p r 0 := by
      rcases two r r1 with h' | h'
      · rw [h', fg]
      · rw [h', ← eh]; exact H.he.le f
    linarith

end Round

/-! ## The two sides together -/

section Phases

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o κ : ℝ} {f l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The setting**: `z` is a highest robot, nobody else is in its column, and on each side of it there are one, two or three robots. -/
structure SixGoalTurnsBase (p : Config n) (z : Fin n) : Prop where
  top : ∀ l, p l 1 ≤ p z 1
  hc : ∀ l, l ≠ z → p l 0 ≠ p z 0
  some : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ a, o * p z 0 < o * p a 0
  three : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ b e i, ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i

/-- The side `o` before its first departure: all its robots are lower than `z`, or its end has climbed to `z` (`SixGoalSteepIn`). -/
def SixGoalTurnsOpen (m : ℕ) (o : ℝ) (p : Config n) (z : Fin n) : Prop :=
  (∀ l, o * p z 0 < o * p l 0 → p l 1 < p z 1) ∨ ∃ e b i, SixGoalSteepIn m o p e z b i

/-- The side `o` after its departure. -/
def SixGoalTurnsShut (κ o : ℝ) (p : Config n) (z : Fin n) : Prop := ∃ h g b e i, SixGoalPassingIn o p h z g b e i ∧ SixGoalTurnsNum κ o p h z g

theorem SixGoalTurnsBase.next (B : SixGoalTurnsBase p z) (S : SixGoalTurnsStay p q z) (top : ∀ l, q l 1 ≤ q z 1) : SixGoalTurnsBase q z :=
  ⟨top, S.column B.hc, fun o ho => (B.some o ho).imp fun a => S o ho a, fun o ho => by
    obtain ⟨b, e, i, h⟩ := B.three o ho
    exact ⟨b, e, i, fun l hl => h l (S.back B.hc ho hl)⟩⟩

/-- Only the end of a side comes to the level of `z`. -/
theorem SixGoalTurnsOpen.level (O : SixGoalTurnsOpen m o p z) (hl : o * p z 0 < o * p l 0) (ll : p l 1 = p z 1) : Outer o p l := by
  rcases O with O | ⟨e, b, i, H⟩
  · exact absurd ll (O l hl).ne
  · have : l = e := by
      by_contra h
      exact (H.low l (fun h' => by rw [h'] at hl; exact lt_irrefl _ hl) h).ne ll
    rw [this]; exact H.he

theorem SixGoalTurnsShut.level (O : SixGoalTurnsShut κ o p z) (hl : o * p z 0 < o * p l 0) (ll : p l 1 = p z 1) : Outer o p l := by
  obtain ⟨h, g, b, e, i, H, -⟩ := O
  have : l = h := by
    by_contra h'
    exact (H.low l hl h').ne ll
  rw [this]; exact H.he

/-- Whoever goes inwards on a side that is open has climbed to `z`. -/
theorem SixGoalTurnsOpen.departs (O : SixGoalTurnsOpen m o p z) (B : SixGoalTurnsBase p z) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) :
    ∃ e b i, SixGoalSteepIn m o p e z b i := by
  rcases O with O | O
  · exfalso
    obtain ⟨e, he⟩ := exists_outer V.hp z ho
    obtain ⟨a, ha⟩ := B.some o ho
    exact absurd ((V.leaves ho he hd).1 z) (not_le.2 (O e (ha.trans_le (he.le a))))
  · exact O

theorem SixGoalTurnsShut.stays (O : SixGoalTurnsShut κ o p z) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := by
  obtain ⟨h, g, b, e, i, H, N⟩ := O
  exact N.stays H V ho

/-- The two ends never go inwards in one round. -/
theorem SixGoalTurnsRound.one (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) : ¬ FiveLosses.DepartsAt (-o) p q := fun hd' => by
  obtain ⟨e, he, -⟩ := id hd
  obtain ⟨f, hf, -⟩ := id hd'
  obtain ⟨h1, -, h2⟩ := V.leaves ho he hd
  obtain ⟨h3, -, h4⟩ := V.leaves (fiveInside_neg ho) hf hd'
  exact V.hL (fiveGoal_level ho he hf (fun h => by rw [h] at h4; linarith) h1 (le_antisymm (h1 f) (h3 e)))

/-- **An open side in a round in which `z` rests and this side does not go inwards** stays open.  The other end may go inwards in this round. -/
theorem SixGoalTurnsOpen.rest (O : SixGoalTurnsOpen m o p z) (B : SixGoalTurnsBase p z) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hz : q z = p z)
    (hd : ¬ FiveLosses.DepartsAt o p q) (other : ∀ l, -o * p z 0 < -o * p l 0 → p l 1 = p z 1 → Outer (-o) p l) : SixGoalTurnsOpen m o q z := by
  rcases O with O | ⟨e, b, i, H⟩
  swap
  · right
    refine ⟨e, b, i, ?_⟩
    have h1 := hL'
    have h2 := hd
    have h3 := hz
    rw [V.eq] at h1 h2 h3 ⊢
    exact H.next V.ch V.hp V.hb V.hs V.hL h1 ho h3 h2
  have S := V.stay B.top hz
  obtain ⟨e, he⟩ := exists_outer V.hp z ho
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  obtain ⟨a, ha⟩ := B.some o ho
  obtain ⟨a', ha'⟩ := B.some (-o) (fiveInside_neg ho)
  have xe := ha.trans_le (he.le a)
  have xf := ha'.trans_le (hf.le a')
  have below : ∀ l, q l 1 ≤ p z 1 := by rw [V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL B.top
  have ef : f ≠ e := fun h => by rw [h] at xf; linarith
  have low : ∀ l, o * p z 0 < o * p l 0 → l ≠ e → q l 1 < p z 1 := fun l hl le => by
    rcases V.inner B.top ho he hf le fun h' => by rw [h'] at hl; linarith with h' | h'
    · rw [h']; exact O l hl
    · exact h'
  obtain ⟨oe, xe'⟩ := sixGoal_outer V.round V.hb ho he hd
  rcases lt_or_eq_of_le (below e) with le | le
  · left
    intro l hl
    rw [hz]
    by_cases h : l = e
    · rw [h]; exact le
    · exact low l (S.back B.hc ho hl) h
  right
  obtain ⟨b, e', i, T⟩ := B.three o ho
  obtain ⟨b', i', T'⟩ : ∃ b' i', ∀ l, o * p z 0 < o * p l 0 → l = b' ∨ l = e ∨ l = i' := by
    rcases T e xe with h | h | h
    · exact ⟨e', i, fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
    · exact ⟨b, i, fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
    · exact ⟨b, e', fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
  have C := sixGoalPassing_climb (col := col) (τ := τ) V.ch V.hp V.hb V.hs ho he xe B.top O ⟨a', by linarith⟩
  rw [← V.eq] at C
  have le0 := O e xe
  have far : 4 * (o * p e 0 - o * p z 0) ≤ o * q e 0 - o * p z 0 := by
    rcases C with h | ⟨-, -, h⟩
    · rw [h] at le; exact absurd le le0.ne
    · linarith [h le]
  refine ⟨e, b', i', oe, S o ho e xe, by rw [hz]; exact le, fun l h1 h2 => ?_, S.column B.hc, ⟨a', by linarith [S (-o) (fiveInside_neg ho) a' ha']⟩, fun l hl => T' l (S.back B.hc ho hl), fun h l he' _ hl lh hA => ?_⟩
  · rw [hz]
    rcases lt_or_gt_of_ne (show o * p l 0 ≠ o * p z 0 from fun h => B.hc l h1 (by rcases ho with rfl | rfl <;> linarith)) with h3 | h3
    swap
    · exact low l h3 h2
    by_cases lf : l = f
    · rw [lf]
      refine lt_of_le_of_ne (below f) fun h4 => ?_
      by_cases hdf : FiveLosses.DepartsAt (-o) p q
      · obtain ⟨t1, t2, -⟩ := V.leaves (fiveInside_neg ho) hf hdf
        linarith [t1 z, B.top f]
      · obtain ⟨of, -⟩ := sixGoal_outer V.round V.hb (fiveInside_neg ho) hf hdf
        exact hL' (fiveGoal_level ho oe of ef (fun j => by rw [le]; exact below j) (h4.trans le.symm))
    · rcases V.inner B.top ho he hf h2 lf with h' | h'
      · rw [h']
        exact lt_of_le_of_ne (B.top l) fun h4 => lf (outer_unique (other l (by linarith) h4) hf)
      · exact h'
  · exfalso
    rw [hz] at hl hA
    have ph := S.back B.hc ho (l := h) (by rw [hz]; exact hl.trans lh)
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf he' fun h' => by rw [h'] at ph; linarith
    exact sixGoalSteep_none (Fin.pos (col e)) xe far (sixGoal_within V.round n1 n2 ho he) hA

theorem SixGoalTurnsShut.rest (O : SixGoalTurnsShut κ o p z) (hκ : κ = 2 / 3 ∨ κ = 1) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z) : SixGoalTurnsShut κ o q z := by
  obtain ⟨h, g, b, e, i, H, N⟩ := O
  exact ⟨h, g, b, e, i, N.rest hκ H V ho hz⟩

/-- `z` can only rest or sink, and it sinks only if somebody else is on its level. -/
theorem SixGoalTurnsBase.moves (B : SixGoalTurnsBase p z) (V : SixGoalTurnsRound χ col τ s p q) (hz : q z ≠ p z) : FiveFirstPairSunk p z (q z) ∧ ∃ w, w ≠ z ∧ p w 1 = p z 1 := by
  have hσ : z ∈ τ := by by_contra h'; exact hz (V.round.idle z h')
  have no : ∀ o : ℝ, (o = 1 ∨ o = -1) → ¬ Outer o p z := fun o ho h => by
    obtain ⟨a, ha⟩ := B.some o ho
    exact absurd ha (not_lt.2 (h.le a))
  obtain ⟨a, c, K, hK⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs (no 1 (Or.inl rfl)) (no (-1) (Or.inr rfl)) hσ (Or.inl rfl)) B.top
  rw [← V.eq] at hK
  rcases hK with ⟨h', -⟩ | ⟨h', h2⟩
  · exact absurd h' hz
  · exact ⟨h', h2.elim (fun h2 => ⟨a, K.na, h2.symm⟩) fun h2 => ⟨c, K.nb, h2.symm⟩⟩

/-- **`z` moves and nobody goes inwards**: one end is alone on top after the round. -/
theorem SixGoalTurnsBase.alone (B : SixGoalTurnsBase p z) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ends : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∀ l, o * p z 0 < o * p l 0 → p l 1 = p z 1 → Outer o p l)
    (hd : ∀ o : ℝ, (o = 1 ∨ o = -1) → ¬ FiveLosses.DepartsAt o p q) (hz : q z ≠ p z) : ∃ f, SixGoalPassingAlone q f := by
  obtain ⟨T, w, wz, lw⟩ := B.moves V hz
  have side : ∀ l, l ≠ z → p l 1 = p z 1 → ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ Outer o p l := fun l h1 h2 => by
    rcases lt_or_gt_of_ne (B.hc l h1) with h | h
    · exact ⟨-1, Or.inr rfl, ends (-1) (Or.inr rfl) l (by linarith) h2⟩
    · exact ⟨1, Or.inl rfl, ends 1 (Or.inl rfl) l (by linarith) h2⟩
  obtain ⟨o, ho, ow⟩ := side w wz lw
  have top : ∀ l, p l 1 ≤ p w 1 := fun l => by rw [lw]; exact B.top l
  have h1 := hL'
  have h2 := hd o ho
  have T1 := T.1
  rw [V.eq] at h1 h2 T1
  refine ⟨w, ?_⟩
  rw [V.eq]
  refine sixGoalPassing_alone V.ch V.hp V.hb V.hs V.hL h1 ho ow top (fun l hl => ?_) h2
  rw [lw]
  by_cases h3 : l = z
  · rw [h3]; exact Or.inr T1
  refine Or.inl (lt_of_le_of_ne (B.top l) fun h4 => ?_)
  obtain ⟨o', ho', ol⟩ := side l h3 h4
  have : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> simp
  rcases this with rfl | rfl
  · exact hl (outer_unique ol ow)
  · exact V.hL (fiveGoal_level ho ow ol hl top (h4.trans lw.symm))

/-- How far the run is: nobody went inwards; one side did; both sides did, or one end is alone on top. -/
def SixGoalTurnsPhase (m : ℕ) (p : Config n) (z : Fin n) : ℕ → Prop
  | 0 => SixGoalTurnsBase p z ∧ ∀ o : ℝ, (o = 1 ∨ o = -1) → SixGoalTurnsOpen m o p z
  | 1 => SixGoalTurnsBase p z ∧ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ SixGoalTurnsShut (2 / 3) o p z ∧ SixGoalTurnsOpen m (-o) p z
  | _ => (∃ f, SixGoalPassingAlone p f) ∨ (SixGoalTurnsBase p z ∧ ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ κ : ℝ, (κ = 2 / 3 ∨ κ = 1) ∧ SixGoalTurnsShut κ o p z)

/-- **After both departures no end goes inwards.** -/
theorem sixGoalTurns_last (P : SixGoalTurnsPhase m p z 2) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := by
  rcases P with ⟨f, A⟩ | ⟨-, P⟩
  · rw [V.eq]; exact A.stays V.ch V.hp V.hb V.hs V.hL ho
  · obtain ⟨κ, -, O⟩ := P o ho
    exact O.stays V ho

theorem sixGoalTurns_both (ho : o = 1 ∨ o = -1) {F : ℝ → Prop} (h1 : F o) (h2 : F (-o)) : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → F o' := fun o' ho' => by
  have : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> simp
  rcases this with rfl | rfl
  · exact h1
  · exact h2

/-- **The round of a departure** of an open side: this side is shut after it, and everybody keeps its side of `z`. -/
theorem SixGoalTurnsOpen.shut (O : SixGoalTurnsOpen m o p z) (B : SixGoalTurnsBase p z) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q)
    (lone : q z ≠ p z → ∀ l, l ≠ z → q l 1 < q z 1) : SixGoalTurnsShut (2 / 3) o q z ∧ SixGoalTurnsBase q z := by
  obtain ⟨e, b, i, H⟩ := O.departs B V ho hd
  have hz : q z = p z ∨ FiveFirstPairSunk p z (q z) := by
    by_cases h : q z = p z
    · exact Or.inl h
    · exact Or.inr (B.moves V h).1
  have top : ∀ l, q l 1 ≤ q z 1 := fun l => by
    by_cases h : q z = p z
    · rw [h, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL B.top l
    · by_cases h' : l = z
      · rw [h']
      · exact (lone h l h').le
  have low : ∀ l, o * p z 0 < o * p l 0 → q l 1 < q z 1 := fun l hl => by
    by_cases h : q z = p z
    · have hd' := hd
      rw [V.eq] at hd'
      rw [h, V.eq]; exact (H.leave V.ch V.hp V.hb V.hs V.hL ho hd' hl).2.1
    · exact lone h l fun h' => by rw [h'] at hl; exact lt_irrefl _ hl
  obtain ⟨g, h, I, N⟩ := sixGoalTurns_start H V ho hd hz top low
  exact ⟨⟨h, g, b, e, i, I, N⟩, B.next (V.stayDeparts H ho hd hz) top⟩

/-- **One round**: a departure takes the run to a later phase; without one the phase stays or comes later. -/
theorem SixGoalTurnsPhase.next {j : ℕ} (n6 : n ≤ 6) (P : SixGoalTurnsPhase m p z j) (j2 : j ≤ 2) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q)
    (lone : ∀ o : ℝ, (o = 1 ∨ o = -1) → FiveLosses.DepartsAt o p q → q z ≠ p z → ∀ l, l ≠ z → q l 1 < q z 1) :
    ∃ j', j ≤ j' ∧ j' ≤ 2 ∧ SixGoalTurnsPhase m q z j' ∧ ((∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o p q) → j + 1 ≤ j') := by
  have below : ∀ {z}, (∀ l, p l 1 ≤ p z 1) → q z = p z → ∀ l, q l 1 ≤ q z 1 := fun {z} top hz l => by
    rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL top l
  interval_cases j
  · obtain ⟨B, O⟩ := P
    by_cases hd : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o p q
    · obtain ⟨o, ho, hd⟩ := hd
      obtain ⟨S, B'⟩ := (O o ho).shut B V ho hd (lone o ho hd)
      refine ⟨1, by omega, by omega, ⟨B', o, ho, S, ?_⟩, fun _ => le_rfl⟩
      by_cases hz : q z = p z
      · refine (O (-o) (fiveInside_neg ho)).rest B V hL' (fiveInside_neg ho) hz (V.one ho hd) fun l hl => ?_
        rw [neg_neg] at hl ⊢
        exact (O o ho).level hl
      · exact Or.inl fun l hl => lone o ho hd hz l fun h => by rw [h] at hl; exact lt_irrefl _ hl
    · have hd' : ∀ o : ℝ, (o = 1 ∨ o = -1) → ¬ FiveLosses.DepartsAt o p q := fun o ho h => hd ⟨o, ho, h⟩
      by_cases hz : q z = p z
      · exact ⟨0, le_rfl, by omega, ⟨B.next (V.stay B.top hz) (below B.top hz), fun o ho => (O o ho).rest B V hL' ho hz (hd' o ho) fun l => (O (-o) (fiveInside_neg ho)).level⟩, fun h => absurd h hd⟩
      · exact ⟨2, by omega, le_rfl, Or.inl (B.alone V hL' (fun o ho l => (O o ho).level) hd' hz), fun h => absurd h hd⟩
  · obtain ⟨B, o, ho, S, O⟩ := P
    have ho' := fiveInside_neg ho
    by_cases hd : FiveLosses.DepartsAt (-o) p q
    · obtain ⟨S', B'⟩ := O.shut B V ho' hd (lone (-o) ho' hd)
      refine ⟨2, by omega, le_rfl, Or.inr ⟨B', sixGoalTurns_both ho ?_ ⟨_, Or.inl rfl, S'⟩⟩, fun _ => le_rfl⟩
      by_cases hz : q z = p z
      · exact ⟨_, Or.inl rfl, S.rest (Or.inl rfl) V ho hz⟩
      · obtain ⟨h, g, b, e, i, H, N⟩ := S
        obtain ⟨f, b', i', St⟩ := O.departs B V ho' hd
        exact ⟨1, Or.inr rfl, h, g, b, e, i, N.drop n6 H V ho St hd (B.moves V hz).1 (lone (-o) ho' hd hz)⟩
    · have hd' : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → ¬ FiveLosses.DepartsAt o' p q := sixGoalTurns_both (F := fun o => ¬ FiveLosses.DepartsAt o p q) ho (S.stays V ho) hd
      have no : ¬ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o p q := fun ⟨o, h1, h2⟩ => hd' o h1 h2
      by_cases hz : q z = p z
      · refine ⟨1, le_rfl, by omega, ⟨B.next (V.stay B.top hz) (below B.top hz), o, ho, S.rest (Or.inl rfl) V ho hz, O.rest B V hL' ho' hz hd fun l hl => ?_⟩, fun h => absurd h no⟩
        rw [neg_neg] at hl ⊢
        exact S.level hl
      · exact ⟨2, by omega, le_rfl, Or.inl (B.alone V hL' (sixGoalTurns_both (F := fun o => ∀ l, o * p z 0 < o * p l 0 → p l 1 = p z 1 → Outer o p l) ho (fun l => S.level) fun l => O.level) hd' hz),
          fun h => absurd h no⟩
  · have hd' : ∀ o : ℝ, (o = 1 ∨ o = -1) → ¬ FiveLosses.DepartsAt o p q := fun o ho => sixGoalTurns_last P V ho
    refine ⟨2, le_rfl, le_rfl, ?_, fun ⟨o, h1, h2⟩ => absurd h2 (hd' o h1)⟩
    rcases P with ⟨f, A⟩ | ⟨B, P⟩
    · refine Or.inl ⟨f, ?_⟩
      have h1 := hL'
      rw [V.eq] at h1 ⊢
      exact A.next V.ch V.hp V.hb V.hs V.hL h1
    · by_cases hz : q z = p z
      · refine Or.inr ⟨B.next (V.stay B.top hz) (below B.top hz), fun o ho => ?_⟩
        obtain ⟨κ, hκ, S⟩ := P o ho
        exact ⟨κ, hκ, S.rest hκ V ho hz⟩
      · refine Or.inl (B.alone V hL' (fun o ho l => ?_) hd' hz)
        obtain ⟨κ, hκ, S⟩ := P o ho
        exact S.level

end Phases

/-! ## Runs -/

section Runs

variable {n m r T N : ℕ} {col : Fin n → Fin m} {z : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ → ℕ}

/-- **At most two departures before level ends**, for at most six robots.  In round `r` the robot `z` is the lone top robot, nobody else is in its column, and there are one, two or three robots on each side.  If after every
departure in which `z` moves `z` is the lone top robot again, then until the ends are level at most two rounds have a departure.  (By the proof they are of different sides; this is not part of the statement.) -/
theorem sixGoalTurns_two (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (first : ∀ l, l ≠ z → c r l 1 < c r z 1)
    (lone : ∀ k, r ≤ k → k + 1 < T → Departure (c k) (c (k + 1)) → c (k + 1) z ≠ c k z → ∀ l, l ≠ z → c (k + 1) l 1 < c (k + 1) z 1) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (departures c r T).card ≤ 2 := by
  have hb : Broad (c r) := by
    obtain ⟨a, ha⟩ := B.some 1 (Or.inl rfl)
    exact ⟨z, a, by linarith⟩
  have hB := run_broad hχ hr hb
  have V : ∀ k, r ≤ k → k < T → ∃ s, SixGoalTurnsRound χ col (σ k) s (c k) (c (k + 1)) := fun k h1 h2 => by
    obtain ⟨s, hs, es⟩ := hr.step k
    exact ⟨s, hχ, hr.inj k, hr.inj (k + 1), hB k h1, hs, hL k h1 h2, es⟩
  have dep : ∀ k, Departure (c k) (c (k + 1)) ↔ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o (c k) (c (k + 1)) := fun k =>
    ⟨fun ⟨o, e, h1, h2, h3⟩ => ⟨o, h1, e, h2, h3⟩, fun ⟨o, h1, e, h2, h3⟩ => ⟨o, e, h1, h2, h3⟩⟩
  have more : ∀ k, r ≤ k → (departures c r (k + 1)).card ≤ (departures c r k).card + 1 ∧ (¬ Departure (c k) (c (k + 1)) → (departures c r (k + 1)).card = (departures c r k).card) := fun k hk => by
    unfold departures
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hk, Finset.filter_insert]
    split_ifs with h
    · exact ⟨Finset.card_insert_le _ _, fun h' => absurd h h'⟩
    · exact ⟨Nat.le_succ _, fun _ => rfl⟩
  have key : ∀ k, r ≤ k → k < T → ∃ j, j ≤ 2 ∧ (departures c r k).card ≤ j ∧ SixGoalTurnsPhase m (c k) z j := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨0, by omega, by simp [departures], B, fun o ho => Or.inl fun l hl => first l fun h => by rw [h] at hl; exact lt_irrefl _ hl⟩
    | succ k h1 ih =>
      intro h2
      obtain ⟨j, j2, hj, P⟩ := ih (by omega)
      obtain ⟨s, V⟩ := V k h1 (by omega)
      obtain ⟨j', a1, a2, P', a3⟩ := P.next n6 j2 V (hL (k + 1) (by omega) h2) fun o ho hd => lone k h1 h2 ((dep k).2 ⟨o, ho, hd⟩)
      refine ⟨j', a2, ?_, P'⟩
      by_cases hd : Departure (c k) (c (k + 1))
      · exact (more k h1).1.trans ((Nat.succ_le_succ hj).trans (a3 ((dep k).1 hd)))
      · rw [(more k h1).2 hd]; exact hj.trans a1
  rcases Nat.lt_or_ge r T with rT | rT
  swap
  · unfold departures
    rw [Finset.Ico_eq_empty_of_le rT]; simp
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  obtain ⟨j, j2, hj, P⟩ := key k (by omega) (by omega)
  by_cases h2 : j = 2
  · subst h2
    obtain ⟨s, V⟩ := V k (by omega) (by omega)
    rw [(more k (by omega)).2 fun hd => by
      obtain ⟨o, ho, hd⟩ := (dep k).1 hd
      exact sixGoalTurns_last P V ho hd]
    exact hj
  · exact (more k (by omega)).1.trans (by omega)

/-- The same for the count of `SixGoalFewRoundsLevels`: departures at at most two top levels. -/
theorem sixGoalTurns_levels (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (first : ∀ l, l ≠ z → c r l 1 < c r z 1)
    (lone : ∀ k, r ≤ k → k + 1 < T → Departure (c k) (c (k + 1)) → c (k + 1) z ≠ c k z → ∀ l, l ≠ z → c (k + 1) l 1 < c (k + 1) z 1) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    ((departures c r T).image fun k => sixGoalFewRoundsTop (c k)).card ≤ 2 :=
  Finset.card_image_le.trans (sixGoalTurns_two n6 hχ hr B first lone hL)

/-- **Level ends in fewer than `6 (2 n + 3)` epochs** from such a round, for at most six robots (90 epochs for six), under the same hypotheses. -/
theorem sixGoalTurns_epochs (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t r) (B : SixGoalTurnsBase (c (t 0)) z) (first : ∀ l, l ≠ z → c (t 0) l 1 < c (t 0) z 1)
    (lone : ∀ k, t 0 ≤ k → k + 1 < t N → Departure (c k) (c (k + 1)) → c (k + 1) z ≠ c k z → ∀ l, l ≠ z → c (k + 1) l 1 < c (k + 1) z 1) (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) :
    N < 6 * (2 * n + 3) := by
  have := sixGoalFewRounds_count n6 hχ hr z hE hL (sixGoalTurns_levels n6 hχ hr B first lone hL)
  omega

/-- A configuration of six robots as `sixGoalTurns_two` asks for in round `r`. -/
def sixGoalTurnsState : Config 6 := ![!₂[0, 0], !₂[1, -1], !₂[2, -3], !₂[3, -2], !₂[-1, -3], !₂[-2, -4]]

theorem sixGoalTurns_example : Function.Injective sixGoalTurnsState ∧ SixGoalTurnsBase sixGoalTurnsState 0 ∧ ∀ l, l ≠ 0 → sixGoalTurnsState l 1 < sixGoalTurnsState 0 1 := by
  refine ⟨fun i j h => ?_, ⟨fun l => ?_, fun l hl => ?_, fun o ho => ?_, fun o ho => ?_⟩, fun l hl => ?_⟩
  · have h0 := congrArg (fun x : P => x 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h0; norm_num [sixGoalTurnsState])
  · fin_cases l <;> norm_num [sixGoalTurnsState]
  · fin_cases l <;> first | exact absurd rfl hl | norm_num [sixGoalTurnsState]
  · rcases ho with rfl | rfl
    · exact ⟨1, by norm_num [sixGoalTurnsState]⟩
    · exact ⟨4, by norm_num [sixGoalTurnsState]⟩
  · rcases ho with rfl | rfl
    · refine ⟨1, 2, 3, fun l hl => ?_⟩
      fin_cases l <;> first | (exfalso; revert hl; norm_num [sixGoalTurnsState]; done) | simp
    · refine ⟨4, 5, 5, fun l hl => ?_⟩
      fin_cases l <;> first | (exfalso; revert hl; norm_num [sixGoalTurnsState]; done) | simp
  · fin_cases l <;> first | exact absurd rfl hl | norm_num [sixGoalTurnsState]

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalTurns
