module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLowLandings

/-!
# Six robots: one `Pair` that stays leads to `Goal3`; a run without `Goal3` has an end that goes in again and again

Hub task #8112 (continues #8096, `Opaque/SixGoalEndsLowLandings.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**Items (1) and (3) of the task are PROVED in full; item (2) is not decided, and (1) and (3) do not need it.**
* **Item (1)**: over one `Pair` in which ways out come again and again, far landings come only finitely often (`_near`); so one `Pair` that stays for ever leads to `Goal3` (`_goal`).  Nothing is assumed about the landings.
* **Item (3)**: a fair run of six robots that never reaches `Goal3` has an end that goes in again and again, from every start (`_run`).  Conversely stated: if an end goes in only finitely often, `Goal3` comes (`_finite`).
* **Item (2)**, whether the state `SixGoalEndsLowLandingsLeft` occurs in a run: neither shown to be impossible nor reached by a run here.

## Words

"The disc" is the closed disc over the ends, `W` the distance of the ends in the same round.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; depths are measured from their level; `Pair o p e f` is the same from the side `o` (`e` right for `1`, left for `-1`).
"Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  `Departure`: an end goes in.  "Blind": sees neither end.  "Outside": not in the disc.
"The factor" of a robot for an end `e`: the square of its depth, divided by `W` times its distance to the column of `e`.  "Near" (`SixGoalEndsEpochsNear`): both factors are at most 3.  "Far landing" (`SixGoalEndsLowLandingsFar`): a robot between the ends moves and is not near after the round.  "Low landing": `SixGoalEndsReturnLow`.
`Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsFarLandings` or `SixGoalEndsFarLandings`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots); "round of the program" for `Chooser χ`, distinct places, frames with signs `1`, `-1`, one round of `step5 χ`.
"Four": at most four robots between the ends (with six robots always so).  "Side": `e` is the end on the side `o` and `f` the other one (`Side`).  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.  Everything here is a proof; there is no computation, no search and no simulation.

| statement | name | status and hypotheses |
|---|---|---|
| **one `Pair` that stays for ever leads to `Goal3`** | `_goal` | PROVED for six robots.  Run; the same `Pair (-1)` from `T` on |
| **a run without `Goal3` has an end that goes in again and again** | `_run` | PROVED for six robots, every start.  Run; never `Goal3` from `T` on |
| **if no end goes in from some round on, `Goal3` comes, at arbitrarily late rounds** | `_finite` | PROVED for six robots, every start.  Run; no `Departure` from `T` on |
| **from some round on all are near and no landing is far** | `_near` | PROVED for every `n`.  Run; four; the same `Pair (-1)` from `T` on; ways out again and again |
| the same for one end, with the factor 3 | `_settle` | PROVED for every `n`.  As `_near`; side |
| **an outside robot moves only if it is strictly the lowest one between the ends** | `_lowest` | PROVED for every `n`.  Run; four; `Pair (-1)` before the round; the robot is outside and moves |
| **low landings are the same as far landings** | `_low` | PROVED for every `n`.  Run; four; `Pair (-1)` before the round |
| **a landing with a factor more than `κ + 1` while the ends rest since round `u`: some robot had a factor more than `κ` in round `u`** | `_window` | PROVED for every `n`.  Run; four; `Pair (-1)` from `u` on; side; the ends rest from `u` to `t`; the robot moves in round `t`; `2 ≤ κ` |
| a landing with a factor more than `κ + 1`: the robot that moves and the robot `k` of the pair above it both had a factor more than `κ` | `_from` | PROVED for every `n`.  Run; four; `Pair (-1)` before the round; side; `1 ≤ κ` |
| a move lands with the factor 2, or is the blind move `Move` | `_land` | PROVED for every `n`.  Run; four; `Pair (-1)` before the round; side |
| the ends rest since a round `u` in which all had at most the factor `κ` | `Calm` | DEFINED, for a run |
| then all have at most the factor `κ + 1`, before and after the round; and in the next round the bound `κ` stays, or a way out replaces it by any `ρ` with `κ + 1 ≤ 4 ρ` | `Calm.value`, `Calm.next` | PROVED for every `n`.  Run; four; the same `Pair (-1)` from `T` on; side; `2 ≤ κ`; `Calm` |
| the ends in one round, seen from a side | `_ends` | PROVED for every `n`.  Run; `Pair (-1)` before and after the round; side; somebody is between the ends |
| a blind move: the level ends `k`, `r` of the view, the robots `h`, `h'` that hide the two ends, robot and landing in the disc over `k`, `r` | `Move`, `Move.swap` | DEFINED; seen from the other end: PROVED |
| a blind robot that moves makes such a move, or it was in the disc and sinks | `_step` | PROVED, a round of the program.  Four; `Pair (-1)`; the robot is between the ends, blind, and moves |
| **if `k` and `r` themselves hide the ends, the robot is in the disc** | `_both` | PROVED for every `n`, for places.  `Pair o`; `k`, `r` level and strictly between the robot and `e`, `f`; the robot in the disc over them |
| **such a move adds at most 1 to the factor of `k`, and at most 1 to the factor of the robot that moves** | `Move.overPair`, `Move.overOwn` | PROVED for every `n`.  `Move`; `Pair o`; `0 < σ` |
| an outside robot with such a move is strictly the lowest one, and `k` is strictly the nearest one to `e` | `Move.lowest` | PROVED for every `n`.  `Move`; `Pair o`; the robot is outside |
| the landing is between the columns of `k` and `r`; the short move if `k` is beyond the ray from `e` | `Move.cols`, `Move.ray` | PROVED for every `n`.  `Move`; `Pair o`; `ray`: `k` beyond the ray |
| a robot that hides an end from below the pair is not on the circle over the pair | `_off` | PROVED for every `n`, for places.  `Pair o`; the places as stated |
| the factor of a place is more than `σ`; smaller `σ`; a place of the disc has the factor 1 | `High`, `High.mono`, `_inside` | DEFINED; PROVED, for places |
| the side of an end, and its `Pair` | `Side`, `Side.pair` | DEFINED; PROVED |
| the disc and the circle in the distances to a column | `_disc`, `_circ` | PROVED, for places |
| inequalities on real numbers | `_posReal`, `_addReal`, `_pairReal`, `_rayReal`, `_shortReal`, `_chordReal`, `_offReal`, `_sinkReal` | PROVED.  As stated there |

## The proof

* **(A) Outside robots.**  Let `x` be blind and move, with `k`, `r` the level ends of its view.  If `k` hides `e` and `r` hides `f`, two similar triangles turn "`x` is in the disc over `k`, `r`" into "`x` is in the disc".  So for an outside `x` a third robot is one of the two that hide the ends.
  Whoever hides an end is higher than `x`; so all three others are higher, and `k` is the nearest one to `e`.
* **(B) One move.**  A landing in the disc over `k`, `r` adds at most 1 to the factor of `k`.  It adds at most 1 to the factor of `x` too: this follows if `k` is not beyond the ray from `e` to `x`; otherwise `h` is strictly inside the circle over `k`, `r`, so `x` makes no long move, and `r` is on the ray from `f`.
* **(C) The long move past an outside robot**, where the count of #8096 broke, does no harm.  Let `x` land with a factor more than `κ + 1` over `k`, whose factor is more than `κ ≥ 2`, and let the ends rest since round `u`.  Suppose `k` moved since `u`.  It landed for the last time over a robot `k'` with a factor more than `κ - 1 ≥ 1`, so `k'` is outside; it is higher than `k` and nearer to `e`.
  By (A) `k'` does not move while `k` is lower.  So it is still nearer to `e` than `k` when `x` lands, against (A).  So `k` rests since `u`.
* **(D) The bound falls.**  If all factors are at most `κ ≥ 2` when the ends begin to rest, they are at most `κ + 1` until the next way out, and this way out divides them by 4.  So the bound comes down to 2, and from then on no factor is more than 3: all are near.  Then `sixGoalEndsLowLandings_goal` gives `Goal3`.

The text of the first half of `_land` follows `sixGoalEndsEpochs_landing`, with the factor 2 instead of 3.

## What is not covered

* **Item (2): whether `SixGoalEndsLowLandingsLeft` occurs in a run.**  No run that reaches it is given, and it is not shown to be impossible.  Neither `_goal` nor `_run` needs it.
* **Ends that go in again and again**: whether a run without `Goal3` exists at all.  No bound on the number of departures and no run with infinitely many.
* A bound on the number of rounds or epochs until `Goal3`, also over one `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Far landings over a `Pair` in which ways out stop: `_near` asks for ways out again and again.  (With six robots `_goal` holds in both cases.)
* That `Goal3` stays once it is reached; after `Goal3` nothing is said about the `Pair`.
* Other numbers of robots, except where the table says so.
* The algorithm as printed, and Theorem 1 of the paper.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingMany
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingExact
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLowLandings

noncomputable section

open Classical

/-! ## Real numbers -/

section Real

theorem sixGoalEndsFarLandings_posReal {x y : ℝ} (h : 0 < x * y) (x0 : 0 < x) : 0 < y := by
  by_contra g; push Not at g; nlinarith

/-- Two parts of a depth: one with the factor `σ`, one with the factor 1. -/
theorem sixGoalEndsFarLandings_addReal {σ U V d s : ℝ} (σ0 : 0 < σ) (hd : d ^ 2 ≤ σ * U) (hs : s ^ 2 ≤ V) : (d + s) ^ 2 ≤ (σ + 1) * (U + V) := by
  refine le_of_mul_le_mul_left ?_ σ0
  have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ σ + 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ σ * (σ + 1) by positivity)
  nlinarith [sq_nonneg (d - σ * s)]

/-- A landing at the distance `Y` and the depth `T`, in the disc over a level pair at the distances `A`, `R` and the depth `d`, if the nearer robot of the pair has the factor `σ`. -/
theorem sixGoalEndsFarLandings_pairReal {σ W A Y R d T : ℝ} (σ0 : 0 < σ) (A0 : 0 ≤ A) (AY : A ≤ Y) (RW : R ≤ W) (hd : d ^ 2 ≤ σ * (W * A)) (hT : (T - d) ^ 2 ≤ (Y - A) * (R - Y)) : T ^ 2 ≤ (σ + 1) * W * Y := by
  have h : (T - d) ^ 2 ≤ W * (Y - A) := hT.trans (by nlinarith [mul_nonneg (sub_nonneg.2 AY) (show 0 ≤ W - (R - Y) by linarith)])
  have := sixGoalEndsFarLandings_addReal σ0 hd h
  rw [show d + (T - d) = T by ring] at this
  exact this.trans (le_of_eq (by ring))

/-- The same if the robot that lands had the factor `σ` before, at the distance `X` and the depth `H`, and the nearer robot of the pair is not beyond the ray from the end to it. -/
theorem sixGoalEndsFarLandings_rayReal {σ W A X Y R H d T : ℝ} (σ0 : 0 < σ) (A0 : 0 ≤ A) (AX : A < X) (W0 : 0 ≤ W) (AY : A ≤ Y) (RW : R ≤ W) (d0 : 0 ≤ d) (hH : H ^ 2 ≤ σ * W * X) (ray : d * X ≤ H * A)
    (hT : (T - d) ^ 2 ≤ (Y - A) * (R - Y)) : T ^ 2 ≤ (σ + 1) * W * Y := by
  have X0 : 0 < X := by linarith
  refine sixGoalEndsFarLandings_pairReal σ0 A0 AY RW ?_ hT
  have h1 : (d * X) ^ 2 ≤ (H * A) ^ 2 := pow_le_pow_left₀ (by positivity) ray 2
  have h2 : H ^ 2 * A ^ 2 ≤ σ * W * X * A ^ 2 := mul_le_mul_of_nonneg_right hH (sq_nonneg A)
  have h3 : σ * W * X * A ^ 2 ≤ σ * W * X * (A * X) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ (show 0 < X ^ 2 by positivity)
  nlinarith

/-- The same if the nearer robot of the pair is beyond this ray and the move is short; `d = q H`, and the further robot of the pair is on the ray from the other end. -/
theorem sixGoalEndsFarLandings_shortReal {σ W A X Y R H T q : ℝ} (σ0 : 0 < σ) (A0 : 0 ≤ A) (X0 : 0 < X) (XW : X ≤ W) (AY : A ≤ Y) (q0 : 0 ≤ q) (q1 : q ≤ 1) (hH : H ^ 2 ≤ σ * W * X) (hR : R - X = (1 - q) * (W - X))
    (hY : 3 * (X - Y) ≤ (1 - q) * X) (hT : (T - q * H) ^ 2 ≤ (Y - A) * (R - Y)) : T ^ 2 ≤ (σ + 1) * W * Y := by
  have Y0 : 0 ≤ Y := by linarith
  have W0 : 0 ≤ W := by linarith
  have p0 : 0 ≤ 1 - q := by linarith
  have qX : q * X ≤ Y := by nlinarith
  have hd : (q * H) ^ 2 ≤ σ * (q * (W * Y)) := by
    have h1 := mul_le_mul_of_nonneg_left hH (sq_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left qX (show 0 ≤ σ * W * q by positivity)
    nlinarith
  have RY : R - Y ≤ (1 - q) * W := by nlinarith [mul_nonneg p0 X0.le]
  have hs : (T - q * H) ^ 2 ≤ (1 - q) * (W * Y) := by
    have h1 := mul_le_mul_of_nonneg_left RY (sub_nonneg.2 AY)
    have h2 := mul_nonneg A0 (mul_nonneg p0 W0)
    nlinarith
  have := sixGoalEndsFarLandings_addReal σ0 hd hs
  rw [show q * H + (T - q * H) = T by ring] at this
  exact this.trans (le_of_eq (by ring))

/-- On a chord from an inner point of the diameter to a point of the disc every place strictly between is strictly inside the disc. -/
theorem sixGoalEndsFarLandings_chordReal {α β m u v : ℝ} (α0 : 0 < α) (β0 : 0 < β) (u0 : 0 < u) (uv : u < v) (h : v ^ 2 ≤ (α + m * v) * (β - m * v)) : u ^ 2 < (α + m * u) * (β - m * u) := by
  have v0 : 0 < v := u0.trans uv
  have id : v * ((α + m * u) * (β - m * u) - u ^ 2) = (v - u) * (α * β) + u * ((α + m * v) * (β - m * v) - v ^ 2) + (1 + m ^ 2) * (u * (v - u) * v) := by ring
  have h1 : 0 < (v - u) * (α * β) := mul_pos (sub_pos.2 uv) (mul_pos α0 β0)
  have h2 : 0 ≤ u * ((α + m * v) * (β - m * v) - v ^ 2) := mul_nonneg u0.le (sub_nonneg.2 h)
  have h3 : 0 ≤ (1 + m ^ 2) * (u * (v - u) * v) := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg u0.le (sub_pos.2 uv).le) v0.le)
  exact sub_pos.1 (sixGoalEndsFarLandings_posReal (by linarith) v0)

/-- The hider on the ray from the end, if the nearer robot of the pair is beyond the ray. -/
theorem sixGoalEndsFarLandings_offReal {X H A R d t : ℝ} (H0 : 0 < H) (ray : H * A < d * X) (XR : X < R) (X0 : 0 < X) (t0 : 0 < t) (dH : d < H) (dt : d < (1 - t) * H) (h : (H - d) ^ 2 ≤ (X - A) * (R - X)) :
    ((1 - t) * H - d) ^ 2 < ((1 - t) * X - A) * (R - (1 - t) * X) := by
  have m1 : X / H * H = X := div_mul_cancel₀ X H0.ne'
  have a0 : 0 < X / H * d - A := by
    have : H * (X / H * d - A) = d * X - H * A := by linear_combination d * m1
    exact sixGoalEndsFarLandings_posReal (by linarith) H0
  have b0 : 0 < R - X / H * d := by
    have : X / H * d < X := by
      calc X / H * d < X / H * H := mul_lt_mul_of_pos_left dH (by positivity)
        _ = X := m1
    linarith
  have := sixGoalEndsFarLandings_chordReal (m := X / H) a0 b0 (sub_pos.2 dt) (show (1 - t) * H - d < H - d by nlinarith) (by
    rw [show X / H * d - A + X / H * (H - d) = X - A by linear_combination m1, show R - X / H * d - X / H * (H - d) = R - X by linear_combination -m1]; exact h)
  rwa [show X / H * d - A + X / H * ((1 - t) * H - d) = (1 - t) * X - A by linear_combination (1 - t) * m1, show R - X / H * d - X / H * ((1 - t) * H - d) = R - (1 - t) * X by linear_combination -(1 - t) * m1] at this

/-- A short sink from the disc has the factor 2. -/
theorem sixGoalEndsFarLandings_sinkReal {X X' W d t : ℝ} (X0 : 0 ≤ X) (XW : X ≤ W) (t0 : 0 ≤ t) (h1 : d ^ 2 ≤ X * (W - X)) (h2 : t ≤ d + X / 3) (h3 : 2 * X ≤ 3 * X') : t ^ 2 ≤ 2 * W * X' := by
  have e1 : t ^ 2 ≤ (d + X / 3) ^ 2 := pow_le_pow_left₀ t0 h2 2
  have e2 : (d + X / 3) ^ 2 ≤ 10 / 9 * d ^ 2 + 10 * (X / 3) ^ 2 := by nlinarith [sq_nonneg (d - 3 * X)]
  have e3 := mul_nonneg (X0.trans XW) (sub_nonneg.2 h3)
  nlinarith [mul_nonneg X0 X0, mul_nonneg X0 (sub_nonneg.2 XW), mul_nonneg X0 (X0.trans XW)]

end Real

/-! ## The factor of a place, and one blind move -/

section Move

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o σ ρ : ℝ} {a b e f h h' k l r v x z : Fin n} {A B K L y : P}

/-- **The factor of the place `y` for the end at `A` is more than `σ`**: the square of the depth is more than `σ` times the distance of the ends `A`, `B` times the distance to the column of `A`.  `o` is the side of `A`: `1` right, `-1` left. -/
def SixGoalEndsFarLandingsHigh (σ o : ℝ) (A B y : P) : Prop := σ * (o * A 0 - o * B 0) * (o * A 0 - o * y 0) < (y 1 - A 1) ^ 2

theorem SixGoalEndsFarLandingsHigh.mono (H : SixGoalEndsFarLandingsHigh σ o A B y) (h : ρ ≤ σ) (w : 0 ≤ o * A 0 - o * B 0) (d : 0 ≤ o * A 0 - o * y 0) : SixGoalEndsFarLandingsHigh ρ o A B y := by
  unfold SixGoalEndsFarLandingsHigh at H ⊢
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) w) d]

/-- The disc over a level pair, seen from the side `o`. -/
theorem sixGoalEndsFarLandings_disc (ho : o = 1 ∨ o = -1) : InDisc K L y ↔ (y 1 - K 1) ^ 2 ≤ (o * K 0 - o * y 0) * (o * y 0 - o * L 0) := by
  unfold InDisc midX radius
  rw [div_pow, sq_abs]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> nlinarith

theorem sixGoalEndsFarLandings_circ (ho : o = 1 ∨ o = -1) : OnCirc K L y ↔ (y 1 - K 1) ^ 2 = (o * K 0 - o * y 0) * (o * y 0 - o * L 0) := by
  unfold OnCirc midX radius
  rw [div_pow, sq_abs]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> nlinarith

/-- A place of the disc has the factor 1. -/
theorem sixGoalEndsFarLandings_inside (ho : o = 1 ∨ o = -1) (D : InDisc A B y) : ¬ SixGoalEndsFarLandingsHigh 1 o A B y := by
  have D := (sixGoalEndsFarLandings_disc ho).1 D
  unfold SixGoalEndsFarLandingsHigh
  nlinarith [sq_nonneg (o * A 0 - o * y 0)]

/-- **The blind move of `x` in a `Pair` with at most four robots between the ends**, seen from the side `o` of the end `e`: `k` and `r` are the level ends of its view, `h` hides `e`, `h'` hides `f`; `x` and its landing `y` are in the disc over `k`, `r`. -/
structure SixGoalEndsFarLandingsMove (o : ℝ) (p : Config n) (e f x k r h h' : Fin n) (y : P) : Prop where
  xi : x ≠ e ∧ x ≠ f
  ki : k ≠ e ∧ k ≠ f
  ri : r ≠ e ∧ r ≠ f
  ck : o * p x 0 < o * p k 0
  cr : o * p r 0 < o * p x 0
  lev : p k 1 = p r 1
  lx : p x 1 < p k 1
  ly : y 1 < p k 1
  dx : InDisc (p k) (p r) (p x)
  dy : InDisc (p k) (p r) y
  B : StageInside.Between p x h e
  B' : StageInside.Between p x h' f
  lh : p x 1 < p h 1
  lh' : p x 1 < p h' 1
  ch : o * p x 0 < o * p h 0
  ch' : o * p h' 0 < o * p x 0
  hh : h = k ∨ (p h 1 < p k 1 ∧ o * p h 0 < o * p k 0)
  hh' : h' = r ∨ (p h' 1 < p k 1 ∧ o * p r 0 < o * p h' 0)
  one : h = k ∨ h' = r
  all : ¬ (h = k ∧ h' = r) → ∀ v, v ≠ e → v ≠ f → v = x ∨ v = k ∨ v = r ∨ v = h ∨ v = h'
  short : h ≠ k → (p e 1 - p x 1) * (o * p e 0 - o * p k 0) < (p e 1 - p k 1) * (o * p e 0 - o * p x 0) → ∀ i, p i 0 ≠ p x 0 → |y 0 - p x 0| < |p i 0 - p x 0| / 3
  short' : h' ≠ r → (p f 1 - p x 1) * (o * p r 0 - o * p f 0) < (p f 1 - p k 1) * (o * p x 0 - o * p f 0) → ∀ i, p i 0 ≠ p x 0 → |y 0 - p x 0| < |p i 0 - p x 0| / 3

/-- The same move seen from the other end. -/
theorem SixGoalEndsFarLandingsMove.swap (S : SixGoalEndsFarLandingsMove o p e f x k r h h' y) : SixGoalEndsFarLandingsMove (-o) p f e x r k h' h y where
  xi := S.xi.symm
  ki := S.ri.symm
  ri := S.ki.symm
  ck := by linarith [S.cr]
  cr := by linarith [S.ck]
  lev := S.lev.symm
  lx := by rw [← S.lev]; exact S.lx
  ly := by rw [← S.lev]; exact S.ly
  dx := (fiveQuiet_disc_swap S.lev).1 S.dx
  dy := (fiveQuiet_disc_swap S.lev).1 S.dy
  B := S.B'
  B' := S.B
  lh := S.lh'
  lh' := S.lh
  ch := by linarith [S.ch']
  ch' := by linarith [S.ch]
  hh := S.hh'.imp id fun g => ⟨by rw [← S.lev]; exact g.1, by linarith [g.2]⟩
  hh' := S.hh.imp id fun g => ⟨by rw [← S.lev]; exact g.1, by linarith [g.2]⟩
  one := S.one.symm
  all := fun g v v1 v2 => by rcases S.all (fun g' => g g'.symm) v v2 v1 with h | h | h | h | h <;> simp [h]
  short := fun g g' => S.short' g (by rw [S.lev]; linarith)
  short' := fun g g' => S.short g (by rw [S.lev]; linarith)

/-- **(A) If the ends of the view hide both ends of the `Pair`, the robot is in the disc.** -/
theorem sixGoalEndsFarLandings_both (H : Pair o p e f) (xe : x ≠ e) (xf : x ≠ f) (B : StageInside.Between p x k e) (B' : StageInside.Between p x r f) (lev : p k 1 = p r 1) (D : InDisc (p k) (p r) (p x)) : InDisc (p e) (p f) (p x) := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  obtain ⟨t', t0', t1', e0', e1'⟩ := B'
  have low := H.low x xe xf
  have L := H.lev
  have tt : t = t' := by
    have : (t - t') * (p e 1 - p x 1) = 0 := by rw [L] at e1'; linear_combination lev - e1 + e1'
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst tt
  rw [sixGoalEndsFarLandings_disc H.ho] at D ⊢
  rw [e0, e1, e0'] at D
  refine le_of_mul_le_mul_left ?_ (show 0 < t ^ 2 by positivity)
  nlinarith

/-- A robot that hides an end, below the pair and on the ray, is not on the circle over the pair, if the nearer robot of the pair is beyond the ray. -/
theorem sixGoalEndsFarLandings_off (H : Pair o p e f) (xe : x ≠ e) (xf : x ≠ f) (B : StageInside.Between p x h e) (cr : o * p r 0 < o * p x 0) (lx : p x 1 < p k 1) (D : InDisc (p k) (p r) (p x)) (lo : p h 1 < p k 1)
    (ray : (p e 1 - p x 1) * (o * p e 0 - o * p k 0) < (p e 1 - p k 1) * (o * p e 0 - o * p x 0)) : ¬ OnCirc (p k) (p r) (p h) := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  have low := H.low x xe xf
  obtain ⟨-, x0⟩ := H.strict xe xf
  rw [sixGoalEndsFarLandings_disc H.ho] at D
  rw [sixGoalEndsFarLandings_circ H.ho, e0, e1]
  rw [e1] at lo
  intro C
  have := sixGoalEndsFarLandings_offReal (X := o * p e 0 - o * p x 0) (H := p e 1 - p x 1) (A := o * p e 0 - o * p k 0) (R := o * p e 0 - o * p r 0) (d := p e 1 - p k 1) (t := t) (by linarith) ray (by linarith) (by linarith) t0 (by linarith)
    (by linarith) (by nlinarith)
  nlinarith

/-- **A blind robot between the ends that moves makes the move above, or it was in the disc and sinks.** -/
theorem sixGoalEndsFarLandings_step (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (hx : x ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b)
    (hm : step5 χ n m col τ s p x ≠ p x) :
    (∃ k r h h', SixGoalEndsFarLandingsMove (-1) p a b x k r h h' (step5 χ n m col τ s p x)) ∨ InDisc (p a) (p b) (p x) ∧ step5 χ n m col τ s p x 1 < p a 1 ∧ ∃ k l, SixGoalEndsEpochsSink p x k l (step5 χ n m col τ s p x) := by
  obtain ⟨xa, xb⟩ := fiveQuiet_inner.1 hx
  obtain ⟨n1, n2⟩ := mid_not_outer H xa xb
  obtain ⟨k, r, h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp H hs xa xb na nb hm
  have ck := T.ck
  have cr := T.cr
  have ch := T.ch
  have ch' := T.ch'
  obtain ⟨k0, l0, V⟩ := sixGoalEndsEpochs_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, T.nh.1, T.sh, by linarith⟩ ⟨h', T.nh'.1, T.sh', by linarith⟩ ⟨h, T.nh.1, T.sh, T.lh⟩ hm
  have ck0 := V.ck
  have cl0 := V.cl
  have mem : ∀ {v}, SeesOpaque p x v → v ∈ fiveQuietInner a b := fun sv => fiveQuiet_inner.2 ⟨fun e => na (e ▸ sv), fun e => nb (e ▸ sv)⟩
  have hk := mem T.sk
  have hr := mem T.sr
  have hh := mem T.sh
  have hh' := mem T.sh'
  have ne0 : ∀ {i j : Fin n}, p i 0 < p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have ne1 : ∀ {i j : Fin n}, p i 1 < p j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have kr : k ≠ r := ne0 (by linarith)
  have kh' : k ≠ h' := ne0 (by linarith)
  have rh : r ≠ h := (ne0 (by linarith)).symm
  have hh2 : h ≠ h' := ne0 (by linarith)
  have one : h = k ∨ h' = r := by
    by_contra g
    push Not at g
    exact sixGoalCircle_five four hx hk hr hh hh' T.nk.symm T.nr.symm T.nh.1.symm T.nh'.1.symm kr g.1.symm kh' rh g.2.symm hh2
  obtain ⟨lx, D, below, kd⟩ := T.kind.resolve_left fun g => by
    rcases one with g' | g'
    · have := T.lh; rw [g', g] at this; exact lt_irrefl _ this
    · have := T.lh'; rw [g', ← T.lev, g] at this; exact lt_irrefl _ this
  have ek : k0 = k := by
    by_contra ne
    have w1 := below k0 (ne0 ck0) V.sk ne (ne0 (by linarith))
    by_cases g : l0 = r
    · rw [V.lev, g, ← T.lev] at w1; exact lt_irrefl _ w1
    · exact sixGoalCircle_five four hx hk hr (mem V.sk) (mem V.sl) T.nk.symm T.nr.symm (ne0 ck0).symm (ne0 cl0) kr (Ne.symm ne) (ne0 (by linarith)) (ne0 (by linarith)).symm (Ne.symm g) (ne0 (by linarith))
  subst ek
  have el : l0 = r := by
    by_contra ne
    have := below l0 (ne0 cl0).symm V.sl (ne0 (by linarith)).symm ne
    rw [V.lev] at this; exact lt_irrefl _ this
  subst el
  have both : h = k0 → h' = l0 → InDisc (p a) (p b) (p x) := fun g g' => sixGoalEndsFarLandings_both H xa xb (g ▸ T.B) (g' ▸ T.B') T.lev D
  obtain ⟨-, g2, g3⟩ := V.kind.resolve_left lx.ne
  have col1 : (∃ v, v ≠ x ∧ SeesOpaque p x v ∧ p v 0 = p x 0 ∧ p v 1 < p x 1) → InDisc (p a) (p b) (p x) := fun ⟨v, vx, sv, v0, v1⟩ => by
    have key : ∀ w, w ∈ fiveQuietInner a b → w ≠ x → p w 0 ≠ p x 0 → w = k0 ∨ w = l0 := fun w hw wx w0 => by
      by_contra g
      push Not at g
      exact sixGoalCircle_five four hx hk hr (mem sv) hw T.nk.symm T.nr.symm vx.symm wx.symm kr (ne0 (by linarith)) g.1.symm (ne0 (by linarith)).symm g.2.symm fun e => w0 (e ▸ v0)
    refine both ((key h hh T.nh.1 (by linarith)).resolve_right rh.symm) ((key h' hh' T.nh'.1 (by linarith)).resolve_left kh'.symm)
  have fin : InDisc (p k0) (p l0) (step5 χ n m col τ s p x) → ∃ k r h h', SixGoalEndsFarLandingsMove (-1) p a b x k r h h' (step5 χ n m col τ s p x) := fun D' => by
    have low : h ≠ k0 → p h 1 < p k0 1 := fun g => below h T.nh.1 T.sh g rh.symm
    have low' : h' ≠ l0 → p h' 1 < p k0 1 := fun g => below h' T.nh'.1 T.sh' kh'.symm g
    refine ⟨k0, l0, h, h', ⟨xa, xb⟩, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hr, ck, cr, T.lev, lx, g2, D, D', T.B, T.B', T.lh, T.lh', ch, ch', ?_, ?_, one, ?_, ?_, ?_⟩
    · by_cases g : h = k0
      · exact Or.inl g
      · exact Or.inr ⟨low g, (T.outk h T.nh.1 T.sh).resolve_right fun g' => by linarith [low g, g'.2]⟩
    · by_cases g : h' = l0
      · exact Or.inl g
      · exact Or.inr ⟨low' g, (T.outr h' T.nh'.1 T.sh').resolve_right fun g' => by linarith [low' g, g'.2, T.lev]⟩
    · intro g v v1 v2
      have hv := fiveQuiet_inner.2 ⟨v1, v2⟩
      by_contra c
      push Not at c
      obtain ⟨c1, c2, c3, c4, c5⟩ := c
      rcases not_and_or.1 g with g | g
      · exact sixGoalCircle_five four hx hk hr hh hv T.nk.symm T.nr.symm T.nh.1.symm c1.symm kr (Ne.symm g) c2.symm rh c3.symm c4.symm
      · exact sixGoalCircle_five four hx hk hr hh' hv T.nk.symm T.nr.symm T.nh'.1.symm c1.symm kr kh' c2.symm (Ne.symm g) c3.symm c5.symm
    · intro g ray
      rcases kd with S | ⟨-, C, -⟩
      · exact S.short
      · exact absurd (C h T.nh.1 T.sh g rh.symm) (sixGoalEndsFarLandings_off H xa xb T.B cr lx D (low g) ray)
    · intro g ray
      rcases kd with S | ⟨-, C, -⟩
      · exact S.short
      · refine absurd ((fiveEndlessRun_circ_swap T.lev).1 (C h' T.nh'.1 T.sh' kh'.symm g)) (sixGoalEndsFarLandings_off (fiveSettledRun_right H) xb xa T.B' (by linarith) (by rw [← T.lev]; exact lx) ((fiveQuiet_disc_swap T.lev).1 D) (by rw [← T.lev]; exact low' g) ?_)
        rw [← T.lev]; linarith
  rcases g3 with D' | g | ⟨v, w, sv, sw, v1, w1, v0, w0⟩
  · exact Or.inl (fin D')
  · exact (V.sink lx g).imp fin fun S => ⟨col1 g, g2.trans (fiveQuiet_low H hk), _, _, S⟩
  · exact (sixGoalCircle_five four hx hk hr (mem sv) (mem sw) T.nk.symm T.nr.symm (ne0 v0).symm (ne0 w0) kr (ne1 (by rw [v1]; exact lx)).symm (ne0 (by linarith)) (ne0 (by linarith)).symm (ne1 (by rw [w1, ← T.lev]; exact lx)).symm (ne0 (v0.trans w0))).elim

namespace SixGoalEndsFarLandingsMove

variable (S : SixGoalEndsFarLandingsMove o p e f x k r h h' y) (H : Pair o p e f)
include S H

/-- The landing is between the columns of the pair. -/
theorem cols : o * p r 0 ≤ o * y 0 ∧ o * y 0 ≤ o * p k 0 := by
  have D := (sq_nonneg _).trans ((sixGoalEndsFarLandings_disc H.ho).1 S.dy)
  have := S.ck
  have := S.cr
  constructor <;> by_contra g <;> push Not at g <;> nlinarith

/-- **(B) A blind move adds at most 1 to the factor of the robot `k` above it.** -/
theorem overPair (σ0 : 0 < σ) (N : ¬ SixGoalEndsFarLandingsHigh σ o (p e) (p f) (p k)) : ¬ SixGoalEndsFarLandingsHigh (σ + 1) o (p e) (p f) y := by
  unfold SixGoalEndsFarLandingsHigh at N ⊢
  push Not at N ⊢
  obtain ⟨-, k1⟩ := H.strict S.ki.1 S.ki.2
  obtain ⟨r0, -⟩ := H.strict S.ri.1 S.ri.2
  have D := (sixGoalEndsFarLandings_disc H.ho).1 S.dy
  have := sixGoalEndsFarLandings_pairReal (σ := σ) (W := o * p e 0 - o * p f 0) (A := o * p e 0 - o * p k 0) (Y := o * p e 0 - o * y 0) (R := o * p e 0 - o * p r 0) (d := p e 1 - p k 1) (T := p e 1 - y 1) σ0 (by linarith) (by linarith [(S.cols H).2]) (by linarith)
    (by nlinarith) (by nlinarith)
  nlinarith

/-- If `k` is beyond the ray from `e` to `x`, then `h` is not `k`, the move is short, and `r` is on the ray from `f`. -/
theorem ray (ry : (p e 1 - p x 1) * (o * p e 0 - o * p k 0) < (p e 1 - p k 1) * (o * p e 0 - o * p x 0)) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p e 1 - p k 1 = q * (p e 1 - p x 1) ∧ (o * p e 0 - o * p r 0) - (o * p e 0 - o * p x 0) = (1 - q) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p x 0)) ∧
      3 * ((o * p e 0 - o * p x 0) - (o * p e 0 - o * y 0)) ≤ (1 - q) * (o * p e 0 - o * p x 0) := by
  obtain ⟨x0, x1⟩ := H.strict S.xi.1 S.xi.2
  have xt := H.low x S.xi.1 S.xi.2
  have L := H.lev
  have cH := S.ch
  obtain ⟨t, t0, t1, e0, e1⟩ := S.B
  have hk : h ≠ k := fun g => by
    refine lt_irrefl _ (lt_of_le_of_lt (le_of_eq ?_) ry)
    rw [← g, e0, e1]; ring
  have sh := S.short hk ry h fun g => by rw [g] at cH; exact lt_irrefl _ cH
  have lo := (S.hh.resolve_left hk).1
  have hr := S.one.resolve_left hk
  obtain ⟨t', t0', t1', e0', e1'⟩ := S.B'
  rw [hr] at e0' e1'
  have X0 := sub_pos.2 x1
  have qd : p e 1 - p k 1 = (1 - t') * (p e 1 - p x 1) := by rw [S.lev, e1', L]; ring
  have tt : t < t' := by
    have : 0 < (t' - t) * (p e 1 - p x 1) := by rw [e1] at lo; linarith
    linarith [(pos_iff_pos_of_mul_pos this).2 (sub_pos.2 xt)]
  have a1 : o * y 0 - o * p x 0 ≤ |y 0 - p x 0| := by
    rcases H.ho with rfl | rfl
    · linarith [le_abs_self (y 0 - p x 0)]
    · linarith [neg_le_abs (y 0 - p x 0)]
  have a2 : |p h 0 - p x 0| = t * (o * p e 0 - o * p x 0) := by
    rcases H.ho with rfl | rfl
    · rw [abs_of_pos (by linarith), e0]; ring
    · rw [abs_of_neg (by linarith), e0]; ring
  rw [a2] at sh
  have a3 := mul_lt_mul_of_pos_right tt X0
  refine ⟨1 - t', by linarith, by linarith, qd, by rw [e0']; ring, ?_⟩
  linarith

/-- **(B) A blind move adds at most 1 to the factor of the robot that moves.** -/
theorem overOwn (σ0 : 0 < σ) (N : ¬ SixGoalEndsFarLandingsHigh σ o (p e) (p f) (p x)) : ¬ SixGoalEndsFarLandingsHigh (σ + 1) o (p e) (p f) y := by
  unfold SixGoalEndsFarLandingsHigh at N ⊢
  have N := not_lt.1 N
  refine not_lt.2 ?_
  obtain ⟨-, k1⟩ := H.strict S.ki.1 S.ki.2
  obtain ⟨r0, -⟩ := H.strict S.ri.1 S.ri.2
  obtain ⟨x0, x1⟩ := H.strict S.xi.1 S.xi.2
  have kt := H.low k S.ki.1 S.ki.2
  have ck := S.ck
  have D := (sixGoalEndsFarLandings_disc H.ho).1 S.dy
  obtain ⟨y0, y1⟩ := S.cols H
  have D' : ((p e 1 - y 1) - (p e 1 - p k 1)) ^ 2 ≤ ((o * p e 0 - o * y 0) - (o * p e 0 - o * p k 0)) * ((o * p e 0 - o * p r 0) - (o * p e 0 - o * y 0)) := by
    rw [show ((p e 1 - y 1) - (p e 1 - p k 1)) ^ 2 = (y 1 - p k 1) ^ 2 by ring]; exact D.trans (le_of_eq (by ring))
  rw [show (p x 1 - p e 1) ^ 2 = (p e 1 - p x 1) ^ 2 by ring] at N
  rw [show (y 1 - p e 1) ^ 2 = (p e 1 - y 1) ^ 2 by ring]
  by_cases ry : (p e 1 - p k 1) * (o * p e 0 - o * p x 0) ≤ (p e 1 - p x 1) * (o * p e 0 - o * p k 0)
  · exact sixGoalEndsFarLandings_rayReal σ0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) N ry D'
  obtain ⟨q, q0, q1, qd, qr, qm⟩ := S.ray H (not_le.1 ry)
  rw [qd] at D'
  exact sixGoalEndsFarLandings_shortReal σ0 (by linarith) (by linarith) (by linarith) (by linarith) q0 q1 N qr qm D'

/-- **(A) A blind robot outside the disc that moves is strictly the lowest one**, and `k` is strictly the nearest one to the end `e`. -/
theorem lowest (out : ¬ InDisc (p e) (p f) (p x)) (v1 : v ≠ e) (v2 : v ≠ f) : (v ≠ x → p x 1 < p v 1) ∧ (v ≠ k → o * p v 0 < o * p k 0) := by
  have nb : ¬ (h = k ∧ h' = r) := fun ⟨g, g'⟩ => out (sixGoalEndsFarLandings_both H S.xi.1 S.xi.2 (g ▸ S.B) (g' ▸ S.B') S.lev S.dx)
  have ck := S.ck
  have cr := S.cr
  have ch' := S.ch'
  rcases S.all nb v v1 v2 with g | g | g | g | g <;> rw [g]
  · exact ⟨fun g => absurd rfl g, fun _ => ck⟩
  · exact ⟨fun _ => S.lx, fun g => absurd rfl g⟩
  · exact ⟨fun _ => by rw [← S.lev]; exact S.lx, fun _ => by linarith⟩
  · exact ⟨fun _ => S.lh, fun g' => (S.hh.resolve_left g').2⟩
  · exact ⟨fun _ => S.lh', fun _ => by linarith⟩

end SixGoalEndsFarLandingsMove

end Move

/-! ## One round of a run -/

section Round

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o κ ρ : ℝ} {a b e f k v x : Fin n} {q r t u T : ℕ}

/-- `e` is the end of the `Pair` `a`, `b` on the side `o`, and `f` the other one. -/
def SixGoalEndsFarLandingsSide (o : ℝ) (a b e f : Fin n) : Prop := (o = -1 ∧ e = a ∧ f = b) ∨ (o = 1 ∧ e = b ∧ f = a)

theorem SixGoalEndsFarLandingsSide.pair {p : Config n} (S : SixGoalEndsFarLandingsSide o a b e f) (H : Pair (-1) p a b) : Pair o p e f := by
  rcases S with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact H
  · exact fiveSettledRun_right H

/-- **A robot that sees an end and moves, or that sinks from the disc, lands with the factor 2; every other move is the blind move above.** -/
theorem sixGoalEndsFarLandings_land (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (x1 : x ≠ e) (x2 : x ≠ f) (hm : c (r + 1) x ≠ c r x) :
    ¬ SixGoalEndsFarLandingsHigh 2 o (c r e) (c r f) (c (r + 1) x) ∨ ∃ k l h h', SixGoalEndsFarLandingsMove o (c r) e f x k l h h' (c (r + 1) x) := by
  obtain ⟨xa, xb⟩ : x ≠ a ∧ x ≠ b := by rcases S with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩; exacts [⟨x1, x2⟩, ⟨x2, x1⟩]
  have hx := fiveQuiet_inner.2 ⟨xa, xb⟩
  have hab := fiveQuiet_lt H
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hx
  have L := H.lev
  have two : (c (r + 1) x 1 - c r a 1) ^ 2 ≤ 2 * (c r b 0 - c r a 0) * (c (r + 1) x 0 - c r a 0) → (c (r + 1) x 1 - c r a 1) ^ 2 ≤ 2 * (c r b 0 - c r a 0) * (c r b 0 - c (r + 1) x 0) → ¬ SixGoalEndsFarLandingsHigh 2 o (c r e) (c r f) (c (r + 1) x) := fun g1 g2 => by
    unfold SixGoalEndsFarLandingsHigh
    rcases S with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · linarith
    · rw [L]; linarith
  have disc : InDisc (c r a) (c r b) (c (r + 1) x) → ¬ SixGoalEndsFarLandingsHigh 2 o (c r e) (c r f) (c (r + 1) x) := fun D => by
    have D := (inDisc_iff hab).1 D
    have D0 := (sq_nonneg _).trans D
    have : 0 ≤ c (r + 1) x 0 - c r a 0 ∧ 0 ≤ c r b 0 - c (r + 1) x 0 := by constructor <;> by_contra g <;> push Not at g <;> nlinarith
    exact two (by nlinarith [mul_nonneg this.1 this.1, mul_nonneg this.1 this.2]) (by nlinarith [mul_nonneg this.2 this.2, mul_nonneg this.1 this.2])
  obtain ⟨s, hs, es⟩ := hr.step r
  by_cases so : SeesOpaque (c r) x a ∨ SeesOpaque (c r) x b
  · left
    have hp := hr.inj r
    rw [es] at hm two disc ⊢
    rcases sixGoalUnseen_kind hχ hp H hs xa xb so hm with ⟨sa, sb, M⟩ | ⟨-, -, h, -⟩
    swap
    · exact disc h
    rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
    swap
    · exact disc h
    rcases fiveSettledRun_drop hχ hp H hs xa xb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
    · exact disc (le_of_eq hO)
    have h1 := dh a j0.ne
    have h2 := dh b j1.ne'
    have s1 := M.short a j0.ne
    have s2 := M.short b j1.ne'
    rw [abs_of_neg (sub_neg.2 j0)] at h1 s1
    rw [abs_of_pos (sub_pos.2 j1)] at h2 s2
    have hD := (inDisc_iff hab).1 M.disc
    have low := M.low
    generalize step5 χ n m col (σ r) s (c r) x = y at *
    obtain ⟨t1, t2⟩ := abs_lt.1 s1
    obtain ⟨t3, t4⟩ := abs_lt.1 s2
    have X := sixGoalEndsFarLandings_sinkReal (X := c r x 0 - c r a 0) (X' := y 0 - c r a 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r x 1) (t := c r a 1 - y 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    have Y := sixGoalEndsFarLandings_sinkReal (X := c r b 0 - c r x 0) (X' := c r b 0 - y 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r x 1) (t := c r a 1 - y 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    exact two (by nlinarith) (by nlinarith)
  obtain ⟨na, nb⟩ := not_or.1 so
  rw [es] at hm two disc ⊢
  rcases sixGoalEndsFarLandings_step hχ (hr.inj r) hs H four hx na nb hm with ⟨k, l, h, h', M⟩ | ⟨D, up, k, l, K⟩
  · right
    rcases S with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨k, l, h, h', M⟩
    · have := M.swap
      rw [neg_neg] at this
      exact ⟨l, k, h', h, this⟩
  left
  have low := fiveQuiet_low H hx
  rw [inDisc_iff hab] at D
  generalize step5 χ n m col (σ r) s (c r) x = y at *
  have up := up.le
  have wa := K.wide a (by linarith)
  have wb := K.wide b (by linarith)
  have da := K.deep a (by linarith)
  have db := K.deep b (by linarith)
  rw [abs_of_neg (by linarith : c r a 0 - c r x 0 < 0)] at wa da
  rw [abs_of_pos (by linarith : 0 < c r b 0 - c r x 0)] at wb db
  have w1 := le_abs_self (y 0 - c r x 0)
  have w2 := neg_le_abs (y 0 - c r x 0)
  have X := sixGoalEndsFarLandings_sinkReal (X := c r x 0 - c r a 0) (X' := y 0 - c r a 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r x 1) (t := c r a 1 - y 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
  have Y := sixGoalEndsFarLandings_sinkReal (X := c r b 0 - c r x 0) (X' := c r b 0 - y 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r x 1) (t := c r a 1 - y 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
  exact two (by nlinarith) (by nlinarith)

/-- **A landing with a factor more than `κ + 1`, `κ ≥ 1`**: both the robot that moves and the robot `k` of the pair above it on the side of the end had a factor more than `κ` for this end. -/
theorem sixGoalEndsFarLandings_from (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (x1 : x ≠ e) (x2 : x ≠ f) (hm : c (r + 1) x ≠ c r x) (κ1 : 1 ≤ κ)
    (F : SixGoalEndsFarLandingsHigh (κ + 1) o (c r e) (c r f) (c (r + 1) x)) :
    ∃ k l h h', SixGoalEndsFarLandingsMove o (c r) e f x k l h h' (c (r + 1) x) ∧ SixGoalEndsFarLandingsHigh κ o (c r e) (c r f) (c r k) ∧ SixGoalEndsFarLandingsHigh κ o (c r e) (c r f) (c r x) := by
  have G := S.pair H
  have K0 : 0 < κ := by linarith
  rcases sixGoalEndsFarLandings_land hχ hr four H S x1 x2 hm with g | ⟨k, l, h, h', M⟩
  · refine absurd F fun F => ?_
    by_cases w : 0 ≤ o * c r e 0 - o * c (r + 1) x 0
    · exact g (F.mono (by linarith) (by linarith [G.lt]) w)
    · unfold SixGoalEndsFarLandingsHigh at g
      push Not at g w
      have := (sq_nonneg _).trans g
      nlinarith [mul_pos (sub_pos.2 G.lt) (neg_pos.2 w)]
  · exact ⟨k, l, h, h', M, by_contra fun N => M.overPair G K0 N F, by_contra fun N => M.overOwn G K0 N F⟩

/-- **(A) An outside robot moves only if it is strictly the lowest one of the robots between the ends.** -/
theorem sixGoalEndsFarLandings_lowest (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (hx : x ∈ fiveQuietInner a b) (hm : c (r + 1) x ≠ c r x) (out : ¬ InDisc (c r a) (c r b) (c r x)) (hv : v ∈ fiveQuietInner a b) (vx : v ≠ x) :
    c r x 1 < c r v 1 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨xa, xb⟩ := fiveQuiet_inner.1 hx
  obtain ⟨va, vb⟩ := fiveQuiet_inner.1 hv
  rw [es] at hm
  have so : ¬ (SeesOpaque (c r) x a ∨ SeesOpaque (c r) x b) := fun so => out ((inDisc_iff (fiveQuiet_lt H)).2 ((pair_mid hχ (hr.inj r) H hs xa xb so).resolve_left hm).2.2.1)
  obtain ⟨na, nb⟩ := not_or.1 so
  rcases sixGoalEndsFarLandings_step hχ (hr.inj r) hs H four hx na nb hm with ⟨k, l, h, h', M⟩ | ⟨D, -⟩
  · exact (M.lowest H out va vb).1 vx
  · exact absurd D out

/-- **Low landings are far landings**: no robot from outside the disc sinks above a robot of its column. -/
theorem sixGoalEndsFarLandings_low (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) : SixGoalEndsReturnLow (c r) (c (r + 1)) a b ↔ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b := by
  refine ⟨fun ⟨z, hz, hm, h⟩ => ⟨z, hz, hm, h.resolve_left ?_⟩, sixGoalEndsLowLandings_smaller⟩
  rintro ⟨out, v, hv, -, v1⟩
  exact lt_asymm v1 (sixGoalEndsFarLandings_lowest hχ hr four H hz hm out hv fun g => by rw [g] at v1; exact lt_irrefl _ v1)

/-! ## Rounds in which the ends rest -/

/-- **(C) A landing with a factor more than `κ + 1`, `κ ≥ 2`, while the ends rest since round `u`**: some robot had a factor more than `κ` already in round `u`. -/
theorem sixGoalEndsFarLandings_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, u ≤ r → Pair (-1) (c r) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (ut : u ≤ t) (E : ∀ r, u ≤ r → r ≤ t → c r e = c u e ∧ c r f = c u f)
    (x1 : x ≠ e) (x2 : x ≠ f) (hm : c (t + 1) x ≠ c t x) (κ2 : 2 ≤ κ) (F : SixGoalEndsFarLandingsHigh (κ + 1) o (c u e) (c u f) (c (t + 1) x)) : ∃ k, k ≠ e ∧ k ≠ f ∧ SixGoalEndsFarLandingsHigh κ o (c u e) (c u f) (c u k) := by
  have ho : o = 1 ∨ o = -1 := by rcases S with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have inn : ∀ {v}, v ≠ e → v ≠ f → v ∈ fiveQuietInner a b := fun {v} v1 v2 => by
    rcases S with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [fiveQuiet_inner.2 ⟨v1, v2⟩, fiveQuiet_inner.2 ⟨v2, v1⟩]
  have out : ∀ {r v} {κ : ℝ}, u ≤ r → r ≤ t → v ≠ e → v ≠ f → 1 ≤ κ → SixGoalEndsFarLandingsHigh κ o (c u e) (c u f) (c r v) → ¬ InDisc (c r e) (c r f) (c r v) := fun {r v κ} h1 h2 v1 v2 k1 G D => by
    have Q := S.pair (P r h1)
    obtain ⟨g1, g2⟩ := E r h1 h2
    rw [← g1, ← g2] at G
    exact sixGoalEndsFarLandings_inside ho D (G.mono k1 (by linarith [Q.lt]) (by linarith [(Q.strict v1 v2).2]))
  have disc : ∀ {r v}, u ≤ r → (InDisc (c r e) (c r f) (c r v) ↔ InDisc (c r a) (c r b) (c r v)) := fun {r v} h1 => by
    rcases S with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [Iff.rfl, fiveQuiet_disc_swap (P r h1).lev]
  obtain ⟨g1, g2⟩ := E t ut le_rfl
  rw [← g1, ← g2] at F
  obtain ⟨k, l, h, h', M, Fk, Fx⟩ := sixGoalEndsFarLandings_from hχ hr four (P t ut) S x1 x2 hm (by linarith) F
  have near := fun v v1 v2 => (M.lowest (v := v) (S.pair (P t ut)) (out ut le_rfl x1 x2 (by linarith) (by rw [← g1, ← g2]; exact Fx)) v1 v2).2
  rw [g1, g2] at Fk
  refine ⟨k, M.ki.1, M.ki.2, ?_⟩
  suffices rest : c t k = c u k by rwa [rest] at Fk
  by_contra moved
  -- the last move of `k`
  obtain ⟨t0, ut0, t0t, mk, rest⟩ : ∃ t0, u ≤ t0 ∧ t0 < t ∧ c (t0 + 1) k ≠ c t0 k ∧ ∀ r, t0 + 1 ≤ r → r ≤ t → c r k = c (t0 + 1) k := by
    clear near M F Fk Fx hm g1 g2 out E
    induction t, ut using Nat.le_induction with
    | base => exact absurd rfl moved
    | succ t ut ih =>
      by_cases g : c (t + 1) k = c t k
      · obtain ⟨t0, h1, h2, h3, h4⟩ := ih (by rwa [g] at moved)
        refine ⟨t0, h1, by omega, h3, fun r r1 r2 => ?_⟩
        rcases Nat.lt_or_ge r (t + 1) with g' | g'
        · exact h4 r r1 (by omega)
        · rw [show r = t + 1 by omega, g]; exact h4 t (by omega) le_rfl
      · exact ⟨t, ut, by omega, g, fun r r1 r2 => by rw [show r = t + 1 by omega]⟩
  obtain ⟨g1', g2'⟩ := E t0 ut0 t0t.le
  have F0 : SixGoalEndsFarLandingsHigh (κ - 1 + 1) o (c t0 e) (c t0 f) (c (t0 + 1) k) := by rw [g1', g2', sub_add_cancel, ← rest t (by omega) le_rfl]; exact Fk
  obtain ⟨k', l', i, i', M', Fk', Fkk⟩ := sixGoalEndsFarLandings_from hχ hr four (P t0 ut0) S M.ki.1 M.ki.2 mk (by linarith) F0
  rw [g1', g2'] at Fk'
  have kk : k ≠ k' := fun g => by have := M'.ck; rw [← g] at this; exact lt_irrefl _ this
  have stay : ∀ r, t0 ≤ r → r ≤ t → c r k' = c t0 k' := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h1 ih =>
      intro h2
      have ih := ih (by omega)
      by_contra g
      have ur : u ≤ r := by omega
      have w := sixGoalEndsFarLandings_lowest hχ hr four (P r ur) (inn M'.ki.1 M'.ki.2) (by rw [ih]; exact g) (fun D => out ur (by omega) M'.ki.1 M'.ki.2 (show 1 ≤ κ - 1 by linarith) (by rw [ih]; exact Fk') ((disc ur).2 D)) (inn M.ki.1 M.ki.2) kk
      rw [ih] at w
      rcases Nat.eq_or_lt_of_le h1 with g' | g'
      · rw [← g'] at w; exact lt_asymm w M'.lx
      · rw [rest r (by omega) (by omega)] at w; exact lt_asymm w M'.ly
  have w := near k' M'.ki.1 M'.ki.2 kk.symm
  rw [stay t t0t.le le_rfl, rest t (by omega) le_rfl] at w
  linarith [(M'.cols (S.pair (P t0 ut0))).2]

/-- **The ends rest from round `u` to round `r`, and in round `u` all robots between them had at most the factor `κ`** for the end `e`; for some `u` between `T` and `r`. -/
def SixGoalEndsFarLandingsCalm (κ o : ℝ) (c : ℕ → Config n) (e f : Fin n) (T r : ℕ) : Prop :=
  ∃ u, T ≤ u ∧ u ≤ r ∧ (∀ q, u ≤ q → q ≤ r → c q e = c u e ∧ c q f = c u f) ∧ ∀ v, v ≠ e → v ≠ f → ¬ SixGoalEndsFarLandingsHigh κ o (c u e) (c u f) (c u v)

/-- **(D) Then all have at most the factor `κ + 1`**, before and after round `r`, for the ends before it. -/
theorem SixGoalEndsFarLandingsCalm.value (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (κ2 : 2 ≤ κ) (C : SixGoalEndsFarLandingsCalm κ o c e f T r)
    (v1 : v ≠ e) (v2 : v ≠ f) : ¬ SixGoalEndsFarLandingsHigh (κ + 1) o (c r e) (c r f) (c r v) ∧ ¬ SixGoalEndsFarLandingsHigh (κ + 1) o (c r e) (c r f) (c (r + 1) v) := by
  obtain ⟨u, Tu, ur, E, N⟩ := C
  have key : ∀ q, u ≤ q → q ≤ r + 1 → ¬ SixGoalEndsFarLandingsHigh (κ + 1) o (c u e) (c u f) (c q v) := fun q h1 => by
    induction q, h1 using Nat.le_induction with
    | base =>
      have Q := S.pair (P u Tu)
      exact fun _ G => N v v1 v2 (G.mono (by linarith) (by linarith [Q.lt]) (by linarith [(Q.strict v1 v2).2]))
    | succ q h1 ih =>
      intro h2 G
      by_cases g : c (q + 1) v = c q v
      · exact ih (by omega) (by rwa [g] at G)
      · obtain ⟨k, k1, k2, Fk⟩ := sixGoalEndsFarLandings_window hχ hr four (fun r h => P r (Tu.trans h)) S h1 (fun r r1 r2 => E r r1 (by omega)) v1 v2 g κ2 G
        exact N k k1 k2 Fk
  obtain ⟨g1, g2⟩ := E r ur le_rfl
  rw [g1, g2]
  exact ⟨key r ur (by omega), key (r + 1) (by omega) le_rfl⟩

/-- What the ends do in a round, seen from the side `o`. -/
theorem sixGoalEndsFarLandings_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (hv : v ∈ fiveQuietInner a b) :
    o * c r e 0 ≤ o * c (r + 1) e 0 ∧ c (r + 1) e 1 = c r e 1 ∧ (c (r + 1) e = c r e ∧ c (r + 1) f = c r f ∨ 4 * (o * c r e 0 - o * c r f 0) ≤ o * c (r + 1) e 0 - o * c (r + 1) f 0) ∧ (SixGoalEndsMoveRound (c r) (c (r + 1)) → ¬ (c (r + 1) e = c r e ∧ c (r + 1) f = c r f)) := by
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hv)
  have w := sixGoalEndsMove_who (q := c (r + 1)) H
  have l2 : c (r + 1) b 1 = c r b 1 := by rw [K.lev, l1, H.lev]
  by_cases M : SixGoalEndsMoveRound (c r) (c (r + 1))
  · have W := W M
    have w := w.1 M
    rcases S with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by linarith, l1, Or.inr (by linarith), fun _ g => w.elim (fun h => h g.1) fun h => h g.2⟩
    · exact ⟨by linarith, l2, Or.inr (by linarith), fun _ g => w.elim (fun h => h g.2) fun h => h g.1⟩
  · have w := not_or.1 fun h => M (w.2 h)
    rw [not_not, not_not] at w
    rcases S with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by linarith, l1, Or.inl w, fun h => absurd h M⟩
    · exact ⟨by linarith, l2, Or.inl w.symm, fun h => absurd h M⟩

/-- **(D) The next round**: the bound stays if the ends rest, and a way out divides `κ + 1` by 4. -/
theorem SixGoalEndsFarLandingsCalm.next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (S : SixGoalEndsFarLandingsSide o a b e f) (hv : v ∈ fiveQuietInner a b) (κ2 : 2 ≤ κ)
    (C : SixGoalEndsFarLandingsCalm κ o c e f T r) : (¬ SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsFarLandingsCalm κ o c e f T (r + 1)) ∧ (SixGoalEndsMoveRound (c r) (c (r + 1)) → ∀ ρ, κ + 1 ≤ 4 * ρ → SixGoalEndsFarLandingsCalm ρ o c e f T (r + 1)) := by
  have Tr : T ≤ r := by obtain ⟨u, h1, h2, -⟩ := C; exact h1.trans h2
  have V := fun v v1 v2 => (C.value (v := v) hχ hr four P S κ2 v1 v2).2
  obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsFarLandings_ends hχ hr (P r Tr) (P (r + 1) (by omega)) S hv
  have H := S.pair (P r Tr)
  have K := S.pair (P (r + 1) (by omega))
  constructor
  · intro M
    have st : c (r + 1) e = c r e ∧ c (r + 1) f = c r f := by
      have w := not_or.1 fun h => M ((sixGoalEndsMove_who H).2 h)
      rwa [not_not, not_not] at w
    obtain ⟨u, Tu, ur, E, N⟩ := C
    refine ⟨u, Tu, by omega, fun q q1 q2 => ?_, N⟩
    rcases Nat.lt_or_ge q (r + 1) with g | g
    · exact E q q1 (by omega)
    · rw [show q = r + 1 by omega, st.1, st.2]; exact E r ur le_rfl
  · intro M ρ hρ
    have W := g3.resolve_left (g4 M)
    refine ⟨r + 1, by omega, le_rfl, fun q q1 q2 => by rw [show q = r + 1 by omega]; exact ⟨rfl, rfl⟩, fun v v1 v2 G => V v v1 v2 ?_⟩
    unfold SixGoalEndsFarLandingsHigh at G ⊢
    rw [g2] at G
    refine lt_of_le_of_lt ?_ G
    have w0 : 0 < o * c r e 0 - o * c r f 0 := by linarith [H.lt]
    have x0 : 0 < o * c (r + 1) e 0 - o * c (r + 1) v 0 := by linarith [(K.strict v1 v2).2]
    have r0 : 0 < ρ := by linarith
    have a1 : (κ + 1) * (o * c r e 0 - o * c r f 0) ≤ ρ * (o * c (r + 1) e 0 - o * c (r + 1) f 0) := by nlinarith [mul_le_mul_of_nonneg_left W r0.le, mul_le_mul_of_nonneg_right hρ w0.le]
    have a2 : 0 ≤ (κ + 1) * (o * c r e 0 - o * c r f 0) := mul_nonneg (by linarith) w0.le
    calc (κ + 1) * (o * c r e 0 - o * c r f 0) * (o * c r e 0 - o * c (r + 1) v 0) ≤ (κ + 1) * (o * c r e 0 - o * c r f 0) * (o * c (r + 1) e 0 - o * c (r + 1) v 0) := mul_le_mul_of_nonneg_left (by linarith) a2
      _ ≤ _ := mul_le_mul_of_nonneg_right a1 x0.le

/-- **(D) All have at most the factor 3 from some round on**, for the end on the side `o`, if one `Pair` stays and ways out come again and again. -/
theorem sixGoalEndsFarLandings_settle (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (S : SixGoalEndsFarLandingsSide o a b e f) :
    ∃ U, T ≤ U ∧ ∀ r, U ≤ r → ∀ v ∈ fiveQuietInner a b, ¬ SixGoalEndsFarLandingsHigh 3 o (c r e) (c r f) (c r v) := by
  by_cases em : ∃ v, v ∈ fiveQuietInner a b
  swap
  · exact ⟨T, le_rfl, fun r _ v hv => absurd ⟨v, hv⟩ em⟩
  obtain ⟨w, hw⟩ := em
  have keep : ∀ {κ : ℝ} {r : ℕ}, 2 ≤ κ → SixGoalEndsFarLandingsCalm κ o c e f T r → ∀ q, r ≤ q → SixGoalEndsFarLandingsCalm κ o c e f T q := fun {κ r} κ2 C q h => by
    induction q, h using Nat.le_induction with
    | base => exact C
    | succ q h ih =>
      by_cases g : SixGoalEndsMoveRound (c q) (c (q + 1))
      · exact (ih.next hχ hr four P S hw κ2).2 g κ (by linarith)
      · exact (ih.next hχ hr four P S hw κ2).1 g
  have down : ∀ N : ℕ, ∀ r, T ≤ r → SixGoalEndsFarLandingsCalm (N + 2) o c e f T r → ∃ U, T ≤ U ∧ SixGoalEndsFarLandingsCalm 2 o c e f T U := fun N => by
    induction N with
    | zero => exact fun r Tr C => ⟨r, Tr, by simpa using C⟩
    | succ N ih =>
      intro r Tr C
      have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
      push_cast at C
      obtain ⟨q, rq, g⟩ := M r Tr
      exact ih (q + 1) (by omega) (((keep (by linarith) C q rq).next hχ hr four P S hw (by linarith)).2 g _ (by linarith))
  have H := S.pair (P T le_rfl)
  have first : ∀ v, ∃ N : ℕ, v ≠ e → v ≠ f → ¬ SixGoalEndsFarLandingsHigh N o (c T e) (c T f) (c T v) := fun v => by
    by_cases g : v ≠ e ∧ v ≠ f
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ g⟩
    have x0 := mul_pos (sub_pos.2 H.lt) (sub_pos.2 (H.strict g.1 g.2).2)
    obtain ⟨N, hN⟩ := exists_nat_ge ((c T v 1 - c T e 1) ^ 2 / ((o * c T e 0 - o * c T f 0) * (o * c T e 0 - o * c T v 0)))
    refine ⟨N, fun _ _ G => ?_⟩
    rw [div_le_iff₀ x0] at hN
    unfold SixGoalEndsFarLandingsHigh at G
    linarith
  choose N hN using first
  obtain ⟨U, TU, C⟩ := down (Finset.univ.sup N) T le_rfl ⟨T, le_rfl, le_rfl, fun q q1 q2 => by rw [show q = T by omega]; exact ⟨rfl, rfl⟩, fun v v1 v2 G => hN v v1 v2 (G.mono (by
    have : (N v : ℝ) ≤ (Finset.univ.sup N : ℕ) := Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ v))
    linarith) (by linarith [H.lt]) (by linarith [(H.strict v1 v2).2]))⟩
  refine ⟨U, TU, fun r Ur v hv => ?_⟩
  obtain ⟨va, vb⟩ := fiveQuiet_inner.1 hv
  obtain ⟨v1, v2⟩ : v ≠ e ∧ v ≠ f := by rcases S with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩; exacts [⟨va, vb⟩, ⟨vb, va⟩]
  have := ((keep le_rfl C r Ur).value hχ hr four P S le_rfl v1 v2).1
  rwa [show (2 : ℝ) + 1 = 3 by norm_num] at this

/-- **Far landings come only finitely often over one `Pair`** in which ways out come again and again: from some round on all robots between the ends are near, and no landing is far. -/
theorem sixGoalEndsFarLandings_near (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) :
    ∃ U, T ≤ U ∧ ∀ r, U ≤ r → (∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r v)) ∧ ¬ SixGoalEndsLowLandingsFar (c r) (c (r + 1)) a b := by
  obtain ⟨U, TU, h1⟩ := sixGoalEndsFarLandings_settle hχ hr four P M (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨U', TU', h2⟩ := sixGoalEndsFarLandings_settle hχ hr four P M (Or.inr ⟨rfl, rfl, rfl⟩)
  have N : ∀ r, max U U' ≤ r → ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r v) := fun r h v hv => by
    have H := P r (TU.trans ((le_max_left _ _).trans h))
    obtain ⟨v0, v1⟩ := fiveQuiet_strict H hv
    have g1 := h1 r ((le_max_left _ _).trans h) v hv
    have g2 := h2 r ((le_max_right _ _).trans h) v hv
    unfold SixGoalEndsFarLandingsHigh at g1 g2
    rw [H.lev] at g2
    exact ⟨v0.le, v1.le, by linarith, by linarith⟩
  exact ⟨max U U', TU.trans (le_max_left _ _), fun r h => ⟨N r h, fun ⟨z, hz, _, far⟩ => far (N (r + 1) (by omega) z hz)⟩⟩

end Round

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {T : ℕ}

/-- **One `Pair` that stays for ever leads to `Goal3`**, whatever lands. -/
theorem sixGoalEndsFarLandings_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨U, TU, N⟩ := sixGoalEndsFarLandings_near hχ hr (sixGoalEndsNever_card (P T le_rfl).ne.symm).le P (sixGoalEndsReturn_busy hχ hr never)
  obtain ⟨r, h1, h2⟩ := sixGoalEndsLowLandings_goal hχ hr (fun r h => P r (TU.trans h)) fun r h => (N r h).2
  exact never r (TU.trans h1) h2

/-- **A fair run of six robots that never reaches `Goal3` has an end that goes in again and again**, from every start. -/
theorem sixGoalEndsFarLandings_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1)) := by
  by_contra h
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, P⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  obtain ⟨r, h2, h3⟩ := sixGoalEndsFarLandings_goal hχ hr P
  exact never r ((le_max_right _ _).trans (h1.trans h2)) h3

/-- **If an end goes in only finitely often, `Goal3` comes**, at arbitrarily late rounds. -/
theorem sixGoalEndsFarLandings_finite (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (D : ∀ r, T ≤ r → ¬ Departure (c r) (c (r + 1))) : ∀ U, ∃ r, U ≤ r ∧ Goal3 6 m col (c r) := fun U => by
  by_contra never
  push Not at never
  obtain ⟨r, h1, h2⟩ := sixGoalEndsFarLandings_run hχ hr never T
  exact D r h1 h2

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings
