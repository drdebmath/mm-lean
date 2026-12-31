module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne

/-!
# Six robots with the same two ends: a late way out of one end leads to `Goal3` when all four other robots share the column next to it, and what is left of the late ways out

Hub task #8039 (continues #8014, `Opaque/SixGoalEndsMovingFew.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL: items (2) and (3) of the task in full, item (1) OPEN.**  A late way out moves one end or both.  Both ends: `SixGoalEndsBothOne.lean`.  One end, at most two robots in the column next to it: `SixGoalEndsMovingFew.lean`.  Left were three or four robots in that column (`SixGoalEndsMovingFewLeft`).
* **Four robots there: SOLVED, for every choice** (`_four`).
* **All late ways out in one statement** (`_goal`, `_left`, `_all`): `Goal3` comes, or the round is in the new residual `SixGoalEndsMovingManyLeft`.
* **OPEN: exactly three robots there** (item (1)).  Nothing about them is proved here except that they are what is left (`_shape`).

**That the two ends stay a `Pair` for ever is a HYPOTHESIS** of every theorem here that gives `Goal3`; no theorem here shows it.
The new residual lies in the old one (`_smaller`).  What is taken out is settled: such a round leads to `Goal3` under the hypotheses of `_four`.  It is strictly smaller: an admitted run has a round that is in the old one only (`_occurs`).  It is still a condition on a ROUND (two successive configurations), not on one state.

## Words

`a`, `b` are the two ends, on one level, and all other robots are below them; "the four" are the robots between them (`fiveQuietInner a b`).  The disc has the segment of the ends as its diameter.  A robot is loose if it is strictly inside the disc, and its depth is its distance to the line of the ends.  A clean round is `SixGoalInsideMovesClean`.
A robot is near (`SixGoalEndsEpochsNear`) if it is so for both ends, see `SixGoalEndsEpochs.lean`; a low landing is `SixGoalEndsReturnLow`; `SixGoalEndsLateOneEnd` says that exactly one end moves in the round, `SixGoalEndsBothSharedOne` that all four are in one column.
`SixGoalEndsMovingManyAt W β ρ` ("the state") bounds the first width by `W`, the first depth by `β` and the distance to the columns of the ends by `ρ`.  With it go `SixGoalEndsMovingManyShort` ("short": no long step was made) and `SixGoalEndsMovingManyLate` ("late": one was made); `SixGoalEndsMovingManyApart` is the state with one of them.  `SixGoalEndsMovingManySingle t d` ("single") is the state while all four are in one column; `SixGoalEndsMovingManyState` is single or apart.

## Status

The theorems `_four`, `_goal`, `_left`, `_all`, `_begin`, `_stay` have the hypotheses `Chooser χ` and `Run (step5 χ) col σ c`.  They are not repeated.  "One round" is the hypothesis `SixGoalEveryStartRound` (a round of `step5` with distinct robots, a `Pair (-1)` before and after it, both ends at rest) and that some robot is loose before it.  "Four" is: four robots between the ends.  There is no computation and no search; everything is a proof.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end after which all four are in one column** | `sixGoalEndsMovingMany_four` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); all four in one column after it (`SixGoalEndsBothSharedOne`).  Low landings are not excluded by hypothesis |
| **`Goal3` after ONE late way out, of one end or of both, or the round is in the new residual** | `sixGoalEndsMovingMany_goal` | PROVED for six robots.  Hypotheses: the same `Pair (-1)` from `s` on; all four near before round `s`; no low landing in it; an end moves in it (`SixGoalEndsMoveRound`) |
| **every late way out in a run without `Goal3` is in the new residual** | `sixGoalEndsMovingMany_left` | PROVED for six robots, from some round `S ≥ T` on.  Hypotheses: the same `Pair (-1)` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsMovingMany_all` | PROVED for six robots.  Hypotheses: the same `Pair (-1)` from `T` on; always at least three of the four in the disc; no round from `T` on is in `SixGoalEndsMovingManyLeft` |
| the new residual lies in the old one | `sixGoalEndsMovingMany_smaller` | PROVED.  `SixGoalEndsMovingManyLeft` |
| what is taken out was in the old one | `sixGoalEndsMovingMany_old` | PROVED.  Four; exactly one end moves; all four in one column after the round |
| the shape of the new one: one end moves, exactly three robots share the outermost column next to it, the fourth is strictly nearer to the end that rests | `sixGoalEndsMovingMany_shape` | PROVED.  Four; `SixGoalEndsMovingManyLeft` |
| it is strictly smaller | `sixGoalEndsMovingMany_occurs` | PROVED for every choice (`Chooser χ`), an example: one colour, a fair run, the first round, the six places of `sixGoalEndsBothOneCfg`.  `Pair (-1)` holds before and after the round, and so do the other hypotheses of `_four` on this round; `Goal3` holds neither before nor after it.  That the `Pair` stays for ever is NOT claimed |
| the state after the way out is single | `sixGoalEndsMovingMany_begin` | PROVED.  `Pair (-1)` before and after round `s`; four; all four near before; exactly one end moves; all four in one column after |
| nobody leaves the disc, round after round | `sixGoalEndsMovingMany_stay` (with `SixGoalEndsMovingManyState.disc`) | PROVED.  Four; single or apart in round `u`; the same `Pair (-1)` and not `Goal3` in all rounds from `u` on.  `.disc`: single or apart |
| the numbers of the way out | `sixGoalEndsMovingMany_topReal` | PROVED.  `0 < t ≤ W`, `0 ≤ d`, `d² ≤ 3 W t`, `7 W + 6 d ≤ D` |
| while single: the landings and depths; the round is clean; the next state | `SixGoalEndsMovingManySingle.land`, `.deep`, `.clean`, `.next` | PROVED.  Single; one round.  `.land`: the robot moves.  `.deep`: it is not on the circle after the round.  `.clean`, `.next`: also distinct robots after the round; four |
| the next state after the four have parted | `SixGoalEndsMovingManyApart.next` | PROVED.  Apart; one round; distinct robots after it; four |
| the state: a robot of the circle is deep; a place that is not deep is inside; loose robots | `SixGoalEndsMovingManyAt.deep`, `.shallow`, `.loose` | PROVED.  The state; the position named in the statement |
| the state goes on | `SixGoalEndsMovingManyAt.next` | PROVED.  The state; a clean round; all landings at least `ρ` from the columns of the ends |
| a move of a robot that sees an end | `SixGoalEndsMovingManyAt.sight`, `sixGoalEndsMovingMany_sight` | PROVED.  The state; one round; the robot sees an end and moves |
| in the column of an outermost robot that moves two robots part, or one arrives on the circle | `sixGoalEndsMovingMany_token` | PROVED.  The state; one round; the robot is weakly outermost and moves; `S` is a set of robots between the ends with all robots of its column |
| landings if no long step is possible any more | `SixGoalEndsMovingManyAt.deadLand` | PROVED.  The state; one round; `SixGoalInsideMovesDead`; all loose robots at depth at most `β + 8/3 W`; the robot moves |
| short: first columns, the largest depth | `SixGoalEndsMovingManyShort.spread`, `.top` | PROVED.  Short; `.spread`: a leftmost and a rightmost robot; `.top`: `0 < W`, a loose robot |
| short: two level robots on both sides of a third | `SixGoalEndsMovingManyShort.level` | PROVED.  Short; the state; four; one of the two is loose |
| short: a robot that sees no end; all landings; nobody leaves the disc | `SixGoalEndsMovingManyShort.blind`, `.land`, `.stays` | PROVED.  Short; the state; one round; four.  `.blind`: the robot sees neither end and moves; `.land`: it moves |
| short: the next state after short steps | `SixGoalEndsMovingManyShort.next` | PROVED.  Short; the state; a clean round; all steps short |
| short: before the first long step all four are loose; after it the late state holds | `SixGoalEndsMovingManyShort.longLoose`, `.enter` | PROVED.  Short; the state; a clean round.  `.longLoose`: a robot that sees no end and its long step; `.enter`: a robot whose step is not short |
| late: the largest depth, a move in a column, all landings, nobody leaves the disc | `SixGoalEndsMovingManyLate.top`, `.token`, `.land`, `.stays` | PROVED.  Late; `.top`: `0 < W`.  The others: the state; one round; no long step possible.  `.token`, `.land`: the robot moves; `.land`, `.stays`: four; `.land`: it is not on the circle after the round |
| late: the next state | `SixGoalEndsMovingManyLate.next` | PROVED.  Late; the state; a clean round; no long step possible |
| an inequality on real numbers | `sixGoalEndsMovingMany_areaReal` | PROVED.  Both distances are at least `ρ` |

## The proof of `_four`

Let `e` be the end that rests and `f` the one that moves, `W` the old distance of the ends and `D` the new one, `d` the largest depth.
* **The way out is wide.**  All four are in one column after the round, so none of them moved in it (`sixGoalEndsBothOne_still`), and they were in this column before it.  So `f` saw all four, and `D ≥ 7 W + 6 d`.
* **The column is near `e`**, at a distance `t ≤ W`, and `d² ≤ 3 W t`.
* **While they are in one column** nobody gets deeper than `d`.  At most one common move happens: it brings the column to at most `4/3 t`, and then a robot is on the circle.
* **When they part** the width is at most `4/9 t` and the depth at most `d + 4/9 t`.  From here the counting of columns and robots of the circle of `SixGoalEndsBothMove.lean` and `SixGoalEndsBothShared.lean` bounds all depths by `d + 4/9 t + 8/3 (4/9 t) = d + 44/27 t`.
* **The circle is deeper**: at a distance of at least `t` from both ends its depth² is at least `t (D - t)`, and `(d + 44/27 t)² < t (D - t)` (`_topReal`).
* So nobody leaves the disc and the ends rest (`_stay`); without `Goal3` an end would move again (`sixGoalEndsReturn_busy`).

The files before use the bound `2 ρ²` for the circle and a first depth tied to `W`, which fits the middle of the disc only.  The theorems on the state, short and late **follow the text of those two files** with a free first depth `β` and the bound `ρ (D - ρ)`; the single column follows `SixGoalEndsBothOne.lean`.  They could be merged with them later.

## What is not covered

* **Exactly three robots in the outermost column next to the only end that moved** (item (1), `SixGoalEndsMovingManyLeft`).  Neither excluded nor shown to happen.  The proof above does not carry over as it stands: the fourth robot is near `e`, where the circle may be shallow, so a robot of the circle need not be deeper than all loose ones.
* Whether a run has the same `Pair` for ever.  It is a hypothesis of `_four`, `_goal`, `_left`, `_all`.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.
* Runs in which less than three of the four are in the disc again and again (for `_left` and `_all`).
* A bound on the number of rounds or epochs until `Goal3`.
* The ways in, runs in which the ends change, starts without a `Pair`, and so `FiveCircleFlagGoal χ 6 K` as a whole.
* Other numbers of robots: seven or more are not treated.
* The algorithm as printed.  Nothing here is about it.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingMany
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne

noncomputable section

open Classical

/-! ## The state, with a free first depth and a free bound for the circle -/

section Engine

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W β ρ : ℝ} {a b g h h' k l r u v w x y z : Fin n} {S : Finset (Fin n)}

/-- The product of two distances that are both at least `ρ` is least when one of them is `ρ`. -/
theorem sixGoalEndsMovingMany_areaReal {x A B : ℝ} (hA : ρ ≤ x - A) (hB : ρ ≤ B - x) : ρ * (B - A - ρ) ≤ (x - A) * (B - x) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)]

/-- **The state after a way out**, before anybody left the disc: `p0` is an earlier configuration with the same ends, `W` a bound for the first width of the four robots, `β` a bound for their first depth, `ρ` a bound for the distance to the columns of the ends.
A robot at depth at most `β + 8/3 W` is strictly inside the disc.  This is `SixGoalEndsBothMoveAt` with a free `β` and with the bound `ρ (D - ρ)` for the circle in place of `2 ρ²`, `D` the distance of the ends; so it also holds next to one end. -/
structure SixGoalEndsMovingManyAt (W β ρ : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  H : Pair (-1) p a b
  ea : p a = p0 a
  eb : p b = p0 b
  W0 : 0 < W
  d0 : 0 ≤ β
  r0 : 0 < ρ
  wide : 3 * ρ ≤ p b 0 - p a 0
  top : (β + 8 / 3 * W) ^ 2 < ρ * (p b 0 - p a 0 - ρ)
  D : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v)
  irr : ∀ v, v ≠ a → v ≠ b → OnCirc (p a) (p b) (p v) → ¬ FiveSingleBlindRat (p a) (p b) (p v)
  side : ∀ v, v ≠ a → v ≠ b → ρ ≤ p v 0 - p a 0 ∧ ρ ≤ p b 0 - p v 0

/-- A robot of the circle is deep. -/
theorem SixGoalEndsMovingManyAt.deep (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (hv : v ≠ a ∧ v ≠ b) (hC : OnCirc (p a) (p b) (p v)) : β + 8 / 3 * W < p a 1 - p v 1 := by
  obtain ⟨h1, h2⟩ := S.side v hv.1 hv.2
  have h := sixGoalEndsMovingMany_areaReal h1 h2
  rw [sixGoalInside_circIff S.H.lev.symm] at hC
  have low := S.H.low v hv.1 hv.2
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  nlinarith [S.top]

/-- A place in the middle that is not deep is strictly inside. -/
theorem SixGoalEndsMovingManyAt.shallow (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) {X : P} (h1 : ρ ≤ X 0 - p a 0) (h2 : ρ ≤ p b 0 - X 0) (low : X 1 < p a 1) (h : p a 1 - X 1 ≤ β + 8 / 3 * W) : InDisc (p a) (p b) X ∧ ¬ OnCirc (p a) (p b) X := by
  have h3 := sixGoalEndsMovingMany_areaReal h1 h2
  rw [sixGoalInside_discIff S.H.lev.symm, sixGoalInside_circIff S.H.lev.symm]
  have h4 : (p a 1 - X 1) ^ 2 ≤ (β + 8 / 3 * W) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have := S.top
  constructor
  · nlinarith
  · intro h; nlinarith

theorem SixGoalEndsMovingManyAt.loose (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (hv : v ≠ a ∧ v ≠ b) (hC : ¬ OnCirc (p a) (p b) (p v)) : SixGoalReturnsLoose p a b v := ⟨hv, S.D v hv.1 hv.2, hC⟩

/-- **A move of a robot that sees an end.** -/
theorem SixGoalEndsMovingManyAt.sight (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (so : SeesOpaque p x a ∨ SeesOpaque p x b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ FiveQuietMove p a b x (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ ((OnCirc (p a) (p b) (q x) ∧ ¬ FiveQuietReason p x) ∨ (FiveQuietReason p x ∧ ∀ r, p r 0 ≠ p x 0 → 3 * (p x 1 - q x 1) < |p r 0 - p x 0|)) := by
  obtain ⟨v, hv⟩ := ins
  obtain ⟨h1, h2, M⟩ := (R.quiet hv hx.1 hx.2 so).resolve_left hm
  have nc : ¬ OnCirc (p a) (p b) (p x) := fun hC => by
    obtain ⟨-, -, -, -, u, -, hu, -, ou, -⟩ := (R.irr hv hx.1 hx.2 ⟨hC, S.irr x hx.1 hx.2 hC⟩ so).resolve_left hm
    exact ou (S.D u hu.1 hu.2)
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  have dr := fiveSettledRun_drop R.ch R.inj R.old R.sg hx.1 hx.2 so nc hm'
  have inw := fiveSettledRun_inward R.ch R.inj R.old R.sg (fiveQuiet_inner.2 hx) h1 nc hm'
  rw [← R.at' x] at dr inw
  obtain ⟨g1, g2⟩ := S.side x hx.1 hx.2
  have wd := S.wide
  refine ⟨nc, M, ⟨?_, ?_⟩, dr.imp id fun h => ⟨h.1, h.2.2⟩⟩
  · rcases inw.1 with h | h <;> linarith
  · rcases inw.2 with h | h <;> linarith

/-- The state goes on in a clean round, if the landings are in the middle. -/
theorem SixGoalEndsMovingManyAt.next (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (side : ∀ v, v ≠ a → v ≠ b → ρ ≤ q v 0 - p a 0 ∧ ρ ≤ p b 0 - q v 0) : SixGoalEndsMovingManyAt W β ρ p0 q a b := by
  refine ⟨C.R.new, C.R.ee.trans S.ea, C.R.ef.trans S.eb, S.W0, S.d0, S.r0, by rw [C.R.ee, C.R.ef]; exact S.wide, by rw [C.R.ee, C.R.ef]; exact S.top, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact side v v1 v2⟩
  rw [C.R.ee, C.R.ef]
  by_cases hm : q v = p v
  · rw [hm]; exact S.irr v v1 v2
  by_cases so : SeesOpaque p v a ∨ SeesOpaque p v b
  · exact (C.sighted ⟨v1, v2⟩ so hm).2.2.2.1.rat
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
  by_cases nv : SixGoalInsideNear p v (q v)
  · rcases Q.kind with g | ⟨g1, g2, g3⟩
    · exact fun h1 h2 => g.2.1 ⟨h1, h2⟩
    · exact fun h1 => absurd h1 ((SixGoalInsideMovesLong.mk ⟨v1, v2⟩ Q.ki Q.ri Q.T.nk Q.T.nr Q.T.nh.1 Q.T.nh'.1 Q.T.nh.2 Q.T.nh'.2 Q.T.ck Q.T.cr Q.T.lev Q.up Q.T.sh Q.T.sh' Q.T.ch Q.T.ch' Q.T.B Q.T.B' g3 Q.low g1 g2 Q.dn hm).inside C.R.old C.four (C.D v v1 v2)).2
  · exact fun h1 => absurd h1 ((Q.long ⟨v1, v2⟩ hm nv).inside C.R.old C.four (C.D v v1 v2)).2

/-- **The landings of one round after a long step**: on the circle, or a sink over a robot of the same column. -/
theorem SixGoalEndsMovingManyAt.deadLand (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (dead : SixGoalInsideMovesDead p a b) (L : SixGoalEndsBothMoveLow (β + 8 / 3 * W) p a b) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ FiveQuietMove p a b x (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ (OnCirc (p a) (p b) (q x) ∨
      ∃ v, (v ≠ a ∧ v ≠ b) ∧ v ≠ x ∧ p v 0 = p x 0 ∧ p v 1 < p x 1 ∧ p v 1 < q x 1 ∧ ∀ r, p r 0 ≠ p x 0 → 3 * (p x 1 - q x 1) < |p r 0 - p x 0|) := by
  obtain ⟨nc, Mv, sd, h⟩ := S.sight R ins hx (dead.1 x hx.1 hx.2) hm
  refine ⟨nc, Mv, sd, ?_⟩
  rcases h with ⟨h, -⟩ | ⟨re, dr⟩
  · exact Or.inl h
  have xlow := S.H.low x hx.1 hx.2
  have lx := S.loose hx nc
  rcases re with ⟨v, vx, sv, v0, v1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  · rcases Mv.kind with ⟨-, -, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h nc
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    exact Or.inr ⟨v, sixGoalEndsBothMove_inner S.H (v1.trans xlow), vx, v0, v1, h v vx sv v0 v1, dr⟩
  · exfalso
    have hk := sixGoalEndsBothMove_inner (v := k) S.H (by rw [k1]; exact xlow)
    have hl := sixGoalEndsBothMove_inner (v := l) S.H (by rw [l1]; exact xlow)
    have dx := L x lx
    have kc : ¬ OnCirc (p a) (p b) (p k) := fun h => by have := S.deep hk h; linarith
    have lc : ¬ OnCirc (p a) (p b) (p l) := fun h => by have := S.deep hl h; linarith
    rcases dead.2 with h | h
    · exact h x k l lx (S.loose hk kc) (S.loose hl lc) (fun h => by rw [h] at k0; exact lt_irrefl _ k0) (fun h => by rw [h] at l0; exact lt_irrefl _ l0) (fun h => by rw [h] at k0; linarith)
    · exact h.2 x lx k l hk hl k1 l1 k0 l0

/-- **A move of a robot that sees an end** in the state: a short step to the circle, or a sink over a robot of its column, or between two others of its level. -/
theorem sixGoalEndsMovingMany_sight (S : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (so : SeesOpaque p x a ∨ SeesOpaque p x b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ SixGoalInsideNear p x (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ q x 0 ≠ p x 0 ∧ (OnCirc (p a) (p b) (q x) ∨ ((∀ r, p r 0 ≠ p x 0 → 3 * (p x 1 - q x 1) < |p r 0 - p x 0|) ∧
      ((∃ v, (v ≠ a ∧ v ≠ b) ∧ v ≠ x ∧ p v 0 = p x 0 ∧ p v 1 < p x 1 ∧ p v 1 < q x 1) ∨ ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 1 = p x 1 ∧ p l 1 = p x 1 ∧ p k 0 < p x 0 ∧ p x 0 < p l 0))) := by
  obtain ⟨nc, Mv, sd, h⟩ := S.sight R ins hx so hm
  refine ⟨nc, Or.inr Mv.short, sd, Mv.low, Mv.ne, ?_⟩
  rcases h with ⟨h, -⟩ | ⟨re, dr⟩
  · exact Or.inl h
  have xlow := S.H.low x hx.1 hx.2
  rcases re with ⟨v, vx, sv, v0, v1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  · rcases Mv.kind with ⟨-, -, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h nc
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    exact Or.inr ⟨dr, Or.inl ⟨v, sixGoalEndsBothMove_inner S.H (v1.trans xlow), vx, v0, v1, h v vx sv v0 v1⟩⟩
  · exact Or.inr ⟨dr, Or.inr ⟨k, l, sixGoalEndsBothMove_inner S.H (by rw [k1]; exact xlow), sixGoalEndsBothMove_inner S.H (by rw [l1]; exact xlow), k1, l1, k0, l0⟩⟩

/-- In the column of a weakly outermost robot that moves two robots part, or one arrives on the circle. -/
theorem sixGoalEndsMovingMany_token (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hS : ∀ w, (w ≠ a ∧ w ≠ b) → p w 0 = p v 0 → w ∈ S) (sub : ∀ w ∈ S, w ≠ a ∧ w ≠ b)
    (hv : v ≠ a ∧ v ≠ b) (hm : q v ≠ p v) (o : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v) : (∃ w ∈ S, p w 0 = p v 0 ∧ q w 0 ≠ q v 0) ∨ ∃ w ∈ S, p w 0 = p v 0 ∧ OnCirc (p a) (p b) (q w) ∧ ¬ OnCirc (p a) (p b) (p w) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  push Not at no
  obtain ⟨u, hu, low⟩ := (S.filter fun w => p w 0 = p v 0).exists_min_image (fun w => p w 1) ⟨v, Finset.mem_filter.2 ⟨hS v hv rfl, rfl⟩⟩
  obtain ⟨uS, u0⟩ := Finset.mem_filter.1 hu
  have hu := sub u uS
  have ne := (sixGoalEndsMovingMany_sight T R ins hv (sixGoalEndsBothShared_sees R.inj T.H hv o) hm).2.2.2.2.1
  have mu : q u ≠ p u := fun h => ne (by rw [← no u uS u0, h, u0])
  have ou : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) u := by unfold SixGoalEndsBothSharedOuter at o ⊢; rw [u0]; exact o
  obtain ⟨nc, -, -, -, -, h⟩ := sixGoalEndsMovingMany_sight T R ins hu (sixGoalEndsBothShared_sees R.inj T.H hu ou) mu
  rcases h with h | ⟨-, ⟨w, hw, -, w0, w1, -⟩ | ⟨k, l, hk, hl, -, -, k0, l0⟩⟩
  · exact ⟨u, uS, u0, h, nc⟩
  · exact absurd (low w (Finset.mem_filter.2 ⟨hS w hw (w0.trans u0), w0.trans u0⟩)) (not_le.2 w1)
  · rcases ou with ou | ou
    · exact absurd (ou k (fiveQuiet_inner.2 hk)) (not_le.2 k0)
    · exact absurd (ou l (fiveQuiet_inner.2 hl)) (not_le.2 l0)

/-! ## While no long step was made -/

/-- **The state of the four robots before a long step**: different first columns keep their order, and they are not all one; the width is bounded by the number of columns and of robots of the circle; a loose outermost robot is deeper than at first only by the robots of the circle of its first column;
and all loose robots are bounded by `sixGoalEndsBothSharedE`. -/
structure SixGoalEndsMovingManyShort (W β : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  ord : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0 → p v 0 < p w 0
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0
  wide : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p v 0 - p w 0 ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W
  outer : ∀ v, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → p a 1 - p v 1 ≤ β + sixGoalEndsBothSharedMates p0 p a b v * (256 / 243 * W)
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ β + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W

/-- The first column of a leftmost robot is not that of a rightmost one. -/
theorem SixGoalEndsMovingManyShort.spread (K : SixGoalEndsMovingManyShort W β p0 p a b) (hv : v ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (h : ∀ u ∈ fiveQuietInner a b, p v 0 ≤ p u 0) (h' : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p w 0) : p0 v 0 ≠ p0 w 0 := fun e => by
  have mono : ∀ {u t}, u ∈ fiveQuietInner a b → t ∈ fiveQuietInner a b → p u 0 ≤ p t 0 → p0 u 0 ≤ p0 t 0 := fun {u t} hu ht h => by
    by_contra no; exact absurd h (not_le.2 (K.ord t ht u hu (not_le.1 no)))
  obtain ⟨x, hx, y, hy, lt⟩ := K.two
  linarith [mono hv hx (h x hx), mono hy hw (h' y hy)]

theorem SixGoalEndsMovingManyShort.top (K : SixGoalEndsMovingManyShort W β p0 p a b) (W0 : 0 < W) (hv : SixGoalReturnsLoose p a b v) : p a 1 - p v 1 ≤ β + 544 / 243 * W := by
  have := K.low v hv
  have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eTop (D := sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b))) W0.le
  linarith

/-- **Two level robots on both sides of a third one, one of them loose**: both are loose, and not deeper than at first, if the third one is not on the circle. -/
theorem SixGoalEndsMovingManyShort.level (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hk : k ≠ a ∧ k ≠ b) (hl : l ≠ a ∧ l ≠ b) (kx : p k 0 < p x 0) (xl : p x 0 < p l 0)
    (lev : p k 1 = p l 1) (one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l) : (SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l) ∧ p a 1 - p k 1 ≤ β + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (256 / 243 * W) := by
  have W0 := T.W0
  have lk : SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l := by
    rcases one with h | h
    · refine ⟨h, T.loose hl fun hC => ?_⟩
      have := T.deep hl hC; have := K.top W0 h; linarith
    · refine ⟨T.loose hk fun hC => ?_, h⟩
      have := T.deep hk hC; have := K.top W0 h; linarith
  refine ⟨lk, ?_⟩
  obtain ⟨lk, ll⟩ := lk
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨r, hr, rx, rk, rl, all⟩ := sixGoalInsideMoves_fourth four hx hk hl (ne0 kx).symm (ne0 xl) (ne0 (kx.trans xl))
  have ix := fiveQuiet_inner.2 hx
  have ik := fiveQuiet_inner.2 hk
  have il := fiveQuiet_inner.2 hl
  have ir := fiveQuiet_inner.2 hr
  have fin : ∀ {v}, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → (∀ g, (g ≠ a ∧ g ≠ b) → OnCirc (p a) (p b) (p g) → p0 g 0 = p0 v 0 → p g 0 ≠ p v 0 → g = x) →
      p a 1 - p v 1 ≤ β + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (256 / 243 * W) := fun {v} lv ov h => by
    refine (K.outer v lv ov).trans ?_
    have : sixGoalEndsBothSharedMates p0 p a b v ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have sub : ((fiveQuietInner a b).filter fun g => OnCirc (p a) (p b) (p g) ∧ p0 g 0 = p0 v 0 ∧ p g 0 ≠ p v 0) ⊆ if OnCirc (p a) (p b) (p x) then {x} else ∅ := fun g hg => by
        obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
        have e := h g (fiveQuiet_inner.1 h0) h1 h2 h3
        rw [e] at h1; rw [ite_eq_left h1, e]; exact Finset.mem_singleton_self x
      refine (Finset.card_le_card sub).trans ?_
      split_ifs <;> simp
    have : (sixGoalEndsBothSharedMates p0 p a b v : ℝ) ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have := (Nat.cast_le (α := ℝ)).2 this
      refine this.trans (le_of_eq ?_)
      split_ifs <;> simp
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 256 / 243 * W by linarith)
    linarith
  rcases lt_or_ge (p r 0) (p k 0) with h | h
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p r 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g2) (K.spread ir il o' o)
  rcases lt_or_ge (p l 0) (p r 0) with h' | h'
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p r 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2).symm (K.spread ik ir o' o)
  have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have sp := K.spread ik il o' o
  by_cases e0 : p0 r 0 = p0 k 0
  · rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · rw [e, e0] at g2; exact absurd g2 sp
  · refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2) e0

/-- **A robot that sees neither end** and moves before a long step: it is loose, at least two others are loose, and it lands between two robots and not deep. -/
theorem SixGoalEndsMovingManyShort.blind (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (hm : q x ≠ p x) :
    SixGoalReturnsLoose p a b x ∧ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 1 ∧ 3 ≤ sixGoalEndsBothSharedCols p (fiveQuietInner a b) ∧ p a 1 - q x 1 ≤ β + 3 / 8 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ∧ q x 1 < p a 1 ∧
      ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 0 ≤ q x 0 ∧ q x 0 ≤ p l 0 := by
  have hp := R.inj
  have H := T.H
  have W0 := T.W0
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  obtain ⟨g, g', lg, lg', gx, gx', gg, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 na nb (T.D x hx.1 hx.2)
  have one : ∀ {k l : Fin n}, (k ≠ a ∧ k ≠ b) → (l ≠ a ∧ l ≠ b) → k ≠ x → l ≠ x → k ≠ l → SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l := fun {k l} hk hl kx lx kl => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) kx.symm lx.symm gx.symm gx'.symm kl (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨k, hk, l, hl, k0, l0, lev, up, dn, land⟩ := sixGoalEndsNever_blind (m := m) (col := col) (τ := τ) R.ch hp R.sg H four.le (fiveQuiet_inner.2 hx) na nb hm'
  have ck := fiveQuiet_inner.1 hk
  have cl := fiveQuiet_inner.1 hl
  have kl := H.low k ck.1 ck.2
  obtain ⟨k', r', h, h', Q⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) R.ch hp H four.le R.sg (T.D x hx.1 hx.2) hx.1 hx.2 na nb hm' (dn.trans kl)
  have c1 : p k' 0 < p x 0 := by linarith [Q.T.ck]
  have c2 : p x 0 < p r' 0 := by linarith [Q.T.cr]
  have kd := (K.level T four hx ck cl k0 l0 lev (one ck cl (ne0 k0) (ne0 l0).symm (ne0 (k0.trans l0)))).2
  have kd' := (K.level T four hx Q.ki Q.ri c1 c2 Q.T.lev (one Q.ki Q.ri Q.T.nk Q.T.nr (ne0 (c1.trans c2)))).2
  obtain ⟨-, -, xd⟩ := sixGoalEndsBothMove_overReal Q.T.lev (c1.trans c2) Q.disc
  have w1 := K.wide l hl k hk
  have w2 := K.wide r' (fiveQuiet_inner.2 Q.ri) k' (fiveQuiet_inner.2 Q.ki)
  have cols := sixGoalEndsBothShared_colsLe (p := p) four
  -- the robot is not on the circle
  have nc : ¬ OnCirc (p a) (p b) (p x) := fun hC => by
    have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {g, g'}) four (fun v hv => by rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ fiveQuiet_inner.2 lg.1, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 lg'.1])
      fun v hv => by rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ lg.2.2, Finset.mem_singleton.1 h ▸ lg'.2.2]
    rw [Finset.card_pair gg] at c
    have := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
    have dp := T.deep hx hC
    rw [ite_eq_left hC] at kd'
    norm_num at this
    linarith
  have lx := T.loose hx nc
  rw [ite_eq_right nc] at kd kd'
  have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x, g, g'}) four
    (fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ fiveQuiet_inner.2 hx; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ fiveQuiet_inner.2 lg.1, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 lg'.1])
    fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ nc; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ lg.2.2, Finset.mem_singleton.1 h ▸ lg'.2.2]
  rw [Finset.card_eq_three.2 ⟨x, g, g', gx.symm, gx'.symm, gg, rfl⟩] at c
  rw [← R.at' x] at dn land
  refine ⟨lx, by omega, sixGoalEndsBothShared_colsThree hk (fiveQuiet_inner.2 hx) hl k0 l0, ?_, dn.trans kl, k, l, ck, cl, ?_⟩
  · rcases land with D | ⟨-, Z⟩
    · obtain ⟨-, -, d⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      linarith
    · have d1 := Z.deep k (ne_of_lt k0)
      have d2 := Z.deep l (ne_of_gt l0)
      rw [abs_of_neg (by linarith)] at d1
      rw [abs_of_pos (by linarith)] at d2
      linarith
  · rcases land with D | ⟨-, Z⟩
    · obtain ⟨d1, d2, -⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      exact ⟨d1, d2⟩
    · have w1 := Z.wide k (ne_of_lt k0)
      have w2 := Z.wide l (ne_of_gt l0)
      rw [abs_of_neg (show p k 0 - p x 0 < 0 by linarith)] at w1
      rw [abs_of_pos (show 0 < p l 0 - p x 0 by linarith)] at w2
      have := le_abs_self (q x 0 - p x 0)
      have := neg_le_abs (q x 0 - p x 0)
      constructor <;> linarith

/-- **The landings of one round** before a long step was made: on the circle; or not deeper than the bound; or a sink over a robot of the circle in the same column. -/
theorem SixGoalEndsMovingManyShort.land (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ (OnCirc (p a) (p b) (q x) ∨
      p a 1 - q x 1 ≤ β + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W ∨
      ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ OnCirc (p a) (p b) (p u) ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ 3 ∧ p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ∧
        p a 1 - q x 1 ≤ β + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + 1) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W) := by
  have W0 := T.W0
  have cols := sixGoalEndsBothShared_colsLe (p := p) four
  have ix := fiveQuiet_inner.2 hx
  have Y0 : 0 < (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := by positivity
  by_cases so : SeesOpaque p x a ∨ SeesOpaque p x b
  swap
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨lx, h1, h2, h3, h4, k, l, hk, hl, h5, h6⟩ := K.blind T R four hx na nb hm
    refine ⟨lx.2.2, ⟨by linarith [(T.side k hk.1 hk.2).1], by linarith [(T.side l hl.1 hl.2).2]⟩, h4, Or.inr (Or.inl (h3.trans ?_))⟩
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eBlind h2 cols h1) W0.le
    unfold sixGoalEndsBothSharedCnt; linarith
  obtain ⟨nc, -, sd, dn, ne, h⟩ := sixGoalEndsMovingMany_sight T R ins hx so hm
  refine ⟨nc, sd, dn, h.imp_right ?_⟩
  have lx := T.loose hx nc
  have dx := K.low x lx
  rintro ⟨dr, ⟨u, hu, ux, u0, u1, u2⟩ | ⟨k, l, hk, hl, k1, l1, k0, l0⟩⟩
  · by_cases uc : OnCirc (p a) (p b) (p u)
    · obtain ⟨v, hv, w, hw, vw⟩ := K.two
      have vw := K.ord v hv w hw vw
      have dw : p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) := by
        have key : ∀ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 → p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) := fun r hr h => by
          have h1 := dr r h
          have h2 : |p r 0 - p x 0| ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [K.wide x ix r hr], K.wide r hr x ix⟩
          linarith
        by_cases h : p v 0 = p x 0
        · exact key w hw (by rw [← h]; exact vw.ne')
        · exact key v hv h
      have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
      have c2 := sixGoalEndsBothShared_colsTwo hv hw vw.ne
      have o1 : 1 ≤ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hu, uc⟩⟩
      have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x}) four (Finset.singleton_subset_iff.2 ix) fun v hv => Finset.mem_singleton.1 hv ▸ nc
      rw [Finset.card_singleton] at o3
      refine Or.inr ⟨u, hu, ux, uc, u0, ne, c3, dw, ?_⟩
      have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eMate c2 c3 o1 (by omega)) W0.le
      unfold sixGoalEndsBothSharedCnt at dw
      linarith
    · have := K.low u (T.loose hu uc)
      exact Or.inl (by linarith)
  · left
    have xlow := T.H.low x hx.1 hx.2
    have lk : SixGoalReturnsLoose p a b k := T.loose hk fun h => by have := T.deep hk h; have := K.top W0 lx; linarith
    obtain ⟨⟨-, ll⟩, d⟩ := K.level T four hx hk hl k0 l0 (k1.trans l1.symm) (Or.inl lk)
    rw [ite_eq_right nc] at d
    have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
    have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {k, x, l}) four
      (fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ fiveQuiet_inner.2 hk; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ ix, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 hl])
      fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ lk.2.2; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ nc, Finset.mem_singleton.1 h ▸ ll.2.2]
    rw [Finset.card_eq_three.2 ⟨k, x, l, ne0 k0, ne0 (k0.trans l0), ne0 l0, rfl⟩] at c
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eBlind (sixGoalEndsBothShared_colsThree (fiveQuiet_inner.2 hk) ix (fiveQuiet_inner.2 hl) k0 l0) cols (show sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 1 by omega)) W0.le
    have w := K.wide l (fiveQuiet_inner.2 hl) k (fiveQuiet_inner.2 hk)
    have d1 := dr k (ne_of_lt k0)
    have d2 := dr l (ne_of_gt l0)
    rw [abs_of_neg (by linarith)] at d1
    rw [abs_of_pos (by linarith)] at d2
    unfold sixGoalEndsBothSharedCnt at w Y0
    linarith

/-- **Nobody leaves the disc in this round**, and all landings are in the middle. -/
theorem SixGoalEndsMovingManyShort.stays (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) :
    InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) := by
  have W0 := T.W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, sd, dn, h⟩ := K.land T R ins four hx hm
  refine ⟨?_, sd⟩
  have key : ∀ {D C}, p a 1 - q x 1 ≤ β + sixGoalEndsBothSharedE D C * W → InDisc (p a) (p b) (q x) := fun {D C} h => by
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eTop (D := D) (C := C)) W0.le
    exact (T.shallow sd.1 sd.2 dn (by linarith)).1
  rcases h with h | h | ⟨-, -, -, -, -, -, -, -, h⟩
  · exact le_of_eq h
  · exact key h
  · exact key h

/-- **One round with short steps.** -/
theorem SixGoalEndsMovingManyShort.next (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v)) : SixGoalEndsMovingManyShort W β p0 q a b := by
  have W0 := T.W0
  have R := Cl.R
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (K.land T R Cl.ins Cl.four (fiveQuiet_inner.1 hv) hm).1 h
  have rest : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => by rw [rs v hv h]; exact h
  have ord : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 < p w 0 → q v 0 < q w 0 := fun {v w} hv hw h => by
    have := sixGoalInside_order (Or.inl rfl) (N v hv) (N w hw) (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    linarith
  have sep : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun {v w} hv hw h => sixGoalEndsBothMove_apart (N v hv) (N w hw) h
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono N rest
  obtain ⟨v1, hv1, w1, hw1, two⟩ := K.two
  have two := K.ord v1 hv1 w1 hw1 two
  have back : ∀ {v}, v ∈ fiveQuietInner a b → SixGoalEndsBothSharedOuter q (fiveQuietInner a b) v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v := fun {v} hv h =>
    h.imp (fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hw hv (not_le.1 no)))) fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hv hw (not_le.1 no)))
  have same : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 = p w 0 → p0 v 0 = p0 w 0 := fun {v w} hv hw h => by
    by_contra ne
    rcases lt_or_gt_of_ne ne with g | g
    · exact (K.ord v hv w hw g).ne h
    · exact (K.ord w hw v hv g).ne' h
  refine ⟨fun v hv w hw h => ord hv hw (K.ord v hv w hw h), K.two, ?_, fun v lv ov => ?_, fun v lv => ?_⟩
  · have G := sixGoalEndsBothShared_grow N rest (fun v hv hm o => sixGoalEndsMovingMany_token T R Cl.ins (fun w hw _ => fiveQuiet_inner.2 hw) (fun w hw => fiveQuiet_inner.1 hw) (fiveQuiet_inner.1 hv) hm o) ⟨v1, hv1, w1, hw1, two.ne⟩ K.wide
    intro v hv w hw
    have h := G (q v 0) (q w 0) ⟨v, hv, le_max_right _ _⟩ ⟨w, hw, min_le_right _ _⟩
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) := by positivity
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) p1
    ring
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    have ov' := back iv ov
    rw [R.ee]
    -- the robots of the circle of the first column that have parted stay so
    have mates : ∀ u, u ∈ fiveQuietInner a b → p u 0 = p v 0 → sixGoalEndsBothSharedMates p0 p a b u ≤ sixGoalEndsBothSharedMates p0 q a b v := fun u hu e => Finset.card_le_card fun g hg => by
      obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2.trans (same hu iv e), sep h0 iv (by rw [← e]; exact h3)⟩
    have up : ∀ {k k' : ℕ}, k ≤ k' → (k : ℝ) * (256 / 243 * W) ≤ k' * (256 / 243 * W) := fun h => mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by linarith)
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      have := K.outer v (T.loose hv nc) ov'
      linarith [up (mates v iv rfl)]
    obtain ⟨nc', -, -, -, ne, h⟩ := sixGoalEndsMovingMany_sight T R Cl.ins hv (sixGoalEndsBothShared_sees R.inj T.H hv ov') hm
    have old := K.outer v (T.loose hv nc') ov'
    obtain ⟨dr, ⟨u, hu, uv, u0, u1, u2⟩ | ⟨k, l, hk, hl, -, -, k0, l0⟩⟩ := h.resolve_left nc
    swap
    · rcases ov' with o | o
      · exact absurd (o k (fiveQuiet_inner.2 hk)) (not_le.2 k0)
      · exact absurd (o l (fiveQuiet_inner.2 hl)) (not_le.2 l0)
    have iu := fiveQuiet_inner.2 hu
    by_cases uc : OnCirc (p a) (p b) (p u)
    · have c3 := sixGoalEndsBothShared_colsLt Cl.four hu hv uv u0
      have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {v}) Cl.four (Finset.singleton_subset_iff.2 iv) fun w hw => Finset.mem_singleton.1 hw ▸ nc'
      rw [Finset.card_singleton] at o3
      have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
      norm_num at pw
      obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p v 0 := by
        by_cases h : p v1 0 = p v 0
        · exact ⟨w1, hw1, by rw [← h]; exact two.ne'⟩
        · exact ⟨v1, hv1, h⟩
      have h1 := dr r r0
      have h2 : |p r 0 - p v 0| ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [K.wide v iv r hr], K.wide r hr v iv⟩
      have more : sixGoalEndsBothSharedMates p0 p a b v + 1 ≤ sixGoalEndsBothSharedMates p0 q a b v := by
        refine Finset.card_lt_card ⟨fun g hg => ?_, fun h => ?_⟩
        · obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
          exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2, sep h0 iv h3⟩
        · have := h (Finset.mem_filter.2 ⟨iu, by rw [R.ee, R.ef]; exact rest u iu uc, same iu iv u0, by rw [rs u iu uc, u0]; exact ne.symm⟩)
          exact (Finset.mem_filter.1 this).2.2.2 u0
      have := up more
      push_cast at this
      linarith
    · have ou : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) u := by unfold SixGoalEndsBothSharedOuter at ov' ⊢; rw [u0]; exact ov'
      have := K.outer u (T.loose hu uc) ou
      linarith [up (mates u iu u0)]
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    rw [R.ee, R.ef]
    have mono : ∀ {D D' C C' : ℕ}, D ≤ D' → C ≤ C' → sixGoalEndsBothSharedE D C * W ≤ sixGoalEndsBothSharedE D' C' * W := fun h h' => mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eMono h h') W0.le
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      linarith [K.low v (T.loose hv nc), mono m1 m2]
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, ux, uc, u0, ne, -, -, h⟩
    · linarith [mono m1 m2]
    · have := m3 u (fiveQuiet_inner.2 hu) v iv u0 (by rw [rs u (fiveQuiet_inner.2 hu) uc, u0]; exact ne.symm)
      linarith [mono this m2]

/-! ## A long step, and after it -/

/-- **The state after a long step**: not all robots are in one column; the width is bounded as before, with one factor 4/3 more; a loose robot is bounded by `sixGoalEndsBothSharedL`, or there are three columns, and it is close to the column of a robot of the circle. -/
structure SixGoalEndsMovingManyLate (W β : ℝ) (p : Config n) (a b : Fin n) : Prop where
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p v 0 ≠ p w 0
  wide : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p v 0 - p w 0 ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ β + sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) * W ∨
    (sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∧ p a 1 - p v 1 ≤ β + 472 / 243 * W ∧
      ∃ g ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p g) ∧ p g 0 ≠ p v 0 ∧ |p g 0 - p v 0| ≤ 4 / 9 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) * W)

theorem SixGoalEndsMovingManyLate.top (L : SixGoalEndsMovingManyLate W β p a b) (W0 : 0 < W) : SixGoalEndsBothMoveLow (β + 8 / 3 * W) p a b := fun v lv => by
  have t : sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) ≤ 1888 / 729 := by unfold sixGoalEndsBothSharedL; split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right t W0.le
  rcases L.low v lv with h | ⟨-, h, -⟩ <;> linarith

/-- In the column of a robot that moves two robots part, or one arrives on the circle. -/
theorem SixGoalEndsMovingManyLate.token (L : SixGoalEndsMovingManyLate W β p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (dead : SixGoalInsideMovesDead p a b) (hv : v ≠ a ∧ v ≠ b) (hm : q v ≠ p v) :
    (∃ w ∈ fiveQuietInner a b, p w 0 = p v 0 ∧ q w 0 ≠ q v 0) ∨ ∃ w ∈ fiveQuietInner a b, p w 0 = p v 0 ∧ OnCirc (p a) (p b) (q w) ∧ ¬ OnCirc (p a) (p b) (p w) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  push Not at no
  obtain ⟨u, hu, low⟩ := ((fiveQuietInner a b).filter fun w => p w 0 = p v 0).exists_min_image (fun w => p w 1) ⟨v, Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hv, rfl⟩⟩
  obtain ⟨iu, u0⟩ := Finset.mem_filter.1 hu
  have top := L.top T.W0
  have ne := (T.deadLand R ins dead top hv hm).2.1.ne
  have mu : q u ≠ p u := fun h => ne (by rw [← no u iu u0, h, u0])
  obtain ⟨nc, -, -, h⟩ := T.deadLand R ins dead top (fiveQuiet_inner.1 iu) mu
  rcases h with h | ⟨w, hw, -, w0, w1, -⟩
  · exact ⟨u, iu, u0, h, nc⟩
  · exact absurd (low w (Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hw, w0.trans u0⟩)) (not_le.2 w1)

/-- **The landings of one round after a long step**, strictly inside: over a loose robot of the same column, or over one of the circle, and then the bound for the new number of columns holds. -/
theorem SixGoalEndsMovingManyLate.land (L : SixGoalEndsMovingManyLate W β p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) (nq : ¬ OnCirc (p a) (p b) (q x)) : ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ ((¬ OnCirc (p a) (p b) (p u) ∧ p a 1 - q x 1 ≤ p a 1 - p u 1) ∨
      (OnCirc (p a) (p b) (p u) ∧ ((sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 2 ∧ p a 1 - q x 1 ≤ β + 472 / 243 * W ∧ |p u 0 - q x 0| ≤ 4 / 9 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) * W) ∨
        (sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∧ p a 1 - q x 1 ≤ β + 1888 / 729 * W)))) := by
  have W0 := T.W0
  have ix := fiveQuiet_inner.2 hx
  obtain ⟨nc, Mv, -, h⟩ := T.deadLand R ins dead (L.top W0) hx hm
  obtain ⟨u, hu, ux, u0, u1, u2, dr⟩ := h.resolve_left nq
  refine ⟨u, hu, ux, u0, Mv.ne, ?_⟩
  by_cases uc : OnCirc (p a) (p b) (p u)
  swap
  · exact Or.inl ⟨uc, by linarith⟩
  refine Or.inr ⟨uc, ?_⟩
  obtain ⟨v, hv, w, hw, vw⟩ := L.two
  have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
  have c2 := sixGoalEndsBothShared_colsTwo hv hw vw
  have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x}) four (Finset.singleton_subset_iff.2 ix) fun v hv => Finset.mem_singleton.1 hv ▸ nc
  rw [Finset.card_singleton] at o3
  obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 := by
    by_cases h : p v 0 = p x 0
    · exact ⟨w, hw, by rw [← h]; exact vw.symm⟩
    · exact ⟨v, hv, h⟩
  have h1 := dr r r0
  have h2 : |p r 0 - p x 0| ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [L.wide x ix r hr], L.wide r hr x ix⟩
  have h3 := Mv.short r r0
  have lx := L.low x (T.loose hx nc)
  rcases (show sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 2 ∨ sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 by omega) with c | c
  · left
    have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 5 by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at pw
    rw [c] at lx
    have lx := lx.resolve_right fun h => by omega
    norm_num [sixGoalEndsBothSharedL] at lx
    refine ⟨c, by linarith, ?_⟩
    rw [u0, abs_sub_comm]
    unfold sixGoalEndsBothSharedCnt at h2
    rw [c, pow_add] at h2
    norm_num at h2
    linarith
  · right
    refine ⟨c, ?_⟩
    rcases lx with lx | ⟨-, lx, g, hg, gc, g0, g1⟩
    · have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
      norm_num at pw
      rw [c] at lx
      norm_num [sixGoalEndsBothSharedL] at lx
      linarith
    · have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 3 by omega)
      norm_num at pw
      have := dr g g0
      linarith

/-- **Nobody leaves the disc in a round after a long step**, and all landings are in the middle. -/
theorem SixGoalEndsMovingManyLate.stays (L : SixGoalEndsMovingManyLate W β p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) : InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) := by
  have W0 := T.W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, Mv, sd, -⟩ := T.deadLand R ins dead (L.top W0) hx hm
  refine ⟨?_, sd⟩
  by_cases nq : OnCirc (p a) (p b) (q x)
  · exact le_of_eq nq
  obtain ⟨u, hu, -, -, -, h⟩ := L.land T R ins four dead hx hm nq
  refine (T.shallow sd.1 sd.2 Mv.low ?_).1
  rcases h with ⟨uc, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨-, h⟩⟩
  · exact h.trans (L.top W0 u (T.loose hu uc))
  · linarith
  · linarith

/-- **One round after a long step.** -/
theorem SixGoalEndsMovingManyLate.next (L : SixGoalEndsMovingManyLate W β p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (dead : SixGoalInsideMovesDead p a b) : SixGoalEndsMovingManyLate W β q a b := by
  have W0 := T.W0
  have R := Cl.R
  have N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v) := fun v hv => Cl.near dead.1 (fiveQuiet_inner.1 hv)
  have cols := sixGoalEndsBothShared_colsLe (p := q) Cl.four
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (T.deadLand R Cl.ins dead (L.top W0) (fiveQuiet_inner.1 hv) hm).1 h
  have rest : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => by rw [rs v hv h]; exact h
  have sep : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun {v w} hv hw h => sixGoalEndsBothMove_apart (N v hv) (N w hw) h
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono N rest
  obtain ⟨v1, hv1, w1, hw1, two⟩ := L.two
  refine ⟨⟨v1, hv1, w1, hw1, sep hv1 hw1 two⟩, ?_, fun v lv => ?_⟩
  · have G := sixGoalEndsBothShared_grow N rest (fun v hv hm _ => L.token T R Cl.ins dead (fiveQuiet_inner.1 hv) hm) ⟨v1, hv1, w1, hw1, two⟩ L.wide
    intro v hv w hw
    have h := G (q v 0) (q w 0) ⟨v, hv, le_max_right _ _⟩ ⟨w, hw, min_le_right _ _⟩
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) := by positivity
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) p1
    ring
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  have iv := fiveQuiet_inner.2 hv
  rw [R.ee, R.ef]
  have mono := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono m1) W0.le
  -- with four columns the last bound holds
  have last : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) → sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W = 1888 / 729 * W := fun h => by
    rw [show sixGoalEndsBothSharedCols q (fiveQuietInner a b) = 4 by omega]; norm_num [sixGoalEndsBothSharedL]
  have pow : ∀ {k k' : ℕ}, k ≤ k' → 4 / 9 * (4 / 3 : ℝ) ^ k * W ≤ 4 / 9 * (4 / 3 : ℝ) ^ k' * W := fun h => by linarith [sixGoalEndsBothShared_powLe W0 h]
  by_cases hm : q v = p v
  · rw [hm] at nc ⊢
    rcases L.low v (T.loose hv nc) with h | ⟨c, h, g, hg, gc, g0, g1⟩
    · exact Or.inl (by linarith)
    · by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
      · left; rw [last c4]; linarith
      · refine Or.inr ⟨by omega, h, g, hg, rest g hg gc, ?_, ?_⟩ <;> rw [rs g hg gc]
        · exact g0
        · exact g1.trans (pow m2)
  obtain ⟨u, hu, uv, u0, ne, h⟩ := L.land T R Cl.ins Cl.four dead hv hm nc
  have iu := fiveQuiet_inner.2 hu
  rcases h with ⟨uc, h⟩ | ⟨uc, h⟩
  · rcases L.low u (T.loose hu uc) with g | ⟨c, g', g, hg, gc, g0, g1⟩
    · exact Or.inl (by linarith)
    by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
    · left; rw [last c4]; linarith
    -- the column did not part, so a robot of it arrived on the circle
    have ar : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) + 1 ≤ sixGoalEndsBothSharedOn (p a) (p b) q (fiveQuietInner a b) := by
      rcases L.token T R Cl.ins dead hv hm with ⟨w, hw, w0, w1⟩ | ⟨w, hw, w0, w1, w2⟩
      · have := m3 w hw v iv w0 w1; omega
      · exact Finset.card_lt_card ⟨fun y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, rest y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2⟩, fun h => w2 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hw, w1⟩))).2⟩
    rw [u0] at g0 g1
    refine Or.inr ⟨by omega, by linarith, g, hg, rest g hg gc, sep hg iv g0, ?_⟩
    rw [rs g hg gc]
    have st := (N v iv).resolve_left hm g g0
    have tri := abs_sub_le (p g 0) (p v 0) (q v 0)
    rw [abs_sub_comm (p v 0) (q v 0)] at tri
    refine le_trans ?_ (pow ar)
    rw [pow_succ]
    linarith
  · have rq := rs u iu uc
    have more := m3 u iu v iv u0 (by rw [rq, u0]; exact ne.symm)
    rcases h with ⟨c, h, d⟩ | ⟨c, h⟩
    · by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
      · left; rw [last c4]; linarith
      · refine Or.inr ⟨by omega, h, u, iu, rest u iu uc, ?_, ?_⟩ <;> rw [rq]
        · rw [u0]; exact ne.symm
        · exact d.trans (pow m2)
    · left; rw [last (by omega)]; exact h

/-- **Before a long step all four robots are strictly inside.** -/
theorem SixGoalEndsMovingManyShort.longLoose (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (Q : SixGoalInsideMovesLong (-1) p a b x k r h h' (q x)) (hv : v ≠ a ∧ v ≠ b) :
    ¬ OnCirc (p a) (p b) (p v) := fun vc => by
  have hp := Cl.R.inj
  have H := T.H
  have W0 := T.W0
  obtain ⟨lx, on, -⟩ := K.blind T Cl.R Cl.four Q.xi na nb Q.ne
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have kr' : k ≠ r := fun h => by rw [h] at kx; linarith
  have vd := T.deep hv vc
  have one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b r := by
    obtain ⟨g, g', lg, lg', gx, gx', gg, -⟩ := sixGoalReturns_blind hp H Q.xi.1 Q.xi.2 na nb (T.D x Q.xi.1 Q.xi.2)
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) Q.kx.symm Q.rx.symm gx.symm gx'.symm kr' (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have kd := (K.level T Cl.four Q.xi Q.ki Q.ri kx xr Q.lev one).2
  rw [ite_eq_right lx.2.2] at kd
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have wd := K.wide r (fiveQuiet_inner.2 Q.ri) k (fiveQuiet_inner.2 Q.ki)
  have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 5 by unfold sixGoalEndsBothSharedCnt; omega)
  norm_num at pw
  have dep : ∀ {w : Fin n}, OnCirc (p k) (p r) (p w) → p a 1 - p w 1 ≤ β + 3 / 2 * W := fun h => by
    have := (sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq h)).2.2
    linarith
  have vx : v ≠ x := fun h => lx.2.2 (h ▸ vc)
  by_cases sv : SeesOpaque p x v
  · have := dep (Q.seen v vx sv); linarith
  have xd := dep Q.cx
  obtain ⟨u, u1, u2, ⟨t, t0, t1, -, e1⟩, -⟩ := StageInside.nearest hp sv
  have ux : p u 1 < p x 1 := by nlinarith
  have hu := sixGoalEndsBothMove_inner H (ux.trans (H.low x Q.xi.1 Q.xi.2))
  have up := Q.up
  have rl := Q.lev
  exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hu) Q.kx.symm Q.rx.symm vx.symm u1.symm kr' (fun h => by rw [h] at up; linarith) (fun h => by rw [h] at up; linarith)
    (fun h => by rw [rl, h] at up; linarith) (fun h => by rw [rl, h] at up; linarith) u2.symm

/-- **The round of the first long step.** -/
theorem SixGoalEndsMovingManyShort.enter (K : SixGoalEndsMovingManyShort W β p0 p a b) (T : SixGoalEndsMovingManyAt W β ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (hx : x ≠ a ∧ x ≠ b) (far : ¬ SixGoalInsideNear p x (q x)) : SixGoalInsideMovesDead q a b ∧ SixGoalEndsMovingManyLate W β q a b := by
  have W0 := T.W0
  have R := Cl.R
  obtain ⟨na, nb, k, r, h, h', Q⟩ := (sixGoalEndsBothMove_step Cl hx).resolve_left far
  refine ⟨Cl.long Q, ?_⟩
  have all := fun {v} (hv : v ≠ a ∧ v ≠ b) => K.longLoose T Cl na nb Q hv
  have ix := fiveQuiet_inner.2 hx
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have on0 : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {v} hv => all (fiveQuiet_inner.1 hv))
  have c3 := sixGoalEndsBothShared_colsThree (fiveQuiet_inner.2 Q.ki) ix (fiveQuiet_inner.2 Q.ri) kx xr
  -- the other three robots make short steps
  obtain ⟨S, hS⟩ : ∃ S, S = (fiveQuietInner a b).erase x := ⟨_, rfl⟩
  have mS : ∀ {v}, v ∈ S ↔ v ≠ x ∧ (v ≠ a ∧ v ≠ b) := fun {v} => by rw [hS, Finset.mem_erase, fiveQuiet_inner]
  have kS : k ∈ S := mS.2 ⟨Q.kx, Q.ki⟩
  have rS : r ∈ S := mS.2 ⟨Q.rx, Q.ri⟩
  have N : ∀ v ∈ S, SixGoalInsideNear p v (q v) := fun v hv => (sixGoalEndsBothMove_step Cl (mS.1 hv).2).resolve_right fun ⟨va, vb, _⟩ => (mS.1 hv).1 (sixGoalEndsBothShared_oneBlind T.H T.D R.inj Cl.four (mS.1 hv).2 hx va vb na nb)
  have rest : ∀ v ∈ S, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => absurd h (all (mS.1 hv).2)
  have m1 := (sixGoalEndsBothShared_mono N rest).1
  have e1 : sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ sixGoalEndsBothSharedCols p S + 1 := by
    unfold sixGoalEndsBothSharedCols
    rw [← Finset.insert_erase ix, ← hS, Finset.image_insert]
    exact Finset.card_insert_le _ _
  have sub : S ⊆ fiveQuietInner a b := by rw [hS]; exact Finset.erase_subset _ _
  have e2 : sixGoalEndsBothSharedCols q S ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) := Finset.card_le_card (Finset.image_subset_image sub)
  have e3 : sixGoalEndsBothSharedOn (p a) (p b) q S ≤ sixGoalEndsBothSharedOn (p a) (p b) q (fiveQuietInner a b) := Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have o0 : sixGoalEndsBothSharedOn (p a) (p b) p S = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {v} hv => all (mS.1 hv).2)
  have outer : ∀ {v}, SixGoalEndsBothSharedOuter p S v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v ∧ p v 0 ≠ p x 0 := fun {v} o => by
    rcases o with o | o
    · have := (o k kS).trans_lt kx
      exact ⟨Or.inl fun w hw => by
        by_cases e : w = x
        · rw [e]; exact this.le
        · exact o w (mS.2 ⟨e, fiveQuiet_inner.1 hw⟩), this.ne⟩
    · have := xr.trans_le (o r rS)
      exact ⟨Or.inr fun w hw => by
        by_cases e : w = x
        · rw [e]; exact this.le
        · exact o w (mS.2 ⟨e, fiveQuiet_inner.1 hw⟩), this.ne'⟩
  have G := sixGoalEndsBothShared_grow N rest (fun v hv hm o => sixGoalEndsMovingMany_token T R Cl.ins (fun w hw e => mS.2 ⟨fun h => (outer o).2 (by rw [← e, h]), hw⟩) (fun w hw => (mS.1 hw).2) (mS.1 hv).2 hm (outer o).1) ⟨k, kS, r, rS, (kx.trans xr).ne⟩
    fun v hv w hw => K.wide v (sub hv) w (sub hw)
  have wd : ∀ y z : ℝ, (∃ v ∈ S, y ≤ max (p v 0) (q v 0)) → (∃ w ∈ S, min (p w 0) (q w 0) ≤ z) → y - z ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt q a b * W := fun y z hy hz => by
    have h := G y z hy hz
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    rw [o0, on0, add_zero, add_zero] at h
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCols p S := by positivity
    have h1 := sixGoalEndsBothShared_powLe W0 e1
    have h2 := sixGoalEndsBothShared_powLe W0 (add_le_add e2 e3)
    refine le_of_mul_le_mul_left (h.trans ?_) p1
    have p2 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols q S + sixGoalEndsBothSharedOn (p a) (p b) q S) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 p2.le
    have h4 := mul_le_mul_of_nonneg_left h2 p1.le
    rw [pow_succ] at h3
    linarith
  obtain ⟨X1, X2, X3⟩ := sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq Q.cX)
  have hi : ∀ v ∈ fiveQuietInner a b, ∃ w ∈ S, q v 0 ≤ max (p w 0) (q w 0) := fun v hv => by
    by_cases e : v = x
    · exact ⟨r, rS, by rw [e]; exact X2.trans (le_max_left _ _)⟩
    · exact ⟨v, mS.2 ⟨e, fiveQuiet_inner.1 hv⟩, le_max_right _ _⟩
  have lo : ∀ v ∈ fiveQuietInner a b, ∃ w ∈ S, min (p w 0) (q w 0) ≤ q v 0 := fun v hv => by
    by_cases e : v = x
    · exact ⟨k, kS, by rw [e]; exact (min_le_left _ _).trans X1⟩
    · exact ⟨v, mS.2 ⟨e, fiveQuiet_inner.1 hv⟩, min_le_right _ _⟩
  have two := sixGoalEndsBothMove_apart (N k kS) (N r rS) (kx.trans xr).ne
  refine ⟨⟨k, sub kS, r, sub rS, two⟩, fun v hv w hw => wd _ _ (hi v hv) (lo w hw), fun v lv => Or.inl ?_⟩
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  rw [R.ee]
  have t := sixGoalEndsBothShared_colsTwo (sub kS) (sub rS) two
  -- the bounds for the old and the new number of columns
  have bd : sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) 0 * W ≤ sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W ∧
      9 / 32 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ≤ sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W := by
    unfold sixGoalEndsBothSharedCnt
    rw [on0]
    rcases (show sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∨ sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 4 by omega) with c | c
    · have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono t) W0.le
      rw [c]
      norm_num [sixGoalEndsBothSharedE]
      norm_num [sixGoalEndsBothSharedL] at this ⊢
      constructor <;> linarith
    · have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono (show 3 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) by omega)) W0.le
      rw [c]
      norm_num [sixGoalEndsBothSharedE]
      norm_num [sixGoalEndsBothSharedL] at this ⊢
      constructor <;> linarith
  by_cases e : v = x
  · rw [e]
    obtain ⟨lx, -⟩ := K.blind T R Cl.four hx na nb Q.ne
    have kd := (K.level T Cl.four hx Q.ki Q.ri kx xr Q.lev (Or.inl (T.loose Q.ki (all Q.ki)))).2
    rw [ite_eq_right lx.2.2] at kd
    have := K.wide r (sub rS) k (sub kS)
    linarith [bd.2]
  · by_cases hm : q v = p v
    · rw [hm]
      have := K.low v (T.loose hv (all hv))
      rw [on0] at this
      linarith [bd.1]
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, -, uc, -⟩
    · rw [on0] at h; linarith [bd.1]
    · exact absurd uc (all hu)

/-- **The state of the rounds after the four robots have parted.** -/
def SixGoalEndsMovingManyApart (W β ρ : ℝ) (p0 p : Config n) (a b : Fin n) : Prop :=
  SixGoalEndsMovingManyAt W β ρ p0 p a b ∧ (SixGoalEndsMovingManyShort W β p0 p a b ∨ (SixGoalInsideMovesDead p a b ∧ SixGoalEndsMovingManyLate W β p a b))

/-- **One round after the four robots have parted.** -/
theorem SixGoalEndsMovingManyApart.next (S : SixGoalEndsMovingManyApart W β ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) : SixGoalEndsMovingManyApart W β ρ p0 q a b := by
  obtain ⟨T, S⟩ := S
  have st : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (q v) ∧ (ρ ≤ q v 0 - p a 0 ∧ ρ ≤ p b 0 - q v 0) := fun v v1 v2 => by
    rcases S with K | ⟨dead, L⟩
    · exact K.stays T R ins four ⟨v1, v2⟩
    · exact L.stays T R ins four dead ⟨v1, v2⟩
  have C : SixGoalInsideMovesClean χ col τ s (-1) p q a b := ⟨R, injq, four, T.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (T.irr v v1 v2 v3)⟩
  refine ⟨T.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
  rcases S with K | ⟨dead, L⟩
  · by_cases N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v)
    · exact Or.inl (K.next T C N)
    · push Not at N
      obtain ⟨x, hx, far⟩ := N
      exact Or.inr (K.enter T C (fiveQuiet_inner.1 hx) far)
  · exact Or.inr ⟨C.dead dead, L.next T C dead⟩

end Engine

/-! ## While all four are in one column -/

section Single

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {t d : ℝ} {a b u v x : Fin n}

/-- **All four robots are in one column, near one end of a wide disc**: a loose one is at depth at most `d`; the column is at the distance `t` from the column of the near end, or at most `4/3 t` and one of the four is on the circle. -/
structure SixGoalEndsMovingManySingle (t d : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  T : SixGoalEndsMovingManyAt (4 / 9 * t) (d + 4 / 9 * t) t p0 p a b
  d0 : 0 ≤ d
  far : 7 * t ≤ p b 0 - p a 0
  one : SixGoalEndsBothSharedOne p a b
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ d
  near : ∀ v ∈ fiveQuietInner a b, 3 * (p v 0 - p a 0) ≤ 4 * t ∨ 3 * (p b 0 - p v 0) ≤ 4 * t
  first : (∀ v ∈ fiveQuietInner a b, p v 0 - p a 0 = t ∨ p b 0 - p v 0 = t) ∨ ∃ u ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p u)

/-- **The landings of a round before which all four are in one column**: on the circle, or at depth at most `d + 4/9 t`, and at most `d` if they are in one column after the round too. -/
theorem SixGoalEndsMovingManySingle.land (S : SixGoalEndsMovingManySingle t d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ FiveQuietMove p a b x (q x) ∧ (OnCirc (p a) (p b) (q x) ∨ (p a 1 - q x 1 ≤ d + 4 / 9 * t ∧ (SixGoalEndsBothSharedOne q a b → p a 1 - q x 1 ≤ d))) := by
  have t0 := S.T.r0
  have H := S.T.H
  have so := fun {v} (hv : v ≠ a ∧ v ≠ b) => Or.inl (b := SeesOpaque p v b) (sixGoalEndsBothOne_sees R.inj H S.one hv).1
  obtain ⟨nc, Mv, -, -⟩ := S.T.sight R ins hx (so hx) hm
  refine ⟨nc, Mv, or_iff_not_imp_left.2 fun nq => ?_⟩
  obtain ⟨-, -, -, -, ne, h⟩ := sixGoalEndsMovingMany_sight S.T R ins hx (so hx) hm
  obtain ⟨dr, h⟩ := h.resolve_left nq
  have ix := fiveQuiet_inner.2 hx
  have dx := S.low x (S.T.loose hx nc)
  rcases h with ⟨v, hv, vx, v0, v1, v2⟩ | ⟨k, l, hk, -, -, -, k0, -⟩
  swap
  · exact absurd (S.one k (fiveQuiet_inner.2 hk) x ix) k0.ne
  by_cases vc : OnCirc (p a) (p b) (p v)
  swap
  · have := S.low v (S.T.loose hv vc)
    exact ⟨by linarith, fun _ => by linarith⟩
  constructor
  · obtain ⟨x0, x1⟩ := H.strict hx.1 hx.2
    rcases S.near x ix with h | h
    · have := dr a (by linarith)
      rw [abs_of_neg (by linarith)] at this
      linarith
    · have := dr b (by linarith)
      rw [abs_of_pos (by linarith)] at this
      linarith
  · intro I
    have rv : q v = p v := by
      by_contra h; exact (S.T.sight R ins hv (so hv) h).1 vc
    exact absurd (by rw [I x ix v (fiveQuiet_inner.2 hv), rv, v0]) ne

/-- The depths after a round before which all four are in one column. -/
theorem SixGoalEndsMovingManySingle.deep (S : SixGoalEndsMovingManySingle t d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (nq : ¬ OnCirc (p a) (p b) (q x)) :
    p a 1 - q x 1 ≤ d + 4 / 9 * t ∧ (SixGoalEndsBothSharedOne q a b → p a 1 - q x 1 ≤ d) := by
  have t0 := S.T.r0
  by_cases hm : q x = p x
  · rw [hm] at nq ⊢
    have := S.low x (S.T.loose hx nq)
    exact ⟨by linarith, fun _ => this⟩
  · exact (S.land R ins hx hm).2.2.resolve_left nq

/-- **Such a round is clean.** -/
theorem SixGoalEndsMovingManySingle.clean (S : SixGoalEndsMovingManySingle t d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) :
    SixGoalInsideMovesClean χ col τ s (-1) p q a b ∧ SixGoalEndsMovingManyAt (4 / 9 * t) (d + 4 / 9 * t) t p0 q a b := by
  have t0 := S.T.r0
  have side : ∀ v, v ≠ a → v ≠ b → t ≤ q v 0 - p a 0 ∧ t ≤ p b 0 - q v 0 := fun v v1 v2 => by
    by_cases hm : q v = p v
    · rw [hm]; exact S.T.side v v1 v2
    · exact (S.T.sight R ins ⟨v1, v2⟩ (Or.inl (sixGoalEndsBothOne_sees R.inj S.T.H S.one ⟨v1, v2⟩).1) hm).2.2.1
  have Dq : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (q v) := fun v v1 v2 => by
    by_cases nq : OnCirc (p a) (p b) (q v)
    · exact le_of_eq nq
    have low := R.new.low v v1 v2
    rw [R.ee] at low
    exact (S.T.shallow (side v v1 v2).1 (side v v1 v2).2 low (by linarith [(S.deep R ins ⟨v1, v2⟩ nq).1])).1
  have C : SixGoalInsideMovesClean χ col τ s (-1) p q a b := ⟨R, injq, four, S.T.D, Dq, ins, fun v v1 v2 v3 v4 => absurd v4 (S.T.irr v v1 v2 v3)⟩
  exact ⟨C, S.T.next C side⟩

/-- **The state of the rounds after a way out of one end after which all four are in one column**: they still are, or they have parted. -/
def SixGoalEndsMovingManyState (p : Config n) (a b : Fin n) : Prop :=
  (∃ t d p0, SixGoalEndsMovingManySingle t d p0 p a b) ∨ ∃ W β ρ p0, SixGoalEndsMovingManyApart W β ρ p0 p a b

/-- In this state all are in the disc. -/
theorem SixGoalEndsMovingManyState.disc (S : SixGoalEndsMovingManyState p a b) : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v) := by
  rcases S with ⟨_, _, _, S⟩ | ⟨_, _, _, _, S⟩
  · exact S.T.D
  · exact S.1.D

/-- **One round before which all four are in one column.** -/
theorem SixGoalEndsMovingManySingle.next (S : SixGoalEndsMovingManySingle t d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) : SixGoalEndsMovingManyState q a b := by
  have t0 := S.T.r0
  have H := S.T.H
  have far := S.far
  obtain ⟨C, T'⟩ := S.clean R injq ins four
  have dq := fun {v} (lv : SixGoalReturnsLoose q a b v) => S.deep R ins (C.looseQ lv).1 (C.looseQ lv).2
  have so := fun {v} (hv : v ≠ a ∧ v ≠ b) => Or.inl (b := SeesOpaque p v b) (sixGoalEndsBothOne_sees R.inj H S.one hv).1
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  have cg := fiveQuiet_inner.1 hg
  obtain ⟨gA, gB⟩ := S.T.side g cg.1 cg.2
  -- the steps: short against the ends, and to the middle
  have st : ∀ v ∈ fiveQuietInner a b, 3 * |q v 0 - p g 0| ≤ p g 0 - p a 0 ∧ 3 * |q v 0 - p g 0| ≤ p b 0 - p g 0 ∧ (2 * p g 0 < p a 0 + p b 0 → p g 0 ≤ q v 0) ∧ (p a 0 + p b 0 < 2 * p g 0 → q v 0 ≤ p g 0) := fun v hv => by
    have cv := fiveQuiet_inner.1 hv
    have e := S.one g hg v hv
    rw [e] at gA gB ⊢
    by_cases hm : q v = p v
    · rw [hm, sub_self, abs_zero]; exact ⟨by linarith, by linarith, fun _ => le_rfl, fun _ => le_rfl⟩
    obtain ⟨nc, Mv, -⟩ := S.land R ins cv hm
    have m1 := Mv.short a (by linarith)
    have m2 := Mv.short b (by linarith)
    rw [abs_of_neg (show p a 0 - p v 0 < 0 by linarith)] at m1
    rw [abs_of_pos (show 0 < p b 0 - p v 0 by linarith)] at m2
    have hm' : step5 χ n m col τ s p v ≠ p v := by rw [← R.at' v]; exact hm
    have inw := FiveHidden.fiveHidden_inward R.ch R.inj H R.sg hv (sixGoalEndsBothOne_sees R.inj H S.one cv).1 nc hm'
    rw [← R.at' v] at inw
    exact ⟨by linarith, by linarith, fun h => (inw.1 h).le, fun h => (inw.2 h).le⟩
  by_cases I : SixGoalEndsBothSharedOne q a b
  · refine Or.inl ⟨t, d, p0, T', S.d0, by rw [R.ee, R.ef]; exact far, I, fun v lv => by rw [R.ee]; exact (dq lv).2 I, ?_, ?_⟩
    all_goals
      by_cases M : ∀ v ∈ fiveQuietInner a b, q v = p v
    · intro v hv; rw [R.ee, R.ef, M v hv]; exact S.near v hv
    · push Not at M
      obtain ⟨x, hx, mx⟩ := M
      obtain ⟨nc, Mv, -⟩ := S.land R ins (fiveQuiet_inner.1 hx) mx
      -- nobody was on the circle, so this is the first move
      have F := S.first.resolve_right fun ⟨u, hu, uc⟩ => by
        have ru : q u = p u := by
          by_contra h; exact (S.land R ins (fiveQuiet_inner.1 hu) h).1 uc
        exact Mv.ne (by rw [I x hx u hu, ru, S.one u hu x hx])
      intro v hv
      rw [R.ee, R.ef]
      obtain ⟨h1, h2, -⟩ := st v hv
      have h3 := le_abs_self (q v 0 - p g 0)
      have h4 := neg_le_abs (q v 0 - p g 0)
      rcases F g hg with h | h
      · left; linarith
      · right; linarith
    · rcases S.first with h | ⟨u, hu, uc⟩
      · left; intro v hv; rw [R.ee, R.ef, M v hv]; exact h v hv
      · right; exact ⟨u, hu, by rw [R.ee, R.ef, M u hu]; exact uc⟩
    · push Not at M
      obtain ⟨x, hx, mx⟩ := M
      have cx := fiveQuiet_inner.1 hx
      rcases sixGoalEndsMovingMany_token (S := fiveQuietInner a b) S.T R ins (fun w hw _ => fiveQuiet_inner.2 hw) (fun w hw => fiveQuiet_inner.1 hw) cx mx (Or.inl fun w hw => (S.one x hx w hw).le) with ⟨w, hw, -, h⟩ | ⟨w, hw, -, h, -⟩
      · exact absurd (I w hw x hx) h
      · right; exact ⟨w, hw, by rw [R.ee, R.ef]; exact h⟩
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, q v 0 < q w 0 := by
    unfold SixGoalEndsBothSharedOne at I
    push Not at I
    obtain ⟨v, hv, w, hw, ne⟩ := I
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨v, hv, w, hw, h⟩
    · exact ⟨w, hw, v, hv, h⟩
  have near : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, q v 0 - q w 0 ≤ 4 / 9 * t := fun v hv w hw => by
    obtain ⟨v1, v2, v3, v4⟩ := st v hv
    obtain ⟨w1, w2, w3, w4⟩ := st w hw
    have h1 := le_abs_self (q v 0 - p g 0)
    have h2 := neg_le_abs (q w 0 - p g 0)
    rcases S.near g hg with h | h
    · linarith [w3 (by linarith)]
    · linarith [v4 (by linarith)]
  have low : ∀ v, SixGoalReturnsLoose q a b v → q a 1 - q v 1 ≤ d + 4 / 9 * t := fun v lv => by rw [R.ee]; exact (dq lv).1
  have w0 : 0 < 4 / 9 * t := by linarith
  refine Or.inr ⟨4 / 9 * t, d + 4 / 9 * t, t, q, ⟨T'.H, rfl, rfl, w0, T'.d0, t0, T'.wide, T'.top, T'.D, T'.irr, T'.side⟩, Or.inl ⟨fun _ _ _ _ h => h, two, fun v hv w hw => ?_, fun v lv _ => ?_, fun v lv => ?_⟩⟩
  · obtain ⟨v1, hv1, w1, hw1, lt⟩ := two
    have c2 := sixGoalEndsBothShared_colsTwo hv1 hw1 lt.ne
    have := sixGoalEndsBothShared_powLe w0 (show 2 ≤ sixGoalEndsBothSharedCnt q a b by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at this
    linarith [near v hv w hw]
  · have : 0 ≤ (sixGoalEndsBothSharedMates q q a b v : ℝ) * (256 / 243 * (4 / 9 * t)) := by positivity
    linarith [low v lv]
  · have : 0 ≤ sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (q a) (q b) q (fiveQuietInner a b)) * (4 / 9 * t) := by
      refine mul_nonneg ?_ w0.le
      unfold sixGoalEndsBothSharedE; split_ifs <;> norm_num
    linarith [low v lv]

end Single

/-! ## The way out, and round after round -/

section Out

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b v : Fin n} {s u : ℕ}

/-- **The numbers of the way out**: `t` is the distance of the column to that of the resting end, `d` the largest depth, `W` the old distance of the ends and `D` the new one. -/
theorem sixGoalEndsMovingMany_topReal {t d W D : ℝ} (t0 : 0 < t) (tW : t ≤ W) (d0 : 0 ≤ d) (near : d ^ 2 ≤ 3 * W * t) (far : 7 * W + 6 * d ≤ D) : (d + 4 / 9 * t + 8 / 3 * (4 / 9 * t)) ^ 2 < t * (D - t) := by
  nlinarith [mul_nonneg t0.le (sub_nonneg.2 tW), mul_nonneg t0.le d0, mul_pos t0 t0, mul_nonneg t0.le (sub_nonneg.2 far)]

/-- **The state after a way out of one end** before which all were near and after which all four are in one column. -/
theorem sixGoalEndsMovingMany_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (four : (fiveQuietInner a b).card = 4) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : ∃ t d, SixGoalEndsMovingManySingle t d (c (s + 1)) (c (s + 1)) a b := by
  have hab := fiveQuiet_lt H
  obtain ⟨I0, rest⟩ := sixGoalEndsBothOne_still hχ hr H K four ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2) fun h => Or.inl h.1)) I
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, h1, h2, lev, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hg)
  have H' := fiveSettledRun_right H
  obtain ⟨l, hl, deep⟩ := (fiveQuietInner a b).exists_min_image (fun v => c s v 1) ⟨g, hg⟩
  simp only at deep
  have cl := fiveQuiet_inner.1 hl
  have ll := H.low l cl.1 cl.2
  obtain ⟨la, lb⟩ := H.strict cl.1 cl.2
  obtain ⟨r, hs, es⟩ := hr.step s
  obtain ⟨d, hd⟩ : ∃ d, d = c s a 1 - c s l 1 := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  have cols : ∀ v ∈ fiveQuietInner a b, c (s + 1) v 0 = c s l 0 := fun v hv => by rw [rest v hv]; exact I0 v hv l hl
  have low : ∀ v, v ≠ a → v ≠ b → c (s + 1) a 1 - c (s + 1) v 1 ≤ d := fun v v1 v2 => by
    have iv := fiveQuiet_inner.2 ⟨v1, v2⟩
    rw [rest v iv, lev]; linarith [deep v iv]
  -- what is common to the two ends
  have fin : ∀ t W : ℝ, 0 < t → t ≤ W → d ^ 2 ≤ 3 * W * t → 7 * W + 6 * d ≤ c (s + 1) b 0 - c (s + 1) a 0 → (c s l 0 - c (s + 1) a 0 = t ∨ c (s + 1) b 0 - c s l 0 = t) → ∃ t d, SixGoalEndsMovingManySingle t d (c (s + 1)) (c (s + 1)) a b := fun t W t0 tW near far e => by
    have top := sixGoalEndsMovingMany_topReal t0 tW d0.le near far
    have side : ∀ v, v ≠ a → v ≠ b → t ≤ c (s + 1) v 0 - c (s + 1) a 0 ∧ t ≤ c (s + 1) b 0 - c (s + 1) v 0 := fun v v1 v2 => by
      rw [cols v (fiveQuiet_inner.2 ⟨v1, v2⟩)]
      rcases e with e | e <;> constructor <;> linarith
    have off : ∀ v, v ≠ a → v ≠ b → InDisc (c (s + 1) a) (c (s + 1) b) (c (s + 1) v) ∧ ¬ OnCirc (c (s + 1) a) (c (s + 1) b) (c (s + 1) v) := fun v v1 v2 => by
      obtain ⟨s1, s2⟩ := side v v1 v2
      have l1 := low v v1 v2
      have l2 := K.low v v1 v2
      rw [sixGoalInside_discIff K.lev.symm, sixGoalInside_circIff K.lev.symm]
      have h3 := sixGoalEndsMovingMany_areaReal s1 s2
      have h4 : (c (s + 1) a 1 - c (s + 1) v 1) ^ 2 ≤ (d + 4 / 9 * t + 8 / 3 * (4 / 9 * t)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      constructor
      · nlinarith
      · intro h; nlinarith
    exact ⟨t, d, ⟨K, rfl, rfl, by linarith, by linarith, t0, by linarith, top, fun v v1 v2 => (off v v1 v2).1, fun v v1 v2 h => absurd h (off v v1 v2).2, side⟩, d0.le, by linarith, I, fun v lv => low v lv.1.1 lv.1.2,
      fun v hv => by rw [cols v hv]; exact e.imp (fun e => by linarith) fun e => by linarith, Or.inl fun v hv => by rw [cols v hv]; exact e⟩
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · have ob := ((FiveBills.fiveBills_end hχ hr H' (by linarith)).resolve_left eb).2.1
    unfold FiveFar.fiveFarWidth at ob
    have fb := sixGoalEndsBothOne_reach (χ := χ) (col := col) (τ := σ s) (hr.inj s) H' hs (by rw [sixGoalInsideMoves_innerSwap]; exact four) (fun v h1 h2 => StageInside.sees_symm (sixGoalEndsBothOne_sees (hr.inj s) H I0 ⟨h2, h1⟩).2) cl.symm (by rw [← es]; linarith)
    rw [← es, H.lev] at fb
    refine fin (c s l 0 - c s a 0) (c s b 0 - c s a 0) (by linarith) (by linarith) ?_ (by rw [ea]; linarith) (Or.inl (by rw [ea]))
    have := (N l hl).toA
    rw [hd]; nlinarith
  · have oa := ((FiveBills.fiveBills_end hχ hr H (by linarith)).resolve_left ea).2.1
    unfold FiveFar.fiveFarWidth at oa
    have fa := sixGoalEndsBothOne_reach (χ := χ) (col := col) (τ := σ s) (hr.inj s) H hs four (fun v h1 h2 => StageInside.sees_symm (sixGoalEndsBothOne_sees (hr.inj s) H I0 ⟨h1, h2⟩).1) cl (by rw [← es]; linarith)
    rw [← es] at fa
    refine fin (c s b 0 - c s l 0) (c s b 0 - c s a 0) (by linarith) (by linarith) ?_ (by rw [eb]; linarith) (Or.inr (by rw [eb]))
    have := (N l hl).toB
    rw [hd]; nlinarith

/-- **Nobody leaves the disc, round after round, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsMovingMany_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalEndsMovingManyState (c u) a b) (P : ∀ r, u ≤ r → Pair (-1) (c r) a b) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → SixGoalEndsMovingManyState (c r) a b := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact S
  | succ r h ih =>
    have D := ih.disc
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
    obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr (P r h) (P (r + 1) (by omega)) D (fiveQuiet_inner.1 hy)
    obtain ⟨t, hs, es⟩ := hr.step r
    have R : SixGoalEveryStartRound χ col (σ r) t (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, P r h, P (r + 1) (by omega), ea, eb⟩
    have ins := sixGoalEndsLate_loose (P r h) D (never r h)
    rcases ih with ⟨t, d, p0, S⟩ | ⟨W, β, ρ, p0, S⟩
    · exact S.next R (hr.inj (r + 1)) ins four
    · exact Or.inr ⟨W, β, ρ, p0, S.next R (hr.inj (r + 1)) ins four⟩

/-! ## What is left -/

/-- **What is left of the late ways out**, a condition on the round from `p` to `q`: the residual of `SixGoalEndsMovingFew.lean`, and the four robots between the ends are not all in one column after the round.
So exactly one end moves, exactly three robots share the outermost column next to it, and the fourth one is strictly nearer to the end that rests (`sixGoalEndsMovingMany_shape`). -/
def SixGoalEndsMovingManyLeft (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsMovingFewLeft p q a b ∧ ¬ SixGoalEndsBothSharedOne q a b

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsMovingMany_smaller (h : SixGoalEndsMovingManyLeft p q a b) : SixGoalEndsMovingFewLeft p q a b := h.1

/-- **A way out of one end after which all four are in one column is in the old residual** and not in the new one. -/
theorem sixGoalEndsMovingMany_old (four : (fiveQuietInner a b).card = 4) (M : SixGoalEndsLateOneEnd p q a b) (I : SixGoalEndsBothSharedOne q a b) : SixGoalEndsMovingFewLeft p q a b ∧ ¬ SixGoalEndsMovingManyLeft p q a b := by
  have third : ∀ i j : Fin n, ∃ v ∈ fiveQuietInner a b, v ≠ i ∧ v ≠ j := fun i j => by
    obtain ⟨v, hv, nv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := fiveQuietInner a b) (lt_of_le_of_lt (Finset.card_le_two) (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nv
    exact ⟨v, hv, nv⟩
  have T : ¬ SixGoalEndsMovingThreeTwo p q a b := fun T => by
    rcases M with ⟨-, h⟩ | ⟨h, -⟩
    · obtain ⟨i, hi, j, -, -, -, l⟩ := T.1 h
      obtain ⟨v, hv, v1, v2⟩ := third i j
      exact (l v hv v1 v2).ne (I v hv i hi)
    · obtain ⟨i, hi, j, -, -, -, l⟩ := T.2 h
      obtain ⟨v, hv, v1, v2⟩ := third i j
      exact (l v hv v1 v2).ne (I i hi v hv)
  refine ⟨⟨⟨⟨⟨M, fun F => ?_⟩, fun h => T h.2⟩, fun h => T h.2⟩, T⟩, fun h => h.2 I⟩
  rcases M with ⟨-, h⟩ | ⟨h, -⟩
  · obtain ⟨j, hj, l⟩ := F.1 h
    obtain ⟨v, hv, v1, -⟩ := third j j
    exact (l v hv v1).ne (I v hv j hj)
  · obtain ⟨j, hj, l⟩ := F.2 h
    obtain ⟨v, hv, v1, -⟩ := third j j
    exact (l v hv v1).ne (I j hj v hv)

/-- **The shape of what is left**: exactly one end moves; three different robots `i`, `j`, `k` share the outermost column next to it; the fourth one, `y`, is strictly nearer to the column of the end that rests. -/
theorem sixGoalEndsMovingMany_shape (four : (fiveQuietInner a b).card = 4) (h : SixGoalEndsMovingManyLeft p q a b) :
    ∃ i j k y, fiveQuietInner a b = {i, j, k, y} ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ (y ≠ i ∧ y ≠ j ∧ y ≠ k) ∧ q i 0 = q j 0 ∧ q j 0 = q k 0 ∧ ((q a = p a ∧ q b ≠ p b ∧ q y 0 < q i 0) ∨ (q b = p b ∧ q a ≠ p a ∧ q i 0 < q y 0)) := by
  have key : ∀ i j k : Fin n, i ∈ fiveQuietInner a b → j ∈ fiveQuietInner a b → k ∈ fiveQuietInner a b → i ≠ j → i ≠ k → j ≠ k → q i 0 = q j 0 → q j 0 = q k 0 →
      ∃ y ∈ fiveQuietInner a b, fiveQuietInner a b = {i, j, k, y} ∧ (y ≠ i ∧ y ≠ j ∧ y ≠ k) ∧ q y 0 ≠ q i 0 := fun i j k hi hj hk ij ik jk e1 e2 => by
    have c3 : ({i, j, k} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨i, j, k, ij, ik, jk, rfl⟩
    obtain ⟨y, hy, ny⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, k}) (t := fiveQuietInner a b) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ny
    have all : fiveQuietInner a b = {i, j, k, y} := by
      refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · rw [four, Finset.card_insert_of_notMem (by simp [ij, ik, Ne.symm ny.1]), Finset.card_eq_three.2 ⟨j, k, y, jk, Ne.symm ny.2.1, Ne.symm ny.2.2, rfl⟩]
    refine ⟨y, hy, all, ny, fun e => h.2 ?_⟩
    have eq : ∀ v ∈ fiveQuietInner a b, q v 0 = q i 0 := fun v hv => by
      rw [all] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · rfl
      · exact e1.symm
      · exact (e1.trans e2).symm
      · exact e
    exact fun v hv w hw => (eq v hv).trans (eq w hw).symm
  rcases sixGoalEndsMovingFew_many (Finset.card_pos.1 (by omega)) h.1 with ⟨ea, eb, i, hi, j, hj, k, hk, ij, ik, jk, e1, e2, top⟩ | ⟨eb, ea, i, hi, j, hj, k, hk, ij, ik, jk, e1, e2, top⟩
  all_goals
    obtain ⟨y, hy, all, ny, ne⟩ := key i j k hi hj hk ij ik jk e1 e2
    refine ⟨i, j, k, y, all, ⟨ij, ik, jk⟩, ny, e1, e2, ?_⟩
  · exact Or.inl ⟨ea, eb, lt_of_le_of_ne (top y hy) ne⟩
  · exact Or.inr ⟨eb, ea, lt_of_le_of_ne (top y hy) ne.symm⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **`Goal3` after ONE late way out of one end after which all four robots between the ends are in ONE column**: all four were near before it, exactly one end moves, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsMovingMany_four (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨t, d, S⟩ := sixGoalEndsMovingMany_begin hχ hr (P s le_rfl) (P (s + 1) (by omega)) four N M I
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  have D := (sixGoalEndsMovingMany_stay hχ hr four (Or.inl ⟨t, d, _, S⟩) (fun r h => P r (by omega)) never r hr1).disc
  obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr (P r (by omega)) (P (r + 1) (by omega)) D (fiveQuiet_inner.1 hg)
  exact Mr.elim (fun h => h h1) fun h => h h2

/-- **One late way out, of one end or of both, is enough for `Goal3`, unless the round is in the new residual**: all four were near before it, no landing of this round is low, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsMovingMany_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) : (∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r)) ∨ SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b := by
  have one : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b → (∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r)) ∨ SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b := fun M => by
    by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
    · exact Or.inl (sixGoalEndsMovingMany_four hχ hr P N M I)
    · exact (sixGoalEndsMovingFew_reduce hχ hr P N L M).imp id fun h => ⟨h, I⟩
  have M := (sixGoalEndsMove_who (P s le_rfl)).1 M
  by_cases ma : c (s + 1) a = c s a
  · exact one (Or.inl ⟨ma, M.resolve_left fun h => h ma⟩)
  by_cases mb : c (s + 1) b = c s b
  · exact one (Or.inr ⟨ma, mb⟩)
  exact Or.inl (sixGoalEndsBothOne_goal hχ hr P N L ma mb)

/-- **Every late way out in a run without `Goal3`** with the same ends for ever and always at least three of the four in the disc is in the new residual: ONE end moves, exactly three robots share the column next to it, and the fourth is strictly nearer to the end that rests. -/
theorem sixGoalEndsMovingMany_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  refine ⟨S, TS, fun s hs M => (sixGoalEndsMovingMany_goal hχ hr (fun r h => P r (by omega)) (G s hs).1 (low s (by omega)) M).resolve_left ?_⟩
  rintro ⟨r, r1, r2⟩
  exact never r (by omega) r2

/-- **`Goal3` from round `T` on**, if no round is in the new residual. -/
theorem sixGoalEndsMovingMany_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (free : ∀ r, T ≤ r → ¬ SixGoalEndsMovingManyLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsMovingMany_left hχ hr P three never
  obtain ⟨r, hr1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact free r (by omega) (G r hr1 M)

end Six

/-! ## Such a round occurs -/

section Occurs

/-- **The hypotheses of `sixGoalEndsMovingMany_four` on the ROUND can be met**, for every choice: a fair run of six robots of one colour whose first round is a way out of the right end alone, all four near before it, no low landing, all four in one column after it, and `Goal3` holds neither in the configuration just before the round nor in the one just after it.
The round is in the old residual `SixGoalEndsMovingFewLeft` and not in the new one.  The six places are those of `sixGoalEndsBothOneCfg`.  It is a statement about ONE round: that the `Pair` stays for ever in this run is not claimed. -/
theorem sixGoalEndsMovingMany_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsBothSharedOne (c 1) 0 1 ∧ SixGoalEndsMovingFewLeft (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsMovingManyLeft (c 0) (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsBothOne_cfg
  have inj : Function.Injective sixGoalEndsBothOneCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [q1, k1, l1, y1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) sixGoalEndsBothOneCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsBothOneCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 1 → c 1 i = c 0 i := fun i h => run_rounds_idle hr 0 i fun h' => h h'
  rw [← c0] at a0 a1 b0 b1 q0 q1 l0 l1 k0 k1 y0 y1
  have P0 : Pair (-1) (c 0) 0 1 := fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    rw [a0, a1, b0]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have P0' : Pair 1 (c 0) 1 0 := by have := Pair.swap P0; rwa [neg_neg] at this
  have lb : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [b0, b1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0, a1]; norm_num
      · exact absurd rfl h1
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, b0, b1, k0, k1]; norm_num
  obtain ⟨P1', -, -⟩ := sixGoalEndsMove_outTo hχ hr P0' lb (by rw [rest 0 (by decide)])
  have P1 : Pair (-1) (c 1) 0 1 := Pair.swap P1'
  have nb : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lb; exact lt_irrefl _ lb
  rw [b0] at lb
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have col1 : ∀ v ∈ fiveQuietInner (0 : Fin 6) 1, c 1 v 0 = 50 := fun v hv => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j1]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · exact q0
    · exact l0
    · exact k0
    · exact y0
  have one : SixGoalEndsBothSharedOne (c 1) 0 1 := fun v hv w hw => (col1 v hv).trans (col1 w hw).symm
  have M : SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 := Or.inl ⟨rest 0 (by decide), nb⟩
  obtain ⟨old, new⟩ := sixGoalEndsMovingMany_old (sixGoalEndsNever_card (by decide)) M one
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, M, one, old, new, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).2)
  · rintro (h | ⟨h, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 0 (by decide), rest 2 (by decide), a0, a1, q0, q1] at this
      linarith
    · obtain ⟨i, j, h⟩ := h
      exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingMany
