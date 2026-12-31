module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared

/-!
# Six robots with the same two ends: a late way out of both ends, with single outer columns, is the last one

Hub task #7961 (continues #7938, `Opaque/SixGoalEndsShared.lean`, item (2) there), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**SOLVED for single outer columns, for every choice**: if BOTH ends move in a late way out and the leftmost and the rightmost robot between them are alone in their columns right after it, nobody leaves the disc any more, the ends rest, and `Goal3` comes (`_goal`).  ONE such way out is enough.
**OPEN**: a way out of both ends right after which an outer column is shared, and the residual `SixGoalEndsSharedLeft` of one end (`_left` names both).

Two kinds of statements are kept apart.  `_goal`, `_left`, `_three` ASSUME that the two ends are a `Pair` in all later rounds (a hypothesis on the whole run).  `_occurs` gives a run with a round as in `_goal`; it is about that ONE round and does not claim that the `Pair` stays for ever.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": `SixGoalEndsEpochsNear`.  "Low landing": `SixGoalEndsReturnLow`.  "Single": `SixGoalEndsLateSingle`.
"Blind": sees neither end.  "Loose": strictly inside the disc.  "Long step": `SixGoalInsideMovesLong`.  `W` is the distance of the ends before the way out, `δ` a bound for the depths after it.

## Status

All names start with `sixGoalEndsBothMove` or `SixGoalEndsBothMove`.  Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous schedule); those about one round get the first from `SixGoalEveryStartRound` or `SixGoalInsideMovesClean`.  They are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of BOTH ends** | `sixGoalEndsBothMove_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; both ends move in it; the outer columns are single after it |
| what every late way out looks like without `Goal3`: the outermost column next to an end that moved is shared (`SixGoalEndsBothMoveLeft`) | `sixGoalEndsBothMove_left` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsBothMove_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; `SixGoalEndsSharedFree` after EVERY way out from `T` on |
| the hypotheses of `_goal` on the round can be met | `sixGoalEndsBothMove_occurs` (with `_cfg`, `_ssync`) | PROVED for every choice, an example: one colour, a fair run, the first round.  That the `Pair` stays for ever is NOT claimed |
| the state after the way out | `sixGoalEndsBothMove_start`, `sixGoalEndsBothMove_begin` | PROVED.  `_start`: `Pair (-1)` after the round, each end goes out by at least `κ W`, `κ ≥ 3`, all between the old columns and at depth at most `δ`, `i`, `j` alone outermost, the inequality between `δ` and `κ`.  `_begin`: four robots between the ends and the hypotheses of `_goal`, the `Pair` only before and after round `s` |
| **nobody leaves the disc, round after round** | `sixGoalEndsBothMove_stay` | PROVED.  Four robots between the ends; `SixGoalEndsBothMoveState` in round `u`; `Pair (-1)` and not `Goal3` in all rounds from `u` on |
| one round before a long step: the landings; nobody leaves the disc; the circle rests | `SixGoalEndsBothMoveFree.land`, `.stays`, `.rests` | PROVED.  `SixGoalEndsBothMoveAt`, `SixGoalEndsBothMoveFree`, the ends rest, a loose robot, four robots between the ends, a bound for the depth of the loose ones |
| a blind robot is not deep and lands not deep, between two robots | `SixGoalEndsBothMoveFree.blind` | PROVED.  The same; the robot is blind and moves |
| two level robots, one of them loose, are at depth at most `δ` | `SixGoalEndsBothMoveFree.level` | PROVED.  The same; a third robot is not outermost |
| at most one robot is blind | `SixGoalEndsBothMoveFree.oneBlind` | PROVED.  `SixGoalEndsBothMoveAt`, `SixGoalEndsBothMoveFree`, distinct robots, four between the ends |
| before a long step all four are loose | `SixGoalEndsBothMoveFree.longLoose` | PROVED.  The same, a clean round, a long step of a blind robot |
| the state goes on for a round | `SixGoalEndsBothMoveAt.next`, `SixGoalEndsBothMoveFree.next`, `.flat`, `.keep`, `.enter`, `SixGoalEndsBothMoveLate.next` | PROVED.  A clean round; `.next`, `.flat` of `Free`: all steps short; `.keep`: no sink over a robot of the circle; `.enter`: a step that is not short; `Late.next`: `SixGoalInsideMovesDead` |
| after a long step: the landings; nobody leaves the disc | `SixGoalEndsBothMoveAt.deadLand`, `.deadStays` | PROVED.  `SixGoalEndsBothMoveAt`, `SixGoalInsideMovesDead`, the ends rest, a loose robot, the bound for the depth |
| a move by sight; a robot of the circle is deep; a place that is not deep is inside | `SixGoalEndsBothMoveAt.sight`, `.deep`, `.shallow`, `.loose` | PROVED.  `SixGoalEndsBothMoveAt`; `.sight`: the ends rest, a loose robot, the robot sees an end and moves |
| the outermost robots: see their ends; rest or go to the circle; all columns are between theirs | `SixGoalEndsBothMoveFree.sees`, `.edge`, `.cols` | PROVED.  `SixGoalEndsBothMoveFree`; `.sees`: distinct robots; `.edge`: a clean round |
| a step is short or long; different columns stay different; lower than the ends means between them; weaker bounds; real numbers | `sixGoalEndsBothMove_step`, `_apart`, `_inner`, `SixGoalEndsBothMoveFlat.low`, `SixGoalEndsBothMoveLate.low`, `_areaReal`, `_overReal` | PROVED.  Hypotheses as in the statements |
| the shapes | `SixGoalEndsBothMoveAt`, `Free`, `Flat`, `Tied`, `Late`, `Low`, `Apart`, `State`, `Left`, `Cfg`, `Sched` | DEFINED |

## The proof

Each end goes out by at least `3 W`, so all four robots are in the middle of the new disc: at depth at most `5/4 W`, and at least `3 W` from the column of each end.  (If a robot landed blind in the round of the way out, the depth is at most `3/2 W`, but then each end sees two robots and goes out by `4 W`.)
A robot of the new circle is deeper than `δ + 17/9 W`.  So nobody leaves the disc as long as the loose robots and the landings are at most that deep.
* **While all steps are short.**  The outermost robots `i`, `j` are at their first places or on the circle, at most `16/9 W` apart.  Two level robots of which one is loose are at depth at most `δ`: one of them is `i` or `j`, and no loose robot is level with one of the circle.  So a blind robot, or one between two of its level, lands at depth at most `δ + 8/9 W`.
  A sink over a loose robot ends higher than it.  A sink over a robot of the circle in the same column goes down by less than a third of the way to `i` and to `j`, so by less than `8/27 W`, and then no column is shared any more; so there is only one.
* **After a long step.**  Before it all four are loose, and only one robot is blind.  So at most one column is shared after it, by the robot that made the step.  Nobody is blind any more (`SixGoalInsideMovesDead`), and nobody sinks between two others of its level.  One more sink over a robot of the circle is possible, by less than `64/81 W`:
  a third robot is within `4/3 W` of the shared column at first, and this distance grows at most twice by a factor `4/3` (or once by `5/3`) before the column is given up.

## What is not covered

* **A late way out of both ends with a shared outer column right after it**, next to either end.  Neither excluded nor shown to happen.
* **The residual of one end**, `SixGoalEndsSharedLeft` (`SixGoalEndsShared.lean`): the outermost column next to the only end that moved is shared.
* That late ways out leave single outer columns.  It is a hypothesis of `_goal` and `_three`.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.  Whether low landings can come for ever is open.
* Runs in which less than three of the four are in the disc again and again (for `_left` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_left`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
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

noncomputable section

open Classical

/-! ## The state while nobody has left the disc -/

section State

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W δ ρ M : ℝ} {a b i j k l u v w x y z : Fin n}

/-- **The state after a way out of both ends**, before anybody left the disc: `p0` is the configuration right after the way out, `W` the old distance of the ends, `δ` a bound for the depth of the robots in `p0`, `ρ` a bound for the distance to the columns of the ends.
A robot at depth at most `δ + 17/9 W` is strictly inside the disc. -/
structure SixGoalEndsBothMoveAt (W δ ρ : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  H : Pair (-1) p a b
  ea : p a = p0 a
  eb : p b = p0 b
  W0 : 0 < W
  d0 : 0 ≤ δ
  r0 : 0 < ρ
  wide : 3 * ρ ≤ p b 0 - p a 0
  top : (δ + 17 / 9 * W) ^ 2 < 2 * ρ ^ 2
  D : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v)
  irr : ∀ v, v ≠ a → v ≠ b → OnCirc (p a) (p b) (p v) → ¬ FiveSingleBlindRat (p a) (p b) (p v)
  side : ∀ v, v ≠ a → v ≠ b → ρ ≤ p v 0 - p a 0 ∧ ρ ≤ p b 0 - p v 0

/-- The robots strictly inside the disc are at depth at most `M`. -/
def SixGoalEndsBothMoveLow (M : ℝ) (p : Config n) (a b : Fin n) : Prop := ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ M

/-- The robots between the ends are in different columns. -/
def SixGoalEndsBothMoveApart (p : Config n) (a b : Fin n) : Prop := ∀ v w, (v ≠ a ∧ v ≠ b) → (w ≠ a ∧ w ≠ b) → v ≠ w → p v 0 ≠ p w 0

theorem sixGoalEndsBothMove_areaReal {D A B : ℝ} (r0 : 0 < ρ) (h3 : 3 * ρ ≤ D) (hD : A + B = D) (hA : ρ ≤ A) (hB : ρ ≤ B) : 2 * ρ ^ 2 ≤ A * B := by
  nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)]

/-- A robot of the circle is deep. -/
theorem SixGoalEndsBothMoveAt.deep (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (hv : v ≠ a ∧ v ≠ b) (hC : OnCirc (p a) (p b) (p v)) : δ + 17 / 9 * W < p a 1 - p v 1 := by
  obtain ⟨h1, h2⟩ := S.side v hv.1 hv.2
  have h := sixGoalEndsBothMove_areaReal S.r0 S.wide (by ring) h1 h2
  rw [sixGoalInside_circIff S.H.lev.symm] at hC
  have low := S.H.low v hv.1 hv.2
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  nlinarith [S.top]

/-- A place in the middle that is not deep is strictly inside. -/
theorem SixGoalEndsBothMoveAt.shallow (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) {X : P} (h1 : ρ ≤ X 0 - p a 0) (h2 : ρ ≤ p b 0 - X 0) (low : X 1 < p a 1) (h : p a 1 - X 1 ≤ δ + 17 / 9 * W) : InDisc (p a) (p b) X ∧ ¬ OnCirc (p a) (p b) X := by
  have h3 := sixGoalEndsBothMove_areaReal S.r0 S.wide (by ring) h1 h2
  rw [sixGoalInside_discIff S.H.lev.symm, sixGoalInside_circIff S.H.lev.symm]
  have h4 : (p a 1 - X 1) ^ 2 ≤ (δ + 17 / 9 * W) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have := S.top
  constructor
  · nlinarith
  · intro h; nlinarith

theorem SixGoalEndsBothMoveAt.loose (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (hv : v ≠ a ∧ v ≠ b) (hC : ¬ OnCirc (p a) (p b) (p v)) : SixGoalReturnsLoose p a b v := ⟨hv, S.D v hv.1 hv.2, hC⟩

/-- Who is lower than the ends is between them. -/
theorem sixGoalEndsBothMove_inner (H : Pair (-1) p a b) (h : p v 1 < p a 1) : v ≠ a ∧ v ≠ b := ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => by rw [h', H.lev] at h; exact lt_irrefl _ h⟩

/-- A place in the disc over two level places is between their columns, and at most half their distance lower. -/
theorem sixGoalEndsBothMove_overReal {K L X : P} (lev : K 1 = L 1) (KL : K 0 < L 0) (h : InDisc K L X) : K 0 ≤ X 0 ∧ X 0 ≤ L 0 ∧ 2 * (K 1 - X 1) ≤ L 0 - K 0 := by
  rw [sixGoalInside_discIff lev] at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra g; push Not at g; nlinarith [sq_nonneg (X 1 - K 1)]
  · by_contra g; push Not at g; nlinarith [sq_nonneg (X 1 - K 1)]
  · by_contra g; push Not at g; nlinarith [sq_nonneg (2 * X 0 - K 0 - L 0)]

/-- **A move of a robot that sees an end.** -/
theorem SixGoalEndsBothMoveAt.sight (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (so : SeesOpaque p x a ∨ SeesOpaque p x b) (hm : q x ≠ p x) :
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
theorem SixGoalEndsBothMoveAt.next (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (side : ∀ v, v ≠ a → v ≠ b → ρ ≤ q v 0 - p a 0 ∧ ρ ≤ p b 0 - q v 0) : SixGoalEndsBothMoveAt W δ ρ p0 q a b := by
  refine ⟨C.R.new, C.R.ee.trans S.ea, C.R.ef.trans S.eb, S.W0, S.d0, S.r0, by rw [C.R.ee, C.R.ef]; exact S.wide, S.top, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact side v v1 v2⟩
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

/-- A step is short, or it is a long step of a robot that sees neither end. -/
theorem sixGoalEndsBothMove_step (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (hv : v ≠ a ∧ v ≠ b) : SixGoalInsideNear p v (q v) ∨ (¬ SeesOpaque p v a ∧ ¬ SeesOpaque p v b ∧ ∃ k r h h', SixGoalInsideMovesLong (-1) p a b v k r h h' (q v)) := by
  refine or_iff_not_imp_left.2 fun nv => ?_
  have hm : q v ≠ p v := fun h => nv (Or.inl h)
  obtain ⟨w, hw⟩ := C.ins
  obtain ⟨na, nb⟩ := not_or.1 fun so => nv (C.R.quietNear hw hv.1 hv.2 so)
  obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C hv na nb hm
  exact ⟨na, nb, k, r, h, h', Q.long hv hm nv⟩

end State

/-! ## While no long step was made -/

section Free

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W δ ρ M : ℝ} {a b i j k l u v w x y z : Fin n}

/-- **The two outermost robots before a long step**: `i` alone leftmost, `j` alone rightmost, each at its first place or on the circle, and not far from each other. -/
structure SixGoalEndsBothMoveFree (W δ : ℝ) (p0 p : Config n) (a b i j : Fin n) : Prop where
  ii : i ≠ a ∧ i ≠ b
  ji : j ≠ a ∧ j ≠ b
  first : ∀ v, v ≠ a → v ≠ b → v ≠ i → p i 0 < p v 0
  last : ∀ v, v ≠ a → v ≠ b → v ≠ j → p v 0 < p j 0
  ij : i ≠ j
  di : p0 a 1 - p0 i 1 ≤ δ
  dj : p0 a 1 - p0 j 1 ≤ δ
  pi : p i = p0 i ∨ OnCirc (p a) (p b) (p i)
  pj : p j = p0 j ∨ OnCirc (p a) (p b) (p j)
  gap : p j 0 - p i 0 ≤ 16 / 9 * W
  gap1 : p i = p0 i ∨ p j = p0 j → p j 0 - p i 0 ≤ 4 / 3 * W
  gap2 : p i = p0 i → p j = p0 j → p j 0 - p i 0 ≤ W

/-- Both outermost robots see their end. -/
theorem SixGoalEndsBothMoveFree.sees (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (hp : Function.Injective p) : SeesOpaque p i a ∧ SeesOpaque p j b := by
  constructor
  · refine sixGoalEndsShared_sees hp S.H F.ii fun v v1 v2 => ?_
    by_cases h : v = i
    · rw [h]
    · linarith [F.first v v1 v2 h]
  · refine sixGoalEndsShared_sees hp (Pair.swap S.H) F.ji.symm fun v v1 v2 => ?_
    by_cases h : v = j
    · rw [h]
    · linarith [F.last v v2 v1 h]

/-- **Two level robots, one of them strictly inside, are at depth at most `δ`**, if a third one is not outermost. -/
theorem SixGoalEndsBothMoveFree.level (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (four : (fiveQuietInner a b).card = 4) (L : SixGoalEndsBothMoveLow M p a b) (hM : M ≤ δ + 17 / 9 * W)
    (hx : x ≠ a ∧ x ≠ b) (xi : x ≠ i) (xj : x ≠ j) (hk : k ≠ a ∧ k ≠ b) (hl : l ≠ a ∧ l ≠ b) (kx : k ≠ x) (lx : l ≠ x) (kl : k ≠ l) (lev : p k 1 = p l 1) (one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l) : p a 1 - p k 1 ≤ δ := by
  have key : ∀ {e g : Fin n}, (e ≠ a ∧ e ≠ b) → p0 a 1 - p0 e 1 ≤ δ → (p e = p0 e ∨ OnCirc (p a) (p b) (p e)) → p e 1 = p g 1 → (SixGoalReturnsLoose p a b e ∨ SixGoalReturnsLoose p a b g) → p a 1 - p e 1 ≤ δ := fun {e g} he de pe lv o => by
    rcases pe with h | h
    · rw [h, S.ea]; exact de
    · exfalso
      have := S.deep he h
      rcases o with o | o
      · exact o.2.2 h
      · have := L g o; linarith
  by_cases ki : k = i
  · subst ki; exact key hk F.di F.pi lev one
  by_cases kj : k = j
  · subst kj; exact key hk F.dj F.pj lev one
  by_cases li : l = i
  · subst li; rw [lev]; exact key hl F.di F.pi lev.symm one.symm
  by_cases lj : l = j
  · subst lj; rw [lev]; exact key hl F.dj F.pj lev.symm one.symm
  exact (sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 F.ii) (fiveQuiet_inner.2 F.ji) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) xi xj kx.symm lx.symm F.ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl).elim

/-- Columns between the outermost ones. -/
theorem SixGoalEndsBothMoveFree.cols (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (hv : v ≠ a ∧ v ≠ b) : p i 0 ≤ p v 0 ∧ p v 0 ≤ p j 0 := by
  constructor
  · by_cases h : v = i
    · rw [h]
    · exact (F.first v hv.1 hv.2 h).le
  · by_cases h : v = j
    · rw [h]
    · exact (F.last v hv.1 hv.2 h).le

/-- **A robot that sees neither end**: it is no outermost robot, it is not deep, and it lands between two robots and not deep. -/
theorem SixGoalEndsBothMoveFree.blind (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (four : (fiveQuietInner a b).card = 4) (L : SixGoalEndsBothMoveLow M p a b)
    (hM : M ≤ δ + 17 / 9 * W) (hx : x ≠ a ∧ x ≠ b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (hm : q x ≠ p x) :
    p a 1 - p x 1 ≤ δ + 8 / 9 * W ∧ p a 1 - q x 1 ≤ δ + 8 / 9 * W ∧ q x 1 < p a 1 ∧ ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 0 ≤ q x 0 ∧ q x 0 ≤ p l 0 := by
  have hp := R.inj
  have H := S.H
  obtain ⟨si, sj⟩ := F.sees S hp
  have xi : x ≠ i := fun h => na (h ▸ si)
  have xj : x ≠ j := fun h => nb (h ▸ sj)
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  obtain ⟨g, g', lg, lg', gx, gx', gg, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 na nb (S.D x hx.1 hx.2)
  -- one of two level robots is strictly inside
  have one : ∀ {k l : Fin n}, (k ≠ a ∧ k ≠ b) → (l ≠ a ∧ l ≠ b) → k ≠ x → l ≠ x → k ≠ l → SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l := fun {k l} hk hl kx lx kl => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) kx.symm lx.symm gx.symm gx'.symm kl (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨k, hk, l, hl, k0, l0, lev, up, dn, land⟩ := sixGoalEndsNever_blind (m := m) (col := col) (τ := τ) R.ch hp R.sg H four.le (fiveQuiet_inner.2 hx) na nb hm'
  have hk := fiveQuiet_inner.1 hk
  have hl := fiveQuiet_inner.1 hl
  have kd := F.level S four L hM hx xi xj hk hl (ne0 k0) (ne0 l0).symm (ne0 (k0.trans l0)) lev (one hk hl (ne0 k0) (ne0 l0).symm (ne0 (k0.trans l0)))
  have kl := H.low k hk.1 hk.2
  obtain ⟨k', r', h, h', Q⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) R.ch hp H four.le R.sg (S.D x hx.1 hx.2) hx.1 hx.2 na nb hm' (dn.trans kl)
  have c1 := Q.T.ck
  have c2 := Q.T.cr
  have kr : p k' 0 < p r' 0 := by linarith
  have kd' := F.level S four L hM hx xi xj Q.ki Q.ri Q.T.nk Q.T.nr (ne0 kr) Q.T.lev (one Q.ki Q.ri Q.T.nk Q.T.nr (ne0 kr))
  obtain ⟨-, -, xd⟩ := sixGoalEndsBothMove_overReal Q.T.lev kr Q.disc
  have a1 := F.cols Q.ki
  have a2 := F.cols Q.ri
  have a3 := F.cols hk
  have a4 := F.cols hl
  have gap := F.gap
  rw [← R.at' x] at dn land
  refine ⟨by linarith, ?_, dn.trans kl, k, l, hk, hl, ?_⟩
  · rcases land with D | ⟨⟨v, hv, v0, v1⟩, K⟩
    · obtain ⟨-, -, d⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      linarith
    -- a robot below `x` in its column: then `i`, `j` hide the ends, and they are at their first places
    have hv := fiveQuiet_inner.1 hv
    have vx : v ≠ x := fun h => by rw [h] at v1; exact lt_irrefl _ v1
    have ix := F.first x hx.1 hx.2 xi
    have xj' := F.last x hx.1 hx.2 xj
    have vi : v ≠ i := fun h => by rw [h] at v0; linarith
    have vj : v ≠ j := fun h => by rw [h] at v0; linarith
    have who : ∀ {g : Fin n}, SixGoalReturnsLoose p a b g → g ≠ x → p g 0 ≠ p x 0 → g = i ∨ g = j := fun {g} lg gx g0 => by
      by_contra no
      obtain ⟨n1, n2⟩ := not_or.1 no
      exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 F.ii) (fiveQuiet_inner.2 F.ji) (fiveQuiet_inner.2 lg.1) vx.symm xi xj gx.symm vi vj (fun h => g0 (by rw [← h, v0])) F.ij (Ne.symm n1) (Ne.symm n2)
    obtain ⟨x1, x2⟩ := H.strict hx.1 hx.2
    have g0 : p g 0 < p x 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B; nlinarith
    have g0' : p x 0 < p g' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B'; nlinarith
    have gi : g = i := (who lg gx (ne_of_lt g0)).resolve_right fun h => by rw [h] at g0; linarith
    have gj : g' = j := (who lg' gx' (ne_of_gt g0')).resolve_left fun h => by rw [h] at g0'; linarith
    have gap2 := F.gap2 (F.pi.resolve_right (gi ▸ lg.2.2)) (F.pj.resolve_right (gj ▸ lg'.2.2))
    have dp := K.deep i (ne_of_lt ix)
    rw [abs_of_neg (by linarith)] at dp
    have := S.W0
    linarith
  · rcases land with D | ⟨-, K⟩
    · obtain ⟨d1, d2, -⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      exact ⟨d1, d2⟩
    · have w1 := K.wide k (ne_of_lt k0)
      have w2 := K.wide l (ne_of_gt l0)
      rw [abs_of_neg (show p k 0 - p x 0 < 0 by linarith)] at w1
      rw [abs_of_pos (show 0 < p l 0 - p x 0 by linarith)] at w2
      have := le_abs_self (q x 0 - p x 0)
      have := neg_le_abs (q x 0 - p x 0)
      constructor <;> linarith

/-- **The landings of one round** before a long step was made: on the circle; or not deep; or higher than a robot strictly inside; or a sink over a robot `v` of the circle in the same column. -/
theorem SixGoalEndsBothMoveFree.land (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4)
    (L : SixGoalEndsBothMoveLow M p a b) (hM : M ≤ δ + 17 / 9 * W) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ (OnCirc (p a) (p b) (q x) ∨ p a 1 - q x 1 ≤ δ + 8 / 9 * W ∨ (∃ v, SixGoalReturnsLoose p a b v ∧ p a 1 - q x 1 ≤ p a 1 - p v 1) ∨
      ∃ v, (v ≠ a ∧ v ≠ b) ∧ v ≠ x ∧ OnCirc (p a) (p b) (p v) ∧ p v 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ p a 1 - q x 1 ≤ p a 1 - p x 1 + 8 / 27 * W) := by
  have W0 := S.W0
  by_cases so : SeesOpaque p x a ∨ SeesOpaque p x b
  swap
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨h1, h2, h3, k, l, hk, hl, h4, h5⟩ := F.blind S R four L hM hx na nb hm
    exact ⟨fun hC => by linarith [S.deep hx hC], ⟨by linarith [(S.side k hk.1 hk.2).1], by linarith [(S.side l hl.1 hl.2).2]⟩, h3, Or.inr (Or.inl h2)⟩
  obtain ⟨nc, Mv, sd, h⟩ := S.sight R ins hx so hm
  refine ⟨nc, sd, Mv.low, ?_⟩
  rcases h with ⟨h, -⟩ | ⟨re, dr⟩
  · exact Or.inl h
  have lx := S.loose hx nc
  have xlow := S.H.low x hx.1 hx.2
  -- a robot that is not outermost sinks by less than a sixth of the distance of the outermost ones
  have small : x ≠ i → x ≠ j → p x 1 - q x 1 ≤ 8 / 27 * W := fun xi xj => by
    have h1 := F.first x hx.1 hx.2 xi
    have h2 := F.last x hx.1 hx.2 xj
    have d1 := dr i (ne_of_lt h1)
    have d2 := dr j (ne_of_gt h2)
    rw [abs_of_neg (by linarith)] at d1
    rw [abs_of_pos (by linarith)] at d2
    linarith [F.gap]
  rcases re with ⟨v, vx, sv, v0, v1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  · have hv := sixGoalEndsBothMove_inner S.H (v1.trans xlow)
    rcases Mv.kind with ⟨-, -, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h nc
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    by_cases vc : OnCirc (p a) (p b) (p v)
    · refine Or.inr (Or.inr (Or.inr ⟨v, hv, vx, vc, v0, Mv.ne, ?_⟩))
      have := small (fun h => by have := F.first v hv.1 hv.2 (h ▸ vx); rw [← h, v0] at this; exact lt_irrefl _ this) (fun h => by have := F.last v hv.1 hv.2 (h ▸ vx); rw [← h, v0] at this; exact lt_irrefl _ this)
      linarith
    · exact Or.inr (Or.inr (Or.inl ⟨v, S.loose hv vc, by linarith [h v vx sv v0 v1]⟩))
  · have hk := sixGoalEndsBothMove_inner (v := k) S.H (by rw [k1]; exact xlow)
    have hl := sixGoalEndsBothMove_inner (v := l) S.H (by rw [l1]; exact xlow)
    have xi : x ≠ i := fun h => by rw [h] at k0; linarith [(F.cols hk).1]
    have xj : x ≠ j := fun h => by rw [h] at l0; linarith [(F.cols hl).2]
    have kc : ¬ OnCirc (p a) (p b) (p k) := fun h => by have := S.deep hk h; have := L x lx; linarith
    have := F.level S four L hM hx xi xj hk hl (fun h => by rw [h] at k0; exact lt_irrefl _ k0) (fun h => by rw [h] at l0; exact lt_irrefl _ l0) (fun h => by rw [h] at k0; linarith) (k1.trans l1.symm) (Or.inl (S.loose hk kc))
    have := small xi xj
    exact Or.inr (Or.inl (by linarith))

/-- A robot of the circle rests. -/
theorem SixGoalEndsBothMoveFree.rests (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4)
    (L : SixGoalEndsBothMoveLow M p a b) (hM : M ≤ δ + 17 / 9 * W) (hx : x ≠ a ∧ x ≠ b) (hC : OnCirc (p a) (p b) (p x)) : q x = p x := by
  by_contra hm
  exact (F.land S R ins four L hM hx hm).1 hC

/-- **The bound for the robots strictly inside** before a long step: the first one, or a larger one after a sink over a robot of the circle; then all columns are different. -/
def SixGoalEndsBothMoveFlat (W δ : ℝ) (p : Config n) (a b : Fin n) : Prop :=
  SixGoalEndsBothMoveLow (δ + 8 / 9 * W) p a b ∨ (SixGoalEndsBothMoveLow (δ + 32 / 27 * W) p a b ∧ SixGoalEndsBothMoveApart p a b ∧ ∃ v, (v ≠ a ∧ v ≠ b) ∧ OnCirc (p a) (p b) (p v))

theorem SixGoalEndsBothMoveFlat.low (h : SixGoalEndsBothMoveFlat W δ p a b) (W0 : 0 < W) : SixGoalEndsBothMoveLow (δ + 32 / 27 * W) p a b := h.elim (fun h v hv => by linarith [h v hv]) fun h => h.1

/-- **Nobody leaves the disc in this round**, and all landings are in the middle. -/
theorem SixGoalEndsBothMoveFree.stays (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4)
    (L : SixGoalEndsBothMoveFlat W δ p a b) (hx : x ≠ a ∧ x ≠ b) : InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) := by
  have W0 := S.W0
  have low := L.low W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨S.D x hx.1 hx.2, S.side x hx.1 hx.2⟩
  obtain ⟨nc, sd, dn, h⟩ := F.land S R ins four low (by linarith) hx hm
  refine ⟨?_, sd⟩
  rcases h with h | h | ⟨v, lv, h⟩ | ⟨v, -, -, -, -, -, h⟩
  · exact le_of_eq h
  · exact (S.shallow sd.1 sd.2 dn (by linarith)).1
  · exact (S.shallow sd.1 sd.2 dn (by linarith [low v lv])).1
  · exact (S.shallow sd.1 sd.2 dn (by linarith [low x (S.loose hx nc)])).1

/-- The robots strictly inside after the round, if none sank over a robot of the circle. -/
theorem SixGoalEndsBothMoveFree.keep (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (L : SixGoalEndsBothMoveLow M p a b) (hM : M ≤ δ + 17 / 9 * W) (h8 : δ + 8 / 9 * W ≤ M)
    (no : ∀ v x, (v ≠ a ∧ v ≠ b) → (x ≠ a ∧ x ≠ b) → v ≠ x → OnCirc (p a) (p b) (p v) → p v 0 = p x 0 → q x 0 ≠ p x 0 → False) : SixGoalEndsBothMoveLow M q a b := fun x lx => by
  obtain ⟨hx, nc⟩ := C.looseQ lx
  rw [C.R.ee]
  by_cases hm : q x = p x
  · rw [hm] at nc ⊢; exact L x (S.loose hx nc)
  obtain ⟨-, -, -, h⟩ := F.land S C.R C.ins C.four L hM hx hm
  rcases h with h | h | ⟨v, lv, h⟩ | ⟨v, hv, vx, vc, v0, ne, -⟩
  · exact absurd h nc
  · linarith
  · linarith [L v lv]
  · exact (no v x hv hx vx vc v0 ne).elim

/-- Different columns stay different while the steps are short. -/
theorem sixGoalEndsBothMove_apart (hv : SixGoalInsideNear p v (q v)) (hw : SixGoalInsideNear p w (q w)) (h : p v 0 ≠ p w 0) : q v 0 ≠ q w 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have := sixGoalInside_order (Or.inl rfl) hv hw (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    intro e; rw [e] at this; exact lt_irrefl _ this
  · have := sixGoalInside_order (Or.inl rfl) hw hv (by linarith : (1 : ℝ) * p w 0 < 1 * p v 0)
    intro e; rw [e] at this; exact lt_irrefl _ this

/-- An outermost robot rests, or it goes from its first place to the circle by a short step. -/
theorem SixGoalEndsBothMoveFree.edge (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) :
    (q i = p i ∨ (p i = p0 i ∧ q i ≠ p i ∧ OnCirc (p a) (p b) (q i) ∧ 3 * |q i 0 - p i 0| < p j 0 - p i 0)) ∧ (q j = p j ∨ (p j = p0 j ∧ q j ≠ p j ∧ OnCirc (p a) (p b) (q j) ∧ 3 * |q j 0 - p j 0| < p j 0 - p i 0)) := by
  have ij := F.first j F.ji.1 F.ji.2 F.ij.symm
  constructor
  · refine or_iff_not_imp_left.2 fun hm => ?_
    obtain ⟨h1, h2, -, h4⟩ := (sixGoalEndsLate_edgeE C F.ii fun v v1 v2 v3 => by linarith [F.first v v1 v2 v3]).2.resolve_left hm
    have := h4 j (ne_of_gt ij)
    rw [abs_of_pos (show 0 < p j 0 - p i 0 by linarith)] at this
    exact ⟨F.pi.resolve_right h1, hm, h2, by linarith⟩
  · refine or_iff_not_imp_left.2 fun hm => ?_
    obtain ⟨h1, h2, -, h4⟩ := (sixGoalEndsLate_edge C F.ji fun v v1 v2 v3 => by linarith [F.last v v1 v2 v3]).2.resolve_left hm
    have := h4 i (ne_of_lt ij)
    rw [abs_of_neg (show p i 0 - p j 0 < 0 by linarith)] at this
    exact ⟨F.pj.resolve_right h1, hm, h2, by linarith⟩

/-- **One round with short steps.** -/
theorem SixGoalEndsBothMoveFree.next (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (W0 : 0 < W) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (N : ∀ v, v ≠ a → v ≠ b → SixGoalInsideNear p v (q v)) : SixGoalEndsBothMoveFree W δ p0 q a b i j := by
  have ord : ∀ {v w : Fin n}, (v ≠ a ∧ v ≠ b) → (w ≠ a ∧ w ≠ b) → p v 0 < p w 0 → q v 0 < q w 0 := fun {v w} hv hw h => by
    have := sixGoalInside_order (Or.inl rfl) (N v hv.1 hv.2) (N w hw.1 hw.2) (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    linarith
  obtain ⟨ei, ej⟩ := F.edge C
  have gap := F.gap
  refine ⟨F.ii, F.ji, fun v v1 v2 v3 => ord F.ii ⟨v1, v2⟩ (F.first v v1 v2 v3), fun v v1 v2 v3 => ord ⟨v1, v2⟩ F.ji (F.last v v1 v2 v3), F.ij, F.di, F.dj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.R.ee, C.R.ef]
    rcases ei with h | h
    · rw [h]; exact F.pi
    · exact Or.inr h.2.2.1
  · rw [C.R.ee, C.R.ef]
    rcases ej with h | h
    · rw [h]; exact F.pj
    · exact Or.inr h.2.2.1
  all_goals
    have i1 := le_abs_self (q i 0 - p i 0)
    have i2 := neg_le_abs (q i 0 - p i 0)
    have j1 := le_abs_self (q j 0 - p j 0)
    have j2 := neg_le_abs (q j 0 - p j 0)
  · rcases ei with h | ⟨h1, h2, -, h3⟩ <;> rcases ej with g | ⟨g1, g2, -, g3⟩
    · rw [h, g]; exact gap
    · rw [h]; have := F.gap1 (Or.inr g1); linarith
    · rw [g]; have := F.gap1 (Or.inl h1); linarith
    · have := F.gap2 h1 g1; linarith
  · intro o
    rcases ei with h | ⟨h1, h2, -, h3⟩ <;> rcases ej with g | ⟨g1, g2, -, g3⟩
    · rw [h, g] at o ⊢; exact F.gap1 o
    · rw [h] at o ⊢
      have := F.gap2 (o.resolve_right fun e => g2 (e.trans g1.symm)) g1
      linarith
    · rw [g] at o ⊢
      have := F.gap2 h1 (o.resolve_left fun e => h2 (e.trans h1.symm))
      linarith
    · exact (o.elim (fun e => h2 (e.trans h1.symm)) fun e => g2 (e.trans g1.symm)).elim
  · intro e e'
    have h := ei.resolve_right fun h => h.2.1 (e.trans h.1.symm)
    have g := ej.resolve_right fun h => h.2.1 (e'.trans h.1.symm)
    rw [h, g]; exact F.gap2 (h ▸ e) (g ▸ e')

/-- The bound after a round with short steps. -/
theorem SixGoalEndsBothMoveFree.flat (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (N : ∀ v, v ≠ a → v ≠ b → SixGoalInsideNear p v (q v)) (L : SixGoalEndsBothMoveFlat W δ p a b) :
    SixGoalEndsBothMoveFlat W δ q a b := by
  have W0 := S.W0
  have rest := fun {v} (hv : v ≠ a ∧ v ≠ b) => F.rests S C.R C.ins C.four (L.low W0) (by linarith) hv
  rcases L with L | ⟨L, A, v, hv, vc⟩
  · by_cases ex : ∃ v x, (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) ∧ v ≠ x ∧ OnCirc (p a) (p b) (p v) ∧ p v 0 = p x 0 ∧ q x 0 ≠ p x 0
    · obtain ⟨v, x, hv, hx, vx, vc, v0, ne⟩ := ex
      have rv := rest hv vc
      -- `v`, `x` are the two robots that are not outermost
      have sg : ∀ {w w' : Fin n}, (w ≠ a ∧ w ≠ b) → (w' ≠ a ∧ w' ≠ b) → w ≠ w' → p w 0 = p w' 0 → w ≠ i ∧ w ≠ j := fun {w w'} hw hw' ww e =>
        ⟨fun h => by have := F.first w' hw'.1 hw'.2 (h ▸ ww.symm); rw [← h, e] at this; exact lt_irrefl _ this, fun h => by have := F.last w' hw'.1 hw'.2 (h ▸ ww.symm); rw [← h, e] at this; exact lt_irrefl _ this⟩
      have v1 := sg hv hx vx v0
      have x1 := sg hx hv vx.symm v0.symm
      have two : ∀ {w : Fin n}, (w ≠ a ∧ w ≠ b) → w ≠ i → w ≠ j → w = v ∨ w = x := fun {w} hw wi wj => by
        by_contra no
        obtain ⟨n1, n2⟩ := not_or.1 no
        exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 hw) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 F.ii) (fiveQuiet_inner.2 F.ji) n1 n2 wi wj vx v1.1 v1.2 x1.1 x1.2 F.ij
      refine Or.inr ⟨fun y ly => ?_, fun w w' hw hw' ww => ?_, v, hv, by rw [C.R.ee, C.R.ef, rv]; exact vc⟩
      · obtain ⟨hy, nc⟩ := C.looseQ ly
        rw [C.R.ee]
        by_cases hm : q y = p y
        · rw [hm] at nc ⊢; linarith [L y (S.loose hy nc)]
        obtain ⟨nc', -, -, h⟩ := F.land S C.R C.ins C.four L (by linarith) hy hm
        rcases h with h | h | ⟨w, lw, h⟩ | ⟨w, -, -, -, -, -, h⟩
        · exact absurd h nc
        · linarith
        · linarith [L w lw]
        · linarith [L y (S.loose hy nc')]
      · by_cases e : p w 0 = p w' 0
        · obtain ⟨w1, w2⟩ := sg hw hw' ww e
          obtain ⟨w3, w4⟩ := sg hw' hw ww.symm e.symm
          rcases two hw w1 w2 with rfl | rfl <;> rcases two hw' w3 w4 with rfl | rfl
          · exact absurd rfl ww
          · rw [rv, v0]; exact ne.symm
          · rw [rv, v0]; exact ne
          · exact absurd rfl ww
        · exact sixGoalEndsBothMove_apart (N w hw.1 hw.2) (N w' hw'.1 hw'.2) e
    · exact Or.inl (F.keep S C L (by linarith) le_rfl fun v x hv hx vx vc v0 ne => ex ⟨v, x, hv, hx, vx, vc, v0, ne⟩)
  · refine Or.inr ⟨F.keep S C L (by linarith) (by linarith) fun v x hv hx vx _ v0 _ => A v x hv hx vx v0, fun w w' hw hw' ww => sixGoalEndsBothMove_apart (N w hw.1 hw.2) (N w' hw'.1 hw'.2) (A w w' hw hw' ww), v, hv, ?_⟩
    rw [C.R.ee, C.R.ef, rest hv vc]; exact vc

/-- **At most one robot sees neither end.** -/
theorem SixGoalEndsBothMoveFree.oneBlind (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (hp : Function.Injective p) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hz : z ≠ a ∧ z ≠ b)
    (xa : ¬ SeesOpaque p x a) (xb : ¬ SeesOpaque p x b) (za : ¬ SeesOpaque p z a) (zb : ¬ SeesOpaque p z b) : x = z := by
  by_contra xz
  have H := S.H
  obtain ⟨si, sj⟩ := F.sees S hp
  have lev := H.lev
  have who : ∀ {y y' g : Fin n}, (y ≠ a ∧ y ≠ b) → (y' ≠ a ∧ y' ≠ b) → y ≠ y' → y ≠ i → y ≠ j → y' ≠ i → y' ≠ j → (g ≠ a ∧ g ≠ b) → g ≠ y → g = i ∨ g = j ∨ g = y' := fun {y y' g} hy hy' yy n1 n2 n3 n4 hg gy => by
    by_contra no
    push Not at no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hy) (fiveQuiet_inner.2 hy') (fiveQuiet_inner.2 F.ii) (fiveQuiet_inner.2 F.ji) (fiveQuiet_inner.2 hg) yy n1 n2 gy.symm n3 n4 no.2.2.symm F.ij no.1.symm no.2.1.symm
  have x1 : x ≠ i := fun h => xa (h ▸ si)
  have x2 : x ≠ j := fun h => xb (h ▸ sj)
  have z1 : z ≠ i := fun h => za (h ▸ si)
  have z2 : z ≠ j := fun h => zb (h ▸ sj)
  obtain ⟨g, g', lg, lg', gx, gx', -, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 xa xb (S.D x hx.1 hx.2)
  obtain ⟨h, h', lh, lh', hz', hz'', -, -, -, A, A'⟩ := sixGoalReturns_blind hp H hz.1 hz.2 za zb (S.D z hz.1 hz.2)
  obtain ⟨xa0, xb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hx)
  obtain ⟨za0, zb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hz)
  have xj' := F.last x hx.1 hx.2 x2
  have zj' := F.last z hz.1 hz.2 z2
  have xi' := F.first x hx.1 hx.2 x1
  have zi' := F.first z hz.1 hz.2 z1
  have gw := who hx hz xz x1 x2 z1 z2 lg.1 gx
  have gw' := who hx hz xz x1 x2 z1 z2 lg'.1 gx'
  have hw := who hz hx (Ne.symm xz) z1 z2 x1 x2 lh.1 hz'
  have hw' := who hz hx (Ne.symm xz) z1 z2 x1 x2 lh'.1 hz''
  have T1 := sixGoalInsideMoves_turnB B
  have T2 := sixGoalInsideMoves_turnB B'
  have T3 := sixGoalInsideMoves_turnB A
  have T4 := sixGoalInsideMoves_turnB A'
  have c1 : p g 0 < p x 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B; nlinarith
  have c2 : p x 0 < p g' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B'; nlinarith
  have c3 : p h 0 < p z 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A; nlinarith
  have c4 : p z 0 < p h' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A'; nlinarith
  have ia := (fiveQuiet_strict H (fiveQuiet_inner.2 F.ii)).1
  have jb := (fiveQuiet_strict H (fiveQuiet_inner.2 F.ji)).2
  have xl := H.low x hx.1 hx.2
  have zl := H.low z hz.1 hz.2
  -- both are on the line through `a`, and on the line through `b`
  have la : (p x 0 - p a 0) * (p z 1 - p a 1) = (p x 1 - p a 1) * (p z 0 - p a 0) := by
    unfold turn at T1 T3
    rcases gw with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · have : (p h 0 - p a 0) * ((p x 0 - p a 0) * (p z 1 - p a 1) - (p x 1 - p a 1) * (p z 0 - p a 0)) = 0 := by linear_combination (p x 0 - p a 0) * T3 - (p z 0 - p a 0) * T1
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · linarith
      · linear_combination T3
    · linarith
    · linear_combination -T1
  have lb : (p x 0 - p b 0) * (p z 1 - p a 1) = (p x 1 - p a 1) * (p z 0 - p b 0) := by
    unfold turn at T2 T4
    rw [lev] at T2 T4
    rcases gw' with rfl | rfl | rfl
    · linarith
    · rcases hw' with rfl | rfl | rfl
      · linarith
      · have : (p h' 0 - p b 0) * ((p x 0 - p b 0) * (p z 1 - p a 1) - (p x 1 - p a 1) * (p z 0 - p b 0)) = 0 := by linear_combination (p x 0 - p b 0) * T4 - (p z 0 - p b 0) * T2
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · linear_combination T4
    · linear_combination -T2
  have e1 : p x 1 = p z 1 := by
    have : (p b 0 - p a 0) * (p z 1 - p x 1) = 0 := by linear_combination la - lb
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine xz (hp (P_ext ?_ e1))
  rw [e1] at la
  have : (p z 1 - p a 1) * (p x 0 - p z 0) = 0 := by linear_combination la
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- **Before a long step all four robots are strictly inside.** -/
theorem SixGoalEndsBothMoveFree.longLoose (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (L : SixGoalEndsBothMoveLow M p a b) (hM : M ≤ δ + 17 / 9 * W) (hx : x ≠ a ∧ x ≠ b)
    (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) {k r h h' : Fin n} (Q : SixGoalInsideMovesLong (-1) p a b x k r h h' (q x)) (hv : v ≠ a ∧ v ≠ b) : ¬ OnCirc (p a) (p b) (p v) := fun vc => by
  have hp := C.R.inj
  have H := S.H
  have W0 := S.W0
  obtain ⟨si, sj⟩ := F.sees S hp
  have c1 := Q.ck
  have c2 := Q.cr
  have kr : p k 0 < p r 0 := by linarith
  have kr' : k ≠ r := fun h => by rw [h] at kr; exact lt_irrefl _ kr
  have vd := S.deep hv vc
  have one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b r := by
    obtain ⟨g, g', lg, lg', gx, gx', gg, -⟩ := sixGoalReturns_blind hp H hx.1 hx.2 na nb (S.D x hx.1 hx.2)
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) Q.kx.symm Q.rx.symm gx.symm gx'.symm kr' (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have kd := F.level S C.four L hM hx (fun h => na (h ▸ si)) (fun h => nb (h ▸ sj)) Q.ki Q.ri Q.kx Q.rx kr' Q.lev one
  have gap := F.gap
  have a1 := F.cols Q.ki
  have a2 := F.cols Q.ri
  have dep : ∀ {w : Fin n}, OnCirc (p k) (p r) (p w) → p a 1 - p w 1 ≤ δ + 8 / 9 * W := fun h => by
    have := (sixGoalEndsBothMove_overReal Q.lev kr (le_of_eq h)).2.2
    linarith
  have xd := dep Q.cx
  have vx : v ≠ x := fun h => by rw [h] at vd; linarith
  by_cases sv : SeesOpaque p x v
  · have := dep (Q.seen v vx sv); linarith
  obtain ⟨u, u1, u2, ⟨t, t0, t1, -, e1⟩, -⟩ := StageInside.nearest hp sv
  have ux : p u 1 < p x 1 := by nlinarith
  have hu := sixGoalEndsBothMove_inner H (ux.trans (H.low x hx.1 hx.2))
  have up := Q.up
  have rl := Q.lev
  exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hu) Q.kx.symm Q.rx.symm vx.symm u1.symm kr' (fun h => by rw [h] at up; linarith) (fun h => by rw [h] at up; linarith)
    (fun h => by rw [rl, h] at up; linarith) (fun h => by rw [rl, h] at up; linarith) u2.symm

end Free

/-! ## After a long step -/

section Dead

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W δ ρ M : ℝ} {a b i j k l u v w x y z : Fin n}

/-- **One shared column after a long step**: `x`, `w` are the only two robots in one column, and `u` is another robot not far from it; each of `u` and the pair moves at most once to the circle while the column is shared. -/
structure SixGoalEndsBothMoveTied (W : ℝ) (p : Config n) (a b x w u : Fin n) : Prop where
  hx : x ≠ a ∧ x ≠ b
  hw : w ≠ a ∧ w ≠ b
  hu : u ≠ a ∧ u ≠ b
  xw : x ≠ w
  ux : u ≠ x
  uw : u ≠ w
  col : p x 0 = p w 0
  only : ∀ v v', (v ≠ a ∧ v ≠ b) → (v' ≠ a ∧ v' ≠ b) → v ≠ v' → p v 0 = p v' 0 → (v = x ∧ v' = w) ∨ (v = w ∧ v' = x)
  far : |p u 0 - p x 0| ≤ 64 / 27 * W
  farU : ¬ OnCirc (p a) (p b) (p u) → |p u 0 - p x 0| ≤ 16 / 9 * W
  farX : ¬ OnCirc (p a) (p b) (p x) → ¬ OnCirc (p a) (p b) (p w) → |p u 0 - p x 0| ≤ 16 / 9 * W
  farA : ¬ OnCirc (p a) (p b) (p u) → ¬ OnCirc (p a) (p b) (p x) → ¬ OnCirc (p a) (p b) (p w) → |p u 0 - p x 0| ≤ 4 / 3 * W

/-- The bound for the robots strictly inside after a long step: the first one with one shared column, or the last one with no shared column. -/
def SixGoalEndsBothMoveLate (W δ : ℝ) (p : Config n) (a b : Fin n) : Prop :=
  (SixGoalEndsBothMoveLow (δ + 8 / 9 * W) p a b ∧ ∃ x w u, SixGoalEndsBothMoveTied W p a b x w u) ∨ (SixGoalEndsBothMoveLow (δ + 17 / 9 * W) p a b ∧ SixGoalEndsBothMoveApart p a b)

theorem SixGoalEndsBothMoveLate.low (h : SixGoalEndsBothMoveLate W δ p a b) (W0 : 0 < W) : SixGoalEndsBothMoveLow (δ + 17 / 9 * W) p a b := h.elim (fun h v hv => by linarith [h.1 v hv]) fun h => h.1

/-- **The landings of one round after a long step**: on the circle, or a sink over a robot of the same column. -/
theorem SixGoalEndsBothMoveAt.deadLand (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (dead : SixGoalInsideMovesDead p a b) (L : SixGoalEndsBothMoveLow (δ + 17 / 9 * W) p a b) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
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

/-- **Nobody leaves the disc in a round after a long step**, and all landings are in the middle. -/
theorem SixGoalEndsBothMoveAt.deadStays (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (dead : SixGoalInsideMovesDead p a b) (L : SixGoalEndsBothMoveLate W δ p a b) (hx : x ≠ a ∧ x ≠ b) :
    (InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0)) ∧ (¬ OnCirc (p a) (p b) (q x) → p a 1 - q x 1 ≤ δ + 17 / 9 * W) := by
  have W0 := S.W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨⟨S.D x hx.1 hx.2, S.side x hx.1 hx.2⟩, fun h => L.low W0 x (S.loose hx h)⟩
  obtain ⟨nc, Mv, sd, h⟩ := S.deadLand R ins dead (L.low W0) hx hm
  rcases h with h | ⟨v, hv, vx, v0, v1, v2, dr⟩
  · exact ⟨⟨le_of_eq h, sd⟩, fun g => absurd h g⟩
  have key : p a 1 - q x 1 ≤ δ + 17 / 9 * W := by
    rcases L with ⟨L, x', w, u, T⟩ | ⟨-, A⟩
    · have dx := L x (S.loose hx nc)
      have cx : p x 0 = p x' 0 ∧ x ≠ u := by
        rcases T.only x v hx hv vx.symm v0.symm with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨by rw [h], fun e => T.ux (e.symm.trans h)⟩
        · exact ⟨by rw [h, T.col], fun e => T.uw (e.symm.trans h)⟩
      have ne : p u 0 ≠ p x 0 := fun e => by
        rcases T.only u x T.hu hx cx.2.symm e with h | h
        · exact T.ux h.1
        · exact T.uw h.1
      have := dr u ne
      rw [cx.1] at this
      linarith [T.far]
    · exact absurd v0 (A v x hv hx vx)
  exact ⟨⟨(S.shallow sd.1 sd.2 Mv.low key).1, sd⟩, fun _ => key⟩

/-- **One round after a long step.** -/
theorem SixGoalEndsBothMoveLate.next (L : SixGoalEndsBothMoveLate W δ p a b) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (dead : SixGoalInsideMovesDead p a b) : SixGoalEndsBothMoveLate W δ q a b := by
  have W0 := S.W0
  have LL := L.low W0
  have N := fun {v} (hv : v ≠ a ∧ v ≠ b) => C.near dead.1 hv
  have top : SixGoalEndsBothMoveLow (δ + 17 / 9 * W) q a b := fun x lx => by
    obtain ⟨hx, nc⟩ := C.looseQ lx
    rw [C.R.ee]; exact (S.deadStays C.R C.ins dead L hx).2 nc
  rcases L with ⟨L, x, w, u, T⟩ | ⟨-, A⟩
  swap
  · exact Or.inr ⟨top, fun v v' hv hv' vv => sixGoalEndsBothMove_apart (N hv) (N hv') (A v v' hv hv' vv)⟩
  have back : ∀ v v', (v ≠ a ∧ v ≠ b) → (v' ≠ a ∧ v' ≠ b) → v ≠ v' → q v 0 = q v' 0 → (v = x ∧ v' = w) ∨ (v = w ∧ v' = x) := fun v v' hv hv' vv e =>
    T.only v v' hv hv' vv (by by_contra h; exact sixGoalEndsBothMove_apart (N hv) (N hv') h e)
  by_cases t : q x 0 = q w 0
  swap
  · refine Or.inr ⟨top, fun v v' hv hv' vv e => ?_⟩
    rcases back v v' hv hv' vv e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t e
    · exact t e.symm
  -- the column is still shared: both robots of the pair move, or none
  have land := fun {v} (hv : v ≠ a ∧ v ≠ b) => S.deadLand C.R C.ins dead LL hv
  have both : q x ≠ p x ↔ q w ≠ p w := by
    constructor
    · intro h h'
      have := (land T.hx h).2.1.ne
      rw [t, h', ← T.col] at this; exact this rfl
    · intro h h'
      have := (land T.hw h).2.1.ne
      rw [← t, h', T.col] at this; exact this rfl
  -- only the pair can sink
  have who : ∀ {v v' : Fin n}, (v ≠ a ∧ v ≠ b) → (v' ≠ a ∧ v' ≠ b) → v' ≠ v → p v' 0 = p v 0 → (v = x ∧ v' = w) ∨ (v = w ∧ v' = x) := fun {v v'} hv hv' vv e => T.only v v' hv hv' vv.symm e.symm
  have low : SixGoalEndsBothMoveLow (δ + 8 / 9 * W) q a b := fun v lv => by
    obtain ⟨hv, nc⟩ := C.looseQ lv
    rw [C.R.ee]
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢; exact L v (S.loose hv nc)
    obtain ⟨-, -, -, h⟩ := land hv hm
    obtain ⟨v', hv', vv, v0, -, v2, -⟩ := h.resolve_left nc
    have mv : q v' ≠ p v' := by
      rcases who hv hv' vv v0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact both.1 hm
      · exact both.2 hm
    linarith [L v' (S.loose hv' (land hv' mv).1)]
  have toC : q x ≠ p x → OnCirc (p a) (p b) (q x) ∨ OnCirc (p a) (p b) (q w) := fun h => by
    rcases (land T.hx h).2.2.2 with g | ⟨v, hv, vx, v0, v1, -⟩
    · exact Or.inl g
    rcases (land T.hw (both.1 h)).2.2.2 with g | ⟨v', hv', vw, v0', v1', -⟩
    · exact Or.inr g
    have e1 : v = w := by
      rcases who T.hx hv vx v0 with g | g
      · exact g.2
      · exact absurd g.1 T.xw
    have e2 : v' = x := by
      rcases who T.hw hv' vw v0' with g | g
      · exact absurd g.1.symm T.xw
      · exact g.2
    rw [e1] at v1; rw [e2] at v1'; linarith
  have uC : q u ≠ p u → ¬ OnCirc (p a) (p b) (p u) ∧ OnCirc (p a) (p b) (q u) := fun h => by
    obtain ⟨g1, -, -, g⟩ := land T.hu h
    refine ⟨g1, g.resolve_right ?_⟩
    rintro ⟨v, hv, vu, v0, -⟩
    rcases who T.hu hv vu v0 with g | g
    · exact T.ux g.1
    · exact T.uw g.1
  have nu : p u 0 ≠ p x 0 := fun e => by
    rcases T.only u x T.hu T.hx T.ux e with h | h
    · exact T.ux h.1
    · exact T.uw h.1
  have su : q u ≠ p u → 3 * |q u 0 - p u 0| < |p u 0 - p x 0| := fun h => by
    have := (land T.hu h).2.1.short x (Ne.symm nu)
    rw [abs_sub_comm (p x 0)] at this; linarith
  have sx : q x ≠ p x → 3 * |q x 0 - p x 0| < |p u 0 - p x 0| := fun h => by
    have := (land T.hx h).2.1.short u nu; linarith
  have tri : |q u 0 - q x 0| ≤ |q u 0 - p u 0| + |p u 0 - p x 0| + |q x 0 - p x 0| := by
    rw [abs_sub_comm (q x 0)]
    have h1 := abs_add_le (q u 0 - p u 0 + (p u 0 - p x 0)) (p x 0 - q x 0)
    have h2 := abs_add_le (q u 0 - p u 0) (p u 0 - p x 0)
    rw [show q u 0 - q x 0 = q u 0 - p u 0 + (p u 0 - p x 0) + (p x 0 - q x 0) by ring]
    linarith
  refine Or.inl ⟨low, x, w, u, T.hx, T.hw, T.hu, T.xw, T.ux, T.uw, t, back, ?_, ?_, ?_, ?_⟩ <;> (try rw [C.R.ee, C.R.ef]) <;> by_cases mu : q u = p u <;> by_cases mx : q x = p x
  · rw [mu, mx]; exact T.far
  · have := T.farX (land T.hx mx).1 (land T.hw (both.1 mx)).1
    have := sx mx
    rw [mu, sub_self, abs_zero] at tri; rw [mu]; linarith
  · have := T.farU (uC mu).1
    have := su mu
    rw [mx, sub_self, abs_zero] at tri; rw [mx]; linarith
  · have := T.farA (uC mu).1 (land T.hx mx).1 (land T.hw (both.1 mx)).1
    have := su mu
    have := sx mx
    linarith
  · rw [mu, mx]; exact T.farU
  · rw [mu] at tri ⊢
    intro cu
    have := T.farA cu (land T.hx mx).1 (land T.hw (both.1 mx)).1
    have := sx mx
    rw [sub_self, abs_zero] at tri; linarith
  · exact fun h => absurd (uC mu).2 h
  · exact fun h => absurd (uC mu).2 h
  · have mw : q w = p w := by by_contra h; exact both.2 h mx
    rw [mu, mx, mw]; exact T.farX
  · exact fun h1 h2 => ((toC mx).elim h1 h2).elim
  · have mw : q w = p w := by by_contra h; exact both.2 h mx
    rw [mx, mw]; rw [mx, sub_self, abs_zero] at tri
    intro h1 h2
    have := T.farA (uC mu).1 h1 h2
    have := su mu
    linarith
  · exact fun h1 h2 => ((toC mx).elim h1 h2).elim
  · have mw : q w = p w := by by_contra h; exact both.2 h mx
    rw [mu, mx, mw]; exact T.farA
  · exact fun _ h1 h2 => ((toC mx).elim h1 h2).elim
  · exact fun h => absurd (uC mu).2 h
  · exact fun h => absurd (uC mu).2 h

/-- **The round of the first long step.** -/
theorem SixGoalEndsBothMoveFree.enter (F : SixGoalEndsBothMoveFree W δ p0 p a b i j) (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (C : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (L : SixGoalEndsBothMoveFlat W δ p a b) (hx : x ≠ a ∧ x ≠ b) (far : ¬ SixGoalInsideNear p x (q x)) :
    SixGoalInsideMovesDead q a b ∧ SixGoalEndsBothMoveLate W δ q a b := by
  have W0 := S.W0
  have LL := L.low W0
  obtain ⟨na, nb, k, r, h, h', Q⟩ := (sixGoalEndsBothMove_step C hx).resolve_left far
  refine ⟨C.long Q, ?_⟩
  have all := fun {v} (hv : v ≠ a ∧ v ≠ b) => F.longLoose S C LL (by linarith) hx na nb Q hv
  have L0 : SixGoalEndsBothMoveLow (δ + 8 / 9 * W) p a b := L.resolve_right fun ⟨_, _, v, hv, vc⟩ => all hv vc
  have L1 := F.keep S C L0 (by linarith) le_rfl fun v _ hv _ _ vc _ _ => all hv vc
  have N : ∀ {v}, (v ≠ a ∧ v ≠ b) → v ≠ x → SixGoalInsideNear p v (q v) := fun {v} hv vx => (sixGoalEndsBothMove_step C hv).resolve_right fun ⟨va, vb, _⟩ => vx (F.oneBlind S C.R.inj C.four hv hx va vb na nb)
  have ei := F.pi.resolve_right (all F.ii)
  have ej := F.pj.resolve_right (all F.ji)
  have gap := F.gap2 ei ej
  -- robots other than `x` keep different columns
  have apart : ∀ {v v'}, (v ≠ a ∧ v ≠ b) → (v' ≠ a ∧ v' ≠ b) → v ≠ v' → v ≠ x → v' ≠ x → q v 0 ≠ q v' 0 := fun {v v'} hv hv' vv vx vx' => by
    refine sixGoalEndsBothMove_apart (N hv vx) (N hv' vx') fun e => ?_
    obtain ⟨si, sj⟩ := F.sees S C.R.inj
    have xi : x ≠ i := fun h => na (h ▸ si)
    have xj : x ≠ j := fun h => nb (h ▸ sj)
    have sg : ∀ {w w' : Fin n}, (w ≠ a ∧ w ≠ b) → (w' ≠ a ∧ w' ≠ b) → w ≠ w' → p w 0 = p w' 0 → w ≠ i ∧ w ≠ j := fun {w w'} hw hw' ww e =>
      ⟨fun h => by have := F.first w' hw'.1 hw'.2 (h ▸ ww.symm); rw [← h, e] at this; exact lt_irrefl _ this, fun h => by have := F.last w' hw'.1 hw'.2 (h ▸ ww.symm); rw [← h, e] at this; exact lt_irrefl _ this⟩
    obtain ⟨n1, n2⟩ := sg hv hv' vv e
    obtain ⟨n3, n4⟩ := sg hv' hv vv.symm e.symm
    exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 F.ii) (fiveQuiet_inner.2 F.ji) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hv') xi xj vx.symm vx'.symm F.ij n1.symm n3.symm n2.symm n4.symm vv
  by_cases A : SixGoalEndsBothMoveApart q a b
  · exact Or.inr ⟨fun v lv => by linarith [L1 v lv], A⟩
  refine Or.inl ⟨L1, ?_⟩
  obtain ⟨w, hw, wx, e⟩ : ∃ w, (w ≠ a ∧ w ≠ b) ∧ w ≠ x ∧ q x 0 = q w 0 := by
    unfold SixGoalEndsBothMoveApart at A
    push Not at A
    obtain ⟨v, v', hv, hv', vv, e⟩ := A
    by_cases h : v = x
    · exact ⟨v', hv', fun h' => vv (h.trans h'.symm), by rw [← h]; exact e⟩
    by_cases h' : v' = x
    · exact ⟨v, hv, h, by rw [← h']; exact e.symm⟩
    · exact absurd e (apart hv hv' vv h h')
  obtain ⟨u, hu, uxw⟩ : ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ u ≠ w := by
    obtain ⟨u, hu, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, w}) (t := fiveQuietInner a b) (by have := Finset.card_le_two (a := x) (b := w); have := C.four; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨u, fiveQuiet_inner.1 hu, h⟩
  have d : |q u 0 - q x 0| ≤ 4 / 3 * W := by
    have c1 := F.cols Q.ki
    have c2 := F.cols Q.ri
    have c3 := F.cols hu
    have q1 := Q.ck
    have q2 := Q.cr
    obtain ⟨X1, X2, -⟩ := sixGoalEndsBothMove_overReal Q.lev (by linarith) (le_of_eq Q.cX)
    have ij := F.first j F.ji.1 F.ji.2 F.ij.symm
    have su : 3 * |q u 0 - p u 0| ≤ W := by
      rcases N hu uxw.1 with h | h
      · rw [h, sub_self, abs_zero]; linarith
      by_cases g : p i 0 = p u 0
      · have := h j (by linarith)
        rw [abs_of_nonneg (show 0 ≤ p j 0 - p u 0 by linarith)] at this; linarith
      · have := h i g
        rw [abs_of_nonpos (show p i 0 - p u 0 ≤ 0 by linarith)] at this; linarith
    have := le_abs_self (q u 0 - p u 0)
    have := neg_le_abs (q u 0 - p u 0)
    rw [abs_le]; constructor <;> linarith
  refine ⟨x, w, u, hx, hw, hu, wx.symm, uxw.1, uxw.2, e, fun v v' hv hv' vv e' => ?_, by linarith, fun _ => by linarith, fun _ _ => by linarith, fun _ _ _ => d⟩
  by_cases h : v = x
  · refine Or.inl ⟨h, ?_⟩
    by_contra g
    exact apart hv' hw g (fun h' => vv (h.trans h'.symm)) wx (by rw [← e', h, e])
  by_cases h' : v' = x
  · refine Or.inr ⟨?_, h'⟩
    by_contra g
    exact apart hv hw g h wx (by rw [e', h', e])
  · exact absurd e' (apart hv hv' vv h h')

end Dead

/-! ## Nobody leaves the disc any more -/

section Stay

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {W δ ρ : ℝ} {a b i j : Fin n} {p0 : Config n} {u : ℕ}

/-- **The state of the rounds after a way out of both ends.** -/
def SixGoalEndsBothMoveState (W δ ρ : ℝ) (p0 p : Config n) (a b i j : Fin n) : Prop :=
  SixGoalEndsBothMoveAt W δ ρ p0 p a b ∧ ((SixGoalEndsBothMoveFree W δ p0 p a b i j ∧ SixGoalEndsBothMoveFlat W δ p a b) ∨ (SixGoalInsideMovesDead p a b ∧ SixGoalEndsBothMoveLate W δ p a b))

/-- **Nobody leaves the disc, round after round, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsBothMove_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (T : SixGoalEndsBothMoveState W δ ρ p0 (c u) a b i j) (P : ∀ r, u ≤ r → Pair (-1) (c r) a b) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → SixGoalEndsBothMoveState W δ ρ p0 (c r) a b i j := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact T
  | succ r h ih =>
    obtain ⟨S, T⟩ := ih
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
    obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr S.H (P (r + 1) (by omega)) S.D (fiveQuiet_inner.1 hy)
    obtain ⟨s, hs, es⟩ := hr.step r
    have R : SixGoalEveryStartRound χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, S.H, P (r + 1) (by omega), ea, eb⟩
    have ins := sixGoalEndsLate_loose S.H S.D (never r h)
    have st : ∀ v, v ≠ a → v ≠ b → InDisc (c r a) (c r b) (c (r + 1) v) ∧ (ρ ≤ c (r + 1) v 0 - c r a 0 ∧ ρ ≤ c r b 0 - c (r + 1) v 0) := fun v v1 v2 => by
      rcases T with ⟨F, L⟩ | ⟨dead, L⟩
      · exact F.stays S R ins four L ⟨v1, v2⟩
      · exact (S.deadStays R ins dead L ⟨v1, v2⟩).1
    have C : SixGoalInsideMovesClean χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨R, hr.inj (r + 1), four, S.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (S.irr v v1 v2 v3)⟩
    refine ⟨S.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
    rcases T with ⟨F, L⟩ | ⟨dead, L⟩
    · by_cases N : ∀ v, v ≠ a → v ≠ b → SixGoalInsideNear (c r) v (c (r + 1) v)
      · exact Or.inl ⟨F.next S.W0 C N, F.flat S C N L⟩
      · push Not at N
        obtain ⟨x, x1, x2, far⟩ := N
        exact Or.inr (F.enter S C L ⟨x1, x2⟩ far)
    · exact Or.inr ⟨C.dead dead, L.next S C dead⟩

end Stay

/-! ## The way out itself -/

section Out

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b i j v : Fin n} {s : ℕ}

/-- **From the way out to the state after it.**  `κ W` is how far each end goes out at least, `δ` a bound for the depth after the round. -/
theorem sixGoalEndsBothMove_start {κ W δ : ℝ} {p q : Config n} (K : Pair (-1) q a b) (W0 : 0 < W) (hW : p b 0 - p a 0 = W) (k3 : 3 ≤ κ) (d0 : 0 ≤ δ) (top : (δ + 17 / 9 * W) ^ 2 < 2 * ((2 * κ + 1) / 3 * W) ^ 2) (oa : κ * W ≤ p a 0 - q a 0) (ob : κ * W ≤ q b 0 - p b 0)
    (G : ∀ v, v ≠ a → v ≠ b → p a 0 ≤ q v 0 ∧ q v 0 ≤ p b 0 ∧ q a 1 - q v 1 ≤ δ) (hi : i ≠ a ∧ i ≠ b) (hj : j ≠ a ∧ j ≠ b) (ij : i ≠ j) (first : ∀ v, v ≠ a → v ≠ b → v ≠ i → q i 0 < q v 0) (last : ∀ v, v ≠ a → v ≠ b → v ≠ j → q v 0 < q j 0) :
    SixGoalEndsBothMoveState W δ ((2 * κ + 1) / 3 * W) q q a b i j := by
  have kW : 3 * W ≤ κ * W := mul_le_mul_of_nonneg_right k3 W0.le
  have e1 : (2 * κ + 1) / 3 * W = (2 * (κ * W) + W) / 3 := by ring
  have r0 : 0 < (2 * κ + 1) / 3 * W := by rw [e1]; linarith
  have wide : 3 * ((2 * κ + 1) / 3 * W) ≤ q b 0 - q a 0 := by rw [e1]; linarith
  have side : ∀ v, v ≠ a → v ≠ b → (2 * κ + 1) / 3 * W ≤ q v 0 - q a 0 ∧ (2 * κ + 1) / 3 * W ≤ q b 0 - q v 0 := fun v v1 v2 => by
    obtain ⟨g1, g2, -⟩ := G v v1 v2
    rw [e1]; constructor <;> linarith
  have off : ∀ v, v ≠ a → v ≠ b → InDisc (q a) (q b) (q v) ∧ ¬ OnCirc (q a) (q b) (q v) := fun v v1 v2 => by
    obtain ⟨s1, s2⟩ := side v v1 v2
    have h3 := sixGoalEndsBothMove_areaReal r0 wide (by ring) s1 s2
    have low := K.low v v1 v2
    rw [sixGoalInside_discIff K.lev.symm, sixGoalInside_circIff K.lev.symm]
    have h4 : (q a 1 - q v 1) ^ 2 ≤ (δ + 17 / 9 * W) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [(G v v1 v2).2.2]) 2
    constructor
    · nlinarith
    · intro h; nlinarith
  have gi := G i hi.1 hi.2
  have gj := G j hj.1 hj.2
  refine ⟨⟨K, rfl, rfl, W0, d0, r0, wide, top, fun v v1 v2 => (off v v1 v2).1, fun v v1 v2 h => absurd h (off v v1 v2).2, side⟩, Or.inl ⟨⟨hi, hj, first, last, ij, gi.2.2, gj.2.2, Or.inl rfl, Or.inl rfl, by linarith, fun _ => by linarith, fun _ _ => by linarith⟩, Or.inl fun v hv => ?_⟩⟩
  linarith [(G v hv.1.1 hv.1.2).2.2]

/-- **The state after a way out of both ends** before which all were near, without a low landing, if the outer columns are single right after it. -/
theorem sixGoalEndsBothMove_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : SixGoalEndsLateSingle (c (s + 1)) a b) : ∃ W δ ρ i j, SixGoalEndsBothMoveState W δ ρ (c (s + 1)) (c (s + 1)) a b i j := by
  obtain ⟨⟨i, hi, i1⟩, j, hj, j1⟩ := I
  have hab := fiveQuiet_lt H
  obtain ⟨-, h1, h2, lev, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
  have oa := ((FiveBills.fiveBills_end hχ hr H (by linarith)).resolve_left ma).2.1
  have ob := ((FiveBills.fiveBills_end hχ hr H' (by linarith)).resolve_left mb).2.1
  unfold FiveFar.fiveFarWidth at oa ob
  have ij : i ≠ j := fun e => by
    obtain ⟨v, hv, vi⟩ := Finset.exists_mem_ne (show 1 < (fiveQuietInner a b).card by omega) i
    have := i1 v hv vi
    have := j1 v hv (e ▸ vi)
    rw [← e] at this; linarith
  obtain ⟨W, hW⟩ : ∃ W, W = c s b 0 - c s a 0 := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  have fin : ∀ κ δ : ℝ, 3 ≤ κ → 0 ≤ δ → (δ + 17 / 9 * W) ^ 2 < 2 * ((2 * κ + 1) / 3 * W) ^ 2 → κ * W ≤ c s a 0 - c (s + 1) a 0 → κ * W ≤ c (s + 1) b 0 - c s b 0 → (∀ v, v ≠ a → v ≠ b → c s a 0 ≤ c (s + 1) v 0 ∧ c (s + 1) v 0 ≤ c s b 0 ∧ c (s + 1) a 1 - c (s + 1) v 1 ≤ δ) →
      ∃ W δ ρ i j, SixGoalEndsBothMoveState W δ ρ (c (s + 1)) (c (s + 1)) a b i j := fun κ δ k3 d0 top g1 g2 G =>
    ⟨_, _, _, i, j, sixGoalEndsBothMove_start K W0 hW.symm k3 d0 top g1 g2 G (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij (fun v v1 v2 v3 => i1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3) fun v v1 v2 v3 => j1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3⟩
  have W2 : 0 < W ^ 2 := by positivity
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, l, hl, h1.trans h2, h3, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  by_cases all : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v)
  · refine fin 3 (5 / 4 * W) le_rfl (by linarith) (by nlinarith) (by linarith) (by linarith) fun v v1 v2 => ?_
    have g := all v (fiveQuiet_inner.2 ⟨v1, v2⟩)
    refine ⟨g.left, g.right, ?_⟩
    have g1 := g.toA
    have g2 := g.toB
    rw [← hW] at g1 g2
    rw [lev]
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    nlinarith
  · push Not at all
    obtain ⟨v, hv, nv⟩ := all
    obtain ⟨k, hk, l, hl, c1, lv, -⟩ := (land v hv).resolve_left nv
    have hk := fiveQuiet_inner.1 hk
    have hl := fiveQuiet_inner.1 hl
    have kl : k ≠ l := fun h => by rw [h] at c1; exact lt_irrefl _ c1
    obtain ⟨g, hs, es⟩ := hr.step s
    -- each end sees two robots between the ends
    have fa : 5 * W ≤ c s b 0 - c (s + 1) a 0 := by
      obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsLate_two (hr.inj s) H hk hl kl lv
      have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H hs hv hw vw sv sw (by rw [← es]; linarith)
      rw [← es] at this; linarith
    have fb : 5 * W ≤ c (s + 1) b 0 - c s a 0 := by
      obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsLate_two (hr.inj s) H' hk.symm hl.symm kl lv
      have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H' hs hv hw vw sv sw (by rw [← es]; linarith)
      rw [← es] at this; linarith
    refine fin 4 (3 / 2 * W) (by norm_num) (by linarith) (by nlinarith) (by linarith) (by linarith) fun v v1 v2 => ?_
    have g : SixGoalEndsLateNear 4 (-1) (c s a) (c s b) (c (s + 1) v) := by
      rcases land v (fiveQuiet_inner.2 ⟨v1, v2⟩) with h | ⟨k, hk, l, hl, c1, lv, D⟩
      · obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsLate_nearL h
        have w0 : 0 ≤ -1 * c s a 0 - -1 * c s b 0 := by linarith
        exact ⟨g1.trans (by nlinarith [mul_nonneg w0 g3]), g2.trans (by nlinarith [mul_nonneg w0 (sub_nonneg.2 g4)]), g3, g4⟩
      · exact sixGoalEndsLate_overNear (Or.inr rfl) (sixGoalEndsLate_nearL (N k hk)) (sixGoalEndsLate_nearL (N l hl)) lv (by linarith) D
    obtain ⟨g1, g2, g3, g4⟩ := g
    refine ⟨by linarith, by linarith, ?_⟩
    rw [show -1 * c s a 0 - -1 * c s b 0 = W by linarith] at g1 g2
    rw [lev]
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    nlinarith

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **One late way out of BOTH ends is enough for `Goal3`, if the outer columns are single right after it**: all four were near before it, no landing of this round is low, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsBothMove_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : SixGoalEndsLateSingle (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨W, δ, ρ, i, j, T⟩ := sixGoalEndsBothMove_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L ma mb I
  have S := (sixGoalEndsBothMove_stay hχ hr four T (fun r h => P r (by omega)) never r hr1).1
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr S.H (P (r + 1) (by omega)) S.D (fiveQuiet_inner.1 hy)
  exact Mr.elim (fun h => h h1) fun h => h h2

/-- **What is left of late ways out**: right after it the outermost column next to an end that moved is shared. -/
def SixGoalEndsBothMoveLeft (p q : Config 6) (a b : Fin 6) : Prop := SixGoalEndsSharedLeft p q a b ∨ (q a ≠ p a ∧ q b ≠ p b ∧ ¬ SixGoalEndsLateSingle q a b)

/-- **Every late way out in a run without `Goal3`** with the same ends for ever and always at least three of the four in the disc leaves a shared outer column next to an end that moved. -/
theorem sixGoalEndsBothMove_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsBothMoveLeft (c r) (c (r + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsShared_both hχ hr P three never
  refine ⟨max S S', TS.trans (le_max_left _ _), fun r h M => ?_⟩
  have h1 := (le_max_left S S').trans h
  rcases G' r ((le_max_right S S').trans h) M with ⟨ma, mb⟩ | g
  · refine Or.inr ⟨ma, mb, fun I => ?_⟩
    obtain ⟨t, t1, t2⟩ := sixGoalEndsBothMove_goal hχ hr (fun t h => P t (by omega)) (G r h1).1 (low r (by omega)) ma mb I
    exact never t (by omega) t2
  · exact Or.inl g

/-- **`Goal3`, if after EVERY way out from round `T` on the outermost columns next to the ends that moved are single**, one end or both. -/
theorem sixGoalEndsBothMove_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (single : ∀ r, T ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsSharedFree (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsBothMove_left hχ hr P three never
  obtain ⟨r, hr1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  have F := single r (by omega) M
  rcases G r hr1 M with h | ⟨ma, mb, h⟩
  · exact h.2 F
  · exact h ⟨F.2 ma, F.1 mb⟩

end Six

/-! ## Such a round occurs -/

section Occurs

/-- Six places: the ends `0`, `1` at the columns `0`, `100`; the robots `2`, `4` share the column `45`, and `3`, `5` are alone in the leftmost and the rightmost column between the ends. -/
def sixGoalEndsBothMoveCfg : Config 6 := ![!₂[0, 0], !₂[100, 0], !₂[45, -10], !₂[25, -30], !₂[45, -60], !₂[60, -10]]

theorem sixGoalEndsBothMove_cfg :
    (sixGoalEndsBothMoveCfg 0 0 = 0 ∧ sixGoalEndsBothMoveCfg 0 1 = 0) ∧ (sixGoalEndsBothMoveCfg 1 0 = 100 ∧ sixGoalEndsBothMoveCfg 1 1 = 0) ∧ (sixGoalEndsBothMoveCfg 2 0 = 45 ∧ sixGoalEndsBothMoveCfg 2 1 = -10) ∧
    (sixGoalEndsBothMoveCfg 3 0 = 25 ∧ sixGoalEndsBothMoveCfg 3 1 = -30) ∧ (sixGoalEndsBothMoveCfg 4 0 = 45 ∧ sixGoalEndsBothMoveCfg 4 1 = -60) ∧ (sixGoalEndsBothMoveCfg 5 0 = 60 ∧ sixGoalEndsBothMoveCfg 5 1 = -10) := by
  simp [sixGoalEndsBothMoveCfg]

/-- The schedule: the two ends, then always all. -/
def sixGoalEndsBothMoveSched : RoundSchedule (Fin 6) := fun t => if t = 0 then {0, 1} else Set.univ

theorem sixGoalEndsBothMove_ssync : IsSSync sixGoalEndsBothMoveSched := by
  refine ⟨fun t => ?_, fun i t => ⟨t + 1, by omega, ?_⟩⟩
  · unfold sixGoalEndsBothMoveSched
    split_ifs
    · exact ⟨1, Or.inr rfl⟩
    · exact ⟨0, trivial⟩
  · unfold sixGoalEndsBothMoveSched
    rw [ite_eq_right (by omega)]; trivial

/-- **The hypotheses of `sixGoalEndsBothMove_goal` on the ROUND can be met**, for every choice: a fair run of six robots of one colour whose first round is a way out of both ends, all four near before it, no low landing, the outer columns single after it, and `Goal3` neither before nor after it.
It is a statement about ONE round: that the `Pair` stays for ever in this run is not claimed. -/
theorem sixGoalEndsBothMove_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ c 1 0 ≠ c 0 0 ∧ c 1 1 ≠ c 0 1 ∧ SixGoalEndsLateSingle (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsBothMove_cfg
  have inj : Function.Injective sixGoalEndsBothMoveCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [q1, k1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsBothMove_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsBothMoveSched (fun _ _ => 1) sixGoalEndsBothMoveCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsBothMoveCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 0 → i ≠ 1 → c 1 i = c 0 i := fun i h h1 => run_rounds_idle hr 0 i fun h' => h'.elim h h1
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
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨Or.inr rfl, 4, by decide, by decide, ?_, ?_⟩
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
  have la : (-1 : ℝ) * c 0 0 0 < -1 * c 1 0 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0).2 ⟨Or.inl rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [a0, a1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [b0, b1]; norm_num
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, a1, b0, k0, k1]; norm_num
  obtain ⟨P1, a1', -⟩ := sixGoalEndsMove_outTo hχ hr P0 la (by linarith)
  have P1 : Pair (-1) (c 1) 0 1 := P1
  have a1' : c 1 0 1 = 0 := a1'.trans a1
  have na : c 1 0 ≠ c 0 0 := fun h => by rw [h] at la; exact lt_irrefl _ la
  have nb : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lb; exact lt_irrefl _ lb
  rw [a0] at la
  rw [b0] at lb
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, na, nb, ⟨⟨3, i3, fun v hv h3 => ?_⟩, 5, i5, fun v hv h5 => ?_⟩, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).1 (fiveQuiet_inner.1 hz).2)
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j0 j1, rest 3 (by decide) (by decide), l0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · exact absurd rfl h3
    · rw [k0]; norm_num
    · rw [y0]; norm_num
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j0 j1, rest 5 (by decide) (by decide), y0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · rw [l0]; norm_num
    · rw [k0]; norm_num
    · exact absurd rfl h5
  · rintro (h | ⟨h, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 2 (by decide) (by decide), a1', q0, q1] at this
      nlinarith
    · obtain ⟨i, j, h⟩ := h
      exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
