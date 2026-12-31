module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingExact

/-!
# Six robots: every late way out leads to `Goal3`; the residual of three robots in the column next to the end that moved is settled

Hub task #8077 (continues #8058, `Opaque/SixGoalEndsMovingExact.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**The three items of the task:**
* **Item (1), settled: `Goal3`.**  After a late way out of one end the residual state of #8058 (`SixGoalEndsMovingExactLeft`) leads to `Goal3`, and the `Pair` stays until then (`_left`).  So every late way out, of one end or of both, leads to `Goal3` (`_out`), without a residual.
* **Item (2), settled by it**: the residual cannot come again and again after late ways out in a run without `Goal3`, because `Goal3` comes after the first one.  A run that keeps the `Pair` and never reaches `Goal3` has low landings again and again (`_fixed`, `_run`).
* **Item (3), settled: the case does not occur.**  With three robots in the column next to the only end that moved, the distance of the ends grows at least by the factor 6, so never by less than 52/9 (`_many`, `_left`); `sixGoalEndsMovingExact_nearer` holds without its hypothesis on the growth (`_nearer`).

## Words

"The disc" is the closed disc over the ends, "the circle" its boundary; "loose" is strictly inside.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; `Pair o p e f` is the same from the side `o` (`e` right for `1`, left for `-1`).  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most three times the distance of the ends times the distance to the column of each end.  A way out is LATE if all four robots between the ends were near before it and no landing of this round is low (`SixGoalEndsReturnLow`).
`SixGoalEndsMovingManyLeft`: exactly one end moves in the round, exactly three robots share the outermost column next to it after the round, the fourth is strictly nearer to the end that rests.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.
"The numbers" (`SixGoalEndsMovingWideNum W t u d D`): `0 < u < t ≤ W`, `0 ≤ d`, `d² ≤ 3 W t`, `d² ≤ 3 W (W - t)`, `6 W ≤ D`, and `6 W + 5 d ≤ D` or `d² ≤ t (W - t)`.  `D` is the distance of the ends and `W` it before the way out; `t`, `u` are the distances of the column and of the fourth robot to the resting end, `d` bounds the depths in the column.
"The state" (`SixGoalEndsMovingWideAt`): a `Pair`, no robot at a rational place of the circle, and `SixGoalEndsMovingWideState` for the columns and depths.  "Dead" is `SixGoalInsideMovesDead`: every robot sees an end and this stays so.

## Status

Every theorem about a run has the hypothesis `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots) and `Chooser χ`; every theorem about one round of the program has `Chooser χ`, distinct places and frames with signs `1`, `-1`.  They are not repeated.  "Four": four robots between the ends (with six robots always so).
"The round `s`" stands for: `Pair (-1)` of `a`, `b` before and after round `s`, all four near before it.  Everything in the table is a proof; no theorem uses a computation or a search.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after every late way out, of one end or both, and the `Pair` stays until then** | `sixGoalEndsMovingWide_out` | PROVED for six robots.  The round `s`; no low landing in it; an end moves |
| **`Goal3` from the residual of #8058, the `Pair` stays until then, and the distance of the ends grew at least by the factor 6** | `sixGoalEndsMovingWide_left` | PROVED for six robots.  The round `s`; no low landing in it; exactly one end moves; the state after it in `SixGoalEndsMovingExactLeft` |
| the same from the condition on the round | `sixGoalEndsMovingWide_many` | PROVED for six robots.  The round `s`; `SixGoalEndsMovingManyLeft`.  Low landings are not excluded |
| **a run that keeps the `Pair` and never reaches `Goal3` has low landings again and again** | `sixGoalEndsMovingWide_fixed` | PROVED for six robots.  The same `Pair` from `T` on; never `Goal3` from `T` on |
| **a run without `Goal3`, any start** | `sixGoalEndsMovingWide_run` | PROVED for six robots.  Never `Goal3` from `T` on.  Two cases: an end goes in again and again; or one `Pair` stays for ever and low landings come again and again |
| in the residual the fourth robot is nearer to the resting end by more than one part in 25 | `sixGoalEndsMovingWide_nearer` | PROVED for six robots.  The round `s`; no low landing in it; exactly one end moves; the state after it in the residual.  Nothing about the growth of the distance |
| the residual occurs after a late round, and `Goal3` comes in this run | `sixGoalEndsMovingWide_occurs` | PROVED, the example of #8058 for every choice: one colour, the first round of a fair run |
| **three of four robots that share a column after a round shared one before it** | `sixGoalEndsMovingWide_before` | PROVED for every number of robots.  `Pair (-1)` before the round; four; distinct places after the round, all four then lower than `a` was; three different robots in one column after it.  Robots outside the disc are allowed |
| at most one robot sees neither end | `sixGoalEndsMovingWide_oneBlind` | PROVED.  `Pair (-1)`; distinct places; four.  Robots outside the disc are allowed |
| no robot of a common column of three came there by a long step along the circle | `sixGoalEndsMovingWide_noPass` | PROVED.  As in `_before`, at most four; the robot was on the circle, saw only robots of the circle between the ends, and ends on it |
| what such a robot does not see and is outside rests, and what hides it | `sixGoalEndsMovingWide_outRests` | PROVED.  `Pair (-1)`; at most four; a robot of the circle that sees only robots of the circle between the ends; another one outside the disc |
| the same robot of the circle and what it sees next hide no end from who is behind | `sixGoalEndsMovingWide_noHider` | PROVED.  `Pair`; both on the circle; the second between the first and a third robot in another column |
| a robot that sees an end makes a short step or goes from the circle to the circle | `sixGoalEndsMovingWide_kind` | PROVED.  `Pair (-1)`; it sees an end |
| the exact direction of a step of a loose robot by sight | `sixGoalEndsMovingWide_dir` | PROVED.  `Pair`; it sees an end |
| one round as facts about columns and depths | `sixGoalEndsMovingWide_sight`, `sixGoalEndsMovingWide_blind` | PROVED.  A round with the ends at rest (`SixGoalEveryStartRound`); all in the disc; the robot moves; `_sight`: it sees an end, somebody is loose, nobody at a rational place of the circle; `_blind`: it sees neither end, four, and a statement `N` that follows from a long step |
| the state right after the round, and `6 W + 5 h ≤ D` for each depth `h` in the column before it | `sixGoalEndsMovingWide_late` | PROVED for every number of robots.  `Pair o` before and after the round; the end `e` rests; near places before the round and of the robots that see an end and move; the distance of the ends grows; the four robots named, three in one column before and after it, the fourth nearer to `e` after it |
| the state from the numbers | `sixGoalEndsMovingWide_begin` | PROVED.  `Pair o`; the numbers; the four robots named; three at the distance `t`, not deeper than `d`; the fourth at the distance `u`, its depth squared at most `3 W u` |
| **nobody leaves the disc, and the state passes to the next round** | `SixGoalEndsMovingWideState.discNext`, `.next`, `SixGoalEndsMovingWideAt.step` | PROVED.  The state and one round with the ends at rest; `.step`: also somebody loose, distinct places after the round, four |
| **`Goal3` from the state in one round, and the `Pair` stays until then** | `sixGoalEndsMovingWide_done` | PROVED for six robots.  The state in one round, however it was reached |
| the parts of `.next` | `SixGoalEndsMovingWideState.phase3`, `.phase2`, `.phase1`, `.loneNext`, `.top`, `.markNext`, `.fourthNext`, `.leftNext`, `.blind`, `.mono`, `.level`, `.lone`, `.cols`, `.yt`, `.order`, `.onRest`, `SixGoalEndsMovingWideRound.near`, `SixGoalEndsMovingWideThree.perm`, `.all`, `.pick`, `SixGoalEndsMovingWideAt.disc` | PROVED.  The state, the round, and what the theorem names |
| inequalities on real numbers | `sixGoalEndsMovingWide_threeReal`, `_overReal`, `_abs`, `_absL`, `_absR`, `SixGoalEndsMovingWideNum.level`, `.short`, `.flank`, `.sinkReal`, `.sink` | PROVED.  As stated there |
| columns and depths, the disc and the circle in them | `sixGoalEndsMovingWideCol`, `sixGoalEndsMovingWideDep`, `sixGoalEndsMovingWide_colEq`, `_disc`, `_circ`, `_inner` | DEFINED, PROVED |

## The proof

* **The growth.**  Short steps never bring two columns together.  A long step along the circle, or of a robot that sees neither end, cannot end in a common column of three.  So the three shared a column before the round; the end that moves sees all three, and goes out by at least 5 times (the old distance `W` plus the depth of any of them).
* **What bounds a step.**  Let `D` be the new distance of the ends.  A robot that sees an end goes to the circle, or sinks over a lower robot of its column, or sinks between two robots of its level.  A robot that sees neither end lands in the disc over two level robots `k`, `r`, or sinks over a robot of its column.
  If `k`, `r` are at the distances `k₀ < r₀` from the resting end, at depth `P`, and `P² ≤ k₀ (D - r₀)`, the whole disc over them lies in the disc over the ends (`_overReal`).
* **Why the level is not deep** (`.level`).  The fourth robot `y` rests in its first place, where `P² ≤ 3 W k₀`, or goes once to the circle and rests there.  If `k` is one of the three, then `r` is the outermost one and alone; it is loose and has made few steps, so `P ≤ d + 52/81 (t - u)`; and `k` was never brought nearer to the resting end than `t`, because who was is lower than `r` (the mark in the state).
* **The columns.**  The outermost column moves only away from the resting end, by less than a third of the gap to the next one, and every time robots leave it or one of them reaches the circle for good.  So it stays within `u + 688/243 (t - u)`, less than half of `D`.
  This is where the constant `8/3` for all four depths together is avoided: the fourth robot is never compared with the depths of the three.
* **A long step** keeps the robot in the disc (`SixGoalInsideMovesLong.inside`), and after it every robot sees an end for ever.

Before the proof the four inequalities `.level`, `.short`, `.flank`, `.sink` were tested with random numbers (1.5 million samples, 4 CPU-seconds).  This was a computation; the proofs do not use it.

## What is not covered

* **Low landings**: `_out` and `_left` ask that the round of the way out has none; whether they can come for ever is open.
* **Ends that go in again and again**: no bound on their number, no run with infinitely many.
* Ways out before which not all four are near: nothing is said about a single one of them.
* The residual state `SixGoalEndsMovingExactLeft` as a condition on one state that was NOT reached by a late way out: `_left` needs the round before it.  From one state alone `Goal3` is proved only under the hypotheses of `_begin` or in the state.
* A bound on the number of rounds or epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Starts without a `Pair`, except in `_run`.  After `Goal3` nothing is said about the `Pair`.
* Other numbers of robots, except where the table says so.
* The algorithm as printed, and Theorem 1 of the paper.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide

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

noncomputable section

open Classical

/-! ## Three robots that share a column after a way out shared it before -/

section Before

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b e f i j k u v w x y z : Fin n} {r : ℕ}

/-- **At most one robot sees neither end**, with four robots between the ends; robots outside the disc are allowed. -/
theorem sixGoalEndsMovingWide_oneBlind (H : Pair (-1) p a b) (hp : Function.Injective p) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hz : z ≠ a ∧ z ≠ b)
    (xa : ¬ SeesOpaque p x a) (xb : ¬ SeesOpaque p x b) (za : ¬ SeesOpaque p z a) (zb : ¬ SeesOpaque p z b) : x = z := by
  by_contra xz
  have lev := H.lev
  obtain ⟨i, hi, oi⟩ := (fiveQuietInner a b).exists_min_image (fun v => p v 0) ⟨x, fiveQuiet_inner.2 hx⟩
  obtain ⟨j, hj, oj⟩ := (fiveQuietInner a b).exists_max_image (fun v => p v 0) ⟨x, fiveQuiet_inner.2 hx⟩
  have ci := fiveQuiet_inner.1 hi
  have cj := fiveQuiet_inner.1 hj
  have oi' : ∀ v, v ≠ a ∧ v ≠ b → p i 0 ≤ p v 0 := fun v hv => oi v (fiveQuiet_inner.2 hv)
  have oj' : ∀ v, v ≠ a ∧ v ≠ b → p v 0 ≤ p j 0 := fun v hv => oj v (fiveQuiet_inner.2 hv)
  obtain ⟨g, lg, gx, -, B, -⟩ := fiveQuiet_hider hp H (Or.inl (H.low x hx.1 hx.2)) xa
  obtain ⟨g', lg', gx', -, B', -⟩ := fiveQuiet_hider hp H (Or.inl (H.low x hx.1 hx.2)) xb
  replace lg : (g ≠ a ∧ g ≠ b) ∧ True := ⟨fiveQuiet_inner.1 lg, trivial⟩
  replace lg' : (g' ≠ a ∧ g' ≠ b) ∧ True := ⟨fiveQuiet_inner.1 lg', trivial⟩
  obtain ⟨h, lh, hz', -, A, -⟩ := fiveQuiet_hider hp H (Or.inl (H.low z hz.1 hz.2)) za
  obtain ⟨h', lh', hz'', -, A', -⟩ := fiveQuiet_hider hp H (Or.inl (H.low z hz.1 hz.2)) zb
  replace lh : (h ≠ a ∧ h ≠ b) ∧ True := ⟨fiveQuiet_inner.1 lh, trivial⟩
  replace lh' : (h' ≠ a ∧ h' ≠ b) ∧ True := ⟨fiveQuiet_inner.1 lh', trivial⟩
  obtain ⟨xa0, xb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hx)
  obtain ⟨za0, zb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hz)
  have T1 := sixGoalInsideMoves_turnB B
  have T2 := sixGoalInsideMoves_turnB B'
  have T3 := sixGoalInsideMoves_turnB A
  have T4 := sixGoalInsideMoves_turnB A'
  have c1 : p g 0 < p x 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B; nlinarith
  have c2 : p x 0 < p g' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B'; nlinarith
  have c3 : p h 0 < p z 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A; nlinarith
  have c4 : p z 0 < p h' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A'; nlinarith
  have xi' : p i 0 < p x 0 := (oi' g lg.1).trans_lt c1
  have zi' : p i 0 < p z 0 := (oi' h lh.1).trans_lt c3
  have xj' : p x 0 < p j 0 := c2.trans_le (oj' g' lg'.1)
  have zj' : p z 0 < p j 0 := c4.trans_le (oj' h' lh'.1)
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have who : ∀ {y y' g : Fin n}, (y ≠ a ∧ y ≠ b) → (y' ≠ a ∧ y' ≠ b) → y ≠ y' → y ≠ i → y ≠ j → y' ≠ i → y' ≠ j → (g ≠ a ∧ g ≠ b) → g ≠ y → g = i ∨ g = j ∨ g = y' := fun {y y' g} hy hy' yy n1 n2 n3 n4 hg gy => by
    by_contra no
    push Not at no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hy) (fiveQuiet_inner.2 hy') hi hj (fiveQuiet_inner.2 hg) yy n1 n2 gy.symm n3 n4 no.2.2.symm (ne0 (xi'.trans xj')) no.1.symm no.2.1.symm
  have gw := who hx hz xz (ne0 xi').symm (ne0 xj') (ne0 zi').symm (ne0 zj') lg.1 gx
  have gw' := who hx hz xz (ne0 xi').symm (ne0 xj') (ne0 zi').symm (ne0 zj') lg'.1 gx'
  have hw := who hz hx (Ne.symm xz) (ne0 zi').symm (ne0 zj') (ne0 xi').symm (ne0 xj') lh.1 hz'
  have hw' := who hz hx (Ne.symm xz) (ne0 zi').symm (ne0 zj') (ne0 xi').symm (ne0 xj') lh'.1 hz''
  have ia := (fiveQuiet_strict H hi).1
  have jb := (fiveQuiet_strict H hj).2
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

/-- A line meets the circle in at most two points: `V + l (X - V)` for three different `l`. -/
theorem sixGoalEndsMovingWide_threeReal {A B V X Y Z U : P} {l₁ l₂ l₃ : ℝ} (lev : A 1 = B 1) (ne : X 0 ≠ V 0) (cP : OnCirc A B Y) (cQ : OnCirc A B Z) (cR : OnCirc A B U)
    (p0 : Y 0 = V 0 + l₁ * (X 0 - V 0)) (p1 : Y 1 = V 1 + l₁ * (X 1 - V 1)) (q0 : Z 0 = V 0 + l₂ * (X 0 - V 0)) (q1 : Z 1 = V 1 + l₂ * (X 1 - V 1)) (r0 : U 0 = V 0 + l₃ * (X 0 - V 0)) (r1 : U 1 = V 1 + l₃ * (X 1 - V 1))
    (h1 : l₁ < l₂) (h2 : l₂ < l₃) : False := by
  rw [sixGoalInside_circIff lev] at cP cQ cR
  rw [p0, p1] at cP
  rw [q0, q1] at cQ
  rw [r0, r1] at cR
  have pos : 0 < (X 0 - V 0) ^ 2 + (X 1 - V 1) ^ 2 := by have := sq_pos_of_ne_zero (sub_ne_zero.2 ne); positivity
  have : ((X 0 - V 0) ^ 2 + (X 1 - V 1) ^ 2) * ((l₂ - l₁) * (l₃ - l₂) * (l₃ - l₁)) = 0 := by linear_combination (l₃ - l₂) * cP - (l₃ - l₁) * cQ + (l₂ - l₁) * cR
  have := mul_pos pos (mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2)))
  linarith

/-- `x` and `w` are on the circle, `w` hides `v` from `x`: neither of them hides the end `e` from `v`. -/
theorem sixGoalEndsMovingWide_noHider (H : Pair o p e f) (cx : OnCirc (p e) (p f) (p x)) (cw : OnCirc (p e) (p f) (p w)) (ne : p x 0 ≠ p v 0) (B : StageInside.Between p x w v) (A : StageInside.Between p v z e) (hx : x ≠ e ∧ x ≠ f) : z ≠ x ∧ z ≠ w := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  obtain ⟨r, r0, r1, g0, g1⟩ := A
  have ce : OnCirc (p e) (p f) (p e) := (circ_ends H.lev.symm).1
  have lx := H.low x hx.1 hx.2
  have key : ∀ l : ℝ, 0 < l → p z 0 = p v 0 + l * (p x 0 - p v 0) → p z 1 = p v 1 + l * (p x 1 - p v 1) → p e 0 = p v 0 + l / r * (p x 0 - p v 0) ∧ p e 1 = p v 1 + l / r * (p x 1 - p v 1) := fun l l0 h0 h1 => by
    constructor <;> field_simp <;> linarith
  constructor
  · rintro rfl
    obtain ⟨k0, k1⟩ := key 1 one_pos (by ring) (by ring)
    exact sixGoalEndsMovingWide_threeReal (V := p v) (X := p z) (l₁ := 1 - t) (l₂ := 1) (l₃ := 1 / r) H.lev.symm ne cw cx ce (by rw [e0]; ring) (by rw [e1]; ring) (by ring) (by ring) k0 k1 (by linarith) (by rw [lt_div_iff₀ r0]; linarith)
  · rintro rfl
    obtain ⟨k0, k1⟩ := key (1 - t) (by linarith) (by rw [e0]; ring) (by rw [e1]; ring)
    have lt : 1 - t < (1 - t) / r := by rw [lt_div_iff₀ r0]; nlinarith
    rcases lt_trichotomy ((1 - t) / r) 1 with h | h | h
    · exact sixGoalEndsMovingWide_threeReal (V := p v) (X := p x) (l₁ := 1 - t) (l₂ := (1 - t) / r) H.lev.symm ne cw ce cx (by rw [e0]; ring) (by rw [e1]; ring) k0 k1 (l₃ := 1) (by ring) (by ring) lt h
    · rw [h] at k1; linarith
    · exact sixGoalEndsMovingWide_threeReal (V := p v) (X := p x) (l₁ := 1 - t) (l₃ := (1 - t) / r) H.lev.symm ne cw cx ce (by rw [e0]; ring) (by rw [e1]; ring) (l₂ := 1) (by ring) (by ring) k0 k1 (by linarith) h

/-- **A robot `v` hidden from a robot `x` of the circle that sees only the circle** rests in the round, if it is outside the disc. -/
theorem sixGoalEndsMovingWide_outRests (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card ≤ 4) (hx : x ≠ a ∧ x ≠ b) (cx : OnCirc (p a) (p b) (p x))
    (all : ∀ k, k ≠ a → k ≠ b → k ≠ x → SeesOpaque p x k → OnCirc (p a) (p b) (p k)) (hv : v ≠ a ∧ v ≠ b) (out : ¬ InDisc (p a) (p b) (p v)) :
    step5 χ n m col τ s p v = p v ∧ ∃ w, (w ≠ a ∧ w ≠ b) ∧ w ≠ x ∧ w ≠ v ∧ OnCirc (p a) (p b) (p w) ∧ StageInside.Between p x w v ∧ p x 0 ≠ p v 0 := by
  have xv : x ≠ v := fun h => out (h ▸ le_of_eq cx)
  have ns : ¬ SeesOpaque p x v := fun h => out (le_of_eq (all v hv.1 hv.2 xv.symm h))
  obtain ⟨w, wx, wv, B, sw⟩ := StageInside.nearest hp ns
  have hw := sixGoalEndsBothOne_betweenLow H hx hv B
  have cw := all w hw.1 hw.2 wx sw
  have ne : p x 0 ≠ p v 0 := fun h => wx (sixGoalEndsBothOne_twice hp H hw hx cw cx (by obtain ⟨t, -, -, e0, -⟩ := B; rw [e0, h]; ring))
  refine ⟨?_, w, hw, wx, wv, cw, B, ne⟩
  by_contra hm
  have so : SeesOpaque p v a ∨ SeesOpaque p v b := by
    by_contra no
    obtain ⟨na, nb⟩ := not_or.1 no
    obtain ⟨h, ih, hv1, -, A, -⟩ := fiveQuiet_hider hp H (Or.inl (H.low v hv.1 hv.2)) na
    obtain ⟨h', ih', hv2, -, A', -⟩ := fiveQuiet_hider hp H (Or.inl (H.low v hv.1 hv.2)) nb
    have n1 := sixGoalEndsMovingWide_noHider H cx cw ne B A hx
    have H' := fiveSettledRun_right H
    have n2 := sixGoalEndsMovingWide_noHider H' ((fiveEndlessRun_circ_swap H.lev.symm).1 cx) ((fiveEndlessRun_circ_swap H.lev.symm).1 cw) ne B A' hx.symm
    obtain ⟨v0, v1⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hv)
    have hh : h ≠ h' := fun e => by
      obtain ⟨t, t0, t1, e0, -⟩ := A
      obtain ⟨t', t0', t1', e0', -⟩ := A'
      rw [← e] at e0'
      nlinarith
    exact sixGoalCircle_five four (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hw) (fiveQuiet_inner.2 hv) ih ih' wx.symm xv n1.1.symm n2.1.symm wv n1.2.symm n2.2.symm hv1.symm hv2.symm hh
  rcases sixGoalUnseen_kind hχ hp H hs hv.1 hv.2 so hm with ⟨-, -, M⟩ | ⟨h, -⟩
  · exact out M.disc
  · exact out (le_of_eq h)

/-- **What a robot does that sees an end**: a short step, or from the circle to the circle. -/
theorem sixGoalEndsMovingWide_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ≠ a ∧ j ≠ b) (so : SeesOpaque p j a ∨ SeesOpaque p j b) :
    SixGoalInsideNear p j (step5 χ n m col τ s p j) ∨ (OnCirc (p a) (p b) (p j) ∧ (∀ k, k ≠ a → k ≠ b → k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) ∧ OnCirc (p a) (p b) (step5 χ n m col τ s p j)) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl (Or.inl hm)
  rcases sixGoalUnseen_kind hχ hp H hs hj.1 hj.2 so hm with ⟨-, -, M⟩ | ⟨h1, h2, -, h | h⟩
  · exact Or.inl (Or.inr M.short)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, h2, h.1⟩

/-- Three different elements `i`, `j`, `k` of a set of at most four, and an element `x` of it: `x` is one of the three, or every element is `x`, `i`, `j` or `k`. -/
theorem sixGoalEndsMovingWide_pick {S : Finset (Fin n)} (four : S.card ≤ 4) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hx : x ∈ S) :
    ∀ v ∈ S, v = x ∨ v = i ∨ v = j ∨ v = k ∨ (x = i ∨ x = j ∨ x = k) := fun v hv => by
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := no
  exact sixGoalCircle_five four hi hj hk hx hv ij ik n5.symm n2.symm jk n6.symm n3.symm n7.symm n4.symm n1.symm

/-- **No robot of a column of three has gone in the round before from the circle to the circle**, if it sees only the circle: it makes a short step. -/
theorem sixGoalEndsMovingWide_noPass (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hq : Function.Injective (step5 χ n m col τ s p)) (K : ∀ v, v ≠ a → v ≠ b → step5 χ n m col τ s p v 1 < p a 1) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card ≤ 4)
    (hx : x ≠ a ∧ x ≠ b) (hv : v ≠ a ∧ v ≠ b) (hz : z ≠ a ∧ z ≠ b) (vx : v ≠ x) (zx : z ≠ x) (vz : v ≠ z)
    (e1 : step5 χ n m col τ s p v 0 = step5 χ n m col τ s p x 0) (e2 : step5 χ n m col τ s p z 0 = step5 χ n m col τ s p x 0)
    (cx : OnCirc (p a) (p b) (p x)) (all : ∀ k, k ≠ a → k ≠ b → k ≠ x → SeesOpaque p x k → OnCirc (p a) (p b) (p k)) (cq : OnCirc (p a) (p b) (step5 χ n m col τ s p x)) : False := by
  -- nobody else of the column is on the circle after the round
  have twice : ∀ y, y ≠ a ∧ y ≠ b → y ≠ x → step5 χ n m col τ s p y 0 = step5 χ n m col τ s p x 0 → ¬ OnCirc (p a) (p b) (step5 χ n m col τ s p y) := fun y hy yx ey cy => by
    have c1 := cq
    rw [sixGoalInside_circIff H.lev.symm] at cy c1
    rw [ey] at cy
    have : (step5 χ n m col τ s p y 1 - step5 χ n m col τ s p x 1) * ((step5 χ n m col τ s p y 1 - p a 1) + (step5 χ n m col τ s p x 1 - p a 1)) = 0 := by linear_combination cy - c1
    have l1 := K y hy.1 hy.2
    have l2 := K x hx.1 hx.2
    exact yx (hq (P_ext ey (by linarith [(mul_eq_zero.1 this).resolve_right (by linarith)])))
  -- who is outside rests, who is in the disc is on the circle and makes a short step
  have rest : ∀ y, y ≠ a ∧ y ≠ b → ¬ InDisc (p a) (p b) (p y) → step5 χ n m col τ s p y = p y := fun y hy oy => (sixGoalEndsMovingWide_outRests hχ hp H hs four hx cx all hy oy).1
  have disc : ∀ y, y ≠ a ∧ y ≠ b → InDisc (p a) (p b) (p y) → OnCirc (p a) (p b) (p y) := fun y hy dy => by
    by_cases yx : y = x
    · rw [yx]; exact cx
    by_cases sy : SeesOpaque p x y
    · exact all y hy.1 hy.2 yx sy
    obtain ⟨w, wx, wy, B, sw⟩ := StageInside.nearest hp sy
    have hw := sixGoalEndsBothOne_betweenLow H hx hy B
    exact absurd (all w hw.1 hw.2 wx sw) (sixGoalReturns_between hp H (le_of_eq cx) dy (Ne.symm yx) B).2.2
  have sees : ∀ y, y ≠ a ∧ y ≠ b → OnCirc (p a) (p b) (p y) → SeesOpaque p y a := fun y hy cy => by
    by_contra h
    obtain ⟨w, wy, wa, B, sw⟩ := StageInside.nearest hp h
    have L := sixGoalReturns_between hp H (le_of_eq cy) (le_of_eq (circ_ends H.lev.symm).1) hy.1 B
    exact L.2.2 (disc w L.1 L.2.1)
  have near : ∀ y, y ≠ a ∧ y ≠ b → y ≠ x → step5 χ n m col τ s p y 0 = step5 χ n m col τ s p x 0 → SixGoalInsideNear p y (step5 χ n m col τ s p y) := fun y hy yx ey => by
    by_cases dy : InDisc (p a) (p b) (p y)
    · exact (sixGoalEndsMovingWide_kind hχ hp H hs hy (Or.inl (sees y hy (disc y hy dy)))).resolve_right fun h => twice y hy yx ey h.2.2
    · exact Or.inl (rest y hy dy)
  have same : p v 0 = p z 0 := by_contra fun ne => sixGoalEndsBothMove_apart (near v hv vx e1) (near z hz zx e2) ne (e1.trans e2.symm)
  -- two robots in one column: one is on the circle and the other outside, or both are outside
  have mixed : ∀ y y', y ≠ a ∧ y ≠ b → y' ≠ a ∧ y' ≠ b → y ≠ x → y' ≠ x → y ≠ y' → step5 χ n m col τ s p y 0 = step5 χ n m col τ s p x 0 → step5 χ n m col τ s p y' 0 = step5 χ n m col τ s p x 0 → p y 0 = p y' 0 → OnCirc (p a) (p b) (p y) → ¬ InDisc (p a) (p b) (p y') → False :=
    fun y y' hy hy' yx yx' yy ey ey' e cy oy' => by
      refine twice y hy yx ey ?_
      have r' := rest y' hy' oy'
      have : step5 χ n m col τ s p y = p y := by
        by_contra hm
        rcases sixGoalUnseen_kind hχ hp H hs hy.1 hy.2 (Or.inl (sees y hy cy)) hm with ⟨-, -, M⟩ | ⟨-, al, -⟩
        · exact M.ne (by rw [ey, ← ey', r', e])
        by_cases sy : SeesOpaque p y y'
        · exact oy' (le_of_eq (al y' hy'.1 hy'.2 (Ne.symm yy) sy))
        obtain ⟨w, wy, -, B, sw⟩ := StageInside.nearest hp sy
        have hw := sixGoalEndsBothOne_betweenLow H hy hy' B
        exact wy (sixGoalEndsBothOne_twice hp H hw hy (al w hw.1 hw.2 wy sw) cy (by obtain ⟨t, -, -, e0, -⟩ := B; rw [e0, e]; ring))
      rw [this]; exact cy
  by_cases dv : InDisc (p a) (p b) (p v) <;> by_cases dz : InDisc (p a) (p b) (p z)
  · exact vz (sixGoalEndsBothOne_twice hp H hv hz (disc v hv dv) (disc z hz dz) same)
  · exact mixed v z hv hz vx zx vz e1 e2 same (disc v hv dv) dz
  · exact mixed z v hz hv zx vx (Ne.symm vz) e2 e1 same.symm (disc z hz dz) dv
  · -- both outside, hidden from `x` by the same robot
    obtain ⟨-, w, hw, wx, wv, cw, B, nx⟩ := sixGoalEndsMovingWide_outRests (m := m) (col := col) (τ := τ) hχ hp H hs four hx cx all hv dv
    obtain ⟨-, w', hw', wx', wz', cw', B', -⟩ := sixGoalEndsMovingWide_outRests (m := m) (col := col) (τ := τ) hχ hp H hs four hx cx all hz dz
    have ww : w = w' := by
      by_contra ne
      exact sixGoalCircle_five four (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hw) (fiveQuiet_inner.2 hw') (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hz) wx.symm wx'.symm vx.symm zx.symm ne wv (fun h => dz (h ▸ le_of_eq cw)) (fun h => dv (h ▸ le_of_eq cw')) wz' vz
    subst ww
    obtain ⟨t, t0, t1, g0, g1⟩ := B
    obtain ⟨t', t0', t1', g0', g1'⟩ := B'
    have tt : t = t' := by
      have : (t - t') * (p v 0 - p x 0) = 0 := by rw [← same] at g0'; linear_combination g0' - g0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 nx.symm))
    subst tt
    exact vz (hp (P_ext same (by have : t * (p v 1 - p z 1) = 0 := by linear_combination g1' - g1
                                 linarith [(mul_eq_zero.1 this).resolve_left t0.ne'])))

/-- **Three of four robots that share a column after a round shared a column before it**, wherever the four are. -/
theorem sixGoalEndsMovingWide_before (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hq : Function.Injective (step5 χ n m col τ s p)) (K : ∀ v, v ≠ a → v ≠ b → step5 χ n m col τ s p v 1 < p a 1) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card = 4)
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (hk : k ∈ fiveQuietInner a b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e1 : step5 χ n m col τ s p i 0 = step5 χ n m col τ s p j 0) (e2 : step5 χ n m col τ s p j 0 = step5 χ n m col τ s p k 0) : p i 0 = p j 0 ∧ p j 0 = p k 0 := by
  -- who sees an end makes a short step
  have pass : ∀ x v z, x ∈ fiveQuietInner a b → v ∈ fiveQuietInner a b → z ∈ fiveQuietInner a b → v ≠ x → z ≠ x → v ≠ z → step5 χ n m col τ s p v 0 = step5 χ n m col τ s p x 0 → step5 χ n m col τ s p z 0 = step5 χ n m col τ s p x 0 →
      (SeesOpaque p x a ∨ SeesOpaque p x b) → SixGoalInsideNear p x (step5 χ n m col τ s p x) := fun x v z hx hv hz vx zx vz g1 g2 so => by
    refine (sixGoalEndsMovingWide_kind hχ hp H hs (fiveQuiet_inner.1 hx) so).resolve_right fun ⟨c1, c2, c3⟩ => ?_
    exact sixGoalEndsMovingWide_noPass hχ hp H hq K hs four.le (fiveQuiet_inner.1 hx) (fiveQuiet_inner.1 hv) (fiveQuiet_inner.1 hz) vx zx vz g1 g2 c1 c2 c3
  have pi := pass i j k hi hj hk ij.symm ik.symm jk e1.symm (e1.trans e2).symm
  have pj := pass j i k hj hi hk ij jk.symm ik e1 e2.symm
  have pk := pass k i j hk hi hj ik jk ij (e1.trans e2) e2
  have two : ∀ v w, SixGoalInsideNear p v (step5 χ n m col τ s p v) → SixGoalInsideNear p w (step5 χ n m col τ s p w) → step5 χ n m col τ s p v 0 = step5 χ n m col τ s p w 0 → p v 0 = p w 0 := fun v w nv nw h =>
    by_contra fun ne => sixGoalEndsBothMove_apart nv nw ne h
  -- who sees no end: the ends of its view are in two columns, and nobody else is in them
  have blind : ∀ x v z, x ∈ fiveQuietInner a b → v ∈ fiveQuietInner a b → z ∈ fiveQuietInner a b → v ≠ x → z ≠ x → v ≠ z → step5 χ n m col τ s p v 0 = step5 χ n m col τ s p z 0 → step5 χ n m col τ s p x ≠ p x →
      ¬ SeesOpaque p x a → ¬ SeesOpaque p x b → SixGoalInsideNear p v (step5 χ n m col τ s p v) → SixGoalInsideNear p z (step5 χ n m col τ s p z) → False := fun x v z hx hv hz vx zx vz g hm na nb nv nz => by
    obtain ⟨xa, xb⟩ := fiveQuiet_inner.1 hx
    obtain ⟨k, r, h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp H hs xa xb na nb hm
    have ck := T.ck
    have cr := T.cr
    have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ T.sk), fun e => nb (e ▸ T.sk)⟩
    have hr : r ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ T.sr), fun e => nb (e ▸ T.sr)⟩
    have kr : k ≠ r := fun e => by rw [e] at ck; linarith
    have hh : h ≠ h' := fun e => by have := T.ch; rw [e] at this; linarith [T.ch']
    rcases T.kind with e | ⟨up, -, low, -⟩
    · have ne : ∀ {v w : Fin n}, p v 1 < p w 1 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
      exact sixGoalCircle_five four.le hx hk hr (fiveQuiet_inner.2 T.nh.2) (fiveQuiet_inner.2 T.nh'.2) T.nk.symm T.nr.symm T.nh.1.symm T.nh'.1.symm kr (ne (by rw [← e]; exact T.lh)) (ne (by rw [← e]; exact T.lh')) (ne (by rw [← T.lev, ← e]; exact T.lh)) (ne (by rw [← T.lev, ← e]; exact T.lh')) hh
    have same := two v z nv nz g
    -- one of the two is an end of the view, and the other one is in its column
    have side : ∀ g y, g ∈ fiveQuietInner a b → y ∈ fiveQuietInner a b → g ≠ y → y ≠ x → p g 0 = p y 0 → (g = k ∨ g = r) → False := fun g y hg hy gy yx e hgk => by
      have ykr : y ≠ k ∧ y ≠ r := by
        rcases hgk with rfl | rfl
        · exact ⟨gy.symm, fun h => by rw [h] at e; linarith⟩
        · exact ⟨fun h => by rw [h] at e; linarith, gy.symm⟩
      have sy : SeesOpaque p x y := by
        by_contra ns
        obtain ⟨w, wx, wy, B, sw⟩ := StageInside.nearest hp ns
        have hw := fiveQuiet_inner.2 (sixGoalEndsBothOne_betweenLow H ⟨xa, xb⟩ (fiveQuiet_inner.1 hy) B)
        have wk : w ≠ k ∧ w ≠ r := by
          obtain ⟨t, t0, t1, e0, -⟩ := B
          have c1 := mul_pos t0 (sub_pos.2 ck)
          have c2 := mul_pos t0 (sub_pos.2 cr)
          have c3 := mul_pos (sub_pos.2 t1) (sub_pos.2 ck)
          have c4 := mul_pos (sub_pos.2 t1) (sub_pos.2 cr)
          constructor <;> intro h <;> rw [h] at e0 <;> rcases hgk with rfl | rfl <;> rw [← e] at e0 <;> nlinarith
        exact sixGoalCircle_five four.le hx hk hr hy hw T.nk.symm T.nr.symm yx.symm wx.symm kr ykr.1.symm wk.1.symm ykr.2.symm wk.2.symm wy.symm
      have l := low y yx sy ykr.1 ykr.2
      rcases hgk with rfl | rfl
      · rcases T.outk y yx sy with h | ⟨-, h⟩ <;> linarith
      · rcases T.outr y yx sy with h | ⟨-, h⟩ <;> [linarith; linarith [T.lev]]
    by_cases c1 : v = k ∨ v = r
    · exact side v z hv hz vz zx same c1
    by_cases c2 : z = k ∨ z = r
    · exact side z v hz hv vz.symm vx same.symm c2
    push Not at c1 c2
    exact sixGoalCircle_five four.le hx hk hr hv hz T.nk.symm T.nr.symm vx.symm zx.symm kr c1.1.symm c2.1.symm c1.2.symm c2.2.symm vz
  -- at most one of the three sees neither end and moves
  have bn : ∀ x, x ∈ fiveQuietInner a b → SixGoalInsideNear p x (step5 χ n m col τ s p x) ∨ (step5 χ n m col τ s p x ≠ p x ∧ ¬ SeesOpaque p x a ∧ ¬ SeesOpaque p x b) ∨ SeesOpaque p x a ∨ SeesOpaque p x b := fun x _ => by
    by_cases hm : step5 χ n m col τ s p x = p x
    · exact Or.inl (Or.inl hm)
    by_cases so : SeesOpaque p x a ∨ SeesOpaque p x b
    · exact Or.inr (Or.inr so)
    · exact Or.inr (Or.inl ⟨hm, not_or.1 so⟩)
  have one : ∀ x z, x ∈ fiveQuietInner a b → z ∈ fiveQuietInner a b → z ≠ x → ¬ SeesOpaque p x a → ¬ SeesOpaque p x b → SeesOpaque p z a ∨ SeesOpaque p z b := fun x z hx hz zx na nb => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact zx (sixGoalEndsMovingWide_oneBlind H hp four (fiveQuiet_inner.1 hz) (fiveQuiet_inner.1 hx) n1 n2 na nb)
  have ni : SixGoalInsideNear p i (step5 χ n m col τ s p i) := by
    rcases bn i hi with h | ⟨hm, na, nb⟩ | h
    exacts [h, (blind i j k hi hj hk ij.symm ik.symm jk e2 hm na nb (pj (one i j hi hj ij.symm na nb)) (pk (one i k hi hk ik.symm na nb))).elim, pi h]
  have nj : SixGoalInsideNear p j (step5 χ n m col τ s p j) := by
    rcases bn j hj with h | ⟨hm, na, nb⟩ | h
    exacts [h, (blind j i k hj hi hk ij jk.symm ik (e1.trans e2) hm na nb ni (pk (one j k hj hk jk.symm na nb))).elim, pj h]
  have nk : SixGoalInsideNear p k (step5 χ n m col τ s p k) := by
    rcases bn k hk with h | ⟨hm, na, nb⟩ | h
    exacts [h, (blind k i j hk hi hj ik jk ij e1 hm na nb ni nj).elim, pk h]
  exact ⟨two i j ni nj e1, two j k nj nk e2⟩

end Before


/-! ## One round, as facts about columns and depths -/

section Facts

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o D : ℝ} {X E X' E' : Fin n → ℝ} {I : Fin n → Prop} {e f i j k u v w x y z : Fin n}

/-- `pair_mid` with the exact direction: a robot strictly inside that moves by sight does not come nearer to the column of `e`, or it is not nearer to `e` than to `f`. -/
theorem sixGoalEndsMovingWide_dir (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {j : Fin n} (je : j ≠ e) (jf : j ≠ f) (h : SeesOpaque p j e ∨ SeesOpaque p j f) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ Cap (p e) (p f) (p j) ∧
      (Rim (p e) (p f) (p j) ∨ o * p e 0 - o * p j 0 ≤ o * p e 0 - o * step5 χ n m col τ s p j 0 ∨
        2 * (o * p j 0) ≤ o * p e 0 + o * p f 0)) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have G := H.flip (hs j)
  have v : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  have os := (sg_mul (hs j) H.ho).2
  have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq G v e1 k0 k1 kk
  clear hqd
  have hx : o * step5 χ n m col τ s p j 0 = o * s j * rule5By χ (q j) (globalView col q j) 0 := by
    rw [e1, flip_zero', mul_assoc]
  rcases G.ho with h1 | h1
  · have g0 : ∀ k, o * p k 0 = q k 0 := fun k => by rw [k0, ← os, h1, one_mul]
    have hab : q f 0 < q e 0 := by have := G.lt; rw [h1] at this; linarith
    rcases mid_frame (col := col) hχ hq (i := j) G.lev hab (fun k kf ke => by
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨by rw [G.lev]; exact G.low k ke kf, by linarith [a1.1], by linarith [a1.2]⟩) jf je
      (h.symm.imp (v f).2 (v e).2) with M | ⟨m1, m2, m3, m4⟩
    · left; rw [e1, M]; exact kk
    refine Or.inr ⟨(v e).1 m2, (v f).1 m1, ?_, ?_⟩
    · have := (inDisc_iff hab).1 m3
      rw [cap_sign H.ho, g0, g0, g0, ← k1, ← k1, ← G.lev]; linarith
    · rw [hx, h1, one_mul, g0, g0, g0]
      rcases m4 with m4 | ⟨δ, d0, d1, d2⟩
      · left
        have := (onCirc_iff hab).1 m4
        rw [k0, k0, k0, k1, k1, H.lev] at this
        unfold Rim
        calc _ = _ := this
          _ = s j * s j * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by ring
          _ = _ := by rw [ss, one_mul]
      · right
        have a1 := G.strict je jf
        rw [h1] at a1
        have a2 := d1 e (by intro h; rw [h] at a1; exact lt_irrefl _ a1.2)
        rw [abs_of_pos (by linarith [a1.2])] at a2
        unfold inward midX at d2
        split_ifs at d2 with g
        · left; linarith
        · right; linarith
  · have g0 : ∀ k, o * p k 0 = -q k 0 := fun k => by rw [k0, ← os, h1]; ring
    have hab : q e 0 < q f 0 := by have := G.lt; rw [h1] at this; linarith
    rcases mid_frame (col := col) hχ hq (i := j) G.lev.symm hab (fun k ke kf => by
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨G.low k ke kf, by linarith [a1.2], by linarith [a1.1]⟩) je jf
      (h.imp (v e).2 (v f).2) with M | ⟨m1, m2, m3, m4⟩
    · left; rw [e1, M]; exact kk
    refine Or.inr ⟨(v e).1 m1, (v f).1 m2, ?_, ?_⟩
    · have := (inDisc_iff hab).1 m3
      rw [cap_sign H.ho, g0, g0, g0, ← k1, ← k1]; linarith
    · rw [hx, h1, g0, g0, g0]
      rcases m4 with m4 | ⟨δ, d0, d1, d2⟩
      · left
        have := (onCirc_iff hab).1 m4
        rw [k0, k0, k0, k1, k1] at this
        unfold Rim
        calc _ = _ := this
          _ = s j * s j * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by ring
          _ = _ := by rw [ss, one_mul]
      · right
        have a1 := G.strict je jf
        rw [h1] at a1
        have a2 := d1 e (by intro h; rw [h] at a1; exact lt_irrefl _ a1.2)
        rw [abs_of_neg (by linarith [a1.2])] at a2
        unfold inward midX at d2
        split_ifs at d2 with g
        · right; linarith
        · left; linarith

/-- The distance of a robot to the column of the end `e`, from the side `o`. -/
def sixGoalEndsMovingWideCol (o : ℝ) (p : Config n) (e v : Fin n) : ℝ := o * p e 0 - o * p v 0

/-- The depth of a robot below the end `e`. -/
def sixGoalEndsMovingWideDep (p : Config n) (e v : Fin n) : ℝ := p e 1 - p v 1

theorem sixGoalEndsMovingWide_abs (ho : o = 1 ∨ o = -1) (c x y : ℝ) : |(c - o * x) - (c - o * y)| = |x - y| := by
  rcases ho with rfl | rfl
  · rw [show c - 1 * x - (c - 1 * y) = -(x - y) by ring, abs_neg]
  · congr 1; ring

theorem sixGoalEndsMovingWide_colEq (ho : o = 1 ∨ o = -1) : sixGoalEndsMovingWideCol o p e v = sixGoalEndsMovingWideCol o p e w ↔ p v 0 = p w 0 := by
  unfold sixGoalEndsMovingWideCol
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem sixGoalEndsMovingWide_disc {Y : P} (ho : o = 1 ∨ o = -1) (lev : p f 1 = p e 1) : InDisc (p e) (p f) Y ↔ (p e 1 - Y 1) ^ 2 ≤ (o * p e 0 - o * Y 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * Y 0)) := by
  rw [sixGoalInside_discIff lev.symm]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> nlinarith

theorem sixGoalEndsMovingWide_circ {Y : P} (ho : o = 1 ∨ o = -1) (lev : p f 1 = p e 1) : OnCirc (p e) (p f) Y ↔ (p e 1 - Y 1) ^ 2 = (o * p e 0 - o * Y 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * Y 0)) := by
  rw [sixGoalInside_circIff lev.symm]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- **What a robot `v` does that sees an end and moves**: `X`, `E` are the columns and depths before the round and `X'`, `E'` after it, `D` is the distance of the ends, `I` says who is between them.
It was strictly inside; the step is short; it goes to the middle and down; it ends on the circle, or it sinks by less than a third of the way to each other column, over a robot of its column or between two robots of its level. -/
structure SixGoalEndsMovingWideSight (D : ℝ) (X E X' E' : Fin n → ℝ) (I : Fin n → Prop) (v : Fin n) : Prop where
  nc : E v ^ 2 ≠ X v * (D - X v)
  near : ∀ w, I w → X w ≠ X v → 3 * |X' v - X v| < |X w - X v|
  ne : X' v ≠ X v
  dir : 2 * X v < D → X v ≤ X' v
  down : E v < E' v
  kind : E' v ^ 2 = X' v * (D - X' v) ∨ ((∀ w, I w → X w ≠ X v → 3 * (E' v - E v) < |X w - X v|) ∧ ((∃ w, I w ∧ X w = X v ∧ E v < E w ∧ E' v < E w) ∨ ∃ k l, I k ∧ I l ∧ E k = E v ∧ E l = E v ∧ X k < X v ∧ X v < X l))

theorem sixGoalEndsMovingWide_sight (R : SixGoalEveryStartRound χ col τ s o p q e f) (ins : ∃ v, SixGoalReturnsLoose p e f v) (D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)) (irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v))
    (hx : x ≠ e ∧ x ≠ f) (so : SeesOpaque p x e ∨ SeesOpaque p x f) (hm : q x ≠ p x) :
    SixGoalEndsMovingWideSight (sixGoalEndsMovingWideCol o p e f) (sixGoalEndsMovingWideCol o p e) (sixGoalEndsMovingWideDep p e) (fun v => o * p e 0 - o * q v 0) (fun v => p e 1 - q v 1) (fun v => v ≠ e ∧ v ≠ f) x ∧ (OnCirc (p e) (p f) (q x) → ¬ FiveSingleBlindRat (p e) (p f) (q x)) := by
  have H := R.old
  have ho := H.ho
  obtain ⟨v, hv⟩ := ins
  obtain ⟨h1, h2, M⟩ := (R.quiet hv hx.1 hx.2 so).resolve_left hm
  have nc : ¬ OnCirc (p e) (p f) (p x) := fun hC => by
    obtain ⟨-, -, -, -, u, -, hu, -, ou, -⟩ := (R.irr hv hx.1 hx.2 ⟨hC, irr x hx.1 hx.2 hC⟩ so).resolve_left hm
    exact ou (D u hu.1 hu.2)
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  have dr := fiveSettledRun_drop R.ch R.inj R.old R.sg hx.1 hx.2 so nc hm'
  have dr2 := (sixGoalEndsMovingWide_dir (m := m) (col := col) (τ := τ) R.ch R.inj R.old R.sg hx.1 hx.2 so).resolve_left hm'
  rw [← R.at' x] at dr dr2
  have ab := sixGoalEndsMovingWide_abs ho
  have cE := fun v w => sixGoalEndsMovingWide_colEq (p := p) (e := e) (v := v) (w := w) ho
  have low := H.low x hx.1 hx.2
  have inn : ∀ v, p v 1 < p e 1 → v ≠ e ∧ v ≠ f := fun v h => ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => by rw [h', H.lev] at h; exact lt_irrefl _ h⟩
  have kd : (p e 1 - q x 1 = p e 1 - q x 1) ∧ q x 1 < p x 1 ∧ (OnCirc (p e) (p f) (q x) ∨ (FiveQuietReason p x ∧ ∀ v, v ≠ x → SeesOpaque p x v → p v 0 = p x 0 → p v 1 < p x 1 → p v 1 < q x 1)) := by
    rcases M.kind with ⟨-, a, b⟩ | ⟨h, -⟩
    · exact ⟨rfl, a, b⟩
    · exact absurd h nc
  refine ⟨⟨fun h => nc ((sixGoalEndsMovingWide_circ ho H.lev).2 h), fun w _ hw => ?_, fun h => M.ne ?_, fun h => ?_, ?_, ?_⟩, M.rat⟩
  · have := M.short w fun h => hw ((cE _ _).2 h)
    unfold sixGoalEndsMovingWideCol
    rw [ab, ab]; linarith
  · unfold sixGoalEndsMovingWideCol at h
    rcases ho with rfl | rfl <;> linarith
  · unfold sixGoalEndsMovingWideCol at h ⊢
    rcases dr2.2.2.2 with h' | h' | h'
    · exact absurd ((sixGoalInside_circIff H.lev.symm).2 (by unfold Rim at h'; linarith)) nc
    · exact h'
    · linarith
  · show p e 1 - p x 1 < p e 1 - q x 1
    linarith [kd.2.1]
  · rcases dr with ⟨h, -⟩ | ⟨re, -, dr⟩
    · exact Or.inl ((sixGoalEndsMovingWide_circ ho H.lev).1 h)
    rcases kd.2.2 with h | ⟨-, ab'⟩
    · exact Or.inl ((sixGoalEndsMovingWide_circ ho H.lev).1 h)
    refine Or.inr ⟨fun w _ hw => ?_, ?_⟩
    · have := dr w fun h => hw ((cE _ _).2 h)
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep
      rw [ab]; linarith
    rcases re with ⟨w, wx, sw, w0, w1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
    · refine Or.inl ⟨w, inn w (w1.trans low), (cE _ _).2 w0, ?_, ?_⟩
      · unfold sixGoalEndsMovingWideDep; linarith
      · unfold sixGoalEndsMovingWideDep; linarith [ab' w wx sw w0 w1]
    · have hk := inn k (by rw [k1]; exact low)
      have hl := inn l (by rw [l1]; exact low)
      right
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep
      rcases ho with rfl | rfl
      · exact ⟨l, k, hl, hk, by rw [l1], by rw [k1], by linarith, by linarith⟩
      · exact ⟨k, l, hk, hl, by rw [k1], by rw [l1], by linarith, by linarith⟩

/-- **What a robot `x` does that sees neither end and moves**: `k` and `r` are the ends of its view, on one level that is higher than `x`; nobody else is in the column of `r`, and who is beyond it is not lower than `r`; some robot `g` strictly inside is on the side of `e` of it.
It lands in the disc over `k`, `r`, or it sinks over a robot of its column; the step is short, or all robots see an end after it (`N`) and it ends in the disc. -/
structure SixGoalEndsMovingWideBlind (D : ℝ) (X E X' E' : Fin n → ℝ) (I : Fin n → Prop) (N : Prop) (x k r : Fin n) : Prop where
  ki : I k
  ri : I r
  ck : X k < X x
  cr : X x < X r
  lev : E k = E r
  up : E r < E x
  dn : E r < E' x
  only : ∀ v, I v → X v = X r → v = r
  far : ∀ v, I v → X r < X v → E v ≤ E r
  hid : ∃ g, I g ∧ g ≠ x ∧ X g < X x ∧ E g ^ 2 ≠ X g * (D - X g)
  disc : (E x - E r) ^ 2 ≤ (X x - X k) * (X r - X x)
  land : (E' x - E r) ^ 2 ≤ (X' x - X k) * (X r - X' x) ∨ ((∃ w, I w ∧ w ≠ x ∧ X w = X x) ∧ (∀ w, I w → X w ≠ X x → 3 * |X' x - X x| < |X w - X x| ∧ 3 * (E' x - E x) < |X w - X x|) ∧ (2 * X x < X k + X r → X x ≤ X' x))
  kind : (∀ w, I w → X w ≠ X x → 3 * |X' x - X x| < |X w - X x|) ∨ (N ∧ (E' x - E r) ^ 2 ≤ (X' x - X k) * (X r - X' x) ∧ E' x ^ 2 ≤ X' x * (D - X' x))

theorem sixGoalEndsMovingWide_blind (R : SixGoalEveryStartRound χ col τ s o p q e f) (four : (fiveQuietInner e f).card = 4) (D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v))
    (hx : x ≠ e ∧ x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : q x ≠ p x) {N : Prop} (hN : ∀ k r h h', SixGoalInsideMovesLong o p e f x k r h h' (q x) → N) :
    ∃ k r, SixGoalEndsMovingWideBlind (sixGoalEndsMovingWideCol o p e f) (sixGoalEndsMovingWideCol o p e) (sixGoalEndsMovingWideDep p e) (fun v => o * p e 0 - o * q v 0) (fun v => p e 1 - q v 1) (fun v => v ≠ e ∧ v ≠ f) N x k r ∧
      (OnCirc (p e) (p f) (q x) → ¬ FiveSingleBlindRat (p e) (p f) (q x)) := by
  have H := R.old
  have ho := H.ho
  have low := R.new.low x hx.1 hx.2
  rw [R.ee] at low
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  obtain ⟨k, r, h, h', Q⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) R.ch R.inj H four.le R.sg (D x hx.1 hx.2) hx.1 hx.2 na nb hm' (by rw [← R.at' x]; exact low)
  rw [← R.at' x] at Q
  have T := Q.T
  have xk := T.nk
  have xr := T.nr
  have ck := T.ck
  have cr := T.cr
  have kr : k ≠ r := fun h => by rw [h] at ck; linarith
  have five : ∀ v w, (v ≠ e ∧ v ≠ f) → (w ≠ e ∧ w ≠ f) → v ≠ x → w ≠ x → v ≠ k → v ≠ r → w ≠ k → w ≠ r → v ≠ w → False := fun v w hv hw a1 a2 a3 a4 a5 a6 a7 =>
    sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hw) xk.symm xr.symm a1.symm a2.symm kr a3.symm a5.symm a4.symm a6.symm a7
  have inn : ∀ v, SeesOpaque p x v → v ≠ e ∧ v ≠ f := fun v sv => ⟨fun h => na (h ▸ sv), fun h => nb (h ▸ sv)⟩
  have xne : ∀ {v}, p v 0 ≠ p x 0 → v ≠ x := fun h h' => h (by rw [h'])
  -- the same view, with the landing
  have V : ∃ k' l', SixGoalEndsEpochsView p x k' l' (q x) := by
    obtain ⟨n1, n2⟩ := mid_not_outer H hx.1 hx.2
    rw [R.at' x]
    rcases ho with rfl | rfl
    · exact sixGoalEndsEpochs_view R.ch R.inj R.sg n1 n2 ⟨r, xr, T.sr, by linarith⟩ ⟨k, xk, T.sk, by linarith⟩ ⟨k, xk, T.sk, Q.up⟩ hm'
    · exact sixGoalEndsEpochs_view R.ch R.inj R.sg n1 n2 ⟨k, xk, T.sk, by linarith⟩ ⟨r, xr, T.sr, by linarith⟩ ⟨k, xk, T.sk, Q.up⟩ hm'
  obtain ⟨k', l', V⟩ := V
  have ck' := V.ck
  have cl' := V.cl
  have k'x : k' ≠ x := xne ck'.ne
  have l'x : l' ≠ x := xne cl'.ne'
  have kl' : k' ≠ l' := fun h => by rw [h] at ck'; linarith
  have mk : k' = k ∨ k' = r := by
    by_contra no
    push Not at no
    have l1 := Q.low k' k'x V.sk no.1 no.2
    have l2 : l' ≠ k ∧ l' ≠ r := ⟨fun h => by have := V.lev; rw [h] at this; linarith, fun h => by have := V.lev; rw [h] at this; linarith [T.lev]⟩
    exact five k' l' (inn _ V.sk) (inn _ V.sl) k'x l'x no.1 no.2 l2.1 l2.2 kl'
  have ml : l' = k ∨ l' = r := by
    by_contra no
    push Not at no
    have l1 := Q.low l' l'x V.sl no.1 no.2
    rcases mk with h | h <;> (have := V.lev; rw [h] at this; linarith [T.lev])
  have lk : p k' 1 = p k 1 := by rcases mk with h | h <;> rw [h]; exact T.lev.symm
  have discQ : ∀ Y : P, (InDisc (p k') (p l') Y ∨ InDisc (p k) (p r) Y) → (p e 1 - Y 1 - (p e 1 - p r 1)) ^ 2 ≤ ((o * p e 0 - o * Y 0) - (o * p e 0 - o * p k 0)) * ((o * p e 0 - o * p r 0) - (o * p e 0 - o * Y 0)) := fun Y hY => by
    have key : (Y 0 - p k 0) * (Y 0 - p r 0) + (Y 1 - p k 1) ^ 2 ≤ 0 := by
      rcases hY with hY | hY
      · rw [sixGoalInside_discIff V.lev, lk] at hY
        rcases mk with h1 | h1 <;> rcases ml with h2 | h2
        · exact absurd (h1.trans h2.symm) kl'
        · rw [h1, h2] at hY; exact hY
        · rw [h1, h2] at hY; linarith
        · exact absurd (h1.trans h2.symm) kl'
      · exact (sixGoalInside_discIff T.lev).1 hY
    rw [T.lev] at key
    rcases ho with rfl | rfl <;> nlinarith
  have cE := fun v w => sixGoalEndsMovingWide_colEq (p := p) (e := e) (v := v) (w := w) ho
  have ab := sixGoalEndsMovingWide_abs ho
  -- who hides `v` from `x`
  have hides : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → v ≠ k → v ≠ r → ¬ SeesOpaque p x v → StageInside.Between p x k v ∨ StageInside.Between p x r v := fun v hv v1 v2 v3 ns => by
    obtain ⟨w, wx, wv, B, sw⟩ := StageInside.nearest R.inj ns
    by_contra no
    push Not at no
    exact five w v (inn w sw) hv wx v1 (fun h => no.1 (h ▸ B)) (fun h => no.2 (h ▸ B)) v2 v3 wv
  have L0 : InDisc (p k') (p l') (q x) ∨ ((∃ v, v ≠ x ∧ SeesOpaque p x v ∧ p v 0 = p x 0 ∧ p v 1 < p x 1) ∧ SixGoalEndsEpochsSink p x k' l' (q x)) := by
    rcases V.kind with h | ⟨h1, -, h | h | ⟨v, w, sv, sw, v1, w1, v0, w0⟩⟩
    · exact absurd Q.up (by rw [h, lk]; exact lt_irrefl _)
    · exact Or.inl h
    · exact (V.sink h1 h).imp id fun S => ⟨h, S⟩
    · exfalso
      have up := Q.up
      have lv := T.lev
      exact five v w (inn v sv) (inn w sw) (xne v0.ne) (xne w0.ne') (fun h => by rw [h] at v1; linarith) (fun h => by rw [h] at v1; linarith) (fun h => by rw [h] at w1; linarith) (fun h => by rw [h] at w1; linarith) (fun h => by rw [h] at v0; linarith)
  refine ⟨k, r, ⟨Q.ki, Q.ri, ?_, ?_, ?_, ?_, ?_, fun v hv c => ?_, fun v hv c => ?_, ⟨h, T.nh.2, T.nh.1, ?_, fun hc => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · unfold sixGoalEndsMovingWideCol; linarith
  · unfold sixGoalEndsMovingWideCol; linarith
  · unfold sixGoalEndsMovingWideDep; rw [T.lev]
  · unfold sixGoalEndsMovingWideDep; linarith [Q.up, T.lev]
  · unfold sixGoalEndsMovingWideDep; linarith [Q.dn, T.lev]
  · by_contra vr
    have c0 := (cE v r).1 c
    have vx : v ≠ x := fun h => by rw [h] at c0; rw [c0] at cr; exact lt_irrefl _ cr
    have vk : v ≠ k := fun h => by rw [h] at c0; rw [c0] at ck; linarith
    have sv : SeesOpaque p x v := by
      by_contra ns
      rcases hides v hv vx vk vr ns with ⟨t, t0, t1, e0, -⟩ | ⟨t, t0, t1, e0, -⟩
      · rw [c0] at e0
        have h1 : o * p k 0 = o * p x 0 + t * (o * p r 0 - o * p x 0) := by rw [e0]; ring
        nlinarith
      · rw [c0] at e0
        have h1 : o * p r 0 = o * p x 0 + t * (o * p r 0 - o * p x 0) := by linear_combination o * e0
        nlinarith
    have l1 := Q.low v vx sv vk vr
    rcases T.outr v vx sv with h1 | ⟨-, h1⟩
    · rw [c0] at h1; exact lt_irrefl _ h1
    · linarith [T.lev]
  · unfold sixGoalEndsMovingWideCol at c
    have vr : v ≠ r := fun h => by rw [h] at c; exact lt_irrefl _ c
    have vx : v ≠ x := fun h => by rw [h] at c; linarith
    have vk : v ≠ k := fun h => by rw [h] at c; linarith
    unfold sixGoalEndsMovingWideDep
    by_cases sv : SeesOpaque p x v
    · exfalso
      rcases T.outr v vx sv with h1 | ⟨h1, -⟩
      · linarith
      · rw [h1] at c; exact lt_irrefl _ c
    rcases hides v hv vx vk vr sv with ⟨t, t0, t1, e0, -⟩ | ⟨t, t0, t1, -, e1⟩
    · have h1 : o * p k 0 = o * p x 0 + t * (o * p v 0 - o * p x 0) := by rw [e0]; ring
      nlinarith
    · have up := Q.up
      rw [T.lev] at up
      nlinarith
  · unfold sixGoalEndsMovingWideCol; linarith [T.ch]
  · exact Q.lh.2.2 ((sixGoalEndsMovingWide_circ ho H.lev).2 hc)
  · exact discQ (p x) (Or.inr Q.disc)
  · rcases L0 with h | ⟨⟨v, vx, sv, v0, -⟩, S⟩
    · exact Or.inl (discQ (q x) (Or.inl h))
    refine Or.inr ⟨⟨v, inn v sv, vx, (cE v x).2 v0⟩, fun w _ hw => ?_, fun h => ?_⟩
    · have w0 : p w 0 ≠ p x 0 := fun h => hw ((cE w x).2 h)
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep
      rw [ab, ab]
      exact ⟨S.wide w w0, by linarith [S.deep w w0]⟩
    · unfold sixGoalEndsMovingWideCol at h ⊢
      have sm : p k' 0 + p l' 0 = p k 0 + p r 0 := by
        rcases mk with h1 | h1 <;> rcases ml with h2 | h2
        · exact absurd (h1.trans h2.symm) kl'
        · rw [h1, h2]
        · rw [h1, h2]; ring
        · exact absurd (h1.trans h2.symm) kl'
      rcases ho with rfl | rfl
      · linarith [S.right (by linarith)]
      · linarith [S.left (by linarith)]
  · by_cases nv : SixGoalInsideNear p x (q x)
    · refine Or.inl fun w _ hw => ?_
      have := nv.resolve_left hm w fun h => hw ((cE w x).2 h)
      unfold sixGoalEndsMovingWideCol
      rw [ab, ab]; linarith
    · have G := Q.long hx hm nv
      exact Or.inr ⟨hN _ _ _ _ G, discQ (q x) (Or.inr (le_of_eq G.cX)), (sixGoalEndsMovingWide_disc ho H.lev).1 (G.inside H four (D x hx.1 hx.2)).1⟩
  · by_cases nv : SixGoalInsideNear p x (q x)
    · rcases Q.kind with g | ⟨g1, g2, g3⟩
      · exact fun h1 h2 => g.2.1 ⟨h1, h2⟩
      · exact fun h1 => absurd h1 ((SixGoalInsideMovesLong.mk hx Q.ki Q.ri Q.T.nk Q.T.nr Q.T.nh.1 Q.T.nh'.1 Q.T.nh.2 Q.T.nh'.2 Q.T.ck Q.T.cr Q.T.lev Q.up Q.T.sh Q.T.sh' Q.T.ch Q.T.ch' Q.T.B Q.T.B' g3 Q.low g1 g2 Q.dn hm).inside H four (D x hx.1 hx.2)).2
    · exact fun h1 => absurd h1 ((Q.long hx hm nv).inside H four (D x hx.1 hx.2)).2

end Facts


/-! ## The numbers -/

section Numbers

variable {W t u d D k r c v w z P S x δ l Y : ℝ}

/-- The numbers of the state: `W` was the distance of the ends before the way out and `D` is it after it; the three robots were in the column at distance `t` from the end that rests, at depth at most `d`, and the fourth at distance `u`. -/
structure SixGoalEndsMovingWideNum (W t u d D : ℝ) : Prop where
  u0 : 0 < u
  ut : u < t
  tW : t ≤ W
  d0 : 0 ≤ d
  dt : d ^ 2 ≤ 3 * W * t
  dw : d ^ 2 ≤ 3 * W * (W - t)
  far : 6 * W ≤ D
  alt : 6 * W + 5 * d ≤ D ∨ d ^ 2 ≤ t * (W - t)

/-- **A landing over two level robots at the distances `k` and `r`**, at depth `P`: if `P² ≤ k (D - r)`, every place of the disc over them is in the disc over the ends. -/
theorem sixGoalEndsMovingWide_overReal (k0 : 0 ≤ k) (kc : k ≤ c) (cr : c ≤ r) (rD : r ≤ D) (hP : P ^ 2 ≤ k * (D - r)) (hS : S ^ 2 ≤ (c - k) * (r - c)) : (P + S) ^ 2 ≤ c * (D - c) := by
  have a0 : 0 ≤ k * (r - c) := mul_nonneg k0 (by linarith)
  have b0 : 0 ≤ (c - k) * (D - r) := mul_nonneg (by linarith) (by linarith)
  have h : 2 * (P * S) ≤ k * (r - c) + (c - k) * (D - r) := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have : P ^ 2 * S ^ 2 ≤ k * (D - r) * ((c - k) * (r - c)) := mul_le_mul hP hS (sq_nonneg _) (mul_nonneg k0 (by linarith))
    nlinarith [sq_nonneg (k * (r - c) - (c - k) * (D - r))]
  nlinarith

namespace SixGoalEndsMovingWideNum

variable (N : SixGoalEndsMovingWideNum W t u d D)
include N

theorem level : (d + 52 / 81 * (t - u)) ^ 2 ≤ t * (D - (u + 172 / 81 * (t - u))) := by
  have t0 := N.u0.trans N.ut
  have h1 : (d + 52 / 81 * (t - u)) ^ 2 ≤ (d + 52 / 81 * t) ^ 2 := pow_le_pow_left₀ (by linarith [N.d0, N.ut]) (by linarith [N.u0]) 2
  have h2 : t * (D - 172 / 81 * t) ≤ t * (D - (u + 172 / 81 * (t - u))) := mul_le_mul_of_nonneg_left (by linarith [N.u0]) t0.le
  refine h1.trans (le_trans ?_ h2)
  rcases N.alt with h | h
  · nlinarith [N.dt, mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_nonneg t0.le (sub_nonneg.2 h), mul_nonneg t0.le N.d0]
  · nlinarith [sq_nonneg (d - t), mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_nonneg t0.le (sub_nonneg.2 N.far), mul_pos t0 t0]

/-- A short step over the fourth robot on the circle. -/
theorem short (hc : t ≤ c) (c2 : 2 * c ≤ D) (Yu : u ≤ Y) (Yc : Y ≤ c) (cr : c ≤ r) (hr : r ≤ u + 172 / 81 * (t - u)) (P0 : 0 ≤ P) (hP : P ≤ d + 52 / 81 * (t - u)) (S0 : 0 ≤ S) (hS : S ^ 2 ≤ (c - Y) * (r - c)) : (P + S) ^ 2 ≤ c * (D - c) := by
  have t0 := N.u0.trans N.ut
  have hS' : S ≤ 86 / 81 * (t - u) := by
    refine le_of_sq_le_sq (hS.trans ?_) (by linarith [N.ut])
    have : (r - Y) ^ 2 ≤ (172 / 81 * (t - u)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg ((c - Y) - (r - c))]
  have h1 : (P + S) ^ 2 ≤ (d + 138 / 81 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [N.u0]) 2
  have h2 : t * (D - t) ≤ c * (D - c) := by nlinarith
  refine h1.trans (le_trans ?_ h2)
  rcases N.alt with h | h
  · by_cases h3 : 2 * t ≤ W
    · nlinarith [N.dt, mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_nonneg t0.le (sub_nonneg.2 h), mul_nonneg t0.le N.d0, mul_nonneg t0.le (sub_nonneg.2 h3)]
    · push Not at h3
      nlinarith [N.dw, mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_nonneg t0.le (sub_nonneg.2 h), mul_nonneg t0.le N.d0, mul_nonneg t0.le (sub_nonneg.2 h3.le), mul_nonneg (sub_nonneg.2 N.tW) (sub_nonneg.2 h3.le), sq_nonneg (t - 3 / 4 * W)]
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_nonneg t0.le (sub_nonneg.2 N.far), sq_nonneg (d - (W - t)), sq_nonneg (d - 2 / 5 * t), sq_nonneg (d - t / 2)]

/-- A robot between two robots of its level, the fourth robot on the circle and another one, sinks by `δ`. -/
theorem flank (Yt : Y ≤ t) (hl : l ≤ u + 688 / 243 * (t - u)) (hP : P ^ 2 = Y * (D - Y)) (δ0 : 0 ≤ δ) (h1 : 3 * δ ≤ z - Y) (h2 : 3 * δ ≤ l - z) (zc : z ≤ c) (cl : c ≤ l) : (P + δ) ^ 2 ≤ c * (D - c) := by
  have t0 := N.u0.trans N.ut
  have D0 : 0 < D := by linarith [N.far, N.tW]
  have hY : 6 * Y ≤ D := by linarith [N.far, N.tW]
  have hl' : 243 * 6 * l ≤ 688 * D := by linarith [N.far, N.tW, N.u0]
  have hP' : P ≤ 3 / 8 * D := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hP]
    nlinarith [mul_nonneg (sub_nonneg.2 hY) (show 0 ≤ 5 * D - 6 * Y by linarith)]
  have hz : z * (D - z) ≤ c * (D - c) := by nlinarith
  refine le_trans ?_ hz
  have a : P * δ ≤ 3 / 8 * D * δ := mul_le_mul_of_nonneg_right hP' δ0
  have b : 3 * δ * (D - z - Y) ≤ (z - Y) * (D - z - Y) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have e : δ * (3 / 4 * D + δ) ≤ δ * (3 * (D - z - Y)) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith

omit N in
/-- `S² ≤ z (27/16 (v + w) - z)` for a sink over a robot of the same column. -/
theorem sinkReal {R σ : ℝ} (v0 : 0 < v) (w0 : 0 < w) (R0 : 0 ≤ R) (hR : R ^ 2 ≤ v * w) (δ0 : 0 ≤ δ) (h1 : 3 * δ ≤ v) (h2 : 3 * δ ≤ w) (s1 : 3 * |σ| ≤ v) (s2 : 3 * |σ| ≤ w) (dir : v < w → 0 ≤ σ) : (R + δ) ^ 2 ≤ (v + σ) * (27 / 16 * (v + w) - (v + σ)) := by
  have a1 := le_abs_self σ
  have a2 := neg_abs_le σ
  by_cases h : v < w
  · have hσ := dir h
    have hRd : 2 * R ≤ v + w := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [sq_nonneg (v - w)]
    have m1 : R * (3 * δ) ≤ R * v := mul_le_mul_of_nonneg_left h1 R0
    have m2 : v * (2 * R) ≤ v * (v + w) := mul_le_mul_of_nonneg_left hRd v0.le
    have m3 : (3 * δ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have m4 : 0 ≤ σ * (v - 3 * σ) := mul_nonneg hσ (by linarith)
    nlinarith [mul_pos v0 (sub_pos.2 h), mul_nonneg hσ v0.le, mul_nonneg hσ w0.le]
  · push Not at h
    have hd : (3 * δ) ^ 2 ≤ v * w := by nlinarith
    have hRd : (R + δ) ^ 2 ≤ 16 / 9 * (v * w) := by nlinarith [sq_nonneg (R - 3 * δ)]
    refine hRd.trans ?_
    have m4 : 0 ≤ (w - 3 * σ) * (w + 3 * σ) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg v0.le (sub_nonneg.2 h), mul_nonneg w0.le (sub_nonneg.2 h), mul_pos v0 w0, mul_nonneg (show 0 ≤ w + 3 * σ by linarith) v0.le, mul_nonneg (show 0 ≤ w - 3 * σ by linarith) v0.le, mul_nonneg (show 0 ≤ w + 3 * σ by linarith) w0.le, mul_nonneg (show 0 ≤ w + 3 * σ by linarith) (sub_nonneg.2 h)]

/-- A sink over a robot of the same column, under the fourth robot in its first place and a robot of its level. -/
theorem sink {R : ℝ} (hr : r ≤ u + 16 / 9 * (t - u)) (hx : u < x) (xr : x < r) (hP : P ^ 2 ≤ 3 * W * u) (R0 : 0 ≤ R) (hR : R ^ 2 ≤ (x - u) * (r - x)) (δ0 : 0 ≤ δ) (h1 : 3 * δ ≤ x - u) (h2 : 3 * δ ≤ r - x)
    (s1 : 3 * |c - x| ≤ x - u) (s2 : 3 * |c - x| ≤ r - x) (dir : 2 * x < u + r → x ≤ c) : (P + (R + δ)) ^ 2 ≤ c * (D - c) := by
  have a1 := le_abs_self (c - x)
  have a2 := neg_abs_le (c - x)
  have h := sinkReal (σ := c - x) (sub_pos.2 hx) (sub_pos.2 xr) R0 hR δ0 h1 h2 s1 s2 fun h => by linarith [dir (by linarith)]
  have cu : 0 < c - u := by linarith
  have cr : c < r := by linarith
  have up : (R + δ) ^ 2 ≤ (c - u) * ((D - 3 * W) - c) := by
    refine h.trans ?_
    rw [show x - u + (c - x) = c - u by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [N.far, N.tW, N.u0]) cu.le
  exact sixGoalEndsMovingWide_overReal N.u0.le (by linarith) (by linarith [N.far, N.tW, N.u0, N.ut]) (by linarith [N.tW, N.ut, N.u0]) (by rw [show D - (D - 3 * W) = 3 * W by ring]; linarith) up

end SixGoalEndsMovingWideNum

end Numbers


/-! ## The state, as facts about columns and depths, and one round of it -/

section State

variable {n : ℕ} {W t u d D : ℝ} {X E X' E' : Fin n → ℝ} {T : Fin n → Prop} {N N' : Prop} {i j k l r v w x y z : Fin n}

theorem sixGoalEndsMovingWide_absL {a b s : ℝ} (h : s < |b - a|) (ab : b < a) : s < a - b := by rwa [abs_of_neg (by linarith), neg_sub] at h

theorem sixGoalEndsMovingWide_absR {a b s : ℝ} (h : s < |b - a|) (ab : a < b) : s < b - a := by rwa [abs_of_pos (by linarith)] at h

/-- The robot `v` is on the circle over the ends. -/
def SixGoalEndsMovingWideOn (D : ℝ) (X E : Fin n → ℝ) (v : Fin n) : Prop := E v ^ 2 = X v * (D - X v)

/-- `T` are the three robots `i`, `j`, `k`. -/
def SixGoalEndsMovingWideThree (T : Fin n → Prop) (i j k : Fin n) : Prop := (∀ v, T v ↔ v = i ∨ v = j ∨ v = k) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- **All three are in one column**: it is the first one, or one of them is on the circle. -/
def SixGoalEndsMovingWidePhase3 (t u d D : ℝ) (X E : Fin n → ℝ) (i j k : Fin n) : Prop :=
  X i = X j ∧ X j = X k ∧ t ≤ X j ∧ (X j ≤ t ∨ (X j ≤ u + 4 / 3 * (t - u) ∧ (SixGoalEndsMovingWideOn D X E i ∨ SixGoalEndsMovingWideOn D X E j ∨ SixGoalEndsMovingWideOn D X E k))) ∧
    (SixGoalEndsMovingWideOn D X E i ∨ E i ≤ d) ∧ (SixGoalEndsMovingWideOn D X E j ∨ E j ≤ d) ∧ (SixGoalEndsMovingWideOn D X E k ∨ E k ≤ d)

/-- **Two of them, `i` and `j`, are in the column furthest from the end that rests**, and `k` is nearer. -/
def SixGoalEndsMovingWidePhase2 (t u d D : ℝ) (X E : Fin n → ℝ) (i j k : Fin n) : Prop :=
  X i = X j ∧ X k < X j ∧ t ≤ X k ∧ ((X j ≤ u + 16 / 9 * (t - u) ∧ X j - X k ≤ 4 / 9 * (t - u)) ∨
    (X j ≤ u + 52 / 27 * (t - u) ∧ X j - X k ≤ 16 / 27 * (t - u) ∧ (SixGoalEndsMovingWideOn D X E i ∨ SixGoalEndsMovingWideOn D X E j))) ∧
    (SixGoalEndsMovingWideOn D X E i ∨ E i ≤ d + 4 / 9 * (t - u)) ∧ (SixGoalEndsMovingWideOn D X E j ∨ E j ≤ d + 4 / 9 * (t - u))

/-- **One of them, `j`, is alone in the column furthest from the end that rests.** -/
def SixGoalEndsMovingWidePhase1 (t u d D : ℝ) (X E : Fin n → ℝ) (N : Prop) (i j k : Fin n) : Prop :=
  X i < X j ∧ X k < X j ∧ t ≤ X j ∧ ((X j ≤ u + 172 / 81 * (t - u) ∧ E j ≤ d + 52 / 81 * (t - u)) ∨ (SixGoalEndsMovingWideOn D X E j ∧ X j ≤ u + 688 / 243 * (t - u))) ∧
    (X i = X k → N ∨ X j ≤ u + 16 / 9 * (t - u) ∨ SixGoalEndsMovingWideOn D X E j)

/-- **The state.**  `X`, `E` are the distances of the robots to the column of the end that rests and their depths, `T` the three robots of the common column, `y` the fourth one; `N` says that every robot sees an end and that this stays so. -/
structure SixGoalEndsMovingWideState (W t u d D : ℝ) (T : Fin n → Prop) (y : Fin n) (N : Prop) (X E : Fin n → ℝ) : Prop where
  num : SixGoalEndsMovingWideNum W t u d D
  yT : ¬ T y
  pos : ∀ v, v = y ∨ T v → 0 < E v
  disc : ∀ v, v = y ∨ T v → E v ^ 2 ≤ X v * (D - X v)
  left : ∀ v, T v → u < X v
  fourth : (X y = u ∧ E y ^ 2 ≤ 3 * W * u) ∨ (SixGoalEndsMovingWideOn D X E y ∧ u ≤ X y ∧ X y < t ∧ (N ∨ ∀ v, T v → X y < X v))
  phase : ∃ i j k, SixGoalEndsMovingWideThree T i j k ∧ (SixGoalEndsMovingWidePhase3 t u d D X E i j k ∨ SixGoalEndsMovingWidePhase2 t u d D X E i j k ∨ SixGoalEndsMovingWidePhase1 t u d D X E N i j k)
  mark : (∀ v, T v → t ≤ X v) ∨ ∃ j, T j ∧ (∀ v, T v → v ≠ j → X v < X j) ∧ (SixGoalEndsMovingWideOn D X E j ∨
    ((∀ v, T v → X v < t → E j < E v) ∧ (N ∨ (E j ≤ E y ∧ (SixGoalEndsMovingWideOn D X E y → E j < E y)))))

/-- **One round**: each robot rests, or moves by sight, or sees neither end. -/
structure SixGoalEndsMovingWideRound (D : ℝ) (T : Fin n → Prop) (y : Fin n) (N N' : Prop) (X E X' E' : Fin n → ℝ) : Prop where
  inj : ∀ v w, (v = y ∨ T v) → (w = y ∨ T w) → X v = X w → E v = E w → v = w
  low : ∀ v, (v = y ∨ T v) → 0 < E' v
  keep : N → N'
  each : ∀ v, (v = y ∨ T v) → (X' v = X v ∧ E' v = E v) ∨ SixGoalEndsMovingWideSight D X E X' E' (fun v => v = y ∨ T v) v ∨ (¬ N ∧ ∃ k r, SixGoalEndsMovingWideBlind D X E X' E' (fun v => v = y ∨ T v) N' v k r)

theorem SixGoalEndsMovingWideThree.perm (h : SixGoalEndsMovingWideThree T i j k) : SixGoalEndsMovingWideThree T j i k ∧ SixGoalEndsMovingWideThree T i k j :=
  ⟨⟨fun v => by rw [h.1 v]; tauto, h.2.1.symm, h.2.2.2, h.2.2.1⟩, ⟨fun v => by rw [h.1 v]; tauto, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩

/-- Three different ones of the three are all. -/
theorem SixGoalEndsMovingWideThree.all (h : SixGoalEndsMovingWideThree T i j k) (hx : T x) (hz : T z) (hr : T r) (xz : x ≠ z) (xr : x ≠ r) (zr : z ≠ r) (hv : T v) : v = x ∨ v = z ∨ v = r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1] at hx hz hr hv
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all

/-- Three numbers are equal, or two are and the third is smaller, or one is the largest. -/
theorem SixGoalEndsMovingWideThree.pick (h : SixGoalEndsMovingWideThree T i j k) (F : Fin n → ℝ) : (F i = F j ∧ F j = F k) ∨ ∃ i' j' k', SixGoalEndsMovingWideThree T i' j' k' ∧ ((F i' = F j' ∧ F k' < F j') ∨ (F i' < F j' ∧ F k' < F j')) := by
  have h1 := h.perm.1
  have h2 := h.perm.2
  have h3 := h2.perm.1
  rcases lt_trichotomy (F i) (F j) with a | a | a <;> rcases lt_trichotomy (F j) (F k) with b | b | b
  · exact Or.inr ⟨i, k, j, h2, Or.inr ⟨a.trans b, b⟩⟩
  · exact Or.inr ⟨k, j, i, h3.perm.2, Or.inl ⟨b.symm, a⟩⟩
  · exact Or.inr ⟨i, j, k, h, Or.inr ⟨a, b⟩⟩
  · exact Or.inr ⟨i, k, j, h2, Or.inr ⟨by rw [a]; exact b, b⟩⟩
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨i, j, k, h, Or.inl ⟨a, b⟩⟩
  · rcases lt_trichotomy (F i) (F k) with g | g | g
    · exact Or.inr ⟨i, k, j, h2, Or.inr ⟨g, b⟩⟩
    · exact Or.inr ⟨i, k, j, h2, Or.inl ⟨g, b⟩⟩
    · exact Or.inr ⟨j, i, k, h1, Or.inr ⟨a, g⟩⟩
  · exact Or.inr ⟨j, i, k, h1, Or.inr ⟨a, by rw [← b]; exact a⟩⟩
  · exact Or.inr ⟨j, i, k, h1, Or.inr ⟨a, b.trans a⟩⟩

namespace SixGoalEndsMovingWideState

variable (S : SixGoalEndsMovingWideState W t u d D T y N X E)
include S

theorem yt : u ≤ X y ∧ X y < t := by
  rcases S.fourth with ⟨h, -⟩ | ⟨-, h1, h2, -⟩
  · exact ⟨h.ge, by rw [h]; exact S.num.ut⟩
  · exact ⟨h1, h2⟩

/-- No robot is far from the end that rests. -/
theorem cols (hv : v = y ∨ T v) : X v ≤ u + 688 / 243 * (t - u) ∧ u ≤ X v ∧ 2 * X v < D := by
  have ut := S.num.ut
  have key : X v ≤ u + 688 / 243 * (t - u) := by
    rcases hv with rfl | hv
    · linarith [S.yt.2]
    obtain ⟨i, j, k, h, P⟩ := S.phase
    rcases P with ⟨e1, e2, -, P, -⟩ | ⟨e1, e2, -, P, -⟩ | ⟨e1, e2, -, P, -⟩
    · have : X j ≤ u + 4 / 3 * (t - u) := by rcases P with P | P <;> [linarith; exact P.1]
      rcases (h.1 v).1 hv with rfl | rfl | rfl <;> linarith
    · have : X j ≤ u + 52 / 27 * (t - u) := by rcases P with P | P <;> [linarith [P.1]; exact P.1]
      rcases (h.1 v).1 hv with rfl | rfl | rfl <;> linarith
    · have : X j ≤ u + 688 / 243 * (t - u) := by rcases P with P | P <;> [linarith [P.1]; exact P.2]
      rcases (h.1 v).1 hv with rfl | rfl | rfl <;> linarith
  refine ⟨key, ?_, ?_⟩
  · rcases hv with rfl | hv
    · exact S.yt.1
    · exact (S.left v hv).le
  · linarith [S.num.far, S.num.tW, S.num.u0]

/-- **A robot alone in the outermost column** that is not on the circle is not deep and not far. -/
theorem lone (hj : T j) (top : ∀ v, T v → v ≠ j → X v < X j) (nc : ¬ SixGoalEndsMovingWideOn D X E j) : X j ≤ u + 172 / 81 * (t - u) ∧ E j ≤ d + 52 / 81 * (t - u) ∧ ((∃ v w, T v ∧ T w ∧ v ≠ j ∧ w ≠ j ∧ v ≠ w ∧ X v = X w) → N ∨ X j ≤ u + 16 / 9 * (t - u)) := by
  obtain ⟨a, b, c, h, P⟩ := S.phase
  have ha := (h.1 a).2 (Or.inl rfl)
  have hb := (h.1 b).2 (Or.inr (Or.inl rfl))
  have hc := (h.1 c).2 (Or.inr (Or.inr rfl))
  obtain ⟨-, ab, ac, bc⟩ := id h
  rcases P with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -, P, Q⟩
  · exfalso
    by_cases ja : a = j
    · have := top b hb (by rw [← ja]; exact ab.symm); rw [← ja, e1] at this; exact lt_irrefl _ this
    · have := top a ha ja
      rcases (h.1 j).1 hj with rfl | rfl | rfl
      · exact ja rfl
      · rw [e1] at this; exact lt_irrefl _ this
      · rw [e1, e2] at this; exact lt_irrefl _ this
  · exfalso
    rcases (h.1 j).1 hj with rfl | rfl | rfl
    · have := top b hb ab.symm; rw [e1] at this; exact lt_irrefl _ this
    · have := top a ha ab; rw [e1] at this; exact lt_irrefl _ this
    · have := top b hb bc; linarith
  · have jb : j = b := by
      by_contra jb
      have := top b hb (Ne.symm jb)
      rcases (h.1 j).1 hj with rfl | rfl | rfl
      · linarith
      · exact jb rfl
      · linarith
    subst jb
    have P := P.resolve_right fun P => nc P.1
    refine ⟨P.1, P.2, fun ⟨v, w, hv, hw, vj, wj, vw, e⟩ => ?_⟩
    have : X a = X c := by
      rcases (h.1 v).1 hv with rfl | rfl | rfl <;> rcases (h.1 w).1 hw with rfl | rfl | rfl <;> first | exact e | exact e.symm | exact absurd rfl vw | exact absurd rfl vj | exact absurd rfl wj
    exact (Q this).imp id fun h => h.resolve_right nc

/-- **Two robots `k` and `l` of one level with a robot of the three between them**: `l` is one of the three and strictly inside, and the level is not deep for the place of `k`, or `k` is the fourth robot and on the circle. -/
theorem level (hk : k = y ∨ T k) (hl : l = y ∨ T l) (hz : T z) (kz : X k < X z) (zl : X z < X l) (e : E k = E l) :
    T l ∧ ¬ SixGoalEndsMovingWideOn D X E l ∧ (E l ^ 2 ≤ X k * (D - X l) ∨ (k = y ∧ SixGoalEndsMovingWideOn D X E y)) := by
  have kl := kz.trans zl
  have cl := S.cols hl
  have ck := S.cols hk
  -- `l` on the circle: `k` would be outside
  have nc : ¬ SixGoalEndsMovingWideOn D X E l := fun h => by
    unfold SixGoalEndsMovingWideOn at h
    have := S.disc k hk
    rw [e, h] at this
    nlinarith [mul_pos (sub_pos.2 kl) (show 0 < D - X k - X l by linarith)]
  have Tl : T l := by
    refine hl.resolve_left fun h => ?_
    subst h
    rcases S.fourth with ⟨h, -⟩ | ⟨h, -⟩
    · linarith [ck.2.1]
    · exact nc h
  refine ⟨Tl, nc, ?_⟩
  have wd := S.num
  have ut := wd.ut
  rcases hk with rfl | Tk
  · rcases S.fourth with ⟨h, h2⟩ | ⟨h, -⟩
    · left
      rw [← e, h]
      refine h2.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [cl.1, wd.far, wd.tW, wd.u0]) wd.u0.le
    · exact Or.inr ⟨rfl, h⟩
  left
  have ne : ∀ {v w}, X v < X w → v ≠ w := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨a, b, c, h, -⟩ := S.phase
  have top : ∀ v, T v → v ≠ l → X v < X l := fun v hv vl => by
    rcases h.all Tk hz Tl (ne kz) (ne kl) (ne zl) hv with rfl | rfl | rfl
    · exact kl
    · exact zl
    · exact absurd rfl vl
  obtain ⟨g1, g2, -⟩ := S.lone Tl top nc
  have kt : t ≤ X k := by
    rcases S.mark with m | ⟨j, hj, m1, m2⟩
    · exact m k Tk
    have : j = l := by
      by_contra h'
      have a1 := top j hj h'
      have a2 := m1 l Tl (Ne.symm h')
      linarith
    subst this
    by_contra h'
    have := (m2.resolve_left nc).1 k Tk (not_le.1 h')
    rw [e] at this; exact lt_irrefl _ this
  have h1 : E l ^ 2 ≤ (d + 52 / 81 * (t - u)) ^ 2 := pow_le_pow_left₀ (S.pos l hl).le g2 2
  exact h1.trans (wd.level.trans (mul_le_mul kt (by linarith) (by linarith [wd.far, wd.tW, wd.u0]) (by linarith [wd.u0])))

variable (R : SixGoalEndsMovingWideRound D T y N N' X E X' E')
include R

/-- A robot that sees neither end is one of the three, and so is the end of its view that is further from the resting end; it stays strictly between the columns of its view. -/
theorem blind (nN : ¬ N) (hv : v = y ∨ T v) (B : SixGoalEndsMovingWideBlind D X E X' E' (fun v => v = y ∨ T v) N' v k r) : T v ∧ T r ∧ X k < X' v ∧ X' v < X r := by
  have left : ∀ w, w = y ∨ T w → ¬ X w < X y := fun w hw h => by
    rcases hw with rfl | hw
    · exact lt_irrefl _ h
    rcases S.fourth with ⟨h1, -⟩ | ⟨-, -, -, h1⟩
    · linarith [S.left w hw]
    · linarith [(h1.resolve_left nN) w hw]
  refine ⟨hv.resolve_left fun h => ?_, B.ri.resolve_left fun h => ?_, ?_⟩
  · subst h; exact left k B.ki B.ck
  · have := B.cr; rw [h] at this; exact left v hv this
  have ck := B.ck
  have cr := B.cr
  have dn := B.dn
  have disc : (E' v - E r) ^ 2 ≤ (X' v - X k) * (X r - X' v) → X k < X' v ∧ X' v < X r := fun h => by
    have h1 : 0 < (X' v - X k) * (X r - X' v) := lt_of_lt_of_le (by have := sub_pos.2 dn; positivity) h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h | h <;> constructor <;> linarith [h.1, h.2]
  rcases B.land with h | ⟨-, h, -⟩
  · exact disc h
  · have a1 := (h k B.ki ck.ne).1
    have a2 := (h r B.ri cr.ne').1
    replace a1 := sixGoalEndsMovingWide_absL a1 ck
    replace a2 := sixGoalEndsMovingWide_absR a2 cr
    constructor <;> linarith [le_abs_self (X' v - X v), neg_abs_le (X' v - X v)]

omit S in
/-- Every step is short, or all robots see an end after the round. -/
theorem _root_.MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide.SixGoalEndsMovingWideRound.near (hv : v = y ∨ T v) : (∀ w, (w = y ∨ T w) → X w ≠ X v → 3 * |X' v - X v| < |X w - X v|) ∨ N' := by
  rcases R.each v hv with ⟨h, -⟩ | h | ⟨-, k, r, B⟩
  · left; intro w _ hw
    rw [h, sub_self, abs_zero, mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hw)
  · exact Or.inl h.near
  · exact B.kind.imp id fun h => h.1

omit S R in
theorem order (hv : v = y ∨ T v) (hw : w = y ∨ T w) (nv : ∀ w, (w = y ∨ T w) → X w ≠ X v → 3 * |X' v - X v| < |X w - X v|) (nw : ∀ v, (v = y ∨ T v) → X v ≠ X w → 3 * |X' w - X w| < |X v - X w|) (h : X v < X w) : X' v < X' w := by
  have a1 := nv w hw h.ne'
  have a2 := nw v hv h.ne
  replace a1 := sixGoalEndsMovingWide_absR a1 h
  replace a2 := sixGoalEndsMovingWide_absL a2 h
  linarith [le_abs_self (X' v - X v), neg_abs_le (X' w - X w)]

omit R in
/-- Who sees an end goes away from the end that rests. -/
theorem mono (hv : v = y ∨ T v) (h : (X' v = X v ∧ E' v = E v) ∨ SixGoalEndsMovingWideSight D X E X' E' (fun v => v = y ∨ T v) v) : X v ≤ X' v ∧ E v ≤ E' v := by
  rcases h with h | h
  · exact ⟨h.1.ge, h.2.ge⟩
  · exact ⟨h.dir (S.cols hv).2.2, h.down.le⟩

theorem leftNext (hv : T v) : u < X' v := by
  have h1 := S.left v hv
  rcases R.each v (Or.inr hv) with h | h | ⟨nN, k, r, B⟩
  · rw [h.1]; exact h1
  · exact h1.trans_le (S.mono (Or.inr hv) (Or.inr h)).1
  · exact (S.cols B.ki).2.1.trans_lt (S.blind R nN (Or.inr hv) B).2.2.1

theorem fourthNext : (X' y = u ∧ E' y ^ 2 ≤ 3 * W * u) ∨ (SixGoalEndsMovingWideOn D X' E' y ∧ u ≤ X' y ∧ X' y < t ∧ (N' ∨ ∀ v, T v → X' y < X' v)) := by
  have hy : y = y ∨ T y := Or.inl rfl
  have ut := S.num.ut
  have ord : (∀ v, T v → X y < X v) → N' ∨ ∀ v, T v → X' y < X' v := fun h => by
    by_cases n : N'
    · exact Or.inl n
    · exact Or.inr fun v hv => order hy (Or.inr hv) ((R.near hy).resolve_right n) ((R.near (Or.inr hv)).resolve_right n) (h v hv)
  rcases R.each y hy with ⟨h1, h2⟩ | h | ⟨nN, k, r, B⟩
  · unfold SixGoalEndsMovingWideOn
    rw [h1, h2]
    rcases S.fourth with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    refine Or.inr ⟨a, b, c, ?_⟩
    rcases d with d | d
    · exact Or.inl (R.keep d)
    · have := ord d; rw [h1] at this; exact this
  · rcases S.fourth with ⟨a, -⟩ | ⟨a, -⟩
    swap
    · exact absurd a h.nc
    have L : ∀ v, T v → X y < X v := fun v hv => by rw [a]; exact S.left v hv
    refine Or.inr ⟨?_, by rw [← a]; exact (S.mono hy (Or.inr h)).1, ?_, ord L⟩
    · rcases h.kind with g | ⟨-, ⟨w, hw, w0, w1, -⟩ | ⟨k, l, hk, -, -, -, k0, -⟩⟩
      · exact g
      · exfalso
        rcases hw with rfl | hw
        · exact lt_irrefl _ w1
        · have := L w hw; rw [w0] at this; exact lt_irrefl _ this
      · exfalso
        have := (S.cols hk).2.1
        rw [a] at k0; linarith
    · obtain ⟨i, j, k, g, -⟩ := S.phase
      have hi : T i := (g.1 i).2 (Or.inl rfl)
      have a1 := h.near i (Or.inr hi) (L i hi).ne'
      replace a1 := sixGoalEndsMovingWide_absR a1 (L i hi)
      have a2 := (S.cols (Or.inr hi)).1
      linarith [le_abs_self (X' y - X y)]
  · exact absurd (S.blind R nN hy B).1 S.yT

/-- **Nobody leaves the disc.** -/
theorem discNext (hv : v = y ∨ T v) : E' v ^ 2 ≤ X' v * (D - X' v) := by
  have wd := S.num
  have ut := wd.ut
  have cv := S.cols hv
  have p' := R.low v hv
  have pv := S.pos v hv
  rcases R.each v hv with ⟨h1, h2⟩ | h | ⟨nN, k, r, B⟩
  · rw [h1, h2]; exact S.disc v hv
  · have go := (S.mono hv (Or.inr h)).1
    rcases h.kind with g | ⟨g, ⟨w, hw, w0, w1, w2⟩ | ⟨k, l, hk, hl, ek, el, k0, l0⟩⟩
    · exact g.le
    · have a := S.disc w hw
      rw [w0] at a
      have b : E' v ^ 2 ≤ E w ^ 2 := pow_le_pow_left₀ p'.le w2.le 2
      have c : X' v ≤ D - X v := by
        rcases eq_or_ne v y with rfl | vy
        · rcases S.fourthNext R with ⟨a, -⟩ | ⟨-, -, a, -⟩ <;> linarith [wd.far, wd.tW, wd.u0]
        have b2 := le_abs_self (X' v - X v)
        by_cases top : ∃ w, (w = y ∨ T w) ∧ X v < X w
        · obtain ⟨w', hw', lt⟩ := top
          have a1 := sixGoalEndsMovingWide_absR (h.near w' hw' lt.ne') lt
          linarith [(S.cols hw').2.2]
        push Not at top
        have Tv := hv.resolve_left vy
        -- outermost and not alone
        have big : t ≤ X v ∧ X v ≤ u + 52 / 27 * (t - u) := by
          obtain ⟨i, j, k, h', P⟩ := S.phase
          have hj := top j (Or.inr ((h'.1 j).2 (Or.inr (Or.inl rfl))))
          rcases P with ⟨e1, e2, e3, P, -⟩ | ⟨e1, e2, e3, P, -⟩ | ⟨e1, e2, e3, -⟩
          · have : X j ≤ u + 4 / 3 * (t - u) := by rcases P with P | P <;> [linarith; exact P.1]
            rcases (h'.1 v).1 Tv with rfl | rfl | rfl <;> constructor <;> linarith
          · have : X j ≤ u + 52 / 27 * (t - u) := by rcases P with P | P <;> [linarith [P.1]; exact P.1]
            rcases (h'.1 v).1 Tv with rfl | rfl | rfl <;> constructor <;> linarith
          · exfalso
            have vj : v = j := by rcases (h'.1 v).1 Tv with rfl | rfl | rfl <;> [linarith; rfl; linarith]
            subst vj
            rcases hw with rfl | hw
            · linarith [S.yt.2]
            · rcases (h'.1 w).1 hw with rfl | rfl | rfl <;> linarith
        have a1 := sixGoalEndsMovingWide_absL (h.near y (Or.inl rfl) (by linarith [S.yt.2] : X y < X v).ne) (by linarith [S.yt.2])
        linarith [S.yt.1, wd.far, wd.tW, wd.u0]
      nlinarith
    · have Tv : T v := by
        refine hv.resolve_left fun e => ?_
        subst e
        rcases S.fourth with ⟨a, -⟩ | ⟨a, -⟩
        · linarith [(S.cols hk).2.1]
        · exact h.nc a
      obtain ⟨-, -, L⟩ := S.level hk hl Tv k0 l0 (ek.trans el.symm)
      have a1 := g k hk k0.ne
      have a2 := g l hl l0.ne'
      have b1 := h.near l hl l0.ne'
      replace a1 := sixGoalEndsMovingWide_absL a1 k0
      replace a2 := sixGoalEndsMovingWide_absR a2 l0
      replace b1 := sixGoalEndsMovingWide_absR b1 l0
      have b2 := le_abs_self (X' v - X v)
      have cl := S.cols hl
      have ck := S.cols hk
      have dn := h.down
      rw [show E' v = E v + (E' v - E v) by ring]
      rcases L with L | ⟨rfl, L⟩
      · rw [el] at L
        refine sixGoalEndsMovingWide_overReal (k := X k) (r := X l) (by linarith [wd.u0]) (by linarith) (by linarith) (by linarith [ck.2.1, wd.u0]) L ?_
        have : (E' v - E v) * (E' v - E v) ≤ (X' v - X k) * (X l - X' v) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        rw [sq]; exact this
      · refine wd.flank (Y := X k) (z := X v) (l := X l) S.yt.2.le cl.1 (by rw [← ek]; exact L) (by linarith) (by linarith) (by linarith) go (by linarith)
  · obtain ⟨Tv, Tr, k1, r1⟩ := S.blind R nN hv B
    have ck := B.ck
    have cr := B.cr
    rcases B.kind with nr | ⟨-, -, h⟩
    swap
    · exact h
    obtain ⟨-, ncr, L⟩ := S.level B.ki B.ri Tv ck cr B.lev
    have cR := S.cols B.ri
    have cK := S.cols B.ki
    have rv : r ≠ v := fun h => by rw [h] at cr; exact lt_irrefl _ cr
    -- `r` is alone outermost if there is another robot of the three that is not further out
    have lone : ∀ g, T g → g ≠ v → X g ≤ X v → (∀ w, T w → w = g ∨ w = v ∨ w = r) ∧ X r ≤ u + 172 / 81 * (t - u) ∧ E r ≤ d + 52 / 81 * (t - u) ∧ (X g = X v → N ∨ X r ≤ u + 16 / 9 * (t - u)) := fun g hg gv le => by
      have gr : g ≠ r := fun h => by rw [h] at le; linarith
      obtain ⟨a, b, c, h, -⟩ := S.phase
      have al : ∀ w, T w → w = g ∨ w = v ∨ w = r := fun w hw => h.all hg Tv Tr gv gr rv.symm hw
      obtain ⟨g1, g2, g3⟩ := S.lone Tr (fun w hw wr => by
        rcases al w hw with rfl | rfl | rfl
        · linarith
        · exact cr
        · exact absurd rfl wr) ncr
      exact ⟨al, g1, g2, fun e => g3 ⟨g, v, hg, Tv, gr, rv.symm, gv, e⟩⟩
    have dn := B.dn
    have up := B.up
    rcases B.land with land | ⟨⟨m, hm, mv, m0⟩, sk, dir⟩
    · rw [show E' v = E r + (E' v - E r) by ring]
      rcases L with L | ⟨rfl, L⟩
      · exact sixGoalEndsMovingWide_overReal (k := X k) (r := X r) (by linarith [wd.u0]) k1.le r1.le (by linarith [wd.u0]) L land
      · -- the fourth robot is on the circle: the hider of the resting end is one of the three
        obtain ⟨g, hg, gv, g0, gc⟩ := B.hid
        have Tg : T g := hg.resolve_left fun h => gc (h ▸ L)
        obtain ⟨al, g1, g2, -⟩ := lone g Tg gv g0.le
        have gt : t ≤ X g := by
          rcases S.mark with m | ⟨j, hj, m1, m2⟩
          · exact m g Tg
          have : j = r := by
            by_contra jr
            have a1 := m1 r Tr (Ne.symm jr)
            rcases al j hj with rfl | rfl | rfl
            · linarith
            · linarith
            · exact jr rfl
          subst this
          have := ((m2.resolve_left ncr).2.resolve_left nN).2 L
          rw [B.lev] at this; exact absurd this (lt_irrefl _)
        have a1 := nr g hg g0.ne
        replace a1 := sixGoalEndsMovingWide_absL a1 g0
        have a2 := neg_abs_le (X' v - X v)
        exact wd.short (Y := X k) (r := X r) (by linarith) (by linarith) cK.2.1 k1.le r1.le g1 (S.pos r B.ri).le g2 (by linarith) land
    · -- a sink over a robot of the same column: the fourth robot is in its first place
      have Tm : T m := hm.resolve_left fun h => by
        subst h
        rcases S.fourth with ⟨h, -⟩ | ⟨-, -, -, h⟩
        · linarith [cK.2.1]
        · have := (h.resolve_left nN) v Tv; linarith
      obtain ⟨al, -, -, g3⟩ := lone m Tm mv m0.le
      have g3 := (g3 m0).resolve_left nN
      have ky : k = y := B.ki.resolve_right fun Tk => by
        rcases al k Tk with rfl | rfl | rfl <;> linarith
      subst ky
      have y0 : X k = u ∧ E k ^ 2 ≤ 3 * W * u := by
        rcases S.fourth with h | ⟨h, -⟩
        · exact h
        exfalso
        obtain ⟨g, hg, gv, g0, gc⟩ := B.hid
        rcases hg with rfl | hg
        · exact gc h
        · rcases al g hg with rfl | rfl | rfl <;> [linarith; exact gv rfl; linarith]
      have s1 := sk k B.ki ck.ne
      have s2 := sk r B.ri cr.ne'
      replace s1 := And.intro (sixGoalEndsMovingWide_absL s1.1 ck) (sixGoalEndsMovingWide_absL s1.2 ck)
      replace s2 := And.intro (sixGoalEndsMovingWide_absR s2.1 cr) (sixGoalEndsMovingWide_absR s2.2 cr)
      have disc := B.disc
      rw [y0.1] at s1 disc dir ck
      rw [show E' v = E k + ((E v - E r) + (E' v - E v)) by rw [B.lev]; ring]
      by_cases dd : 0 ≤ E' v - E v
      · exact wd.sink (x := X v) (r := X r) g3 ck cr y0.2 (by linarith) disc dd (by linarith [s1.2]) (by linarith [s2.2]) (by linarith [s1.1]) (by linarith [s2.1]) dir
      · have h0 := wd.sink (x := X v) (r := X r) (δ := 0) (c := X' v) g3 ck cr y0.2 (by linarith) disc le_rfl (by linarith) (by linarith) (by linarith [s1.1]) (by linarith [s2.1]) dir
        refine le_trans (pow_le_pow_left₀ ?_ ?_ 2) h0
        · have := B.lev; linarith
        · linarith

/-- **A robot of the outermost column** rests, or it goes further, by less than a third of the way to each other column; it was not on the circle, and it gets there or sinks over a lower robot of its column. -/
theorem top (hv : T v) (max : ∀ w, T w → X w ≤ X v) (tv : t ≤ X v) : (X' v = X v ∧ E' v = E v) ∨ (X v < X' v ∧ ¬ SixGoalEndsMovingWideOn D X E v ∧ (∀ w, (w = y ∨ T w) → X w < X v → 3 * (X' v - X v) < X v - X w) ∧
    (SixGoalEndsMovingWideOn D X' E' v ∨ ((∃ m, T m ∧ X m = X v ∧ E v < E m ∧ E' v < E m) ∧ ∀ w, (w = y ∨ T w) → X w < X v → 3 * (E' v - E v) < X v - X w))) := by
  have max' : ∀ w, (w = y ∨ T w) → X w ≤ X v := fun w hw => by
    rcases hw with rfl | hw
    · linarith [S.yt.2]
    · exact max w hw
  rcases R.each v (Or.inr hv) with h | h | ⟨-, k, r, B⟩
  · exact Or.inl h
  · right
    refine ⟨lt_of_le_of_ne (S.mono (Or.inr hv) (Or.inr h)).1 h.ne.symm, h.nc, fun w hw lt => ?_, ?_⟩
    · have a1 := sixGoalEndsMovingWide_absL (h.near w hw lt.ne) lt
      linarith [le_abs_self (X' v - X v)]
    rcases h.kind with g | ⟨g, ⟨m, hm, m0, m1, m2⟩ | ⟨k, l, -, hl, -, -, -, l0⟩⟩
    · exact Or.inl g
    · refine Or.inr ⟨⟨m, hm.resolve_left fun e => ?_, m0, m1, m2⟩, fun w hw lt => sixGoalEndsMovingWide_absL (g w hw lt.ne) lt⟩
      rw [e] at m0; linarith [S.yt.2]
    · exact absurd l0 (not_lt.2 (max' l hl))
  · exact absurd B.cr (not_lt.2 (max' r B.ri))

omit S R in
theorem onRest (h : X' v = X v ∧ E' v = E v) : SixGoalEndsMovingWideOn D X' E' v ↔ SixGoalEndsMovingWideOn D X E v := by
  unfold SixGoalEndsMovingWideOn; rw [h.1, h.2]

theorem phase3 (h : SixGoalEndsMovingWideThree T i j k) (P : SixGoalEndsMovingWidePhase3 t u d D X E i j k) :
    ∃ i j k, SixGoalEndsMovingWideThree T i j k ∧ (SixGoalEndsMovingWidePhase3 t u d D X' E' i j k ∨ SixGoalEndsMovingWidePhase2 t u d D X' E' i j k ∨ SixGoalEndsMovingWidePhase1 t u d D X' E' N' i j k) := by
  obtain ⟨e1, e2, tj, P, d1, d2, d3⟩ := P
  have ut := S.num.ut
  have hc : ∀ v, T v → X v = X j := fun v hv => by rcases (h.1 v).1 hv with rfl | rfl | rfl <;> [exact e1; rfl; exact e2.symm]
  have dep : ∀ v, T v → SixGoalEndsMovingWideOn D X E v ∨ E v ≤ d := fun v hv => by rcases (h.1 v).1 hv with rfl | rfl | rfl <;> assumption
  have hi : T i := (h.1 i).2 (Or.inl rfl)
  have hj : T j := (h.1 j).2 (Or.inr (Or.inl rfl))
  have hk : T k := (h.1 k).2 (Or.inr (Or.inr rfl))
  have tp := fun v (hv : T v) => S.top R hv (fun w hw => by rw [hc v hv, hc w hw]) (by rw [hc v hv]; exact tj)
  have yj : X y < X j := by linarith [S.yt.2]
  have M43 : X j ≤ u + 4 / 3 * (t - u) := by rcases P with P | P <;> [linarith; exact P.1]
  have go : ∀ v, T v → X j ≤ X' v ∧ 3 * (X' v - X j) ≤ X j - u := fun v hv => by
    rcases tp v hv with g | ⟨g1, -, g2, -⟩
    · rw [g.1, hc v hv]; constructor <;> linarith [S.yt.1]
    · have := g2 y (Or.inl rfl) (by rw [hc v hv]; exact yj)
      rw [hc v hv] at g1 this
      constructor <;> linarith [S.yt.1]
  have dep' : ∀ v, T v → SixGoalEndsMovingWideOn D X' E' v ∨ E' v ≤ d + 4 / 9 * (t - u) := fun v hv => by
    rcases tp v hv with g | ⟨-, nc, -, g | ⟨-, g⟩⟩
    · rw [onRest g, g.2]; exact (dep v hv).imp id fun h => by linarith
    · exact Or.inl g
    · have := g y (Or.inl rfl) (by rw [hc v hv]; exact yj)
      rw [hc v hv] at this
      exact Or.inr (by linarith [(dep v hv).resolve_left nc, S.yt.1])
  rcases h.pick X' with ⟨a1, a2⟩ | ⟨i', j', k', h', c⟩
  · refine ⟨i, j, k, h, Or.inl ?_⟩
    have same : ∀ v, T v → X' v = X' j := fun v hv => by rcases (h.1 v).1 hv with rfl | rfl | rfl <;> [exact a1; rfl; exact a2.symm]
    by_cases re : ∃ v, T v ∧ X' v = X v
    · obtain ⟨v0, hv0, r0⟩ := re
      have r1 : ∀ v, T v → X' v = X v ∧ E' v = E v := fun v hv => (tp v hv).resolve_right fun g => by
        have := g.1
        rw [same v hv, ← same v0 hv0, r0, hc v0 hv0, hc v hv] at this; exact lt_irrefl _ this
      unfold SixGoalEndsMovingWidePhase3
      rw [onRest (r1 i hi), onRest (r1 j hj), onRest (r1 k hk), (r1 i hi).1, (r1 j hj).1, (r1 k hk).1, (r1 i hi).2, (r1 j hj).2, (r1 k hk).2]
      exact ⟨e1, e2, tj, P, d1, d2, d3⟩
    · push Not at re
      have mv := fun v hv => (tp v hv).resolve_left fun g => re v hv g.1
      have nc : ∀ v, T v → ¬ SixGoalEndsMovingWideOn D X E v := fun v hv => (mv v hv).2.1
      have P := P.resolve_right fun P => by rcases P.2 with g | g | g <;> [exact nc i hi g; exact nc j hj g; exact nc k hk g]
      have low : ∀ v, T v → SixGoalEndsMovingWideOn D X' E' v ∨ E' v ≤ d := fun v hv => by
        rcases (mv v hv).2.2.2 with g | ⟨⟨m, hm, -, -, m2⟩, -⟩
        · exact Or.inl g
        · exact Or.inr (m2.le.trans ((dep m hm).resolve_left (nc m hm)))
      obtain ⟨m, hm, mx⟩ := (Finset.univ.filter T).exists_max_image E ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      have hm := (Finset.mem_filter.1 hm).2
      have on : SixGoalEndsMovingWideOn D X' E' m := (mv m hm).2.2.2.resolve_right fun ⟨⟨m', hm', _, m1, _⟩, _⟩ => absurd m1 (not_lt.2 (mx m' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩)))
      refine ⟨a1, a2, tj.trans (go j hj).1, Or.inr ⟨by linarith [(go j hj).2], ?_⟩, low i hi, low j hj, low k hk⟩
      rcases (h.1 m).1 hm with rfl | rfl | rfl
      · exact Or.inl on
      · exact Or.inr (Or.inl on)
      · exact Or.inr (Or.inr on)
  · have hi' : T i' := (h'.1 i').2 (Or.inl rfl)
    have hj' : T j' := (h'.1 j').2 (Or.inr (Or.inl rfl))
    have hk' : T k' := (h'.1 k').2 (Or.inr (Or.inr rfl))
    have g1 := go j' hj'
    refine ⟨i', j', k', h', Or.inr ?_⟩
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact Or.inl ⟨c1, c2, tj.trans (go k' hk').1, Or.inl ⟨by linarith, by linarith [(go k' hk').1]⟩, dep' i' hi', dep' j' hj'⟩
    · refine Or.inr ⟨c1, c2, tj.trans g1.1, ?_, fun _ => Or.inr (Or.inl (by linarith))⟩
      rcases dep' j' hj' with g | g
      · exact Or.inr ⟨g, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

theorem phase2 (h : SixGoalEndsMovingWideThree T i j k) (P : SixGoalEndsMovingWidePhase2 t u d D X E i j k) :
    ∃ i j k, SixGoalEndsMovingWideThree T i j k ∧ (SixGoalEndsMovingWidePhase2 t u d D X' E' i j k ∨ SixGoalEndsMovingWidePhase1 t u d D X' E' N' i j k) := by
  obtain ⟨e1, e2, tk, P, d1, d2⟩ := P
  have ut := S.num.ut
  have hi : T i := (h.1 i).2 (Or.inl rfl)
  have hj : T j := (h.1 j).2 (Or.inr (Or.inl rfl))
  have hk : T k := (h.1 k).2 (Or.inr (Or.inr rfl))
  have max : ∀ v, X v = X j → ∀ w, T w → X w ≤ X v := fun v e w hw => by rcases (h.1 w).1 hw with rfl | rfl | rfl <;> linarith
  have tp := fun v (hv : T v) (e : X v = X j) => S.top R hv (max v e) (by linarith)
  -- `k` is not blind
  have sk : (X' k = X k ∧ E' k = E k) ∨ SixGoalEndsMovingWideSight D X E X' E' (fun v => v = y ∨ T v) k := by
    rcases R.each k (Or.inr hk) with g | g | ⟨nN, a, r, B⟩
    · exact Or.inl g
    · exact Or.inr g
    · exfalso
      have Tr := (S.blind R nN (Or.inr hk) B).2.1
      have cr := B.cr
      have rj : X r = X j := by rcases (h.1 r).1 Tr with rfl | rfl | rfl <;> [exact e1; rfl; exact absurd cr (lt_irrefl _)]
      exact h.2.1 ((B.only i (Or.inr hi) (e1.trans rj.symm)).trans (B.only j (Or.inr hj) rj.symm).symm)
  have k1 := (S.mono (Or.inr hk) sk).1
  have k2 : 3 * (X' k - X k) < X j - X k := by
    rcases sk with g | g
    · rw [g.1]; linarith
    · have a1 := sixGoalEndsMovingWide_absR (g.near j (Or.inr hj) e2.ne') e2
      linarith [le_abs_self (X' k - X k)]
  have go : ∀ v, T v → X v = X j → X j ≤ X' v ∧ 3 * (X' v - X j) ≤ X j - X k := fun v hv e => by
    rcases tp v hv e with g | ⟨g1, -, g2, -⟩
    · rw [g.1, e]; constructor <;> linarith
    · have := g2 k (Or.inr hk) (by rw [e]; exact e2)
      rw [e] at g1 this
      constructor <;> linarith
  have d43 : X j - X k ≤ 16 / 27 * (t - u) := by rcases P with P | P <;> [linarith [P.2]; exact P.2.1]
  have sum : X j + (X j - X k) / 3 ≤ u + 172 / 81 * (t - u) := by rcases P with P | P <;> linarith [P.1, P.2]
  have one : ∀ v w, T v → T w → w ≠ v → X v = X j → X w = X j → (∀ x, T x ↔ x = v ∨ x = w ∨ x = k) → (SixGoalEndsMovingWideOn D X E w ∨ E w ≤ d + 4 / 9 * (t - u)) → X' v < X' w → SixGoalEndsMovingWidePhase1 t u d D X' E' N' v w k := fun v w hv hw _ ev ew _ dw lt => by
    have g1 := go w hw ew
    have g0 := go v hv ev
    refine ⟨lt, by linarith, by linarith, ?_, fun e => absurd e (by linarith : X' k < X' v).ne'⟩
    rcases tp w hw ew with g | ⟨-, nc, -, g | ⟨-, g⟩⟩
    · rw [onRest g, g.2]
      rcases dw with a | a
      · exact Or.inr ⟨a, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨g, by linarith⟩
    · have := g k (Or.inr hk) (by rw [ew]; exact e2)
      rw [ew] at this
      exact Or.inl ⟨by linarith, by linarith [dw.resolve_left nc]⟩
  have gi := go i hi e1
  have gj := go j hj rfl
  rcases lt_trichotomy (X' i) (X' j) with lt | eq | lt
  · exact ⟨i, j, k, h, Or.inr (one i j hi hj h.2.1.symm e1 rfl h.1 d2 lt)⟩
  · refine ⟨i, j, k, h, Or.inl ?_⟩
    by_cases re : X' j = X j
    · have rj := (tp j hj rfl).resolve_right fun g => by have := g.1; rw [re] at this; exact lt_irrefl _ this
      have ri := (tp i hi e1).resolve_right fun g => by have := g.1; rw [eq, re, e1] at this; exact lt_irrefl _ this
      refine ⟨eq, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [onRest ri, onRest rj, re]
        rcases P with P | P
        · exact Or.inl ⟨P.1, by linarith [P.2]⟩
        · exact Or.inr ⟨P.1, by linarith [P.2.1], P.2.2⟩
      · rw [onRest ri, ri.2]; exact d1
      · rw [onRest rj, rj.2]; exact d2
    · have mj := (tp j hj rfl).resolve_left fun g => re g.1
      have mi := (tp i hi e1).resolve_left fun g => re (by rw [← eq, g.1, e1])
      have P := P.resolve_right fun P => by rcases P.2.2 with g | g <;> [exact mi.2.1 g; exact mj.2.1 g]
      have ei := d1.resolve_left mi.2.1
      have ej := d2.resolve_left mj.2.1
      have who : ∀ m, T m → X m = X j → m = i ∨ m = j := fun m hm e => by rcases (h.1 m).1 hm with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd e e2.ne]
      refine ⟨eq, by linarith, by linarith, Or.inr ⟨by linarith [P.1, P.2], by linarith [P.2], ?_⟩, ?_, ?_⟩
      · rcases le_total (E i) (E j) with le | le
        · refine Or.inr (mj.2.2.2.resolve_right fun ⟨⟨m, hm, m0, m1, _⟩, _⟩ => ?_)
          rcases who m hm m0 with rfl | rfl <;> linarith
        · refine Or.inl (mi.2.2.2.resolve_right fun ⟨⟨m, hm, m0, m1, _⟩, _⟩ => ?_)
          rcases who m hm (m0.trans e1) with rfl | rfl <;> linarith
      · refine mi.2.2.2.imp id fun ⟨⟨m, hm, m0, _, m2⟩, _⟩ => ?_
        rcases who m hm (m0.trans e1) with rfl | rfl <;> linarith
      · refine mj.2.2.2.imp id fun ⟨⟨m, hm, m0, _, m2⟩, _⟩ => ?_
        rcases who m hm m0 with rfl | rfl <;> linarith
  · exact ⟨j, i, k, h.perm.1, Or.inr (one j i hj hi h.2.1 rfl e1 h.perm.1.1 d1 lt)⟩

/-- **The robot that is alone outermost stays so**; it rests or goes to the circle. -/
theorem loneNext (hj : T j) (tj : t ≤ X j) (alone : ∀ v, T v → v ≠ j → X v < X j) : ((X' j = X j ∧ E' j = E j) ∨ (¬ SixGoalEndsMovingWideOn D X E j ∧ SixGoalEndsMovingWideOn D X' E' j ∧ 3 * (X' j - X j) ≤ X j - u)) ∧ X j ≤ X' j ∧ ∀ v, T v → v ≠ j → X' v < X' j := by
  have max : ∀ w, T w → X w ≤ X j := fun w hw => by
    rcases eq_or_ne w j with rfl | h
    · exact le_rfl
    · exact (alone w hw h).le
  have tp := S.top R hj max tj
  have up : X j ≤ X' j := by rcases tp with g | g <;> [exact g.1.ge; exact g.1.le]
  refine ⟨tp.imp id fun ⟨_, nc, g2, g⟩ => ⟨nc, g.resolve_right fun ⟨⟨m, hm, m0, m1, _⟩, _⟩ => (eq_or_ne m j).elim (fun h => by rw [h] at m1; exact lt_irrefl _ m1) fun h => absurd m0 (alone m hm h).ne, by linarith [g2 y (Or.inl rfl) (by linarith [S.yt.2]), S.yt.1]⟩, up, fun v hv vj => ?_⟩
  have lt := alone v hv vj
  rcases R.each v (Or.inr hv) with g | g | ⟨nN, k, r, B⟩
  · rw [g.1]; linarith
  · have a1 := sixGoalEndsMovingWide_absR (g.near j (Or.inr hj) lt.ne') lt
    linarith [le_abs_self (X' v - X v)]
  · obtain ⟨-, Tr, -, h⟩ := S.blind R nN (Or.inr hv) B
    linarith [max r Tr]

theorem phase1 (h : SixGoalEndsMovingWideThree T i j k) (P : SixGoalEndsMovingWidePhase1 t u d D X E N i j k) : SixGoalEndsMovingWidePhase1 t u d D X' E' N' i j k := by
  obtain ⟨e1, e2, tj, P, Q⟩ := P
  have hi : T i := (h.1 i).2 (Or.inl rfl)
  have hj : T j := (h.1 j).2 (Or.inr (Or.inl rfl))
  have hk : T k := (h.1 k).2 (Or.inr (Or.inr rfl))
  obtain ⟨g, up, al⟩ := S.loneNext R hj tj fun v hv vj => by rcases (h.1 v).1 hv with rfl | rfl | rfl <;> [exact e1; exact absurd rfl vj; exact e2]
  refine ⟨al i hi h.2.1, al k hk h.2.2.2.symm, tj.trans up, ?_, fun e => ?_⟩
  · rcases g with g | ⟨nc, g1, g2⟩
    · rw [onRest g, g.1, g.2]; exact P
    · have P := P.resolve_right fun P => nc P.1
      exact Or.inr ⟨g1, by linarith [P.1]⟩
  · by_cases n : N'
    · exact Or.inl n
    have ni := (R.near (Or.inr hi)).resolve_right n
    have nk := (R.near (Or.inr hk)).resolve_right n
    have e0 : X i = X k := by
      rcases lt_trichotomy (X i) (X k) with a | a | a
      · exact absurd e (order (Or.inr hi) (Or.inr hk) ni nk a).ne
      · exact a
      · exact absurd e (order (Or.inr hk) (Or.inr hi) nk ni a).ne'
    right
    rcases g with g | ⟨-, g1, -⟩
    · rw [onRest g, g.1]; exact (Q e0).resolve_left fun a => n (R.keep a)
    · exact Or.inr g1

theorem markNext : (∀ v, T v → t ≤ X' v) ∨ ∃ j, T j ∧ (∀ v, T v → v ≠ j → X' v < X' j) ∧ (SixGoalEndsMovingWideOn D X' E' j ∨
    ((∀ v, T v → X' v < t → E' j < E' v) ∧ (N' ∨ (E' j ≤ E' y ∧ (SixGoalEndsMovingWideOn D X' E' y → E' j < E' y))))) := by
  by_cases all : ∀ v, T v → t ≤ X' v
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨v0, hv0, lt0⟩ := all
  have hy : y = y ∨ T y := Or.inl rfl
  have ut := S.num.ut
  have ne : ∀ {v w}, X v < X w → v ≠ w := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  -- the blind robots: who is alone outermost is not lower than the ends of the view
  have view : ¬ N → ∀ v k r, T v → SixGoalEndsMovingWideBlind D X E X' E' (fun v => v = y ∨ T v) N' v k r → ∃ j, T j ∧ (∀ w, T w → w ≠ j → X w < X j) ∧ E j ≤ E r ∧ (T k → j = r) := fun nN v k r hv B => by
    obtain ⟨-, Tr, -, -⟩ := S.blind R nN (Or.inr hv) B
    obtain ⟨a, b, c, h, -⟩ := S.phase
    have cr := B.cr
    have ck := B.ck
    obtain ⟨g, Tg, gv, gr⟩ : ∃ g, T g ∧ g ≠ v ∧ g ≠ r := by
      by_contra no
      push Not at no
      have h1 := no a ((h.1 a).2 (Or.inl rfl))
      have h2 := no b ((h.1 b).2 (Or.inr (Or.inl rfl)))
      have h3 := no c ((h.1 c).2 (Or.inr (Or.inr rfl)))
      obtain ⟨-, ab, ac, bc⟩ := h
      by_cases p1 : a = v
      · have q2 := h2 (by rw [← p1]; exact ab.symm)
        have q3 := h3 (by rw [← p1]; exact ac.symm)
        exact bc (q2.trans q3.symm)
      · have q1 := h1 p1
        by_cases p2 : b = v
        · exact ac (q1.trans (h3 (by rw [← p2]; exact bc.symm)).symm)
        · exact ab (q1.trans (h2 p2).symm)
    have al : ∀ w, T w → w = g ∨ w = v ∨ w = r := fun w hw => h.all Tg hv Tr gv gr (ne cr) hw
    rcases lt_trichotomy (X g) (X r) with a | a | a
    · refine ⟨r, Tr, fun w hw wr => ?_, le_rfl, fun _ => rfl⟩
      rcases al w hw with rfl | rfl | rfl <;> [exact a; exact cr; exact absurd rfl wr]
    · exact absurd (B.only g (Or.inr Tg) a) gr
    · refine ⟨g, Tg, fun w hw wr => ?_, B.far g (Or.inr Tg) a, fun Tk => ?_⟩
      · rcases al w hw with rfl | rfl | rfl <;> [exact absurd rfl wr; exact cr.trans a; exact a]
      · rcases al k Tk with rfl | rfl | rfl <;> linarith
  -- who is alone outermost
  have key : ∃ j, T j ∧ (∀ v, T v → v ≠ j → X v < X j) ∧ (SixGoalEndsMovingWideOn D X E j ∨ ((∀ v, T v → X' v < t → E j < E' v) ∧ (N' ∨ (E j ≤ E y ∧ (SixGoalEndsMovingWideOn D X E y → E j < E y))))) := by
    -- the mark of the old state, for the robots that see an end
    have blindE : ∀ j, T j → (∀ v, T v → v ≠ j → X v < X j) → ¬ N → ∀ v k r, T v → SixGoalEndsMovingWideBlind D X E X' E' (fun v => v = y ∨ T v) N' v k r → E j < E' v := fun j hj alj nN v k r hv B => by
      obtain ⟨j', hj', al', le, -⟩ := view nN v k r hv B
      have : j' = j := by
        by_contra c
        have a1 := alj j' hj' c
        have a2 := al' j hj (Ne.symm c)
        linarith
      subst this
      exact le.trans_lt B.dn
    rcases S.mark with m | ⟨j, hj, alj, m⟩
    · rcases R.each v0 (Or.inr hv0) with g | g | ⟨nN, k, r, B⟩
      · rw [g.1] at lt0; exact absurd (m v0 hv0) (not_le.2 lt0)
      · exact absurd ((m v0 hv0).trans (S.mono (Or.inr hv0) (Or.inr g)).1) (not_le.2 lt0)
      · obtain ⟨j, hj, alj, le, -⟩ := view nN v0 k r hv0 B
        refine ⟨j, hj, alj, Or.inr ⟨fun v hv lt => ?_, ?_⟩⟩
        · rcases R.each v (Or.inr hv) with g | g | ⟨-, k', r', B'⟩
          · rw [g.1] at lt; exact absurd (m v hv) (not_le.2 lt)
          · exact absurd ((m v hv).trans (S.mono (Or.inr hv) (Or.inr g)).1) (not_le.2 lt)
          · exact blindE j hj alj nN v k' r' hv B'
        · rcases B.kind with nr | g
          swap
          · exact Or.inl g.1
          have k1 := (S.blind R nN (Or.inr hv0) B).2.2.1
          have ky : k = y := B.ki.resolve_right fun Tk => by linarith [m k Tk]
          subst ky
          refine Or.inr ⟨by rw [B.lev]; exact le, fun on => ?_⟩
          exfalso
          obtain ⟨g, hg, -, g0, gc⟩ := B.hid
          have Tg : T g := hg.resolve_left fun h => gc (h ▸ on)
          have a1 := sixGoalEndsMovingWide_absL (nr g hg g0.ne) g0
          linarith [neg_abs_le (X' v0 - X v0), m g Tg]
    · refine ⟨j, hj, alj, m.imp id fun ⟨m1, m2⟩ => ⟨fun v hv lt => ?_, m2.imp R.keep id⟩⟩
      rcases R.each v (Or.inr hv) with g | g | ⟨nN, k, r, B⟩
      · rw [g.1] at lt; rw [g.2]; exact m1 v hv lt
      · have := S.mono (Or.inr hv) (Or.inr g)
        exact (m1 v hv (this.1.trans_lt lt)).trans_le this.2
      · exact blindE j hj alj nN v k r hv B
  obtain ⟨j, hj, alj, m⟩ := key
  have tj : t ≤ X j := by
    obtain ⟨a, b, c, h, P⟩ := S.phase
    have hb : T b := (h.1 b).2 (Or.inr (Or.inl rfl))
    have : X b ≤ X j := by
      rcases eq_or_ne b j with rfl | g
      · exact le_rfl
      · exact (alj b hb g).le
    rcases P with ⟨-, -, a, -⟩ | ⟨-, a, b, -⟩ | ⟨-, -, a, -⟩ <;> linarith
  obtain ⟨g, -, al⟩ := S.loneNext R hj tj alj
  refine ⟨j, hj, al, ?_⟩
  rcases g with g | ⟨-, g, -⟩
  swap
  · exact Or.inl g
  rw [onRest g, g.2]
  refine m.imp id fun ⟨m1, m2⟩ => ⟨m1, m2.imp id fun ⟨a, b⟩ => ?_⟩
  rcases R.each y hy with h | h | ⟨nN, k, r, B⟩
  · rw [onRest h, h.2]; exact ⟨a, b⟩
  · exact ⟨a.trans h.down.le, fun _ => a.trans_lt h.down⟩
  · exact absurd (S.blind R nN hy B).1 S.yT

/-- **One round: the state goes on.** -/
theorem next : SixGoalEndsMovingWideState W t u d D T y N' X' E' := by
  refine ⟨S.num, S.yT, R.low, fun v hv => S.discNext R hv, fun v hv => S.leftNext R hv, S.fourthNext R, ?_, S.markNext R⟩
  obtain ⟨i, j, k, h, P | P | P⟩ := S.phase
  · exact S.phase3 R h P
  · obtain ⟨i, j, k, h, P⟩ := S.phase2 R h P
    exact ⟨i, j, k, h, Or.inr P⟩
  · exact ⟨i, j, k, h, Or.inr (Or.inr (S.phase1 R h P))⟩

end SixGoalEndsMovingWideState

end State


/-! ## The state in a run -/

section Runs

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {W t u d o : ℝ} {a b e f i j k v w x y z : Fin n} {r : ℕ}

/-- **The state in one configuration**, seen from the end `e` that rested: the fourth robot is `y`, and no robot is at a rational place of the circle. -/
structure SixGoalEndsMovingWideAt (W t u d o : ℝ) (p : Config n) (e f y : Fin n) : Prop where
  H : Pair o p e f
  yi : y ≠ e ∧ y ≠ f
  irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v)
  S : SixGoalEndsMovingWideState W t u d (sixGoalEndsMovingWideCol o p e f) (fun v => (v ≠ e ∧ v ≠ f) ∧ v ≠ y) y (SixGoalInsideMovesDead p e f) (sixGoalEndsMovingWideCol o p e) (sixGoalEndsMovingWideDep p e)

theorem sixGoalEndsMovingWide_inner (yi : y ≠ e ∧ y ≠ f) : (fun v : Fin n => v ≠ e ∧ v ≠ f) = fun v => v = y ∨ ((v ≠ e ∧ v ≠ f) ∧ v ≠ y) := by
  funext v
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · by_cases e : v = y
    · exact Or.inl e
    · exact Or.inr ⟨h, e⟩
  · rcases h with rfl | h
    · exact yi
    · exact h.1

theorem SixGoalEndsMovingWideAt.disc (A : SixGoalEndsMovingWideAt W t u d o p e f y) (v : Fin n) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) :=
  (sixGoalEndsMovingWide_disc A.H.ho A.H.lev).2 (A.S.disc v (by have := congrFun (sixGoalEndsMovingWide_inner A.yi) v; exact this ▸ ⟨ve, vf⟩))

/-- **One round of the state**, before `Goal3`. -/
theorem SixGoalEndsMovingWideAt.step (A : SixGoalEndsMovingWideAt W t u d o p e f y) (R : SixGoalEveryStartRound χ col τ s o p q e f) (hq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p e f v) (four : (fiveQuietInner e f).card = 4) : SixGoalEndsMovingWideAt W t u d o q e f y := by
  have H := R.old
  have ho := H.ho
  have hI := sixGoalEndsMovingWide_inner A.yi
  have mem : ∀ v, (v = y ∨ ((v ≠ e ∧ v ≠ f) ∧ v ≠ y)) → v ≠ e ∧ v ≠ f := fun v h => by have := congrFun hI v; exact this ▸ h
  have eX : sixGoalEndsMovingWideCol o q e = fun v => o * p e 0 - o * q v 0 := by funext v; unfold sixGoalEndsMovingWideCol; rw [R.ee]
  have eE : sixGoalEndsMovingWideDep q e = fun v => p e 1 - q v 1 := by funext v; unfold sixGoalEndsMovingWideDep; rw [R.ee]
  have eD : sixGoalEndsMovingWideCol o q e f = sixGoalEndsMovingWideCol o p e f := by unfold sixGoalEndsMovingWideCol; rw [R.ee, R.ef]
  have round : ∀ N' : Prop, (SixGoalInsideMovesDead p e f → N') → (∀ x k r h h', SixGoalInsideMovesLong o p e f x k r h h' (q x) → N') →
      SixGoalEndsMovingWideRound (sixGoalEndsMovingWideCol o p e f) (fun v => (v ≠ e ∧ v ≠ f) ∧ v ≠ y) y (SixGoalInsideMovesDead p e f) N' (sixGoalEndsMovingWideCol o p e) (sixGoalEndsMovingWideDep p e) (fun v => o * p e 0 - o * q v 0) (fun v => p e 1 - q v 1) := fun N' n1 n2 => by
    refine ⟨fun v w _ _ h1 h2 => R.inj (P_ext ((sixGoalEndsMovingWide_colEq ho).1 h1) (by unfold sixGoalEndsMovingWideDep at h2; linarith)), fun v hv => ?_, n1, fun v hv => ?_⟩
    · have := R.new.low v (mem v hv).1 (mem v hv).2
      rw [R.ee] at this
      show 0 < p e 1 - q v 1
      linarith
    by_cases hm : q v = p v
    · left; constructor
      · show o * p e 0 - o * q v 0 = _; rw [hm]; rfl
      · show p e 1 - q v 1 = _; rw [hm]; rfl
    rw [← hI]
    by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
    · exact Or.inr (Or.inl (sixGoalEndsMovingWide_sight R ins A.disc A.irr (mem v hv) so hm).1)
    · obtain ⟨na, nb⟩ := not_or.1 so
      obtain ⟨k, r, B, -⟩ := sixGoalEndsMovingWide_blind R four A.disc (mem v hv) na nb hm (n2 v)
      exact Or.inr (Or.inr ⟨fun D => so (D.1 v (mem v hv).1 (mem v hv).2), k, r, B⟩)
  have irr : ∀ v, v ≠ e → v ≠ f → OnCirc (q e) (q f) (q v) → ¬ FiveSingleBlindRat (q e) (q f) (q v) := fun v v1 v2 => by
    rw [R.ee, R.ef]
    by_cases hm : q v = p v
    · rw [hm]; exact A.irr v v1 v2
    by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
    · exact (sixGoalEndsMovingWide_sight R ins A.disc A.irr ⟨v1, v2⟩ so hm).2
    · obtain ⟨na, nb⟩ := not_or.1 so
      obtain ⟨k, r, -, h⟩ := sixGoalEndsMovingWide_blind (N := True) R four A.disc ⟨v1, v2⟩ na nb hm fun _ _ _ _ _ => trivial
      exact h
  -- first nobody leaves the disc; so the round is clean, and what a long step does is known
  have S1 := A.S.next (round True (fun _ => trivial) fun _ _ _ _ _ _ => trivial)
  have Dq : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (q v) := fun v v1 v2 =>
    (sixGoalEndsMovingWide_disc ho H.lev).2 (S1.disc v (by have := congrFun hI v; exact this ▸ ⟨v1, v2⟩))
  have C : SixGoalInsideMovesClean χ col τ s o p q e f := ⟨R, hq, four, A.disc, Dq, ins, fun v v1 v2 h1 h2 => absurd h2 (A.irr v v1 v2 h1)⟩
  refine ⟨R.new, A.yi, irr, ?_⟩
  rw [eD, eX, eE]
  exact A.S.next (round _ C.dead fun x k r h h' L => C.long L)

/-- **`Goal3` from the state**, and the `Pair` stays until then, for six robots. -/
theorem sixGoalEndsMovingWide_done {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {e f y : Fin 6} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (A : SixGoalEndsMovingWideAt W t u d o (c r) e f y) :
    ∃ g, r ≤ g ∧ Goal3 6 m col (c g) ∧ ∀ t, r ≤ t → t ≤ g → Pair o (c t) e f := by
  have four := sixGoalEndsNever_card A.H.ne.symm
  have B : ∀ g, r ≤ g → (∀ t, r ≤ t → t < g → ¬ Goal3 6 m col (c t)) → SixGoalEndsMovingWideAt W t u d o (c g) e f y := fun g h => by
    induction g, h using Nat.le_induction with
    | base => exact fun _ => A
    | succ g h ih =>
      intro nG
      have A := ih fun t h1 h2 => nG t h1 (by omega)
      have K := sixGoalEndsPairStays_keep hχ hr A.H A.disc (nG g h (by omega))
      obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr A.H K A.disc A.yi
      obtain ⟨t, hs, es⟩ := hr.step g
      exact A.step ⟨hχ, hr.inj g, hs, es, A.H, K, ea, eb⟩ (hr.inj (g + 1)) (sixGoalEndsLate_loose A.H A.disc (nG g h (by omega))) four
  exact sixGoalEndsPairStays_done hχ hr A.yi fun g h nG => ⟨(B g h nG).H, (B g h nG).disc⟩

/-- **The state from numbers on one configuration**: three robots in one column at the distance `t` from the end `e`, the fourth one at the distance `u` nearer to it. -/
theorem sixGoalEndsMovingWide_begin (H : Pair o p e f) (N : SixGoalEndsMovingWideNum W t u d (sixGoalEndsMovingWideCol o p e f)) (all : ∀ v, (v ≠ e ∧ v ≠ f) ↔ v = i ∨ v = j ∨ v = k ∨ v = y) (dis : i ≠ j ∧ i ≠ k ∧ j ≠ k) (ny : y ≠ i ∧ y ≠ j ∧ y ≠ k)
    (hy : sixGoalEndsMovingWideCol o p e y = u) (dy : sixGoalEndsMovingWideDep p e y ^ 2 ≤ 3 * W * u) (ht : ∀ v, v = i ∨ v = j ∨ v = k → sixGoalEndsMovingWideCol o p e v = t ∧ sixGoalEndsMovingWideDep p e v ≤ d) : SixGoalEndsMovingWideAt W t u d o p e f y := by
  have yi : y ≠ e ∧ y ≠ f := (all y).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hT : ∀ v, ((v ≠ e ∧ v ≠ f) ∧ v ≠ y) ↔ v = i ∨ v = j ∨ v = k := fun v => by
    rw [all]
    constructor
    · rintro ⟨h | h | h | h, h'⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, ny.1.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), ny.2.1.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ny.2.2.symm⟩
  have u0 := N.u0
  have ut := N.ut
  have t0 := u0.trans ut
  have pos : ∀ v, v = y ∨ ((v ≠ e ∧ v ≠ f) ∧ v ≠ y) → 0 < sixGoalEndsMovingWideDep p e v := fun v hv => by
    have hv : v ≠ e ∧ v ≠ f := by rcases hv with rfl | hv <;> [exact yi; exact hv.1]
    unfold sixGoalEndsMovingWideDep; linarith [H.low v hv.1 hv.2]
  have sm : ∀ v, v = y ∨ ((v ≠ e ∧ v ≠ f) ∧ v ≠ y) → sixGoalEndsMovingWideDep p e v ^ 2 < sixGoalEndsMovingWideCol o p e v * (sixGoalEndsMovingWideCol o p e f - sixGoalEndsMovingWideCol o p e v) := fun v hv => by
    rcases hv with rfl | hv
    · rw [hy]
      nlinarith [mul_pos u0 t0, mul_nonneg u0.le (sub_nonneg.2 N.far), mul_nonneg u0.le (sub_nonneg.2 N.tW), mul_pos u0 (sub_pos.2 ut)]
    · obtain ⟨h1, h2⟩ := ht v ((hT v).1 hv)
      have h3 := pow_le_pow_left₀ (pos v (Or.inr hv)).le h2 2
      rw [h1]
      nlinarith [N.dt, mul_nonneg t0.le (sub_nonneg.2 N.far), mul_nonneg t0.le (sub_nonneg.2 N.tW), mul_pos t0 t0]
  refine ⟨H, yi, fun v v1 v2 h => ?_, ⟨N, fun h => h.2 rfl, pos, fun v hv => (sm v hv).le, fun v hv => by rw [(ht v ((hT v).1 hv)).1]; exact ut, Or.inl ⟨hy, dy⟩, ⟨i, j, k, ⟨hT, dis⟩, Or.inl ?_⟩, Or.inl fun v hv => (ht v ((hT v).1 hv)).1.ge⟩⟩
  · exact absurd ((sixGoalEndsMovingWide_circ H.ho H.lev).1 h) (sm v (by have := congrFun (sixGoalEndsMovingWide_inner yi) v; exact this ▸ ⟨v1, v2⟩)).ne
  · have h1 := ht i (Or.inl rfl)
    have h2 := ht j (Or.inr (Or.inl rfl))
    have h3 := ht k (Or.inr (Or.inr rfl))
    exact ⟨h1.1.trans h2.1.symm, h2.1.trans h3.1.symm, h2.1.ge, Or.inl h2.1.le, Or.inr h1.2, Or.inr h2.2, Or.inr h3.2⟩

end Runs

/-! ## The state right after a late way out of one end -/

section Late

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {W D o : ℝ} {a b e f i j k v w x y z : Fin n} {s : ℕ}

/-- `SixGoalEndsEpochsNear` seen from one end: `x` is the distance to its column, `h` the depth and `W` the distance of the ends. -/
def SixGoalEndsMovingWideNear (W x h : ℝ) : Prop := 0 ≤ x ∧ x ≤ W ∧ h ^ 2 ≤ 3 * W * x ∧ h ^ 2 ≤ 3 * W * (W - x)

/-- **The state after the round `s`**, seen from the end `e` that rests in it: the end `f` goes out, the robots `i`, `j`, `k` share a column after the round and shared one before it, and `y` is nearer to `e` after it.  The distance of the ends grows at least by the factor 6. -/
theorem sixGoalEndsMovingWide_late (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e)
    (N : ∀ v, v ≠ e ∧ v ≠ f → SixGoalEndsMovingWideNear (sixGoalEndsMovingWideCol o (c s) e f) (sixGoalEndsMovingWideCol o (c s) e v) (sixGoalEndsMovingWideDep (c s) e v))
    (L : ∀ v, v ≠ e ∧ v ≠ f → SeesOpaque (c s) v e ∨ SeesOpaque (c s) v f → c (s + 1) v ≠ c s v → SixGoalEndsMovingWideNear (sixGoalEndsMovingWideCol o (c s) e f) (sixGoalEndsMovingWideCol o (c (s + 1)) e v) (sixGoalEndsMovingWideDep (c (s + 1)) e v))
    (out : sixGoalEndsMovingWideCol o (c s) e f < sixGoalEndsMovingWideCol o (c (s + 1)) e f) (all : ∀ v, (v ≠ e ∧ v ≠ f) ↔ v = i ∨ v = j ∨ v = k ∨ v = y) (dis : i ≠ j ∧ i ≠ k ∧ j ≠ k) (ny : y ≠ i ∧ y ≠ j ∧ y ≠ k)
    (b1 : c s i 0 = c s j 0 ∧ c s j 0 = c s k 0) (a1 : c (s + 1) i 0 = c (s + 1) j 0 ∧ c (s + 1) j 0 = c (s + 1) k 0) (lt : sixGoalEndsMovingWideCol o (c (s + 1)) e y < sixGoalEndsMovingWideCol o (c (s + 1)) e i) :
    ∃ t u d, SixGoalEndsMovingWideAt (sixGoalEndsMovingWideCol o (c s) e f) t u d o (c (s + 1)) e f y ∧ ∀ v, v = i ∨ v = j ∨ v = k → 6 * sixGoalEndsMovingWideCol o (c s) e f + 5 * sixGoalEndsMovingWideDep (c s) e v ≤ sixGoalEndsMovingWideCol o (c (s + 1)) e f := by
  obtain ⟨g, hs, es⟩ := hr.step s
  have hp := hr.inj s
  have ho := H.ho
  obtain ⟨p, hpp⟩ : ∃ p, p = c s := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = c (s + 1) := ⟨_, rfl⟩
  rw [← hpp] at H N L b1 out ee es hp ⊢
  rw [← hqq] at K L a1 lt out ee es ⊢
  have H' := Pair.swap H
  have lev := H.lev
  have iT : ∀ v, v = i ∨ v = j ∨ v = k → v ≠ e ∧ v ≠ f := fun v h => (all v).2 (h.imp id fun h => h.imp id Or.inl)
  have tri : ∀ v, v ≠ e ∧ v ≠ f → (v = i ∨ v = j ∨ v = k) ∨ v = y := fun v h => by
    rcases (all v).1 h with g | g | g | g
    exacts [Or.inl (Or.inl g), Or.inl (Or.inr (Or.inl g)), Or.inl (Or.inr (Or.inr g)), Or.inr g]
  have hi := iT i (Or.inl rfl)
  have hj := iT j (Or.inr (Or.inl rfl))
  have hk := iT k (Or.inr (Or.inr rfl))
  have hy : y ≠ e ∧ y ≠ f := (all y).2 (Or.inr (Or.inr (Or.inr rfl)))
  have cp : ∀ v, v = i ∨ v = j ∨ v = k → p v 0 = p i 0 := fun v h => by rcases h with rfl | rfl | rfl <;> [rfl; exact b1.1.symm; exact (b1.1.trans b1.2).symm]
  have cq : ∀ v, v = i ∨ v = j ∨ v = k → q v 0 = q i 0 := fun v h => by rcases h with rfl | rfl | rfl <;> [rfl; exact a1.1.symm; exact (a1.1.trans a1.2).symm]
  -- two robots of the circle in one column
  have notAll : ¬ (OnCirc (p e) (p f) (p i) ∧ OnCirc (p e) (p f) (p j)) := fun h => dis.1 (sixGoalEndsBothOne_twice hp H hi hj h.1 h.2 b1.1)
  have near : ∀ v, v = i ∨ v = j ∨ v = k → SeesOpaque p v e ∨ SeesOpaque p v f → SixGoalInsideNear p v (q v) := fun v hv so => by
    rw [es]
    refine (sixGoalEndsBothOne_kind hχ hp H hs (iT v hv) so).resolve_right fun ⟨h1, h2⟩ => ?_
    obtain ⟨w, hw, wv⟩ : ∃ w, (w = i ∨ w = j ∨ w = k) ∧ w ≠ v := by
      by_cases h : v = i
      · exact ⟨j, Or.inr (Or.inl rfl), by rw [h]; exact dis.1.symm⟩
      · exact ⟨i, Or.inl rfl, Ne.symm h⟩
    by_cases sw : SeesOpaque p v w
    · exact wv (sixGoalEndsBothOne_twice hp H (iT w hw) (iT v hv) (h2 w (iT w hw).1 (iT w hw).2 wv sw) h1 ((cp w hw).trans (cp v hv).symm))
    obtain ⟨z, zv, -, B, sz⟩ := StageInside.nearest hp sw
    have hz := sixGoalEndsBothOne_betweenLow H (iT v hv) (iT w hw) B
    refine zv (sixGoalEndsBothOne_twice hp H hz (iT v hv) (h2 z hz.1 hz.2 zv sz) h1 ?_)
    obtain ⟨t, -, -, e0, -⟩ := B
    rw [e0, cp w hw, cp v hv]; ring
  -- `y` was not further from `e` than the column
  have yi : sixGoalEndsMovingWideCol o p e y ≤ sixGoalEndsMovingWideCol o p e i := by
    by_contra h
    unfold sixGoalEndsMovingWideCol at h lt
    push Not at h
    have se : SeesOpaque p i e := sixGoalEndsShared_sees hp H hi fun v v1 v2 => by
      rcases tri v ⟨v1, v2⟩ with g | rfl
      · rw [cp v g]
      · linarith
    have sf : SeesOpaque p y f := sixGoalEndsShared_sees hp H' hy.symm fun v v1 v2 => by
      rcases tri v ⟨v2, v1⟩ with g | rfl
      · rw [cp v g]; linarith
      · exact le_rfl
    have ny' : SixGoalInsideNear p y (q y) := by
      rw [es]
      refine (sixGoalEndsBothOne_kind hχ hp H hs hy (Or.inr sf)).resolve_right fun ⟨h1, h2⟩ => notAll ?_
      have see : ∀ v, v = i ∨ v = j ∨ v = k → SeesOpaque p y v := fun v hv => by
        by_contra ns
        obtain ⟨z, zy, -, B, -⟩ := StageInside.nearest hp ns
        have hz := sixGoalEndsBothOne_betweenLow H hy (iT v hv) B
        have zc : p z 0 = p i 0 := cp z ((tri z hz).resolve_right zy)
        have := (sixGoalCircle_betweenCol (o := o) B (by rw [cp v hv]; linarith)).2
        rw [zc, cp v hv] at this; exact lt_irrefl _ this
      exact ⟨h2 i hi.1 hi.2 ny.1.symm (see i (Or.inl rfl)), h2 j hj.1 hj.2 ny.2.1.symm (see j (Or.inr (Or.inl rfl)))⟩
    have := sixGoalInside_order ho ny' (near i (Or.inl rfl) (Or.inl se)) (by linarith)
    linarith
  unfold sixGoalEndsMovingWideCol at yi
  have cols : ∀ v, v ≠ e ∧ v ≠ f → o * p i 0 ≤ o * p v 0 := fun v hv => by
    rcases tri v hv with g | rfl
    · rw [cp v g]
    · linarith
  have sf : ∀ v, v ≠ e ∧ v ≠ f → p v 0 = p i 0 → SeesOpaque p v f := fun v hv h => sixGoalEndsShared_sees hp H' hv.symm fun w w1 w2 => by rw [h]; linarith [cols w ⟨w2, w1⟩]
  have sy : SeesOpaque p y e := sixGoalEndsShared_sees hp H hy fun v v1 v2 => by
    rcases tri v ⟨v1, v2⟩ with g | rfl
    · rw [cp v g]; linarith
    · exact le_rfl
  have far : ∀ v, v ≠ e ∧ v ≠ f → p v 0 = p i 0 → 6 * sixGoalEndsMovingWideCol o p e f + 5 * sixGoalEndsMovingWideDep p e v ≤ sixGoalEndsMovingWideCol o q e f := fun v hv h => by
    obtain ⟨l, -, hl⟩ := Finset.univ.exists_min_image (fun v => p v 1) ⟨i, Finset.mem_univ i⟩
    have c3 : ({i, j, k} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨i, j, k, dis.1, dis.2.1, dis.2.2, rfl⟩
    have F := (sixGoalEndsMovingThree_far (χ := χ) (m := m) (col := col) (τ := σ s) (A := {i, j, k}) (v := v) (δ := p f 1 - p l 1) hp H' hs (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      exact ⟨(iT w hw).2, (iT w hw).1, StageInside.sees_symm (sf w (iT w hw) (cp w hw))⟩) hv.symm (StageInside.sees_symm (sf v hv h)) (fun x => by linarith [hl x (Finset.mem_univ x)]) (by
        rw [← es]; unfold sixGoalEndsMovingWideCol at out; rw [ee] at out; linarith)).1
    rw [← es, c3] at F
    unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep
    rw [ee]
    push_cast at F
    rw [lev] at F
    linarith
  have nw : ∀ v, v ≠ e ∧ v ≠ f → SeesOpaque p v e ∨ SeesOpaque p v f → SixGoalEndsMovingWideNear (sixGoalEndsMovingWideCol o p e f) (sixGoalEndsMovingWideCol o q e v) (sixGoalEndsMovingWideDep q e v) := fun v hv so => by
    by_cases hm : q v = p v
    · have := N v hv
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep at this ⊢
      rw [hm, ee]; exact this
    · exact L v hv so hm
  have dep : ∀ v, v = i ∨ v = j ∨ v = k → 6 * sixGoalEndsMovingWideCol o p e f + 5 * sixGoalEndsMovingWideDep q e v ≤ sixGoalEndsMovingWideCol o q e f ∨
      sixGoalEndsMovingWideDep q e v ^ 2 ≤ sixGoalEndsMovingWideCol o q e v * (sixGoalEndsMovingWideCol o p e f - sixGoalEndsMovingWideCol o q e v) := fun v hv => by
    have iv := iT v hv
    have dq : InDisc (p e) (p f) (q v) → sixGoalEndsMovingWideDep q e v ^ 2 ≤ sixGoalEndsMovingWideCol o q e v * (sixGoalEndsMovingWideCol o p e f - sixGoalEndsMovingWideCol o q e v) := fun h => by
      have := (sixGoalEndsMovingWide_disc ho lev).1 h
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep
      rw [ee]; exact this
    by_cases hm : q v = p v
    · left
      have := far v iv (cp v hv)
      unfold sixGoalEndsMovingWideDep at this ⊢
      rw [hm, ee]; exact this
    rw [es] at hm
    rcases sixGoalUnseen_kind hχ hp H hs iv.1 iv.2 (Or.inr (sf v iv (cp v hv))) hm with ⟨-, -, M⟩ | ⟨-, -, h, -⟩
    swap
    · rw [← es] at h; exact Or.inr (dq h)
    rw [← es] at M
    rcases M.kind with ⟨-, -, h | ⟨re, ab⟩⟩ | ⟨-, h, -⟩
    · exact Or.inr (dq (le_of_eq h))
    · have low := H.low v iv.1 iv.2
      have inn : ∀ w, p w 1 ≤ p v 1 → w ≠ e ∧ w ≠ f := fun w h => ⟨fun h' => by rw [h'] at h; linarith, fun h' => by rw [h', lev] at h; linarith⟩
      rcases re with ⟨w, wv, sw, w0, w1⟩ | ⟨k', l', -, -, k1, l1, k0, l0⟩
      · left
        have := far w (inn w w1.le) (w0.trans (cp v hv))
        have := ab w wv sw w0 w1
        unfold sixGoalEndsMovingWideDep at *
        rw [ee]; linarith
      · exfalso
        have c1 := cols k' (inn k' k1.le)
        have c2 := cols l' (inn l' l1.le)
        rw [cp v hv] at k0 l0
        rcases ho with rfl | rfl <;> linarith
    · exact Or.inr (dq h)
  -- the deepest of the three
  obtain ⟨v0, hv0, mx⟩ : ∃ v0, (v0 = i ∨ v0 = j ∨ v0 = k) ∧ ∀ v, v = i ∨ v = j ∨ v = k → sixGoalEndsMovingWideDep q e v ≤ sixGoalEndsMovingWideDep q e v0 := by
    obtain ⟨v0, h0, mx⟩ := ({i, j, k} : Finset (Fin n)).exists_max_image (sixGoalEndsMovingWideDep q e) ⟨i, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 mx
    exact ⟨v0, h0, mx⟩
  have i0 := iT v0 hv0
  obtain ⟨-, n2, n3, n4⟩ := nw v0 i0 (Or.inr (sf v0 i0 (cp v0 hv0)))
  obtain ⟨-, -, m3, -⟩ := nw y hy (Or.inl sy)
  have cq' : ∀ v, v = i ∨ v = j ∨ v = k → sixGoalEndsMovingWideCol o q e v = sixGoalEndsMovingWideCol o q e i := fun v hv => by unfold sixGoalEndsMovingWideCol; rw [cq v hv]
  have dp := dep v0 hv0
  rw [cq' v0 hv0] at n2 n3 n4 dp
  have pos : ∀ v, v ≠ e ∧ v ≠ f → 0 < sixGoalEndsMovingWideDep p e v ∧ 0 < sixGoalEndsMovingWideDep q e v := fun v hv => by
    unfold sixGoalEndsMovingWideDep
    exact ⟨sub_pos.2 (H.low v hv.1 hv.2), sub_pos.2 (K.low v hv.1 hv.2)⟩
  refine ⟨_, _, _, sixGoalEndsMovingWide_begin K ⟨?_, lt, n2, (pos v0 i0).2.le, n3, n4, by linarith [far i hi rfl, (pos i hi).1], dp⟩ all dis ny rfl m3 fun v hv => ⟨cq' v hv, mx v hv⟩, fun v hv => far v (iT v hv) (cp v hv)⟩
  unfold sixGoalEndsMovingWideCol
  linarith [(K.strict hy.1 hy.2).2]

end Late

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b v : Fin 6} {s T : ℕ}

/-- **A late way out of one end with three robots in the column next to it**: `Goal3` comes and the `Pair` stays until then; and the distance of the ends grew at least by the factor 6. -/
theorem sixGoalEndsMovingWide_many (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∧ 6 * (c s b 0 - c s a 0) ≤ c (s + 1) b 0 - c (s + 1) a 0 := by
  have four := sixGoalEndsNever_card H.ne.symm
  obtain ⟨i, j, k, y, all, dis, ny, e1, e2, M⟩ := sixGoalEndsMovingMany_shape four M
  have all' : ∀ v, (v ≠ a ∧ v ≠ b) ↔ v = i ∨ v = j ∨ v = k ∨ v = y := fun v => by rw [← fiveQuiet_inner, all]; simp
  have mem : ∀ v, v = i ∨ v = j ∨ v = k ∨ v = y → v ∈ fiveQuietInner a b := fun v h => fiveQuiet_inner.2 ((all' v).2 h)
  have hi := mem i (by tauto)
  have hj := mem j (by tauto)
  have hk := mem k (by tauto)
  obtain ⟨g, hs, es⟩ := hr.step s
  have bef : c s i 0 = c s j 0 ∧ c s j 0 = c s k 0 := by
    have inj := hr.inj (s + 1)
    rw [es] at inj e1 e2
    obtain ⟨-, -, -, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
    exact sixGoalEndsMovingWide_before hχ (hr.inj s) H inj (fun v v1 v2 => by rw [← es, ← l1]; exact K.low v v1 v2) hs four hi hj hk dis.1 dis.2.1 dis.2.2 e1 e2
  obtain ⟨-, wa, wb, -, far⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have W0 := fiveQuiet_lt H
  have land : ∀ v, v ≠ a ∧ v ≠ b → SeesOpaque (c s) v a ∨ SeesOpaque (c s) v b → c (s + 1) v ≠ c s v → SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) := fun v hv so hm => by
    rw [es] at hm ⊢
    exact sixGoalEndsEpochs_landing hχ (hr.inj s) hs H (fiveQuiet_inner.2 hv) so hm
  rcases M with ⟨ea, mb, lt⟩ | ⟨eb, ma, lt⟩
  · have far := far ((sixGoalEndsMove_who H).2 (Or.inr mb))
    have tr : ∀ Y : P, SixGoalEndsEpochsNear (c s a) (c s b) Y → SixGoalEndsMovingWideNear (-1 * c s a 0 - -1 * c s b 0) (-1 * c s a 0 - -1 * Y 0) (c s a 1 - Y 1) := fun Y ⟨g1, g2, g3, g4⟩ =>
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨t, u, d, A, G⟩ := sixGoalEndsMovingWide_late hχ hr H K ea (fun v hv => tr _ (N v (fiveQuiet_inner.2 hv))) (fun v hv so hm => by
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep; rw [ea]; exact tr _ (land v hv so hm)) (by unfold sixGoalEndsMovingWideCol; linarith) all' dis ny bef ⟨e1, e2⟩ (by unfold sixGoalEndsMovingWideCol; linarith)
    refine ⟨sixGoalEndsMovingWide_done hχ hr A, ?_⟩
    have := A.S.num.far
    unfold sixGoalEndsMovingWideCol at this; linarith
  · have far := far ((sixGoalEndsMove_who H).2 (Or.inl ma))
    have H' := fiveSettledRun_right H
    have K' := fiveSettledRun_right K
    have lev := H.lev
    have tr : ∀ Y : P, SixGoalEndsEpochsNear (c s a) (c s b) Y → SixGoalEndsMovingWideNear (1 * c s b 0 - 1 * c s a 0) (1 * c s b 0 - 1 * Y 0) (c s b 1 - Y 1) := fun Y ⟨g1, g2, g3, g4⟩ => by
      refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> rw [lev] <;> linarith
    obtain ⟨t, u, d, A, G⟩ := sixGoalEndsMovingWide_late hχ hr H' K' eb (fun v hv => tr _ (N v (fiveQuiet_inner.2 hv.symm))) (fun v hv so hm => by
      unfold sixGoalEndsMovingWideCol sixGoalEndsMovingWideDep; rw [eb]; exact tr _ (land v hv.symm so.symm hm)) (by unfold sixGoalEndsMovingWideCol; linarith) (fun v => by rw [← all' v]; exact and_comm) dis ny bef ⟨e1, e2⟩ (by unfold sixGoalEndsMovingWideCol; linarith)
    refine ⟨?_, ?_⟩
    · obtain ⟨g, g1, g2, g3⟩ := sixGoalEndsMovingWide_done hχ hr A
      exact ⟨g, g1, g2, fun t h1 h2 => Pair.swap (g3 t h1 h2)⟩
    · have := A.S.num.far
      unfold sixGoalEndsMovingWideCol at this; linarith

/-- **Every late way out, of one end or of both, leads to `Goal3`**, and the `Pair` stays until then.  There is no residual. -/
theorem sixGoalEndsMovingWide_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  rcases sixGoalEndsPairStays_out hχ hr H K N L M with h | h
  · exact h
  by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact sixGoalEndsMovingExact_four hχ hr H K N h.1.1.1.1 I
  · exact (sixGoalEndsMovingWide_many hχ hr H K N ⟨h, I⟩).1

/-- **The residual of #8058 after a late way out of one end**: `Goal3` comes, the `Pair` stays until then, and the distance of the ends grew at least by the factor 6. -/
theorem sixGoalEndsMovingWide_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (h : SixGoalEndsMovingExactLeft (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∧ 6 * (c s b 0 - c s a 0) ≤ c (s + 1) b 0 - c (s + 1) a 0 :=
  sixGoalEndsMovingWide_many hχ hr H K N (sixGoalEndsMovingExact_smaller hχ hr (sixGoalEndsNever_card H.ne.symm) H K N L M h)

/-- **`sixGoalEndsMovingExact_nearer` without its hypothesis on the growth of the distance of the ends.** -/
theorem sixGoalEndsMovingWide_nearer (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (h : SixGoalEndsMovingExactLeft (c (s + 1)) a b) :
    ∃ i ∈ fiveQuietInner a b, ∃ y ∈ fiveQuietInner a b, (c (s + 1) a = c s a ∧ 25 * (c (s + 1) y 0 - c (s + 1) a 0) < 24 * (c (s + 1) i 0 - c (s + 1) a 0)) ∨ (c (s + 1) b = c s b ∧ 25 * (c (s + 1) b 0 - c (s + 1) y 0) < 24 * (c (s + 1) b 0 - c (s + 1) i 0)) :=
  sixGoalEndsMovingExact_nearer hχ hr (sixGoalEndsNever_card H.ne.symm) H K N L M (by linarith [(sixGoalEndsMovingWide_left hχ hr H K N L M h).2, fiveQuiet_lt H]) h

/-- **A run that keeps the `Pair` for ever and never reaches `Goal3`** has low landings again and again. -/
theorem sixGoalEndsMovingWide_fixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) : ∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := by
  by_contra h
  push Not at h
  obtain ⟨S, hS⟩ := h
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨V, hV, G⟩ := sixGoalEndsReturn_settle (T := max S T) hχ hr (sixGoalEndsNever_card (P T le_rfl).ne.symm).le (fun r h => P r ((le_max_right _ _).trans h)) (fun U h => busy U ((le_max_right _ _).trans h)) fun r h => hS r ((le_max_left _ _).trans h)
  have TV : T ≤ V := (le_max_right _ _).trans hV
  have SV : S ≤ V := (le_max_left _ _).trans hV
  obtain ⟨r, h, M⟩ := busy V TV
  obtain ⟨t, t1, t2, -⟩ := sixGoalEndsMovingWide_out hχ hr (P r (by omega)) (P (r + 1) (by omega)) (G r h).1 (hS r (by omega)) M
  exact never t (by omega) t2

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: an end goes in again and again; or one `Pair` stays for ever, and low landings come again and again. -/
theorem sixGoalEndsMovingWide_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧ ∀ U, ∃ r, U ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, P⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  have TS : T ≤ S := (le_max_right _ _).trans h1
  exact ⟨a, b, S, TS, P, sixGoalEndsMovingWide_fixed hχ hr P fun r h => never r (by omega)⟩

/-- **The residual of #8058 does occur, and `Goal3` comes there**, for every choice: a fair run whose first round is a late way out after which the state is in it. -/
theorem sixGoalEndsMovingWide_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧
    ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingExactLeft (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) ∧ SixGoalEndsPairStaysGoal (fun _ => (0 : Fin 1)) c 0 1 1 := by
  obtain ⟨σ, c, hr, P, N, L, M, old, -, g1⟩ := sixGoalEndsMovingExact_occurs hχ
  exact ⟨σ, c, hr, N, L, M, old, g1, (sixGoalEndsMovingWide_left hχ hr (P 0) (P 1) N L M old).1⟩

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingWide
