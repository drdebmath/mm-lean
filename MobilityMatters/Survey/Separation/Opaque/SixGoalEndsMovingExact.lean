module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingMany
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays

/-!
# Six robots: one end moves and three robots share the column next to it: `Goal3` if the circle is deep over all four, without a hypothesis on later rounds; what is left is a condition on one state

Hub task #8058 (continues #8039, `Opaque/SixGoalEndsMovingMany.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL.  Item (1) stays OPEN for a part of the states** (`SixGoalEndsMovingExactLeft`): neither `Goal3` nor a fair run without it is proved for them.  Items (2) and (3) are done for all that is settled:
* **Item (2): no hypothesis on later rounds.**  Every theorem on a late way out here is about one round; that the `Pair` stays until `Goal3` is proved, not assumed (`_wide`, `_four`, `_out`).
* **Item (3): the residual is a condition on ONE state**, the one after the round.  It lies in the old residual (`_smaller`), what it takes out leads to `Goal3` (`_wide`), it is strictly smaller (`_strict`), and it is not empty after a late round (`_occurs`).
* **Item (1), the part that is settled**: exactly three robots in the column, if the circle is deep over all four robots (`SixGoalEndsMovingExactWide`).  So the fourth robot must not be too near to the resting end, compared with the depths and with its distance from the column.  If the distance of the ends grew by the factor 52/9, all rounds are settled in which the fourth robot is nearer to the resting end than the column by at most one part in 25 (`_nearer`).

## Words

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most three times the distance of the ends times the distance to the column of each end.  A way out is LATE if all four robots between the ends were near before it and no landing of this round is low (`SixGoalEndsReturnLow`).
**Wide** (`SixGoalEndsMovingExactWide`), a condition on one state: there are `β`, `δ`, `ρ` with depths at most `β`, distances of columns at most `δ`, distances to the columns of the ends at least `ρ > 0`, `3 ρ ≤ D` and `(β + 8/3 δ)² < ρ (D - ρ)`; `D` is the distance of the ends.
**The new residual** (`SixGoalEndsMovingExactLeft`), a condition on one state: not wide; exactly three robots share the outermost column on the side of one end; the fourth is strictly nearer to the other end; all four are in the quarter of the disc next to that other end.
The old residual `SixGoalEndsMovingManyLeft` is a condition on the configurations before and after one round.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

Every theorem about a run has the hypothesis `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots) and `Chooser χ`.  They are not repeated.  "Four": four robots between the ends (with six robots always so).
"The round `s`" stands for: `Pair (-1)` of `a`, `b` before and after round `s`, all four near before it, no low landing in it.  There is no computation and no search; everything is a proof.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` from ONE wide state, and the `Pair` stays until then** | `sixGoalEndsMovingExact_wide` | PROVED for six robots.  `Pair (-1)` in this state; wide; the four are not all in one column.  Nothing about how the state was reached |
| **`Goal3` after a late way out of one end after which all four are in one column, and the `Pair` stays until then** | `sixGoalEndsMovingExact_four` | PROVED for six robots.  The round `s` without the condition on low landings; exactly one end moves; one column after it.  This is `sixGoalEndsMovingMany_four` without its hypothesis on later rounds |
| **`Goal3` after a late way out of one end or both, and the `Pair` stays until then, or the state after the round is in the new residual** | `sixGoalEndsMovingExact_out` | PROVED for six robots.  The round `s`; an end moves |
| **a run that keeps the `Pair` and never reaches `Goal3`** | `sixGoalEndsMovingExact_fixed` | PROVED for six robots.  The same `Pair` from `T` on; never `Goal3` from `T` on.  Low landings come again and again, or from some round on the state after every way out is in the new residual |
| **a run without `Goal3`, any start** | `sixGoalEndsMovingExact_run` | PROVED for six robots.  Never `Goal3` from `T` on.  Three cases: an end goes in again and again; low landings again and again; the new residual is reached again and again |
| the new residual lies in the old one | `sixGoalEndsMovingExact_smaller` | PROVED.  Four; the round `s`; exactly one end moves; the state after it in the new residual |
| after a round of the old residual the state is wide or in the new one | `sixGoalEndsMovingExact_state` | PROVED.  Four; the round `s`; `SixGoalEndsMovingManyLeft` |
| the new residual is strictly smaller, and `Goal3` comes in the example | `sixGoalEndsMovingExact_strict` | PROVED, an example for every choice: one colour, the first round of a fair run, the fourth robot at `(49, -20)` |
| **the new residual is not empty after a late round** | `sixGoalEndsMovingExact_occurs` | PROVED, an example for every choice: one colour, the first round of a fair run, the `Pair` in every round, the fourth robot at `(1, -1)`.  Whether `Goal3` comes in it is NOT claimed |
| the round of both examples | `sixGoalEndsMovingExact_example` | PROVED for every choice.  `0 < y0 < 50`, `-20 ≤ y1 < 0`, `y1² ≤ 300 y0` |
| in the new residual the fourth robot is nearer to the resting end by more than one part in 25 | `sixGoalEndsMovingExact_nearer` | PROVED.  Four; the round `s`; exactly one end moves; the distance of the ends grows at least by the factor 52/9; the state after it in the new residual |
| when a round is in the old residual (converse of `sixGoalEndsMovingMany_shape`) | `sixGoalEndsMovingExact_many` | PROVED.  The four robots named; three in one column; exactly one end moves, the one on their side; the fourth strictly nearer to the other |
| where the robots are after a late round, against the ends before it | `sixGoalEndsMovingExact_near` | PROVED.  Four; `Pair (-1)` and all four near before the round; no low landing |
| the invariant of `SixGoalEndsMovingMany.lean` holds in a wide state | `sixGoalEndsMovingExact_begin` | PROVED.  `Pair (-1)`; wide; not all in one column |
| the invariant gives the `Pair` | `sixGoalEndsMovingExact_pair` | PROVED.  The invariant |
| the invariant passes to the next round | `sixGoalEndsMovingExact_step` | PROVED.  Four; the invariant before the round; not `Goal3` before it |
| `Goal3` from the invariant, and the `Pair` stays until then | `sixGoalEndsMovingExact_done` | PROVED for six robots.  The invariant in one round |
| an inequality on real numbers; the six places of the examples | `sixGoalEndsMovingExact_nearReal`; `_cfg`, `_inj` | PROVED.  `0 < t ≤ W`, `u ≤ t`, `24 t ≤ 25 u`, `52 W ≤ 9 D`; `_inj`: `0 < y0 < 50` |
| `Goal3`, or a fair run without it, from the new residual | no name | OPEN |

## The proof

* **A wide state is a first state of the invariant of #8039.**  There the bounds `β` (first depth), `W` (first width) and `ρ` (distance to the columns of the ends) are free; the way out was used only to get them for one column.  With `W = δ` all that the invariant asks for follows from the state: everybody is strictly inside the disc, because `ρ (D - ρ)` bounds the square of the depth of the circle over the four robots from below.
* **No hypothesis on later rounds.**  In the state all are in the disc, so by `sixGoalEndsPairStays_keep` (#8040) the `Pair` is there after the round too, as long as `Goal3` has not come.
* **One state.**  A way out makes the distance of the ends at least four times as large, and all four robots are then between the old ends.  So the end that moved can be read off the state after the round: the four are in the quarter next to the other one.
* **`_nearer`**: with `t`, `u` the distances of the column and of the fourth robot to the resting end and `W` the old distance of the ends, all depths are at most `√(4 W t)`; for `u ≥ 24/25 t` and `D ≥ 52/9 W` the state is wide.

## What is not covered

* **The new residual** (item (1)): exactly three robots in the outermost column next to the only end that moved, and the state is not wide.  Neither `Goal3` nor an admitted fair run without it; after a late round such states do occur.
  Where the proof stops: the fourth robot may go to the circle where it is shallow, and then a loose robot can be level with it or deeper.  The invariant needs that every robot of the circle is deeper than all loose ones.
* Whether the residual state can come again and again in one run.
* `_nearer` asks for the factor 52/9; for a smaller growth no bound on the place of the fourth robot is given.
* Low landings: `_out` asks that the round of the way out has none; whether they can come for ever is open.
* Ends that go in again and again: no bound on their number, no run with infinitely many.
* Ways out before which not all four are near: nothing is said about a single one of them.
* Wide states with all four in one column: `_wide` leaves them out; `_four` has them only after a late way out of one end.
* A bound on the number of rounds or epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Starts without a `Pair`, except in `_run`.  After `Goal3` nothing is said about the `Pair`, except in the examples (one colour).
* Other numbers of robots, except where only "four" is asked.
* The algorithm as printed, and Theorem 1 of the paper.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingExact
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

noncomputable section

open Classical

/-! ## A condition on one state that is enough -/

section Wide

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b v : Fin n} {r : ℕ}

/-- **The circle is deep over all robots between the ends**, a condition on ONE state: `β` bounds their depths, `δ` the distances of their columns, `ρ` is at most their distance to the columns of the ends, and `(β + 8/3 δ)² < ρ (D - ρ)` with `D` the distance of the ends. -/
def SixGoalEndsMovingExactWide (p : Config n) (a b : Fin n) : Prop :=
  ∃ β δ ρ : ℝ, 0 ≤ β ∧ 0 < ρ ∧ 3 * ρ ≤ p b 0 - p a 0 ∧ (β + 8 / 3 * δ) ^ 2 < ρ * (p b 0 - p a 0 - ρ) ∧
    (∀ v ∈ fiveQuietInner a b, p a 1 - p v 1 ≤ β ∧ ρ ≤ p v 0 - p a 0 ∧ ρ ≤ p b 0 - p v 0) ∧ ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p v 0 - p w 0 ≤ δ

/-- In such a state the invariant of `SixGoalEndsMovingMany.lean` holds, with the state itself as the first configuration, if the robots are not all in one column. -/
theorem sixGoalEndsMovingExact_begin (H : Pair (-1) p a b) (W : SixGoalEndsMovingExactWide p a b) (I : ¬ SixGoalEndsBothSharedOne p a b) : SixGoalEndsMovingManyState p a b := by
  obtain ⟨β, δ, ρ, β0, ρ0, w3, top, dep, wd⟩ := W
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p v 0 < p w 0 := by
    unfold SixGoalEndsBothSharedOne at I
    push Not at I
    obtain ⟨v, hv, w, hw, ne⟩ := I
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨v, hv, w, hw, h⟩
    · exact ⟨w, hw, v, hv, h⟩
  have δ0 : 0 < δ := by
    obtain ⟨v, hv, w, hw, lt⟩ := two
    linarith [wd w hw v hv]
  have off : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v) ∧ ¬ OnCirc (p a) (p b) (p v) := fun v v1 v2 => by
    obtain ⟨d, s1, s2⟩ := dep v (fiveQuiet_inner.2 ⟨v1, v2⟩)
    have low := H.low v v1 v2
    rw [sixGoalInside_discIff H.lev.symm, sixGoalInside_circIff H.lev.symm]
    have h3 := sixGoalEndsMovingMany_areaReal s1 s2
    have h4 : (p a 1 - p v 1) ^ 2 ≤ (β + 8 / 3 * δ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    constructor
    · nlinarith
    · intro h; nlinarith
  refine Or.inr ⟨δ, β, ρ, p, ⟨H, rfl, rfl, δ0, β0, ρ0, w3, top, fun v v1 v2 => (off v v1 v2).1, fun v v1 v2 h => absurd h (off v v1 v2).2, fun v v1 v2 => (dep v (fiveQuiet_inner.2 ⟨v1, v2⟩)).2⟩,
    Or.inl ⟨fun _ _ _ _ h => h, two, fun v hv w hw => ?_, fun v lv _ => ?_, fun v lv => ?_⟩⟩
  · obtain ⟨v1, hv1, w1, hw1, lt⟩ := two
    have c2 := sixGoalEndsBothShared_colsTwo hv1 hw1 lt.ne
    have := sixGoalEndsBothShared_powLe δ0 (show 2 ≤ sixGoalEndsBothSharedCnt p a b by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at this
    linarith [wd v hv w hw]
  · have : 0 ≤ (sixGoalEndsBothSharedMates p p a b v : ℝ) * (256 / 243 * δ) := by positivity
    linarith [(dep v (fiveQuiet_inner.2 lv.1)).1]
  · have : 0 ≤ sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * δ := by
      refine mul_nonneg ?_ δ0.le
      unfold sixGoalEndsBothSharedE; split_ifs <;> norm_num
    linarith [(dep v (fiveQuiet_inner.2 lv.1)).1]

/-- The two ends of the state are a `Pair`. -/
theorem sixGoalEndsMovingExact_pair (S : SixGoalEndsMovingManyState p a b) : Pair (-1) p a b := by
  rcases S with ⟨_, _, _, S⟩ | ⟨_, _, _, _, S⟩
  · exact S.T.H
  · exact S.1.H

/-- **One round of the state**, before `Goal3`: it holds after the round too, and with it the `Pair`.  Nothing is assumed about the round. -/
theorem sixGoalEndsMovingExact_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalEndsMovingManyState (c r) a b) (nG : ¬ Goal3 n m col (c r)) : SixGoalEndsMovingManyState (c (r + 1)) a b := by
  have H := sixGoalEndsMovingExact_pair S
  have D := S.disc
  have K := sixGoalEndsPairStays_keep hχ hr H D nG
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr H K D (fiveQuiet_inner.1 hy)
  obtain ⟨t, hs, es⟩ := hr.step r
  have R : SixGoalEveryStartRound χ col (σ r) t (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, H, K, ea, eb⟩
  have ins := sixGoalEndsLate_loose H D nG
  rcases S with ⟨t, d, p0, S⟩ | ⟨W, β, ρ, p0, S⟩
  · exact S.next R (hr.inj (r + 1)) ins four
  · exact Or.inr ⟨W, β, ρ, p0, S.next R (hr.inj (r + 1)) ins four⟩

end Wide

/-! ## What is left: a condition on one state -/

section Left

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b i j k y v : Fin n} {s : ℕ}

/-- **What is left of the late ways out, a condition on ONE state** (the one after the round): exactly three robots `i`, `j`, `k` share the column that is outermost on the side of one end; the fourth, `y`, is strictly nearer to the other end; all four are in the quarter next to that other end; and the state is not wide (`SixGoalEndsMovingExactWide`). -/
def SixGoalEndsMovingExactLeft (q : Config n) (a b : Fin n) : Prop :=
  ¬ SixGoalEndsMovingExactWide q a b ∧ ∃ i j k y, fiveQuietInner a b = {i, j, k, y} ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ (y ≠ i ∧ y ≠ j ∧ y ≠ k) ∧ q i 0 = q j 0 ∧ q j 0 = q k 0 ∧
    ((q y 0 < q i 0 ∧ ∀ v ∈ fiveQuietInner a b, 4 * (q v 0 - q a 0) ≤ q b 0 - q a 0) ∨ (q i 0 < q y 0 ∧ ∀ v ∈ fiveQuietInner a b, 4 * (q b 0 - q v 0) ≤ q b 0 - q a 0))

/-- **When a round is in `SixGoalEndsMovingManyLeft`**: exactly one end moves, three robots share the outermost column next to it, the fourth is strictly nearer to the end that rests.  The converse of `sixGoalEndsMovingMany_shape`. -/
theorem sixGoalEndsMovingExact_many (all : fiveQuietInner a b = {i, j, k, y}) (d : i ≠ j ∧ i ≠ k ∧ j ≠ k) (e1 : q i 0 = q j 0) (e2 : q j 0 = q k 0) (M : (q a = p a ∧ q b ≠ p b ∧ q y 0 < q i 0) ∨ (q b = p b ∧ q a ≠ p a ∧ q i 0 < q y 0)) : SixGoalEndsMovingManyLeft p q a b := by
  have third : ∀ g h : Fin n, ∃ v ∈ fiveQuietInner a b, v ≠ g ∧ v ≠ h ∧ q v 0 = q i 0 := fun g h => by
    have c3 : ({i, j, k} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨i, j, k, d.1, d.2.1, d.2.2, rfl⟩
    obtain ⟨v, hv, nv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {g, h}) (t := {i, j, k}) (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nv hv
    refine ⟨v, by rw [all]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, nv.1, nv.2, ?_⟩
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact e1.symm
    · exact (e1.trans e2).symm
  have cols : ∀ v ∈ fiveQuietInner a b, q v 0 = q i 0 ∨ q v 0 = q y 0 := fun v hv => by
    rw [all] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl e1.symm
    · exact Or.inl (e1.trans e2).symm
    · exact Or.inr rfl
  have T : ¬ SixGoalEndsMovingThreeTwo p q a b := fun T => by
    rcases M with ⟨-, h, lt⟩ | ⟨-, h, lt⟩
    · obtain ⟨g, hg, g', -, -, -, l⟩ := T.1 h
      obtain ⟨v, hv, v1, v2, v3⟩ := third g g'
      have := l v hv v1 v2
      rcases cols g hg with e | e <;> linarith
    · obtain ⟨g, hg, g', -, -, -, l⟩ := T.2 h
      obtain ⟨v, hv, v1, v2, v3⟩ := third g g'
      have := l v hv v1 v2
      rcases cols g hg with e | e <;> linarith
  refine ⟨⟨⟨⟨⟨M.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.2.1, h.1⟩, fun F => ?_⟩, fun h => T h.2⟩, fun h => T h.2⟩, T⟩, fun h => ?_⟩
  · rcases M with ⟨-, h, lt⟩ | ⟨-, h, lt⟩
    · obtain ⟨g, hg, l⟩ := F.1 h
      obtain ⟨v, hv, v1, -, v3⟩ := third g g
      have := l v hv v1
      rcases cols g hg with e | e <;> linarith
    · obtain ⟨g, hg, l⟩ := F.2 h
      obtain ⟨v, hv, v1, -, v3⟩ := third g g
      have := l v hv v1
      rcases cols g hg with e | e <;> linarith
  · have := h i (by rw [all]; simp) y (by rw [all]; simp)
    rcases M with ⟨-, -, lt⟩ | ⟨-, -, lt⟩ <;> linarith

/-- **Where the robots are after a late round**, against the ends BEFORE it: near with the factor 4. -/
theorem sixGoalEndsMovingExact_near (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (hv : v ∈ fiveQuietInner a b) :
    c s a 0 ≤ c (s + 1) v 0 ∧ c (s + 1) v 0 ≤ c s b 0 ∧ (c (s + 1) v 1 - c s a 1) ^ 2 ≤ 4 * (c s b 0 - c s a 0) * (c (s + 1) v 0 - c s a 0) ∧ (c (s + 1) v 1 - c s a 1) ^ 2 ≤ 4 * (c s b 0 - c s a 0) * (c s b 0 - c (s + 1) v 0) := by
  have W0 := fiveQuiet_lt H
  have weak : SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) → c s a 0 ≤ c (s + 1) v 0 ∧ c (s + 1) v 0 ≤ c s b 0 ∧ (c (s + 1) v 1 - c s a 1) ^ 2 ≤ 4 * (c s b 0 - c s a 0) * (c (s + 1) v 0 - c s a 0) ∧ (c (s + 1) v 1 - c s a 1) ^ 2 ≤ 4 * (c s b 0 - c s a 0) * (c s b 0 - c (s + 1) v 0) := fun ⟨g1, g2, g3, g4⟩ =>
    ⟨g1, g2, g3.trans (by nlinarith [mul_nonneg (sub_nonneg.2 W0.le) (sub_nonneg.2 g1)]), g4.trans (by nlinarith [mul_nonneg (sub_nonneg.2 W0.le) (sub_nonneg.2 g2)])⟩
  by_cases hm : c (s + 1) v = c s v
  · exact weak (by rw [hm]; exact N v hv)
  rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
  · exact weak h
  · obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsLate_overNear (Or.inr rfl) (sixGoalEndsLate_nearL (N k hk)) (sixGoalEndsLate_nearL (N l hl)) h3 (by linarith) h
    exact ⟨by linarith, by linarith, g1.trans (le_of_eq (by ring)), g2.trans (le_of_eq (by ring))⟩
  · exact absurd ⟨v, hv, hm, Or.inl h⟩ L

/-- **After a late round in `SixGoalEndsMovingManyLeft` the state is wide or in the new residual.** -/
theorem sixGoalEndsMovingExact_state (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (h : SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b) : SixGoalEndsMovingExactWide (c (s + 1)) a b ∨ SixGoalEndsMovingExactLeft (c (s + 1)) a b := by
  by_cases w : SixGoalEndsMovingExactWide (c (s + 1)) a b
  · exact Or.inl w
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, -, -, -, far⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hg)
  obtain ⟨i, j, k, y, all, d, ny, e1, e2, M⟩ := sixGoalEndsMovingMany_shape four h
  refine Or.inr ⟨w, i, j, k, y, all, d, ny, e1, e2, ?_⟩
  have far := far ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2.1) fun h => Or.inl h.2.1))
  rcases M with ⟨ea, -, lt⟩ | ⟨eb, -, lt⟩
  · refine Or.inl ⟨lt, fun v hv => ?_⟩
    obtain ⟨-, g, -⟩ := sixGoalEndsMovingExact_near hχ hr four H N L hv
    rw [ea] at far ⊢; linarith
  · refine Or.inr ⟨lt, fun v hv => ?_⟩
    obtain ⟨g, -⟩ := sixGoalEndsMovingExact_near hχ hr four H N L hv
    rw [eb] at far ⊢; linarith

/-- **The new residual lies in the old one**: if after a late way out of exactly one end the state is in the new residual, then the round is in `SixGoalEndsMovingManyLeft`. -/
theorem sixGoalEndsMovingExact_smaller (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (h : SixGoalEndsMovingExactLeft (c (s + 1)) a b) : SixGoalEndsMovingManyLeft (c s) (c (s + 1)) a b := by
  obtain ⟨-, i, j, k, y, all, d, ny, e1, e2, S⟩ := h
  have hi : i ∈ fiveQuietInner a b := by rw [all]; simp
  have W0 := fiveQuiet_lt H
  obtain ⟨-, -, -, -, far⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have far := far ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2) fun h => Or.inl h.1))
  obtain ⟨g1, g2, -⟩ := sixGoalEndsMovingExact_near hχ hr four H N L hi
  refine sixGoalEndsMovingExact_many all d e1 e2 ?_
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rcases S with ⟨lt, S⟩ | ⟨lt, S⟩
  · exact Or.inl ⟨ea, eb, lt⟩
  · exfalso
    have := S i hi
    rw [ea] at far this; linarith
  · exfalso
    have := S i hi
    rw [eb] at far this; linarith
  · exact Or.inr ⟨eb, ea, lt⟩

/-- The numbers of `sixGoalEndsMovingExact_nearer`: `t`, `u` are the distances of the column and of the fourth robot to the resting end, `W` and `D` the distances of the ends before and after the round. -/
theorem sixGoalEndsMovingExact_nearReal {t u W D : ℝ} (t0 : 0 < t) (tW : t ≤ W) (ut : u ≤ t) (close : 24 * t ≤ 25 * u) (far : 52 * W ≤ 9 * D) : (√(4 * W * t) + 8 / 3 * (t - u)) ^ 2 < u * (D - u) := by
  have W0 : 0 < W := t0.trans_le tW
  have Wt : 0 < W * t := mul_pos W0 t0
  obtain ⟨r, hr⟩ : ∃ r, r = √(4 * W * t) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r2 : r ^ 2 = 4 * (W * t) := by rw [hr, Real.sq_sqrt (by linarith)]; ring
  have rW : r ≤ 2 * W := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [r2]; nlinarith
  rw [← hr]
  have h1 : r * (t - u) ≤ 2 * W * (t / 25) := mul_le_mul rW (by linarith) (by linarith) (by linarith)
  have h2 : (t - u) ^ 2 ≤ W * t / 625 := by
    have : (t - u) ^ 2 ≤ (t / 25) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h3 : 24 / 25 * t * (43 / 9 * W) ≤ u * (D - u) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e : (r + 8 / 3 * (t - u)) ^ 2 = r ^ 2 + 16 / 3 * (r * (t - u)) + 64 / 9 * (t - u) ^ 2 := by ring
  rw [e, r2]
  nlinarith

/-- **In the new residual the fourth robot is nearer to the resting end by more than one part in 25**, if the distance of the ends grew at least by the factor 52/9 in the late round.  So three robots in the column next to the end that moved and the fourth one close to them are settled. -/
theorem sixGoalEndsMovingExact_nearer (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (far : 52 * (c s b 0 - c s a 0) ≤ 9 * (c (s + 1) b 0 - c (s + 1) a 0)) (h : SixGoalEndsMovingExactLeft (c (s + 1)) a b) :
    ∃ i ∈ fiveQuietInner a b, ∃ y ∈ fiveQuietInner a b, (c (s + 1) a = c s a ∧ 25 * (c (s + 1) y 0 - c (s + 1) a 0) < 24 * (c (s + 1) i 0 - c (s + 1) a 0)) ∨ (c (s + 1) b = c s b ∧ 25 * (c (s + 1) b 0 - c (s + 1) y 0) < 24 * (c (s + 1) b 0 - c (s + 1) i 0)) := by
  have old := sixGoalEndsMovingExact_smaller hχ hr four H K N L M h
  obtain ⟨i, j, k, y, all, d, ny, e1, e2, M⟩ := sixGoalEndsMovingMany_shape four old
  have hi : i ∈ fiveQuietInner a b := by rw [all]; simp
  have hy : y ∈ fiveQuietInner a b := by rw [all]; simp
  have W0 := fiveQuiet_lt H
  obtain ⟨-, -, -, lev, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have cols : ∀ v ∈ fiveQuietInner a b, c (s + 1) v 0 = c (s + 1) i 0 ∨ c (s + 1) v 0 = c (s + 1) y 0 := fun v hv => by
    rw [all] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl e1.symm
    · exact Or.inl (e1.trans e2).symm
    · exact Or.inr rfl
  have ki := fiveQuiet_strict K hi
  have ky := fiveQuiet_strict K hy
  have ni := sixGoalEndsMovingExact_near hχ hr four H N L hi
  refine ⟨i, hi, y, hy, ?_⟩
  rcases M with ⟨ea, -, lt⟩ | ⟨eb, -, lt⟩
  · refine Or.inl ⟨ea, by_contra fun no => h.1 ?_⟩
    rw [← ea] at far ni
    have top := sixGoalEndsMovingExact_nearReal (t := c (s + 1) i 0 - c (s + 1) a 0) (u := c (s + 1) y 0 - c (s + 1) a 0) (by linarith) (by linarith [ni.2.1]) (by linarith) (by linarith) far
    refine ⟨_, _, _, Real.sqrt_nonneg _, by linarith, by linarith [ni.2.1], top, fun v hv => ⟨?_, ?_, ?_⟩, fun v hv w hw => ?_⟩
    · obtain ⟨-, -, g, -⟩ := sixGoalEndsMovingExact_near hχ hr four H N L hv
      rw [← ea] at g
      refine Real.le_sqrt_of_sq_le ?_
      rcases cols v hv with e | e <;> (rw [e] at g; nlinarith)
    · rcases cols v hv with e | e <;> linarith
    · rcases cols v hv with e | e <;> rw [e] <;> linarith [ni.2.1]
    · rcases cols v hv with e | e <;> rcases cols w hw with e' | e' <;> (rw [e, e']; linarith)
  · refine Or.inr ⟨eb, by_contra fun no => h.1 ?_⟩
    rw [← eb] at far ni
    have top := sixGoalEndsMovingExact_nearReal (t := c (s + 1) b 0 - c (s + 1) i 0) (u := c (s + 1) b 0 - c (s + 1) y 0) (by linarith) (by linarith [ni.1]) (by linarith) (by linarith) far
    refine ⟨_, _, _, Real.sqrt_nonneg _, by linarith, by linarith [ni.1], top, fun v hv => ⟨?_, ?_, ?_⟩, fun v hv w hw => ?_⟩
    · obtain ⟨-, -, -, g⟩ := sixGoalEndsMovingExact_near hχ hr four H N L hv
      rw [← eb] at g
      rw [lev]
      refine Real.le_sqrt_of_sq_le ?_
      rcases cols v hv with e | e <;> (rw [e] at g; nlinarith)
    · rcases cols v hv with e | e <;> rw [e] <;> linarith [ni.1]
    · rcases cols v hv with e | e <;> linarith
    · rcases cols v hv with e | e <;> rcases cols w hw with e' | e' <;> (rw [e, e']; linarith)

end Left

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s u T : ℕ}

/-- `Goal3` comes from the state of `SixGoalEndsMovingMany.lean`, and the `Pair` stays until then. -/
theorem sixGoalEndsMovingExact_done (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalEndsMovingManyState (c u) a b) : SixGoalEndsPairStaysGoal col c a b u := by
  have four := sixGoalEndsNever_card (sixGoalEndsMovingExact_pair S).ne.symm
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  have A : ∀ r, u ≤ r → (∀ t, u ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsMovingManyState (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => S
    | succ r h ih => exact fun nG => sixGoalEndsMovingExact_step hχ hr four (ih fun t h1 h2 => nG t h1 (by omega)) (nG r h (by omega))
  exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨sixGoalEndsMovingExact_pair (A r h nG), (A r h nG).disc⟩

/-- **`Goal3` from ONE wide state**, however it was reached: the ends are a `Pair` in it and the four robots are not all in one column.  The `Pair` stays until `Goal3`. -/
theorem sixGoalEndsMovingExact_wide (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (W : SixGoalEndsMovingExactWide (c u) a b) (I : ¬ SixGoalEndsBothSharedOne (c u) a b) : SixGoalEndsPairStaysGoal col c a b u :=
  sixGoalEndsMovingExact_done hχ hr (sixGoalEndsMovingExact_begin H W I)

/-- **`sixGoalEndsMovingMany_four` without its hypothesis on later rounds**: a late way out of one end after which all four are in ONE column leads to `Goal3`, and the `Pair` stays until then.  All hypotheses are about the one round `s`. -/
theorem sixGoalEndsMovingExact_four (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  obtain ⟨t, d, S⟩ := sixGoalEndsMovingMany_begin hχ hr H K (sixGoalEndsNever_card H.ne.symm) N M I
  exact sixGoalEndsMovingExact_done hχ hr (Or.inl ⟨t, d, _, S⟩)

/-- **A late way out, of one end or of both**: `Goal3` comes, and the `Pair` stays until then, or the STATE after the round is in the new residual.  Nothing is asked of later rounds. -/
theorem sixGoalEndsMovingExact_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∨ SixGoalEndsMovingExactLeft (c (s + 1)) a b := by
  rcases sixGoalEndsPairStays_out hχ hr H K N L M with h | h
  · exact Or.inl h
  by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsMovingExact_four hχ hr H K N h.1.1.1.1 I)
  · exact (sixGoalEndsMovingExact_state hχ hr (sixGoalEndsNever_card H.ne.symm) H K N L ⟨h, I⟩).imp (fun W => sixGoalEndsMovingExact_wide hχ hr K W I) id

/-- **A run that keeps the `Pair` for ever and never reaches `Goal3`**: low landings come again and again, or from some round on the state after every way out is in the new residual. -/
theorem sixGoalEndsMovingExact_fixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingExactLeft (c (r + 1)) a b := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S, hS⟩ := h
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨V, hV, G⟩ := sixGoalEndsReturn_settle (T := max S T) hχ hr (sixGoalEndsNever_card (P T le_rfl).ne.symm).le (fun r h => P r ((le_max_right _ _).trans h)) (fun U h => busy U ((le_max_right _ _).trans h)) fun r h => hS r ((le_max_left _ _).trans h)
  have TV : T ≤ V := (le_max_right _ _).trans hV
  refine ⟨V, TV, fun r h M => ?_⟩
  refine (sixGoalEndsMovingExact_out hχ hr (P r (by omega)) (P (r + 1) (by omega)) (G r h).1 (hS r ((le_max_left _ _).trans (hV.trans h))) M).resolve_left ?_
  rintro ⟨t, t1, t2, -⟩
  exact never t (by omega) t2

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: an end goes in again and again; or one `Pair` stays for ever, and then low landings come again and again, or the state of the new residual is reached again and again, after every way out from some round on. -/
theorem sixGoalEndsMovingExact_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ((∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingExactLeft (c (r + 1)) a b) ∧ ∀ U, ∃ r, U ≤ r ∧ SixGoalEndsMovingExactLeft (c r) a b)) := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, P⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  have TS : T ≤ S := (le_max_right _ _).trans h1
  rcases sixGoalEndsMovingExact_fixed hχ hr P (fun r h => never r (by omega)) with g | ⟨S', g1, g⟩
  · exact ⟨a, b, S, TS, P, Or.inl g⟩
  · refine ⟨a, b, S', by omega, fun r h => P r (by omega), Or.inr ⟨g, fun U => ?_⟩⟩
    obtain ⟨r, r1, M⟩ := sixGoalEndsReturn_busy hχ hr never (max U (max S' T)) ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r + 1, by have := (le_max_left _ _).trans r1; omega, g r (((le_max_left _ _).trans (le_max_right _ _)).trans r1) M⟩

end Six

/-! ## Both cases occur after a late round -/

section Occurs

/-- Six places: the ends at the distance 100, three robots in the middle column, and the fourth at `(y0, y1)`. -/
def sixGoalEndsMovingExactCfg (y0 y1 : ℝ) : Config 6 := ![!₂[0, 0], !₂[100, 0], !₂[50, -10], !₂[50, -30], !₂[50, -60], !₂[y0, y1]]

/-- The coordinates of the six places. -/
theorem sixGoalEndsMovingExact_cfg (y0 y1 : ℝ) :
    (sixGoalEndsMovingExactCfg y0 y1 0 0 = 0 ∧ sixGoalEndsMovingExactCfg y0 y1 0 1 = 0) ∧ (sixGoalEndsMovingExactCfg y0 y1 1 0 = 100 ∧ sixGoalEndsMovingExactCfg y0 y1 1 1 = 0) ∧
      (sixGoalEndsMovingExactCfg y0 y1 2 0 = 50 ∧ sixGoalEndsMovingExactCfg y0 y1 2 1 = -10) ∧ (sixGoalEndsMovingExactCfg y0 y1 3 0 = 50 ∧ sixGoalEndsMovingExactCfg y0 y1 3 1 = -30) ∧ (sixGoalEndsMovingExactCfg y0 y1 4 0 = 50 ∧ sixGoalEndsMovingExactCfg y0 y1 4 1 = -60) ∧
      (sixGoalEndsMovingExactCfg y0 y1 5 0 = y0 ∧ sixGoalEndsMovingExactCfg y0 y1 5 1 = y1) := by
  simp [sixGoalEndsMovingExactCfg]

/-- The six places are different. -/
theorem sixGoalEndsMovingExact_inj {y0 y1 : ℝ} (h0 : 0 < y0) (h50 : y0 < 50) : Function.Injective (sixGoalEndsMovingExactCfg y0 y1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩⟩ := sixGoalEndsMovingExact_cfg y0 y1
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  have e1 := congrArg (fun y : P => y 1) hij
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [a0, b0, q0, l0, k0, z0] at e0; linarith)

/-- **A late way out of the right end alone**, for every choice, with three robots in the column next to it and the fourth at `(y0, y1)`: the first round of a fair run of six robots of one colour, so the `Pair` stays for ever.  Nobody but the right end moves in it, and it goes to a distance between 400 and 1060. -/
theorem sixGoalEndsMovingExact_example {χ : Choice} (hχ : Chooser χ) {y0 y1 : ℝ} (h0 : 0 < y0) (h50 : y0 < 50) (h1 : y1 < 0) (h20 : -20 ≤ y1) (near : y1 ^ 2 ≤ 300 * y0) :
    ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ r, Pair (-1) (c r) 0 1) ∧ (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧
      SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingManyLeft (c 0) (c 1) 0 1 ∧ (∀ i, i ≠ 1 → c 1 i = sixGoalEndsMovingExactCfg y0 y1 i) ∧ 400 ≤ c 1 1 0 ∧ c 1 1 0 ≤ 1060 ∧
      ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩⟩ := sixGoalEndsMovingExact_cfg y0 y1
  have inj := sixGoalEndsMovingExact_inj (y1 := y1) h0 h50
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) (sixGoalEndsMovingExactCfg y0 y1) := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsMovingExactCfg y0 y1 := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 1 → c 1 i = c 0 i := fun i h => run_rounds_idle hr 0 i fun h' => h h'
  have rest' : ∀ i, i ≠ 1 → c 1 i = sixGoalEndsMovingExactCfg y0 y1 i := fun i h => by rw [rest i h, c0]
  rw [← c0] at a0 a1 b0 b1 q0 q1 l0 l1 k0 k1 z0 z1
  have P0 : Pair (-1) (c 0) 0 1 := fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    rw [a0, a1, b0]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [z0, z1]; exact ⟨h0, by linarith, h1⟩
  have P := sixGoalEndsPairStays_oneColour hχ hr (fun _ _ => rfl) P0
  have P0' : Pair 1 (c 0) 1 0 := by have := Pair.swap P0; rwa [neg_neg] at this
  have s4 : SeesOpaque (c 0) 1 4 := by
    refine FiveLevel.sees_of_turn fun l h1' h2 => ?_
    unfold turn
    rw [b0, b1, k0, k1]
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · exact absurd rfl h1'
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · exact absurd rfl h2
    · rw [z0, z1]; intro h; linarith
  have lb : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨rfl, 4, by decide, by decide, s4, ?_⟩
    unfold Cap; rw [a0, b0, b1, k0, k1]; norm_num
  obtain ⟨-, -, wide⟩ := sixGoalEndsMove_outTo hχ hr P0' lb (by rw [rest 0 (by decide)])
  have nb : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lb; exact lt_irrefl _ lb
  obtain ⟨t, ht, es⟩ := hr.step 0
  have up : c 1 1 0 ≤ 1060 := by
    have := (sixGoalEndsMovingThree_far (χ := χ) (col := fun _ : Fin 6 => (0 : Fin 1)) (τ := sixGoalEndsSharedSched 0) (A := {4}) (v := 4) (δ := 60) (hr.inj 0) P0' ht (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact ⟨by decide, by decide, s4⟩) (by decide) s4 (fun j => by
      rw [b1]
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a1]; norm_num
      · rw [b1]; norm_num
      · rw [q1]; norm_num
      · rw [l1]; norm_num
      · rw [k1]; norm_num
      · rw [z1]; linarith) (by rw [← es]; exact lb)).2
    rw [← es, a0, b0] at this
    push_cast at this
    linarith
  have dn : 400 ≤ c 1 1 0 := by
    unfold FiveFar.fiveFarWidth at wide
    rw [a0, b0, rest 0 (by decide), a0] at wide
    linarith
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have all : fiveQuietInner (0 : Fin 6) 1 = {2, 3, 4, 5} := by
    ext j
    rw [fiveQuiet_inner]
    revert j; decide
  have M : SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 := Or.inl ⟨rest 0 (by decide), nb⟩
  refine ⟨_, c, hr, fun r => P r (Nat.zero_le r), fun v hv => ?_, ?_, M, ?_, rest', dn, up, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · constructor <;> simp only [a0, a1, b0, q0, q1] <;> norm_num
    · constructor <;> simp only [a0, a1, b0, l0, l1] <;> norm_num
    · constructor <;> simp only [a0, a1, b0, k0, k1] <;> norm_num
    · have : y1 ^ 2 ≤ 400 := by nlinarith
      constructor <;> simp only [a0, a1, b0, z0, z1] <;> linarith
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).2)
  · refine sixGoalEndsMovingExact_many (i := 2) (j := 3) (k := 4) (y := 5) all (by decide) ?_ ?_ (Or.inl ⟨rest 0 (by decide), nb, ?_⟩)
    · rw [rest 2 (by decide), rest 3 (by decide), q0, l0]
    · rw [rest 3 (by decide), rest 4 (by decide), l0, k0]
    · rw [rest 5 (by decide), rest 2 (by decide), z0, q0]; exact h50
  · rintro (h | ⟨h, -⟩)
    · have P1 := P 1 (by omega)
      obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 0 (by decide), rest 2 (by decide), a0, a1, q0, q1] at this
      linarith
    · obtain ⟨i, j, h⟩ := h
      exact h rfl

/-- **The new residual is strictly smaller**, for every choice: a fair run whose first round is a late way out in `SixGoalEndsMovingManyLeft`, while the state after it is not in the new residual.  `Goal3` does not hold before or after the round, it comes later, and the `Pair` stays for ever. -/
theorem sixGoalEndsMovingExact_strict {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ r, Pair (-1) (c r) 0 1) ∧ (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧
    ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingManyLeft (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsMovingExactLeft (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) ∧
    SixGoalEndsPairStaysGoal (fun _ => (0 : Fin 1)) c 0 1 1 := by
  obtain ⟨σ, c, hr, P, N, L, M, old, at1, dn, -, g0, g1⟩ := sixGoalEndsMovingExact_example hχ (y0 := 49) (y1 := -20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have A0 : c 1 0 0 = 0 ∧ c 1 0 1 = 0 := by rw [at1 0 (by decide)]; simp [sixGoalEndsMovingExactCfg]
  have pl : ∀ v ∈ fiveQuietInner (0 : Fin 6) 1, -60 ≤ c 1 v 1 ∧ 49 ≤ c 1 v 0 ∧ c 1 v 0 ≤ 50 := fun v hv => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [at1 v j1]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    all_goals simp [sixGoalEndsMovingExactCfg]; try norm_num
  have W : SixGoalEndsMovingExactWide (c 1) 0 1 := by
    refine ⟨60, 1, 49, by norm_num, by norm_num, ?_, ?_, fun v hv => ?_, fun v hv w hw => ?_⟩
    · rw [A0.1]; linarith
    · rw [A0.1]; linarith
    · obtain ⟨h1, h2, h3⟩ := pl v hv
      rw [A0.1, A0.2]; exact ⟨by linarith, by linarith, by linarith⟩
    · linarith [(pl v hv).2.2, (pl w hw).2.1]
  exact ⟨σ, c, hr, P, N, L, M, old, fun h => h.1 W, g0, g1, sixGoalEndsMovingExact_wide hχ hr (P 1) W old.2⟩

/-- **The new residual is not empty**, for every choice: a fair run, with the same `Pair` in every round, whose first round is a late way out after which the state is in the new residual.  Whether `Goal3` comes in this run is NOT claimed. -/
theorem sixGoalEndsMovingExact_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ r, Pair (-1) (c r) 0 1) ∧ (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧
    ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingExactLeft (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨σ, c, hr, P, N, L, M, old, at1, dn, up, g0, g1⟩ := sixGoalEndsMovingExact_example hχ (y0 := 1) (y1 := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨σ, c, hr, P, N, L, M, (sixGoalEndsMovingExact_state hχ hr (sixGoalEndsNever_card (by decide)) (P 0) (P 1) N L old).resolve_left ?_, g0, g1⟩
  rintro ⟨β, δ, ρ, β0, ρ0, w3, top, dep, wd⟩
  have A0 : c 1 0 0 = 0 ∧ c 1 0 1 = 0 := by rw [at1 0 (by decide)]; simp [sixGoalEndsMovingExactCfg]
  have A4 : c 1 4 0 = 50 ∧ c 1 4 1 = -60 := by rw [at1 4 (by decide)]; simp [sixGoalEndsMovingExactCfg]
  have A5 : c 1 5 0 = 1 := by rw [at1 5 (by decide)]; simp [sixGoalEndsMovingExactCfg]
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have h1 := (dep 4 i4).1
  have h2 := (dep 5 i5).2.1
  have h3 := wd 4 i4 5 i5
  rw [A0.2, A4.2] at h1
  rw [A5, A0.1] at h2
  rw [A4.1, A5] at h3
  rw [A0.1] at top
  have h4 : (190 : ℝ) ^ 2 ≤ (β + 8 / 3 * δ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [mul_nonneg ρ0.le ρ0.le, mul_le_mul h2 up (by linarith) (by norm_num)]

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingExact
