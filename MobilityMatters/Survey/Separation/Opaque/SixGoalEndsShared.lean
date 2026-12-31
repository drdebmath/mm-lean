module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate

/-!
# Six robots with the same two ends: a late way out of one end when the column next to the end that rests is shared

Hub task #7938 (continues #7921, `Opaque/SixGoalEndsLate.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23;
the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.**  Item (1) asks what happens after a LATE way out of one end when two robots share an outer column right after it.  There are two outer columns, one next to the end that RESTS and one next to the end that MOVED.
* **Shared next to the end that rests: SOLVED, for every choice.**  Nobody leaves the disc any more and `Goal3` comes (`_goal`).  ONE such way out is enough.
* **Shared next to the end that moved: OPEN.**  This is the residual `SixGoalEndsSharedLeft`: exactly one end moved, and the outermost column next to it has two robots or more in the state after the round.  It is contained in the old residual (`_smaller`), and it is smaller:
  a round that the old condition leaves open and the new one closes occurs in an admitted run, with `Goal3` neither before nor after it (`_occurs`).

Item (2), late ways out of BOTH ends, is OPEN; nothing about it is proved here.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": the square of the depth is at
most three times the distance of the ends times the distance to the column of each end (`SixGoalEndsEpochsNear`).  "Low landing": `SixGoalEndsReturnLow`.  "Loose": strictly inside the disc.  "Blind": sees neither end.  "Weakly outermost next to `e`": no robot between the ends has a column nearer to `e`; others may share its column.
Below `e` is the end that rests, `f` the one that moves, `o` the side of `e`; so each statement holds for both ends.  A "clean round" is `SixGoalInsideMovesClean`; "short rounds" are `SixGoalEndsLateHist`.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c`; those about one clean round get the first from it.  They are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end** | `sixGoalEndsShared_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); the outermost column next to the end that moved is single after it (`SixGoalEndsSharedFree`) |
| what every late way out looks like without `Goal3`: BOTH ends move, or `SixGoalEndsSharedLeft` | `sixGoalEndsShared_both` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsShared_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; no way out from `T` on moves both ends; `SixGoalEndsSharedFree` after EVERY way out from `T` on |
| the old condition implies the new one; the new residual lies in the old one | `sixGoalEndsShared_free`, `sixGoalEndsShared_smaller` | PROVED.  Hypothesis: `SixGoalEndsLateSingle`; `SixGoalEndsSharedLeft` |
| the new condition holds in a round where the old one fails | `sixGoalEndsShared_occurs` (with `_cfg`, `_ssync`) | PROVED for every choice, an example: one colour, a fair run, the first round.  All hypotheses of `_goal` on this round hold in it.  That the `Pair` stays for ever is NOT claimed |
| the state after the way out | `sixGoalEndsShared_start`, `sixGoalEndsShared_begin` | PROVED.  `_start`: `Pair o` before and after round `s`; `e` rests; the distance of the ends grows fourfold; all near before; each robot is near after it or in the disc over two level robots; `j` alone outermost next to `f` after it.  `_begin`: four robots between the ends; `Pair (-1)` before and after; all near before; no low landing; exactly one end moves; `SixGoalEndsSharedFree` |
| all are strictly inside after the way out; the first state | `SixGoalEndsSharedStart.off`, `.at` | PROVED.  `SixGoalEndsSharedStart`, `Pair o` |
| **the bound next to the end that rests stays** | `SixGoalEndsSharedStart.bound` | PROVED.  `SixGoalEndsSharedStart` in round `u`; `SixGoalEndsLateAt` and short rounds from `u` to `r`; the robot is weakly outermost next to `e` and not on the circle |
| the last turn: `i` next to `e` came to the circle, level with the unmoved `j` next to `f` | `sixGoalEndsShared_turns` | PROVED.  Short rounds and `SixGoalEndsLateAt` up to `r`; all in the third next to `e`; `i`, `j`, `y`, `z` are the robots between the ends, different; `i` weakly outermost next to `e` in all these rounds and alone in round `r`, not on the circle in round `u`, on it in round `r`; `j` not on it in round `r`; `i`, `j` level, `y`, `z` lower; `j` between `z` and `f`, `y` between `z` and `e`.  Conclusion: `False` |
| nobody leaves the disc in one round | `sixGoalEndsShared_noExit` | PROVED.  Four robots between the ends; `SixGoalEndsSharedStart` in round `u`; `SixGoalEndsLateAt` from `u` to `r`; `Pair o` after round `r`; short rounds up to `r` or `SixGoalInsideMovesDead`; the end `e` rests in round `r` |
| nobody leaves the disc, round after round, and the state of the rounds | `sixGoalEndsShared_stay` | PROVED.  Four robots between the ends; `SixGoalEndsSharedStart` in round `u`; `Pair o` and not `Goal3` in all rounds from `u` on |
| the state goes on for a round; all are in the third next to `e` | `SixGoalEndsSharedStart.next`, `.third` | PROVED.  `SixGoalEndsSharedStart`, `SixGoalEndsLateAt`; `.next` also: `Pair o` at the start, a clean round |
| a configuration with single outer columns and the same `e`, `f`, `j`; a second robot; change of the first configuration | `SixGoalEndsSharedStart.bare`, `sixGoalEndsShared_other`, `sixGoalEndsShared_move` | PROVED.  `.bare`: `SixGoalEndsSharedStart`, `Pair o`, `i` between the ends, `i ≠ j`.  `_other`: four robots between the ends.  `_move`: `SixGoalEndsLateAt`, the same places of `e`, `f`, `j` |
| weakly outermost next to `e`: sees `e`; how it moves; does not come nearer to `e`; rests on the circle | `sixGoalEndsShared_sees`, `_edge`, `_out`, `_rests` | PROVED.  All: weakly outermost next to `e`.  `_sees`: distinct robots, `Pair o`.  `_edge`: a clean round, the robot moves.  `_out`: a clean round, all in the third next to `e`.  `_rests`: short rounds, on the circle at the first of them |
| the strict order of columns stays; weakly outermost at last means so before | `sixGoalEndsShared_order`, `_back` | PROVED.  Short rounds |
| the real bound for a landing over two level places | `sixGoalEndsShared_keepReal` | PROVED.  The inequalities of the statement |

## The proof

The frame is that of `SixGoalEndsLate.lean`: nobody but a blind robot `z` could leave the disc, and only over two level robots `k`, `l`, where `k` is outermost next to `e` and `l = j` outermost next to `f`.  In that file `k` was alone in its column from the start, so it was at its first place or on the circle.  Now `k` can have sunk in a shared column.
* **`k` loose.**  Let `W` be the old distance, `K` the distance of `k` to the column of `e`.  A sink of `k` ends higher than a lower robot `g` of its column and away from `e`.  If `g` was loose, `g` had the bound `depth² ≤ κ W K`, so `k` has it after the sink.  If `g` was on the circle, it rests, and `k` is not outermost any more.
  So the bound stays, and it is enough: the landing over `k`, `l` is in the disc if `κ W + L ≤ W'`, where `L ≤ W` belongs to `l` and `W' ≥ (κ + 1) W` is the new distance.
* **`k` on the circle.**  Then `l` never moved, and the argument on the last round in which one of the other two moved goes through with weak order next to `e` (`_turns`; its text follows `sixGoalEndsLate_turns`).

## What is not covered

* **The rest of item (1)**: `SixGoalEndsSharedLeft`, two or more robots in the outermost column next to the end that MOVED, right after the way out.  Then `l` itself can sink, more than once.  Neither excluded nor shown to happen.  By hand only (unchecked): its column stays below about 0.4 of the new distance, but the bound for a sink between two level robots needs a third,
  and `k` and `l` can reach one level in the same round, which the last-turn argument does not treat.
* **Item (2)**, late ways out in which BOTH ends move, also with single outer columns.
* That late ways out leave a single column next to the end that moved.  It is a hypothesis of `_goal` and `_three`.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.  Whether low landings can come for ever is open.
* Runs in which less than three of the four are in the disc again and again (for `_both` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_both`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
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

noncomputable section

open Classical

/-! ## Real numbers -/

/-- The bound for a landing over the level places at the distances `K`, `L`, where only the bounds of the depth `d` on the side of `K` are used: `L` is at most the old distance `W`, or it is on the new circle. -/
theorem sixGoalEndsShared_keepReal {W W' κ K L X d s : ℝ} (W0 : 0 < W) (k3 : 3 ≤ κ) (hW : (κ + 1) * W ≤ W') (K0 : 0 ≤ K) (KX : K ≤ X) (XL : X ≤ L) (h1 : d ^ 2 ≤ κ * W * K) (h2 : 2 * d ^ 2 ≤ κ * W * W) (hs : s ^ 2 ≤ (X - K) * (L - X))
    (hL : L ≤ W ∨ (d ^ 2 = L * (W' - L) ∧ 3 * L ≤ 4 * W)) : (d + s) ^ 2 ≤ X * (W' - X) := by
  have LW : L ≤ W := by
    rcases hL with h | ⟨e, h⟩
    · exact h
    by_contra no
    push Not at no
    have a1 : W * ((κ + 1) * W - L) ≤ L * (W' - L) := mul_le_mul no.le (by linarith) (by nlinarith) (by linarith)
    nlinarith [mul_pos W0 W0]
  have D0 : 0 ≤ κ * W / 3 := by positivity
  exact sixGoalEndsLow_keepReal (D := κ * W / 3) (A := K) (u := X - K) (v := L - X) D0 K0 (by linarith) (by linarith) (by linarith) hs (by linarith) (by linarith)

/-! ## The robots next to the end that rests -/

section Rounds

variable {n m : ℕ} {p q p0 p1 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o κ W : ℝ} {e f i j v w y z : Fin n} {u r : ℕ}

/-- A robot that is weakly outermost next to `e` sees `e`. -/
theorem sixGoalEndsShared_sees (hp : Function.Injective p) (H : Pair o p e f) (hi : i ≠ e ∧ i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → o * p v 0 ≤ o * p i 0) : SeesOpaque p i e := by
  by_contra h
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp h
  obtain ⟨i0, i1⟩ := H.strict hi.1 hi.2
  obtain ⟨c1, c2⟩ := sixGoalEndsLate_cols (o := -o) B (by linarith)
  have := top l l2 fun h => by rw [h] at c2; linarith
  linarith

/-- **A move of a robot that is weakly outermost next to `e`**: it was strictly inside, it changes its column, and it goes to the circle or stays higher than a robot that was in its column. -/
theorem sixGoalEndsShared_edge (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hi : i ≠ e ∧ i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → o * p v 0 ≤ o * p i 0) (hm : q i ≠ p i) :
    ¬ OnCirc (p e) (p f) (p i) ∧ SeesOpaque p i e ∧ SeesOpaque p i f ∧ q i 0 ≠ p i 0 ∧ (OnCirc (p e) (p f) (q i) ∨ ∃ g, (g ≠ e ∧ g ≠ f) ∧ g ≠ i ∧ p g 0 = p i 0 ∧ p g 1 < q i 1) := by
  have se := sixGoalEndsShared_sees C.R.inj C.R.old hi top
  have il := C.R.old.low i hi.1 hi.2
  obtain ⟨⟨-, -, h1⟩, -, sf, M, -, -⟩ := C.sighted hi (Or.inl se) hm
  refine ⟨h1, se, sf, M.ne, ?_⟩
  rcases M.kind with ⟨-, -, k2⟩ | ⟨k1, -⟩
  · refine k2.imp id ?_
    rintro ⟨⟨g, g1, g2, g3, g4⟩ | ⟨k, l, -, -, k3, k4, k5, k6⟩, low⟩
    · exact ⟨g, C.innerLow (g4.trans il), g1, g3, low g g1 g2 g3 g4⟩
    · exfalso
      obtain ⟨a1, a2⟩ := C.innerLow (v := k) (by rw [k3]; exact il)
      obtain ⟨b1, b2⟩ := C.innerLow (v := l) (by rw [k4]; exact il)
      have h1 := top k a1 a2
      have h2 := top l b1 b2
      rcases C.R.old.ho with ho | ho <;> rw [ho] at h1 h2 <;> linarith
  · exact absurd k1 h1

/-- Such a robot does not come nearer to `e`, if it is in the third next to `e`. -/
theorem sixGoalEndsShared_out (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hi : i ≠ e ∧ i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → o * p v 0 ≤ o * p i 0) (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0) : o * q i 0 ≤ o * p i 0 := by
  by_cases hm : q i = p i
  · rw [hm]
  obtain ⟨h1, se, sf, -, -⟩ := sixGoalEndsShared_edge C hi top hm
  rcases sixGoalEndsLate_inward C hi se sf h1 hm with h | h
  · exact h
  · linarith [third i hi.1 hi.2]

/-- The strict order of the columns stays while the steps are short. -/
theorem sixGoalEndsShared_order (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) {t : ℕ} (ut : u ≤ t) (h : o * c t v 0 < o * c t w 0) : ∀ t', t ≤ t' → t' ≤ r → o * c t' v 0 < o * c t' w 0 := fun t' h1 => by
  induction t', h1 using Nat.le_induction with
  | base => exact fun _ => h
  | succ a h1 ih =>
    intro h2
    obtain ⟨s, C, N⟩ := Q a (by omega) (by omega)
    exact sixGoalInside_order C.R.old.ho (N v hv.1 hv.2) (N w hw.1 hw.2) (ih (by omega))

/-- Who is weakly outermost next to `e` in round `r` was so in all rounds before. -/
theorem sixGoalEndsShared_back (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hi : i ≠ e ∧ i ≠ f) (h : ∀ v, v ≠ e → v ≠ f → o * c r v 0 ≤ o * c r i 0) :
    ∀ t, u ≤ t → t ≤ r → ∀ v, v ≠ e → v ≠ f → o * c t v 0 ≤ o * c t i 0 := fun t h1 h2 v v1 v2 => by
  by_contra no
  exact absurd (sixGoalEndsShared_order Q hi ⟨v1, v2⟩ h1 (not_le.1 no) r h2 le_rfl) (not_lt.2 (h v v1 v2))

/-- On the circle it rests. -/
theorem sixGoalEndsShared_rests (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hi : i ≠ e ∧ i ≠ f) (top : ∀ t, u ≤ t → t ≤ r → ∀ v, v ≠ e → v ≠ f → o * c t v 0 ≤ o * c t i 0) {a : ℕ} (ua : u ≤ a) (ca : OnCirc (c a e) (c a f) (c a i)) :
    ∀ t, a ≤ t → t ≤ r → c t i = c a i ∧ OnCirc (c t e) (c t f) (c t i) := fun t h => by
  induction t, h using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, ca⟩
  | succ t h ih =>
    intro h1
    obtain ⟨s, C, N⟩ := Q t (by omega) (by omega)
    obtain ⟨g1, g2⟩ := ih (by omega)
    have : c (t + 1) i = c t i := by
      by_contra hm
      exact (sixGoalEndsShared_edge C hi (top t (by omega) (by omega)) hm).1 g2
    exact ⟨this.trans g1, by rw [C.R.ee, C.R.ef, this]; exact g2⟩

/-- **The four robots right after the way out, with any columns next to `e`**: as `SixGoalEndsLateStart`, but nothing is asked of the outermost column next to the end `e` that rests. -/
structure SixGoalEndsSharedStart (κ W o : ℝ) (p : Config n) (e f j : Fin n) : Prop where
  W0 : 0 < W
  k3 : 3 ≤ κ
  wide : (κ + 1) * W ≤ o * p e 0 - o * p f 0
  col : ∀ v, v ≠ e → v ≠ f → 0 < o * p e 0 - o * p v 0 ∧ o * p e 0 - o * p v 0 < W
  toE : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ κ * W * (o * p e 0 - o * p v 0)
  toF : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ κ * W * (W - (o * p e 0 - o * p v 0))
  ji : j ≠ e ∧ j ≠ f
  last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p j 0 < o * p v 0

/-- Then all are in the new disc and none is on the new circle. -/
theorem SixGoalEndsSharedStart.off (S : SixGoalEndsSharedStart κ W o p e f j) (H : Pair o p e f) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) ∧ ¬ OnCirc (p e) (p f) (p v) := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, sixGoalEndsLate_circ H.ho H.lev.symm]
  obtain ⟨h1, h2⟩ := S.col v ve vf
  have := S.toE v ve vf
  have h3 : κ * W * (o * p e 0 - o * p v 0) < (o * p e 0 - o * p v 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p v 0)) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith [S.wide]) h1
  exact ⟨by linarith, fun h => by linarith⟩

theorem SixGoalEndsSharedStart.at (S : SixGoalEndsSharedStart κ W o p e f j) (H : Pair o p e f) : SixGoalEndsLateAt W o p p e f j :=
  ⟨H, rfl, rfl, fun _ h1 h2 => (S.off H h1 h2).1, fun _ h1 h2 h => absurd h (S.off H h1 h2).2, S.last, Or.inl rfl⟩

/-- `SixGoalEndsLateAt` uses of the first configuration only the places of the ends and of `j`. -/
theorem sixGoalEndsShared_move (R : SixGoalEndsLateAt W o p0 p e f j) (h1 : p1 e = p0 e) (h2 : p1 f = p0 f) (h3 : p1 j = p0 j) : SixGoalEndsLateAt W o p1 p e f j :=
  ⟨R.H, R.ee.trans h1.symm, R.ef.trans h2.symm, R.D, R.irr, R.last, by rw [h3]; exact R.place⟩

/-- **A configuration with single outer columns** and the same places of the ends and of `j`: so the lemmas of `SixGoalEndsLate.lean` that use only these places can be applied. -/
theorem SixGoalEndsSharedStart.bare (S : SixGoalEndsSharedStart κ W o p e f j) (H : Pair o p e f) (hi : i ≠ e ∧ i ≠ f) (ij : i ≠ j) : ∃ p1, SixGoalEndsLateStart κ W o p1 e f i j ∧ p1 e = p e ∧ p1 f = p f ∧ p1 j = p j := by
  obtain ⟨l0, l1⟩ := S.col j S.ji.1 S.ji.2
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have fe : f ≠ e := fun h => by have := H.lt; rw [h] at this; exact lt_irrefl _ this
  set L := o * p e 0 - o * p j 0 with hL
  let pt : ℝ → P := fun x => !₂[p e 0 - o * x, p e 1]
  have pt0 : ∀ x, o * p e 0 - o * pt x 0 = x := fun x => by
    show o * p e 0 - o * (p e 0 - o * x) = x
    linear_combination x * oo
  have pt1 : ∀ x, pt x 1 = p e 1 := fun _ => rfl
  let p1 : Config n := fun v => if v = e then p e else if v = f then p f else if v = j then p j else if v = i then pt (L / 3) else pt (L / 2)
  have he : p1 e = p e := ite_eq_left rfl
  have hf : p1 f = p f := (ite_eq_right fe).trans (ite_eq_left rfl)
  have hj : p1 j = p j := (ite_eq_right S.ji.1).trans ((ite_eq_right S.ji.2).trans (ite_eq_left rfl))
  have hi' : p1 i = pt (L / 3) := (ite_eq_right hi.1).trans ((ite_eq_right hi.2).trans ((ite_eq_right ij).trans (ite_eq_left rfl)))
  have hv : ∀ v, v ≠ e → v ≠ f → v ≠ j → v ≠ i → p1 v = pt (L / 2) := fun v v1 v2 v3 v4 => (ite_eq_right v1).trans ((ite_eq_right v2).trans ((ite_eq_right v3).trans (ite_eq_right v4)))
  have kW : 0 ≤ κ * W := mul_nonneg (by linarith [S.k3]) S.W0.le
  have key : ∀ v, v ≠ e → v ≠ f → v = j ∨ ∃ x, 0 < x ∧ x < L ∧ p1 v = pt x := fun v v1 v2 => by
    by_cases h : v = j
    · exact Or.inl h
    by_cases h' : v = i
    · exact Or.inr ⟨L / 3, by linarith, by linarith, by rw [h', hi']⟩
    · exact Or.inr ⟨L / 2, by linarith, by linarith, hv v v1 v2 h h'⟩
  refine ⟨p1, ⟨S.W0, S.k3, by rw [he, hf]; exact S.wide, fun v v1 v2 => ?_, fun v v1 v2 => ?_, fun v v1 v2 => ?_, hi, S.ji, fun v v1 v2 v3 => ?_, fun v v1 v2 v3 => ?_⟩, he, hf, hj⟩
  · rcases key v v1 v2 with h | ⟨x, x0, x1, h⟩
    · rw [h, he, hj]; exact ⟨l0, l1⟩
    · rw [h, he, pt0]; exact ⟨x0, by linarith⟩
  · rcases key v v1 v2 with h | ⟨x, x0, x1, h⟩
    · rw [h, he, hj]; exact S.toE j S.ji.1 S.ji.2
    · rw [h, he, pt0, pt1, sub_self, zero_pow two_ne_zero]; exact mul_nonneg kW x0.le
  · rcases key v v1 v2 with h | ⟨x, x0, x1, h⟩
    · rw [h, he, hj]; exact S.toF j S.ji.1 S.ji.2
    · rw [h, he, pt0, pt1, sub_self, zero_pow two_ne_zero]; exact mul_nonneg kW (by linarith)
  · have a := pt0 (L / 3)
    rw [hi']
    by_cases h : v = j
    · rw [h, hj]; linarith
    · rw [hv v v1 v2 h v3]; linarith [pt0 (L / 2)]
  · rcases key v v1 v2 with h | ⟨x, x0, x1, h⟩
    · exact absurd h v3
    · rw [h, hj]; linarith [pt0 x]

/-- A second robot between the ends. -/
theorem sixGoalEndsShared_other (four : (fiveQuietInner e f).card = 4) (j : Fin n) : ∃ i, (i ≠ e ∧ i ≠ f) ∧ i ≠ j := by
  obtain ⟨i, hi, ij⟩ := Finset.exists_mem_ne (show 1 < (fiveQuietInner e f).card by omega) j
  exact ⟨i, fiveQuiet_inner.1 hi, ij⟩

/-- All robots are in the third next to `e`. -/
theorem SixGoalEndsSharedStart.third (S : SixGoalEndsSharedStart κ W o p0 e f j) (R : SixGoalEndsLateAt W o p0 p e f j) : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 := fun v v1 v2 => by
  have hj : 3 * (o * p e 0 - o * p j 0) ≤ 4 * W := by
    rcases R.place with h | h
    · rw [h, R.ee]; linarith [(S.col j S.ji.1 S.ji.2).2, S.W0]
    · exact h.2
  have h4 : 4 * W ≤ o * p e 0 - o * p f 0 := by
    rw [R.ee, R.ef]; nlinarith [S.wide, S.W0, S.k3]
  by_cases h : v = j
  · rw [h]; linarith
  · linarith [R.last v v1 v2 h]

/-- **One round**: `SixGoalEndsLateAt.next` for any columns next to `e`. -/
theorem SixGoalEndsSharedStart.next (S : SixGoalEndsSharedStart κ W o p0 e f j) (H0 : Pair o p0 e f) (R : SixGoalEndsLateAt W o p0 p e f j) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsLateAt W o p0 q e f j ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f) := by
  obtain ⟨i, hi, ij⟩ := sixGoalEndsShared_other C.four j
  obtain ⟨p1, S1, h1, h2, h3⟩ := S.bare H0 hi ij
  obtain ⟨N, K⟩ := (sixGoalEndsShared_move R h1 h2 h3).next S1 C
  exact ⟨sixGoalEndsShared_move N h1.symm h2.symm h3.symm, K⟩

/-- **The bound next to `e` stays**: a robot that is weakly outermost next to `e` and not on the circle has the bound of a near robot on the side of `e`, also after sinks in a shared column. -/
theorem SixGoalEndsSharedStart.bound (S : SixGoalEndsSharedStart κ W o (c u) e f j) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (Q : SixGoalEndsLateHist χ col σ o c e f u r) :
    ∀ t, u ≤ t → t ≤ r → ∀ v, (v ≠ e ∧ v ≠ f) → (∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t v 0) → ¬ OnCirc (c t e) (c t f) (c t v) →
      (c t v 1 - c t e 1) ^ 2 ≤ κ * W * (o * c t e 0 - o * c t v 0) ∧ 2 * (c t v 1 - c t e 1) ^ 2 ≤ κ * W * W := fun t h => by
  have kW : 0 ≤ κ * W := mul_nonneg (by linarith [S.k3]) S.W0.le
  induction t, h using Nat.le_induction with
  | base =>
    intro _ v hv _ _
    have a := S.toE v hv.1 hv.2
    have b := S.toF v hv.1 hv.2
    exact ⟨a, by linarith⟩
  | succ t h ih =>
    intro h1 v hv top nc
    obtain ⟨s, C, N⟩ := Q t h (by omega)
    have back : ∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t v 0 := fun w w1 w2 => by
      by_contra no
      exact absurd (sixGoalInside_order C.R.old.ho (N v hv.1 hv.2) (N w w1 w2) (not_le.1 no)) (not_lt.2 (top w w1 w2))
    have ih := ih (by omega)
    rw [C.R.ee, C.R.ef] at nc
    rw [C.R.ee]
    by_cases hm : c (t + 1) v = c t v
    · rw [hm] at nc ⊢; exact ih v hv back nc
    obtain ⟨-, -, -, ne, g | ⟨g, hg, gv, g0, g1⟩⟩ := sixGoalEndsShared_edge C hv back hm
    · exact absurd g nc
    have le := sixGoalEndsShared_out C hv back (S.third (R t h (by omega)))
    have lt : o * c (t + 1) v 0 < o * c t v 0 := lt_of_le_of_ne le fun h => ne (by rcases C.R.old.ho with ho | ho <;> rw [ho] at h <;> linarith)
    have backg : ∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t g 0 := by rw [g0]; exact back
    have gc : ¬ OnCirc (c t e) (c t f) (c t g) := fun gc => by
      have : c (t + 1) g = c t g := by
        by_contra hm
        exact (sixGoalEndsShared_edge C hg backg hm).1 gc
      have := top g hg.1 hg.2
      rw [‹c (t + 1) g = c t g›, g0] at this
      linarith
    obtain ⟨b1, b2⟩ := ih g hg backg gc
    have low := C.R.new.low v hv.1 hv.2
    rw [C.R.ee] at low
    have sq : (c (t + 1) v 1 - c t e 1) ^ 2 ≤ (c t g 1 - c t e 1) ^ 2 := by nlinarith
    rw [g0] at b1
    exact ⟨sq.trans (b1.trans (mul_le_mul_of_nonneg_left (by linarith) kW)), by linarith⟩

/-- **The last turn**, with a shared column next to `e` allowed: `i` is weakly outermost next to `e` in all rounds and alone at last; it came to the circle after the way out, `j` next to `f` never moved, and they are level in round `r`.
Then no robot `z` below them has `j` on its line to `f` and the fourth robot `y` on its line to `e`.  The proof is that of `sixGoalEndsLate_turns` with weak order next to `e`. -/
theorem sixGoalEndsShared_turns (Q : SixGoalEndsLateHist χ col σ o c e f u r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (ur : u ≤ r) (W3 : ∀ t, u ≤ t → t ≤ r → ∀ v, v ≠ e → v ≠ f → 3 * (o * c t e 0 - o * c t v 0) ≤ o * c t e 0 - o * c t f 0) (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (hy : y ≠ e ∧ y ≠ f) (hz : z ≠ e ∧ z ≠ f)
    (yi : y ≠ i) (yj : y ≠ j) (zi : z ≠ i) (zj : z ≠ j) (yz : y ≠ z) (all : ∀ v, v ≠ e ∧ v ≠ f → v = i ∨ v = j ∨ v = y ∨ v = z) (top : ∀ t, u ≤ t → t ≤ r → ∀ v, v ≠ e → v ≠ f → o * c t v 0 ≤ o * c t i 0) (firstR : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c r v 0 < o * c r i 0)
    (iu : ¬ OnCirc (c u e) (c u f) (c u i)) (ic : OnCirc (c r e) (c r f) (c r i)) (jc : ¬ OnCirc (c r e) (c r f) (c r j)) (lev : c r i 1 = c r j 1) (yl : c r y 1 < c r j 1) (zl : c r z 1 < c r j 1)
    (B1 : StageInside.Between (c r) z j f) (B2 : StageInside.Between (c r) z y e) : False := by
  have ho := (R u le_rfl ur).H.ho
  have still := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (Q.still hj R jc (r - t) t (by omega) h1).1
  have ee := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (R t h1 h2).ee
  have ef := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (R t h1 h2).ef
  have ylo : SixGoalReturnsLoose (c r) e f y := by
    have Rr := R r ur le_rfl
    have inj : Function.Injective (c r) := by
      rcases Nat.eq_or_lt_of_le ur with h | h
      · exact absurd (h ▸ ic) iu
      · obtain ⟨s, C, -⟩ := Q (r - 1) (by omega) (by omega)
        have := C.injq
        rwa [show r - 1 + 1 = r by omega] at this
    exact sixGoalReturns_between inj Rr.H (Rr.D z hz.1 hz.2) (le_of_eq (circ_ends Rr.H.lev.symm).1) hz.1 B2
  -- the round in which `i` comes to the circle
  obtain ⟨q, uq, qr, q1, q2⟩ := sixGoalEndsLate_last (fun t => OnCirc (c u e) (c u f) (c t i)) (r - u) u r (by omega) fun h => iu (h.mpr (by rw [← ee r ur le_rfl, ← ef r ur le_rfl]; exact ic))
  have cq1 : OnCirc (c u e) (c u f) (c (q + 1) i) := q2.mpr (by rw [← ee r ur le_rfl, ← ef r ur le_rfl]; exact ic)
  have cq : ¬ OnCirc (c u e) (c u f) (c q i) := fun h => q1 (propext ⟨fun _ => cq1, fun _ => h⟩)
  have after : ∀ t, q + 1 ≤ t → t ≤ r → c t i = c r i ∧ OnCirc (c t e) (c t f) (c t i) := fun t h1 h2 => by
    have key := sixGoalEndsShared_rests Q hi top (a := q + 1) (by omega) (by rw [ee _ (by omega) (by omega), ef _ (by omega) (by omega)]; exact cq1)
    exact ⟨(key t h1 h2).1.trans (key r (by omega) le_rfl).1.symm, (key t h1 h2).2⟩
  -- in this round `y` or `z` is higher than `j`
  have high : c r j 1 < c q i 1 ∧ ∃ v, (v = y ∨ v = z) ∧ c r j 1 < c q v 1 := by
    obtain ⟨s, C, N⟩ := Q q uq qr
    have si := sixGoalEndsShared_sees C.R.inj C.R.old hi (top q uq qr.le)
    have hm : c (q + 1) i ≠ c q i := fun h => cq (h ▸ cq1)
    obtain ⟨-, -, -, M, dn, -⟩ := C.sighted hi (Or.inl si) hm
    rw [(after (q + 1) le_rfl (by omega)).1, lev] at dn
    refine ⟨dn, ?_⟩
    have ij : j ≠ i := fun h => jc (h ▸ ic)
    have ns : ¬ SeesOpaque (c q) i j := fun h => M.lev j ij h (by rw [(after (q + 1) le_rfl (by omega)).1, lev, still q uq qr.le])
    obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj ns
    obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols B ((R q uq qr.le).last i hi.1 hi.2 ij.symm)
    have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a2; linarith [(C.R.old.strict hi.1 hi.2).2], fun h => by rw [h] at a1; linarith [(C.R.old.strict hj.1 hj.2).1]⟩
    refine ⟨v, ((all v vi).resolve_left v1).resolve_left v2, ?_⟩
    obtain ⟨t, t0, t1, -, e1⟩ := B
    rw [still q uq qr.le] at e1
    rw [e1]
    nlinarith
  obtain ⟨iq, v, hv, vq⟩ := high
  -- the last round in which `y` or `z` moves
  obtain ⟨p, qp, pr, p1, p2⟩ := sixGoalEndsLate_last (fun t => (c t y, c t z)) (r - q) q r (by omega) fun h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hv with rfl | rfl
    · rw [h1] at vq; linarith
    · rw [h2] at vq; linarith
  obtain ⟨ey, ez⟩ := Prod.mk.inj p2
  have up : u ≤ p := uq.trans qp
  obtain ⟨s, C, N⟩ := Q p up pr
  have la := (R p up pr.le).last
  have jp := still p up pr.le
  have H := C.R.old
  have Hr := (R r ur le_rfl).H
  obtain ⟨f0, -⟩ := H.strict hj.1 hj.2
  obtain ⟨-, e0⟩ := H.strict hi.1 hi.2
  have iy := top p up pr.le y hy.1 hy.2
  have iz := top p up pr.le z hz.1 hz.2
  have ij := la i hi.1 hi.2 fun h => jc (h ▸ ic)
  have jy := la y hy.1 hy.2 yj
  have jz := la z hz.1 hz.2 zj
  have ord : o * c p z 0 ≤ o * c p y 0 := by
    by_contra h
    have := sixGoalInside_order ho (N y hy.1 hy.2) (N z hz.1 hz.2) (not_le.1 h)
    rw [ey, ez] at this
    have := (sixGoalEndsLate_cols (o := -o) B2 (by linarith [(Hr.strict hz.1 hz.2).2])).2
    linarith
  -- where `i` is higher than `j` or on the circle for good
  have ip : c r j 1 < c p i 1 ∨ (c p i = c r i ∧ OnCirc (c p e) (c p f) (c p i)) := by
    rcases Nat.eq_or_lt_of_le qp with h | h
    · rw [← h]; exact Or.inl iq
    · exact Or.inr (after p h pr.le)
  -- `i` does not come nearer to `e`
  have iout : o * c r i 0 ≤ o * c p i 0 := by
    rcases Nat.eq_or_lt_of_le qp with h | h
    · subst h
      rw [← (after (q + 1) le_rfl (by omega)).1]
      exact sixGoalEndsShared_out C hi (top q up pr.le) (W3 q up pr.le)
    · rw [(after p h pr.le).1]
  -- who can be on which side of `y` and `z`
  have eSide : ∀ v, v ≠ e ∧ v ≠ f → o * c p y 0 < o * c p v 0 → v = i := fun v hv h => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · rfl
    · linarith
    · exact absurd h (lt_irrefl _)
    · linarith
  have fSide : ∀ v, v ≠ e ∧ v ≠ f → o * c p v 0 < o * c p z 0 → v = j := fun v hv h => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · linarith
    · rfl
    · linarith
    · exact absurd h (lt_irrefl _)
  -- a blind move of `y` needs `i` level with `z` or `j`
  have yBlind : ¬ SeesOpaque (c p) y e → ¬ SeesOpaque (c p) y f → c (p + 1) y ≠ c p y → c p z 1 < c r j 1 → c r j 1 < c p i 1 → False := fun na nb hm hzj hij => by
    obtain ⟨k, l, h, h', S⟩ := sixGoalEndsLate_blind C hy na nb hm
    have ek := eSide k S.ki S.T.ck
    have := S.T.lev
    rw [ek] at this
    have cr := S.T.cr
    rcases all l S.ri with h | h | h | h
    · rw [h] at cr; linarith
    · rw [h, jp] at this; linarith
    · rw [h] at cr; exact lt_irrefl _ cr
    · rw [h] at this; linarith
  by_cases hm : c (p + 1) z = c p z
  · have hy' : c (p + 1) y ≠ c p y := fun h => p1 (by rw [h, hm])
    have zr : c p z = c r z := hm.symm.trans ez
    have iz' : o * c p z 0 < o * c p i 0 := by rw [zr]; exact (firstR z hz.1 hz.2 zi).trans_le iout
    have syz : SeesOpaque (c p) y z := by
      by_contra h
      obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj h
      obtain ⟨a1, a2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
      have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a1; linarith, fun h => by rw [h] at a2; linarith⟩
      rcases all v vi with h | h | h | h
      · rw [h] at a1 B
        have := (sixGoalEndsLate_cols (o := o) B (by linarith)).2
        linarith
      · rw [h] at a2; linarith
      · exact v1 h
      · exact v2 h
    by_cases so : SeesOpaque (c p) y e ∨ SeesOpaque (c p) y f
    · refine C.offE hy so hy' yz.symm hz.1 syz ?_
      have := sixGoalInsideMoves_turnB B2
      rw [ee r ur le_rfl] at this
      rw [ee p up pr.le, zr, ey]
      unfold turn at this ⊢
      linarith
    · obtain ⟨na, nb⟩ := not_or.1 so
      refine yBlind na nb hy' (by rw [zr]; exact zl) (ip.resolve_right fun h => ?_)
      obtain ⟨k, l, h1, h', S⟩ := sixGoalEndsLate_blind C hy na nb hy'
      have := eSide h1 S.T.nh.2 S.T.ch
      exact S.lh.2.2 (this ▸ h.2)
  · have szj : SeesOpaque (c p) z j := by
      by_contra h
      obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj h
      obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols B jz
      exact v2 (fSide v ⟨fun h => by rw [h] at a2; linarith, fun h => by rw [h] at a1; linarith⟩ a2)
    by_cases so : SeesOpaque (c p) z e ∨ SeesOpaque (c p) z f
    · refine C.swap.offE hz.symm so.symm hm zj.symm hj.2 szj ?_
      have := sixGoalInsideMoves_turnB B1
      rw [ef r ur le_rfl] at this
      rw [ef p up pr.le, jp, ez]
      exact this
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, l, h1, h', S⟩ := sixGoalEndsLate_blind C hz na nb hm
    have el := fSide l S.ri S.T.cr
    have eh' := fSide h' S.T.nh'.2 S.T.ch'
    have zup := S.up
    have klev := S.T.lev
    have ck := S.T.ck
    rw [el, jp] at klev
    rcases all k S.ki with h | h | h | h
    · -- `i` is the end of the view
      subst h
      obtain ⟨i1, i2⟩ := ip.resolve_left fun h => by linarith
      have eh : h1 = y := by
        rcases all h1 S.T.nh.2 with h | h | h | h
        · exact absurd (h ▸ i2) S.lh.2.2
        · have := S.T.ch; rw [h] at this; linarith
        · exact h
        · exact absurd h S.T.nh.1
      have zy := S.T.ch
      rw [eh] at zy
      have nr : ¬ FiveQuietReason (c p) z := by
        have zlow := H.low z hz.1 hz.2
        rintro (⟨g, g1, -, g3, g4⟩ | ⟨g, g', -, -, g3, g4, g5, g6⟩)
        · rcases all g (C.innerLow (g4.trans zlow)) with h | h | h | h
          · rw [h] at g3; rw [g3] at ck; exact lt_irrefl _ ck
          · rw [h] at g3; rw [g3] at jz; exact lt_irrefl _ jz
          · rw [h] at g3; rw [g3] at zy; exact lt_irrefl _ zy
          · exact g1 h
        · have hg := C.innerLow (v := g) (by rw [g3]; exact zlow)
          have hg' := C.innerLow (v := g') (by rw [g4]; exact zlow)
          rcases ho with ho | ho
          · have := fSide g hg (by rw [ho]; linarith)
            rw [this, jp] at g3; linarith
          · have := fSide g' hg' (by rw [ho]; linarith)
            rw [this, jp] at g4; linarith
      have KL : c p k 1 = c p j 1 := by rw [klev, jp]
      by_cases on : OnCirc (c p k) (c p l) (c p z)
      · obtain ⟨t, t0, t1, a0, a1⟩ := S.T.B'
        rw [eh'] at a0 a1
        rw [el] at on
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 ij f0 t0 t1 a0 a1 on (C.D z hz.1 hz.2)
      · have on' := (S.down on).resolve_right nr
        rw [el] at on'
        obtain ⟨t, t0, t1, a0, a1⟩ := B1
        rw [← ez, ef r ur le_rfl, ← ef p up pr.le, ← jp] at a0 a1
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 ij f0 t0 t1 a0 a1 on' (C.Dq z hz.1 hz.2)
    · rw [h] at ck; linarith
    · -- `y` is the end of the view, and `i` is hidden behind it
      subst h
      have hij : c r j 1 < c p i 1 := by
        by_cases ns : SeesOpaque (c p) z i
        · rcases S.T.outk i zi.symm ns with g | ⟨g, g'⟩
          · linarith
          · rw [klev] at g'
            refine lt_of_le_of_ne g' fun h => yi (C.R.inj (P_ext g.symm (by rw [klev, h])))
        obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj ns
        obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols (o := -o) B (by linarith)
        have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a1; linarith, fun h => by rw [h] at a2; linarith⟩
        rcases all v vi with h | h | h | h
        · exact absurd h v2
        · rw [h] at a2; linarith
        · obtain ⟨t, t0, t1, -, b1⟩ := B
          rw [h, klev] at b1
          rw [klev] at zup
          nlinarith
        · exact absurd h v1
      have hy' : c (p + 1) k ≠ c p k := fun h => by rw [ey] at h; rw [h] at yl; linarith
      by_cases so : SeesOpaque (c p) k e ∨ SeesOpaque (c p) k f
      · have lq : SixGoalReturnsLoose (c (p + 1)) e f k := by
          obtain ⟨b1, b2, b3⟩ := ylo
          rw [ee r ur le_rfl, ef r ur le_rfl, ← ey] at b2 b3
          exact ⟨b1, by rw [ee _ (by omega) pr, ef _ (by omega) pr]; exact b2, by rw [ee _ (by omega) pr, ef _ (by omega) pr]; exact b3⟩
        rcases C.sinks hy so hy' lq with ⟨g, g1, g2, -, g3, g4⟩ | ⟨g, g', hg, hg', g3, g4, g5, g6⟩
        · rcases all g g1 with h | h | h | h
          · rw [h] at g4; linarith
          · rw [h] at g3; rw [g3] at jy; exact lt_irrefl _ jy
          · exact g2 h
          · rw [h] at g3; rw [g3] at ck; exact lt_irrefl _ ck
        · rcases ho with ho | ho
          · have := eSide g' hg' (by rw [ho]; linarith)
            rw [this] at g4; linarith
          · have := eSide g hg (by rw [ho]; linarith)
            rw [this] at g3; linarith
      · obtain ⟨na', nb'⟩ := not_or.1 so
        exact yBlind na' nb' hy' (by linarith) hij
    · exact absurd h S.T.nk

end Rounds

/-! ## Nobody leaves the disc any more -/

section Stay

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o κ W : ℝ} {e f j v y z : Fin n} {u r : ℕ}

/-- **No robot leaves the disc in round `r`**, if none did since the way out, the steps were short, and the outermost robot next to the end that moved was alone in its column right after it. -/
theorem sixGoalEndsShared_noExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsSharedStart κ W o (c u) e f j) (ur : u ≤ r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (P : Pair o (c (r + 1)) e f)
    (Q : SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) (ee : c (r + 1) e = c r e) (hz : z ≠ e ∧ z ≠ f) : InDisc (c r e) (c r f) (c (r + 1) z) := by
  by_contra out
  have Rr := R r ur le_rfl
  have H := Rr.H
  have ho := H.ho
  have hp := hr.inj r
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ Rr.D z hz.1 hz.2)
  obtain ⟨k, l, y, hk, hl, hy, lz, zk, lev, zl, hx, ⟨yz, yk, yl⟩, one⟩ := sixGoalEndsLate_shape hχ hr four H Rr.D hz (S.third Rr) out
  have kz : k ≠ z := fun h => by rw [h] at zk; exact lt_irrefl _ zk
  have lz' : l ≠ z := fun h => by rw [h] at lz; exact lt_irrefl _ lz
  have kl : k ≠ l := fun h => by rw [h] at zk; linarith
  obtain ⟨w, -, -, -, -, all0⟩ := sixGoalInsideMoves_fourth four hz hk hl kz.symm lz'.symm kl
  have all : ∀ v, v ≠ e ∧ v ≠ f → v = k ∨ v = l ∨ v = y ∨ v = z := fun v hv => by
    have h1 : y = w := by have h1 := all0 y hy; tauto
    have h2 := all0 v hv
    rw [← h1] at h2; tauto
  have blind : ¬ SeesOpaque (c r) z e ∧ ¬ SeesOpaque (c r) z f := by
    rcases one with ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
    · exact ⟨sixGoalInsideMoves_hides b1 kz hk.1, sixGoalInsideMoves_hides b2 yz hy.2⟩
    · exact ⟨sixGoalInsideMoves_hides b2 yz hy.1, sixGoalInsideMoves_hides b1 lz' hl.2⟩
  have Q := Q.resolve_right fun h => (h.1 z hz.1 hz.2).elim blind.1 blind.2
  -- `y` is between `k` and `l`, and lower
  have mid : o * c r l 0 < o * c r y 0 ∧ o * c r y 0 < o * c r k 0 ∧ c r y 1 < c r k 1 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    have low := P.low z hz.1 hz.2
    rw [ee] at low
    rw [es] at hm low
    obtain ⟨z0, z1⟩ := H.strict hz.1 hz.2
    rcases one with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · obtain ⟨g1, g2⟩ := sixGoalEndsLate_beyond hχ hp H four hs (Rr.D z hz.1 hz.2) hz hk hl hy lz zk lev yz yk yl b1 b2 b3 hm low
      exact ⟨g1, by linarith [(sixGoalEndsLate_cols b2 z0).2], g2⟩
    · obtain ⟨g1, g2⟩ := sixGoalEndsLate_beyond (o := -o) hχ hp (Pair.swap H) (by rw [sixGoalInsideMoves_innerSwap]; exact four) hs ((fiveQuiet_disc_swap H.lev.symm).1 (Rr.D z hz.1 hz.2)) hz.symm hl.symm hk.symm hy.symm (by linarith) (by linarith) lev.symm yz yl yk
        b1 b2 b3 hm (by rw [H.lev]; exact low)
      exact ⟨by linarith [(sixGoalEndsLate_cols (o := -o) b2 (by linarith)).2], by linarith, by rw [lev]; exact g2⟩
  obtain ⟨m1, m2, m3⟩ := mid
  have ej : j = l := by
    by_contra h
    have := Rr.last l hl.1 hl.2 (Ne.symm h)
    rcases all j S.ji with g | g | g | g
    · rw [g] at this; linarith
    · exact h g
    all_goals rw [g] at this; linarith
  subst ej
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have Hu := (R u le_rfl ur).H
  have firstR : ∀ v, v ≠ e → v ≠ f → v ≠ k → o * c r v 0 < o * c r k 0 := fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with g | g | g | g
    · exact absurd g v3
    all_goals rw [g]; linarith
  have top := sixGoalEndsShared_back Q hk fun v v1 v2 => by
    by_cases h : v = k
    · rw [h]
    · exact (firstR v v1 v2 h).le
  have third := fun t h1 h2 => S.third (R t h1 h2)
  have kc : ¬ OnCirc (c r e) (c r f) (c r k) := by
    rcases one with ⟨b1, -, -⟩ | ⟨b1, b2, -⟩
    · exact (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq ce) hz.1 b1).2.2
    · have jc := (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq cf) hz.2 b1).2.2
      intro ic
      exact sixGoalEndsShared_turns Q R ur third hk S.ji hy hz yk yl kz.symm lz'.symm yz all top firstR (S.off Hu hk.1 hk.2).2 ic jc lev (by rw [← lev]; exact m3) (by rw [← lev]; exact zl) b1 b2
  -- the landing is over a robot with the bound of a near one
  obtain ⟨t1, t2⟩ := S.bound R Q r ur le_rfl k hk (top r ur le_rfl) kc
  have hx' := sixGoalInside_cols lev ho hx (by linarith)
  rw [sixGoalEndsLate_disc ho lev] at hx
  refine out ?_
  rw [sixGoalEndsLate_disc ho H.lev.symm]
  have t3 := (H.strict hk.1 hk.2).2
  have wd := S.wide
  rw [← Rr.ee, ← Rr.ef] at wd
  have fin := sixGoalEndsShared_keepReal (W := W) (W' := o * c r e 0 - o * c r f 0) (κ := κ) (K := o * c r e 0 - o * c r k 0) (L := o * c r e 0 - o * c r j 0) (X := o * c r e 0 - o * c (r + 1) z 0) (d := c r k 1 - c r e 1) (s := c (r + 1) z 1 - c r k 1)
    S.W0 S.k3 wd (by linarith) (by linarith [hx'.2]) (by linarith [hx'.1]) t1 t2 (hx.trans (le_of_eq (by ring))) (by
      rcases Rr.place with h | ⟨h1, h2⟩
      · left; rw [h, Rr.ee]; exact (S.col j S.ji.1 S.ji.2).2.le
      · right
        rw [sixGoalEndsLate_circ ho H.lev.symm, ← lev] at h1
        exact ⟨h1, h2⟩)
  rwa [show c r k 1 - c r e 1 + (c (r + 1) z 1 - c r k 1) = c (r + 1) z 1 - c r e 1 by ring] at fin

/-- **After such a way out nobody leaves the disc any more, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsShared_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsSharedStart κ W o (c u) e f j) (P : ∀ r, u ≤ r → Pair o (c r) e f) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact S.at (P u le_rfl), Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    obtain ⟨R, Q⟩ := ih
    have Rr := R r h le_rfl
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr Rr.H (P (r + 1) (by omega)) Rr.D S.ji
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, Rr.H, P (r + 1) (by omega), ee, ef⟩, hr.inj (r + 1), four, Rr.D,
      fun z z1 z2 => sixGoalEndsShared_noExit hχ hr four S h R (P (r + 1) (by omega)) Q ee ⟨z1, z2⟩, sixGoalEndsLate_loose Rr.H Rr.D (never r h), fun v v1 v2 v3 v4 => absurd v4 (Rr.irr v v1 v2 v3)⟩
    obtain ⟨N, K⟩ := S.next (P u le_rfl) Rr C
    refine ⟨fun t h1 h2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le h2 with g | g
      · rw [g]; exact N
      · exact R t h1 (by omega)
    · rcases Q with Q | Q
      · refine K.imp (fun K t h1 h2 => ?_) id
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h2) with g | g
        · subst g; exact ⟨s, C, K⟩
        · exact Q t h1 g
      · exact Or.inr (C.dead Q)

end Stay

/-! ## The way out itself -/

section Out

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j k l v w : Fin n} {s : ℕ}

/-- **From the way out to the state after it**: the end `e` rests and `f` moves, all robots were near, and each robot rests, or lands near, or lands in the disc over two level robots.  Then `SixGoalEndsSharedStart` holds, with `κ = 3` or `κ = 4`. -/
theorem sixGoalEndsShared_start (hr : Run (step5 χ) col σ c) (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (four : 4 * (o * c s e 0 - o * c s f 0) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0) (N : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c s v))
    (land : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ o * c s l 0 < o * c s k 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v))
    (hj : j ≠ e ∧ j ≠ f) (last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * c (s + 1) j 0 < o * c (s + 1) v 0) :
    ∃ κ, SixGoalEndsSharedStart κ (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  have key : ∀ κ : ℝ, 3 ≤ κ → (κ + 1) * (o * c s e 0 - o * c s f 0) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0 → (∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear κ o (c s e) (c s f) (c (s + 1) v)) → SixGoalEndsSharedStart κ (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f j := fun κ k3 wide G => by
    refine ⟨W0, k3, wide, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).2.1, hj, last⟩
    obtain ⟨-, g2, -, g4⟩ := G v v1 v2
    have low := K.low v v1 v2
    rw [ee] at low ⊢
    refine lt_of_le_of_ne g4 fun h => ?_
    rw [h, sub_self, mul_zero] at g2
    nlinarith [sq_nonneg (c (s + 1) v 1 - c s e 1)]
  by_cases all : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v)
  · exact ⟨3, key 3 le_rfl (by linarith) all⟩
  push Not at all
  obtain ⟨v, v1, v2, nv⟩ := all
  obtain ⟨k, l, hk, hl, c1, lev, -⟩ := (land v v1 v2).resolve_left nv
  refine ⟨4, key 4 (by norm_num) ?_ fun v v1 v2 => ?_⟩
  · obtain ⟨g, hs, es⟩ := hr.step s
    obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsLate_two (hr.inj s) (Pair.swap H) hk.symm hl.symm (fun h => by rw [h] at c1; exact lt_irrefl _ c1) lev
    have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) (Pair.swap H) hs hv hw vw sv sw (by rw [← es]; rw [ee] at four; linarith)
    rw [← es] at this
    rw [ee]; linarith
  · rcases land v v1 v2 with ⟨g1, g2, g3, g4⟩ | ⟨k, l, hk, hl, c1, lev, D⟩
    · exact ⟨g1.trans (by nlinarith [mul_nonneg W0.le g3]), g2.trans (by nlinarith [mul_nonneg W0.le (sub_nonneg.2 g4)]), g3, g4⟩
    · exact sixGoalEndsLate_overNear H.ho (N k hk.1 hk.2) (N l hl.1 hl.2) lev c1 D

/-- **The outermost column next to an end that moved is single.**  `p`, `q` are the configurations before and after the round: if `b` moved, the rightmost robot between the ends is alone in its column in `q`; if `a` moved, the leftmost one. -/
def SixGoalEndsSharedFree (p q : Config n) (a b : Fin n) : Prop :=
  (q b ≠ p b → ∃ j ∈ fiveQuietInner a b, ∀ v ∈ fiveQuietInner a b, v ≠ j → q v 0 < q j 0) ∧ (q a ≠ p a → ∃ i ∈ fiveQuietInner a b, ∀ v ∈ fiveQuietInner a b, v ≠ i → q i 0 < q v 0)

/-- **What is left of late ways out of one end**: right after it two robots share the outermost column next to the end that moved. -/
def SixGoalEndsSharedLeft (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsLateOneEnd p q a b ∧ ¬ SixGoalEndsSharedFree p q a b

/-- The condition of `SixGoalEndsLate.lean` implies the new one. -/
theorem sixGoalEndsShared_free {p q : Config n} (I : SixGoalEndsLateSingle q a b) : SixGoalEndsSharedFree p q a b := ⟨fun _ => I.2, fun _ => I.1⟩

/-- So the new residual is contained in the old one. -/
theorem sixGoalEndsShared_smaller {p q : Config n} (h : SixGoalEndsSharedLeft p q a b) : SixGoalEndsLateOneEnd p q a b ∧ ¬ SixGoalEndsLateSingle q a b := ⟨h.1, fun I => h.2 (sixGoalEndsShared_free I)⟩

/-- **The state after a late way out of one end**, for both ends. -/
theorem sixGoalEndsShared_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b) :
    ∃ κ W j, SixGoalEndsSharedStart κ W (-1) (c (s + 1)) a b j ∨ SixGoalEndsSharedStart κ W 1 (c (s + 1)) b a j := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hx)
  have W := W ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2) fun h => Or.inl h.1))
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, l, hl, h1.trans h2, h3, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · obtain ⟨j, hj, j1⟩ := I.1 eb
    obtain ⟨κ, S⟩ := sixGoalEndsShared_start (j := j) hr H K ea (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearL (N v (fiveQuiet_inner.2 ⟨v1, v2⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v1, v2⟩)).imp sixGoalEndsLate_nearL
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨k, l, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, by linarith, h2, h3⟩) (fiveQuiet_inner.1 hj) fun v v1 v2 v3 => by linarith [j1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3]
    exact ⟨κ, _, j, Or.inl S⟩
  · obtain ⟨i, hi, i1⟩ := I.2 ea
    have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
    have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
    obtain ⟨κ, S⟩ := sixGoalEndsShared_start (j := i) hr H' K' eb (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearR H.lev.symm (N v (fiveQuiet_inner.2 ⟨v2, v1⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v2, v1⟩)).imp (sixGoalEndsLate_nearR H.lev.symm)
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨l, k, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, by linarith, h2.symm, (fiveQuiet_disc_swap h2).1 h3⟩) (fiveQuiet_inner.1 hi).symm fun v v1 v2 v3 => by
        linarith [i1 v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3]
    exact ⟨κ, _, i, Or.inr S⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **One late way out of one end is enough for `Goal3`, whatever columns are shared next to the end that rests**: all four were near before it, no landing of this round is low, exactly one end moves, the outermost column next to the end that moved is single after it, and the two ends stay a `Pair`. -/
theorem sixGoalEndsShared_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨κ, W, j, S | S⟩ := sixGoalEndsShared_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L M I
  · have R := (sixGoalEndsShared_stay hχ hr four S (fun r h => P r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P (r + 1) (by omega)) R.D S.ji
    exact Mr.elim (fun h => h h1) fun h => h h2
  · have P' : ∀ r, s ≤ r → Pair 1 (c r) b a := fun r h => by have := Pair.swap (P r h); rwa [neg_neg] at this
    have R := (sixGoalEndsShared_stay hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four) S (fun r h => P' r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P' (r + 1) (by omega)) R.D S.ji
    exact Mr.elim (fun h => h h2) fun h => h h1

/-- **What every late way out looks like in a run without `Goal3`** with the same ends and always at least three of the four in the disc: BOTH ends move, or one end moves and two robots share the outermost column next to it right after the round (`SixGoalEndsSharedLeft`). -/
theorem sixGoalEndsShared_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ SixGoalEndsSharedLeft (c s) (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  refine ⟨S, TS, fun s hs M => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, left⟩ := h
  have one : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b := by
    rcases (sixGoalEndsMove_who (P s (by omega))).1 M with g | g
    · exact Or.inr ⟨g, h1 g⟩
    · by_cases g' : c (s + 1) a = c s a
      · exact Or.inl ⟨g', g⟩
      · exact absurd (h1 g') g
  have I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b := by
    by_contra n; exact left ⟨one, n⟩
  obtain ⟨r, r1, r2⟩ := sixGoalEndsShared_goal hχ hr (fun r h => P r (by omega)) (G s hs).1 (low s (by omega)) one I
  exact never r (by omega) r2

/-- **`Goal3`, if only one end moves in each way out and the outermost column next to it is single after EVERY way out** from round `T` on. -/
theorem sixGoalEndsShared_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (one : ∀ s, T ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → c (s + 1) a = c s a ∨ c (s + 1) b = c s b) (single : ∀ s, T ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → SixGoalEndsSharedFree (c s) (c (s + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsShared_both hχ hr P three never
  obtain ⟨s, hs, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  rcases G s hs M with ⟨h1, h2⟩ | h
  · exact (one s (by omega) M).elim h1 h2
  · exact h.2 (single s (by omega) M)

end Six

/-! ## Such a round occurs -/

section Occurs

/-- Six places: the ends `0` at column `0` and `1` at column `E`; the robots `2`, `3` share the leftmost column, `5` is alone in the rightmost one. -/
def sixGoalEndsSharedCfg (E : ℝ) : Config 6 := ![!₂[0, 0], !₂[E, 0], !₂[25, -20], !₂[25, -30], !₂[50, -60], !₂[60, -10]]

theorem sixGoalEndsShared_cfg (E : ℝ) :
    (sixGoalEndsSharedCfg E 0 0 = 0 ∧ sixGoalEndsSharedCfg E 0 1 = 0) ∧ (sixGoalEndsSharedCfg E 1 0 = E ∧ sixGoalEndsSharedCfg E 1 1 = 0) ∧ (sixGoalEndsSharedCfg E 2 0 = 25 ∧ sixGoalEndsSharedCfg E 2 1 = -20) ∧
    (sixGoalEndsSharedCfg E 3 0 = 25 ∧ sixGoalEndsSharedCfg E 3 1 = -30) ∧ (sixGoalEndsSharedCfg E 4 0 = 50 ∧ sixGoalEndsSharedCfg E 4 1 = -60) ∧ (sixGoalEndsSharedCfg E 5 0 = 60 ∧ sixGoalEndsSharedCfg E 5 1 = -10) := by
  simp [sixGoalEndsSharedCfg]

/-- The schedule: `1` alone, then always all. -/
def sixGoalEndsSharedSched : RoundSchedule (Fin 6) := fun t => if t = 0 then {1} else Set.univ

theorem sixGoalEndsShared_ssync : IsSSync sixGoalEndsSharedSched := by
  refine ⟨fun t => ?_, fun i t => ⟨t + 1, by omega, ?_⟩⟩
  · unfold sixGoalEndsSharedSched
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, trivial⟩
  · unfold sixGoalEndsSharedSched
    rw [ite_eq_right (by omega)]; trivial

/-- **The new condition covers rounds that the old one does not**, for every choice: there is a fair run of six robots of one colour whose first round is a way out of one end, all four robots between the ends are near before it, no landing is low, the outermost column next to the end that moved is single, the one next to the end
that rests is SHARED, and `Goal3` holds neither before nor after the round. -/
theorem sixGoalEndsShared_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsSharedFree (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsLateSingle (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsShared_cfg 100
  have inj : Function.Injective (sixGoalEndsSharedCfg 100) := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [q1, l1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) (sixGoalEndsSharedCfg 100) := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsSharedCfg 100 := by rw [hc]; rfl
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
  have lt : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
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
  obtain ⟨P1', b1', far⟩ := sixGoalEndsMove_outTo hχ hr P0' lt (by rw [rest 0 (by decide)])
  have P1 : Pair (-1) (c 1) 0 1 := Pair.swap P1'
  unfold FiveFar.fiveFarWidth at far
  rw [rest 0 (by decide), a0, b0] at far
  have ne : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, Or.inl ⟨rest 0 (by decide), ne⟩, ⟨fun _ => ⟨5, i5, fun v hv h5 => ?_⟩, fun h => absurd (rest 0 (by decide)) h⟩, ?_, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).2)
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j1, rest 5 (by decide), y0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · rw [l0]; norm_num
    · rw [k0]; norm_num
    · exact absurd rfl h5
  · rintro ⟨⟨i, hi, h⟩, -⟩
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hi
    have h2 := h 2 i2
    have h3 := h 3 i3
    rw [rest i j1, rest 2 (by decide), q0] at h2
    rw [rest i j1, rest 3 (by decide), l0] at h3
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact j0 rfl
    · exact j1 rfl
    · have := h3 (by decide); rw [q0] at this; exact lt_irrefl _ this
    · have := h2 (by decide); rw [l0] at this; exact lt_irrefl _ this
    · have := h2 (by decide); rw [k0] at this; norm_num at this
    · have := h2 (by decide); rw [y0] at this; norm_num at this
  · rintro (h | ⟨⟨i, j, h⟩, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 0 (by decide), rest 2 (by decide), a0, a1, q0, q1] at this
      linarith
    · exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
