module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
public import MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves

/-!
# Six robots with the same two ends: a late way out of one end, with single outer columns, is the last one

Hub task #7921 (continues #7898, `Opaque/SixGoalEndsLow.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.**  Item (1) asks: after a LATE way out, before which all four robots between the ends were near, can a robot leave the disc if only one end moves?  **No, for every choice, if the outer columns are single right after the way out**: then nobody leaves the
disc any more, the ends rest, and `Goal3` comes (`_goal`, `_three`).  ONE such way out is enough.  A shared outer column next to the end that RESTS is also SOLVED, for every choice, in `SixGoalEndsShared` (hub task #7938, `sixGoalEndsShared_goal`); what stays OPEN here is a shared outer column next to the end that MOVED, i.e. the residual `SixGoalEndsSharedLeft` there.  Items (2) and (3) of the task are OPEN.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": the square of the depth is at
most three times the distance of the ends times the distance to the column of each end (`SixGoalEndsEpochsNear`).  "Low landing": `SixGoalEndsReturnLow`.  "Single": `SixGoalEndsLateSingle`.  "Blind": sees neither end.  "Loose": strictly inside the disc.
Below `e` is the end that rests, `f` the one that moves, `o` the side of `e`; so each statement holds for both ends.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c`; they are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end** | `sixGoalEndsLate_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); the outer columns are single after it |
| what every late way out looks like without `Goal3`: BOTH ends move, or an outer column is shared | `sixGoalEndsLate_both` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from `sixGoalEndsReturn_settle`, as item (1) asks | `sixGoalEndsLate_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; no way out from `T` on moves both ends; **after each way out from `T` on the outer columns are single** |
| nobody leaves the disc, round after round, and the state of the rounds | `sixGoalEndsLate_stay` | PROVED.  Hypotheses: four robots between the ends; `SixGoalEndsLateStart` in round `u`; `Pair o` and not `Goal3` in all rounds from `u` on |
| one round of it | `sixGoalEndsLate_noExit` | PROVED.  Hypotheses: four robots between the ends; `SixGoalEndsLateStart` in round `u`; `SixGoalEndsLateAt` in the rounds from `u` to `r`; `Pair o` after round `r`; short clean steps up to `r` (`SixGoalEndsLateHist`) or `SixGoalInsideMovesDead`; the end `e` rests in round `r` |
| the last turn: the robot next to `e` came to the circle, level with the unmoved one next to `f` | `sixGoalEndsLate_turns` | PROVED.  Hypotheses: `SixGoalEndsLateHist` and `SixGoalEndsLateAt` up to `r`; `i`, `j`, `y`, `z` are the robots between the ends, different; `i` outermost next to `e` in round `u` and not on the circle then, on it in round `r`; `j` not on it in round `r`; `i`, `j` level, `y`, `z` lower; `j` between `z` and `f`, `y` between `z` and `e`.  Conclusion: `False` |
| the state goes on for a round | `SixGoalEndsLateAt.next` | PROVED.  Hypotheses: `SixGoalEndsLateAt`, `SixGoalEndsLateStart`, `SixGoalInsideMovesClean` |
| from the way out to `SixGoalEndsLateStart` | `sixGoalEndsLate_start`, `sixGoalEndsLate_begin` | PROVED.  `_start`: `Pair o` before and after round `s`; `e` rests; the distance of the ends grows fourfold; all near before; each robot is near after it or in the disc over two level robots; `i`, `j` alone outermost after it.  `_begin`: four robots between the ends and the hypotheses of `_goal`, the `Pair` only before and after round `s` |
| an end that goes out and sees two robots between the ends: fivefold distance | `sixGoalEndsLate_rule`, `sixGoalEndsLate_five` | PROVED.  Distinct robots, `Pair o`, two different robots between the ends in sight of the end, the end goes out (`_five`: signs; `_rule`: in the frame of the end, at least one colour) |
| two level robots between the ends: each end sees two | `sixGoalEndsLate_two` | PROVED.  Distinct robots, `Pair o`, two different level robots between the ends |
| with all robots in the third next to `e` only a blind robot leaves the disc | `sixGoalEndsLate_shape`, `sixGoalEndsLate_noSink` | PROVED.  `_shape`: `Pair o`, four robots between the ends, all in the disc and in this third, `z` is outside after the round.  `_noSink`: `Pair (-1)`, all in the disc, all in one of the two outer thirds, the landing is outside |
| who is outermost for a blind robot that moves | `sixGoalEndsLate_beyond` | PROVED.  Distinct robots, `Pair o`, four between the ends, signs; `z` in the disc, between the columns of the level robots `k`, `l`; `k` hides `e`, `y` hides `f`, `l` does not; `z` moves and ends below the ends |
| the outermost robot rests or goes to the circle | `sixGoalEndsLate_edge`, `_edgeE` | PROVED.  `SixGoalInsideMovesClean`; alone outermost next to `f`, `e` |
| the second place of a line and a circle is outside the disc | `sixGoalEndsLate_chord`, `_chordReal` | PROVED.  The places as in the statement |
| the disc and the circle in signed coordinates | `sixGoalEndsLate_disc`, `sixGoalEndsLate_circ` | PROVED.  Hypotheses: `o = 1 ∨ o = -1`, the two places level |
| the column order along a hiding line | `sixGoalEndsLate_cols` | PROVED.  Hypotheses: `StageInside.Between p x y z`, `o * p z 0 < o * p x 0` |
| real-number bounds behind `_chord`, `_shape` and `_start` | `sixGoalEndsLate_chordReal`, `sixGoalEndsLate_flankReal`, `sixGoalEndsLate_keepReal` | PROVED, for real numbers, hypotheses as in the statements |
| the shapes after the way out | `SixGoalEndsLateStart`, `SixGoalEndsLateAt`, `SixGoalEndsLateHist`, `SixGoalEndsLateNear`, `SixGoalEndsLateSingle`, `SixGoalEndsLateOneEnd` | DEFINED |
| a robot that sees no end leaves the disc: who hides which end | `SixGoalEndsLateOne` | DEFINED |
| the last change of a sequence before round `r` | `sixGoalEndsLate_last` | PROVED.  Hypotheses: `q + d = r`, `g q ≠ g r` |
| `SixGoalEndsLateStart` gives all in the disc, none on the circle; `SixGoalEndsLateStart.at` gives the first `SixGoalEndsLateAt`; `SixGoalEndsLateAt.third` gives the third next to `e` | `SixGoalEndsLateStart.off`, `SixGoalEndsLateStart.at`, `SixGoalEndsLateAt.third` | PROVED.  Hypotheses: `.off`: `SixGoalEndsLateStart`, `Pair`, `v ≠ e`, `v ≠ f`; `.at`: `SixGoalEndsLateStart`, `Pair`; `.third`: `SixGoalEndsLateAt`, and `SixGoalEndsLateStart` for the first state |
| `i` stays outermost next to `e`; on the circle it rests; it is at its first place or on the circle; `j` next to `f` off the circle at the end was off it before, at its first place | `SixGoalEndsLateHist.first`, `.rests`, `.place`, `.still` | PROVED.  Hypotheses: `SixGoalEndsLateHist`, `i` (resp. `j`) between the ends and outermost next to `e` (resp. `f`) in round `u`; `.still` also `SixGoalEndsLateAt` up to `r` and `j` not on the circle in round `r` |
| a blind move has a hiding robot; a step from inside goes to the middle or beyond the third next to `e` | `sixGoalEndsLate_blind`, `sixGoalEndsLate_inward` | PROVED.  Hypotheses: `SixGoalInsideMovesClean`, the robot between the ends, blind (resp. seeing both ends, not on the circle, moving) |
| the ends rest when all are in the disc; without `Goal3` some robot is strictly inside | `sixGoalEndsLate_endsRest`, `sixGoalEndsLate_loose` | PROVED.  Hypotheses: `Pair o` (and `Pair o` after the round for `_endsRest`), all robots between the ends in the disc; `_loose` also `¬ Goal3` |
| a landing over two level near robots is near with factor 4; `SixGoalEndsEpochsNear` becomes `SixGoalEndsLateNear` with factor 3 | `sixGoalEndsLate_overNear`, `sixGoalEndsLate_nearL`, `sixGoalEndsLate_nearR` | PROVED.  Hypotheses: `o = 1 ∨ o = -1`, the near hypotheses as in the statements |

## The proof

Right after the way out all columns are within the old distance `W` from `e`, and the ends are at least `4 W` apart.  The outermost robot `j` next to `f` has no reason to sink; so it stays, or goes to the circle by less than a third of its way to `e`, and rests there.
So all robots stay in the third next to `e`.  There a sink goes to the middle and stays in the disc.  A blind robot `z` could leave it only over two level robots, one of which hides an end from it; by the order of the columns these are `i` and `j`.  If `i` has not moved, it is near for the
OLD ends and the landing is inside.  If `i` is on the circle, `j` has not moved, and the last round in which `z` or the fourth robot `y` moved gives a contradiction: a robot that sees an end does not land on a line through two robots in sight, nor on the level of a robot in sight; and a blind robot
would be on the circle over `i`, `j` and on the line from `f` over `j`, but this place is outside the disc.  The order of the columns is kept by short steps; a long blind step leads to `SixGoalInsideMovesDead`, in which there is no blind robot any more (`SixGoalInsideMoves.lean`).
A robot that lands blind in the round of the way out is near only with the factor 4; but then the moving end sees two robots, and the ends are at least `5 W` apart.

## What is not covered

* **Item (1) with a shared outer column next to the end that moved**: two or more robots in the outermost column next to the moving end right after the way out.  This is the residual `SixGoalEndsSharedLeft` of `SixGoalEndsShared` (#7938); the shared-column case next to the end that rests is solved there by `sixGoalEndsShared_goal` (and `sixGoalEndsShared_both` / `sixGoalEndsShared_three`).  Neither excluded nor shown to happen for the moving side.
* **Item (2)**, four and three for ever over the same ends, is OPEN: by `sixGoalEndsLate_both` in such a run every late way out moves both ends or leaves a shared outer column.  Late ways out in which BOTH ends move are not treated, also not with single outer columns.  No run of this kind is given.
* **Item (3)**, low landings for ever, is OPEN.  Nothing new is proved about it, neither an exclusion nor a run.  `sixGoalEndsLate_goal` asks that the round of the way out has no low landing.
* That late ways out leave single outer columns.  It is a hypothesis of `_goal` and `_three`.
* Runs in which less than three of the four are in the disc again and again (for `_both` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_both`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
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

noncomputable section

open Classical

/-! ## Real numbers -/

section Real

/-- `(k, d)` is on the circle over `0` and `W`, `l` is on its level, and `s` times the way from the end `W` to `l` beyond `l` there is a place of the circle over `k`, `l`: it is not in the disc over `0`, `W`. -/
theorem sixGoalEndsLate_chordReal {k L W d s : ℝ} (k0 : 0 < k) (kL : k < L) (_LW : L < W) (s0 : 0 < s) (hk : d ^ 2 = k * (W - k)) (hZ : (L - s * (W - L) - k) * (-(s * (W - L))) + (s * d) ^ 2 = 0)
    (hD : ((1 + s) * d) ^ 2 ≤ (L - s * (W - L)) * ((1 + s) * (W - L))) : False := by
  have h1 : s * d ^ 2 = (W - L) * (L - k - s * (W - L)) := by
    have : s * (s * d ^ 2 - (W - L) * (L - k - s * (W - L))) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have h2 : (1 + s) * d ^ 2 ≤ (W - L) * (L - s * (W - L)) := by
    have : 0 ≤ (1 + s) * ((W - L) * (L - s * (W - L)) - (1 + s) * d ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this (by linarith : 0 < 1 + s)]
  have h3 : d ^ 2 ≤ (W - L) * k := by nlinarith
  nlinarith

/-- A sink between two robots of one level, away from the end `0` and in the third of the disc next to it. -/
theorem sixGoalEndsLate_flankReal {W Z V d h X : ℝ} (V0 : 0 ≤ V) (ZW : 3 * Z ≤ W) (hd : d ^ 2 ≤ V * (W - V)) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (hh : 3 * (h - d) < Z - V) (VZ : V < Z) (ZX : Z ≤ X) (XZ : 3 * (X - Z) < Z) : h ^ 2 ≤ X * (W - X) := by
  have m : Z * (W - Z) ≤ X * (W - X) := by nlinarith
  refine le_trans ?_ m
  rcases le_total h d with g | g
  · nlinarith
  have dW : 2 * d ≤ W := by
    by_contra no
    push Not at no
    nlinarith [sq_nonneg (W - 2 * V)]
  obtain ⟨t, rfl⟩ : ∃ t, h = d + t := ⟨h - d, by ring⟩
  have t0 : 0 ≤ t := by linarith
  have h1 : 2 * d * t ≤ W * t := mul_le_mul_of_nonneg_right dW t0
  have h2 : 3 * t * (W - Z - V) ≤ (Z - V) * (W - Z - V) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : 3 * t * (W / 3 + 3 * t) ≤ 3 * t * (W - Z - V) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg t]

/-- The bound for a landing over a near robot at `K` and a robot at `L` on its level: `L` is not too near to the other end, or it is on the new circle. -/
theorem sixGoalEndsLate_keepReal {W W' κ K L X d s : ℝ} (W0 : 0 < W) (k3 : 3 ≤ κ) (hW : (κ + 1) * W ≤ W') (K0 : 0 ≤ K) (KX : K ≤ X) (XL : X ≤ L) (h1 : d ^ 2 ≤ κ * W * K) (h2 : d ^ 2 ≤ κ * W * (W - K)) (hs : s ^ 2 ≤ (X - K) * (L - X))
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

end Real

/-! ## The way out -/

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {o : ℝ} {e f v w k l : Fin n}

/-- **An end that goes out and sees two robots between the ends goes further**: the distance of the ends grows at least fivefold.  In the frame of the end. -/
theorem sixGoalEndsLate_rule (hm : 0 < m) (H : Pair o q e f) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vw : v ≠ w) (sv : SeesOpaque q e v) (sw : SeesOpaque q e w) (out : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    5 * (o * q e 0 - o * q f 0) ≤ o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hvS : q v ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨v, hv.1, sv, rfl⟩
  have hwS : q w ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨w, hw.1, sw, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_cases h : j = f
    · rw [h, H.lev]
    · exact (H.low j hj h).le
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧ ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  have big : |q e 0 - q f 0| * 4 ≤ ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    have h1 := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
    have h2 := Finset.mem_insert_of_mem (b := q e) hfS
    have h3 : 4 ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
      have sub : ({e, f, v, w} : Finset (Fin n)).image q ⊆ insert (q e) ((globalView col q e).image Prod.fst) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hy
        obtain ⟨j, rfl | rfl | rfl | rfl, rfl⟩ := hy
        · exact h1
        · exact h2
        · exact Finset.mem_insert_of_mem hvS
        · exact Finset.mem_insert_of_mem hwS
      have := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ hq] at this
      have c4 : ({e, f, v, w} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [H.ne.symm, hv.1.symm, hw.1.symm]), Finset.card_insert_of_notMem (by simp [hv.2.symm, hw.2.symm]), Finset.card_pair vw]
      omega
    have h3' : (4 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by exact_mod_cast h3
    have l1 := Distinct.lowOf_le h1 fun y : P => y 0
    have l2 := Distinct.le_highOf h1 fun y : P => y 0
    have l3 := Distinct.lowOf_le h2 fun y : P => y 0
    have l4 := Distinct.le_highOf h2 fun y : P => y 0
    have l5 := Distinct.lowOf_le h1 fun y : P => y 1
    have l6 := Distinct.le_highOf h1 fun y : P => y 1
    have h4 : |q e 0 - q f 0| ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      unfold span; simp only at l1 l2 l3 l4 l5 l6; rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (q e 0 - q f 0)]
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hlt := H.lt
  revert out
  unfold endRule5
  rw [ite_eq_left hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr]
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      have h6 := Distinct.lowOf_le hz fun y : P => y 0
      have h7 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 - 4 * (q f 0 - q e 0) := by
        show lowOf _ _ - _ * _ ≤ _
        rw [abs_sub_comm, abs_of_pos (by linarith)] at big
        simp only at h6; linarith
      exact fun _ => by linarith
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr]
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      have h6 := Distinct.le_highOf hz fun y : P => y 0
      have h7 : q e 0 + 4 * (q e 0 - q f 0) ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
        show _ ≤ highOf _ _ + _ * _
        rw [abs_of_pos (by linarith)] at big
        simp only at h6; linarith
      exact fun _ => by linarith
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)

/-- The same for a round: an end that goes out and sees two of the robots between the ends. -/
theorem sixGoalEndsLate_five {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vw : v ≠ w) (sv : SeesOpaque p e v) (sw : SeesOpaque p e w)
    (out : o * p e 0 < o * step5 χ n m col τ s p e 0) : 5 * (o * p e 0 - o * p f 0) ≤ o * step5 χ n m col τ s p e 0 - o * p f 0 := by
  have hσ : e ∈ τ := by
    by_contra h
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h] at out
    exact lt_irrefl _ out
  have hq := fl_inj (hs e) hp
  have G := H.flip (hs e)
  have hT : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧ ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := G.he
    have hl := G.lt
    rcases G.ho with h1 | h1
    · rw [h1] at h hl
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have := ((term_iff hq).1.1 h').le f
      linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have e1 : step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  have h2 := sixGoalEndsLate_rule (col := col) (col e).pos G hq hT hv hw vw ((sees_flip (hs e) p e v).2 sv) ((sees_flip (hs e) p e w).2 sw)
  rw [e1, e3] at out ⊢
  simp only [flip_zero', e2] at h2
  exact h2 out

/-- Two level robots between the ends: an end sees at least two of the robots between the ends. -/
theorem sixGoalEndsLate_two (hp : Function.Injective p) (H : Pair o p e f) (hk : k ≠ e ∧ k ≠ f) (hl : l ≠ e ∧ l ≠ f) (kl : k ≠ l) (lev : p k 1 = p l 1) : ∃ v w, (v ≠ e ∧ v ≠ f) ∧ (w ≠ e ∧ w ≠ f) ∧ v ≠ w ∧ SeesOpaque p e v ∧ SeesOpaque p e w := by
  have key : ∀ {k}, k ≠ e ∧ k ≠ f → ∃ v, (v ≠ e ∧ v ≠ f) ∧ SeesOpaque p e v ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p v 0 = p e 0 + t * (p k 0 - p e 0) ∧ p v 1 = p e 1 + t * (p k 1 - p e 1) := fun {k} hk => by
    by_cases h : SeesOpaque p e k
    · exact ⟨k, hk, h, 1, one_pos, le_rfl, by ring, by ring⟩
    obtain ⟨v, v1, v2, ⟨t, t0, t1, e0, e1⟩, sv⟩ := StageInside.nearest hp h
    have := H.low k hk.1 hk.2
    refine ⟨v, ⟨v1, fun h => ?_⟩, sv, t, t0, t1.le, e0, e1⟩
    rw [h, H.lev] at e1
    nlinarith
  obtain ⟨v, hv, sv, t, t0, t1, v0, v1⟩ := key hk
  obtain ⟨w, hw, sw, t', t0', t1', w0, w1⟩ := key hl
  refine ⟨v, w, hv, hw, fun h => kl ?_, sv, sw⟩
  have := H.low k hk.1 hk.2
  rw [h, w1, lev] at v1
  have e : t = t' := by
    have : (t - t') * (p l 1 - p e 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [h, w0, e] at v0
  refine hp (P_ext ?_ lev)
  have : t' * (p k 0 - p l 0) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

end Far

/-! ## Places seen from the end that stays -/

section Side

variable {n m : ℕ} {p : Config n} {o : ℝ} {a b e f i j k l x y z : Fin n} {A B X : P}

theorem sixGoalEndsLate_disc (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) : InDisc A B X ↔ (X 1 - A 1) ^ 2 ≤ (o * A 0 - o * X 0) * ((o * A 0 - o * B 0) - (o * A 0 - o * X 0)) := by
  rw [sixGoalInside_discIff lev]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem sixGoalEndsLate_circ (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) : OnCirc A B X ↔ (X 1 - A 1) ^ 2 = (o * A 0 - o * X 0) * ((o * A 0 - o * B 0) - (o * A 0 - o * X 0)) := by
  rw [sixGoalInside_circIff lev]
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- The shape in which a robot `z` that sees no end leaves the disc, for both sides: `k` is the level robot on the side of `e`, `l` the one on the side of `f`; one of them hides its end, `y` hides the other end, and the other one does not hide it. -/
def SixGoalEndsLateOne (o : ℝ) (p : Config n) (e f z k l y : Fin n) (x : P) : Prop :=
  o * p l 0 < o * p z 0 ∧ o * p z 0 < o * p k 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧ InDisc (p k) (p l) x ∧ (y ≠ z ∧ y ≠ k ∧ y ≠ l) ∧
    ((StageInside.Between p z k e ∧ StageInside.Between p z y f ∧ ¬ StageInside.Between p z l f) ∨ (StageInside.Between p z l f ∧ StageInside.Between p z y e ∧ ¬ StageInside.Between p z k e))

/-- **No sink leaves the disc while all robots are in the third next to one end.** -/
theorem sixGoalEndsLate_noSink {x : P} (H : Pair (-1) p a b) (all : ∀ v ∈ fiveQuietInner a b, InDisc (p a) (p b) (p v)) (hz : z ∈ fiveQuietInner a b)
    (third : (∀ v ∈ fiveQuietInner a b, 3 * (p v 0 - p a 0) ≤ p b 0 - p a 0) ∨ ∀ v ∈ fiveQuietInner a b, 3 * (p b 0 - p v 0) ≤ p b 0 - p a 0) (out : ¬ InDisc (p a) (p b) x) : ¬ (SixGoalEndsLowMid p a b z x ∨ SixGoalEndsLowSeen p a b z x) := by
  have hab := fiveQuiet_lt H
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  rintro (Q | Q)
  · obtain ⟨k, hk, l, hl, -, -, -, -, -, q1, q2, q3⟩ := Q
    have k0 := (fiveQuiet_strict H hk).1
    have l0 := (fiveQuiet_strict H hl).2
    have := le_abs_self (p a 0 + p b 0 - 2 * p z 0)
    have := neg_le_abs (p a 0 + p b 0 - 2 * p z 0)
    rcases third with t | t <;> have := t z hz <;> linarith
  · have wa := Q.wa
    have wb := Q.wb
    have low := Q.low
    have zl := fiveQuiet_low H hz
    have a1 := le_abs_self (x 0 - p z 0)
    have a2 := neg_le_abs (x 0 - p z 0)
    refine out ?_
    rcases Q.why with ⟨v, hv, v0, v1, v2⟩ | ⟨v, hv, w, hw, v1, w1, vz, zw, d1, d2, -, -⟩
    · refine sixGoalEndsLow_toMiddle hab (all v hv) v2.le low.le ?_
      rw [v0]
      rcases third with t | t
      · have := t z hz
        have x0 : p z 0 ≤ x 0 := Q.right.elim id fun h => by linarith
        exact mul_nonneg (by linarith) (by linarith)
      · have := t z hz
        have x0 : x 0 ≤ p z 0 := Q.left.elim id fun h => by linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have Dv := (inDisc_iff hab).1 (all v hv)
      have Dw := (inDisc_iff hab).1 (all w hw)
      have v0 := (fiveQuiet_strict H hv).1
      have w0 := (fiveQuiet_strict H hw).2
      rw [inDisc_iff hab]
      rcases third with t | t
      · have := t z hz
        have x0 : p z 0 ≤ x 0 := Q.right.elim id fun h => by linarith
        have h := sixGoalEndsLate_flankReal (W := p b 0 - p a 0) (Z := p z 0 - p a 0) (V := p v 0 - p a 0) (d := p a 1 - p v 1) (h := p a 1 - x 1) (X := x 0 - p a 0) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith
      · have := t z hz
        have x0 : x 0 ≤ p z 0 := Q.left.elim id fun h => by linarith
        have h := sixGoalEndsLate_flankReal (W := p b 0 - p a 0) (Z := p b 0 - p z 0) (V := p b 0 - p w 0) (d := p a 1 - p w 1) (h := p a 1 - x 1) (X := p b 0 - x 0) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith

variable {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

/-- **How a robot leaves the disc while all robots are in the third next to the end `e`**: only blind, with one level robot hiding its end and one that does not. -/
theorem sixGoalEndsLate_shape (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (H : Pair o (c r) e f) (all : ∀ v, v ≠ e → v ≠ f → InDisc (c r e) (c r f) (c r v)) (hz : z ≠ e ∧ z ≠ f)
    (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * c r e 0 - o * c r v 0) ≤ o * c r e 0 - o * c r f 0) (out : ¬ InDisc (c r e) (c r f) (c (r + 1) z)) :
    ∃ k l y, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ (y ≠ e ∧ y ≠ f) ∧ SixGoalEndsLateOne o (c r) e f z k l y (c (r + 1) z) := by
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ all z hz.1 hz.2)
  rcases H.ho with rfl | rfl
  · have K : Pair (-1) (c r) f e := Pair.swap H
    have ds := fun y => fiveQuiet_disc_swap (y := y) H.lev.symm
    have hz' : z ∈ fiveQuietInner f e := fiveQuiet_inner.2 hz.symm
    have all' : ∀ v ∈ fiveQuietInner f e, InDisc (c r f) (c r e) (c r v) := fun v hv => (ds _).1 (all v (fiveQuiet_inner.1 hv).2 (fiveQuiet_inner.1 hv).1)
    have out' : ¬ InDisc (c r f) (c r e) (c (r + 1) z) := fun h => out ((ds _).2 h)
    rcases sixGoalEndsLow_shape hχ hr (by rw [sixGoalInsideMoves_innerSwap, four]) K all' hz' hm out' with ⟨k, hk, l, hl, q1, q2, q3, q4, q5, y, hy, y1, y2, y3, q⟩ | Q
    · refine ⟨l, k, y, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, (fiveQuiet_inner.1 hy).symm, by linarith, by linarith, q3.symm, by rw [← q3]; exact q4, (fiveQuiet_disc_swap q3).1 q5, ⟨y1, y3, y2⟩, q.symm⟩
    · refine absurd Q (sixGoalEndsLate_noSink K all' hz' (Or.inr fun v hv => ?_) out')
      have := third v (fiveQuiet_inner.1 hv).2 (fiveQuiet_inner.1 hv).1
      linarith
  · have hz' : z ∈ fiveQuietInner e f := fiveQuiet_inner.2 hz
    have all' : ∀ v ∈ fiveQuietInner e f, InDisc (c r e) (c r f) (c r v) := fun v hv => all v (fiveQuiet_inner.1 hv).1 (fiveQuiet_inner.1 hv).2
    rcases sixGoalEndsLow_shape hχ hr four.le H all' hz' hm out with ⟨k, hk, l, hl, q1, q2, q3, q4, q5, y, hy, y1, y2, y3, q⟩ | Q
    · exact ⟨k, l, y, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, fiveQuiet_inner.1 hy, by linarith, by linarith, q3, q4, q5, ⟨y1, y2, y3⟩, q⟩
    · refine absurd Q (sixGoalEndsLate_noSink H all' hz' (Or.inl fun v hv => ?_) out)
      have := third v (fiveQuiet_inner.1 hv).1 (fiveQuiet_inner.1 hv).2
      linarith

/-- Order of columns of a robot between two others. -/
theorem sixGoalEndsLate_cols (B : StageInside.Between p x y z) (h : o * p z 0 < o * p x 0) : o * p z 0 < o * p y 0 ∧ o * p y 0 < o * p x 0 := by
  have := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  constructor <;> linarith [this.1, this.2]

/-- **The blind robot sees who is outermost.**  `k` hides `e` from `z`, `y` hides `f` and the level robot `l` does not: then `y` is not beyond `l`, and lower. -/
theorem sixGoalEndsLate_beyond {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (four : (fiveQuietInner e f).card = 4) (hs : ∀ i, s i = 1 ∨ s i = -1) (D : InDisc (p e) (p f) (p z)) (hz : z ≠ e ∧ z ≠ f)
    (hk : k ≠ e ∧ k ≠ f) (hl : l ≠ e ∧ l ≠ f) (hy : y ≠ e ∧ y ≠ f) (lz : o * p l 0 < o * p z 0) (zk : o * p z 0 < o * p k 0) (lev : p k 1 = p l 1) (yz : y ≠ z) (yk : y ≠ k) (yl : y ≠ l) (B1 : StageInside.Between p z k e)
    (B2 : StageInside.Between p z y f) (B3 : ¬ StageInside.Between p z l f) (hm : step5 χ n m col τ s p z ≠ p z) (low : step5 χ n m col τ s p z 1 < p e 1) : o * p l 0 < o * p y 0 ∧ p y 1 < p k 1 := by
  have kz : k ≠ z := fun h => by rw [h] at zk; exact lt_irrefl _ zk
  have lz' : l ≠ z := fun h => by rw [h] at lz; exact lt_irrefl _ lz
  have kl : k ≠ l := fun h => by rw [h] at zk; linarith
  obtain ⟨w, -, -, -, -, all⟩ := sixGoalInsideMoves_fourth four hz hk hl kz.symm lz'.symm kl
  have all' : ∀ v, (v ≠ e ∧ v ≠ f) → v = z ∨ v = k ∨ v = l ∨ v = y := fun v hv => by
    have h1 : y = w := by have h1 := all y hy; tauto
    rw [h1]; exact all v hv
  obtain ⟨k', r', h, h', S⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) hχ hp H four.le hs D hz.1 hz.2 (sixGoalInsideMoves_hides B1 kz hk.1) (sixGoalInsideMoves_hides B2 yz hy.2) hm low
  have yf := (sixGoalEndsLate_cols B2 (H.strict hz.1 hz.2).1).2
  have ek : k' = k := by
    have := S.T.ck
    rcases all' k' S.ki with e | e | e | e
    · exact absurd e S.T.nk
    · exact e
    · rw [e] at this; linarith
    · rw [e] at this; linarith
  subst ek
  have T := S.T
  rcases all' r' S.ri with e | e | e | e
  · exact absurd e T.nr
  · have := T.cr; rw [e] at this; linarith
  · subst e
    rcases all' h' T.nh'.2 with e | e | e | e
    · exact absurd e T.nh'.1
    · have := T.ch'; rw [e] at this; linarith
    · exact absurd (e ▸ T.B') B3
    · subst e
      have g1 := S.low _ yz T.sh' yk yl
      rcases T.outr _ yz T.sh' with g | ⟨-, g⟩
      · exact ⟨g, g1⟩
      · linarith
  · subst e
    exfalso
    by_cases sl : SeesOpaque p z l
    · have := S.low _ lz' sl kl.symm yl.symm
      linarith
    · obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest hp sl
      obtain ⟨c1, c2⟩ := sixGoalEndsLate_cols B lz
      have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at c2; linarith [(H.strict hz.1 hz.2).2], fun h => by rw [h] at c1; linarith [(H.strict hl.1 hl.2).1]⟩
      rcases all' v vi with e | e | e | e
      · exact v1 e
      · rw [e] at c2; linarith
      · exact v2 e
      · subst e
        obtain ⟨t, t0, t1, -, e1⟩ := B
        have := T.lev
        have := S.up
        have : (1 - t) * (p v 1 - p z 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h | h <;> linarith

end Side

/-! ## The rounds after the way out -/

section Rounds

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o κ W : ℝ} {e f i j k l v x y z : Fin n} {A B K L Z : P} {u r : ℕ}

/-- The last change before round `r`. -/
theorem sixGoalEndsLate_last {α : Type*} (g : ℕ → α) : ∀ d q r : ℕ, q + d = r → g q ≠ g r → ∃ p, q ≤ p ∧ p < r ∧ g p ≠ g (p + 1) ∧ g (p + 1) = g r := fun d => by
  induction d with
  | zero => intro q r h ne; exact absurd (by rw [show q = r by omega]) ne
  | succ d ih =>
    intro q r h ne
    by_cases e : g (q + 1) = g r
    · exact ⟨q, le_rfl, by omega, by rwa [e], e⟩
    · obtain ⟨p, h1, h2, h3⟩ := ih (q + 1) r (by omega) e
      exact ⟨p, by omega, h2, h3⟩

/-- **The second place of the line from the end `B` over `L` on the circle over the level places `K`, `L`, with `K` on the circle over the ends, is outside the disc.** -/
theorem sixGoalEndsLate_chord (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) (hK : OnCirc A B K) (KL : K 1 = L 1) (c0 : o * K 0 < o * A 0) (c1 : o * L 0 < o * K 0) (c2 : o * B 0 < o * L 0) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (e0 : L 0 = Z 0 + t * (B 0 - Z 0)) (e1 : L 1 = Z 1 + t * (B 1 - Z 1)) (hC : OnCirc K L Z) (hD : InDisc A B Z) : False := by
  rw [sixGoalEndsLate_circ ho lev] at hK
  rw [sixGoalEndsLate_circ ho KL] at hC
  rw [sixGoalEndsLate_disc ho lev] at hD
  obtain ⟨g, hg, g0⟩ : ∃ g, g * (1 - t) = t ∧ 0 < g := ⟨t / (1 - t), div_mul_cancel₀ _ (by linarith), div_pos t0 (by linarith)⟩
  have h1t : (1 - t) ≠ 0 := by linarith
  have z0 : Z 0 = L 0 + g * (L 0 - B 0) := by
    apply mul_left_cancel₀ h1t
    calc (1 - t) * Z 0 = L 0 - t * B 0 := by rw [e0]; ring
      _ = (1 - t) * L 0 + t * (L 0 - B 0) := by ring
      _ = (1 - t) * L 0 + g * (1 - t) * (L 0 - B 0) := by rw [hg]
      _ = _ := by ring
  have z1 : Z 1 = L 1 + g * (L 1 - B 1) := by
    apply mul_left_cancel₀ h1t
    calc (1 - t) * Z 1 = L 1 - t * B 1 := by rw [e1]; ring
      _ = (1 - t) * L 1 + t * (L 1 - B 1) := by ring
      _ = (1 - t) * L 1 + g * (1 - t) * (L 1 - B 1) := by rw [hg]
      _ = _ := by ring
  rw [z0, z1] at hC hD
  rw [← KL, ← lev] at hC hD
  refine sixGoalEndsLate_chordReal (k := o * A 0 - o * K 0) (L := o * A 0 - o * L 0) (W := o * A 0 - o * B 0) (d := K 1 - A 1) (s := g) (by linarith) (by linarith) (by linarith) g0 (by linarith) ?_ ?_
  · linear_combination hC
  · have a1 : ((1 + g) * (K 1 - A 1)) ^ 2 = (K 1 + g * (K 1 - A 1) - A 1) ^ 2 := by ring
    rw [a1]
    refine hD.trans (le_of_eq ?_)
    ring

/-- A move of a robot that sees no end. -/
theorem sixGoalEndsLate_blind (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hx : x ≠ e ∧ x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : q x ≠ p x) : ∃ k r h h', SixGoalInsideMovesBlind o p e f x k r h h' (q x) := by
  have low := C.R.new.low x hx.1 hx.2
  rw [C.R.ee] at low
  rw [C.R.es] at hm low ⊢
  exact sixGoalInsideMoves_blind C.R.ch C.R.inj C.R.old C.four.le C.R.sg (C.D x hx.1 hx.2) hx.1 hx.2 na nb hm low

/-- **The outermost robot next to the end `f`** sees this end; it rests, or it goes to the circle by a short step. -/
theorem sixGoalEndsLate_edge (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p j 0 < o * p v 0) :
    SeesOpaque p j f ∧ (q j = p j ∨ (¬ OnCirc (p e) (p f) (p j) ∧ OnCirc (p e) (p f) (q j) ∧ SeesOpaque p j e ∧ ∀ r, p r 0 ≠ p j 0 → |q j 0 - p j 0| < |p r 0 - p j 0| / 3)) := by
  have H := C.R.old
  obtain ⟨j0, j1⟩ := H.strict hj.1 hj.2
  have sf : SeesOpaque p j f := by
    by_contra h
    obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj h
    obtain ⟨c1, c2⟩ := sixGoalEndsLate_cols B j0
    have := last l (fun h => by rw [h] at c2; linarith) l2 l1
    linarith
  refine ⟨sf, or_iff_not_imp_left.2 fun hm => ?_⟩
  obtain ⟨⟨-, -, h1⟩, h2, -, M, -, h3⟩ := C.sighted hj (Or.inr sf) hm
  refine ⟨h1, (h3.resolve_right ?_).1, h2, M.short⟩
  have jl := H.low j hj.1 hj.2
  rintro (⟨k, k1, -, k3, k4⟩ | ⟨k, l, -, -, k3, k4, k5, k6⟩)
  · obtain ⟨a1, a2⟩ := C.innerLow (k4.trans jl)
    have := last k a1 a2 k1
    rw [k3] at this; exact lt_irrefl _ this
  · obtain ⟨a1, a2⟩ := C.innerLow (v := k) (by rw [k3]; exact jl)
    obtain ⟨b1, b2⟩ := C.innerLow (v := l) (by rw [k4]; exact jl)
    have h1 := last k a1 a2 fun h => by rw [h] at k5; exact lt_irrefl _ k5
    have h2 := last l b1 b2 fun h => by rw [h] at k6; exact lt_irrefl _ k6
    rcases H.ho with ho | ho <;> rw [ho] at h1 h2 <;> linarith

/-- The same next to the end `e`. -/
theorem sixGoalEndsLate_edgeE (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hi : i ≠ e ∧ i ≠ f) (first : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * p v 0 < o * p i 0) :
    SeesOpaque p i e ∧ (q i = p i ∨ (¬ OnCirc (p e) (p f) (p i) ∧ OnCirc (p e) (p f) (q i) ∧ SeesOpaque p i f ∧ ∀ r, p r 0 ≠ p i 0 → |q i 0 - p i 0| < |p r 0 - p i 0| / 3)) := by
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) C.R.old.lev.symm
  obtain ⟨h1, h2⟩ := sixGoalEndsLate_edge C.swap hi.symm fun v v1 v2 v3 => by linarith [first v v2 v1 v3]
  exact ⟨h1, h2.imp id fun ⟨a1, a2, a3⟩ => ⟨fun h => a1 ((cs _).1 h), (cs _).2 a2, a3⟩⟩

/-- A step from inside goes to the middle, or ends beyond the third next to `e`. -/
theorem sixGoalEndsLate_inward (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (sa : SeesOpaque p j e) (sb : SeesOpaque p j f) (hC : ¬ OnCirc (p e) (p f) (p j)) (hm : q j ≠ p j) :
    o * q j 0 ≤ o * p j 0 ∨ o * p e 0 - o * p f 0 ≤ 3 * (o * p e 0 - o * q j 0) := by
  have H := C.R.old
  have es := C.R.es
  rw [es] at hm ⊢
  rcases H.ho with rfl | rfl
  · have cs := fun y => fiveEndlessRun_circ_swap (Y := y) H.lev.symm
    have := (fiveSettledRun_inward C.R.ch C.R.inj (Pair.swap H) C.R.sg (fiveQuiet_inner.2 hj.symm) sb (fun h => hC ((cs _).2 h)) hm).2
    exact this.imp (fun h => by linarith) fun h => by linarith
  · have := (fiveSettledRun_inward C.R.ch C.R.inj H C.R.sg (fiveQuiet_inner.2 hj) sa hC hm).1
    exact this.imp (fun h => by linarith) fun h => by linarith

/-- **The four robots right after the way out**: `W` was the distance of the ends before it, `e` is the end that stayed; the depth of each robot is bounded by its distance to the old columns of the ends; `i` is alone outermost next to `e`, `j` next to `f`. -/
structure SixGoalEndsLateStart (κ W o : ℝ) (p : Config n) (e f i j : Fin n) : Prop where
  W0 : 0 < W
  k3 : 3 ≤ κ
  wide : (κ + 1) * W ≤ o * p e 0 - o * p f 0
  col : ∀ v, v ≠ e → v ≠ f → 0 < o * p e 0 - o * p v 0 ∧ o * p e 0 - o * p v 0 < W
  toE : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ κ * W * (o * p e 0 - o * p v 0)
  toF : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ κ * W * (W - (o * p e 0 - o * p v 0))
  ii : i ≠ e ∧ i ≠ f
  ji : j ≠ e ∧ j ≠ f
  first : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * p v 0 < o * p i 0
  last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p j 0 < o * p v 0

/-- Then all are in the new disc and none is on the new circle. -/
theorem SixGoalEndsLateStart.off (S : SixGoalEndsLateStart κ W o p e f i j) (H : Pair o p e f) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) ∧ ¬ OnCirc (p e) (p f) (p v) := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, sixGoalEndsLate_circ H.ho H.lev.symm]
  obtain ⟨h1, h2⟩ := S.col v ve vf
  have := S.toE v ve vf
  have h3 : κ * W * (o * p e 0 - o * p v 0) < (o * p e 0 - o * p v 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p v 0)) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith [S.wide]) h1
  exact ⟨by linarith, fun h => by linarith⟩

/-- **The state in a round after the way out**, before anybody left the disc: `p0` is the configuration right after the way out. -/
structure SixGoalEndsLateAt (W o : ℝ) (p0 p : Config n) (e f j : Fin n) : Prop where
  H : Pair o p e f
  ee : p e = p0 e
  ef : p f = p0 f
  D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)
  irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v)
  last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p j 0 < o * p v 0
  place : p j = p0 j ∨ (OnCirc (p e) (p f) (p j) ∧ 3 * (o * p e 0 - o * p j 0) ≤ 4 * W)

theorem SixGoalEndsLateStart.at (S : SixGoalEndsLateStart κ W o p e f i j) (H : Pair o p e f) : SixGoalEndsLateAt W o p p e f j :=
  ⟨H, rfl, rfl, fun _ h1 h2 => (S.off H h1 h2).1, fun _ h1 h2 h => absurd h (S.off H h1 h2).2, S.last, Or.inl rfl⟩

/-- All robots are in the third next to `e`. -/
theorem SixGoalEndsLateAt.third (R : SixGoalEndsLateAt W o p0 p e f j) (S : SixGoalEndsLateStart κ W o p0 e f i j) : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 := by
  have hj : 3 * (o * p e 0 - o * p j 0) ≤ 4 * W := by
    rcases R.place with h | h
    · rw [h, R.ee]; linarith [(S.col j S.ji.1 S.ji.2).2, S.W0]
    · exact h.2
  have h4 : 4 * W ≤ o * p e 0 - o * p f 0 := by
    rw [R.ee, R.ef]; nlinarith [S.wide, S.W0, S.k3]
  intro v v1 v2
  by_cases h : v = j
  · rw [h]; linarith
  · linarith [R.last v v1 v2 h]

/-- **One round.**  The state goes on, if nobody leaves the disc; a step is short, or every robot sees an end after the round. -/
theorem SixGoalEndsLateAt.next (R : SixGoalEndsLateAt W o p0 p e f j) (S : SixGoalEndsLateStart κ W o p0 e f i j) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsLateAt W o p0 q e f j ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f) := by
  have third := R.third S
  have ho := C.R.old.ho
  obtain ⟨sj, ej⟩ := sixGoalEndsLate_edge C S.ji R.last
  have nj : SixGoalInsideNear p j (q j) := ej.imp id fun h => h.2.2.2
  have inw : o * q j 0 ≤ o * p j 0 := by
    rcases ej with h | ⟨h1, h2, h3, h4⟩
    · rw [h]
    by_cases hm : q j = p j
    · rw [hm]
    rcases sixGoalEndsLate_inward C S.ji h3 sj h1 hm with h | h
    · exact h
    · linarith [third j S.ji.1 S.ji.2]
  -- a step that is not short is long
  have far : ∀ v, v ≠ e → v ≠ f → ¬ SixGoalInsideNear p v (q v) → ∃ k r h h', SixGoalInsideMovesLong o p e f v k r h h' (q v) := fun v v1 v2 nv => by
    have hm : q v ≠ p v := fun h => nv (Or.inl h)
    obtain ⟨w, hw⟩ := C.ins
    have so : ¬ (SeesOpaque p v e ∨ SeesOpaque p v f) := fun so => nv (C.R.quietNear hw v1 v2 so)
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    exact ⟨k, r, h, h', Q.long ⟨v1, v2⟩ hm nv⟩
  refine ⟨⟨C.R.new, C.R.ee.trans R.ee, C.R.ef.trans R.ef, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, fun v v1 v2 v3 => ?_, ?_⟩, ?_⟩
  · rw [C.R.ee, C.R.ef]
    by_cases hm : q v = p v
    · rw [hm]; exact R.irr v v1 v2
    by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
    · exact (C.sighted ⟨v1, v2⟩ so hm).2.2.2.1.rat
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    by_cases nv : SixGoalInsideNear p v (q v)
    · rcases Q.kind with g | ⟨g1, g2, g3⟩
      · exact fun h1 h2 => g.2.1 ⟨h1, h2⟩
      · exact fun h1 => absurd h1 ((SixGoalInsideMovesLong.mk ⟨v1, v2⟩ Q.ki Q.ri Q.T.nk Q.T.nr Q.T.nh.1 Q.T.nh'.1 Q.T.nh.2 Q.T.nh'.2 Q.T.ck Q.T.cr Q.T.lev Q.up Q.T.sh Q.T.sh' Q.T.ch Q.T.ch' Q.T.B Q.T.B' g3 Q.low g1 g2 Q.dn hm).inside C.R.old C.four (C.D v v1 v2)).2
    · exact fun h1 => absurd h1 ((Q.long ⟨v1, v2⟩ hm nv).inside C.R.old C.four (C.D v v1 v2)).2
  · by_cases nv : SixGoalInsideNear p v (q v)
    · exact sixGoalInside_order ho nj nv (R.last v v1 v2 v3)
    · obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      have h1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
      by_cases e : r = j
      · rw [e] at h1; linarith
      · linarith [R.last r L.ri.1 L.ri.2 e]
  · rw [C.R.ee, C.R.ef]
    rcases ej with h | ⟨h1, h2, h3, h4⟩
    · rw [h]; exact R.place
    · rcases R.place with g | g
      · refine Or.inr ⟨h2, ?_⟩
        obtain ⟨a1, a2⟩ := S.col j S.ji.1 S.ji.2
        rw [← R.ee, ← g] at a1 a2
        have a3 := h4 e fun h => by rw [h] at a1; linarith
        have b1 := le_abs_self (q j 0 - p j 0)
        have b2 := neg_le_abs (q j 0 - p j 0)
        rcases ho with ho | ho <;> rw [ho] at a1 a2 ⊢
        · rw [abs_of_pos (show 0 < p e 0 - p j 0 by linarith)] at a3
          linarith
        · rw [abs_of_neg (show p e 0 - p j 0 < 0 by linarith)] at a3
          linarith
      · exact absurd g.1 h1
  · by_cases h : ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)
    · exact Or.inl h
    · push Not at h
      obtain ⟨v, v1, v2, nv⟩ := h
      obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      exact Or.inr (C.long L)

/-- **Clean rounds with short steps** from round `u` to round `r`. -/
def SixGoalEndsLateHist (χ : Choice) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (o : ℝ) (c : ℕ → Config n) (e f : Fin n) (u r : ℕ) : Prop :=
  ∀ t, u ≤ t → t < r → ∃ s, SixGoalInsideMovesClean χ col (σ t) s o (c t) (c (t + 1)) e f ∧ ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear (c t) v (c (t + 1) v)

/-- `i` stays outermost next to `e` while the steps are short. -/
theorem SixGoalEndsLateHist.first (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hi : i ≠ e ∧ i ≠ f) (h0 : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c u v 0 < o * c u i 0) :
    ∀ t, u ≤ t → t ≤ r → ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c t v 0 < o * c t i 0 := fun t h => by
  induction t, h using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t h ih =>
    intro h1 v v1 v2 v3
    obtain ⟨s, C, N⟩ := Q t h (by omega)
    exact sixGoalInside_order C.R.old.ho (N v v1 v2) (N i hi.1 hi.2) (ih (by omega) v v1 v2 v3)

/-- On the circle the outermost robot next to `e` rests. -/
theorem SixGoalEndsLateHist.rests (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hi : i ≠ e ∧ i ≠ f) (h0 : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c u v 0 < o * c u i 0) {a : ℕ} (ua : u ≤ a) (ca : OnCirc (c a e) (c a f) (c a i)) :
    ∀ t, a ≤ t → t ≤ r → c t i = c a i ∧ OnCirc (c t e) (c t f) (c t i) := fun t h => by
  induction t, h using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, ca⟩
  | succ t h ih =>
    intro h1
    obtain ⟨s, C, N⟩ := Q t (by omega) (by omega)
    obtain ⟨g1, g2⟩ := ih (by omega)
    have := (sixGoalEndsLate_edgeE C hi (Q.first hi h0 t (by omega) (by omega))).2.resolve_right fun h => h.1 g2
    exact ⟨this.trans g1, by rw [C.R.ee, C.R.ef, this]; exact g2⟩

/-- So it is where it was at first, or on the circle. -/
theorem SixGoalEndsLateHist.place (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hi : i ≠ e ∧ i ≠ f) (h0 : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c u v 0 < o * c u i 0) :
    ∀ t, u ≤ t → t ≤ r → c t i = c u i ∨ OnCirc (c t e) (c t f) (c t i) := fun t h => by
  induction t, h using Nat.le_induction with
  | base => exact fun _ => Or.inl rfl
  | succ t h ih =>
    intro h1
    obtain ⟨s, C, N⟩ := Q t (by omega) (by omega)
    rcases (sixGoalEndsLate_edgeE C hi (Q.first hi h0 t (by omega) (by omega))).2 with g | g
    · rw [g, C.R.ee, C.R.ef]; exact ih (by omega)
    · exact Or.inr (by rw [C.R.ee, C.R.ef]; exact g.2.1)

/-- The outermost robot next to `f`: off the circle at last means off it before, at its first place. -/
theorem SixGoalEndsLateHist.still (Q : SixGoalEndsLateHist χ col σ o c e f u r) (hj : j ≠ e ∧ j ≠ f) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (nc : ¬ OnCirc (c r e) (c r f) (c r j)) :
    ∀ d t, t + d = r → u ≤ t → c t j = c r j ∧ ¬ OnCirc (c t e) (c t f) (c t j) := fun d => by
  induction d with
  | zero => intro t h _; rw [show t = r by omega]; exact ⟨rfl, nc⟩
  | succ d ih =>
    intro t h ut
    obtain ⟨g1, g2⟩ := ih (t + 1) (by omega) (by omega)
    obtain ⟨s, C, N⟩ := Q t ut (by omega)
    rw [C.R.ee, C.R.ef] at g2
    have := (sixGoalEndsLate_edge C hj (R t ut (by omega)).last).2.resolve_right fun h => g2 h.2.1
    exact ⟨this.symm.trans g1, by rwa [this] at g2⟩

/-- **The last turn.**  `i` next to `e` came to the circle after the way out, `j` next to `f` never moved, and they are level in round `r`.  Then no robot `z` below them has `j` on its line to `f` and the fourth robot `y` on its line to `e`. -/
theorem sixGoalEndsLate_turns (Q : SixGoalEndsLateHist χ col σ o c e f u r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (ur : u ≤ r) (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (hy : y ≠ e ∧ y ≠ f) (hz : z ≠ e ∧ z ≠ f)
    (yi : y ≠ i) (yj : y ≠ j) (zi : z ≠ i) (zj : z ≠ j) (yz : y ≠ z) (all : ∀ v, v ≠ e ∧ v ≠ f → v = i ∨ v = j ∨ v = y ∨ v = z) (h0 : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c u v 0 < o * c u i 0)
    (iu : ¬ OnCirc (c u e) (c u f) (c u i)) (ic : OnCirc (c r e) (c r f) (c r i)) (jc : ¬ OnCirc (c r e) (c r f) (c r j)) (lev : c r i 1 = c r j 1) (yl : c r y 1 < c r j 1) (zl : c r z 1 < c r j 1)
    (B1 : StageInside.Between (c r) z j f) (B2 : StageInside.Between (c r) z y e) : False := by
  have ho := (R u le_rfl ur).H.ho
  have first := Q.first hi h0
  have still := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (Q.still hj R jc (r - t) t (by omega) h1).1
  have ee := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (R t h1 h2).ee
  have ef := fun t (h1 : u ≤ t) (h2 : t ≤ r) => (R t h1 h2).ef
  have ylo : SixGoalReturnsLoose (c r) e f y := by
    have Rr := R r ur le_rfl
    obtain ⟨s', h⟩ : ∃ s', s' = c r := ⟨_, rfl⟩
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
    have key := Q.rests hi h0 (a := q + 1) (by omega) (by rw [ee _ (by omega) (by omega), ef _ (by omega) (by omega)]; exact cq1)
    exact ⟨(key t h1 h2).1.trans (key r (by omega) le_rfl).1.symm, (key t h1 h2).2⟩
  -- in this round `y` or `z` is higher than `j`
  have high : c r j 1 < c q i 1 ∧ ∃ v, (v = y ∨ v = z) ∧ c r j 1 < c q v 1 := by
    obtain ⟨s, C, N⟩ := Q q uq qr
    obtain ⟨si, e1⟩ := sixGoalEndsLate_edgeE C hi (first q uq qr.le)
    have hm : c (q + 1) i ≠ c q i := fun h => cq (h ▸ cq1)
    obtain ⟨-, -, -, M, dn, -⟩ := C.sighted hi (Or.inl si) hm
    rw [(after (q + 1) le_rfl (by omega)).1, lev] at dn
    refine ⟨dn, ?_⟩
    have ij : j ≠ i := fun h => jc (h ▸ ic)
    have ns : ¬ SeesOpaque (c q) i j := fun h => M.lev j ij h (by rw [(after (q + 1) le_rfl (by omega)).1, lev, still q uq qr.le])
    obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj ns
    obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols B (first q uq qr.le j hj.1 hj.2 ij)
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
  have fi := first p up pr.le
  have la := (R p up pr.le).last
  have jp := still p up pr.le
  have H := C.R.old
  have Hr := (R r ur le_rfl).H
  obtain ⟨f0, -⟩ := H.strict hj.1 hj.2
  obtain ⟨-, e0⟩ := H.strict hi.1 hi.2
  have iy := fi y hy.1 hy.2 yi
  have iz := fi z hz.1 hz.2 zi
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
    have syz : SeesOpaque (c p) y z := by
      by_contra h
      obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj h
      obtain ⟨a1, a2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
      have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a1; linarith, fun h => by rw [h] at a2; linarith⟩
      rcases all v vi with h | h | h | h
      · rw [h] at a1; linarith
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
          · rw [h] at g3; rw [g3] at iz; exact lt_irrefl _ iz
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
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 (fi j hj.1 hj.2 fun h => jc (h ▸ ic)) f0 t0 t1 a0 a1 on (C.D z hz.1 hz.2)
      · have on' := (S.down on).resolve_right nr
        rw [el] at on'
        obtain ⟨t, t0, t1, a0, a1⟩ := B1
        rw [← ez, ef r ur le_rfl, ← ef p up pr.le, ← jp] at a0 a1
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 (fi j hj.1 hj.2 fun h => jc (h ▸ ic)) f0 t0 t1 a0 a1 on' (C.Dq z hz.1 hz.2)
    · rw [h] at ck; linarith
    · -- `y` is the end of the view, and `i` is hidden behind it
      subst h
      have hij : c r j 1 < c p i 1 := by
        have ns : ¬ SeesOpaque (c p) z i := fun h => by
          rcases S.T.outk i zi.symm h with g | ⟨g, -⟩
          · linarith
          · rw [g] at iy; exact lt_irrefl _ iy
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
        rcases C.sinks hy so hy' lq with ⟨g, g1, g2, -, g3, -⟩ | ⟨g, g', hg, hg', g3, g4, g5, g6⟩
        · rcases all g g1 with h | h | h | h
          · rw [h] at g3; rw [g3] at iy; exact lt_irrefl _ iy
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

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o κ W : ℝ} {e f i j v y z : Fin n} {u r : ℕ}

/-- **No robot leaves the disc in round `r`**, if none did since the way out, the steps were short, and the outermost robots were alone in their columns right after it. -/
theorem sixGoalEndsLate_noExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsLateStart κ W o (c u) e f i j) (ur : u ≤ r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) (P : Pair o (c (r + 1)) e f)
    (Q : SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) (ee : c (r + 1) e = c r e) (hz : z ≠ e ∧ z ≠ f) : InDisc (c r e) (c r f) (c (r + 1) z) := by
  by_contra out
  have Rr := R r ur le_rfl
  have H := Rr.H
  have ho := H.ho
  have hp := hr.inj r
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ Rr.D z hz.1 hz.2)
  obtain ⟨k, l, y, hk, hl, hy, lz, zk, lev, zl, hx, ⟨yz, yk, yl⟩, one⟩ := sixGoalEndsLate_shape hχ hr four H Rr.D hz (Rr.third S) out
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
  have first := Q.first S.ii S.first r ur le_rfl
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
  have ei : i = k := by
    by_contra h
    have := first k hk.1 hk.2 (Ne.symm h)
    rcases all i S.ii with g | g | g | g
    · exact h g
    all_goals rw [g] at this; linarith
  have ej : j = l := by
    by_contra h
    have := Rr.last l hl.1 hl.2 (Ne.symm h)
    rcases all j S.ji with g | g | g | g
    · rw [g] at this; linarith
    · exact h g
    all_goals rw [g] at this; linarith
  subst ei ej
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have Hu := (R u le_rfl ur).H
  have iu := (S.off Hu S.ii.1 S.ii.2).2
  have ip := Q.place S.ii S.first r ur le_rfl
  have hi : c r i = c u i := by
    rcases one with ⟨b1, -, -⟩ | ⟨b1, b2, -⟩
    · exact ip.resolve_right (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq ce) hz.1 b1).2.2
    · have jc := (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq cf) hz.2 b1).2.2
      refine ip.resolve_right fun ic => ?_
      exact sixGoalEndsLate_turns Q R ur S.ii S.ji hy hz yk yl kz.symm lz'.symm yz all S.first iu ic jc lev (by rw [← lev]; exact m3) (by rw [← lev]; exact zl) b1 b2
  -- the landing is over a near robot
  have hx' := sixGoalInside_cols lev ho hx (by linarith)
  rw [sixGoalEndsLate_disc ho lev] at hx
  refine out ?_
  rw [sixGoalEndsLate_disc ho H.lev.symm]
  have t1 := S.toE i S.ii.1 S.ii.2
  have t2 := S.toF i S.ii.1 S.ii.2
  have t3 := (S.col i S.ii.1 S.ii.2).1
  have wd := S.wide
  rw [← hi, ← Rr.ee] at t1 t2 t3
  rw [← Rr.ee, ← Rr.ef] at wd
  have fin := sixGoalEndsLate_keepReal (W := W) (W' := o * c r e 0 - o * c r f 0) (κ := κ) (K := o * c r e 0 - o * c r i 0) (L := o * c r e 0 - o * c r j 0) (X := o * c r e 0 - o * c (r + 1) z 0) (d := c r i 1 - c r e 1) (s := c (r + 1) z 1 - c r i 1)
    S.W0 S.k3 wd t3.le (by linarith [hx'.2]) (by linarith [hx'.1]) t1 t2 (hx.trans (le_of_eq (by ring))) (by
      rcases Rr.place with h | ⟨h1, h2⟩
      · left; rw [h, Rr.ee]; exact (S.col j S.ji.1 S.ji.2).2.le
      · right
        rw [sixGoalEndsLate_circ ho H.lev.symm, ← lev] at h1
        exact ⟨h1, h2⟩)
  rwa [show c r i 1 - c r e 1 + (c (r + 1) z 1 - c r i 1) = c (r + 1) z 1 - c r e 1 by ring] at fin

/-- With all robots in the disc the ends rest. -/
theorem sixGoalEndsLate_endsRest (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (K : Pair o (c (r + 1)) e f) (D : ∀ v, v ≠ e → v ≠ f → InDisc (c r e) (c r f) (c r v)) (hy : y ≠ e ∧ y ≠ f) : c (r + 1) e = c r e ∧ c (r + 1) f = c r f := by
  have key : ∀ {a b : Fin n}, Pair (-1) (c r) a b → Pair (-1) (c (r + 1)) a b → (∀ v, v ≠ a → v ≠ b → InDisc (c r a) (c r b) (c r v)) → y ≠ a ∧ y ≠ b → c (r + 1) a = c r a ∧ c (r + 1) b = c r b := fun {a b} H K D hy => by
    by_contra h
    have M : SixGoalEndsMoveRound (c r) (c (r + 1)) := (sixGoalEndsMove_who H).2 (by tauto)
    obtain ⟨z, hz, o⟩ := sixGoalEndsEpochs_needOut hχ hr H (sixGoalEndsNever_depart hχ hr H K (fiveQuiet_inner.2 hy)) M
    exact o (D z (fiveQuiet_inner.1 hz).1 (fiveQuiet_inner.1 hz).2)
  rcases H.ho with rfl | rfl
  · exact (key (Pair.swap H) (Pair.swap K) (fun v h1 h2 => (fiveQuiet_disc_swap H.lev.symm).1 (D v h2 h1)) hy.symm).symm
  · exact key H K D hy

/-- With all robots in the disc and without `Goal3` a robot is strictly inside. -/
theorem sixGoalEndsLate_loose {p : Config n} (H : Pair o p e f) (D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)) (hG : ¬ Goal3 n m col p) : ∃ v, SixGoalReturnsLoose p e f v := by
  rcases H.ho with rfl | rfl
  · obtain ⟨k, hk, nc⟩ := fiveQuiet_somebody (Pair.swap H) (fun j hj => (fiveQuiet_disc_swap H.lev.symm).1 (D j (fiveQuiet_inner.1 hj).2 (fiveQuiet_inner.1 hj).1)) hG
    have hk := (fiveQuiet_inner.1 hk).symm
    exact ⟨k, hk, D k hk.1 hk.2, fun h => nc ((fiveEndlessRun_circ_swap H.lev.symm).1 h)⟩
  · obtain ⟨k, hk, nc⟩ := fiveQuiet_somebody H (fun j hj => D j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2) hG
    have hk := fiveQuiet_inner.1 hk
    exact ⟨k, hk, D k hk.1 hk.2, nc⟩

/-- **After such a way out nobody leaves the disc any more, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsLate_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsLateStart κ W o (c u) e f i j) (P : ∀ r, u ≤ r → Pair o (c r) e f) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → SixGoalEndsLateAt W o (c u) (c t) e f j) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact S.at (P u le_rfl), Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    obtain ⟨R, Q⟩ := ih
    have Rr := R r h le_rfl
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr Rr.H (P (r + 1) (by omega)) Rr.D S.ii
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, Rr.H, P (r + 1) (by omega), ee, ef⟩, hr.inj (r + 1), four, Rr.D,
      fun z z1 z2 => sixGoalEndsLate_noExit hχ hr four S h R (P (r + 1) (by omega)) Q ee ⟨z1, z2⟩, sixGoalEndsLate_loose Rr.H Rr.D (never r h), fun v v1 v2 v3 v4 => absurd v4 (Rr.irr v v1 v2 v3)⟩
    obtain ⟨N, K⟩ := Rr.next S C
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

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j k l v w y z : Fin n} {s : ℕ} {A B K L x : P}

/-- `SixGoalEndsEpochsNear` for both sides and with any factor. -/
def SixGoalEndsLateNear (κ o : ℝ) (A B y : P) : Prop :=
  (y 1 - A 1) ^ 2 ≤ κ * (o * A 0 - o * B 0) * (o * A 0 - o * y 0) ∧ (y 1 - A 1) ^ 2 ≤ κ * (o * A 0 - o * B 0) * ((o * A 0 - o * B 0) - (o * A 0 - o * y 0)) ∧ 0 ≤ o * A 0 - o * y 0 ∧ o * A 0 - o * y 0 ≤ o * A 0 - o * B 0

/-- A landing over two level near robots is near with the factor 4. -/
theorem sixGoalEndsLate_overNear (ho : o = 1 ∨ o = -1) (hk : SixGoalEndsLateNear 3 o A B K) (hl : SixGoalEndsLateNear 3 o A B L) (lev : K 1 = L 1) (c1 : o * L 0 < o * K 0) (hx : InDisc K L x) : SixGoalEndsLateNear 4 o A B x := by
  have hc := sixGoalInside_cols lev ho hx c1
  rw [sixGoalEndsLate_disc ho lev] at hx
  obtain ⟨k1, k2, k3, k4⟩ := hk
  obtain ⟨l1, l2, l3, l4⟩ := hl
  rw [← lev] at l1 l2
  have W0 : 0 ≤ o * A 0 - o * B 0 := k3.trans k4
  have e : (x 1 - A 1) ^ 2 = ((K 1 - A 1) + (x 1 - K 1)) ^ 2 := by ring
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · have := sixGoalEndsLow_keepReal (D := o * A 0 - o * B 0) (A := o * A 0 - o * K 0) (u := o * K 0 - o * x 0) (v := o * x 0 - o * L 0) (d := K 1 - A 1) (s := x 1 - K 1) W0 k3 (by linarith) (by linarith) k1 (hx.trans (le_of_eq (by ring))) (le_of_eq rfl) (le_of_eq rfl)
    rw [e]
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · have := sixGoalEndsLow_keepReal (D := o * A 0 - o * B 0) (A := o * L 0 - o * B 0) (u := o * x 0 - o * L 0) (v := o * K 0 - o * x 0) (d := K 1 - A 1) (s := x 1 - K 1) W0 (by linarith) (by linarith) (by linarith) (l2.trans (le_of_eq (by ring))) (hx.trans (le_of_eq (by ring))) (le_of_eq rfl) (le_of_eq rfl)
    rw [e]
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- **From the way out to the state after it**: the end `e` rests and `f` moves, all robots were near, and each robot rests, or lands near, or lands in the disc over two level robots.  Then `SixGoalEndsLateStart` holds, with `κ = 3` or `κ = 4`. -/
theorem sixGoalEndsLate_start (hr : Run (step5 χ) col σ c) (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (four : 4 * (o * c s e 0 - o * c s f 0) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0) (N : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c s v))
    (land : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ o * c s l 0 < o * c s k 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (first : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * c (s + 1) v 0 < o * c (s + 1) i 0) (last : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * c (s + 1) j 0 < o * c (s + 1) v 0) :
    ∃ κ, SixGoalEndsLateStart κ (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  have key : ∀ κ : ℝ, 3 ≤ κ → (κ + 1) * (o * c s e 0 - o * c s f 0) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0 → (∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear κ o (c s e) (c s f) (c (s + 1) v)) → SixGoalEndsLateStart κ (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := fun κ k3 wide G => by
    refine ⟨W0, k3, wide, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).2.1, hi, hj, first, last⟩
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

theorem sixGoalEndsLate_nearL (h : SixGoalEndsEpochsNear A B x) : SixGoalEndsLateNear 3 (-1) A B x :=
  ⟨h.toA.trans (le_of_eq (by ring)), h.toB.trans (le_of_eq (by ring)), by linarith [h.left], by linarith [h.right]⟩

theorem sixGoalEndsLate_nearR (lev : A 1 = B 1) (h : SixGoalEndsEpochsNear A B x) : SixGoalEndsLateNear 3 1 B A x :=
  ⟨by rw [← lev]; exact h.toB.trans (le_of_eq (by ring)), by rw [← lev]; exact h.toA.trans (le_of_eq (by ring)), by linarith [h.right], by linarith [h.left]⟩

/-- **The outer columns are single**: the leftmost and the rightmost robot between the ends are alone in their columns. -/
def SixGoalEndsLateSingle (p : Config n) (a b : Fin n) : Prop :=
  (∃ i ∈ fiveQuietInner a b, ∀ v ∈ fiveQuietInner a b, v ≠ i → p i 0 < p v 0) ∧ ∃ j ∈ fiveQuietInner a b, ∀ v ∈ fiveQuietInner a b, v ≠ j → p v 0 < p j 0

/-- **A way out in round `s` in which exactly one end moves.** -/
def SixGoalEndsLateOneEnd (p q : Config n) (a b : Fin n) : Prop := (q a = p a ∧ q b ≠ p b) ∨ (q a ≠ p a ∧ q b = p b)

/-- **The state after a late way out of one end**, for both ends. -/
theorem sixGoalEndsLate_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsLateSingle (c (s + 1)) a b) :
    ∃ κ W i j, SixGoalEndsLateStart κ W (-1) (c (s + 1)) a b i j ∨ SixGoalEndsLateStart κ W 1 (c (s + 1)) b a i j := by
  obtain ⟨⟨i, hi, i1⟩, j, hj, j1⟩ := I
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hi)
  have W := W ((sixGoalEndsMove_who H).2 (M.elim (fun h => Or.inr h.2) fun h => Or.inl h.1))
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, l, hl, h1.trans h2, h3, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  have hi' := fiveQuiet_inner.1 hi
  have hj' := fiveQuiet_inner.1 hj
  rcases M with ⟨ea, -⟩ | ⟨-, eb⟩
  · obtain ⟨κ, S⟩ := sixGoalEndsLate_start (i := i) (j := j) hr H K ea (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearL (N v (fiveQuiet_inner.2 ⟨v1, v2⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v1, v2⟩)).imp sixGoalEndsLate_nearL
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨k, l, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, by linarith, h2, h3⟩) hi' hj' (fun v v1 v2 v3 => by linarith [i1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3]) fun v v1 v2 v3 => by linarith [j1 v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3]
    exact ⟨κ, _, i, j, Or.inl S⟩
  · have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
    have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
    obtain ⟨κ, S⟩ := sixGoalEndsLate_start (i := j) (j := i) hr H' K' eb (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearR H.lev.symm (N v (fiveQuiet_inner.2 ⟨v2, v1⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v2, v1⟩)).imp (sixGoalEndsLate_nearR H.lev.symm)
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨l, k, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, by linarith, h2.symm, (fiveQuiet_disc_swap h2).1 h3⟩) hj'.symm hi'.symm (fun v v1 v2 v3 => by linarith [j1 v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3]) fun v v1 v2 v3 => by
        linarith [i1 v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3]
    exact ⟨κ, _, j, i, Or.inr S⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **One late way out of one end is enough for `Goal3`**: all four were near before it, no landing of this round is low, exactly one end moves, the outer columns are single after it, and the two ends stay a `Pair`. -/
theorem sixGoalEndsLate_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsLateSingle (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨κ, W, i, j, S | S⟩ := sixGoalEndsLate_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L M I
  · have R := (sixGoalEndsLate_stay hχ hr four S (fun r h => P r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P (r + 1) (by omega)) R.D S.ii
    exact Mr.elim (fun h => h h1) fun h => h h2
  · have P' : ∀ r, s ≤ r → Pair 1 (c r) b a := fun r h => by have := Pair.swap (P r h); rwa [neg_neg] at this
    have R := (sixGoalEndsLate_stay hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four) S (fun r h => P' r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P' (r + 1) (by omega)) R.D S.ii
    exact Mr.elim (fun h => h h2) fun h => h h1

/-- **What every late way out looks like in a run without `Goal3`** with the same ends and always at least three of the four in the disc: BOTH ends move, or an outer column has two robots right after it. -/
theorem sixGoalEndsLate_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ ¬ SixGoalEndsLateSingle (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  refine ⟨S, TS, fun s hs M => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, I⟩ := h
  have one : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b := by
    rcases (sixGoalEndsMove_who (P s (by omega))).1 M with g | g
    · exact Or.inr ⟨g, h1 g⟩
    · by_cases g' : c (s + 1) a = c s a
      · exact Or.inl ⟨g', g⟩
      · exact absurd (h1 g') g
  obtain ⟨r, r1, r2⟩ := sixGoalEndsLate_goal hχ hr (fun r h => P r (by omega)) (G s hs).1 (low s (by omega)) one I
  exact never r (by omega) r2

/-- **`Goal3`, if in every late way out at least one end rests and the outer columns are single after every one of them.**  `three` is `3 ≤ (sixGoalEndsExitIn (c r) a b).card` in every round from `T` on: at least three of the four robots between the ends are in the disc (not exactly three, and not all four).  `one` is the disjunction `c (s + 1) a = c s a ∨ c (s + 1) b = c s b` for each round `s` with a `SixGoalEndsMoveRound`: at least one end rests, i.e. not both move. -/
theorem sixGoalEndsLate_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (one : ∀ s, T ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → c (s + 1) a = c s a ∨ c (s + 1) b = c s b) (single : ∀ s, T ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → SixGoalEndsLateSingle (c (s + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsLate_both hχ hr P three never
  obtain ⟨s, hs, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  rcases G s hs M with ⟨h1, h2⟩ | h
  · exact (one s (by omega) M).elim h1 h2
  · exact h (single s (by omega) M)

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
