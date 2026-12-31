module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsServed
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutJarred
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfWrongEight

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: how `l'` leaves its end, with the leaders `Apart` and after a service view

Hub task 8130, after 8115 (`SevenLastHomeOutMeetsServed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  Item (2), the leaders `Apart`, is **closed for at most two colours in all**; for more it is cut to a condition on one state, or a later `Jammed` state (7979).
Item (1) is cut to a **smaller condition on one state**, and an admitted run shows that it is strictly smaller.  Of item (4) only the state `NearMeetsEnd` is reduced to a later `Jammed` state.  Items (3) and (5) are not touched.

`l'` rests at its end `(b', H)` (`AtEnd`), and its half holds `H` (`HalfHolds`).  `Apart`: the leaders have one colour, and no follower has it.  *Inside*: with a negative distance `offs` outside the base column.  `Free`: neither leader is inside, place and target.  *Old target*: one that is not the place of the robot.

## Results

1. **`nearMeetsAfter_three`**: an open run has followers of two colours, and leaders that are `Apart` need three colours in all, **whatever the state is**.  So with exactly two colours the `Apart` branch does not occur in an open run (`NearMeetsAfterOut.two`): `l'` leaves its end only by a service view.
2. **`nearMeetsAfter_apart`, item (2) with three colours or more**: `l'` looks at `v` from its end and leaves it, straight up after a final view or `Below` its line after a bad one.  Then neither leader is inside at `v + 1`, and a `Jammed` state comes in time (`nearMeetsAfter_jammed`);
   or the state at `v + 1` is **`NearMeetsAfterApart`**: `l` is inside, place or target; not all followers rest on their rows under one height with `l` `Held`; and the state is not in order for `H` with `(b', H)` as the target of `l'`.
   If the target of `l'` is above `H` and `l` strictly inside, all followers are exactly on their rows under some `X`, `H` is such a row, and some follower has an old target at another height, or `l` is not `Held`.
3. **`nearMeetsAfter_over`, item (1)**: `NearMeetsServedAt` with exactly two colours, in which all robots rest but at most `n - 6` followers, each on its own row with its target at least `1/2` and less than `3/2` below it, and the leader of its half of another colour (`Lone`); each has the second colour, or some other follower outside this
   set has its colour (`Kin`).  Then the start is **over in time**, also if the half of `l'` shows one colour on `H`.
4. **`nearMeetsAfter_served`, item (1)**: `NearMeetsServedAt` in an open run is **`NearMeetsAfterServed`**, a condition on the state at the look.  It takes out the states `Strayed` with `Kin` (7988; those of 3, and those in which the other robots are in order for `H` instead of at rest), for two colours; and `l` at its end with a target `Below` its home line, if its
   half holds `H` too and the leaders are not `Apart`.
5. **`nearMeetsAfter_smaller`**: the admitted run of 7923 reaches `NearMeetsServedAt` at a state that is not `NearMeetsAfterServed`, before the start is over; and from there on it is over in time.  So the condition on the state is strictly smaller.
6. **`nearMeetsAfter_end`, item (4)**: if `l'` is on its way straight down at `τ` (`NearMeetsEnd`), a `Jammed` state comes, and there are three colours or more.
7. **The residual** (`nearMeetsAfter_over_or_out`, and `nearMeetsAfter_over_or_home` for case B with both leaders home): over in time, or `NearMeetsAfterOut`: `NearMeetsServedOut` (a field), with 1, 2 and 4.  The start is asked to be open for `nearMeetsAfterEpochs` epochs after `T₁`, which is more than in 8115.

## Why

* **Two colours.**  Leaders that are `Apart` leave one colour for the followers, and then the start is over in time from every state (`jarred_hue_ends`, 7979).
* **Neither leader inside.**  `apart_jarred` (7939) and `jarred_jammed` (7979) need `Apart` and `Free` only.  After the look `l'` is at `(b', H)` and its target is not inside; so only `l` can be inside.  At `NearMeetsEnd` with `l'` going down, `l` rests at its end.
* **`l` inside.**  `rows_end` and `old_ends` (7939) allow this, if all followers rest on their rows, or if the state is in order but for `l'`.  In a final view with `l` strictly inside all followers are exactly on their rows (8115), so only their old targets and the way of `l` can be wrong.
* **Service views.**  `over_of_strayed` (7988) was used beside a half with two colours on `H`, but it asks only for the state.  A service in order, with the wrong targets put back to the places, is what it needs.  For `l` at its end with its target `Below`, `low_apart` (7890) is used with the leaders exchanged.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Frame* is `hF : IsFrame` at the start.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Look* is `hl : r.Looks v l'`, *End* is `h : AtEnd` and *Half* is `S : HalfHolds` (`l'` and its half at `v`), *Good* is `hS : Snd` (the view of `l'` at `v`).  *Epochs* is `hE₁` (`nearMeetsLeftAll` epochs from `t` to `T₁`) and `hE₂` (`nearMeetsAfterEpochs` from `T₁` to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsAfter_over_or_home`** | Duo, Eight, Frame, Low, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Epochs | PROVED: over up to `T`, or `NearMeetsAfterHome` for one of the two leaders |
| **`nearMeetsAfter_over_or_out`** | Duo, Eight, Frame, Low, Rooted, Epochs, Home, Read, `h : OutLeft` | PROVED: over up to `T`, or `NearMeetsAfterOut` |
| `nearMeetsAfter_out_of`, `nearMeetsAfter_home_of` | Open, Eight, Low, `h` (`NearMeetsServedOut`, `NearMeetsServedHome` up to `T₁`), `hE` (`nearMeetsAfterEpochs` from `T₁` to `T`) | PROVED: `NearMeetsAfterOut`, `NearMeetsAfterHome` |
| `NearMeetsAfterOut.served` (a field); `NearMeetsAfterHome.nearMeetsServedHome` | the residual `h` | PROVED: the one of 8115, up to `T₁` |
| **`NearMeetsAfterOut.two`** | `h : NearMeetsAfterOut`, `hκ` (exactly two colours) | PROVED: not `Apart`; `l'` leaves its end only by a service view with `NearMeetsAfterServed` |
| `nearMeetsAfter_leaves` | Open, Eight, Low, `h : NearMeetsServedLeaves` before `x`, `hx : x ≤ T₁`, `hE` (`nearMeetsAfterEpochs` from `T₁` to `T`) | PROVED: `NearMeetsAfterLeaves` |
| `NearMeetsAfterLeaves.nearMeetsServedLeaves` | `h : NearMeetsAfterLeaves` | PROVED: the one of 8115 |
| `NearMeetsAfterLeaves.two` | `h : NearMeetsAfterLeaves`, `hκ` (exactly two colours) | PROVED: a service view with `NearMeetsAfterServed` |
| **`nearMeetsAfter_smaller`** | `0 < δ`, `δ ≤ 1/50` | PROVED: an admitted run (`AwayMet`, 7923; `n = 8`, two colours, idle robots in a frame, `RestRooted` at `0`, not over up to `σ`) with `NearMeetsServedAt` and not `NearMeetsAfterServed` at `σ`; over in time after `σ`, for `N`, `J` and epochs as stated |
| `nearMeetsAfter_met` | `M : AwayMet r σ` | PROVED: `Strayed` with `Kin` at `σ` |
| **`nearMeetsAfter_served`** | Open, Eight, Low, `h : NearMeetsServedAt` at `v`, `hE₁` (`goneEpochs + lowEpochs` from `v` on), `hE₂` (`halfWrongEpochs` from `v` on) | PROVED: `NearMeetsAfterServed` |
| **`nearMeetsAfter_over`** | Open, `hκ` (exactly two colours), Low, `h : NearMeetsServedAt` at `v`, Good, `some`, `few`, `lone`, `rest` (the set `F` of result 3), `K : Kin`, `hE` (`halfWrongEpochs` from `v` on) | PROVED: contradiction, so over in time |
| `nearMeetsAfter_strayed` | Duo, `h : NearMeetsServedAt` at `v`, Good, `some`, `few`, `lone`, `rest` | PROVED: `Strayed`, one state |
| **`nearMeetsAfter_apart`** | Open, Eight, Low, `hu : Hues` (followers of two colours), Look, End, Half, `A : NearMeetsServedApart` at `v`, `hF` (a good view is one of a final phase), `hE₁`, `hE₂` (epochs of `rows_end` and `old_ends` from `v + 1` on) | PROVED: `Free` or `NearMeetsAfterApart` at `v + 1` |
| **`nearMeetsAfter_end`** | Open, Eight, Low, `h : NearMeetsEnd` at `τ`, `hE` (`jarredEpochs` from `τ` on) | PROVED: `l'` rests at its end at `τ`, or three colours or more and a `Jammed` state from `τ` on |
| `nearMeetsAfter_jammed` | Open, Eight, Low, `A : Apart`, `F : Free` at `s`, `hE` (`jarredEpochs` from `s` on) | PROVED: a `Jammed` state from `s` on (7939 and 7979 joined) |
| **`nearMeetsAfter_three`** | Open, Eight, Low, `hE` (`jarredHueEpochs` from some `s` on) | PROVED: `Hues`; if the leaders are `Apart`, three colours or more |
| `nearMeetsAfterEpochs`, `NearMeetsAfterApart`, `NearMeetsAfterServed`, `NearMeetsAfterLeaves`, `NearMeetsAfterOut`, `NearMeetsAfterHome` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.  The accepted files are not changed.

**Not covered.**

* **Item (1)**, what follows `NearMeetsAfterServed`.  With **two colours** open are, as in `EightRest` of 7988: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; one above the place, or less than `1/2` below it, or `3/2` or more; the leader of its half has its colour; `Kin` fails; the leader `l` with a way that is
  no `RightLead`, but for the target `Below` its line while its half holds `H`.  With **three colours or more** nothing is taken out but that last case (and `Apart`, `Free` leaders lead to a `Jammed` state).
* It is not known whether `NearMeetsServedAt` or `NearMeetsAfterServed` arises at `NearMeetsCome`, after a first last step and a homecoming; the run of result 5 starts from rest, and no last step is shown in it.
* **Item (2), the leaders `Apart` with three colours or more**: `NearMeetsAfterApart` (`l` inside), neither excluded nor reached by a run; and **`Jammed`**, which is not shown to be over in time.  The later reductions of `Jammed` (7998, 8022, 8042, 8061, 8081, 8100) are not joined, because of the bound on the imports.
* **Item (3), `l'` rests at its end for ever**: nothing new.  A homecoming on `H` seen from the end is part of this case.
* **Item (4), `l'` below its line, going down**: only up to the `Jammed` state of result 6, and for `NearMeetsEnd` only.
* **Item (5), `n = 8` with an old target at `t`** (`NearMeetsViewOld`) without `HalfHolds` at `σ`: nothing new; `LowReads` is not excluded there.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway` beyond `Strayed`, of `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** are taken over as they are.
* **Strictness** is proved for the condition on the state in item (1) only (result 5), not for `NearMeetsAfterLeaves`, `NearMeetsAfterOut` or `NearMeetsAfterHome`; these are contained in the old ones, and what they take out is over in time.
* `NearMeetsAfterServed` and `NearMeetsAfterApart` are conditions on one state.  `NearMeetsAfterLeaves` names two states and a later `Jammed` one, and `NearMeetsAfterOut` as a whole is not a condition on one state.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsAfterHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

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

namespace SevenLastHomeOutMeetsAfter

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (seenBy)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutBack (goneEpochs)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves Free)
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutHalfServed (two_not_apart)
open SevenLastHomeOutNearMeets (NearMeetsEnd)
open SevenLastHomeOutHalfAway (AwayMet awayMet_ex)
open SevenLastHomeOutHalfWrong (halfWrongEpochs met_lone met_over)
open SevenLastHomeOutHalfWrongLeft (hold hold_in hold_out many_of_lone)
open SevenLastHomeOutHalfWrongEight (Strayed Kin over_of_strayed strayed_of_many)
open SevenLastHomeOutAjar (Rows Held Old rows_end old_ends apart_jarred jarredEpochs climbMoves)
open SevenLastHomeOutJarred (Jammed jarred_jammed jarred_hue_ends jarredHueEpochs)
open SevenLastHomeOutNearMeetsLeft (nearMeetsLeftLooks nearMeetsLeftAll)
open SevenLastHomeOutMeetsServed

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t u v T T₁ N J : ℕ} {H B X : ℝ} {F : Finset (Fin w.1.n)}

/-- The epochs for which the start is asked to stay open after `T₁`: those of 8115, and those of the results used here. -/
def nearMeetsAfterEpochs (n κ : ℕ) (ρ : ℝ) (J N S : ℕ) : ℕ :=
  nearMeetsLeftLooks n κ ρ J N S + (jarredHueEpochs n J N S + (jarredEpochs J N S (climbMoves ρ) +
    (SevenLastHomeOutAjar.rowsEpochs J N S (climbMoves ρ) + (SevenLastHomeOutAjar.oldEpochs J N S (climbMoves ρ) + halfWrongEpochs J N))))

/-! ## 1. Leaders that are `Apart` -/

/-- **An open run has followers of two colours, and with leaders that are `Apart` three colours in all**, whatever its state is. -/
theorem nearMeetsAfter_three (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (jarredHueEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) :
    Hues r α c ∧ (Apart r α c l l' → 3 ≤ (palette w.1.col).card) := by
  have hu : Hues r α c := by
    by_contra h
    exact jarred_hue_ends O n8 hB hN hJ h hE
  exact ⟨hu, fun A => A.three hu⟩

/-- **Leaders that are `Apart`, neither inside: a `Jammed` state comes in time.** -/
theorem nearMeetsAfter_jammed (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : ∃ X u, s ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u := by
  obtain ⟨X, u, h1, h2, h⟩ := apart_jarred O n8 hB hN hJ A F hE
  exact ⟨X, u, h1, h2, jarred_jammed O h2 h⟩

/-- **`l'` going straight down from its end** (item (4), `NearMeetsEnd` at `τ`): `l` rests at its end there, so neither leader is inside.  Hence in an open run `l'` rests at its end at `τ`, or there are three colours or more and a `Jammed` state comes. -/
theorem nearMeetsAfter_end {τ : ℕ} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsEnd r α c b b' l l' H τ)
    (hE : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) τ T) :
    AtEnd r α c b' l' H τ ∨ (3 ≤ (palette w.1.col).card ∧ ∃ X u, τ ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) := by
  refine h.lead.imp id fun ⟨⟨⟨k1, k2⟩, S⟩, _, A, hu⟩ => ⟨A.three hu, nearMeetsAfter_jammed O n8 hB hN hJ A ⟨⟨?_, ?_⟩, ⟨S.1.1.ge, S.1.2.ge⟩⟩ hE⟩
  · rw [k1]; exact (offs_base O.duo.b0).ge
  · rw [k2]; exact (offs_base O.duo.b0).ge

/-- **What is left right after `l'` has left its end with leaders that are `Apart`, if `l` is inside**, place or target; a condition on the state at `τ`.  `l'` is still at `(b', H)`, its half holds `H`, and its target is straight above, or `Below` its home line and then it has no good view.
Neither do all followers rest on their rows under one height with `l` `Held`, nor is the state in order for `H` with `(b', H)` as the target of `l'`.  If the target is above `H` and `l` strictly inside, all followers are exactly on their rows under some `X`, `H` is such a row, and
some follower has an old target at another height, or `l` is not `Held`. -/
structure NearMeetsAfterApart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (τ : ℕ) : Prop where
  apart : Apart r α c l l'
  hues : Hues r α c
  place : plc r α c τ l' = (b', H)
  half : HalfHolds r α c b' H τ
  inside : offs b (plc r α c τ l).1 < 0 ∨ offs b (tgt r α c τ l).1 < 0
  aim : ((tgt r α c τ l').1 = b' ∧ H < (tgt r α c τ l').2) ∨ (Below b' H (tgt r α c τ l') ∧ ¬ Snd w.1.col (plc r α c τ) l')
  rows : ∀ X, ¬ Rows r α c b b' l l' X τ
  old : ¬ Old r α c b' e l' H τ
  up : (tgt r α c τ l').1 = b' → H < (tgt r α c τ l').2 → offs b (plc r α c τ l).1 < 0 →
    ∃ X, (∃ g, Fo r α c g ∧ (plc r α c τ g).2 = H ∧ H = row X (rk (palette w.1.col) (w.1.col g))) ∧ (∀ f, Fo r α c f → (plc r α c τ f).2 = rowOf w.1.col X f) ∧
      ((∃ f, Fo r α c f ∧ (tgt r α c τ f).2 ≠ (plc r α c τ f).2) ∨ ¬ Held r α c b X l τ)

/-- **`l'` leaves its end, the leaders `Apart`** (`NearMeetsServedApart` at `v`, after a final view if the target is above `H`): in an open run neither leader is inside at `v + 1`, or it is `NearMeetsAfterApart` there. -/
theorem nearMeetsAfter_apart (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : Hues r α c) (hl : r.Looks v l') (h : AtEnd r α c b' l' H v) (S : HalfHolds r α c b' H v)
    (A : NearMeetsServedApart r α c b' l l' H v) (hF : Snd w.1.col (plc r α c v) l' → ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) X)
    (hE₁ : r.EpochsBetween (SevenLastHomeOutAjar.rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) (v + 1) T)
    (hE₂ : r.EpochsBetween (SevenLastHomeOutAjar.oldEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) (v + 1) T) :
    Free r α c b b' l l' (v + 1) ∨ NearMeetsAfterApart r α c b b' e l l' H (v + 1) := by
  have D := O.duo
  have vT := epochs_le hE₁
  have eP : plc r α c (v + 1) = plc r α c v := (D.look hl).2.1
  have en : plc r α c (v + 1) l' = (b', H) := by rw [eP]; exact h.1
  have p0 : offs b' (plc r α c (v + 1) l').1 = 0 := by rw [en]; exact offs_base D.b0'
  obtain ⟨A, aim⟩ := A
  have t0 : 0 ≤ offs b' (tgt r α c (v + 1) l').1 := by
    rcases aim with ⟨-, k, -⟩ | ⟨-, k⟩
    · rw [k, offs_base D.b0']
    · exact k.1
  by_cases fr : 0 ≤ offs b (plc r α c (v + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (v + 1) l).1
  · exact .inl ⟨fr, p0.ge, t0⟩
  right
  have noR : ∀ X, ¬ Rows r α c b b' l l' X (v + 1) := fun X R => rows_end O n8 hB hN hJ A hu R hE₁
  have half : HalfHolds r α c b' H (v + 1) := by
    obtain ⟨g, k, q, C, F⟩ := S
    exact ⟨g, k, q, C, F.next C O (by omega) (by rw [← eP]; exact p0.ge)⟩
  refine ⟨A, hu, en, half, ?_, aim.imp (fun k => k.2) fun k => ⟨k.2, by rw [eP]; exact k.1⟩, noR, fun Q => old_ends O n8 hB hN hJ A hu Q hE₂, fun k1 k2 k3 => ?_⟩
  · rcases not_and_or.1 fr with k | k
    exacts [.inl (not_le.1 k), .inr (not_le.1 k)]
  rcases aim with ⟨hS, -⟩ | ⟨-, -, k | ⟨k, -⟩⟩
  · obtain ⟨a, -, X, hI⟩ := hF hS
    obtain ⟨g, g1, g2, g3⟩ := nearMeetsServed_row D S hI
    have all := nearMeetsServed_inside D hI (by rw [← eP]; exact k3)
    rw [← eP] at g2 all
    refine ⟨X, ⟨g, g1, g2, g3⟩, all, ?_⟩
    by_contra no
    push Not at no
    exact noR X ⟨fun f hf => ⟨all f hf, (no.1 f hf).trans (all f hf)⟩, ⟨p0.ge, t0⟩, no.2⟩
  · rw [k1, offs_base D.b0', min_eq_right (by norm_num)] at k; linarith
  · rw [k1, offs_base D.b0'] at k; norm_num at k

/-! ## 2. The view of a service with a wrong old target -/

/-- **`NearMeetsServedAt` with wrong old targets on the followers' own rows only** (`Lone`), at most `n - 6` of them, and all other robots at rest, is `Strayed`; the half of `l'` may have one colour on `H`. -/
theorem nearMeetsAfter_strayed (D : Duo r α c e b b' l l') (h : NearMeetsServedAt r α c b l l' H v) (hS : Snd w.1.col (plc r α c v) l') (some : F.Nonempty) (few : F.card + 6 ≤ w.1.n)
    (lone : ∀ f ∈ F, SevenLastHomeOutHalfWrongEight.Lone r α c b b' l l' H v f) (rest : ∀ j, j ∉ F → tgt r α c v j = plc r α c v j) : Strayed r α c e b b' l l' F H v := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have ey : hold F (plc r α c v) (tgt r α c v) = plc r α c v := by
    funext j
    by_cases hj : j ∈ F
    · exact hold_in hj
    · rw [hold_out hj, rest j hj]
  exact ⟨some, few, lone, tm, by rw [ey]; exact ⟨.inl ⟨h.served.1, h.ord⟩, SevenSeenService.serve_notLow tm h.served.1⟩⟩

/-- **So it is over in time**: exactly two colours, and each of these followers has the second colour or shares its colour with a follower that is not one of them (`Kin`). -/
theorem nearMeetsAfter_over (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsServedAt r α c b l l' H v) (hS : Snd w.1.col (plc r α c v) l') (some : F.Nonempty) (few : F.card + 6 ≤ w.1.n)
    (lone : ∀ f ∈ F, SevenLastHomeOutHalfWrongEight.Lone r α c b b' l l' H v f) (rest : ∀ j, j ∉ F → tgt r α c v j = plc r α c v j) (K : Kin r α c F) (hE : r.EpochsBetween (halfWrongEpochs J N) v T) : False := by
  obtain ⟨x, x1, x2⟩ := over_of_strayed O.duo hκ O.frame hB hN hJ (nearMeetsAfter_strayed O.duo h hS some few lone rest) K hE
  exact O.opn x x1 x2

/-- **What is left of `NearMeetsServedAt`**, a condition on the state at `v`: with two colours no set `F` makes it `Strayed` with `Kin`; and if `l` is at its end with its target `Below` its home line while its half holds `H`, the leaders are `Apart`. -/
structure NearMeetsAfterServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (v : ℕ) : Prop where
  served : NearMeetsServedAt r α c b l l' H v
  stray : (palette w.1.col).card = 2 → ¬ ∃ F, Strayed r α c e b b' l l' F H v ∧ Kin r α c F
  sunk : plc r α c v l = (b, H) → HalfHolds r α c b H v → Below b H (tgt r α c v l) → Apart r α c l l'

/-- **`NearMeetsServedAt` in an open run is `NearMeetsAfterServed`.** -/
theorem nearMeetsAfter_served (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsServedAt r α c b l l' H v)
    (hE₁ : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) v T)
    (hE₂ : r.EpochsBetween (halfWrongEpochs J N) v T) : NearMeetsAfterServed r α c b b' e l l' H v := by
  refine ⟨h, fun hκ ⟨F, L, K⟩ => ?_, fun k1 k2 k3 => low_apart O n8 hB hN hJ k2 (by rw [k1]; exact beneath_end b H O.duo.b0) k3 hE₁⟩
  obtain ⟨x, x1, x2⟩ := over_of_strayed O.duo hκ O.frame hB hN hJ L K hE₂
  exact O.opn x x1 x2

/-- The state of the run of 7923 at `σ` is `Strayed` with `Kin`, for the one follower `6`. -/
theorem nearMeetsAfter_met {δ : ℝ} {r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastHomeOutStuck.origin SevenLastHomeOutStuck.origin_cells} {σ : ℕ} (M : AwayMet r σ) :
    ∃ F, Strayed r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 F 0 σ ∧ Kin r 1 0 F := by
  have L := many_of_lone (b' := -(7 / 2)) (l' := 0) (le_refl 8) (met_lone M)
  exact ⟨_, strayed_of_many L⟩

/-- **`NearMeetsAfterServed` is strictly smaller than `NearMeetsServedAt`**: the admitted run of `nearMeetsServed_reached` has the old one at `σ`, before the start is over, and not the new one; and from `σ` on it is over in time. -/
theorem nearMeetsAfter_smaller {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) :
    ∃ (r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastHomeOutStuck.origin SevenLastHomeOutStuck.origin_cells) (σ : ℕ), AwayMet r σ ∧
      (AtEnd r 1 0 (-(7 / 2)) 0 0 σ ∧ HalfHolds r 1 0 (-(7 / 2)) 0 σ) ∧ NearMeetsServedAt r 1 0 (7 / 2) 7 0 0 σ ∧ ¬ NearMeetsAfterServed r 1 0 (7 / 2) (-(7 / 2)) (Equiv.refl _) 7 0 0 σ ∧
      ∀ N J T : ℕ, 24 + 2 * δ ≤ N * δ → 29 ≤ J * δ → r.EpochsBetween (halfWrongEpochs J N) σ T → ∃ u ≤ T, Over r 1 0 u := by
  obtain ⟨r, σ, M, h1, h2, h3⟩ := nearMeetsServed_reached hδ hδ'
  refine ⟨r, σ, M, ⟨h1, h2⟩, h3, fun K => ?_, fun N J T a1 a2 a3 => met_over M a1 a2 a3⟩
  have c8 : (palette (SevenNotRich.team SevenLastHomeOld.five8 SevenLastManyRoot.hue SevenLastManyRoot.twice SevenLastHomeOutStuck.origin SevenLastHomeOutStuck.origin_cells).1.col).card = 2 := SevenLastManyRoot.card8
  exact K.stray c8 (nearMeetsAfter_met M)

/-! ## 3. How `l'` leaves its end -/

/-- **How `l'` leaves its end**, up to `T`: at some `v` from `s` on before `x` it looks from its end, while its half holds `H`.  Either it has a good view, and the state is `NearMeetsAfterServed`; if then the leaders are `Apart` and neither is inside, a `Jammed` state comes up to `T`.
Or the leaders are `Apart` as in `NearMeetsServedApart`, with three colours or more; and neither is inside at `v + 1`, and a `Jammed` state comes up to `T`, or it is `NearMeetsAfterApart` at `v + 1`. -/
def NearMeetsAfterLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (s x T : ℕ) : Prop :=
  ∃ v, (s ≤ v ∧ v < x) ∧ r.Looks v l' ∧ (AtEnd r α c b' l' H v ∧ HalfHolds r α c b' H v) ∧
    ((Snd w.1.col (plc r α c v) l' ∧ NearMeetsAfterServed r α c b b' e l l' H v ∧ (Apart r α c l l' → Free r α c b b' l l' v → ∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u)) ∨
      (NearMeetsServedApart r α c b' l l' H v ∧ 3 ≤ (palette w.1.col).card ∧
        ((Free r α c b b' l l' (v + 1) ∧ ∃ X u, v + 1 ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ NearMeetsAfterApart r α c b b' e l l' H (v + 1))))

/-- **It is contained in `NearMeetsServedLeaves`.** -/
theorem NearMeetsAfterLeaves.nearMeetsServedLeaves {x : ℕ} (h : NearMeetsAfterLeaves r α c b b' e l l' H s x T) : NearMeetsServedLeaves r α c b b' l l' H s x := by
  obtain ⟨v, h1, h2, h3, ⟨h4, h5, -⟩ | ⟨h4, -⟩⟩ := h
  exacts [⟨v, h1, h2, h3, .inl ⟨h4, h5.served⟩⟩, ⟨v, h1, h2, h3, .inr h4⟩]

/-- **With exactly two colours** only a service view is left.  That the leaders are not `Apart` is not said here; `NearMeetsAfterOut.two` proves it, from `hues`. -/
theorem NearMeetsAfterLeaves.two {x : ℕ} (h : NearMeetsAfterLeaves r α c b b' e l l' H s x T) (hκ : (palette w.1.col).card = 2) :
    ∃ v, (s ≤ v ∧ v < x) ∧ r.Looks v l' ∧ (AtEnd r α c b' l' H v ∧ HalfHolds r α c b' H v) ∧ Snd w.1.col (plc r α c v) l' ∧ NearMeetsAfterServed r α c b b' e l l' H v := by
  obtain ⟨v, h1, h2, h3, ⟨h4, h5, -⟩ | ⟨-, h4, -⟩⟩ := h
  · exact ⟨v, h1, h2, h3, h4, h5⟩
  · omega

/-- **In an open run `NearMeetsServedLeaves` is `NearMeetsAfterLeaves`.** -/
theorem nearMeetsAfter_leaves {x : ℕ} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsServedLeaves r α c b b' l l' H s x) (hx : x ≤ T₁)
    (hE : r.EpochsBetween (nearMeetsAfterEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsAfterLeaves r α c b b' e l l' H s x T := by
  obtain ⟨v, h1, h2, h3, h4⟩ := h
  have D := O.duo
  have hT := epochs_le hE
  have E := epochs_earlier (by omega : v + 1 ≤ T₁) hE
  have E0 := epochs_earlier (by omega : v ≤ T₁) hE
  unfold nearMeetsAfterEpochs nearMeetsLeftLooks at E E0
  obtain ⟨hu, three⟩ := nearMeetsAfter_three O n8 hB hN hJ (epochs_fewer E (by omega))
  have good : Snd w.1.col (plc r α c v) l' → NearMeetsServedAt r α c b l l' H v → NearMeetsAfterLeaves r α c b b' e l l' H s x T := fun hS k =>
    ⟨v, h1, h2, h3, .inl ⟨hS, nearMeetsAfter_served O n8 hB hN hJ k (epochs_fewer E0 (by omega)) (epochs_fewer E0 (by omega)), fun A F => nearMeetsAfter_jammed O n8 hB hN hJ A F (epochs_fewer E0 (by omega))⟩⟩
  rcases h4 with ⟨hS, k⟩ | A
  · exact good hS k
  by_cases hF : Snd w.1.col (plc r α c v) l' → ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) X
  · refine ⟨v, h1, h2, h3, .inr ⟨A, three A.1, ?_⟩⟩
    exact (nearMeetsAfter_apart O n8 hB hN hJ hu h2 h3.1 h3.2 A hF (epochs_fewer E (by omega)) (epochs_fewer E (by omega))).imp
      (fun F => ⟨F, nearMeetsAfter_jammed O n8 hB hN hJ A.1 F (epochs_fewer E (by omega))⟩) id
  · obtain ⟨hS, no⟩ := Classical.not_imp.1 hF
    exact good hS (nearMeetsServed_at O (by omega) h3.1 hS no)

/-! ## 4. The residual of case B -/

/-- **What is left of `NearMeetsServedOut`**, looking on up to `T`: the same; the followers have two colours or more; leaders that are `Apart` need three colours in all, and from every state up to `T₁` with neither of them inside a `Jammed` state comes; and `l'` leaves its end only as in
`NearMeetsAfterLeaves`. -/
structure NearMeetsAfterOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t T₁ T : ℕ) : Prop where
  served : NearMeetsServedOut r α c b b' l l' X t T₁
  hues : Hues r α c
  three : Apart r α c l l' → 3 ≤ (palette w.1.col).card
  free : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ Y u, s ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' Y u
  rests : ∀ H s x, s ≤ x → x ≤ T₁ → AtEnd r α c b' l' H s → HalfHolds r α c b' H s → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsAfterLeaves r α c b b' e l l' H s x T

/-- **What this is with exactly two colours**: the leaders are not `Apart`, and `l'` leaves its end only by a service view with `NearMeetsAfterServed`. -/
theorem NearMeetsAfterOut.two (h : NearMeetsAfterOut r α c b b' e l l' X t T₁ T) (hκ : (palette w.1.col).card = 2) : ¬ Apart r α c l l' ∧
    ∀ H s x, s ≤ x → x ≤ T₁ → AtEnd r α c b' l' H s → HalfHolds r α c b' H s → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨
      ∃ v, (s ≤ v ∧ v < x) ∧ r.Looks v l' ∧ (AtEnd r α c b' l' H v ∧ HalfHolds r α c b' H v) ∧ Snd w.1.col (plc r α c v) l' ∧ NearMeetsAfterServed r α c b b' e l l' H v :=
  ⟨two_not_apart hκ h.hues, fun H s x h1 h2 h3 h4 => (h.rests H s x h1 h2 h3 h4).imp id fun k => k.two hκ⟩

/-- `NearMeetsServedOut` up to `T₁` in a run that is open for `nearMeetsAfterEpochs` more: `NearMeetsAfterOut`. -/
theorem nearMeetsAfter_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsServedOut r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (nearMeetsAfterEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsAfterOut r α c b b' e l l' X t T₁ T := by
  obtain ⟨hu, three⟩ := nearMeetsAfter_three O n8 hB hN hJ (epochs_fewer hE (by unfold nearMeetsAfterEpochs; omega))
  exact ⟨h, hu, three, fun s hs A F => nearMeetsAfter_jammed O n8 hB hN hJ A F (epochs_earlier hs (epochs_fewer hE (by unfold nearMeetsAfterEpochs; omega))),
    fun H s x h1 h2 h3 h4 => (h.rests H s x h1 h2 h3 h4).imp id fun k => nearMeetsAfter_leaves O n8 hB hN hJ k h2 hE⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsAfterOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsAfter_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsAfterEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsAfterOut r α c b b' e l l' X t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsServed_over_or_out D n8 hF hB hN hJ K st first hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) home home' R h).imp id fun h => nearMeetsAfter_out_of O n8 hB hN hJ h hE₂

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsAfterOut`, or `InLess` as it is. -/
def NearMeetsAfterHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsAfterOut r α c b b' e l l' X t T₁ T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsAfterHome` is contained in `NearMeetsServedHome`.** -/
theorem NearMeetsAfterHome.nearMeetsServedHome (h : NearMeetsAfterHome r α c b b' e l l' t T₁ T) : NearMeetsServedHome r α c b b' l l' t T₁ := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => h.served) id⟩

/-- `NearMeetsServedHome` up to `T₁` in a run that is open for `nearMeetsAfterEpochs` more: `NearMeetsAfterHome`. -/
theorem nearMeetsAfter_home_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsServedHome r α c b b' l l' t T₁)
    (hE : r.EpochsBetween (nearMeetsAfterEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsAfterHome r α c b b' e l l' t T₁ T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => nearMeetsAfter_out_of O n8 hB hN hJ h hE) id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsAfterHome` for one of the leaders. -/
theorem nearMeetsAfter_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsAfterEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsAfterHome r α c b b' e l l' t T₁ T ∨ NearMeetsAfterHome r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsServed_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _))).imp id
    (.imp (fun h => nearMeetsAfter_home_of O n8 hB hN hJ h hE₂) fun h => nearMeetsAfter_home_of O.symm n8 hB.symm hN hJ h hE₂)

end SevenLastHomeOutMeetsAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
