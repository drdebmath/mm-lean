module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsColours

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: no `Halt` state once `l'` has been at its end for four epochs

Hub task 8161, after 8145 (`SevenLastHomeOutMeetsColours.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  Item (1), the state `NearMeetsColoursHalt` of 8145: **it does not occur if four epochs are over since `l'` came to its end**; 8145 asks for two epochs, and a `Halt` state before four are over stays open.
Items (2) to (5) are not touched.

`l'` rests at its end `(b', H)` (`AtEnd`), and its half holds `H` (`HalfHolds`), from `s` on.  `Apart`: the leaders have one colour, and no follower has it.  *Inside*: with a negative distance `offs` outside the base column.  `Free`: neither leader is inside, place and target.
*Stand*: the half of `l'` holds `H` and `l'` is `Beneath` its home line (`NearMeetsColoursStand`).  `Halt`: `l'` looks with a final view from its base column, and `l` is on its base column, not above `H`, with its target strictly inside.

## Results

1. **`nearMeetsHalt_none`**: *Stand* holds from `s` to `u`, `l'` was at `(b', H)` all the time up to its last visit there, and four epochs are over from `s` to `u`.  Then the state at `u` is not `NearMeetsColoursHalt`.
2. **`nearMeetsHalt_apart`**: `l'` leaves its end at `v`, the leaders `Apart`, four epochs after it came there.  Then a `Jammed` state (7979) comes in time.
3. **`nearMeetsHalt_early`**: the same after two epochs; then a `Jammed` state comes in time, or a `Halt` state **before four epochs are over since `s`**.
4. **The residual** (`nearMeetsHalt_over_or_out`, and `nearMeetsHalt_over_or_home` for case B with both leaders home), with the same epochs as in 8145: over in time, or `NearMeetsHaltOut`: `NearMeetsColoursOut` (a field), and `l'` leaves its end only as in **`NearMeetsHaltLeaves`**, with result 3.
   It is contained in the one of 8145.  What it takes out, `Halt` states four epochs or more after `s` with no `Jammed` state, does not occur in an open run.

## Why

`X` is the height under which `H` is the row of `g`; `g` rests on `H`.

* **At `Halt`** `l` is on its base column below `X` and no follower has its colour, so in the final view of `l'` all followers are exactly on their rows under `X` (`nearMeetsHalt_rows`).
* **The target of `l` inside** is from its last look, at `v`.  This was a view of a service on `H`, from `(b, H)`, with `l'` at `(b', H)`; so all followers were on `H` or on their rows under `H`, and `l` stays at `(b, H)` (`nearMeetsHalt_from`).
* **From `v` to `Halt`** no look sends a follower to its row under `X` (`nearMeetsHalt_foll`): it does not move, or it takes the colour of the leaders for its own and stays by the row of this colour.  So the followers get there by the targets they had at `v`, and these are at most `1/2` above the place.
  Hence at `v` **all** followers were on `H`, and one, `f`, of another colour than `g`, had a target at least `1` below `H` (`nearMeetsHalt_high`).
* **`f` got it at a look before `v`**, with `l` strictly inside and strictly below `H` (`nearMeetsHalt_gate`).  From there `l` must come up to `(b, H)`.  A homecoming or a bad view does not raise it.  A final view does not occur, since `f` and `g` are both on `H` with two colours.
  A service view raises it only if a follower of its half is on its own row under `H` (`nearMeetsHalt_lead`); but such a follower does not come back to `H` (`nearMeetsHalt_low`).
* **Four epochs**: one after which the old targets are bounded (`nearMeetsColours_pend`), and one each for a look of `l`, a look of `f` and the last look of `l`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Frame* is `hF : IsFrame` at the start.  *Hues* is `hu : Hues` (followers of two colours); *Apart* is `A : Apart`; *Trio* is `C : Trio r α c b' g k q`; *Before* is `t ≤ T`, `u ≤ T` or `v ≤ T`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Leaving* is `hl` (`l'` looks at `v`), `S : HalfHolds` at `s`, `stay` (`AtEnd` from `s` to `v`), `A : NearMeetsServedApart` at `v`, `hv : v + 1 ≤ T₁`, `hE` (`nearMeetsColoursOutEpochs` from `v + 1` to `T₁`), `hE₁`, `hE₂` (`rowsEpochs`, `jarredEpochs` from `T₁` to `T`).
*Epochs* is `hE₁` (`nearMeetsLeftAll` epochs from `t` to `T₁`) and `hE₂` (`nearMeetsColoursEpochs` from `T₁` to `T`).  *At g* is `hg` (`g` is a follower) and `gH` (it is at the height `H`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsHalt_none`** | Open, Eight, Before, Trio, `S` (Stand from `s` to `u`), `back` (if `l'` is at `(b', H)` at a time up to `u`, it was there at all times from `s` to then), `E` (four epochs from `s` to `u`) | PROVED: not `NearMeetsColoursHalt` at `u` |
| **`nearMeetsHalt_apart`** | Open, Eight, Low, Hues, Leaving, `E` (four epochs from `s` to `v`) | PROVED: a `Jammed` state from `v` on up to `T` |
| **`nearMeetsHalt_early`** | the same with two epochs from `s` to `v` | PROVED: the same, or `Halt` at some `u` from `v` to `T₁`, with fewer than four epochs from `s` to `u` |
| `nearMeetsHalt_sunk` | Open, Eight, Low, Apart, Hues, Trio, `S` (Stand from `s` to `v`), `stay` (`l'` at `(b', H)` from `s` to `v`), `E` (two epochs), `low` (the target of `l'` at `v` is `Below`), `hE` (`nearMeetsColoursOutEpochs` from `v` to `T₁`), `hE₁` (`rowsEpochs` from `T₁` to `T`) | PROVED: `Free`, or `Halt` with fewer than four epochs since `s`, at some time from `v` to `T₁` |
| `nearMeetsHalt_run` | Open, Eight, Low, Apart, Hues, Trio, `S`, `E`, `low` as before, `hx : x ≤ T₁`, `hE₁`, `no` (neither `Free` nor `Halt` from `v` on before `x`) | PROVED: up to `x` Stand holds, the target of `l'` is `Below`, and `l'` has not moved since `v` or is `Below` |
| **`nearMeetsHalt_over_or_home`** | Duo, Eight, Frame, Low, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Epochs | PROVED: over up to `T`, or `NearMeetsHaltHome` for one of the two leaders |
| **`nearMeetsHalt_over_or_out`** | Duo, Eight, Frame, Low, Rooted, Epochs, Home, Read, `h : OutLeft` | PROVED: over up to `T`, or `NearMeetsHaltOut` |
| `nearMeetsHalt_out_of`, `nearMeetsHalt_home_of` | Open, Eight, Low, `h` (`NearMeetsColoursOut`, `NearMeetsColoursHome`), `hE` (`nearMeetsColoursEpochs` from `T₁` to `T`) | PROVED: `NearMeetsHaltOut`, `NearMeetsHaltHome` |
| `nearMeetsHalt_leaves` | Open, Eight, Low, Hues, `hx : x ≤ T₁`, `k : NearMeetsColoursLeaves` before `x`, `hE` as before | PROVED: `NearMeetsHaltLeaves` |
| `NearMeetsHaltOut.colours` (a field); `NearMeetsHaltHome.nearMeetsColoursHome`, `NearMeetsHaltLeaves.nearMeetsColoursLeaves` | the residual `h` | PROVED: the one of 8145 |
| `NearMeetsHaltLeaves.jammed` | `h : NearMeetsHaltLeaves` | PROVED: after four epochs, leaders that leave `Apart` give a `Jammed` state |
| `nearMeetsHalt_from` | Open, Before, `vu : v < u`, Trio, Stand at `v`, `hl` (`l` looks at `v`), `last` (and not again before `u`), `hb`, `aim` (at `u` it is on its base column, its target strictly inside) | PROVED: `l` at `(b, H)` from `v` to `u`; `l'` at `(b', H)` and all followers on `H` or on their rows under `H` at `v` |
| `nearMeetsHalt_high` | Open, Before, `vu : v ≤ u`, Apart, `hg`, `W` (from `v` to `u`: `g` at `H`, `l'` not inside, `l` at `(b, H)`), `hi`, `gi` (a follower `i ≠ g`), `hv` (at `v` it is on `H` or on its row under `H`), `P : NearMeetsColoursPend` at `v`, `hu` (at `u` it is on its row under `X`) | PROVED: at `v` it is on `H`, and its target is at most `H - 1` if its colour is not that of `g` |
| `nearMeetsHalt_low` | Open, Before, Apart, `hg`, `W` (from `s` to `v`: `g` at `H`, `l'` at `(b', H)`), `hi`, `gi`, `h` (at `s` place and target are at most `H - 3/4`), `sv : s ≤ v` | PROVED: the same at `v` |
| `nearMeetsHalt_rows` | Duo, Apart, `hI` (a final view of `l'` under `X`), `hb`, `hb'` (both leaders on their base columns), `hX` (`l` is not at the height `X`), `hf` (a follower) | PROVED: it is exactly on its row |
| `nearMeetsHalt_lead` | Duo, At g, `h` (`l'` at `(b', H)`), `hl` (`l` looks), `no` (no follower of its half is on its row under `H`), `hF` (a good view is not one of a final phase) | PROVED: its new target is not above its place |
| `nearMeetsHalt_gate` | Open, Before, Eight, Stand, `hg`, `z` (`l` strictly inside), `h` (`l'` at `(b', H)`), `hi`, `gi`, `hl` (a follower `i ≠ g` looks), `mv` (and gets a target at another height) | PROVED: `l` is strictly below `H`, the follower not above `H` |
| `nearMeetsHalt_sink` | Open, Before, `hi`, `z` (`l` strictly inside), `h` (`l'` on its base column), `hl` (the follower looks) | PROVED: its new target is not above its place |
| `nearMeetsHalt_foll` | Open, Before, Apart, At g, `hi`, `gi`, `z`, `z'` (neither leader is inside), `hl` (a follower `i ≠ g` looks) | PROVED: its height does not change, or place and target are within `1/4` of the row of the colour of the leaders under `X` |
| `nearMeetsHalt_reads` | Duo, Apart, At g, `gi`, `V : Views`, `b0`, `b1`, `hz`, `hσ`, `hs` (the shape of the new target, as `look_half` gives it) | PROVED: the same |
| `nearMeetsHalt_leg` | Duo, `st : s ≤ t`, `no` (the robot does not look from `s` on before `t`) | PROVED: the same target, a part of the way |
| `nearMeetsHalt_part` | `hb : b ≠ 0`, `hp : Beneath`, `hz : Below`, `b0`, `b1` (`0 < β ≤ 1`) | PROVED: geometry |
| `nearMeetsHaltBand`, `NearMeetsHaltLeaves`, `NearMeetsHaltOut`, `NearMeetsHaltHome` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.  The accepted files are not changed.

**Not covered.**

* **Item (1), `Halt` before four epochs are over since `s`**, with `l'` leaving after two or more: neither excluded nor reached by a run.  The proof needs the first epoch to bound the old targets, and the second for a look of `l` after that; an older upward target of a follower of the half of `l` is not excluded there.
* **`Jammed`**, with the leaders `Apart` and three colours or more: not shown to be over in time.  Its later reductions (7998, 8022, 8042, 8061, 8081, 8100) are not joined, because of the bound on the imports.
* **Item (2), `NearMeetsAfterServed` with three colours or more**: nothing new; not shown to be over in time, and no admitted run is given.
* **Item (3), the same with two colours** and a state that is not `Strayed` with `Kin`: nothing new.  Open are, as in 8145: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; one above the place, or less than `1/2` below it, or `3/2` or more; the leader of its half has its colour; `Kin` fails;
  the leader `l` with a way that is no `RightLead`, but for the target `Below` its line while its half holds `H`.
* **Item (4), `l'` leaves its end before two epochs are over**: all is as in 8145, and before one epoch as in 8130.  That `l'` rests at its end for ever is open too.  A homecoming on `H` seen from the end is part of that case.
* **Item (5), `n = 8` with an old target at `t`** (`NearMeetsViewOld`) without `HalfHolds` at `σ`: nothing new; `LowReads` is not excluded there.
* **`NearMeetsEnd`**, `l'` going straight down: only up to the `Jammed` state of 8130.  It is not known whether `NearMeetsServedAt` or `NearMeetsAfterServed` arises at `NearMeetsCome`.
* The later reductions of `HalfAway` beyond `Strayed`, of `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** are taken over as they are.
* **Strictness is not proved**: the new residuals are contained in the old ones, and what they take out does not occur in an open run; but no run is given that has the old residual and not the new one.
* `NearMeetsHaltLeaves` names the time from `s` to `v` and later states, and it keeps all of `NearMeetsAfterLeaves`; so `NearMeetsHaltOut` as a whole is not a condition on one state.  A `Halt` state is recorded there up to `T`; that fewer than four epochs are over since `s` bounds its time too.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsHaltHome` is stated for one only.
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

namespace SevenLastHomeOutMeetsHalt

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base sig_point)
open SevenReturns (offs_mix offs_inj)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (seenBy mem_seenBy)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutBack (look_out look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalf (Free rest_after)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutStale (half_or own_at)
open SevenLastHomeOutAjar (rowsEpochs jarredEpochs climbMoves)
open SevenLastHomeOutJarred (Jammed)
open SevenLastHomeOutNearMeetsLeft (nearMeetsLeftAll)
open SevenLastHomeOutMeetsServed
open SevenLastHomeOutMeetsAfter
open SevenLastHomeOutMeetsColours

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g k q i p : Fin w.1.n}
  {s t u v x T T₁ N J : ℕ} {H B X β y : ℝ} {a : Fin w.1.m}

/-! ## 1. Looks of followers -/

/-- The row of the colour of the leader `l` under the height under which `H` is the row of `g`. -/
def nearMeetsHaltBand (w : SepWorld) (l g : Fin w.1.n) (H : ℝ) : ℝ := rowOf w.1.col (nearMeetsColoursTop w g H) l

/-- **What a follower `i ≠ g` reads while `g` is at `H`, the leaders `Apart`**: it does not move, or it takes the colour of the leaders for its own and stays within `1/4` of the row of this colour. -/
theorem nearMeetsHalt_reads (A : Apart r α c l l') (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (gi : i ≠ g)
    (V : SevenLastFalls.Views w.1.col (plc r α c t) i a X) {β σ : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : y = (plc r α c t i).2 + β * (row X (rk (palette w.1.col) a) + σ - (plc r α c t i).2)) (hσ : |σ| ≤ 1 / 4)
    (hs : σ ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a) :
    y = (plc r α c t i).2 ∨ (|(plc r α c t i).2 - nearMeetsHaltBand w l g H| ≤ 1 / 4 ∧ |y - nearMeetsHaltBand w l g H| ≤ 1 / 4) := by
  have lead : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = w.1.col l := fun hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, A.1.symm]
  by_cases ha : a = w.1.col l
  · right
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h
      obtain ⟨β, p, hp, h1, -⟩ := (V.others g gi.symm (D.inner t hg).foll).2 h
      exact A.2 g hg (h1.symm.trans (lead hp))
    have eX : X = nearMeetsColoursTop w g H := nearMeetsColours_top_eq (by unfold gap rowOf at g0; linarith)
    have e1 : row X (rk (palette w.1.col) a) = nearMeetsHaltBand w l g H := by unfold nearMeetsHaltBand rowOf; rw [← eX, ha]
    have h1 := V.own.1
    rw [e1] at h1 hz
    refine ⟨h1, ?_⟩
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 hσ
    rw [hz]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [nearMeetsColours_mix' (y := nearMeetsHaltBand w l g H - 1 / 4) (u := (plc r α c t i).2) (v := nearMeetsHaltBand w l g H + σ) (by linarith) (by linarith) b0 b1]
    · linarith [nearMeetsColours_mix (y := nearMeetsHaltBand w l g H + 1 / 4) (u := (plc r α c t i).2) (v := nearMeetsHaltBand w l g H + σ) (by linarith) (by linarith) b0 b1]
  · left
    have h1 : (plc r α c t i).2 - row X (rk (palette w.1.col) a) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, h1, -⟩ := V.own.2 h
      exact ha (h1.symm.trans (lead hp))
    have h2 : σ = 0 := by
      by_contra h
      obtain ⟨β, p, hp, h1⟩ := hs h
      exact ha (h1.symm.trans (lead hp))
    rw [hz, h2]; linear_combination (-β) * h1

/-- **A look of a follower `i ≠ g` while neither leader is inside.** -/
theorem nearMeetsHalt_foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (hi : Fo r α c i) (gi : i ≠ g)
    (z : 0 ≤ offs b (plc r α c t l).1) (z' : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (|(plc r α c t i).2 - nearMeetsHaltBand w l g H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - nearMeetsHaltBand w l g H| ≤ 1 / 4) := by
  have D := O.duo
  rcases half_or D hi with hb | hb
  · rcases look_half O.symm ht z hi hb.2 hl with h | ⟨a, X, V, β, σ, b0, b1, ez, h1, h2⟩
    · exact .inl (by rw [h])
    · exact nearMeetsHalt_reads A D hg gH gi V b0 b1 ez h1 fun h => by obtain ⟨β, p, h3, h4, -⟩ := h2 h; exact ⟨β, p, h3, h4⟩
  · rcases look_half O ht z' hi hb.2 hl with h | ⟨a, X, V, β, σ, b0, b1, ez, h1, h2⟩
    · exact .inl (by rw [h])
    · exact nearMeetsHalt_reads A D hg gH gi V b0 b1 ez h1 fun h => by obtain ⟨β, p, h3, h4, -⟩ := h2 h; exact ⟨β, p, h3, h4⟩

/-- **A look of a follower while `l` is strictly inside and `l'` is not**: no new target is above the place. -/
theorem nearMeetsHalt_sink (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) (z : offs b (plc r α c t l).1 < 0) (h : (plc r α c t l').1 = b') (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
  have D := O.duo
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [h]; exact offs_base D.b0'
  rcases SevenSeenService.foll_look (SevenLastMono.team_in D z.le z'.le) (O.no_wait ht) (SevenLastHomeOutAjar.snd_no_home D z.le z'.le) (D.inner t hi).foll (D.look hl).2.2 with
    h1 | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, -, -, z1, z2⟩
  · rw [h1]
  · exact absurd z (by rw [home b l (D.lead t), offs_base D.b0]; exact lt_irrefl _)
  · exact z2

/-- **A follower that moves while `l` is strictly inside and `l'` at the end `(b', H)`**: `l` is strictly below `H`, and the follower is not above `H`. -/
theorem nearMeetsHalt_gate (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (S : NearMeetsColoursStand r α c b' H g k q l' t) (hg : Fo r α c g)
    (z : offs b (plc r α c t l).1 < 0) (h : plc r α c t l' = (b', H)) (hi : Fo r α c i) (gi : i ≠ g) (hl : r.Looks t i) (mv : (tgt r α c (t + 1) i).2 ≠ (plc r α c t i).2) :
    (plc r α c t l).2 < H ∧ (plc r α c t i).2 ≤ H := by
  have D := O.duo
  have hi' := D.inner t hi
  have low : (plc r α c t l).2 ≤ H := not_lt.1 fun up => mv (nearMeetsColours_still O ht n8 S z up hi hl)
  have home' : (plc r α c t l').1 = b' := by rw [h]
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  have tm := SevenLastMono.team_in D z.le z'.le
  have off : (plc r α c t l).1 ≠ b := fun k => by rw [k, offs_base D.b0] at z; exact lt_irrefl _ z
  obtain ⟨-, -, Q, σ, γ, zz, -, hQ, hst, -, -, ez, -⟩ := D.look hl
  by_cases hG : Gate w.1.n (palette w.1.col) Q (plc r α c t i).1
  swap
  · rcases SevenCalls.closed_rule hG hQ hst hi' with rfl | ⟨h, hW', -⟩
    · exact absurd (by rw [ez, SevenSpan.way_self (plc r α c t i) γ]) mv
    · exact absurd ⟨h, hW'⟩ (O.no_wait ht)
  obtain ⟨S', hV, ⟨-, Y, hX⟩, hP⟩ := SevenPoor.gate_shows hQ hG
  rcases hX with hX | hX
  swap
  · -- a final phase: `l` would be above `H`
    exfalso
    have R := SevenRowsNear.sig_right D.b0 hV hX (D.lead t) z
    obtain ⟨v1, -⟩ := SevenPoor.view_half D.b0 (D.lead t) z hV (Or.inr hX)
    obtain ⟨a, ha, ha'⟩ := hV.all g
    rw [ha' (D.inner t hg) gi.symm] at ha
    have h2 : (plc r α c t g).2 - (plc r α c t i).2 = row Y _ := R _ ha (D.inner t hg).foll
    rw [S.1.1.1] at h2
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have := (abs_le.1 v1).1
    unfold row at h2
    have h2 : H - (plc r α c t i).2 = Y - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := by linarith
    linarith
  -- a service: its level is `H`
  obtain ⟨a', ha', -⟩ := hV.all l'
  have eY : Y = H - (plc r α c t i).2 := by
    rcases hX.2.2 b' (D.lead' t).1 _ ha' (D.lead' t).2 with h1 | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · have h1 : (plc r α c t l').2 - (plc r α c t i).2 = Y := congrArg Prod.snd h1
      rw [h] at h1; exact h1.symm
    · have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' Y q).1 - b') := e1
      have e2 : (plc r α c t l').2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) b' Y q).2 - Y) := e2
      rw [home', sub_self] at e1
      rcases mul_eq_zero.1 e1.symm with h1 | h1
      · rw [h1, zero_mul, h] at e2; linarith
      · obtain ⟨j, ej, -⟩ := hV.back q hq
        refine absurd (sub_eq_zero.1 h1) (SevenMixed.sig_off (D.lead' t).1 ?_ ho hf (rk_pos (hP q hq)) (rk_le _ _))
        rw [ej] at hf ⊢
        exact tm.onCol hf
  constructor
  · obtain ⟨a, ha, -⟩ := hV.all l
    rcases hX.2.2 b (D.lead t).1 _ ha (D.lead t).2 with h1 | ⟨q', hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
    · exact absurd (congrArg Prod.fst h1) off
    obtain ⟨j, ej, -⟩ := hV.back q' hq
    have ej1 : q'.1.1 = (plc r α c t j).1 := by rw [ej]
    rw [ej1] at hf ho
    obtain ⟨-, a2, -, -⟩ := sig_point (Ξ := Y) D.n5 D.even (D.lead t).1 (tm.onCol hf) ho hf (rk_pos (hP q' hq)) (rk_le (palette w.1.col) q'.2)
    have es : sigOf w.1.n (palette w.1.col) b Y q' = sig w.1.n (palette w.1.col).card b Y (plc r α c t j).1 (rk (palette w.1.col) q'.2) := by unfold sigOf; rw [ej1]
    have e1 : (plc r α c t l).1 - b = s * ((sigOf w.1.n (palette w.1.col) b Y q').1 - b) := e1
    have e2 : (plc r α c t l).2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) b Y q').2 - Y) := e2
    rw [← es] at a2
    have s2 : 0 < s := s0.lt_of_ne fun h1 => off (by rw [← h1, zero_mul] at e1; linarith)
    linarith [mul_pos s2 (sub_pos.2 a2)]
  · obtain ⟨a, ha, -⟩ := hV.all i
    have r0 : ∀ j : ℕ, row Y j ≤ Y := fun j => by unfold row; have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith
    rcases hX.2.1 _ ha hi'.foll with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
    · have h1 : (plc r α c t i).2 - (plc r α c t i).2 = Y := h1
      linarith
    · have h1 : (plc r α c t i).2 - (plc r α c t i).2 = row Y _ := h1
      linarith [r0 (rk (palette w.1.col) a)]
    · have h1 : (plc r α c t i).2 - (plc r α c t i).2 < Y := h1
      linarith

/-! ## 2. Looks of `l` -/

/-- **A look of `l` while `l'` is at the end `(b', H)`, with no final view and no follower of its half on its own row under `H`**: its new target is not above its place. -/
theorem nearMeetsHalt_lead (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h : plc r α c t l' = (b', H)) (hl : r.Looks t l)
    (no : ∀ f, InHalf r α c b f → (plc r α c t f).2 ≠ rowOf w.1.col H f)
    (hF : Snd w.1.col (plc r α c t) l → ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X) : (tgt r α c (t + 1) l).2 ≤ (plc r α c t l).2 := by
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨Y, hY⟩ := hH
    obtain ⟨h1, h2⟩ := look_home D.symm hl hY
    linarith [h1.2, (hY.2.1 b l (D.lead t)).2]
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
  swap
  · exact absurd ⟨a, ha, X, hI⟩ (hF hS)
  have eX : X = H := by
    obtain ⟨h1, -⟩ := nearMeetsColours_top D tm hg gH (D.lead t) hI (by rw [h])
    rw [h] at h1; exact h1.symm
  subst eX
  obtain ⟨S', -⟩ := SevenSeenService.lead_look tm (D.lead t) (D.look hl).2.2 hI (hF hS)
  obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -, h2⟩ := S'.lead b l (D.lead t)
  rw [Function.update_self] at ey
  have hff := nearMeetsServed_fo D tm hf
  have hb : InHalf r α c b f := ⟨hff, by rw [← D.column t hff]; exact ho⟩
  obtain ⟨-, p2, -⟩ := SevenLastHomeOutStale.sig_facts (H := X) D hb
  rw [← SevenLastHomeOutStale.sig_eq D hff (t := t)] at p2
  have h3 : s ≤ s' := not_lt.1 fun h => no f hb (h2 h)
  rw [ey, ex]
  show X + s' * (_ - X) ≤ X + s * (_ - X)
  linarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 p2.le)]

/-- **A final view of `l'` with `l` on its base column, but not at the level `X`, the leaders `Apart`**: all followers are exactly on their rows. -/
theorem nearMeetsHalt_rows (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X)
    (hb : (plc r α c t l).1 = b) (hb' : (plc r α c t l').1 = b') (hX : (plc r α c t l).2 ≠ X) (hf : Fo r α c f) : (plc r α c t f).2 = rowOf w.1.col X f := by
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [h]; exact (D.lead' t).2))
  have nl : ∀ {i}, Fo r α c i → i ≠ l' := fun hi h => D.inner t hi b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  have tm := SevenLastMono.team_in D (by rw [hb]; exact (offs_base D.b0).le) (by rw [hb']; exact (offs_base D.b0').le)
  have key : ∀ q ∈ seenBy w.1.col (plc r α c t) l' a, Foll w.1.n q.1.1 → q.2 ≠ w.1.col l := by
    intro q hq hf h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj := nearMeetsServed_fo D tm hf
    rw [ite_eq_right (nl hj)] at h
    exact A.2 j hj h
  rcases hI.2 b (D.lead t).1 _ (mem_seenBy ll) (D.lead t).2 with ⟨⟨q, h1, h2, h3⟩, -⟩ | h | ⟨-, -, -, q, h1, h2, h3, -⟩ | ⟨h, -⟩
  · exact absurd h3 (key q h1 h2)
  · exact absurd (congrArg Prod.snd h) hX
  · exact absurd h3 (key q h1 h2)
  · exact h _ (mem_seenBy (nl hf)) (D.inner t hf).foll

/-! ## 3. `Halt` after four epochs -/

/-- **While a robot does not look** it keeps its target and goes a part of its way. -/
theorem nearMeetsHalt_leg (D : Duo r α c e b b' l l') (st : s ≤ t) (no : ∀ τ, s ≤ τ → τ < t → ¬ r.Looks τ i) :
    tgt r α c t i = tgt r α c s i ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t i = partWay (plc r α c s i) (tgt r α c s i) β := by
  induction t, st using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; simp⟩
  | succ t st ih =>
    obtain ⟨h1, β, b0, b1, h2⟩ := ih fun τ a1 a2 => no τ a1 (by omega)
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
    · refine ⟨e2.trans h1, β + γ - β * γ, by nlinarith, by nlinarith, ?_⟩
      rw [e1, h1, h2]; unfold partWay
      exact Prod.ext (by show _ = _; ring) (by show _ = _; ring)
    · exact absurd hl (no t st (by omega))

/-- **A follower that is `3/4` or more below `H`, place and target, stays there** while `l'` is at its end and `g` at `H`. -/
theorem nearMeetsHalt_low (O : Opn r α c e b b' l l' T) (vT : v ≤ T) (A : Apart r α c l l') (hg : Fo r α c g)
    (W : ∀ t, s ≤ t → t ≤ v → (plc r α c t g).2 = H ∧ plc r α c t l' = (b', H)) (hi : Fo r α c i) (gi : i ≠ g)
    (h : (plc r α c s i).2 ≤ H - 3 / 4 ∧ (tgt r α c s i).2 ≤ H - 3 / 4) (sv : s ≤ v) : (plc r α c v i).2 ≤ H - 3 / 4 ∧ (tgt r α c v i).2 ≤ H - 3 / 4 := by
  have D := O.duo
  induction v, sv using Nat.le_induction with
  | base => exact h
  | succ v sv ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) fun t a1 a2 => W t a1 (by omega)
    obtain ⟨gH, hp⟩ := W v sv (by omega)
    rcases D.one v i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨nearMeetsColours_mix h1 h2 b0 b1, h2⟩
    rw [e1]
    refine ⟨h1, ?_⟩
    rcases lt_or_ge (offs b (plc r α c v l).1) 0 with z | z
    · exact (nearMeetsHalt_sink O (by omega) hi z (by rw [hp]) hl).trans h1
    rcases nearMeetsHalt_foll O (by omega) A hg gH hi gi z (by rw [hp]; exact (offs_base D.b0').ge) hl with h | ⟨h3, h4⟩
    · rw [h]; exact h1
    · have a1 := (abs_le.1 h3).1
      have a2 := (abs_le.1 h4).2
      have : nearMeetsHaltBand w l g H ≤ H - 1 := by
        have e : nearMeetsHaltBand w l g H = H + rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col l) := by
          unfold nearMeetsHaltBand rowOf row nearMeetsColoursTop; ring
        rw [e] at a1 ⊢
        have h5 : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col l) := by linarith
        have h6 : rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h5
        have h7 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h6
        linarith
      linarith

/-- **From a service on `H` with `l` at rest at `(b, H)` to rows under the height under which `H` is the row of `g`**: every follower was on `H`, and one of another colour than `g` had its target at least `1` below. -/
theorem nearMeetsHalt_high (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (vu : v ≤ u) (A : Apart r α c l l') (hg : Fo r α c g)
    (W : ∀ t, v ≤ t → t ≤ u → (plc r α c t g).2 = H ∧ 0 ≤ offs b' (plc r α c t l').1 ∧ plc r α c t l = (b, H)) (hi : Fo r α c i) (gi : i ≠ g)
    (hv : (plc r α c v i).2 = H ∨ (plc r α c v i).2 = rowOf w.1.col H i) (P : NearMeetsColoursPend r α c b H v i)
    (hu : (plc r α c u i).2 = rowOf w.1.col (nearMeetsColoursTop w g H) i) :
    (plc r α c v i).2 = H ∧ (w.1.col i ≠ w.1.col g → (tgt r α c v i).2 ≤ H - 1) := by
  have D := O.duo
  obtain ⟨p, hp⟩ : ∃ p, p = (plc r α c v i).2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (tgt r α c v i).2 := ⟨_, rfl⟩
  have run : ∀ t, v ≤ t → t ≤ u → ((min p y ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ max p y) ∧ (min p y ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ max p y)) ∨
      (|(plc r α c t i).2 - nearMeetsHaltBand w l g H| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - nearMeetsHaltBand w l g H| ≤ 1 / 4) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl (by rw [← hp, ← hy]; exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, min_le_right _ _, le_max_right _ _⟩)
    | succ t ht ih =>
      intro h
      obtain ⟨gH, z', hb⟩ := W t ht (by omega)
      rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine (ih (by omega)).imp (fun ⟨⟨a1, a2⟩, a3, a4⟩ => ⟨⟨nearMeetsColours_mix' a1 a3 b0 b1, nearMeetsColours_mix a2 a4 b0 b1⟩, a3, a4⟩) fun ⟨a1, a2⟩ => ⟨?_, a2⟩
        obtain ⟨a3, a4⟩ := abs_le.1 a1
        obtain ⟨a5, a6⟩ := abs_le.1 a2
        have c1 := nearMeetsColours_mix (y := nearMeetsHaltBand w l g H + 1 / 4) (u := (plc r α c t i).2) (v := (tgt r α c t i).2) (by linarith) (by linarith) b0 b1
        have c2 := nearMeetsColours_mix' (y := nearMeetsHaltBand w l g H - 1 / 4) (u := (plc r α c t i).2) (v := (tgt r α c t i).2) (by linarith) (by linarith) b0 b1
        exact abs_le.2 ⟨by show _ ≤ (plc r α c t i).2 + β * _ - _; linarith, by show (plc r α c t i).2 + β * _ - _ ≤ _; linarith⟩
      · rw [e1]
        rcases nearMeetsHalt_foll O (by omega) A hg gH hi gi (by rw [hb]; exact (offs_base D.b0).ge) z' hl with h | h
        · rw [h]; exact (ih (by omega)).imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩
        · exact .inr h
  have ei : rowOf w.1.col (nearMeetsColoursTop w g H) i = H + rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col i) := by unfold rowOf row nearMeetsColoursTop; ring
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have eq_of : ∀ {f f' : Fin w.1.n}, |(rk (palette w.1.col) (w.1.col f) : ℝ) - rk (palette w.1.col) (w.1.col f')| < 1 → w.1.col f = w.1.col f' := fun {f f'} h => by
    refine rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_
    obtain ⟨a1, a2⟩ := abs_lt.1 h
    have a1 : (rk (palette w.1.col) (w.1.col f') : ℝ) < rk (palette w.1.col) (w.1.col f) + 1 := by linarith
    have a2 : (rk (palette w.1.col) (w.1.col f) : ℝ) < rk (palette w.1.col) (w.1.col f') + 1 := by linarith
    have a1 : rk (palette w.1.col) (w.1.col f') < rk (palette w.1.col) (w.1.col f) + 1 := by exact_mod_cast a1
    have a2 : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col f') + 1 := by exact_mod_cast a2
    omega
  rcases run u vu le_rfl with ⟨⟨a1, a2⟩, -⟩ | ⟨h, -⟩
  swap
  · refine absurd (eq_of (f := i) (f' := l) ?_) (A.2 i hi)
    rw [hu, ei, show nearMeetsHaltBand w l g H = H + rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col l) by unfold nearMeetsHaltBand rowOf row nearMeetsColoursTop; ring] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [hu, ei] at a1 a2
  have P' : |y - p| ≤ 1 / 2 ∨ y ≤ p := by rw [hy, hp]; exact P.imp id fun h => h.2.2
  rw [← hp, ← hy]
  rw [← hp] at hv
  rcases hv with hv | hv
  · refine ⟨hv, fun ne => ?_⟩
    have far : 1 ≤ |(rk (palette w.1.col) (w.1.col i) : ℝ) - rk (palette w.1.col) (w.1.col g)| := not_lt.1 fun h => ne (eq_of h)
    rcases le_total p y with h | h
    · rw [min_eq_left h] at a1; rw [max_eq_right h] at a2
      rcases P' with P' | P'
      · have := (abs_le.1 P').2
        rcases le_abs.1 far with h' | h' <;> linarith
      · rcases le_abs.1 far with h' | h' <;> linarith
    · rw [min_eq_right h] at a1; rw [max_eq_left h] at a2
      rcases le_abs.1 far with h' | h' <;> linarith
  · exfalso
    have : rowOf w.1.col H i = H - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := by unfold rowOf row; ring
    rw [this] at hv
    rcases le_total p y with h | h
    · rw [max_eq_right h] at a2
      rcases P' with P' | P'
      · linarith [(abs_le.1 P').2]
      · linarith
    · rw [max_eq_left h] at a2; linarith

/-- **What the view of `l` at its last look before `Halt` was**: a service on `H`, with both leaders at their ends and every follower on `H` or on its row; and `l` stays at `(b, H)`. -/
theorem nearMeetsHalt_from (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (vu : v < u) (C : Trio r α c b' g k q)
    (S : NearMeetsColoursStand r α c b' H g k q l' v) (hl : r.Looks v l) (last : ∀ j, v < j → j < u → ¬ r.Looks j l) (hb : (plc r α c u l).1 = b) (aim : offs b (tgt r α c u l).1 < 0) :
    (∀ t, v ≤ t → t ≤ u → plc r α c t l = (b, H)) ∧ plc r α c v l' = (b', H) ∧ ∀ f, Fo r α c f → (plc r α c v f).2 = H ∨ (plc r α c v f).2 = rowOf w.1.col H f := by
  have D := O.duo
  have hT := (D.look hl).2.2
  have e0 : plc r α c (v + 1) = plc r α c v := (D.look hl).2.1
  obtain ⟨c1, -⟩ := nearMeetsHalt_leg D (i := l) (show v + 1 ≤ u by omega) fun τ h1 h2 => last τ (by omega) h2
  rw [c1] at aim
  have hS : Snd w.1.col (plc r α c v) l := by
    by_contra hS
    by_cases hH : ∃ H, HomeX (plc r α c v) H
    · obtain ⟨Y, hY⟩ := hH
      exact absurd (look_home D.symm hl hY).1.1.1 (not_le.2 aim)
    · have h1 := (D.symm.bad_mono hl ⟨hH, hS⟩).1
      -- then `l` was inside, and stays there
      have h2 : offs b (plc r α c v l).1 < 0 := not_le.1 fun h => absurd ((le_min (by norm_num) h).trans h1) (not_le.2 aim)
      obtain ⟨-, β, b0, b1, h3⟩ := nearMeetsHalt_leg D (i := l) (show v + 1 ≤ u by omega) fun τ h1 h2 => last τ (by omega) h2
      have h4 : offs b (plc r α c u l).1 = 0 := by rw [hb]; exact offs_base D.b0
      rw [h3, e0] at h4
      have h4 : offs b ((plc r α c v l).1 + β * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1)) = 0 := h4
      rw [offs_mix D.b0] at h4
      rcases b1.lt_or_eq with b1 | rfl
      · nlinarith [mul_pos (sub_pos.2 b1) (neg_pos.2 h2), mul_nonneg b0 (neg_pos.2 aim).le]
      · linarith
  obtain ⟨z, z'⟩ := in_of_snd D hS
  -- `l` stands on its base column from `v` to `u`
  have stand : ∀ t, v + 1 ≤ t → t ≤ u → plc r α c t l = plc r α c v l ∧ offs b (plc r α c v l).1 = 0 := by
    intro t t1 t2
    obtain ⟨h1, β, b0, b1, h2⟩ := nearMeetsHalt_leg D (i := l) t1 fun τ h1 h2 => last τ (by omega) (by omega)
    obtain ⟨-, γ, g0, g1, h3⟩ := nearMeetsHalt_leg D (i := l) t2 fun τ h1 h2 => last τ (by omega) (by omega)
    have h4 : offs b (plc r α c u l).1 = 0 := by rw [hb]; exact offs_base D.b0
    have o1 : offs b (plc r α c t l).1 = offs b (plc r α c v l).1 + β * (offs b (tgt r α c (v + 1) l).1 - offs b (plc r α c v l).1) := by rw [h2, e0]; exact offs_mix D.b0 _ _ _
    have o2 : offs b (plc r α c u l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c (v + 1) l).1 - offs b (plc r α c t l).1) := by rw [h3, h1]; exact offs_mix D.b0 _ _ _
    rw [h4] at o2
    have z1 : offs b (plc r α c t l).1 ≤ 0 := by rw [o1]; exact nearMeetsColours_mix z aim.le b0 b1
    have z2 : offs b (plc r α c t l).1 = 0 := by
      by_contra hne
      have z3 := lt_of_le_of_ne z1 hne
      rcases g1.lt_or_eq with g1 | rfl
      · nlinarith [mul_pos (sub_pos.2 g1) (neg_pos.2 z3), mul_nonneg g0 (neg_pos.2 aim).le]
      · linarith
    rw [z2] at o1
    have k1 := mul_nonneg b0 (neg_pos.2 aim).le
    have k2 := mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 z)
    have b2 : β = 0 := by
      rcases mul_eq_zero.1 (by linarith : β * -offs b (tgt r α c (v + 1) l).1 = 0) with h | h
      · exact h
      · linarith
    refine ⟨?_, by rw [b2] at o1; linarith⟩
    rw [h2, e0, b2]; unfold partWay; simp
  have oz := (stand u (by omega) le_rfl).2
  have h1 : (plc r α c v l).1 = b := offs_inj D.b0 (oz.trans (offs_base D.b0).symm)
  have h1' : (plc r α c v l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.2.1).trans (offs_base D.b0').symm)
  have tm := SevenLastMono.team_in D z z'
  have hg := C.foll.1
  obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
  swap
  · -- a final view keeps `l` on its base column
    exfalso
    have hr := nearMeetsColours_row D C S.1 (D.lead v) hI
    obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead v) hT (SevenLastHomeOutAjar.snd_no_home D z z') (O.no_wait (by omega)) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [SevenLastHomeOld.not_out D.b0 z, SevenLastHomeOld.not_out D.b0' z']) ha hI
      ⟨g, (D.inner v hg).foll, by unfold gap rowOf; rw [S.1.1.1, ← hr, sub_self]⟩
    have h2 : zt.1 = b := by
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
      · exact h
    rw [ez] at aim
    have aim : offs b ((plc r α c v l).1 + γ * (zt.1 - (plc r α c v l).1)) < 0 := aim
    rw [h2, h1, sub_self, mul_zero, add_zero, offs_base D.b0] at aim
    exact lt_irrefl _ aim
  obtain ⟨h2, h3⟩ := nearMeetsColours_top D tm hg S.1.1.1 (D.lead v) hI h1'
  have h4 : (plc r α c v l').2 ≤ H := beneath_le S.2 (by rw [h1']; exact offs_base D.b0')
  obtain rfl : X = H := le_antisymm (by rw [← h2]; exact h4) h3
  have h5 := (SevenLastHomeOutRest.serve_top tm (D.lead v) hI (D.lead v) h1).1
  refine ⟨fun t t1 t2 => ?_, Prod.ext h1' h2, fun f hf => ?_⟩
  · rcases t1.lt_or_eq with t1 | rfl
    · rw [(stand t t1 t2).1]; exact Prod.ext h1 h5
    · exact Prod.ext h1 h5
  · rcases ((SevenSeenService.serve_of tm (D.lead v) hI).1.foll f (D.inner v hf).foll).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
    · exact h
    · exfalso
      obtain ⟨h6, h7⟩ := SevenLastHomeOutAjar.caller_in D h1' hf hp ho hs
      have h8 := (SevenLastHomeOutStale.sig_facts (H := X) D h6).1
      rw [← SevenLastHomeOutStale.sig_eq D hf (t := v), ← h7, h1, offs_base D.b0] at h8
      exact lt_irrefl _ h8

/-- **`Halt` does not occur once four epochs are over** since the half of `b'` holds `H` with `l'` not inside and not above its home line, if `l'` was at its end `(b', H)` all the time up to its last visit there. -/
theorem nearMeetsHalt_none (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (uT : u ≤ T) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) (back : ∀ t t', s ≤ t → t ≤ t' → t' ≤ u → plc r α c t' l' = (b', H) → plc r α c t l' = (b', H))
    (E : r.EpochsBetween 4 s u) : ¬ NearMeetsColoursHalt r α c b b' l l' H u := by
  rintro ⟨A, hu, -, ⟨hb', -⟩, -, ⟨a, ha, X, hI, -⟩, ⟨hb, hbH⟩, aim, -⟩
  have D := O.duo
  have hg := C.foll.1
  obtain ⟨s₁, E₁, E⟩ := epochs_add 1 (b := 3) E
  obtain ⟨s₂, ⟨s₂', E₂, hs₂⟩, E⟩ := epochs_add 1 (b := 2) E
  obtain ⟨s₃, ⟨s₃', E₃, hs₃⟩, ⟨u', E₄, hu'⟩⟩ := epochs_add 1 (b := 1) E
  have hs₂ : s₂' ≤ s₂ := hs₂
  have hs₃ : s₃' ≤ s₃ := hs₃
  have hu' : u' ≤ u := hu'
  have k1 := epochs_le E₁
  -- the last look of `l`
  obtain ⟨v, v1, v2, v3, v4⟩ : ∃ v, s₃ ≤ v ∧ v < u ∧ r.Looks v l ∧ ∀ j, v < j → j < u → ¬ r.Looks j l := by
    obtain ⟨x, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₄ l
    exact SevenLateSignals.last_look ⟨x, x1, by omega, x3⟩
  -- the last look before `v` of a follower
  have lastf : ∀ i, ∃ τ, s₂ ≤ τ ∧ τ < v ∧ r.Looks τ i ∧ ∀ j, τ < j → j < v → ¬ r.Looks j i := fun i => by
    obtain ⟨x, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₃ i
    exact SevenLateSignals.last_look ⟨x, x1, by omega, x3⟩
  have s2v : s₂ ≤ v := by
    obtain ⟨x, x1, x2, -⟩ := lastf l
    omega
  have s12 : s₁ ≤ s₂ := by
    obtain ⟨x, x1, x2, -⟩ := SevenLooseCut.next_look D E₂ l
    omega
  have Su := S u (by omega) le_rfl
  have eX := nearMeetsColours_top_eq (nearMeetsColours_row D C Su.1 (D.lead' u) hI)
  have top := nearMeetsColours_top_ge H g
  have rows : ∀ f, Fo r α c f → (plc r α c u f).2 = rowOf w.1.col (nearMeetsColoursTop w g H) f := fun f hf => by
    rw [← eX]; exact nearMeetsHalt_rows D A hI hb hb' (by linarith) hf
  obtain ⟨atl, endv, places⟩ := nearMeetsHalt_from O uT v2 C (S v (by omega) (by omega)) v3 v4 hb aim
  have W : ∀ t, s ≤ t → t ≤ v → plc r α c t l' = (b', H) := fun t t1 t2 => back t v t1 t2 (by omega) endv
  have pend : ∀ t, s₁ ≤ t → t ≤ v → ∀ f, Fo r α c f → NearMeetsColoursPend r α c b H t f := fun t t1 t2 f hf =>
    nearMeetsColours_pend O (by omega) C (fun τ a1 a2 => ⟨(S τ a1 (by omega)).1, W τ a1 (by omega)⟩) (epochs_later E₁ t1) hf
  have high : ∀ i, Fo r α c i → i ≠ g → (plc r α c v i).2 = H ∧ (w.1.col i ≠ w.1.col g → (tgt r α c v i).2 ≤ H - 1) := fun i hi gi =>
    nearMeetsHalt_high O uT v2.le A hg (fun t t1 t2 => ⟨(S t (by omega) t2).1.1.1, (S t (by omega) t2).2.1, atl t t1 t2⟩) hi gi (places i hi) (pend v (by omega) le_rfl i hi) (rows i hi)
  -- no follower of the half of `l` was on its own row under `H`
  have noRow : ∀ t, s₁ ≤ t → t ≤ v → ∀ f, InHalf r α c b f → (plc r α c t f).2 ≠ rowOf w.1.col H f := by
    intro t t1 t2 f hf h
    have gi : f ≠ g := by
      rintro rfl
      exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩ hf.2 C.own.1)
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
    have h1 : (plc r α c t f).2 ≤ H - 3 / 2 := by rw [h]; unfold rowOf row; linarith
    have h2 : (tgt r α c t f).2 ≤ H - 3 / 4 := by
      rcases pend t t1 t2 f hf.1 with h | ⟨-, -, h⟩
      · linarith [(abs_le.1 h).2]
      · linarith
    have := (nearMeetsHalt_low O (by omega) A hg (fun τ a1 a2 => ⟨(S τ (by omega) (by omega)).1.1.1, W τ (by omega) a2⟩) hf.1 gi ⟨by linarith, h2⟩ t2).1
    linarith [(high f hf.1 gi).1]
  -- a follower of another colour than `g`
  obtain ⟨f, hf, cf⟩ : ∃ f, Fo r α c f ∧ w.1.col f ≠ w.1.col g := by
    obtain ⟨f, f', h1, h2, h3⟩ := hu
    by_cases h : w.1.col f = w.1.col g
    · exact ⟨f', h2, fun h' => h3 (h.trans h'.symm)⟩
    · exact ⟨f, h1, h⟩
  have fg : f ≠ g := fun h => cf (by rw [h])
  obtain ⟨fH, low⟩ := high f hf fg
  have low := low cf
  obtain ⟨τ, t1, t2, t3, t4⟩ := lastf f
  have eτ : plc r α c (τ + 1) = plc r α c τ := (D.look t3).2.1
  have cτ : tgt r α c v f = tgt r α c (τ + 1) f := (nearMeetsHalt_leg D (i := f) (show τ + 1 ≤ v by omega) fun j h1 h2 => t4 j (by omega) h2).1
  -- `f` is not below `H` from `τ` to `v`
  have up : ∀ t, τ + 1 ≤ t → t ≤ v → H ≤ (plc r α c t f).2 := by
    intro t a1 a2
    obtain ⟨-, β, b0, b1, h⟩ := nearMeetsHalt_leg D (i := f) a2 fun j h1 h2 => t4 j (by omega) h2
    obtain ⟨h', -⟩ := nearMeetsHalt_leg D (i := f) a1 fun j h1 h2 => t4 j (by omega) (by omega)
    have h2 : (plc r α c v f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [h]; rfl
    rw [h', ← cτ, fH] at h2
    by_contra h3
    have h3 := not_le.1 h3
    rcases b1.lt_or_eq with b1 | rfl
    · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 h3), mul_nonneg b0 (by linarith : 0 ≤ H - (tgt r α c v f).2)]
    · linarith
  have upτ := up (τ + 1) le_rfl (by omega)
  rw [eτ] at upτ
  have Sτ := S τ (by omega) (by omega)
  have Wτ := W τ (by omega) (by omega)
  rw [cτ] at low
  have z : offs b (plc r α c τ l).1 < 0 := by
    by_contra z
    rcases nearMeetsHalt_foll O (by omega) A hg Sτ.1.1.1 hf fg (not_lt.1 z) Sτ.2.1 t3 with h | ⟨h1, h2⟩
    · linarith
    · linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  obtain ⟨lτ, fτ⟩ := nearMeetsHalt_gate O (by omega) n8 Sτ hg z Wτ hf fg t3 (by linarith)
  have fAt : ∀ t, τ ≤ t → t ≤ v → (plc r α c t f).2 = H := by
    intro t a1 a2
    rcases a1.lt_or_eq with a1 | rfl
    swap
    · exact le_antisymm fτ upτ
    refine le_antisymm ?_ (up t a1 a2)
    obtain ⟨-, β, b0, b1, h⟩ := nearMeetsHalt_leg D (i := f) (show τ + 1 ≤ t from a1) fun j h1 h2 => t4 j (by omega) (by omega)
    rw [h, eτ]; exact nearMeetsColours_mix fτ (by linarith) b0 b1
  -- the last look of `l` before `τ`
  obtain ⟨x, x1, x2, x3, x4⟩ : ∃ x, s₁ ≤ x ∧ x < τ ∧ r.Looks x l ∧ ∀ j, x < j → j < τ → ¬ r.Looks j l := by
    obtain ⟨x, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₂ l
    exact SevenLateSignals.last_look ⟨x, x1, by omega, x3⟩
  have ex : plc r α c (x + 1) = plc r α c x := (D.look x3).2.1
  have Sx := S x (by omega) (by omega)
  have Wx := W x (by omega) (by omega)
  obtain ⟨c1, β, b0, b1, c2⟩ := nearMeetsHalt_leg D (i := l) (show x + 1 ≤ τ by omega) fun j h1 h2 => x4 j (by omega) h2
  rw [ex] at c2
  have c3 : (plc r α c τ l).2 = (plc r α c x l).2 + β * ((tgt r α c (x + 1) l).2 - (plc r α c x l).2) := by rw [c2]; rfl
  have c4 : offs b (plc r α c τ l).1 = offs b (plc r α c x l).1 + β * (offs b (tgt r α c (x + 1) l).1 - offs b (plc r α c x l).1) := by rw [c2]; exact offs_mix D.b0 _ _ _
  have noF : Snd w.1.col (plc r α c x) l → ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c x) l a) X := by
    rintro hS ⟨a, ha, Y, hI⟩
    obtain ⟨y, y'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D y y'
    have hr := nearMeetsColours_row D C Sx.1 (D.lead x) hI
    have eY := nearMeetsColours_top_eq hr
    obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead x) (D.look x3).2.2 (SevenLastHomeOutAjar.snd_no_home D y y') (O.no_wait (by omega)) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [SevenLastHomeOld.not_out D.b0 y, SevenLastHomeOld.not_out D.b0' y']) ha hI
      ⟨g, (D.inner x hg).foll, by unfold gap rowOf; rw [Sx.1.1.1, ← hr, sub_self]⟩
    rcases y.lt_or_eq with y | y
    · have off : (plc r α c x l).1 ≠ b := fun k => by rw [k, offs_base D.b0] at y; exact lt_irrefl _ y
      obtain ⟨-, d, hd, bx⟩ := nearMeetsColours_inside D tm (D.lead x) hI y
      obtain ⟨-, -, p3, -⟩ := SevenLastHomeOutStale.sig_facts (H := Y) D hd
      change Y - 1 / 3 ≤ (SevenLastHomeOutAjar.Pt r α c b Y d).2 at p3
      have b2 := bx.2.1
      have b3 := bx.2.2
      have hz : zt = (b, Y) := by
        rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h off
      have h1 : (tgt r α c (x + 1) l).2 = (plc r α c x l).2 + γ * (Y - (plc r α c x l).2) := by rw [ez, hz]; rfl
      have h2 : Y - 1 / 3 ≤ (tgt r α c (x + 1) l).2 := by rw [h1]; exact nearMeetsColours_mix' (by linarith) (by linarith) g0 g1
      have h3 : Y - 1 / 3 ≤ (plc r α c τ l).2 := by rw [c3]; exact nearMeetsColours_mix' (by linarith) h2 b0 b1
      linarith
    · have hbx : (plc r α c x l).1 = b := offs_inj D.b0 (y.trans (offs_base D.b0).symm)
      have h2 : zt.1 = b := by
        rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      have h3 : offs b (tgt r α c (x + 1) l).1 = 0 := by
        rw [ez]; show offs b (_ + γ * (zt.1 - _)) = 0
        rw [h2, hbx, sub_self, mul_zero, add_zero, offs_base D.b0]
      rw [c4, y, h3] at z
      linarith
  have fall := nearMeetsHalt_lead D hg Sx.1.1.1 Wx x3 (noRow x x1 (by omega)) noF
  have aimτ : (tgt r α c τ l).2 < H := by
    rw [c1]
    have : (tgt r α c (x + 1) l).2 ≤ (plc r α c τ l).2 := by rw [c3]; exact nearMeetsColours_mix' fall le_rfl b0 b1
    linarith
  -- `l` stays below `H`
  have below : ∀ t, τ ≤ t → t ≤ v → (plc r α c t l).2 < H ∧ (tgt r α c t l).2 < H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨lτ, aimτ⟩
    | succ t ht ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, h2⟩
        show (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) < H
        have := nearMeetsColours_mix (y := max (plc r α c t l).2 (tgt r α c t l).2) (le_max_left _ _) (le_max_right _ _) g0 g1
        exact this.trans_lt (max_lt h1 h2)
      · rw [e1]
        have St := S t (by omega) (by omega)
        refine ⟨h1, (nearMeetsHalt_lead D hg St.1.1.1 (W t (by omega) (by omega)) hl (noRow t (by omega) (by omega)) ?_).trans_lt h1⟩
        rintro - ⟨a, -, Y, hI⟩
        exact cf (SevenLastHomeOutLess.one_hue (SevenLastHomeOutFalse.gap_final D (D.lead t) hI hf) (SevenLastHomeOutFalse.gap_final D (D.lead t) hI hg)
          (by rw [fAt t ht (by omega), St.1.1.1, sub_self, abs_zero]; norm_num))
  have h1 := (below v (by omega) le_rfl).1
  rw [atl v le_rfl v2.le] at h1
  exact lt_irrefl _ h1

/-! ## 4. How `l'` leaves its end with the leaders `Apart` -/

/-- A proper part of the way from a place `Beneath` the home line to one `Below` it ends `Below` it. -/
theorem nearMeetsHalt_part {p z : ℝ × ℝ} (hb : b ≠ 0) (hp : Beneath b H p) (hz : Below b H z) (b0 : 0 < β) (b1 : β ≤ 1) : Below b H (partWay p z β) := by
  rcases b1.eq_or_lt with rfl | b1'
  · have : partWay p z 1 = z := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [this]; exact hz
  have d1 := sub_pos.2 b1'
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  refine ⟨(hp.mix hb hz.beneath b0.le b1).1, ?_⟩
  obtain ⟨p1, p2⟩ := hp
  rcases hz.2 with h | ⟨h, h'⟩
  · left
    rw [e1, e2]
    have k1 : min (2 / 5) (offs b p.1) + β * (min (2 / 5) (offs b z.1) - min (2 / 5) (offs b p.1)) ≤ min (2 / 5) (offs b p.1 + β * (offs b z.1 - offs b p.1)) :=
      le_min (nearMeetsColours_mix (min_le_left _ _) (min_le_left _ _) b0.le b1)
        (by linarith [mul_nonneg b0.le (sub_nonneg.2 (min_le_right (2 / 5) (offs b z.1))), mul_nonneg d1.le (sub_nonneg.2 (min_le_right (2 / 5) (offs b p.1)))])
    linarith [mul_pos b0 (sub_pos.2 h), mul_nonneg d1.le (sub_nonneg.2 p2)]
  rcases lt_or_ge (offs b p.1) (2 / 5) with x | x
  · left
    rw [min_eq_right x.le] at p2
    rw [e1, e2]
    have k0 : 0 < β * (offs b z.1 - 2 / 5) := mul_pos b0 (sub_pos.2 h)
    have k2 : 0 < (1 - β) * (2 / 5 - offs b p.1) := mul_pos d1 (sub_pos.2 x)
    have k1 : offs b p.1 + β * (2 / 5 - offs b p.1) < min (2 / 5) (offs b p.1 + β * (offs b z.1 - offs b p.1)) := lt_min (by linarith) (by linarith)
    linarith [mul_nonneg b0.le (sub_nonneg.2 h'), mul_nonneg d1.le (sub_nonneg.2 p2)]
  · right
    rw [min_eq_left x] at p2
    rw [e1, e2]
    exact ⟨by linarith [mul_pos b0 (sub_pos.2 h), mul_nonneg d1.le (sub_nonneg.2 x)], by linarith [mul_nonneg b0.le (sub_nonneg.2 h'), mul_nonneg d1.le (sub_nonneg.2 p2)]⟩

/-- **While `l'` is on its way below its home line**, and no state is `Free` or `Halt`: it stays not inside and not above this line, its half holds `H`, its target stays `Below`, and it is still at its end or `Below` the line itself. -/
theorem nearMeetsHalt_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ v → NearMeetsColoursStand r α c b' H g k q l' t) (E : r.EpochsBetween 2 s v) (low : Below b' H (tgt r α c v l')) (hx : x ≤ T₁)
    (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T)
    (no : ∀ u, v ≤ u → u < x → ¬ (Free r α c b b' l l' u ∨ NearMeetsColoursHalt r α c b b' l l' H u)) :
    ∀ u, v ≤ u → u ≤ x → (∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) ∧ Below b' H (tgt r α c u l') ∧
      ((∀ t, v ≤ t → t ≤ u → plc r α c t l' = plc r α c v l') ∨ Below b' H (plc r α c u l')) := by
  have D := O.duo
  have hT := epochs_le hE₁
  have sv := epochs_le E
  have hg := C.foll.1
  -- no good view while `l'` is below its line
  have blind : ∀ u, v ≤ u → u < x → (∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) → Below b' H (plc r α c u l') → Below b' H (tgt r α c u l') →
      r.Looks u l' → ¬ Snd w.1.col (plc r α c u) l' := by
    intro u u1 u2 Su h1 h2 hl hS
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have hb' : (plc r α c u l').1 = b' := offs_inj D.b0' ((le_antisymm z' h1.1).trans (offs_base D.b0').symm)
    obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
    · obtain ⟨h3, h4⟩ := nearMeetsColours_top D (SevenLastMono.team_in D z z') hg (Su u (by omega) le_rfl).1.1.1 (D.lead' u) hI hb'
      have := h1.lt (by rw [hb']; exact offs_base D.b0')
      linarith
    · exact no u u1 u2 (nearMeetsColours_final O n8 hB hN hJ A hu C Su (epochs_later E u1) h2.1 (D.lead' u) hl hS ha hI (epochs_earlier (by omega) hE₁))
  intro u hu'
  induction u, hu' using Nat.le_induction with
  | base => exact fun _ => ⟨S, low, .inl fun t h1 h2 => by rw [le_antisymm h2 h1]⟩
  | succ u hvu ih =>
    intro h
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have Su := i1 u (by omega) le_rfl
    have F := Su.1.next C O (by omega) Su.2.1
    have key : Beneath b' H (plc r α c (u + 1) l') ∧ Below b' H (tgt r α c (u + 1) l') ∧ (plc r α c (u + 1) l' = plc r α c u l' ∨ Below b' H (plc r α c (u + 1) l')) := by
      rcases D.one u l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · refine ⟨by rw [e1]; exact Su.2.mix D.b0' i2.beneath b0 b1, by rw [e2]; exact i2, ?_⟩
        rcases b0.eq_or_lt with rfl | b0
        · left; rw [e1]; unfold partWay; simp
        · right; rw [e1]; exact nearMeetsHalt_part D.b0' Su.2 i2 b0 b1
      have pB : Below b' H (plc r α c u l') := by rw [← e0]; exact i2
      rw [e1]
      refine ⟨Su.2, ?_, .inl rfl⟩
      rcases look_out O (by omega) hl (pB.no_home D hg Su.1.1.1) (blind u hvu (by omega) i1 pB i2 hl) hg Su.1.1.1 Su.2.1 Su.2.2 with h | ⟨h1, h2, -⟩
      · exact .of_past h
      · refine ⟨h1 ▸ pB.1, ?_⟩
        rw [h1]
        exact pB.2.imp (fun h => h2.trans_lt h) fun h => ⟨h.1, h2.trans h.2⟩
    refine ⟨fun t t1 t2 => ?_, key.2.1, ?_⟩
    · rcases t2.lt_or_eq with t2 | rfl
      · exact i1 t t1 (by omega)
      · exact ⟨F, key.1⟩
    · rcases key.2.2 with h1 | h1
      · refine i3.imp (fun h2 t t1 t2 => ?_) fun h2 => by rw [h1]; exact h2
        rcases t2.lt_or_eq with t2 | rfl
        · exact h2 t t1 (by omega)
        · rw [h1]; exact h2 u hvu le_rfl
      · exact .inr h1

/-- **`l'` goes `Below` its home line after two epochs at its end**: some time later neither leader is inside, or the state is `Halt` before four epochs are over. -/
theorem nearMeetsHalt_sunk (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ v → NearMeetsColoursStand r α c b' H g k q l' t) (stay : ∀ t, s ≤ t → t ≤ v → plc r α c t l' = (b', H)) (E : r.EpochsBetween 2 s v) (low : Below b' H (tgt r α c v l'))
    (hE : r.EpochsBetween (nearMeetsColoursOutEpochs J N) v T₁) (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    ∃ u, v ≤ u ∧ u ≤ T₁ ∧ (Free r α c b b' l l' u ∨ (NearMeetsColoursHalt r α c b b' l l' H u ∧ ¬ r.EpochsBetween 4 s u)) := by
  have D := O.duo
  have hT := epochs_le hE₁
  have ex : ∃ u, v ≤ u ∧ u ≤ T₁ ∧ (Free r α c b b' l l' u ∨ NearMeetsColoursHalt r α c b b' l l' H u) := nearMeetsColours_sunk O n8 hB hN hJ A hu C S E low hE hE₁
  obtain ⟨x1, x2, x3⟩ := Nat.find_spec ex
  have least := fun y => Nat.find_min (H := ex) (m := y)
  generalize Nat.find ex = x at x1 x2 x3 least
  refine ⟨x, x1, x2, x3.imp id fun h => ⟨h, fun E4 => ?_⟩⟩
  have run := nearMeetsHalt_run O n8 hB hN hJ A hu C S E low x2 hE₁ fun u u1 u2 u3 => least u u2 ⟨u1, by omega, u3⟩
  have sv := epochs_le E
  -- from `Below` its line `l'` does not come back to its end
  have back : ∀ t t', s ≤ t → t ≤ t' → t' ≤ x → plc r α c t' l' = (b', H) → plc r α c t l' = (b', H) := by
    intro t t' t1 t2 t3 h
    rcases le_total t v with h1 | h1
    · exact stay t t1 h1
    rcases (run t' (by omega) t3).2.2 with h2 | h2
    · rw [h2 t h1 t2]; exact stay v sv le_rfl
    · rw [h] at h2
      exact absurd (h2.lt (offs_base D.b0')) (lt_irrefl _)
  exact nearMeetsHalt_none O n8 (by omega) C (run x x1 le_rfl).1 back E4 h

/-- **`l'` leaves its end after two epochs there, the leaders `Apart`**: a `Jammed` state comes in time, or the state is `Halt` at some time before four epochs are over. -/
theorem nearMeetsHalt_early (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : Hues r α c) (hl : r.Looks v l') (S : HalfHolds r α c b' H s) (stay : ∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t)
    (E : r.EpochsBetween 2 s v) (A : NearMeetsServedApart r α c b' l l' H v) (hv : v + 1 ≤ T₁) (hE : r.EpochsBetween (nearMeetsColoursOutEpochs J N) (v + 1) T₁)
    (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) (hE₂ : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ ∃ u, v ≤ u ∧ u ≤ T₁ ∧ NearMeetsColoursHalt r α c b b' l l' H u ∧ ¬ r.EpochsBetween 4 s u := by
  have D := O.duo
  have hT := epochs_le hE₁
  have sv := epochs_le E
  obtain ⟨g, k, q, C, F⟩ := S
  have o' : ∀ t, s ≤ t → t ≤ v → offs b' (plc r α c t l').1 = 0 := fun t h1 h2 => by rw [(stay t h1 h2).1]; exact offs_base D.b0'
  have hold : ∀ t, s ≤ t → t ≤ v + 1 → Holds r α c H g k q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => F
    | succ t ht ih => exact fun h => (ih (by omega)).next C O (by omega) (o' t ht (by omega)).ge
  have eP : plc r α c (v + 1) = plc r α c v := (D.look hl).2.1
  have atEnd : ∀ t, s ≤ t → t ≤ v + 1 → plc r α c t l' = (b', H) := fun t h1 h2 => by
    rcases h2.lt_or_eq with h2 | rfl
    · exact (stay t h1 (by omega)).1
    · rw [eP]; exact (stay v sv le_rfl).1
  have stand : ∀ t, s ≤ t → t ≤ v + 1 → NearMeetsColoursStand r α c b' H g k q l' t := fun t h1 h2 => ⟨hold t h1 h2, by rw [atEnd t h1 h2]; exact beneath_end b' H D.b0'⟩
  have done : ∀ u, v ≤ u → u ≤ T₁ → Free r α c b b' l l' u → ∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u := fun u h1 h2 h => by
    obtain ⟨X, y, y1, y2, y3⟩ := nearMeetsAfter_jammed O n8 hB hN hJ A.1 h (epochs_earlier h2 hE₂)
    exact ⟨X, y, by omega, y2, y3⟩
  have h0 := stay v sv le_rfl
  rcases A.2 with ⟨hS, a1, a2⟩ | ⟨-, low⟩
  · by_cases hF : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) X
    · obtain ⟨a, ha, X, hI⟩ := hF
      rcases nearMeetsColours_final O n8 hB hN hJ A.1 hu C (fun t h1 h2 => stand t h1 (by omega)) E (by rw [h0.2]; exact (offs_base D.b0').ge) (D.lead' v) hl hS ha hI (epochs_earlier (by omega) hE₁) with h | h
      · exact .inl (done v le_rfl (by omega) h)
      · exact .inr ⟨v, le_rfl, by omega, h, fun E4 =>
          nearMeetsHalt_none O n8 (by omega) C (fun t h1 h2 => stand t h1 (by omega)) (fun t t' h1 h2 h3 _ => atEnd t h1 (by omega)) E4 h⟩
    · exact absurd (nearMeetsColours_served_low D hl h0 hS hF a1) a2.ne'
  · obtain ⟨u, h1, h2, h⟩ := nearMeetsHalt_sunk O n8 hB hN hJ A.1 hu C stand atEnd (epochs_later E (Nat.le_succ v)) low hE hE₁
    rcases h with h | h
    · exact .inl (done u (by omega) h2 h)
    · exact .inr ⟨u, by omega, h2, h⟩

/-- **`l'` leaves its end after four epochs there, the leaders `Apart`: a `Jammed` state comes in time.** -/
theorem nearMeetsHalt_apart (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : Hues r α c) (hl : r.Looks v l') (S : HalfHolds r α c b' H s) (stay : ∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t)
    (E : r.EpochsBetween 4 s v) (A : NearMeetsServedApart r α c b' l l' H v) (hv : v + 1 ≤ T₁) (hE : r.EpochsBetween (nearMeetsColoursOutEpochs J N) (v + 1) T₁)
    (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) (hE₂ : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    ∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u :=
  (nearMeetsHalt_early O n8 hB hN hJ hu hl S stay (epochs_fewer E (by norm_num)) A hv hE hE₁ hE₂).resolve_right fun ⟨_, h1, _, _, h⟩ => h (epochs_later E h1)

/-! ## 5. The residual -/

/-- **How `l'` leaves its end**, from `s` on before `x`, looking on up to `T`: at `v`, with all that `NearMeetsColoursLeaves` says.  If two epochs are over from `s` to `v` and the leaders leave `Apart`, a `Jammed` state comes,
or a `Halt` state **before four epochs are over since `s`**. -/
def NearMeetsHaltLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (s x T : ℕ) : Prop :=
  ∃ v, (s ≤ v ∧ v < x) ∧ NearMeetsAfterLeaves r α c b b' e l l' H v (v + 1) T ∧ (∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t ∧ HalfHolds r α c b' H t) ∧
    (r.EpochsBetween 1 s v → ∀ f, Fo r α c f → NearMeetsColoursPend r α c b H v f) ∧
    (r.EpochsBetween 2 s v → NearMeetsServedApart r α c b' l l' H v →
      (∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ ∃ u, v ≤ u ∧ u ≤ T ∧ NearMeetsColoursHalt r α c b b' l l' H u ∧ ¬ r.EpochsBetween 4 s u)

/-- **It is contained in `NearMeetsColoursLeaves`.** -/
theorem NearMeetsHaltLeaves.nearMeetsColoursLeaves (h : NearMeetsHaltLeaves r α c b b' e l l' H s x T) : NearMeetsColoursLeaves r α c b b' e l l' H s x T := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, h1, h2, h3, h4, fun E A => (h5 E A).imp id fun ⟨u, u1, u2, u3, _⟩ => ⟨u, u1, u2, u3⟩⟩

/-- **After four epochs only a `Jammed` state is left** of leaders that leave `Apart`: at the look `v` at which `l'` leaves. -/
theorem NearMeetsHaltLeaves.jammed (h : NearMeetsHaltLeaves r α c b b' e l l' H s x T) :
    ∃ v, (s ≤ v ∧ v < x) ∧ NearMeetsAfterLeaves r α c b b' e l l' H v (v + 1) T ∧ (r.EpochsBetween 4 s v → NearMeetsServedApart r α c b' l l' H v → ∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) := by
  obtain ⟨v, h1, h2, -, -, h3⟩ := h
  exact ⟨v, h1, h2, fun E A => (h3 (epochs_fewer E (by norm_num)) A).resolve_right fun ⟨_, u1, _, _, h⟩ => h (epochs_later E u1)⟩

/-- **In an open run the leaving of 8145 is `NearMeetsHaltLeaves`.** -/
theorem nearMeetsHalt_leaves (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : Hues r α c) (hx : x ≤ T₁) (k : NearMeetsColoursLeaves r α c b b' e l l' H s x T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsHaltLeaves r α c b b' e l l' H s x T := by
  obtain ⟨v, h1, h2, h3, h4, -⟩ := k
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ (show r.EpochsBetween (nearMeetsColoursOutEpochs J N + _) T₁ T from hE)
  have hT₂ := epochs_le E₂
  have hT₁ := epochs_le E₁
  refine ⟨v, h1, h2, h3, h4, fun E A => ?_⟩
  have hl : r.Looks v l' := by
    obtain ⟨v', k1, k2, -⟩ := h2
    obtain rfl : v' = v := by omega
    exact k2
  unfold nearMeetsAfterEpochs at E₂
  exact (nearMeetsHalt_early O n8 hB hN hJ hu hl (h3 s le_rfl h1.1).2 (fun t t1 t2 => (h3 t t1 t2).1) E A (by omega) (epochs_earlier (by omega) E₁) (epochs_fewer E₂ (by omega)) (epochs_fewer E₂ (by omega))).imp id
    fun ⟨u, u1, u2, u3⟩ => ⟨u, u1, by omega, u3⟩

/-- **What is left of `NearMeetsColoursOut`**: the same, and `l'` leaves its end only as in `NearMeetsHaltLeaves`. -/
structure NearMeetsHaltOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t T₁ T : ℕ) : Prop where
  colours : NearMeetsColoursOut r α c b b' e l l' X t T₁ T
  rests : ∀ H s x, s ≤ x → x ≤ T₁ → AtEnd r α c b' l' H s → HalfHolds r α c b' H s → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsHaltLeaves r α c b b' e l l' H s x T

/-- `NearMeetsColoursOut` in a run that is open for `nearMeetsColoursEpochs` after `T₁`: `NearMeetsHaltOut`. -/
theorem nearMeetsHalt_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsColoursOut r α c b b' e l l' X t T₁ T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsHaltOut r α c b b' e l l' X t T₁ T :=
  ⟨h, fun H s x h1 h2 h3 h4 => (h.rests H s x h1 h2 h3 h4).imp id fun k => nearMeetsHalt_leaves O n8 hB hN hJ h.after.hues h2 k hE⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsHaltOut`**, any even `n ≥ 8`, any colours; the epochs are those of 8145. -/
theorem nearMeetsHalt_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsHaltOut r α c b b' e l l' X t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsColours_over_or_out D n8 hF hB hN hJ K st first hE₁ hE₂ home home' R h).imp id fun h => nearMeetsHalt_out_of O n8 hB hN hJ h hE₂

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsHaltOut`, or `InLess` as it is. -/
def NearMeetsHaltHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsHaltOut r α c b b' e l l' X t T₁ T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsHaltHome` is contained in `NearMeetsColoursHome`.** -/
theorem NearMeetsHaltHome.nearMeetsColoursHome (h : NearMeetsHaltHome r α c b b' e l l' t T₁ T) : NearMeetsColoursHome r α c b b' e l l' t T₁ T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => h.colours) id⟩

/-- `NearMeetsColoursHome` in a run that is open for `nearMeetsColoursEpochs` after `T₁`: `NearMeetsHaltHome`. -/
theorem nearMeetsHalt_home_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsColoursHome r α c b b' e l l' t T₁ T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsHaltHome r α c b b' e l l' t T₁ T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => nearMeetsHalt_out_of O n8 hB hN hJ h hE) id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsHaltHome` for one of the leaders. -/
theorem nearMeetsHalt_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsHaltHome r α c b b' e l l' t T₁ T ∨ NearMeetsHaltHome r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsColours_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂).imp id
    (.imp (fun h => nearMeetsHalt_home_of O n8 hB hN hJ h hE₂) fun h => nearMeetsHalt_home_of O.symm n8 hB.symm hN hJ h hE₂)

end SevenLastHomeOutMeetsHalt

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
