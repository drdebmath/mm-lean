module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallStraight

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `CallStraightLeft`, the target of `l'` straight below its end, at any height

Hub task 8131, after 8116 (`SevenLastHomeOutCallStraight.lean`) and 8098 (`SevenLastHomeOutCallBelow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task is closed in full, the answer is "over in time"; items (2) to (5) are not touched.

The words of 8116 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target.
The leaders are `Apart` if they share a colour that no follower has.  The *own row* of a leader is the row of its colour under `H`.  A *good view* (`Snd`) is one of a service or of a final phase; a *bad look* is a look without a good view.

## Results

1. **`CallOwnRowShut.ends`: from a `CallBelowLeft` state that is `CallOwnRowShut` the start is over within `1 + callOwnRowHangEpochs J N size` epochs**, that is `1 + J · 43 · size + 43 · size + (J + N + 5)`.  `CallOwnRowShut` is a condition on the state at one time: no follower is pending, the leaders are not `Apart`, and the target of `l'` is on its base column, **at any height below `H`**.
   Every even `n ≥ 8`, any number of colours.  8116 had this only for targets below the own row of `l'`, with a shorter time.
2. **`callOwnRow_ends`: the same from every state in order** (`Old` of `SevenLastHomeOutAjar.lean`) with `l'` at its end and such a target, if the half of `l'` is at least `1` under `H`, the followers have two colours and each leader has a follower of its colour.  Here `l` may be on the ray of a signal, and one follower of its half may be on its way down.
3. **`callOwnRowLeft_of`: a smaller residual.**  `CallOwnRowLeft` is `CallStraightLeft` of 8116 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `CallOwnRowShut.ends`.  **`over_or_homeCallOwnRow`** is the reduction of case B to it.
4. **`CallOwnRowLeft.pending`: in every state that is left some follower is pending.**  So the case "only leaders are pending" of `StuckOld` is closed: outside targets by 8060 and 8079, leaders `Apart` by 8060, targets straight below by 8116 and here.

## Why

* **`CallOwnRowHang` is the state after `l'` has left**, at any height below `H`.  It differs from `CallStraightGone` of 8116 in what is asked of `l'`: only that it is not inside, is below `H` and does not aim up.  It lasts as long as the start is open (`CallOwnRowHang.run`), also after `l'` has gone outside; then both leaders can stand at `2/5` outside, and a homecoming there would be a complete break.
* **In this state every good view of a leader is a final phase under `H`** (`CallOwnRowHang.view`), and there is no homecoming.
* **A leader is dead** (`CallOwnRowDead`) if it is outside, or not inside and below its own row, place and target.  It stays dead, and the other leader has no good view any more (`blind`, `blind'`).  Then `blind_over` of `SevenLastHomeAlone.lean` ends the start.  A leader that only aims there (`CallOwnRowDoom`) is dead within an epoch.
* **A bad look of any other leader costs way** (`step`, `step'`).  The way (`callOwnRowWay`) goes sideways out to the base column and then down to the own row.  From inside a bad look goes level outwards; on the base column it aims outside, or down by at least `δ / α`, or below its own row.  A good look never makes the way longer.  At the start the way is at most `J` steps (`short`).
* **So a stretch of `43 · size` epochs comes in which no leader has a bad look and none is outside** (`stretch`): all looks of leaders see a final phase under `H`, and `SevenSeenService.over_of_final` ends the start.  This is the case in which `l'` rests on its own row and the final phase goes on.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Hues* is `C : CallStraightHues` of 8116 (the followers have two colours, and each leader has a follower of its colour).  *Hang* is `S : CallOwnRowHang` at `t`.  *Half* is `hd` (`d` is a follower of the half of `l`).
`hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callOwnRow_root` | `hx : 0 ≤ x`, `h : ρ² ≤ x²` | PROVED: `ρ ≤ x` |
| `CallOwnRowLead.inside` | `h : CallOwnRowLead`, `z` (`l` is inside) | PROVED: `l` is in the box, place and target |
| `callOwnRow_lead` | `h : CallStraightLead` | PROVED: `CallOwnRowLead` |
| `CallOwnRowLead.held` | `h : CallOwnRowLead`, Duo, Half | PROVED: what excludes a level below `H`, or both leaders at `2/5` or further |
| `CallOwnRowHang.no_home` | Hang, Open, Now, Eight, Hues | PROVED: no homecoming |
| `CallOwnRowHang.no_service` | Hang, Duo, Eight, Hues, `tm : Team`, `z` (`l` is not outside), `home'` (`l'` on its base column), `hp : Leads`, `hI : InService` | PROVED: contradiction |
| `CallOwnRowHang.view` | Hang, Duo, Eight, Hues, `hp : Leads`, `hS : Snd` (a good view) | PROVED: it is a final phase under `H`, `l'` is on its base column, and no follower is on `H` |
| `CallOwnRowHang.exact` | Hang, Duo, `hg` (`g` is of the half of `l'`), `ng` (it is no caller) | PROVED: `g` is at rest on its row |
| `CallOwnRowHang.look'` | Hang, Open, Now, Eight, Hues, `hl` (`l'` looks) | PROVED: its new target is not inside and not higher |
| `CallOwnRowHang.look_in` | Hang, Open, Now, Eight, Hues, `hl` (`l` looks), `z` (it is inside) | PROVED: its new target is in the box and not further inside; after a bad look a step further out, or outside |
| `CallOwnRowHang.done` | Hang, Duo, `hI : InFinal` (what `l` sees), `no` (no follower on `H`) | PROVED: `d` is at rest on its row, or a caller near it |
| `CallOwnRowHang.look_out` | Hang, Open, Now, Eight, Hues, `hl` (`l` looks), `z` (it is not inside) | PROVED: its new target is not inside, and it stays safe |
| `CallOwnRowHang.call` | Hang, Duo, Eight, `z` (`l` is inside), `hj` (`j` is of the half of `l`), `k1`, `k2`, `hs` (`l` is at a signal point for `j`), `good` (the others of this half are on the level or on their rows) | PROVED: `j` is `d`, and it is called to its own row under `H` |
| `CallOwnRowHang.look_foll` | Hang, Open, Now, Eight, Hues, `hi` (`i` is a follower), `hl` (it looks) | PROVED: the four cases of its new target |
| `CallOwnRowHang.next_foll` | Hang, Open, Now, Eight, Hues, `out` (`l` stays not inside), `hf` (`f` is a follower) | PROVED: the state of `f` at `t + 1` |
| `CallOwnRowHang.next_out` | Hang, Open, Now, Eight, Hues, `h : CallStraightOut` at `t` | PROVED: the same at `t + 1` |
| `CallOwnRowLead.move` | `h : CallOwnRowLead` at `t`, Duo, Half, `b0`, `b1`, `e1`, `e2` (`l` goes a part of its way), `done`, `rest`, `low`, `both` (what lasts for `d` and `l'`) | PROVED: the same at `t + 1` |
| **`CallOwnRowHang.next`**, `CallOwnRowHang.run` | Hang (at `s` for `run`), Open, Now, Eight, Hues | PROVED: the state at `t + 1`; at all times up to `T` |
| `CallOwnRowHang.look_flat` | Hang, Open, Now, Eight, Hues, `hl` (`l` looks), `z` (it is not inside) | PROVED: its new target is not inside and not higher |
| `CallOwnRowDead.next` | `h : CallOwnRowDead` at `t`, Duo, `hb` (`β ≠ 0`), `far`, `flat` (what a look of this leader keeps) | PROVED: the same at `t + 1` |
| `CallOwnRowHang.blind`, `CallOwnRowHang.blind'` | Hang, Duo, Eight, Hues, `h` (`l'` is dead; `l` is dead) | PROVED: the other leader has no good view |
| `CallOwnRowHang.dead_ends` | Hang at `s`, `h` (a leader is dead), Open, Eight, Hues, Low, `hE` (`J + (N + 2 + 1) + 1`) | PROVED: contradiction |
| `CallOwnRowHang.doom_ends` | Hang at `s`, `h` (a leader is `CallOwnRowDoom`), Open, Eight, Hues, Low, `hE` (one epoch more) | PROVED: contradiction |
| `callOwnRow_row` | none | PROVED: a row is at most `colours + 1/2` below its level |
| `callOwnRow_nonneg` | `h` (the leader is not doomed) | PROVED: its way is not negative |
| `callOwnRow_drop` | Open, Now, `hl` (`l'` looks), `hH` (no homecoming), `hS` (no good view), `z` (it is on its base column), `hg`, `gl` (a follower is `1` under `H`) | PROVED: it aims outside, or below its own row, or a step down |
| `CallOwnRowHang.step`, `CallOwnRowHang.step'` | Hang, Open, Now, Eight, Hues, `nd` (the leader is not doomed at `t + 1`) | PROVED: the way is not longer, and a step shorter after a bad look |
| `CallOwnRowHang.short` | Hang, Open, Now, Eight, `hB`, `hJ` of Low | PROVED: both ways together are at most `J` steps |
| **`CallOwnRowHang.stretch`** | Hang at `s`, Open, Eight, Hues, Low, `E₁` (`43 · size` epochs from `s` to `T₁`), `E₂` (`1 + (J + (N + 2 + 1) + 1)` from `T₁` to `T`) | PROVED: at some time up to `T₁` the way is a step shorter, and not negative |
| **`CallOwnRowHang.ends`** | Hang at `s`, Open, Eight, Hues, Low, `hE` (`callOwnRowHangEpochs`) | PROVED: contradiction |
| `callOwnRow_inside` | `S : Old` at `t`, Duo | PROVED: `l` is not outside |
| `callOwnRow_leaves` | `S : Old` at `t`, Duo, Eight, `under` (the half of `l'` is at least `1` under `H`), `z`, `lo` (the target of `l'` is on its base column and below `H`), `nl` (nobody looks at `t`), `h2` (its target stays), `a0`, `a1`, `h3` (it goes a part of its way) | PROVED: `CallOwnRowHang` at `t + 1` for some `d` |
| **`callOwnRow_ends`** | `S : Old` at `s`, `under`, `z`, `lo`, Open, Eight, Hues, Low, `hE` (`1 + callOwnRowHangEpochs`) | PROVED: contradiction |
| **`CallOwnRowShut.ends`** | `S : CallOwnRowShut` at `t`, `h : CallBelowLeft` at `t`, Open, Eight, Low, `hE` (the same) | PROVED: contradiction |
| `CallOwnRowLeft.symm` | `h : CallOwnRowLeft` | PROVED: the same with the two leaders exchanged |
| **`callOwnRowLeft_of`** | Open, Eight, Low, `h : StuckOld` at `t`, `hE` (`callOwnRowEpochs`) | PROVED: `CallOwnRowLeft` at `t` |
| **`CallOwnRowLeft.pending`** | `h : CallOwnRowLeft` at `t`, Open, Eight, Now | PROVED: result 4 |
| **`over_or_homeCallOwnRow`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callOwnRowEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallOwnRow` up to `T₁` for one of the two leaders |
| `CallOwnRowWide`, `CallOwnRowSafe`, `CallOwnRowLead`, `CallOwnRowHang`, `CallOwnRowDead`, `CallOwnRowDoom`, `callOwnRowWay`, `callOwnRowSum`, `callOwnRowHangEpochs`, `CallOwnRowShut`, `callOwnRowEpochs`, `CallOwnRowLeft`, `HomeCallOwnRow` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.  The proofs of `no_service`, `view`, `exact`, `look'`, `look_in`, `done`, `look_out`, `call`, `look_foll`, `next_foll`, `next_out` and `CallOwnRowLead.move` follow those of the same names for `CallStraightGone` in 8116, which ask that `l'` aims below its own row; the lemmas of 8116 that do not ask it are used as they are.

**Not covered here.**

* **Item (2), `CallReady` with a pending follower, the target of `l'` straight below its end**: open in each of the cases of 8079: the leaders are `Apart`; a follower aims above `H + 1/4`; a follower of the half of `l'` is on its row; a follower of the half of `l'` is pending.
* **Item (3), `CallReady` with a pending follower, the target of `l'` outside**: open if no follower of the half of `l'` is high (each is on its row, or is on `H` and aims below `H`); and open if one is, but no follower of the half of `l` has the colour of `l` and no two of the half of `l'` are in the band from `H` to `H + 1/4` (`CallBelowLeft.outside` of 8098).
* **Item (4), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallOwnRowLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (5)**: no admitted run is shown to reach `CallOwnRowLeft` or `CallStraightLeft`, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8079; so it is not shown that `HomeCallOwnRow` is strictly smaller than `HomeCallStraight`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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


namespace SevenLastHomeOutCallOwnRow

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutCalled (At apart)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutStale (half_or own_at sig_facts)
open SevenLastHomeOutSkewed (order_next lead_ne foll_ne)
open SevenLastHomeOutHalf (rowOf_sub)
open SevenLastHomeOutSwing (own_not look_first)
open SevenLastHomeOutSoon (StuckOld fullEpochs)
open SevenLastHomeOutStuckLast (CallReady)
open SevenLastHomeOutAjar (Old Box Pt pt_at third_in break_level snd_no_home mix_out climbMoves)
open SevenLastHomeOutCallLeft (callLeft_hues callLeft_old callLeft_called callLeft_gap)
open SevenLastHomeOutCallOpen (callOpen_break callOpen_ge)
open SevenLastHomeOutCallBelow
open SevenLastHomeOutCallOpen (callOpen_gt callOpen_lt)
open SevenLastHomeOutStuckLast (stuck_symm)
open SevenLastHomeOutCallStraight

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X Ξ y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f d i j k p q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ} {a c₁ c₂ : Fin w.1.m} {z : ℝ × ℝ}

/-! ## 1. The state after `l'` has left -/

/-- `ρ ≤ x` from the squares. -/
theorem callOwnRow_root {ρ x : ℝ} (hx : 0 ≤ x) (h : ρ ^ 2 ≤ x ^ 2) : ρ ≤ x := by
  by_contra k
  have k := not_le.1 k
  nlinarith

/-- The leader `p` with base `β` is at `2/5` or further outside, place and target. -/
def CallOwnRowWide (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := 2 / 5 ≤ offs β (plc r α c t p).1 ∧ 2 / 5 ≤ offs β (tgt r α c t p).1

/-- **`l` is not inside, and nobody takes a level below `H` for `H`**: `CallStraightSafe` of 8116, or both leaders are at `2/5` or further outside. -/
def CallOwnRowSafe (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  CallStraightDone r α c b b' l l' H d t ∨ (plc r α c t l').2 < rowOf w.1.col H l' ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c t l).2) ∨
    (2 / 5 < offs b (plc r α c t l).1 ∧ 2 / 5 < offs b (tgt r α c t l).1) ∨ (CallOwnRowWide r α c b l t ∧ CallOwnRowWide r α c b' l' t) ∨
      ∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧
        (plc r α c t l).2 < rowOf w.1.col H g ∧ (tgt r α c t l).2 < rowOf w.1.col H g

/-- **Place and target of `l`**: inside, in the box of the signal point for `d`; on the way in there, and `d` is still on `H`; or not inside. -/
def CallOwnRowLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  ((SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (plc r α c t l) ∧ SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l)) ∧
      (offs b (plc r α c t l).1 < 0 ∨ (0 ≤ offs b (plc r α c t l).1 ∧ offs b (tgt r α c t l).1 < 0 ∧ At r α c H t d))) ∨
    (CallStraightOut r α c b l t ∧ CallOwnRowSafe r α c b b' l l' H d t)

/-- **The state after `l'` has left its end straight down, to any height below `H`**: the followers and `l` as above; `l'` is not inside, below `H`, and it does not aim up; a leader that is outside does not aim back. -/
structure CallOwnRowHang (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  half : InHalf r α c b d
  foll : ∀ f, Fo r α c f → CallStraightFoll r α c b b' l l' H d t f
  lead : CallOwnRowLead r α c b b' l l' H d t
  mono : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1
  out' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  mono' : min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1
  low : (plc r α c t l').2 < H
  down : (tgt r α c t l').2 ≤ (plc r α c t l').2

/-- Inside, `l` is in the box. -/
theorem CallOwnRowLead.inside (h : CallOwnRowLead r α c b b' l l' H d t) (z : offs b (plc r α c t l).1 < 0) :
    SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (plc r α c t l) ∧ SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l) :=
  (h.imp And.left fun k => absurd k.1.1 (not_le.2 z)).resolve_right id

/-- `CallStraightLead` of 8116 is a case of it. -/
theorem callOwnRow_lead (h : CallStraightLead r α c b b' l l' H d t) : CallOwnRowLead r α c b b' l l' H d t :=
  h.imp id fun h => ⟨h.1, h.2.imp id (Or.imp id (Or.imp id (Or.imp id .inr)))⟩

theorem CallOwnRowLead.held (h : CallOwnRowLead r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) :
    CallStraightHeld r α c H l l' d t ∨ 2 / 5 < offs b (plc r α c t l).1 ∨
      (∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 < rowOf w.1.col H g) ∨
        (CallOwnRowWide r α c b l t ∧ CallOwnRowWide r α c b' l' t) := by
  rcases h with h | ⟨-, h | h | h | h | h | ⟨g, h1, h2, h3⟩⟩
  · exact .inl (.inr (.inr (callStraight_high D hd h.1.1)))
  · exact .inl (.inl h.near)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h.1))
  · exact .inr (.inl h.1)
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl ⟨g, h1, h2.1, h3.1⟩))

/-- **No homecoming.**  With both leaders at `2/5` it would be a complete break. -/
theorem CallOwnRowHang.no_home (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  have D := O.duo
  have go := callStraight_no_home D n8 C.hues C.lead' S.half (fun f hf => (S.foll f hf).place)
  rcases S.lead.held D S.half with h | h | ⟨g, h1, -, h3⟩ | ⟨h, h'⟩
  · exact go (.inl h)
  · exact go (.inr (.inl h))
  · exact go (.inr (.inr ⟨g, h1.1, h1.2, h3⟩))
  rintro ⟨X, hf, hl, -⟩
  obtain ⟨⟨-, a2⟩, a3⟩ := hl b l (D.lead t)
  obtain ⟨⟨-, c2⟩, c3⟩ := hl b' l' (D.lead' t)
  have k := h.1
  have k' := h'.1
  refine O.no_wait ht ⟨X + 1 / 10, fun β p hp => ?_, fun f hi => by rw [hf f hi]; linarith⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨le_antisymm a2 k, by linarith⟩
  · exact ⟨le_antisymm c2 k', by linarith⟩


/-- No service, while no leader is outside. -/
theorem CallOwnRowHang.no_service (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (tm : Team (plc r α c t) w.1.col e)
    (z : offs b (plc r α c t l).1 ≤ 0) (home' : (plc r α c t l').1 = b') (hp : Leads (plc r α c t) β p) (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) : False := by
  refine callStraight_no_service D n8 C.hues C.lead' S.half (fun f hf => (S.foll f hf).place) tm home' S.low ?_ ?_ hp hI
  · rcases S.lead.held D S.half with h | h | ⟨-, -, h, -⟩ | h
    · exact h
    · linarith
    · linarith
    · linarith [h.1.1]
  · rcases z.eq_or_lt with z | z
    · exact .inl (offs_inj D.b0 (z.trans (offs_base D.b0).symm))
    · exact .inr (callStraight_high D S.half (S.lead.inside z).1)

/-- **A good view of a leader is a final phase under `H`**, and no follower is on `H`. -/
theorem CallOwnRowHang.view (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hp : Leads (plc r α c t) β p)
    (hS : Snd w.1.col (plc r α c t) p) : (Team (plc r α c t) w.1.col e ∧ offs b (plc r α c t l).1 ≤ 0 ∧ (plc r α c t l').1 = b') ∧
      (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H) ∧ ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.out'.1).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI⟩ := hS
  rcases hI with hI | hI
  · exact (S.no_service D n8 C tm z home' hp hI).elim
  · obtain ⟨rfl, no⟩ := callStraight_final D n8 S.half (fun f hf => (S.foll f hf).place) hp hI
    exact ⟨⟨tm, z, home'⟩, ⟨a, ha, hI⟩, no⟩

/-- A follower on its row is one that is seen there. -/
theorem CallOwnRowHang.exact (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hg : InHalf r α c b' g) (ng : ¬ CallStraightCaller r α c b b' l l' g) :
    At r α c (rowOf w.1.col H g) t g := by
  rcases S.foll g hg.1 with h | h | h | h
  · exact h
  · exact absurd h.1.1 ng
  · exact absurd (h.1 ▸ hg.2) fun k => own_not D S.half.1 S.half.2 k
  · exact absurd hg.2 fun k => own_not D hg.1 h.1.2 k

/-- **A look of `l'` **: it stays not inside, and it does not go up. -/
theorem CallOwnRowHang.look' (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l') :
    0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.no_home O ht n8 C, hS⟩
    exact ⟨(le_min (by norm_num) S.out'.1).trans m1, m2⟩
  obtain ⟨⟨tm, z, home'⟩, ⟨a, ha, hI⟩, no⟩ := S.view D n8 C (D.lead' t) hS
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) H f = 0 := ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 (S.exact D hg ng).1⟩
  have cols : ∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col p := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨f, hf, h⟩ := C.lead; exact ⟨f, (D.inner t hf).foll, h⟩
    · obtain ⟨f, hf, h⟩ := C.lead'; exact ⟨f, (D.inner t hf).foll, h⟩
  have base : ∀ {z : ℝ × ℝ}, z.1 = b' → 0 ≤ offs b' z.1 := fun h => by rw [h, offs_base D.b0']
  rcases z.eq_or_lt with z | z
  · have home : (plc r α c t l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
    obtain ⟨h1, h2⟩ := SevenHaltSix.final_look tm D.even (D.lead' t) (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) (D.look hl).2.2 (O.no_wait ht) ha hI hex
    exact ⟨base h1, h2 cols⟩
  -- `l` is inside: all followers are on their rows
  have right : ∀ f, Fo r α c f → gap w.1.col (plc r α c t) H f = 0 := by
    have off : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
    have L := hI.2 b (D.lead t).1 (plc r α c t l, w.1.col l) (SevenSeenInside.mem_seenBy (lead_ne D)) (D.lead t).2
    rcases L with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h off
    · exact absurd (congrArg Prod.fst h) off
    · exact absurd h off
    · exact fun f hf => sub_eq_zero.2 (h _ (SevenSeenInside.mem_seenBy (foll_ne D hf).2) (D.inner t hf).foll)
  have pl : (plc r α c t l').2 = row H (rk (palette w.1.col) a) := by
    refine (callStraight_low D tm home' S.low hI (fun f hf => (foll_ne D hf).2) (by rw [ite_eq_left rfl]) ?_).2 right
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases j1 : j = l
    · rw [j1]; exact C.lead
    by_cases j2 : j = l'
    · rw [j2]; exact C.lead'
    exact ⟨j, SevenLastHomeOutStale.foll_of D j1 j2, rfl⟩
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 (S.no_home O ht n8 C) (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [SevenLastHomeOld.not_out D.b0 z.le, SevenLastHomeOld.not_out D.b0' (by rw [home', offs_base D.b0'])]) ha hI hex
  have : zt = plc r α c t l' := by
    rcases h with ⟨h | ⟨β, q, hq, -, h⟩, -⟩ | ⟨-, -, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · exact absurd home' h
    · obtain ⟨f, hf, k⟩ := cols β q hq
      exact absurd k (h f hf)
    · have := right f (D.inner 0 (inner_of tm hf))
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [this] at h <;> norm_num at h
    · exact h
    · exact absurd pl (h _ (rk_pos ha) (rk_le _ _))
  rw [ez, this, mix_self]
  exact ⟨S.out'.1, le_rfl⟩

/-- **A look of `l` from inside**: the new target is in the box. -/
theorem CallOwnRowHang.look_in (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l)
    (z : offs b (plc r α c t l).1 < 0) : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c (t + 1) l) ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 ∧
      (¬ Snd w.1.col (plc r α c t) l → offs b (plc r α c t l).1 + δ / α ≤ offs b (tgt r α c (t + 1) l).1 ∨ 0 < offs b (tgt r α c (t + 1) l).1) := by
  have D := O.duo
  have bx := (S.lead.inside z).1
  obtain ⟨p1, p2, p3, -⟩ := sig_facts (H := H) D S.half
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have G := (S.exact D hg ng).1
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨⟨tm, -, home'⟩, ⟨a, ha, hI⟩, -⟩ := S.view D n8 C (D.lead t) hS
    obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) (D.look hl).2.2 (S.no_home O ht n8 C) (O.no_wait ht) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [SevenLastHomeOld.not_out D.b0 z.le, SevenLastHomeOld.not_out D.b0' (by rw [home', offs_base D.b0'])]) ha hI ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 G⟩
    have ne : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
    obtain rfl := (h.resolve_right fun h => ne h.1).2
    refine ⟨by rw [ez]; exact bx.mix D.b0 ⟨by rw [offs_base D.b0]; exact p1.le, p2.le, le_rfl⟩ s0 s1, ?_, fun k => absurd hS k⟩
    rw [ez]; show _ ≤ offs b (_ + s * (b - _))
    rw [offs_mix D.b0, offs_base D.b0]; nlinarith
  · have low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 := by
      rw [G]; linarith [rowOf_le w.1.col H g, callStraight_high D S.half bx]
    obtain ⟨s, s0, s1, o, o2, hd⟩ := break_level D.n5 (D.lead t) D.b0 (D.look hl).2.2 (S.no_home O ht n8 C) (O.no_wait ht) hS (D.inner t hg.1) low (by linarith)
    have up : 0 ≤ s * (1 / 2 - offs b (plc r α c t l).1) := mul_nonneg s0 (by linarith)
    refine ⟨⟨by rw [o]; linarith [bx.1], by rw [o2]; exact bx.2.1, by rw [o2]; exact bx.2.2⟩, by rw [o]; linarith, fun _ => ?_⟩
    rcases hd with rfl | hd
    · exact .inr (by rw [o]; linarith)
    · left
      rw [SevenLastHomeOutAjar.sq_offs D.b0, o, o2] at hd
      have := callOwnRow_root (ρ := δ / α) up (by convert hd using 1; ring)
      rw [o]; exact add_le_add le_rfl this

/-- `d`, near its row in a final phase, is done. -/
theorem CallOwnRowHang.done (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) H)
    (no : ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H) : CallStraightDone r α c b b' l l' H d t := by
  have hd := S.half
  rcases S.foll d hd.1 with h | h | ⟨-, h1, h2, h3⟩ | h
  · exact .inl h
  · exact .inr h.1
  swap
  · exact absurd h.2.1 (no d hd.1)
  have n1 := SevenSeenInside.final_near hI (D.inner t hd.1) (foll_ne D hd.1).1
  rw [SevenSeenOver.lev_gap] at n1
  have n2 := abs_le.1 n1
  unfold gap at n2
  have h3 := h3.resolve_right fun ⟨a', ha', ne, k, _⟩ => by
    have k := abs_le.1 k
    refine ne (callStraight_hue (X := H) ha' (mem_palette _ d) ?_)
    unfold rowOf at n2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  by_cases h0 : (plc r α c t d).2 = rowOf w.1.col H d
  · exact .inl ⟨h0, le_antisymm (h3.trans h0.le) h2⟩
  right
  have gt : H < SevenSeenInside.lev w.1.col (plc r α c t) d := by
    have : 0 < gap w.1.col (plc r α c t) H d := sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm h0))
    rw [← SevenSeenOver.lev_gap] at this; linarith
  refine ⟨?_, n1, by unfold gap; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨γ, q, hq, cq, cl, h⟩ := SevenSeenInside.final_off hI (D.inner t hd.1) (foll_ne D hd.1).1 gt.ne'
  have ow := (h.resolve_left fun h => absurd h.1 (not_lt.2 gt.le)).2
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (own_at D hd) ow
  rw [ite_eq_right (lead_ne D).symm] at cq
  refine ⟨γ, w.1.col q, .inr ⟨rfl, rfl⟩, cq.symm, fun k kl hk ck => ?_⟩
  have := cl k kl (D.inner t hk) ck
  rwa [D.column t hd.1, D.column t hk] at this

/-- **A look of `l` that is not inside**: it stays so, and safe. -/
theorem CallOwnRowHang.look_out (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l)
    (z : 0 ≤ offs b (plc r α c t l).1) : 0 ≤ offs b (tgt r α c (t + 1) l).1 ∧
      (CallStraightDone r α c b b' l l' H d t ∨ (plc r α c t l').2 < rowOf w.1.col H l' ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2) ∨
        (2 / 5 < offs b (plc r α c t l).1 ∧ 2 / 5 < offs b (tgt r α c (t + 1) l).1) ∨
          ((2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) ∧ CallOwnRowWide r α c b' l' t) ∨
          ∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) ∧
            (plc r α c t l).2 < rowOf w.1.col H g ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col H g) := by
  have D := O.duo
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have G := (S.exact D hg ng).1
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨⟨tm, z', home'⟩, ⟨a, ha, hI⟩, no⟩ := S.view D n8 C (D.lead t) hS
    have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z' z).trans (offs_base D.b0).symm)
    obtain ⟨h1, -⟩ := SevenHaltSix.final_look tm D.even (D.lead t) (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) (D.look hl).2.2 (O.no_wait ht) ha hI
      ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 G⟩
    exact ⟨by rw [h1, offs_base D.b0], .inl (S.done D hI no)⟩
  have hH := S.no_home O ht n8 C
  obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
  refine ⟨(le_min (by norm_num) z).trans m1, ?_⟩
  have low := rowOf_le w.1.col H g
  rcases S.lead with h | ⟨-, h | h | h⟩
  · exfalso
    have e0 := (D.look hl).1
    rcases h.2 with h | ⟨-, h, -⟩
    · linarith
    · rw [e0] at h; linarith
  · exact .inl h
  · exact .inr (.inl h)
  right; right
  have far : ∀ {q : Fin w.1.n}, InHalf r α c b' q ∧ ¬ CallStraightCaller r α c b b' l l' q → 2 / 5 ≤ offs b (plc r α c t l).1 → (plc r α c t l).2 < rowOf w.1.col H q →
      (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) ∧ (plc r α c t l).2 < rowOf w.1.col H q ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col H q := fun _ h1 h2 =>
    ⟨⟨h1, (le_min le_rfl h1).trans m1⟩, h2, m2.trans_lt h2⟩
  rcases h with h | h | ⟨h, h'⟩ | ⟨q, h1, h2, h3⟩
  rotate_left 2
  · exact .inr (.inr (.inl ⟨⟨h.1, (le_min le_rfl h.1).trans m1⟩, h'⟩))
  · exact .inr (.inr (.inr ⟨q, h1, far h1 h2.1 h3.1⟩))
  all_goals
    obtain ⟨v, s, s0, s1, ez, k⟩ := callOpen_break D.n5 (D.lead t) D.b0 (D.look hl).2.2 hH (O.no_wait ht) hS (D.inner t hg.1)
    have e1 : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + s * (offs b v.1 - offs b (plc r α c t l).1) := by rw [ez]; exact offs_mix D.b0 _ _ _
    have e2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + s * (v.2 - (plc r α c t l).2) := by rw [ez]; rfl
    have h := h.1
    rw [G] at k
    rcases k with ⟨k1, -, k3 | ⟨γ, j, ne, hj, k3⟩⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
  · exact .inl ⟨h, by rw [e2, k3]; linarith⟩
  · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl ne
    · have k2 := S.mono'
      rw [k3, min_self] at k2
      exact .inr (.inr (.inl ⟨⟨k1.ge, by rwa [k1, min_self] at m1⟩, k3.ge, k2⟩))
  · exact .inl ⟨h, by rw [e2, k1]; linarith⟩
  · have : 2 / 5 < offs b (plc r α c t l).1 := lt_of_le_of_ne (not_lt.1 fun k => k3 ⟨k, by linarith⟩) (Ne.symm k1)
    exact .inr (.inl ⟨this, by rw [e1, k2]; linarith⟩)
  · linarith
  · linarith
  · rcases k2 with k2 | k2
    · exact .inr (.inr (.inr ⟨g, ⟨hg, ng⟩, far ⟨hg, ng⟩ h.le (by linarith)⟩))
    · linarith
  · exact .inr (.inl ⟨h, by rw [e1, k2]; linarith⟩)

/-- **A call that a follower reads from `l` inside**: it is for `d`, to its own row. -/
theorem CallOwnRowHang.call (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (z : offs b (plc r α c t l).1 < 0) (hj : InHalf r α c b j)
    {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c t j).1 k)
    (good : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ j → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) :
    Ξ = H ∧ j = d ∧ k = rk (palette w.1.col) (w.1.col d) := by
  have hd := S.half
  have bx := (S.lead.inside z).1
  obtain ⟨i, hi, ij, id'⟩ := third_in D n8 j d
  have gi := good i (D.inner t hi.1).foll (own_at D hi) ij
  have at' : (plc r α c t i).2 = rowOf w.1.col H i ∨ (plc r α c t i).2 = H := by
    rcases S.foll i hi.1 with h | h | h | h
    exacts [.inl h.1, absurd h.2.1 (not_le.2 z), absurd h.1 id', .inr h.2.1]
  have col : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
  rw [D.column t hj.1] at hs
  obtain ⟨s1, s2, s3, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (col hj.1) hj.2 (Inner.foll hj.1) k1 k2
  rw [← hs] at s1 s2 s3 s4
  obtain ⟨-, d2, d3, d4⟩ := sig_facts (H := H) D hd
  have c2 := callStraight_high D hd bx
  have c3 := bx.2.2
  have hr := rowOf_le w.1.col H i
  have hr' := rowOf_sub (w := w) Ξ H i
  obtain rfl : Ξ = H := by
    rcases at' with h' | h' <;> rw [h'] at gi <;> rcases gi with h | h <;> linarith
  have e1 := bx.point D.b0 d4 s4 s1
  obtain ⟨-, a2, a3⟩ := signals_decode (K := palette w.1.col) (Q := ∅) (Q' := ∅) (T := ((plc r α c 0 j).1, 0)) (T' := ((plc r α c 0 d).1, 0)) (D.lead 0).1
    (col hj.1) (col hd.1) ⟨hs, k1, k2, hj.2, Inner.foll hj.1, by simp⟩ ⟨e1, rk_pos (mem_palette w.1.col d), rk_le _ _, hd.2, Inner.foll hd.1, by simp⟩
  exact ⟨rfl, SevenLastHomeOutSkewed.same_col (t := 0) D hj.1 hd.1 a2, a3⟩

/-- **A look of a follower `i`.**  It stays; or it is `d` and `l` calls it to its row; or it is near its row, and it goes towards it, or as a caller beside it; or it is `d` near the row of another colour. -/
theorem CallOwnRowHang.look_foll (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hi : Fo r α c i)
    (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i ∨
      (i = d ∧ offs b (plc r α c t l).1 < 0 ∧ rowOf w.1.col H d ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∨
      (CallStraightOut r α c b l t ∧ |gap w.1.col (plc r α c t) H i| ≤ 1 / 4 ∧
        ((∃ s, 0 ≤ s ∧ s ≤ 1 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + s * (rowOf w.1.col H i - (plc r α c t i).2)) ∨
          (CallStraightCaller r α c b b' l l' i ∧ |(tgt r α c (t + 1) i).2 - rowOf w.1.col H i| ≤ 1 / 4))) ∨
      (i = d ∧ CallStraightOut r α c b l t ∧ ¬ |gap w.1.col (plc r α c t) H d| ≤ 1 / 4 ∧ ∃ a ∈ palette w.1.col, a ≠ w.1.col d ∧ |(plc r α c t i).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4 ∧
        |(tgt r α c (t + 1) i).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4) := by
  have D := O.duo
  have hi' := D.inner t hi
  have hT := (D.look hl).2.2
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.out'.1).trans (offs_base D.b0').symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home O ht n8 C) hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, z1, z2⟩
  · exact .inl h
  swap
  · -- a signal
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 : offs β (plc r α c t p).1 < 0 := lt_of_le_of_ne z fun h => by
        have h := offs_inj D.b0 (h.trans (offs_base D.b0).symm)
        rw [hs] at h
        exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2 h
      have hj : InHalf r α c β i := ⟨hi, by rw [← D.column t hi]; exact own⟩
      obtain ⟨rfl, rfl, rfl⟩ := S.call D n8 h0 hj k1 k2 hs good
      exact .inr (.inl ⟨rfl, h0, z1, z2⟩)
    · rw [hs] at home'
      exact absurd home' (SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2)
  -- both leaders are on their base columns
  rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, X, V, γ, s, c0, c1, hz, hs, ne⟩
  · exact .inl h
  have clo : ∀ {f : Fin w.1.n} {β : ℝ} {p : Fin w.1.n}, Fo r α c f → Leads (plc r α c t) β p → w.1.col p = w.1.col f →
      (∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β|) → CallStraightClose r α c b b' i (w.1.col l) (w.1.col l') f := by
    intro f β p hf hp cp cl
    refine ⟨β, w.1.col p, (D.third hp).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), cp.symm, fun k ki hk ck => ?_⟩
    have := cl k ki (D.inner t hk).foll ck
    rwa [D.column t hf, D.column t hk] at this
  obtain ⟨rfl, no⟩ := callStraight_level D n8 S.half (fun f hf => (S.foll f hf).place) (fun f hf fi => by
      obtain ⟨h1, h2⟩ := V.others f fi (D.inner t hf).foll
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨β, p, hp, cp, -, cl, -⟩ := h2 h
      exact clo hf hp cp cl) i (fun g hg gi => ⟨gi, fun ⟨β, a', h, ca, cl⟩ => ⟨β, a', h, ca, fun k _ hk ck => cl k (foll_ne D hk).1 hk ck⟩⟩)
  have own := V.own.1
  have own' := abs_le.1 own
  have noi : (plc r α c t i).2 ≠ X := fun h => by
    have hr : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    rw [h] at own'; unfold row at own'; linarith
  have out : CallStraightOut r α c b l t := by
    rcases S.lead with ⟨-, h | ⟨-, -, h⟩⟩ | h
    · rw [home b l (D.lead t), offs_base D.b0] at h; exact absurd h (lt_irrefl _)
    · by_cases di : d = i
      · exact absurd (di ▸ h.1) noi
      · exact absurd h.1 (no d S.half.1 di)
    · exact h.1
  have near : ∀ {R : ℝ}, |(plc r α c t i).2 - R| ≤ 1 / 4 → R = row X (rk (palette w.1.col) a) → |(tgt r α c (t + 1) i).2 - R| ≤ 1 / 4 := fun {R} h1 h2 => by
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 hs
    rw [hz, ← h2]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  by_cases ca : a = w.1.col i
  · have rw' : rowOf w.1.col X i = row X (rk (palette w.1.col) a) := by rw [ca]; rfl
    have g1 : |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := by rw [rw']; exact own
    refine .inr (.inr (.inl ⟨out, g1, ?_⟩))
    by_cases s0 : s = 0
    · exact .inl ⟨γ, c0, c1, by rw [hz, s0, add_zero, rw']⟩
    · right
      obtain ⟨β, p, hp, cp, cl⟩ := ne s0
      refine ⟨⟨β, w.1.col p, (D.third hp).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), by rw [cp, ca], fun k _ hk ck => ?_⟩, near g1 rw'⟩
      by_cases ki : k = i
      · rw [ki]
      have := cl k ki (D.inner t hk).foll (ck.trans ca.symm)
      rwa [D.column t hi, D.column t hk] at this
  · have far : ¬ |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun h => by
      have h := abs_le.1 h
      unfold gap rowOf at h
      exact ca (callStraight_hue (X := X) V.mem (mem_palette _ i) (abs_lt.2 ⟨by linarith, by linarith⟩))
    have di : i = d := by
      rcases S.foll i hi with h | h | h | h
      · exact absurd (by unfold gap; rw [h.1, sub_self, abs_zero]; norm_num) far
      · exact absurd h.1.2.1 far
      · exact h.1
      · exact absurd h.2.1 noi
    exact .inr (.inr (.inr ⟨di, out, di ▸ far, a, V.mem, di ▸ ca, own, near own rfl⟩))

/-! ## 3. One event -/

/-- One event keeps `d` done, and at rest on `H` while `l` goes in. -/
theorem CallOwnRowHang.next_foll (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (out : CallStraightOut r α c b l t → CallStraightOut r α c b l (t + 1)) (hf : Fo r α c f) : CallStraightFoll r α c b b' l l' H d (t + 1) f ∧
      (f = d → (CallStraightDone r α c b b' l l' H d t → CallStraightDone r α c b b' l l' H d (t + 1)) ∧
        (0 ≤ offs b (plc r α c t l).1 → offs b (tgt r α c t l).1 < 0 → At r α c H t d → At r α c H (t + 1) d)) := by
  have D := O.duo
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · refine ⟨(S.foll f hf).move out b0 b1 e1 e2, fun fd => ?_⟩
    subst fd
    have rest : ∀ {y}, At r α c y t f → At r α c y (t + 1) f := fun h =>
      ⟨by rw [e1]; show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [h.1, h.2]; ring, by rw [e2]; exact h.2⟩
    exact ⟨fun h => h.imp rest fun h => ⟨h.1, callLeft_gap h.2.1 h.2.2 b0 b1 e1, by unfold gap; rw [e2]; exact h.2.2⟩, fun _ _ => rest⟩
  -- `f` looks
  rcases S.look_foll O ht n8 C hf hl with h | ⟨rfl, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨rfl, h0, h1, a, ha, ne, h2, h3⟩
  · -- it stays
    have rest : ∀ {y}, At r α c y t f → At r α c y (t + 1) f := fun k => ⟨by rw [e1]; exact k.1, by rw [h]; exact k.1⟩
    have near : CallStraightNear r α c H t f → CallStraightNear r α c H (t + 1) f := fun k => ⟨by rw [e1]; exact k.1, by unfold gap; rw [h]; exact k.1⟩
    refine ⟨?_, fun fd => ?_⟩
    · rcases S.foll f hf with k | k | ⟨rfl, k⟩ | k
      · exact .inl (rest k)
      · exact .inr (.inl ⟨⟨k.1.1, near k.1.2⟩, out k.2⟩)
      · exact .inr (.inr (.inl ⟨rfl, by rw [e1]; exact k.1, by rw [h]; exact k.1, .inl (by rw [h, e1])⟩))
      · exact .inr (.inr (.inr ⟨k.1, rest k.2⟩))
    · subst fd
      exact ⟨fun k => k.imp rest fun k => ⟨k.1, near k.2⟩, fun _ _ => rest⟩
  · -- `l` calls it
    have pl : rowOf w.1.col H f ≤ (plc r α c t f).2 := h1.trans h2
    refine ⟨.inr (.inr (.inl ⟨rfl, by rw [e1]; exact pl, h1, .inl (by rw [e1]; exact h2)⟩)), fun _ => ⟨fun k => ?_, fun k => absurd k (not_le.2 h0)⟩⟩
    rcases k with k | k
    · exact .inl ⟨by rw [e1]; exact k.1, le_antisymm (h2.trans k.1.le) h1⟩
    · refine .inr ⟨k.1, by rw [e1]; exact k.2.1, ?_⟩
      have k := abs_le.1 k.2.1
      unfold gap at k ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- near its row
    have h1' := abs_le.1 h1
    unfold gap at h1'
    have nr : CallStraightNear r α c H (t + 1) f := by
      refine ⟨by rw [e1]; exact h1, ?_⟩
      unfold gap
      rcases h2 with ⟨s, s0, s1, h2⟩ | h2
      · rw [h2]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · exact h2.2
    have ex : At r α c (rowOf w.1.col H f) t f → At r α c (rowOf w.1.col H f) (t + 1) f ∨ CallStraightCaller r α c b b' l l' f := fun k => by
      rcases h2 with ⟨s, s0, s1, h2⟩ | h2
      · exact .inl ⟨by rw [e1]; exact k.1, by rw [h2, k.1]; ring⟩
      · exact .inr h2.1
    refine ⟨?_, fun fd => ?_⟩
    · rcases S.foll f hf with k | k | ⟨rfl, k⟩ | k
      · exact (ex k).imp id fun k => .inl ⟨⟨k, nr⟩, out h0⟩
      · exact .inr (.inl ⟨⟨k.1.1, nr⟩, out h0⟩)
      · rcases h2 with ⟨s, s0, s1, h2⟩ | h2
        · have k1 := k.1
          refine .inr (.inr (.inl ⟨rfl, by rw [e1]; exact k1, ?_, .inl ?_⟩))
          · rw [h2]; nlinarith
          · rw [h2, e1]; nlinarith
        · exact .inr (.inl ⟨⟨h2.1, nr⟩, out h0⟩)
      · exfalso
        have := rowOf_le w.1.col H f
        rw [k.2.1] at h1'; linarith
    · subst fd
      refine ⟨fun k => ?_, fun _ k => absurd h0.2 (not_le.2 k)⟩
      rcases k with k | k
      · exact (ex k).imp id fun k => ⟨k, nr⟩
      · exact .inr ⟨k.1, nr⟩
  · -- `d` near the row of another colour
    refine ⟨?_, fun _ => ⟨fun k => absurd k.near h1, fun _ k => absurd h0.2 (not_le.2 k)⟩⟩
    have pl : rowOf w.1.col H f ≤ (plc r α c t f).2 := by
      rcases S.foll f hf with k | k | k | k
      · exact k.1.ge
      · exact absurd k.1.2.1 h1
      · exact k.2.1
      · rw [k.2.1]; linarith [rowOf_le w.1.col H f]
    refine .inr (.inr (.inl ⟨rfl, by rw [e1]; exact pl, ?_, .inr ⟨a, ha, ne, by rw [e1]; exact h2, h3⟩⟩))
    by_contra lt
    have lt := not_le.1 lt
    have k2 := abs_le.1 h2
    have k3 := abs_le.1 h3
    unfold rowOf at pl lt
    exact ne (callStraight_hue (X := H) ha (mem_palette _ f) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- `l` stays not inside. -/
theorem CallOwnRowHang.next_out (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (h : CallStraightOut r α c b l t) : CallStraightOut r α c b l (t + 1) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · exact ⟨by rw [e1]; exact mix_out D.b0 h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩
  · exact ⟨by rw [e1]; exact h.1, (S.look_out O ht n8 C hl h.1).1⟩

/-- `l` when it does not look. -/
theorem CallOwnRowLead.move (h : CallOwnRowLead r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (e1 : plc r α c (t + 1) l = partWay (plc r α c t l) (tgt r α c t l) β) (e2 : tgt r α c (t + 1) l = tgt r α c t l)
    (done : CallStraightDone r α c b b' l l' H d t → CallStraightDone r α c b b' l l' H d (t + 1))
    (rest : 0 ≤ offs b (plc r α c t l).1 → offs b (tgt r α c t l).1 < 0 → At r α c H t d → At r α c H (t + 1) d)
    (low : (plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l')
    (both : CallOwnRowWide r α c b' l' t → CallOwnRowWide r α c b' l' (t + 1)) : CallOwnRowLead r α c b b' l l' H d (t + 1) := by
  have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
  have o2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
  · have bx := h1.mix D.b0 h2 b0 b1
    rw [← e1] at bx
    have bx' := h2
    rw [← e2] at bx'
    rcases lt_or_ge (offs b (plc r α c (t + 1) l).1) 0 with z | z
    · exact .inl ⟨⟨bx, bx'⟩, .inl z⟩
    rcases h3 with h3 | ⟨h3, h4, h5⟩
    · refine .inr ⟨⟨z, ?_⟩, .inr (.inr (.inl ⟨callStraight_high D hd bx, callStraight_high D hd bx'⟩))⟩
      rw [e2]; rw [o] at z
      by_contra k
      have k := not_le.1 k
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 b1) (neg_pos.2 h3), mul_nonneg b0 (neg_pos.2 k).le]
    · exact .inl ⟨⟨bx, bx'⟩, .inr ⟨z, by rw [e2]; exact h4, rest h3 h4 h5⟩⟩
  · refine .inr ⟨⟨by rw [e1]; exact mix_out D.b0 h1.1 h1.2 b0 b1, by rw [e2]; exact h1.2⟩, ?_⟩
    have up : ∀ {y : ℝ}, y < 0 → ∀ {p q : ℝ}, p < y → q < y → p + β * (q - p) < y := fun {y} _ {p q} h h' => by
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]
    have gt : ∀ {y p q : ℝ}, y < p → y < q → y < p + β * (q - p) := fun {y p q} h h' => by
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]
    rcases h2 with h | h | h | h | ⟨h, h'⟩ | ⟨g, h3, h4, h5⟩
    · exact .inl (done h)
    · exact .inr (.inl (low h))
    · exact .inr (.inr (.inl ⟨by rw [o2]; exact callOpen_ge h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rw [o]; exact gt h.1 h.2, by rw [e2]; exact h.2⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨⟨by rw [o]; exact callOpen_ge h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩, both h'⟩))))
    · refine .inr (.inr (.inr (.inr (.inr ⟨g, h3, ⟨by rw [o]; exact callOpen_ge h4.1 h4.2 b0 b1, by rw [e2]; exact h4.2⟩, ?_, by rw [e2]; exact h5.2⟩))))
      have := gt (neg_lt_neg h5.1) (neg_lt_neg h5.2)
      rw [o2]; linarith

/-- **One event keeps the state.** -/
theorem CallOwnRowHang.next (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') :
    CallOwnRowHang r α c b b' l l' H d (t + 1) := by
  have D := O.duo
  have out := S.next_out O ht n8 C
  have F := fun f hf => S.next_foll (f := f) O ht n8 C out hf
  obtain ⟨done, rest⟩ := (F d S.half.1).2 rfl
  have hH := S.no_home O ht n8 C
  -- `l'`
  obtain ⟨o', m', lo, dn, under, wide⟩ : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) ∧
      min (2 / 5) (offs b' (plc r α c (t + 1) l').1) ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 < H ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c (t + 1) l').2 ∧
        ((plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l') ∧ (CallOwnRowWide r α c b' l' t → CallOwnRowWide r α c b' l' (t + 1)) := by
    have dn := S.down
    have mo := S.mono'
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
      have o2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      have le : (plc r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by rw [o2]; nlinarith
      refine ⟨⟨by rw [e1]; exact mix_out D.b0' S.out'.1 S.out'.2 b0 b1, by rw [e2]; exact S.out'.2⟩, ?_, le.trans_lt S.low, ?_, le.trans_lt, fun h => ⟨?_, by rw [e2]; exact h.2⟩⟩
      · rw [e2]
        rcases le_or_gt (2 / 5) (offs b' (tgt r α c t l').1) with h | h
        · exact (min_le_left _ _).trans h
        · have h1 := (min_le_iff.1 mo).resolve_left (not_le.2 h)
          refine (min_le_right _ _).trans ?_
          rw [o]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
      · rw [e2, o2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 dn)]
      · rw [o]; exact callOpen_ge h.1 h.2 b0 b1
    · obtain ⟨h1, h2⟩ := S.look' O ht n8 C hl
      have m : min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c (t + 1) l').1 := by
        by_cases hS : Snd w.1.col (plc r α c t) l'
        · obtain ⟨⟨-, -, home'⟩, -⟩ := S.view D n8 C (D.lead' t) hS
          refine (min_le_right _ _).trans ?_
          rw [home', offs_base D.b0']; exact h1
        · exact (D.bad_mono hl ⟨hH, hS⟩).1
      refine ⟨⟨by rw [e1]; exact S.out'.1, h1⟩, by rw [e1]; exact m, by rw [e1]; exact S.low, by rw [e1]; exact h2, by rw [e1]; exact id, fun h => ⟨by rw [e1]; exact h.1, (le_min le_rfl h.1).trans m⟩⟩
  have L : CallOwnRowLead r α c b b' l l' H d (t + 1) ∧ (0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1) := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨S.lead.move D S.half b0 b1 e1 e2 done rest under wide, fun h => ?_⟩
      have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
      rw [e2]
      by_contra k
      have k := not_lt.1 k
      have p := not_lt.1 fun p => absurd (S.mono p) (not_lt.2 k)
      rw [o] at h
      nlinarith [mul_nonneg b0 (neg_nonneg.2 k), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 p)]
    rcases lt_or_ge (offs b (plc r α c t l).1) 0 with z | z
    · exact ⟨.inl ⟨by rw [e1]; exact ⟨(S.lead.inside z).1, (S.look_in O ht n8 C hl z).1⟩, .inl (by rw [e1]; exact z)⟩, fun h => by rw [e1] at h; linarith⟩
    · obtain ⟨h1, h2⟩ := S.look_out O ht n8 C hl z
      refine ⟨.inr ⟨⟨by rw [e1]; exact z, h1⟩, ?_⟩, fun h => ?_⟩
      · rcases h2 with h | h | h | h | ⟨h, h'⟩ | h
        · exact .inl (done h)
        · exact .inr (.inl (under h))
        · unfold CallOwnRowSafe; rw [e1]; exact .inr (.inr (.inl h))
        · unfold CallOwnRowSafe; rw [e1]; exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨⟨by rw [e1]; exact h.1, h.2⟩, wide h'⟩))))
        · unfold CallOwnRowSafe; rw [e1]; exact .inr (.inr (.inr (.inr (.inr h))))
      · rw [e1] at h
        have nS : ¬ Snd w.1.col (plc r α c t) l := fun hS => absurd h (not_lt.2 (S.view D n8 C (D.lead t) hS).1.2.1)
        exact (lt_min (by norm_num) h).trans_le (D.symm.bad_mono hl ⟨hH, nS⟩).1
  exact ⟨S.half, fun f hf => (F f hf).1, L.1, L.2, o', m', lo, dn⟩

/-- It lasts as long as the start is open. -/
theorem CallOwnRowHang.run (S : CallOwnRowHang r α c b b' l l' H d s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') :
    ∀ τ, s ≤ τ → τ ≤ T → CallOwnRowHang r α c b b' l l' H d τ := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => S
  | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) n8 C

/-! ## 4. A leader that is outside or below its own row -/

/-- **The leader `p` with base `β` is dead for `H`**: it is outside, place and target; or it is not inside and below its own row, place and target. -/
def CallOwnRowDead (r : SepERun (axesAt δ) program w.1 w.junk) (α c β H : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (0 < offs β (plc r α c t p).1 ∧ 0 < offs β (tgt r α c t p).1) ∨
    ((0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1) ∧ (plc r α c t p).2 < rowOf w.1.col H p ∧ (tgt r α c t p).2 < rowOf w.1.col H p)

/-- A look of `l` that is not inside: it stays so and does not go up. -/
theorem CallOwnRowHang.look_flat (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l)
    (z : 0 ≤ offs b (plc r α c t l).1) : 0 ≤ offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 ≤ (plc r α c t l).2 := by
  have D := O.duo
  refine ⟨(S.look_out O ht n8 C hl z).1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · exact (D.symm.bad_mono hl ⟨S.no_home O ht n8 C, hS⟩).2
  obtain ⟨⟨tm, z', home'⟩, ⟨a, ha, hI⟩, -⟩ := S.view D n8 C (D.lead t) hS
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z' z).trans (offs_base D.b0).symm)
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  refine (SevenHaltSix.final_look tm D.even (D.lead t) (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) (D.look hl).2.2 (O.no_wait ht) ha hI
    ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 (S.exact D hg ng).1⟩).2 fun β p hp => ?_
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨f, hf, h⟩ := C.lead; exact ⟨f, (D.inner t hf).foll, h⟩
  · obtain ⟨f, hf, h⟩ := C.lead'; exact ⟨f, (D.inner t hf).foll, h⟩

/-- One event keeps a leader dead, if its looks keep it outside, or do not bring it in or up. -/
theorem CallOwnRowDead.next {β : ℝ} (h : CallOwnRowDead r α c β H p t) (D : Duo r α c e b b' l l') (hb : β ≠ 0)
    (far : r.Looks t p → 0 < offs β (plc r α c t p).1 → 0 < offs β (tgt r α c (t + 1) p).1)
    (flat : r.Looks t p → 0 ≤ offs β (plc r α c t p).1 → 0 ≤ offs β (tgt r α c (t + 1) p).1 ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2) :
    CallOwnRowDead r α c β H p (t + 1) := by
  unfold CallOwnRowDead
  rcases D.one t p with ⟨s, s0, s1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have o : offs β (plc r α c (t + 1) p).1 = offs β (plc r α c t p).1 + s * (offs β (tgt r α c t p).1 - offs β (plc r α c t p).1) := by rw [e1]; exact offs_mix hb _ _ _
    have o2 : (plc r α c (t + 1) p).2 = (plc r α c t p).2 + s * ((tgt r α c t p).2 - (plc r α c t p).2) := by rw [e1]; rfl
    rw [e2, o, o2]
    exact h.imp (fun h => ⟨callOpen_gt h.1 h.2 s0 s1, h.2⟩) fun h => ⟨⟨callOpen_ge h.1.1 h.1.2 s0 s1, h.1.2⟩, callOpen_lt h.2.1 h.2.2 s0 s1, h.2.2⟩
  · rw [e1]
    exact h.imp (fun h => ⟨h.1, far hl h.1⟩) fun h => ⟨⟨h.1.1, (flat hl h.1.1).1⟩, h.2.1, (flat hl h.1.1).2.trans_lt h.2.1⟩

/-- **If `l'` is dead, `l` has no good view.** -/
theorem CallOwnRowHang.blind (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (h : CallOwnRowDead r α c b' H l' t) : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  obtain ⟨⟨tm, -, home'⟩, ⟨a, -, hI⟩, -⟩ := S.view D n8 C (D.lead t) hS
  rcases h with h | h
  · have := h.1
    rw [home', offs_base D.b0'] at this
    exact lt_irrefl _ this
  · exact absurd h.2.1 (not_lt.2 (callStraight_low D tm home' S.low hI (fun f hf => (foll_ne D hf).1) (by rw [ite_eq_right (lead_ne D).symm]) C.lead').1)

/-- **If `l` is dead, `l'` has no good view.** -/
theorem CallOwnRowHang.blind' (S : CallOwnRowHang r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (h : CallOwnRowDead r α c b H l t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨⟨tm, z, -⟩, ⟨a, -, hI⟩, -⟩ := S.view D n8 C (D.lead' t) hS
  rcases h with h | h
  · exact absurd h.1 (not_lt.2 z)
  · have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z h.1.1).trans (offs_base D.b0).symm)
    exact absurd h.2.1 (not_lt.2 (callStraight_low D.symm tm home (h.2.1.trans (by linarith [rowOf_le w.1.col H l])) hI (fun f hf => (foll_ne D hf).2) (by rw [ite_eq_right (lead_ne D)]) C.lead).1)

/-- **From a state with a dead leader the start is over in time.** -/
theorem CallOwnRowHang.dead_ends (S : CallOwnRowHang r α c b b' l l' H d s) (h : CallOwnRowDead r α c b' H l' s ∨ CallOwnRowDead r α c b H l s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (C : CallStraightHues r α c l l') (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run := S.run O n8 C
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have hH := fun τ a1 (a2 : τ ≤ T) => (run τ a1 a2).no_home O a2 n8 C
  have rest := fun τ a1 (a2 : τ ≤ T) => (run τ a1 a2).exact D hg ng
  rcases h with h | h
  · have dead : ∀ τ, s ≤ τ → τ ≤ T → CallOwnRowDead r α c b' H l' τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => h
      | succ τ hτ ih =>
        intro k
        have R := run τ hτ (by omega)
        refine (ih (by omega)).next D D.b0' (fun hl z => ?_) fun hl _ => R.look' O (by omega) n8 C hl
        exact (lt_min (by norm_num) z).trans_le (D.bad_mono hl ⟨hH τ hτ (by omega), SevenMixed.out_not_snd (D.lead' τ) z D.b0' l'⟩).1
    exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) O.symm hB.symm hN hJ hg.1 hH (fun τ a1 a2 _ => (run τ a1 a2).blind D n8 C (dead τ a1 a2)) rest hE
  · have dead : ∀ τ, s ≤ τ → τ ≤ T → CallOwnRowDead r α c b H l τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => h
      | succ τ hτ ih =>
        intro k
        have R := run τ hτ (by omega)
        refine (ih (by omega)).next D D.b0 (fun hl z => ?_) fun hl z => R.look_flat O (by omega) n8 C hl z
        exact (lt_min (by norm_num) z).trans_le (D.symm.bad_mono hl ⟨hH τ hτ (by omega), SevenMixed.out_not_snd (D.lead τ) z D.b0 l⟩).1
    exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) O hB hN hJ hg.1 hH (fun τ a1 a2 _ => (run τ a1 a2).blind' D n8 C (dead τ a1 a2)) rest hE

/-- **The leader `p` aims outside, or, not inside, below its own row.** -/
def CallOwnRowDoom (r : SepERun (axesAt δ) program w.1 w.junk) (α c β H : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  0 < offs β (tgt r α c t p).1 ∨ (0 ≤ offs β (tgt r α c t p).1 ∧ (tgt r α c t p).2 < rowOf w.1.col H p)

/-- **Then the start is over in time**: within an epoch this leader is there. -/
theorem CallOwnRowHang.doom_ends (S : CallOwnRowHang r α c b b' l l' H d s) (h : CallOwnRowDoom r α c b' H l' s ∨ CallOwnRowDoom r α c b H l s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (C : CallStraightHues r α c l l') (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have go : ∀ {β : ℝ} {p}, CallOwnRowDoom r α c β H p s → ∃ v, s ≤ v ∧ v ≤ u ∧ CallOwnRowDead r α c β H p v := fun {β p} h => by
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := look_first D E p
    refine ⟨v, v1, by omega, ?_⟩
    unfold CallOwnRowDead; rw [v3, v4]
    exact h.imp (fun h => ⟨h, h⟩) fun h => ⟨⟨h.1, h.1⟩, h.2, h.2⟩
  rcases h with h | h
  · obtain ⟨v, v1, v2, k⟩ := go h
    exact (S.run O n8 C v v1 (by omega)).dead_ends (.inl k) O n8 C hB hN hJ (epochs_earlier v2 hE)
  · obtain ⟨v, v1, v2, k⟩ := go h
    exact (S.run O n8 C v v1 (by omega)).dead_ends (.inr k) O n8 C hB hN hJ (epochs_earlier v2 hE)

/-! ## 5. The way still to go -/

/-- **The way that a leader still has to go to its own row `R`** if it aims at `z`: sideways as long as it is inside, then down from `H`. -/
def callOwnRowWay (b R H : ℝ) (z : ℝ × ℝ) : ℝ := if offs b z.1 < 0 then H - R - offs b z.1 else z.2 - R

/-- The sum for both leaders. -/
def callOwnRowSum (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : ℝ :=
  callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c t l) + callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c t l')

theorem callOwnRow_row (col : Fin w.1.n → Fin w.1.m) (H : ℝ) (p : Fin w.1.n) : H - (palette col).card - 1 / 2 ≤ rowOf col H p := by
  have : (rk (palette col) (col p) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  unfold rowOf row; linarith

/-- A leader that is not doomed has a way that is not negative. -/
theorem callOwnRow_nonneg {β : ℝ} (h : ¬ CallOwnRowDoom r α c β H p t) : 0 ≤ callOwnRowWay β (rowOf w.1.col H p) H (tgt r α c t p) := by
  have := rowOf_le w.1.col H p
  unfold callOwnRowWay
  split_ifs with k
  · linarith
  · have := not_lt.1 fun k' => h (.inr ⟨not_lt.1 k, k'⟩)
    linarith

/-- **A bad look of a leader on its base column**: it aims outside, or below its own row, or at least a step down. -/
theorem callOwnRow_drop (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (z : offs b' (plc r α c t l').1 = 0) (hg : Fo r α c g) (gl : (plc r α c t g).2 ≤ H - 1) :
    0 < offs b' (tgt r α c (t + 1) l').1 ∨ (tgt r α c (t + 1) l').2 < rowOf w.1.col H l' ∨ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α := by
  have D := O.duo
  have hρ := D.step_pos
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, eo, eh, hd⟩ := O.bad_look ht hl hH hS
  have w1 := (hW g (D.inner t hg)).trans gl
  have hr := callOwnRow_row w.1.col H l'
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rw [z] at hA eo hd
  have away : 0 < o₁ → h₁ = (plc r α c t l').2 → 0 < offs b' (tgt r α c (t + 1) l').1 := fun h1 h2 => by
    rw [h2, sub_self, mul_zero, add_zero] at eh
    rcases b0.eq_or_lt with rfl | b0
    · exfalso
      rcases hd with hd | hd
      · norm_num at hd
      · rw [eo, eh] at hd
        have : 0 < (δ / α) ^ 2 := pow_pos hρ 2
        have := hd.trans (le_of_eq (by ring : _ = (0 : ℝ)))
        linarith
    · rw [eo]; nlinarith [mul_pos b0 h1]
  rcases hA with ⟨h, -⟩ | ⟨-, -, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h, h1, h2⟩
  · norm_num at h
  · exact .inl (away (by rw [h1]; norm_num) h2)
  · exact .inl (away (by rw [h1]; norm_num) h2)
  · right
    rcases hd with rfl | hd
    · left; rw [eh, h2]; linarith
    · right
      rw [eo, h1, eh] at hd
      have pos : 0 ≤ β * ((plc r α c t l').2 - h₁) := mul_nonneg b0 (by rw [h2]; linarith)
      have := callOwnRow_root (ρ := δ / α) pos (hd.trans (le_of_eq (by ring)))
      rw [eh]; linarith

/-- **One event does not make the way of `l` longer, and a bad look makes it shorter by a step**, if `l` is not doomed then. -/
theorem CallOwnRowHang.step (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (nd : ¬ CallOwnRowDoom r α c b H l (t + 1)) :
    callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c (t + 1) l) ≤ callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c t l) ∧
      (r.Looks t l → ¬ Snd w.1.col (plc r α c t) l →
        callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c (t + 1) l) ≤ callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c t l) - δ / α) := by
  have D := O.duo
  by_cases hl : r.Looks t l
  swap
  · obtain ⟨-, -, -, -, e2⟩ := (D.one t l).resolve_right fun h => hl h.1
    exact ⟨by rw [e2], fun h => absurd h hl⟩
  have hH := S.no_home O ht n8 C
  have n1 : offs b (tgt r α c (t + 1) l).1 ≤ 0 := not_lt.1 fun k => nd (.inl k)
  have n2 : 0 ≤ offs b (tgt r α c (t + 1) l).1 → rowOf w.1.col H l ≤ (tgt r α c (t + 1) l).2 := fun k => not_lt.1 fun k' => nd (.inr ⟨k, k'⟩)
  rw [(D.look hl).1]
  unfold callOwnRowWay
  rcases lt_trichotomy (offs b (plc r α c t l).1) 0 with z | z | z
  · obtain ⟨bx, k1, k2⟩ := S.look_in O ht n8 C hl z
    have top := bx.2.2
    rw [ite_eq_left z]
    refine ⟨?_, fun _ hS => ?_⟩
    · split_ifs <;> linarith
    · have k2 := (k2 hS).resolve_right (not_lt.2 n1)
      split_ifs <;> linarith
  · obtain ⟨k1, k2⟩ := S.look_flat O ht n8 C hl z.ge
    rw [ite_eq_right (not_lt.2 k1), ite_eq_right (by rw [z]; exact lt_irrefl _)]
    refine ⟨by linarith, fun _ hS => ?_⟩
    obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
    rcases callOwnRow_drop (H := H) O.symm ht hl hH hS z hg.1 (by rw [(S.exact D hg ng).1]; linarith [rowOf_le w.1.col H g]) with h | h | h
    · exact absurd h (not_lt.2 n1)
    · exact absurd h (not_lt.2 (n2 k1))
    · linarith
  · exfalso
    exact absurd ((lt_min (by norm_num) z).trans_le (D.symm.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead t) z D.b0 l⟩).1) (not_lt.2 n1)

/-- **The same for `l'`.** -/
theorem CallOwnRowHang.step' (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (nd : ¬ CallOwnRowDoom r α c b' H l' (t + 1)) :
    callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c (t + 1) l') ≤ callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c t l') ∧
      (r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l' →
        callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c (t + 1) l') ≤ callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c t l') - δ / α) := by
  have D := O.duo
  by_cases hl : r.Looks t l'
  swap
  · obtain ⟨-, -, -, -, e2⟩ := (D.one t l').resolve_right fun h => hl h.1
    exact ⟨by rw [e2], fun h => absurd h hl⟩
  have hH := S.no_home O ht n8 C
  have n1 : offs b' (tgt r α c (t + 1) l').1 ≤ 0 := not_lt.1 fun k => nd (.inl k)
  obtain ⟨k1, k2⟩ := S.look' O ht n8 C hl
  have n2 : rowOf w.1.col H l' ≤ (tgt r α c (t + 1) l').2 := not_lt.1 fun k' => nd (.inr ⟨k1, k'⟩)
  rw [(D.look hl).1]
  unfold callOwnRowWay
  rw [ite_eq_right (not_lt.2 k1), ite_eq_right (not_lt.2 S.out'.1)]
  refine ⟨by linarith, fun _ hS => ?_⟩
  rcases S.out'.1.eq_or_lt with z | z
  swap
  · exact absurd ((lt_min (by norm_num) z).trans_le (D.bad_mono hl ⟨hH, hS⟩).1) (not_lt.2 n1)
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  rcases callOwnRow_drop (H := H) O ht hl hH hS z.symm hg.1 (by rw [(S.exact D hg ng).1]; linarith [rowOf_le w.1.col H g]) with h | h | h
  · exact absurd h (not_lt.2 n1)
  · exact absurd h (not_lt.2 n2)
  · linarith

/-- **The way at the start is at most `J` steps.** -/
theorem CallOwnRowHang.short (S : CallOwnRowHang r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) : callOwnRowSum r α c b b' l l' H t ≤ J * (δ / α) := by
  have D := O.duo
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have rel := (((O.rels hB).2 t ht).1 g (D.inner t hg.1)).2.1
  rw [(S.exact D hg ng).1] at rel
  have h0 := hB.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have r0 := rowOf_le w.1.col H g
  have r1 := callOwnRow_row w.1.col H l
  have r2 := callOwnRow_row w.1.col H l'
  have h2 : callOwnRowWay b' (rowOf w.1.col H l') H (tgt r α c t l') ≤ (palette w.1.col).card + 1 / 2 := by
    unfold callOwnRowWay
    rw [ite_eq_right (not_lt.2 S.out'.2)]
    linarith [S.down, S.low]
  have h1 : callOwnRowWay b (rowOf w.1.col H l) H (tgt r α c t l) ≤ B + 5 * (palette w.1.col).card + 6 := by
    unfold callOwnRowWay
    split_ifs with z
    · have bx : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l) := by
        rcases S.lead with h | h
        · exact h.1.2
        · exact absurd h.1.2 (not_le.2 z)
      obtain ⟨p1, p2, p3, p4⟩ := sig_facts (H := H) D S.half
      have b1 : offs b (signalFor w.1.col (plc r α c 0) b H d).1 ≤ offs b (tgt r α c t l).1 := bx.1
      have : -1 ≤ offs b (signalFor w.1.col (plc r α c 0) b H d).1 := by nlinarith [sq_nonneg (H - (signalFor w.1.col (plc r α c 0) b H d).2)]
      linarith
    · linarith
  unfold callOwnRowSum
  linarith

/-! ## 6. The start is over -/

/-- **Within a stretch of `43 · size` epochs some leader has a bad look**, else the start would be over; so the way gets shorter by a step. -/
theorem CallOwnRowHang.stretch {T₁ : ℕ} (S : CallOwnRowHang r α c b b' l l' H d s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (E₁ : r.EpochsBetween (43 * SevenStartEnds.size δ w.1) s T₁) (E₂ : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) T₁ T) :
    ∃ v, s ≤ v ∧ v ≤ T₁ ∧ 0 ≤ callOwnRowSum r α c b b' l l' H v ∧ callOwnRowSum r α c b b' l l' H v ≤ callOwnRowSum r α c b b' l l' H s - δ / α := by
  have D := O.duo
  have T₁T := epochs_le E₂
  have run := S.run O n8 C
  have nd : ∀ τ, s ≤ τ → τ ≤ T₁ → ¬ CallOwnRowDoom r α c b' H l' τ ∧ ¬ CallOwnRowDoom r α c b H l τ := fun τ a1 a2 =>
    ⟨fun k => (run τ a1 (by omega)).doom_ends (.inl k) O n8 C hB hN hJ (epochs_earlier a2 E₂), fun k => (run τ a1 (by omega)).doom_ends (.inr k) O n8 C hB hN hJ (epochs_earlier a2 E₂)⟩
  have mono : ∀ τ, s ≤ τ → τ ≤ T₁ → callOwnRowSum r α c b b' l l' H τ ≤ callOwnRowSum r α c b b' l l' H s := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ τ hτ ih =>
      intro h
      obtain ⟨n', n⟩ := nd (τ + 1) (by omega) h
      have R := run τ hτ (by omega)
      exact (add_le_add (R.step O (by omega) n8 C n).1 (R.step' O (by omega) n8 C n').1).trans (ih (by omega))
  by_contra no
  push Not at no
  have good : ∀ τ, s ≤ τ → τ < T₁ → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := by
    intro τ a1 a2 β p hp hl
    by_contra hS
    obtain ⟨n', n⟩ := nd (τ + 1) (by omega) a2
    have R := run τ a1 (by omega)
    have k := R.step O (by omega) n8 C n
    have k' := R.step' O (by omega) n8 C n'
    have m := mono τ a1 a2.le
    refine absurd (no (τ + 1) (by omega) a2 (add_nonneg (callOwnRow_nonneg n) (callOwnRow_nonneg n'))) (not_lt.2 ?_)
    unfold callOwnRowSum at m ⊢
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [k.2 hl hS, k'.1]
    · linarith [k'.2 hl hS, k.1]
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E₁
    (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by
      obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL
      exact good τ m1 m2 β q hp hl)))
    (fun τ m1 m2 β p hp => by
      obtain ⟨n', n⟩ := nd τ m1 m2
      have R := run τ m1 (by omega)
      have k := not_lt.1 fun k => n (.inl k)
      have k' := not_lt.1 fun k => n' (.inl k)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨SevenLastHomeOld.not_out D.b0 (not_lt.1 fun h => absurd (R.mono h) (not_lt.2 k)), SevenLastHomeOld.not_out D.b0 k⟩
      · exact ⟨SevenLastHomeOld.not_out D.b0' (not_lt.1 fun h => absurd ((lt_min (by norm_num) h).trans_le R.mono') (not_lt.2 k')), SevenLastHomeOld.not_out D.b0' k'⟩)
    (fun τ m1 m2 β p hp hl => by
      obtain ⟨-, ⟨a, ha, hI⟩, -⟩ := (run τ m1 (by omega)).view D n8 C hp (good τ m1 m2 β p hp hl)
      exact ⟨a, ha, H, hI⟩)
  exact O.opn x (by omega) hO

/-- The epochs from the time when `l'` has left; `S` is `SevenStartEnds.size`. -/
def callOwnRowHangEpochs (J N S : ℕ) : ℕ := J * (43 * S) + (43 * S + (1 + (J + (N + 2 + 1) + 1)))

/-- **From `CallOwnRowHang` the start is over in time.** -/
theorem CallOwnRowHang.ends (S : CallOwnRowHang r α c b b' l l' H d s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (callOwnRowHangEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have hρ := O.duo.step_pos
  have key : ∀ (k s : ℕ), CallOwnRowHang r α c b b' l l' H d s → callOwnRowSum r α c b b' l l' H s ≤ k * (δ / α) →
      r.EpochsBetween (k * (43 * SevenStartEnds.size δ w.1) + (43 * SevenStartEnds.size δ w.1 + (1 + (J + (N + 2 + 1) + 1)))) s T → False := by
    intro k
    induction k with
    | zero =>
      intro s S le hE
      rw [Nat.zero_mul, Nat.zero_add] at hE
      obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
      obtain ⟨v, -, -, v1, v2⟩ := S.stretch O n8 C hB hN hJ E₁ E₂
      push_cast at le
      linarith
    | succ k ih =>
      intro s S le hE
      obtain ⟨T₁, E₁, E₂⟩ := epochs_add (43 * SevenStartEnds.size δ w.1) (b := k * (43 * SevenStartEnds.size δ w.1) + (43 * SevenStartEnds.size δ w.1 + (1 + (J + (N + 2 + 1) + 1))))
        (epochs_fewer hE (le_of_eq (by ring)))
      have T₁T := epochs_le E₂
      obtain ⟨v, v0, v1, -, v2⟩ := S.stretch O n8 C hB hN hJ E₁ (epochs_fewer E₂ (by omega))
      push_cast at le
      exact ih v (S.run O n8 C v v0 (by omega)) (by linarith) (epochs_earlier v1 E₂)
  exact key J s S (S.short O (epochs_le hE) n8 hB hJ) hE

/-! ## 7. The state when `l'` leaves -/

/-- In a state in order `l` is not outside. -/
theorem callOwnRow_inside (S : Old r α c b' e l' H t) (D : Duo r α c e b b' l l') : offs b (plc r α c t l).1 ≤ 0 := by
  have tm := S.team
  have ray : ∀ {f : Fin w.1.n} {s : ℝ}, Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → 0 ≤ s → plc r α c t l = onWay b H (signalFor w.1.col (plc r α c t) b H f) s → offs b (plc r α c t l).1 ≤ 0 :=
    fun {f s} hf ho s0 h => by
      have hf' : Fo r α c f := D.inner 0 (inner_of tm hf)
      have hh : InHalf r α c b f := ⟨hf', by rw [← D.column t hf']; exact ho⟩
      rw [SevenLastHomeOutStale.sig_eq D hf'] at h
      rw [h]; show offs b (b + s * ((signalFor w.1.col (plc r α c 0) b H f).1 - b)) ≤ 0
      rw [offs_mix D.b0, offs_base D.b0]
      nlinarith [(sig_facts (H := H) D hh).1]
  have base : (plc r α c t l).1 = b → offs b (plc r α c t l).1 ≤ 0 := fun h => by rw [h, offs_base D.b0]
  rcases S.order with ⟨Sv, -⟩ | F
  · obtain ⟨f, hf, ho, s, s', s0, -, -, -, e1, -⟩ := Sv.lead b l (D.lead t)
    exact ray hf ho s0 e1
  · rcases F.lead b l (D.lead t) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, ss, -, e1, -⟩ | ⟨-, h, -⟩⟩
    · exact base (by rw [h])
    · exact base (by rw [h])
    · exact base h
    · exact ray hf ho (s0.trans ss) e1
    · exact base h

/-- **When `l'` has left straight down, the state is `CallOwnRowHang`.** -/
theorem callOwnRow_leaves (S : Old r α c b' e l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (under : ∀ f, InHalf r α c b' f → (plc r α c t f).2 ≤ H - 1)
    (z : (tgt r α c t l').1 = b') (lo : (tgt r α c t l').2 < H) (nl : ∀ i, ¬ r.Looks t i) (h2 : tgt r α c (t + 1) l' = tgt r α c t l')
    {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (h3 : plc r α c (t + 1) l' = partWay (b', H) (tgt r α c t l') a) : ∃ d, CallOwnRowHang r α c b b' l l' H d (t + 1) := by
  obtain ⟨d, hd, F, L⟩ := callStraight_enter S D n8 under
  have go : ∀ i, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  obtain ⟨β, b0, b1, e1, e2⟩ := go l
  obtain ⟨β', b0', b1', e1', e2'⟩ := go d
  have out : CallStraightOut r α c b l t → CallStraightOut r α c b l (t + 1) := fun h => ⟨by rw [e1]; exact mix_out D.b0 h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩
  have rest : ∀ {y}, At r α c y t d → At r α c y (t + 1) d := fun h =>
    ⟨by rw [e1']; show (plc r α c t d).2 + β' * ((tgt r α c t d).2 - (plc r α c t d).2) = _; rw [h.1, h.2]; ring, by rw [e2']; exact h.2⟩
  have hr := rowOf_le w.1.col H l'
  have p1 : (plc r α c (t + 1) l').1 = b' := by rw [h3]; show b' + a * ((tgt r α c t l').1 - b') = b'; rw [z]; ring
  have p2 : (plc r α c (t + 1) l').2 = H + a * ((tgt r α c t l').2 - H) := by rw [h3]; rfl
  have o1 : offs b' (plc r α c (t + 1) l').1 = 0 := by rw [p1, offs_base D.b0']
  have o2 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [h2, z, offs_base D.b0']
  refine ⟨d, hd, fun f hf => ?_, ?_, fun h => ?_, ⟨o1.ge, o2.ge⟩, by rw [o1, o2]; exact min_le_right _ _, by rw [p2]; nlinarith, by rw [p2, h2]; nlinarith⟩
  · obtain ⟨γ, c0, c1, k1, k2⟩ := go f
    exact (F f hf).move out c0 c1 k1 k2
  · refine (callOwnRow_lead L).move D hd b0 b1 e1 e2 (fun h => h.imp rest fun h => ⟨h.1, callLeft_gap h.2.1 h.2.2 b0' b1' e1', by unfold gap; rw [e2']; exact h.2.2⟩) (fun _ _ => rest) (fun h => ?_) fun h => ?_
    · rw [S.place] at h
      have h : H < rowOf w.1.col H l' := h
      linarith
    · have h := h.1
      rw [S.place] at h
      have h : 2 / 5 ≤ offs b' b' := h
      rw [offs_base D.b0'] at h; norm_num at h
  · have p := callOwnRow_inside S D
    have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    rw [e2]
    by_contra k
    have k := not_lt.1 k
    rw [o] at h
    nlinarith [mul_nonneg b0 (neg_nonneg.2 k), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 p)]

/-- **`l'` at its end in a state in order under `H`, its half `1` under `H`, and its target straight below its end, at any height: over in time.**  `l` may be inside, on the ray of a signal, and one follower may be on its way down. -/
theorem callOwnRow_ends (S : Old r α c b' e l' H s) (under : ∀ f, InHalf r α c b' f → (plc r α c s f).2 ≤ H - 1) (z : (tgt r α c s l').1 = b')
    (lo : (tgt r α c s l').2 < H) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + callOwnRowHangEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := look_first D E l'
  have ne : tgt r α c s l' ≠ (b', H) := fun h => by
    rw [h] at lo
    exact lt_irrefl _ lo
  have run : ∀ τ, s ≤ τ → τ ≤ v → (Old r α c b' e l' H τ ∧ tgt r α c τ l' = tgt r α c s l' ∧ ∀ f, InHalf r α c b' f → (plc r α c τ f).2 ≤ H - 1) ∨ ∃ d, CallOwnRowHang r α c b b' l l' H d τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨S, rfl, under⟩
    | succ τ hτ ih =>
      intro hv
      rcases ih (by omega) with ⟨i1, i2, i3⟩ | ⟨d, i⟩
      swap
      · exact .inr ⟨d, i.next O (by omega) n8 C⟩
      rcases order_next D i1.place (by rw [i2]; exact ne) i1.team i1.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, a1, h3⟩
      · refine .inl ⟨⟨h1, by rw [h2]; exact i1.aim, h3, h4⟩, h2.trans i2, fun f hf => ?_⟩
        rcases D.one τ f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · have p := i3 f hf
          have q := SevenLastHomeOutCallLeft.CallLeftWait.aim ⟨i1, p⟩ D hf.1
          rw [e1]; show (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) ≤ _
          have := callOpen_ge (neg_le_neg p) (neg_le_neg q) b0 b1
          linarith
        · rw [e1]; exact i3 f hf
      · exact .inr (callOwnRow_leaves i1 D n8 i3 (by rw [i2]; exact z) (by rw [i2]; exact lo) nl h2 a0 a1 h3)
  rcases run v v1 le_rfl with ⟨h, -⟩ | ⟨d, h⟩
  · exact ne (v3.symm.trans h.place)
  · exact h.ends O n8 C hB hN hJ (epochs_earlier (by omega) hE)

/-! ## 8. The states that are taken out, and the residual -/

/-- **What is taken out, for a leader `l'`**: no follower has an old target, the leaders are not `Apart`, and the target of `l'` is straight below its end, at any height. -/
structure CallOwnRowShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f
  duo : ¬ Apart r α c l l'
  line : (tgt r α c t l').1 = b'
  low : (tgt r α c t l').2 < H

/-- **From these states the start is over in time.** -/
theorem CallOwnRowShut.ends (S : CallOwnRowShut r α c b' l l' H t) (h : CallBelowLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + callOwnRowHangEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have hz : tgt r α c t l' ≠ (b', H) := fun k => by
    have lo := S.low
    rw [k] at lo
    exact lt_irrefl _ lo
  obtain ⟨R, k | ⟨⟨f, hf, k⟩, -⟩⟩ := h.left.ready O n8 (epochs_le hE) hz
  · exact callOwnRow_ends (callLeft_old O R.stuck hz S.rest) (fun f hf => by rw [k.2.2.1 f hf.1 hf.2]; linarith [rowOf_le w.1.col H f]) S.line S.low O n8
      (callStraight_hues O.duo (callLeft_hues O R.stuck) S.duo) hB hN hJ hE
  · exact k (S.rest f hf)

/-- The epochs that suffice. -/
def callOwnRowEpochs (J N S m : ℕ) : ℕ := callStraightEpochs J N S m + (1 + callOwnRowHangEpochs J N S)

/-- **What is left of `CallStraightLeft`**: neither leader is `CallOwnRowShut`. -/
structure CallOwnRowLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallStraightLeft r α c b b' l l' H t
  not_right : ¬ CallOwnRowShut r α c b' l l' H t
  not_left : ¬ CallOwnRowShut r α c b l' l H t

theorem CallOwnRowLeft.symm (h : CallOwnRowLeft r α c b b' l l' H t) : CallOwnRowLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallOwnRowLeft`.** -/
theorem callOwnRowLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callOwnRowEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallOwnRowLeft r α c b b' l l' H t := by
  have k := callStraightLeft_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨k, fun S => S.ends k.left O n8 hB hN hJ hE', fun S => S.ends k.left.symm O.symm n8 hB.symm hN hJ hE'⟩

/-- **In every state that is left some follower has an old target.** -/
theorem CallOwnRowLeft.pending (h : CallOwnRowLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) : ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f := by
  by_contra no
  push Not at no
  have St := h.left.left.left.left.stuck
  obtain ⟨i, hi⟩ := St.old
  by_cases i1 : i = l
  · subst i1
    obtain ⟨-, k1, -, k2, -, k3⟩ := h.left.symm.straight O.symm n8 ht (fun k => hi (k.trans St.home.1.symm)) no
    exact h.not_left ⟨no, k1, k2, k3⟩
  by_cases i2 : i = l'
  · subst i2
    obtain ⟨-, k1, -, k2, -, k3⟩ := h.left.straight O n8 ht (fun k => hi (k.trans St.home.2.symm)) no
    exact h.not_right ⟨no, k1, k2, k3⟩
  exact hi (no i (SevenLastHomeOutStale.foll_of O.duo i1 i2))

/-- **The residual for case B**: `HomeCallStraight` of 8116, and every `StuckOld` up to `T₁` is `CallOwnRowLeft`, so some follower is pending there. -/
structure HomeCallOwnRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallStraight r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallOwnRowLeft r α c b b' l l' H σ ∧ ∃ f, Fo r α c f ∧ tgt r α c σ f ≠ plc r α c σ f

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallOwnRow`** for one of the two leaders. -/
theorem over_or_homeCallOwnRow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callOwnRowEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallOwnRow r α c b b' l l' t T₁ ∨ HomeCallOwnRow r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have T₁T := epochs_le hE₂
  rcases over_or_homeCallStraight D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · refine .inr (.inl ⟨h, fun σ hσ H k => ?_⟩)
    have q := callOwnRowLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)
    exact ⟨q, q.pending O n8 (by omega)⟩
  · refine .inr (.inr ⟨h, fun σ hσ H k => ?_⟩)
    have q := callOwnRowLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)
    exact ⟨q, q.pending O.symm n8 (by omega)⟩


end time

end SevenLastHomeOutCallOwnRow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
