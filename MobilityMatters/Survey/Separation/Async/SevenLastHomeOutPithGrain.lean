module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithGrade

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Grain`, one follower at rest on its row and old targets of all others

Hub task 8156, after 8139 (`SevenLastHomeOutPithGrade.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: items (1) and (2) of the task in full beside a follower `f` as below, so beside every pair with `l` not inside; a part of item (3); items (4), (5), (6) are open.**

The leaders are `Apart` and in their nooks, for example at rest at their ends, and `i` rests on its row.  **One other follower `f` of the half of `i` decides; nothing is asked about any third follower**, so its old target may be anywhere.  The state is over in time (`grain_settled_ends`) if

* `f` is **`GrainMate`**: place and target are not under its row, and it goes down or rests, from a place not above `H`; or both are more than `1/3` under `H`; or both are above `H`; or
* `f` is not above its row and has its target under it (**`GrainDip`**).

A follower `f` that is **not under way**, at any height, is always of one of these kinds (`grain_at_rest`).  So:

* **item (1)**: the old target of `j`, `3/4` above its row or more, does not matter, nor do the other followers.
* **item (2)**: nor does it matter if `j` passes through its row, or comes up to it from below.
* **item (3)**: what is left, with `i` at rest on its row, is that *every* other follower of its half is under way, across its row or across a height near `H` (`GrainHull.why`).

The new residual `GrainHull` is contained in `Grain`; its new condition is on one state.

The words of `SevenLastHomeOutPithGrade.lean` and `SevenLastHomeOutPithWeft.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase; all other looks of a leader are *bad*), *over in time*, the *row* of a follower under the height `H` (`rowOf`), `Apart` (the leaders have one colour, and no follower has it), the *nook* (`Nook`) of an end, `Lair` (the leader is in its nook, and its target is there too or straight outside at the same height), the *number of the state* (`weight`), `GradeOut` (a leader is outside).

## Results

1. **`grain_settled_ends`**: even `n ≥ 8`, leaders `Apart`, `i` and `f` two followers of one half, `GrainSettled`: over in time, `railEpochs` epochs.  Its parts are `grain_ends` (`GrainBed`: `f` is `GrainMate`) and `grain_dip_ends` (`GrainDip`).
2. **`grain_fall_ends`**: the state after a wrong call of `i` (`GrainFall`) is over in time, `sinkEpochs` epochs.
3. **`grain_hull`**: from any `Grain`, over in time, or a **`GrainHull`** at the same time: `Grain`, and the state is not `GrainSettled`, for either order of the leaders, any height, any two followers of one half.  **`GrainHull.why`** and **`GrainHull.no_pair`** say what is left.  `over_or_grainHullHome` puts `GrainHull` into case B with both leaders home.

## Why nothing is asked about a third follower

* **No follower is sent upwards** (`grain_reply`, `grain_see`, `grain_drop`).  In a final view a follower that moves takes the colour of the leaders for its own.  The leader of its own half is on its base column, and not on the row of that colour; so rule `Reply`, which looks at the own half first, sends the follower to `1/4` *under* that row, and it was within `1/4` of it.  A signal only sends down.
* **A wrong final phase does no harm** (`grain_deep_final`).  If `i` reads a final phase for `X`, then `f` is exactly on its row for `X`.  The ranks of the colours are integers; so if `f` is not above `H`, it is deeper under `H` than the new target of `i` is under its row (`GrainDeep`).  Then no service fits for a height under `H` (`GrainFall.serve`).  A wrong signal, for a height in `(H, H + 1/3]`, finds `f` above `H` or at most `1/3` above its row (`grain_deep_sig`).
* **After a wrong call one leader is dark** (`grain_fall_ends`), and gets outside.  Take any third follower `j` of the half.  If its target is not under its row, `l'` has no good view (`GrainFall.dark'`).  If it is, `i` and `j` are both under their rows after one epoch, and `l` has none (`GrainFall.dark`): a final view for a height under `H` is one of `l'` only (`grain_final`), since `f` is above its row for it.
* **`GrainDip` is the same state** with `f` and `i` exchanged (`GrainDip.fall`).
* **Without a wrong call** (`grain_still`) the argument of 8139 works: after one epoch `f` and `j` go down or rest, not under their rows.  If one of them is on its row, it rests there, and the state is `Pegged` (8124).  Else nobody reads a final phase, and 25 epochs of services make the state clean (`Busy.clean`).  Each bad look of a leader lowers the number of the state (`GrainBed.weight_next`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written, and `uT : u ≤ T` where "`uT`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.
*Duet* is `P : GrainDuet` (`i`, `f` are two followers of the half of `b`).  *Team* is `tm : Team` for the places at `t`.  *Inside'* is `z'` (the place of the other leader is not outside).  *Kept* is `K` (no target of a leader is outside).  *Nook*, *Nook'* are `N`, `N'` (the places of `l`, `l'` are in their nooks under `H`).  *No homecoming* is `hH` or `home`.  `hE`, `E` give the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_grainHullHome`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T₄`, `hE₅` from `T₄` to `T₅`, `hE₆` from `T₅` to `T₆`, `hE₇` from `T₆` to `T₇`, `hE₈` from `T₇` to `T₈`, `hE₉` from `T₈` to `T` | PROVED: over in time, or `GrainHullHome` for one of the two leaders; the epochs of `over_or_homeGrain`, then `railEpochs` once more |
| `GrainHullHome.homeGrain`; `GrainHullOut.outGrain`; `GrainHullLeft.left`; **`GrainHull.grain`** (a field) | `h`, the smaller residual | PROVED: the residual of 8139, at the same times |
| `grainHullOut_of`; `grainHullLeft_of` | Eight, Open, Low, `h : OutGrain` up to `σ`; `h : GrainLeft` up to `σ`; `hE` from `σ` on | PROVED: `GrainHullOut`; `GrainHullLeft`; `railEpochs` |
| **`grain_hull`** | Eight, `h : Grain` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `GrainHull` at the same time; `railEpochs` |
| **`GrainHull.why`** | `h : GrainHull`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), `P` (`i`, `f` are two followers of the half of `b`, or of the half of `b'`), `hi` (`i` rests on its row) | PROVED: `f` is under way, and it comes up from under its row and does not end under it, or goes down through its row, or goes from above `H` to `H` or lower, or goes up from a place not above `H` to `H - 1/3` or higher; one state |
| **`GrainHull.no_pair`** | `h : GrainHull`, Open, `ht`, Apart, `h0`, `z0` (`l` is not inside, place and target) | PROVED: no `Pair` of the half of `l`, for any `f`, `g`; one state |
| **`grain_settled_ends`** | Eight, Open, Low, Apart, `S : GrainSettled` at `s`, `hE` | PROVED: contradiction; `railEpochs` |
| **`grain_ends`** | Eight, Open, Low, Apart, Duet, `S : GrainBed` at `s`, `hE` | PROVED: contradiction; `railEpochs` |
| **`grain_dip_ends`** | Eight, Open, Low, Apart, Duet, `S : GrainDip` at `s`, `hE` | PROVED: contradiction; `sinkEpochs` |
| **`grain_fall_ends`** | Open, Low, Apart, Duet, `S : GrainFall` at `s`, `hj`, `ji`, `jf` (`j` is a third follower of the half), `hE` | PROVED: contradiction; `sinkEpochs` |
| `grain_at_rest` | Duet, `hi` (`i` rests on its row), `L`, `L'` (`Lair` for both leaders), `hf` (the target of `f` is at the height of its place) | PROVED: `GrainSettled`, one state |
| `grain_not_mate` | none | PROVED: what `GrainMate` excludes, three heights |
| `GrainBed.chunk` | `S`, Eight, Open, Low, Apart, Duet, `E` (26 epochs up to `u`), `hE` (`1 + gradeTail` after `u`) | PROVED: at some time up to `u`, `GrainBed`, no target outside, and the number is a least move lower |
| `GrainBed.lasts`; `GrainBed.kept` | `S` at `s`, Eight, Open, Low, Apart, Duet, `hE` | PROVED: `GrainBed`, not `Pegged` for `i` and another one at the height `H`, and nobody of the half as in `GrainDip`, as long as `gradeTail` epochs are left; no target is outside if `1 + gradeTail` are left |
| **`grain_still`** | Eight, Open, `uT`, Apart, Duet, `S` (`GrainBed` from `s` to `u`), `K` (Kept all the time), `good` (all looks of the leaders are good), `free` (never `Pegged` for `i` and another one), `dry` (nobody of the half as in `GrainDip`), `E` (26 epochs) | PROVED: contradiction |
| `GrainBed.weight_next`; `GrainBed.grade_next` | `S` at `t`, `S'` at `t + 1`, Open, `ht`, Apart, Duet, and for the first Kept at `t` and `t + 1` (`K`, `K'`), for the second `hq` (`q` is a follower) | PROVED: the number does not rise, and falls by a least move after a bad look or a change of a grade; no grade rises; one event |
| `GrainBed.weight_nonneg`; `GrainBed.weight_le` | `S`, Duo, Kept | PROVED: the number is at least `0`, at most `(4 + ρ) · 4n + 10/3`, one state |
| **`GrainBed.next`** | `S` at `t`, Open, `ht`, Apart, Duet | PROVED: `GrainBed`, `GrainFall`, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| **`GrainFall.next`** | `S` at `t`, Open, `ht`, Apart, Duet | PROVED: `GrainFall`, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| `GrainFall.other` | `S` at `t`, Open, `ht`, Apart, Duet, `hj`, `ji` (`j ≠ i` is a follower of the half) | PROVED: the target of `j` stays on its side of its row; one event |
| `GrainFall.dark'` | `S`, Duo, Apart, Duet, `hj`, `jf` (`j ≠ f` is of the half), `li` (`i` is under its row), `uj` (`j` is not) | PROVED: `l'` has no good view, one state |
| `GrainFall.dark` | `S`, Duo, Apart, Duet, `hj`, `ji` (`j ≠ i` is of the half), `li`, `lj` (`i` and `j` are under their rows) | PROVED: `l` has no good view, one state |
| `GrainFall.serve`; `GrainFall.home`; `GrainFall.team`; `GrainBed.team`; `GrainBed.sky`; `GrainDip.fall` | `S`; Duo but for the last; Duet for `serve`, `home`, `sky`; Apart for `sky`; `V` (a service for `X`) for `serve` | PROVED: `X = H`; no homecoming; `Team`, twice; `GradeSky`; `GrainFall` with `i` and `f` exchanged; one state |
| `GrainBed.ask` | `S`, Open, `ht`, Apart, Duet, `hq`, `qi` (`q ≠ i` is of the half), `hl` (`q` looks) | PROVED: as `grain_half`; one event |
| `grain_call` | Open, `ht`, Apart, Team, Nook, Duet, no homecoming, `li` (`i` is not above its row), `df` (`f` goes down from a place not above `H` and is as deep as `i`, or is more than `1/3` under `H`, or above `H`), `hl`, `ne` (`i` looks and changes its height) | PROVED: `i` goes down, and `f` is `GrainDeep` for its new target; one event |
| `grain_deep_next` | Open, `ht`, Apart, Team, Nook, Duet, no homecoming, `li`, `uf` (`f` is not under its row, place and target), `df` (`GrainDeep`) | PROVED: the same for `f` at `t + 1`; one event |
| `grain_lairs_next` | Open, `ht`, Apart, `S : GrainFall`, Duet, `low` (`i` is not above its row at `t + 1`, place and target) | PROVED: `Lair` for both leaders, or `GradeOut` for one, at `t + 1`; one event |
| `grain_lair_next` | `L : Lair` at `t`, Open, `ht`, Apart, Inside', no homecoming, `serve` (every service is for `H`), `hi`, `li` (the follower `i` is not above its row), `fin` (every final view of `l` is for some `X` in `(H - 1/3, H]`, with somebody on its row) | PROVED: `Lair`, or `l` is outside (`Off`), at `t + 1`; one event |
| **`grain_final`** | Duo, Apart, Team, Nook, Nook', `hi`, `li` (`i` is of the half of `b`, not above its row), `hf`, `fi`, `uf` (`f ≠ i` is of the half too, not under its row), `hp`, `hF` (the leader `p` has a final view for `X`) | PROVED: `H - 1/3 < X ≤ H`, somebody is on its row for `X`, and for `X < H` it is not a view of `l`; one state |
| **`grain_deep_final`** | `h1` (`f` is on its row for `X`), `h2` (`i` is within `1/4` of the row of the leaders' colour for `X`), `h3` (`y` is at most `1/4` under that row), `h` (`f` is as deep under `H` as `i` under its row, at least) | PROVED: `f` is deeper under `H` than `y` is under the row of `i`; one state |
| `grain_deep_sig` | `ha` (the row is `3/2` under `H` at least), `h` (the three kinds of `GrainMate`), `k` (`f` is above `H`, or at most `1/3` above its row) | PROVED: `GrainDeep`, for any depth |
| `grain_sg` | `hi`, `iq` (`i ≠ q` is of the half), `li` (`i` is not above its row) | PROVED: the followers but `q` fit a signal for no height in `(H, H + 1/3]`, one state |
| **`grain_drop`** | Open, `ht`, Apart, Team, Nook, Nook', `hq`, `hl` (any follower `q` looks), no homecoming, `hi`, `iq`, `li` (another follower `i` is not above its row) | PROVED: `q` is not sent upwards; one event |
| **`grain_half`** | the same without Nook', for `q` of the half of `b`, and `sg` (the others of the half fit no signal for a height in `(H, H + 1/3]`) | PROVED: `q` is not sent upwards; if it changes its height, it is not above `H`, and does not go through its row; one event |
| **`grain_see`** | Open, `ht`, Apart, Team, Nook, `hq`, `hl` (`q`, of the half of `b`, looks), no homecoming, `hk` (`q` is more than `3/4` under `H`, or another follower is not above its row) | PROVED: `q` keeps its height, or obeys a signal, or reads a final phase for `X` not under `l`; it is not sent upwards, and in the last case at most `1/4` under the row of the leaders' colour; one event |
| **`grain_reply`** | `h : Team`, `ho` (`n` is even), `hi` (`i` is a follower), `hT` (it looks), `home` (the leaders are on their base columns), `hl`, `own` (`l` is the leader of the half of `i`), `lc` (all leaders have the colour of `l`), `fc` (no follower has it), `hh` (`l` is not on the row of its colour for any `X` that `i` can read) | PROVED: `i` keeps its height, or goes to a height from `1/4` under the row of the leaders' colour up to its place; one look, any even `n` |
| `grain_disc` | Nook, Duo, `hq` (`q` is of the half of `b`), `k1`, `k2`, `hs` (`l` is at a signal point for `q` and `X`), `h1`, `h2` (`l` is under `X`, by `1/3` at most) | PROVED: `H ≤ X ≤ H + 1/3`, one state |
| `grain_step`; `GrainMate.move`, `.look`; `GrainDeep.move`, `.mono`, `.look`; `grain_lt`, `grain_gt`, `grain_le`, `grain_ge` | Duo and a condition that holds before, on a move and after a look, for the first; numbers for the others | PROVED: how a condition on place and target of a follower lasts; one event |
| `GrainDuet.swap` | Duet | PROVED: `f`, `i` in the other order |
| `GrainMate`, `GrainDeep`, `GrainDuet`, `GrainFall`, `GrainBed`, `GrainDip`, `GrainSettled`, `GrainHull`, `GrainHullLeft`, `GrainHullOut`, `GrainHullHome` | | DEFINED |

`grain_reply` follows the proof of `SevenLastFalls.look_read`, `grain_see` that of `SevenLastHomeOutPithWeave.see`, and the `weight` lemmas, `grain_still`, `GrainBed.lasts`, `.kept`, `.chunk` and `grain_ends` those of 8139.  There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`GrainHull`**, its cases.  Neither a run with it is given, nor a proof that there is none (item (6) of the task):
  * **the rest of item (3)**, the leaders `Apart` and in their nooks, a follower `i` at rest on its row: every other follower of its half is under way, and each comes up from under its row and does not end under it, or goes down through its row, or goes from above `H` down to `H` or lower, or goes up from a place not above `H` to `H - 1/3` or higher.  For items (1) and (2) this is the case without a follower `f` as asked;
  * **the leaders `Apart`, no follower at rest on its row**: untouched here.  In it are **item (4)**, two followers of one half on their rows, both with old targets, nobody at rest, and the states with no follower on its row at all; the states settled in 8139 and before are out;
  * **`l` inside or entering beside a pair**, with a final view of `l'` or a final phase read by a follower, if a leader is not in its nook (place, and target there or straight outside): left as in 8029;
  * **item (5)**: the leaders are not `Apart`.  Untouched here.
* **The condition `Pulp.met` is on a later state**, and is still a part of `GrainHull`, through `Grain`, `Selvage`, `Weft`, `Weave`, `Splice` and `Cord`.  `Cord.free`, `Splice.free`, `Weave.clear`, `Weft.clear`, `Selvage.clear`, `Grain.clear` and `GrainHull.clear` are on the state at `t`.
* **Strictness**: `GrainHull` is contained in `Grain`, and what is taken out is over in time; that a `Grain` with a `GrainSettled` state occurs in a run is not proved.  Nor is it proved that a wrong call of `i` occurs in a run.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8139 as they are.  Later files on some of them are not joined here.
* Whether `GrainHullOut` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `GrainHullHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutPithGrain

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final off_one off_lead rest_next apart_symm)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOld (in_of_snd)
open SevenLastInside (mix_le)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore
open SevenLastHomeOutPith
open SevenLastHomeOutPithMeets
open SevenLastHomeOutPithCord
open SevenLastHomeOutPithSplice
open SevenLastHomeOutPithWeave
open SevenLastHomeOutPithWeave renaming Down → OnRow
open SevenLastHomeOutPithMeets renaming pt → point, end_stays → stays_home, on_way → strictly_in
open SevenLastHomeOutPithWeft
open SevenLastHomeOutPithGrade

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f h i j p q z k : Fin w.1.n}
  {s t u v σ T N J τ m : ℕ} {H B X β y γ ρ : ℝ} {x x' : ℝ × ℝ} {U : Fin w.1.n → Prop}

/-! ## 1. A follower is not sent upwards while its leader is high -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {l i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower `i` with both leaders on their base columns, the leaders of one colour that no follower has**: it stays at its height; or all others are exactly on their rows under some `X`, and `i` goes towards `1/4` *under* the row of the leaders' colour. It does not go up, since its own leader `l` is not on that row (`hh`), and rule `Reply` looks at the own half first. And `l` is not above `X`. -/
theorem grain_reply (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (hl : Leads x b l) (own : Own b (x i).1)
    (lc : ∀ β p, Leads x β p → col p = col l) (fc : ∀ f, Foll n (x f).1 → col f ≠ col l)
    (hh : ∀ X, (∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = rowOf col X f) → |(x i).2 - rowOf col X l| ≤ 1 / 4 → (x l).2 ≠ rowOf col X l) :
    z.2 = (x i).2 ∨ ∃ X, (∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = rowOf col X f) ∧ |(x i).2 - rowOf col X l| ≤ 1 / 4 ∧ rowOf col X l - 1 / 4 ≤ z.2 ∧ z.2 ≤ (x i).2 ∧ (x l).2 ≤ X := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
  have stay : t = ((x i).1, 0) → z.2 = (x i).2 := fun h => by
    rw [hz, h]; exact congrArg Prod.snd (SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b l hl).1
    rw [home b l hl, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have mine : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have back : ∀ q ∈ W, q = (((x i).1, (0 : ℝ)), a) ∨ ∃ p, q = (lower (x i).2 x p, col p) := fun q hq => by
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with h | h
    · exact .inl h
    · obtain ⟨p, -, hp⟩ := (hQ q).1 h
      exact .inr ⟨p, hp⟩
  have near : ∀ β, Base n β → ∀ q ∈ W, Near q.1.1 β → ∃ p, Leads x β p ∧ q = (lower (x i).2 x p, col p) := fun β hβ q hq hn => by
    rcases back q hq with rfl | ⟨p, rfl⟩
    · exact absurd hn (hi β hβ)
    · exact ⟨p, ⟨hβ, wide_of_near hn⟩, rfl⟩
  have rows : ∀ c, row (X + (x i).2) c = row X c + (x i).2 := fun c => by unfold row; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd, rows]; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  -- who is off its row has the colour of a leader
  have off0 : ∀ q ∈ W, Foll n q.1.1 → q.2 ≠ col l → off (palette col) X q = 0 := fun q hq hf hc => by
    by_contra h0
    obtain ⟨β, hC⟩ := (hP q hq hf).2 h0
    obtain ⟨p, hp⟩ := h.lead_ex hC.1
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    have hpc : col p = q.2 := hLg _ hq hf β hC _ (mem hpi) (h.lead_near hp)
    exact hc (hpc.symm.trans (lc β p hp))
  have oth : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = rowOf col (X + (x i).2) f := fun f hf hF => by
    have h1 : (x f).2 - (x i).2 - row X (rk (palette col) (col f)) = 0 := off0 _ (mem hf) hF (fc f hF)
    unfold rowOf; rw [rows]; linarith
  by_cases ca : a = col l
  swap
  · left
    have h0 : 0 - row X (rk (palette col) a) = 0 := off0 _ mine hi ca
    have no : ¬ ∃ β, Needs n (palette col) W X (x i).1 a β := by
      rintro ⟨β, hβ, -, q, hq, q1, q2, -⟩
      obtain ⟨p, hp, rfl⟩ := near β hβ q hq (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num)
      exact ca (q2.symm.trans (lc β p hp))
    rcases hS with ⟨⟨hN, -⟩, -⟩ | ⟨-, ht⟩
    · exact absurd hN no
    · rw [aim 0 (by rw [ht, add_zero]), rows]; linear_combination -β * h0
  subst ca
  have a1 : |(x i).2 - rowOf col (X + (x i).2) l| ≤ 1 / 4 := by
    have h1 : |0 - row X (rk (palette col) (col l))| ≤ 1 / 4 := (hP _ mine hi).1
    unfold rowOf; rw [rows]
    rwa [show (x i).2 - (row X (rk (palette col) (col l)) + (x i).2) = 0 - row X (rk (palette col) (col l)) by ring]
  have li : l ≠ i := fun e' => h.not_foll hl (e' ▸ hi)
  have need : Needs n (palette col) W X (x i).1 (col l) b := by
    refine ⟨hl.1, fun q hq hf hc => ?_, _, mem li, home b l hl, rfl, fun k => hh _ oth a1 ?_⟩
    · rcases back q hq with rfl | ⟨p, rfl⟩
      · exact le_rfl
      · exact absurd hc (fc p hf)
    · have k : (x l).2 - (x i).2 = row X (rk (palette col) (col l)) := k
      unfold rowOf; rw [rows]; linarith
  have nolow : ¬ LowerOff n (palette col) W X (col l) := by
    rintro ⟨β, hβ, q, hq, hn, lt, -⟩
    obtain ⟨p, hp, rfl⟩ := near β hβ q hq hn
    have lt : col p < col l := lt
    rw [lc β p hp] at lt; exact lt_irrefl _ lt
  rcases hS with ⟨-, ⟨⟨hS, -⟩, ⟨-, ht⟩ | ⟨no, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨no, -⟩
  · right
    have e1 := aim (-(1 / 4)) (by rw [ht]; ring)
    change z.2 = (x i).2 + β * (rowOf col (X + (x i).2) l + -(1 / 4) - (x i).2) at e1
    obtain ⟨a2, a3⟩ := abs_le.1 a1
    refine ⟨_, oth, a1, ?_, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e1]; nlinarith
    · rcases (hS b hl.1 _ (mem li) (h.lead_near hl)).2 with k | ⟨j, -, -, k⟩
      · have k : (x l).2 - (x i).2 = X := k
        linarith
      · have k : (x l).2 - (x i).2 = row X _ := k
        unfold row at k
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
  · exact absurd ⟨b, need, own⟩ no
  · exact .inl (stay ht)
  · exact absurd ⟨⟨b, need⟩, nolow⟩ no

end static

/-- **What a follower `q` of the half of `b` reads**, `l` in its nook and `q` or another follower `k` low: `see` of 8108 with the height of the new target in the last case, `1/4` at most under the row of the leaders' colour and not above the place of `q`. In every case it does not go up. -/
theorem grain_see (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hk : (plc r α c t q).2 + 3 / 4 < H ∨ ∃ k, k ≠ q ∧ Fo r α c k ∧ (plc r α c t k).2 ≤ rowOf w.1.col H k) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 q).1 k ∧
      ((plc r α c t l).2 < Ξ ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2) ∧
      (∀ f, Half r α c b f → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) ∧ (plc r α c t q).2 ≤ Ξ ∧
      row Ξ k ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
    ∃ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧
      rowOf w.1.col X l - 1 / 4 ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧ (plc r α c t l).2 ≤ X := by
  have D := O.duo
  obtain ⟨hq, oq⟩ := hq
  have hf := (D.inner t hq).foll
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hf (D.look hl).2.2 with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, oth, z0, z1, z2⟩
  · exact .inl (by rw [h])
  · have hh : ∀ X, (∀ f, f ≠ q → Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 = rowOf w.1.col X f) → |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 → (plc r α c t l).2 ≠ rowOf w.1.col X l := fun X oth h k => by
      have k1 := N.high D
      have k2 := rowOf_le w.1.col X l
      obtain ⟨a1, a2⟩ := abs_le.1 h
      rcases hk with hk | ⟨j, jq, hj, k3⟩
      · linarith
      · have k4 := oth j jq (D.inner t hj).foll
        have k5 := rowOf_sub (w := w) X H j
        linarith
    rcases grain_reply tm D.even hf (D.look hl).2.2 home (D.lead t) (by rw [D.column t hq]; exact oq) (fun β p hp => SevenLastHomeOutHalf.lead_col D A hp) (fun f h => A.2 f (fo h)) hh with h | ⟨X, oth, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨X, fun f fq hf => oth f fq (D.inner t hf).foll, h⟩)
  · obtain rfl : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol hf) hoβ (by rw [D.column t hq]; exact oq)
    obtain rfl : p = l := by
      rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, absurd h D.ne]
    obtain ⟨-, m2, m3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hf) hoβ hf k1 k2
    exact .inr (.inl ⟨Ξ, k, k1, k2, by rw [← D.column t hq]; exact hs, by rw [hs]; exact ⟨m2, m3⟩,
      fun f hf fq => oth f (D.inner t hf.1).foll (by rw [D.column t hf.1]; exact hf.2) fq, z0, z1, z2⟩)

/-- **A signal that `l` in its nook under `H` holds** is one for a height from `H` up to `H + 1/3`. -/
theorem grain_disc (N : Nook r α c b H (plc r α c t l)) (D : Duo r α c e b b' l l') (hq : Half r α c b q) {κ : ℕ} (k1 : 1 ≤ κ) (k2 : κ ≤ (palette w.1.col).card)
    (hs : plc r α c t l = sig w.1.n (palette w.1.col).card b X (plc r α c 0 q).1 κ) (h1 : (plc r α c t l).2 < X) (h2 : X - 1 / 3 ≤ (plc r α c t l).2) : H ≤ X ∧ X ≤ H + 1 / 3 := by
  have cc := (SevenRowGroups.sig_point (Ξ := X) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq.1⟩ hq.2 hq.1.foll k1 k2).2.2.2
  rw [← hs] at cc
  exact ⟨grade_disc_high N D cc h1.le, by linarith [N.1.2]⟩

/-- **One look of a follower `q` of the half of `b`**, if the others fit a signal for no height in `(H, H + 1/3]` (`sg`), and one of them is not above its row: it does not go up; and if it moves it is not above `H`, and it does not pass its row. -/
theorem grain_half (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (sg : ∀ Ξ, H ≤ Ξ → Ξ ≤ H + 1 / 3 → (∀ f, Half r α c b f → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) → Ξ = H)
    (hi : Fo r α c i) (iq : i ≠ q) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧ ((tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
      ((plc r α c t q).2 ≤ H ∧ (rowOf w.1.col H q ≤ (plc r α c t q).2 → rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2))) := by
  have D := O.duo
  rcases grain_see O ht A tm N hq hH (.inr ⟨i, iq, hi, li⟩) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z0, z1, z2⟩ | ⟨X, oth, h1, h2, h3, h4⟩
  · exact ⟨h.le, .inl h⟩
  · obtain ⟨a1, a2⟩ := grain_disc N D hq k1 k2 hs m2 m3
    obtain rfl := sg Ξ a1 a2 oth
    obtain ⟨-, rfl⟩ := N.sig D tm hq.1 hq.2 k1 k2 hs
    exact ⟨z2, .inr ⟨z0, fun _ => z1⟩⟩
  · have a1 := oth i iq hi
    have a2 := rowOf_sub (w := w) X H i
    have a3 := rowOf_le w.1.col X l
    have a4 := N.high D
    have a5 := rowOf_sub (w := w) X H q
    have a6 := abs_le.1 h1
    refine ⟨h3, .inr ⟨by linarith [a6.2], fun k => ?_⟩⟩
    rcases grade_lead_band (y := (tgt r α c (t + 1) q).2) A hq.1 h1 (abs_le.2 ⟨by linarith, by linarith [a6.2]⟩) with b | b
    · linarith [b.1]
    · linarith [b.1.2]

/-- **One look of any follower beside `i`** that is not above its row: it does not go up. -/
theorem grain_drop (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (N' : Nook r α c b' H (plc r α c t l')) (hq : Fo r α c q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hi : Fo r α c i) (iq : i ≠ q) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (hl : r.Looks t q) : (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 := by
  rcases half_or O.duo hq with h | h
  · rcases grain_see O ht A tm N h hH (.inr ⟨i, iq, hi, li⟩) hl with k | ⟨-, -, -, -, -, -, -, -, -, k⟩ | ⟨-, -, -, -, k, -⟩
    exacts [k.le, k, k]
  · rcases grain_see O.symm ht (apart_symm A) tm N' h hH (.inr ⟨i, iq, hi, li⟩) hl with k | ⟨-, -, -, -, -, -, -, -, -, k⟩ | ⟨-, -, -, -, k, -⟩
    exacts [k.le, k, k]

/-! ## 2. One follower `f` beside `i`: the numbers -/

/-- **What is asked of the follower `f`** with the row `a`, the place `x` and the target `y` (heights): neither is under its row; and it goes down, or rests, from a place not above `H`; or both are more than `1/3` under `H`; or both are above `H`. -/
def GrainMate (a H x y : ℝ) : Prop := (a ≤ x ∧ a ≤ y) ∧ ((y ≤ x ∧ x ≤ H) ∨ (x < H - 1 / 3 ∧ y < H - 1 / 3) ∨ (H < x ∧ H < y))

/-- **`f` does not come to a level under `H` that `i` can be on its row for**, when the target of `i` is `-d` under its row: both `x` and `y` are more than `1/3` under `H`, or both are above `H`, or `f` goes down and is deeper under `H` than `-d`. -/
def GrainDeep (H d x y : ℝ) : Prop := (x < H - 1 / 3 ∧ y < H - 1 / 3) ∨ (H < x ∧ H < y) ∨ (y ≤ x ∧ x - H < d)

/-- One event of `f`: it moves on its way, or it looks and does not go up, and not at all from a place above `H`. -/
theorem grain_step (D : Duo r α c e b b' l l') {Q : ℝ → ℝ → Prop} (h : Q (plc r α c t q).2 (tgt r α c t q).2) (mv : ∀ x y γ, 0 ≤ γ → γ ≤ 1 → Q x y → Q (x + γ * (y - x)) y)
    (lk : r.Looks t q → (tgt r α c t q).2 = (plc r α c t q).2 → Q (plc r α c t q).2 (tgt r α c (t + 1) q).2) : Q (plc r α c (t + 1) q).2 (tgt r α c (t + 1) q).2 := by
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact mv _ _ γ g0 g1 h
  · rw [e1]; exact lk hl (congrArg Prod.snd (D.look hl).1)

theorem grain_lt {x y a γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : x < a) (h2 : y < a) : x + γ * (y - x) < a := by
  rcases le_total x y with h | h <;> nlinarith

theorem grain_gt {x y a γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : a < x) (h2 : a < y) : a < x + γ * (y - x) := by
  rcases le_total x y with h | h <;> nlinarith

theorem grain_le {x y a γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : x ≤ a) (h2 : y ≤ a) : x + γ * (y - x) ≤ a := by nlinarith

theorem grain_ge {x y a γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : a ≤ x) (h2 : a ≤ y) : a ≤ x + γ * (y - x) := by nlinarith

theorem GrainMate.move {a x y γ : ℝ} (h : GrainMate a H x y) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : GrainMate a H (x + γ * (y - x)) y := by
  obtain ⟨⟨h1, h2⟩, h | h | h⟩ := h
  · exact ⟨⟨grain_ge g0 g1 h1 h2, h2⟩, .inl ⟨grain_ge g0 g1 h.1 le_rfl, grain_le g0 g1 h.2 (h.1.trans h.2)⟩⟩
  · exact ⟨⟨grain_ge g0 g1 h1 h2, h2⟩, .inr (.inl ⟨grain_lt g0 g1 h.1 h.2, h.2⟩)⟩
  · exact ⟨⟨grain_ge g0 g1 h1 h2, h2⟩, .inr (.inr ⟨grain_gt g0 g1 h.1 h.2, h.2⟩)⟩

theorem GrainMate.look {a x y' : ℝ} (h : GrainMate a H x x) (k1 : y' ≤ x) (k2 : y' = x ∨ (x ≤ H ∧ (a ≤ x → a ≤ y'))) : GrainMate a H x y' := by
  rcases k2 with rfl | ⟨k2, k3⟩
  · exact h
  · exact ⟨⟨h.1.1, k3 h.1.1⟩, .inl ⟨k1, k2⟩⟩

theorem GrainDeep.move {d x y γ : ℝ} (h : GrainDeep H d x y) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : GrainDeep H d (x + γ * (y - x)) y := by
  rcases h with h | h | h
  · exact .inl ⟨grain_lt g0 g1 h.1 h.2, h.2⟩
  · exact .inr (.inl ⟨grain_gt g0 g1 h.1 h.2, h.2⟩)
  · exact .inr (.inr ⟨grain_ge g0 g1 h.1 le_rfl, by linarith [grain_le g0 g1 le_rfl h.1]⟩)

theorem GrainDeep.mono {d d' x y : ℝ} (h : GrainDeep H d x y) (k : d ≤ d') : GrainDeep H d' x y := h.imp id fun h => h.imp id fun h => ⟨h.1, h.2.trans_le k⟩

theorem GrainDeep.look {d x y' : ℝ} (h : GrainDeep H d x x) (k1 : y' ≤ x) (k2 : y' = x ∨ x ≤ H) : GrainDeep H d x y' := by
  rcases h with h | h | h
  · exact .inl ⟨h.1, k1.trans_lt h.1⟩
  · rcases k2 with rfl | k2
    exacts [.inr (.inl h), absurd h.1 (not_lt.2 k2)]
  · exact .inr (.inr ⟨k1, h.2⟩)

/-- **After a wrong signal for a height above `H`** that `f` fits. -/
theorem grain_deep_sig {a d x y : ℝ} (ha : a ≤ H - 3 / 2) (h : (y ≤ x ∧ x ≤ H) ∨ (x < H - 1 / 3 ∧ y < H - 1 / 3) ∨ (H < x ∧ H < y)) (k : H < x ∨ x ≤ a + 1 / 3) : GrainDeep H d x y := by
  rcases h with h | h | h
  · rcases k with k | k
    · linarith [h.2]
    · exact .inl ⟨by linarith, by linarith [h.1]⟩
  exacts [.inl h, .inr (.inl h)]

/-- **After a wrong final phase**, `i` and `f` on the same `X`: the ranks are integers, so `f`, if it is not above `H` (or was deeper than `i` before), is deeper under `H` than the new target of `i` is under its row. -/
theorem grain_deep_final {y : ℝ} (h1 : (plc r α c t f).2 = rowOf w.1.col X f) (h2 : |(plc r α c t i).2 - rowOf w.1.col X l| ≤ 1 / 4) (h3 : rowOf w.1.col X l - 1 / 4 ≤ y) (h : (plc r α c t f).2 - H ≤ (plc r α c t i).2 - rowOf w.1.col H i) :
    (plc r α c t f).2 - H < y - rowOf w.1.col H i := by
  have h4 := (abs_le.1 h2).2
  unfold rowOf row at *
  have lt : (rk (palette w.1.col) (w.1.col l) : ℝ) < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
  have le : rk (palette w.1.col) (w.1.col l) ≤ rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) := by
    have : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) + 1 := by exact_mod_cast lt
    omega
  have le : (rk (palette w.1.col) (w.1.col l) : ℝ) ≤ rk (palette w.1.col) (w.1.col f) + rk (palette w.1.col) (w.1.col i) := by exact_mod_cast le
  linarith

/-! ## 3. Final views and leaders, with `i` under its row -/

/-- **A final view of a leader `p`**, `i` not above its row and `f` not under it, both of the half of `b`: it is for some `X` from more than `H - 1/3` up to `H`; somebody is on its row for `X`; and for `X < H` it is not a view of `l`. -/
theorem grain_final {a : Fin w.1.m} (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (N' : Nook r α c b' H (plc r α c t l'))
    (hi : Half r α c b i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (hf : Half r α c b f) (fi : f ≠ i) (uf : rowOf w.1.col H f ≤ (plc r α c t f).2)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X) :
    (H - 1 / 3 < X ∧ X ≤ H) ∧ (∃ g, Fo r α c g ∧ (plc r α c t g).2 = rowOf w.1.col X g) ∧ (X < H → p ≠ l) := by
  have k1 := (abs_le.1 (near_final D hp hF hi.1)).1
  have k2 := rowOf_sub (w := w) X H i
  have k3 := rowOf_sub (w := w) X H f
  have high : ∀ {b b' l l'}, Duo r α c e b b' l l' → Nook r α c b H (plc r α c t l) → H - 1 / 3 < (plc r α c t l).2 := fun {b b' l l'} D N => by
    rcases N.2 with n | ⟨g, hg, og, hx⟩
    · nlinarith [N.1.2, sq_nonneg (offs b (plc r α c t l).1)]
    · obtain ⟨p1, p2, p3, p4⟩ := pt_facts (H := H) D hg og
      rw [hx]; nlinarith [mul_pos_of_neg_of_neg p1 p1]
  obtain ⟨y, q, hq, qp, q1, q2, qc⟩ : ∃ y q, Leads (plc r α c t) y q ∧ q ≠ p ∧ H - 1 / 3 < (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H ∧ w.1.col q = w.1.col l := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, (lead_ne D).symm, high D.symm N', N'.1.2, A.1.symm⟩
    · exact ⟨b, l, D.lead t, lead_ne D, high D N, N.1.2, rfl⟩
  have top := final_top D tm hp hq qp hF
  have le : X ≤ H := by
    by_contra no
    have no := not_le.1 no
    rcases top (by linarith) with h | ⟨g, hg, h⟩ | h
    · linarith
    · exact A.2 g hg (h.trans qc)
    · linarith [h i hi.1]
  have off : X < H → (plc r α c t f).2 ≠ rowOf w.1.col X f := fun h k => by linarith
  refine ⟨⟨?_, le⟩, ?_, fun lt pl => ?_⟩
  · rcases le.eq_or_lt with rfl | lt
    · linarith
    rcases top (by linarith) with h | ⟨g, hg, h⟩ | h
    · linarith
    · exact absurd (h.trans qc) (A.2 g hg)
    · exact absurd (h f hf.1) (off lt)
  · by_cases hr : (plc r α c t i).2 = rowOf w.1.col X i
    · exact ⟨i, hi.1, hr⟩
    · exact ⟨f, hf.1, by_contra fun k => fi (off_one D A tm hp hF hf.1 k hi.1 hr)⟩
  · subst pl
    obtain rfl : β = b := by
      rcases D.third hp with ⟨h, -⟩ | ⟨-, h⟩
      exacts [h, absurd h (lead_ne D)]
    obtain ⟨-, -, h | h⟩ := off_lead D A tm hp hF hf.1 (off lt)
    · linarith [h.1]
    · exact h.2 (by rw [D.column t hf.1]; exact hf.2)

/-- **One event for a leader `l` in its nook**, if a service that it sees is for `H` and a final view for some `X` from more than `H - 1/3` up to `H`: it stays in its nook, or is sent straight outside, or is outside. (`grade_lair_next` without a condition on the height of the final views.) -/
theorem grain_lair_next (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (home : ¬ ∃ X, HomeX (plc r α c t) X)
    (serve : ∀ X, Serve w.1.col (plc r α c t) (plc r α c t) X → X = H) (hi : Fo r α c i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i)
    (fin : ∀ a X, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) X → (H - 1 / 3 < X ∧ X ≤ H) ∧ ∃ g, Fo r α c g ∧ (plc r α c t g).2 = rowOf w.1.col X g) :
    Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∨ SevenLastHomeOutPithWeave.Off r α c b l H (t + 1) := by
  have D := O.duo
  have N := L.1
  unfold SevenLastHomeOutPithWeave.Off
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact L.mix D g0 g1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 z'
  have hT := (D.look hl).2.2
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  rw [e1]
  left
  by_cases hS : Snd w.1.col (plc r α c t) l
  · refine ⟨N, .inl ?_⟩
    by_cases see : ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) Ξ
    · obtain ⟨a, ha, X, hF⟩ := see
      obtain ⟨⟨x1, x2⟩, j, hj, dj⟩ := fin a X hF
      obtain ⟨s, s0, s1, h, -⟩ := SevenLastHomeOutLift.final_rises tm D.even (D.lead t) hT home (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 N.1.1, SevenLastHomeOld.not_out D.b0' z']) ha hF ⟨j, (D.inner t hj).foll, sub_eq_zero.2 dj⟩ (D.lead' t) D.ne.symm
        (fun f hf => by rw [← A.1]; exact A.2 f (fo hf))
      rw [h]
      refine N.mix ⟨⟨(offs_base D.b0).le, x2⟩, .inl ?_⟩ D s0 s1
      show offs b b ^ 2 + (H - X) ^ 2 < 1 / 9
      rw [offs_base D.b0]; nlinarith
    · obtain ⟨a, ha, -, X, hI | hF⟩ := hS
      swap
      · exact absurd ⟨a, ha, X, hF⟩ see
      obtain rfl := serve X (SevenSeenService.serve_of tm (D.lead t) hI).1
      obtain ⟨S', -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI see
      obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S'.lead b l (D.lead t)
      rw [Function.update_self, pt_eq D (fo hf) rfl] at e2
      rw [e2]
      exact ray_nook D (fo hf) (by rw [← D.column t (fo hf)]; exact of) s0' s1'
  · have low : (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 := by linarith [N.high D, rowOf_le w.1.col H i]
    have o : offs b (plc r α c t l).1 < 2 / 5 := by linarith [N.1.1]
    obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT home (O.no_wait ht) hS o (D.inner t hi) low
    exact ⟨N, N.out D m1 m2⟩


/-! ## 4. After a wrong call of `i` -/

/-- **The state after a wrong call of `i`**: `i` is on its way under its row; both leaders are in their nooks, or are sent straight outside; `f` has place and target not under its row, and is `GrainDeep` for the lower one of the place and the target of `i`. Nothing is said about a third follower. -/
structure GrainFall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : (plc r α c t i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c t i).2 < rowOf w.1.col H i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  mid : rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2
  deep : GrainDeep H (min (plc r α c t i).2 (tgt r α c t i).2 - rowOf w.1.col H i) (plc r α c t f).2 (tgt r α c t f).2

/-- **`i` and `f` are two followers of the half of `b`.** -/
structure GrainDuet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (i f : Fin w.1.n) : Prop where
  hi : Half r α c b i
  hf : Half r α c b f
  ne : f ≠ i

theorem GrainFall.team (S : GrainFall r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D S.lead.1.1.1 S.lead'.1.1.1

theorem GrainFall.home (S : GrainFall r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (P : GrainDuet r α c b i f) : ¬ ∃ X, HomeX (plc r α c t) X := no_home_low D S.lead.1 P.hi.1 S.low.1

/-- **A service is still one for `H`**: under a lower height that `i` fits, `f` fits nothing. -/
theorem GrainFall.serve (S : GrainFall r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (P : GrainDuet r α c b i f) (V : Serve w.1.col (plc r α c t) (plc r α c t) X) : X = H := by
  have N := S.lead.1
  have tm := S.team D
  obtain ⟨⟨k0, k1⟩, k2⟩ := grade_serve_low D tm N P.hi S.low.1 V
  refine le_antisymm k1 ?_
  rcases k2 with k2 | k2
  swap
  · exact k2
  have k3 := rowOf_sub (w := w) H X i
  obtain ⟨-, rd⟩ := half_read D tm V
  rcases rd f P.hf.1 P.hf.2 with h | h | ⟨-, h⟩
  · rcases S.deep with d | d | d
    · linarith [d.1]
    · linarith [d.1]
    · linarith [d.2, min_le_left (plc r α c t i).2 (tgt r α c t i).2]
  · linarith [S.mid.1, rowOf_sub (w := w) H X f]
  · have pf := pt_facts (H := X) D P.hf.1 P.hf.2
    rw [pt_eq D P.hf.1 rfl] at h
    exact grade_disc_high N D (by rw [h]; exact pf.2.2.2) (by rw [h]; exact pf.2.1.le)

/-- `i` on its row or under it fits a signal for no height above `H`. -/
theorem grain_sg (hi : Half r α c b i) (iq : i ≠ q) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) : ∀ Ξ, H ≤ Ξ → Ξ ≤ H + 1 / 3 → (∀ f, Half r α c b f → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) → Ξ = H := by
  intro Ξ a1 _ h
  rcases h i hi iq with k | k
  · linarith [rowOf_le w.1.col H i]
  · linarith [rowOf_sub (w := w) H Ξ i]

/-- One event for the two leaders in their nooks (`lairs_next` from the parts of `grain_lair_next`). -/
theorem grain_lairs_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (S : GrainFall r α c b b' l l' i f H t) (P : GrainDuet r α c b i f)
    (low : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col H i) :
    (Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ Lair r α c b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) ∨
      GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have fin : ∀ {β p} a X, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X → (H - 1 / 3 < X ∧ X ≤ H) ∧ ∃ g, Fo r α c g ∧ (plc r α c t g).2 = rowOf w.1.col X g := fun a X hp hF =>
    have k := grain_final D A (S.team D) S.lead.1 S.lead'.1 P.hi S.low.1 P.hf P.ne S.mid.1 hp hF
    ⟨k.1, k.2.1⟩
  have k' := grain_lair_next S.lead' O.symm ht (apart_symm A) S.lead.1.1.1 (S.home D P) (fun X V => S.serve D P V) P.hi.1 S.low.1 fun a X => fin a X (D.lead' t)
  rcases grain_lair_next S.lead O ht A S.lead'.1.1.1 (S.home D P) (fun X V => S.serve D P V) P.hi.1 S.low.1 fun a X => fin a X (D.lead t) with k | ⟨o1, o2, o3⟩
  · rcases k' with k' | ⟨o1, o2, o3⟩
    · exact .inl ⟨k, k'⟩
    · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨k.high D, o3⟩, low⟩)
  · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, low⟩)
    rcases k' with k' | ⟨-, -, h⟩
    exacts [k'.high D.symm, h]

/-- **One look of `i` that changes its target, from its row or from under it**: it goes down, and `f` is `GrainDeep` for the new target. -/
theorem grain_call (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (P : GrainDuet r α c b i f) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (li : (plc r α c t i).2 ≤ rowOf w.1.col H i)
    (df : ((tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ H ∧ (plc r α c t f).2 - H ≤ (plc r α c t i).2 - rowOf w.1.col H i) ∨ ((plc r α c t f).2 < H - 1 / 3 ∧ (tgt r α c t f).2 < H - 1 / 3) ∨ (H < (plc r α c t f).2 ∧ H < (tgt r α c t f).2))
    (hl : r.Looks t i) (ne : (tgt r α c (t + 1) i).2 ≠ (plc r α c t i).2) :
    (tgt r α c (t + 1) i).2 < (plc r α c t i).2 ∧ GrainDeep H ((tgt r α c (t + 1) i).2 - rowOf w.1.col H i) (plc r α c t f).2 (tgt r α c t f).2 := by
  have D := O.duo
  rcases grain_see O ht A tm N P.hi hH (.inl (by linarith [rowOf_le w.1.col H i])) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z0, z1, z2⟩ | ⟨X, oth, h1, h2, h3, h4⟩
  · exact absurd h ne
  · obtain ⟨a1, a2⟩ := grain_disc N D P.hi k1 k2 hs m2 m3
    refine ⟨lt_of_le_of_ne z2 ne, grain_deep_sig (rowOf_le w.1.col H f) (df.imp (fun h => ⟨h.1, h.2.1⟩) id) ?_⟩
    rcases oth f P.hf P.ne with k | k
    · rcases df with d | d | d
      · exfalso
        obtain rfl : Ξ = H := le_antisymm (by linarith [d.2.1]) a1
        have e1 : (plc r α c t i).2 = rowOf w.1.col Ξ i := le_antisymm li (by linarith [d.2.2])
        obtain ⟨-, rfl⟩ := N.sig D tm P.hi.1 P.hi.2 k1 k2 hs
        exact ne (le_antisymm z2 (by rw [e1]; exact z1))
      · linarith [d.1]
      · exact .inl d.1
    · exact .inr (by linarith [rowOf_sub (w := w) Ξ H f])
  · refine ⟨lt_of_le_of_ne h3 ne, ?_⟩
    rcases df with d | d | d
    · exact .inr (.inr ⟨d.1, grain_deep_final (oth f P.ne P.hf.1) h1 h2 d.2.2⟩)
    exacts [.inl d, .inr (.inl d)]

/-- One event of `f` keeps it `GrainDeep`, and not under its row. -/
theorem grain_deep_next {d : ℝ} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (P : GrainDuet r α c b i f) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (uf : rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2) (df : GrainDeep H d (plc r α c t f).2 (tgt r α c t f).2) :
    (rowOf w.1.col H f ≤ (plc r α c (t + 1) f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c (t + 1) f).2) ∧ GrainDeep H d (plc r α c (t + 1) f).2 (tgt r α c (t + 1) f).2 := by
  refine grain_step O.duo (Q := fun x y => (rowOf w.1.col H f ≤ x ∧ rowOf w.1.col H f ≤ y) ∧ GrainDeep H d x y) ⟨uf, df⟩ (fun x y γ g0 g1 h => ⟨⟨grain_ge g0 g1 h.1.1 h.1.2, h.1.2⟩, h.2.move g0 g1⟩) fun hl e0 => ?_
  obtain ⟨k1, k2⟩ := grain_half O ht A tm N P.hf hH (grain_sg P.hi P.ne.symm li) P.hi.1 P.ne.symm li hl
  rw [e0] at df
  refine ⟨⟨uf.1, ?_⟩, df.look k1 (k2.imp id And.left)⟩
  rcases k2 with k2 | k2
  exacts [by rw [k2]; exact uf.1, k2.2 uf.1]

/-- **One event**: `GrainFall` again, or a leader is outside. -/
theorem GrainFall.next (S : GrainFall r α c b b' l l' i f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) :
    GrainFall r α c b b' l l' i f H (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have N := S.lead.1
  have tm := S.team D
  have hH := S.home D P
  have li : ((plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 < rowOf w.1.col H i) ∧
      GrainDeep H (min (plc r α c (t + 1) i).2 (tgt r α c (t + 1) i).2 - rowOf w.1.col H i) (plc r α c t f).2 (tgt r α c t f).2 := by
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨grain_le g0 g1 S.low.1 S.low.2.le, S.low.2⟩, S.deep.mono (sub_le_sub_right (le_min ?_ (min_le_right _ _)) _)⟩
      exact grain_ge g0 g1 (min_le_left _ _) (min_le_right _ _)
    · have e0 : (tgt r α c t i).2 = (plc r α c t i).2 := congrArg Prod.snd (D.look hl).1
      have lt : (plc r α c t i).2 < rowOf w.1.col H i := by rw [← e0]; exact S.low.2
      have dp := S.deep
      rw [e0, min_self] at dp
      rw [e1]
      by_cases ne : (tgt r α c (t + 1) i).2 = (plc r α c t i).2
      · rw [ne, min_self]; exact ⟨⟨lt.le, lt⟩, dp⟩
      · obtain ⟨k1, k2⟩ := grain_call O ht A tm N P hH lt.le (by
          rcases dp with d | d | d
          exacts [.inr (.inl d), .inr (.inr d), .inl ⟨d.1, by linarith [d.2], d.2.le⟩]) hl ne
        rw [min_eq_right k1.le]
        exact ⟨⟨lt.le, k1.trans lt⟩, k2⟩
  obtain ⟨m1, m2⟩ := grain_deep_next O ht A tm N P hH S.low.1 S.mid li.2
  rcases grain_lairs_next O ht A S P ⟨li.1.1, li.1.2.le⟩ with ⟨k, k'⟩ | G
  · exact .inl ⟨li.1, k, k', m1, m2⟩
  · exact .inr G

/-- **A third follower `j` of the half** in this state keeps its target on its side of its row. -/
theorem GrainFall.other (S : GrainFall r α c b b' l l' i f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hj : Half r α c b j) (ji : j ≠ i) :
    (rowOf w.1.col H j ≤ (tgt r α c t j).2 → rowOf w.1.col H j ≤ (tgt r α c (t + 1) j).2) ∧ ((tgt r α c t j).2 < rowOf w.1.col H j → (tgt r α c (t + 1) j).2 < rowOf w.1.col H j) := by
  have D := O.duo
  rcases D.one t j with ⟨γ, -, -, -, e2⟩ | ⟨hl, -⟩
  · rw [e2]; exact ⟨id, id⟩
  obtain ⟨k1, k2⟩ := grain_half O ht A (S.team D) S.lead.1 hj (S.home D P) (grain_sg P.hi ji.symm S.low.1) P.hi.1 ji.symm S.low.1 hl
  rw [congrArg Prod.snd (D.look hl).1]
  refine ⟨fun h => ?_, k1.trans_lt⟩
  rcases k2 with k | k
  exacts [by rw [k]; exact h, k.2 h]

/-- **`l'` has no good view**: `i` is under its row, and a third follower `j` is not. -/
theorem GrainFall.dark' (S : GrainFall r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hj : Half r α c b j) (jf : j ≠ f)
    (li : (plc r α c t i).2 < rowOf w.1.col H i) (uj : rowOf w.1.col H j ≤ (plc r α c t j).2) : ¬ Snd w.1.col (plc r α c t) l' := by
  have tm := S.team D
  rintro ⟨a, -, -, X, hI | hF⟩
  · have V := (SevenSeenService.serve_of tm (D.lead' t) hI).1
    obtain rfl := S.serve D P V
    exact absurd li (not_lt.2 (peg_serve_ge D tm V P.hi.1))
  · obtain ⟨⟨-, x2⟩, -⟩ := grain_final D A tm S.lead.1 S.lead'.1 P.hi S.low.1 P.hf P.ne S.mid.1 (D.lead' t) hF
    rcases x2.eq_or_lt with rfl | lt
    · obtain ⟨-, -, h | h⟩ := off_lead D A tm (D.lead' t) hF P.hi.1 li.ne
      · exact half_not D P.hi ⟨P.hi.1, by rw [← D.column t P.hi.1]; exact h.2⟩
      · exact absurd h.1 (not_lt.2 li.le)
    · exact jf (off_one D A tm (D.lead' t) hF hj.1 (fun k => by linarith [rowOf_sub (w := w) X H j]) P.hf.1 fun k => by linarith [S.mid.1, rowOf_sub (w := w) X H f])

/-- **`l` has no good view**: `i` and a third follower `j` are under their rows. -/
theorem GrainFall.dark (S : GrainFall r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hj : Half r α c b j) (ji : j ≠ i)
    (li : (plc r α c t i).2 < rowOf w.1.col H i) (lj : (plc r α c t j).2 < rowOf w.1.col H j) : ¬ Snd w.1.col (plc r α c t) l := by
  have tm := S.team D
  rintro ⟨a, -, -, X, hI | hF⟩
  · have V := (SevenSeenService.serve_of tm (D.lead t) hI).1
    obtain rfl := S.serve D P V
    exact absurd li (not_lt.2 (peg_serve_ge D tm V P.hi.1))
  · obtain ⟨⟨-, x2⟩, -, x3⟩ := grain_final D A tm S.lead.1 S.lead'.1 P.hi S.low.1 P.hf P.ne S.mid.1 (D.lead t) hF
    rcases x2.eq_or_lt with rfl | lt
    · exact ji (off_one D A tm (D.lead t) hF hj.1 lj.ne P.hi.1 li.ne)
    · exact x3 lt rfl

/-- **`GrainFall` ends in time**, whatever a third follower `j` of the half does: with its target under its row `l` has no good view after one epoch, else `l'` has none. -/
theorem grain_fall_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (S : GrainFall r α c b b' l l' i f H s) (hj : Half r α c b j) (ji : j ≠ i) (jf : j ≠ f)
    (hE : r.EpochsBetween (sinkEpochs J N (δ / α)) s T) : False := by
  have D := O.duo
  unfold sinkEpochs at hE
  obtain ⟨u₀, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u₀ := hu
  obtain ⟨u, E1, E2⟩ := epochs_add (⌈1 / 3 / (δ / α)⌉₊ + 2) hE
  have uu := epochs_le E1
  have uT := epochs_le E2
  have su : s ≤ u₀ := E.1.trans hu
  have all : ∀ t, s ≤ t → t ≤ u → GrainFall r α c b b' l l' i f H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro a
      rcases (ih (by omega)).next O (by omega) A P with k | G | G
      · exact k
      · exact (G.ends O hB hN hJ P.hi.1 (epochs_earlier a E2)).elim
      · exact (G.ends O.symm hB.symm hN hJ P.hi.1 (epochs_earlier a E2)).elim
  -- after one epoch the place is on the side of the target
  have side : ∀ (q : Fin w.1.n) (Q : ℝ → Prop), (∀ x y γ, 0 ≤ γ → γ ≤ 1 → Q x → Q y → Q (x + γ * (y - x))) → (∀ t, s ≤ t → t ≤ u → Q (tgt r α c t q).2) → ∀ t, u₀ ≤ t → t ≤ u → Q (plc r α c t q).2 := fun q Q cv h => by
    obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E q
    have key : ∀ t, v ≤ t → t ≤ u → Q (plc r α c t q).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro a
        have := h v v1 a
        rwa [(D.look L).1] at this
      | succ t ht ih =>
        intro a
        have k := ih (by omega)
        rcases D.one t q with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]; exact cv _ _ γ g0 g1 k (h t (by omega) (by omega))
        · rw [e1]; exact k
    exact fun t h1 h2 => key t (by omega) h2
  have under : ∀ q, (∀ t, s ≤ t → t ≤ u → (tgt r α c t q).2 < rowOf w.1.col H q) → ∀ t, u₀ ≤ t → t ≤ u → (plc r α c t q).2 < rowOf w.1.col H q := fun q => side q (· < rowOf w.1.col H q) fun _ _ _ => grain_lt
  have ui := under i fun t h1 h2 => (all t h1 h2).low.2
  have aim : ∀ {β p}, Lair r α c β H (plc r α c u₀ p) (tgt r α c u₀ p) → (∀ {x}, Nook r α c β H x → offs β x.1 ^ 2 + (H - x.2) ^ 2 ≤ 1 / 9) → -offs β (tgt r α c u₀ p).1 ≤ (⌈1 / 3 / (δ / α)⌉₊ : ℕ) * (δ / α) := fun {β p} L dc => by
    refine le_trans ?_ ((div_le_iff₀ D.step_pos).1 (Nat.le_ceil (1 / 3 / (δ / α))))
    rcases L.2 with k | ⟨k, -⟩
    · nlinarith [dc k, sq_nonneg (H - (tgt r α c u₀ p).2), k.1.1]
    · linarith
  rcases le_or_gt (rowOf w.1.col H j) (tgt r α c s j).2 with cj | cj
  · have tj : ∀ t, s ≤ t → t ≤ u → rowOf w.1.col H j ≤ (tgt r α c t j).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => cj
      | succ t ht ih => exact fun a => ((all t ht (by omega)).other O (by omega) A P hj ji).1 (ih (by omega))
    have uj := side j (rowOf w.1.col H j ≤ ·) (fun _ _ _ => grain_ge) tj
    refine dark_out (H := H) O.symm uT P.hi.1 _ u₀ (fun t b1 b2 => ?_) (aim (all u₀ (by omega) uu).lead' fun k => k.disc D.symm) E1
    have S := all t (by omega) b2
    exact ⟨S.lead'.1, by linarith [S.low.1, S.lead'.1.high D.symm, rowOf_le w.1.col H i], S.home D P, S.dark' D A P hj jf (ui t b1 b2) (uj t b1 b2)⟩
  · have lj : ∀ t, s ≤ t → t ≤ u → (tgt r α c t j).2 < rowOf w.1.col H j := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => cj
      | succ t ht ih => exact fun a => ((all t ht (by omega)).other O (by omega) A P hj ji).2 (ih (by omega))
    have uj := under j lj
    refine dark_out (H := H) O uT P.hi.1 _ u₀ (fun t b1 b2 => ?_) (aim (all u₀ (by omega) uu).lead fun k => k.disc D) E1
    have S := all t (by omega) b2
    exact ⟨S.lead.1, by linarith [S.low.1, S.lead.1.high D, rowOf_le w.1.col H i], S.home D P, S.dark D A P hj ji (ui t b1 b2) (uj t b1 b2)⟩

/-! ## 5. The state with `i` at rest on its row -/

/-- **The state of this file**: `i` rests on its row under `H`; both leaders are in their nooks, or are sent straight outside; and `f` is `GrainMate`. Nothing is said about the other followers. -/
structure GrainBed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  mate : GrainMate (rowOf w.1.col H f) H (plc r α c t f).2 (tgt r α c t f).2

theorem GrainBed.team (S : GrainBed r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D S.lead.1.1.1 S.lead'.1.1.1

theorem GrainBed.sky (S : GrainBed r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GrainDuet r α c b i f) : GradeSky r α c H i t :=
  rest_sky D A S.lead.1 S.lead'.1 P.hi P.hf P.ne S.low.1 S.mate.1.1

/-- One look of another follower of the half beside `i` on its row. -/
theorem GrainBed.ask (S : GrainBed r α c b b' l l' i f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hq : Half r α c b q) (qi : q ≠ i) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧ ((tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨ ((plc r α c t q).2 ≤ H ∧ (rowOf w.1.col H q ≤ (plc r α c t q).2 → rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2))) :=
  grain_half O ht A (S.team O.duo) S.lead.1 hq (S.sky O.duo A P).home (grain_sg P.hi qi.symm S.low.1.le) P.hi.1 qi.symm S.low.1.le hl

/-- **One event**: `GrainBed` again; or `i` had a wrong call (`GrainFall`); or a leader is outside. -/
theorem GrainBed.next (S : GrainBed r α c b b' l l' i f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) :
    GrainBed r α c b b' l l' i f H (t + 1) ∨ GrainFall r α c b b' l l' i f H (t + 1) ∨
      GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have R := S.sky D A P
  have N := S.lead.1
  have tm := S.team D
  have e0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
  have rest : ((r.Looks t i) → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) → GrainBed r α c b b' l l' i f H (t + 1) ∨ GrainFall r α c b b' l l' i f H (t + 1) ∨
      GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := fun h => by
    have li := rest_next D S.low h
    rcases lairs_next O ht A S.lead S.lead' R ⟨li.1.le, li.2.le⟩ with ⟨k, k'⟩ | G
    · refine .inl ⟨li, k, k', grain_step D (Q := GrainMate (rowOf w.1.col H f) H) S.mate (fun x y γ g0 g1 h => h.move g0 g1) fun hl e1 => ?_⟩
      obtain ⟨k1, k2⟩ := S.ask O ht A P P.hf P.ne hl
      have m := S.mate
      rw [e1] at m
      exact m.look k1 k2
    · exact .inr (.inr G)
  by_cases hl : r.Looks t i
  swap
  · exact rest fun h => absurd h hl
  by_cases ne : (tgt r α c (t + 1) i).2 = (plc r α c t i).2
  · exact rest fun _ => ne
  have same := (D.look hl).2.1
  obtain ⟨k1, k2⟩ := grain_call O ht A tm N P R.home e0.le (by
    rcases S.mate.2 with m | m | m
    exacts [.inl ⟨m.1, m.2, by linarith [m.2]⟩, .inr (.inl m), .inr (.inr m)]) hl ne
  have e1 := congrFun same i
  have li : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 < rowOf w.1.col H i := by rw [e1]; exact ⟨e0.le, k1.trans_eq e0⟩
  obtain ⟨m1, m2⟩ := grain_deep_next O ht A tm N P R.home e0.le S.mate.1 k2
  rcases lairs_next O ht A S.lead S.lead' R ⟨li.1, li.2.le⟩ with ⟨k, k'⟩ | G
  · exact .inr (.inl ⟨li, k, k', m1, by rw [e1, min_eq_right k1.le]; exact m2⟩)
  · exact .inr (.inr G)

/-- **Another follower of the half of `i` that is not above its row and has its target under it**: `GrainFall` with `i` in the part of `f`. -/
structure GrainDip (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  down : (plc r α c t f).2 ≤ rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f

theorem GrainDuet.swap (P : GrainDuet r α c b i f) : GrainDuet r α c b f i := ⟨P.hf, P.hi, P.ne.symm⟩

theorem GrainDip.fall (S : GrainDip r α c b b' l l' i f H t) : GrainFall r α c b b' l l' f i H t := by
  have k := rowOf_le w.1.col H i
  exact ⟨S.down, S.lead, S.lead', ⟨S.low.1.ge, S.low.2.ge⟩, .inl ⟨by linarith [S.low.1], by linarith [S.low.2]⟩⟩

/-- **`GrainDip` ends in time**, whatever the other followers do. (`dips_ends` of 8139 asks for a third follower that is not under its row.) -/
theorem grain_dip_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (S : GrainDip r α c b b' l l' i f H s) (hE : r.EpochsBetween (sinkEpochs J N (δ / α)) s T) : False := by
  obtain ⟨j, hj, jf, ji⟩ := third_ex O.duo.symm n8 f i
  exact grain_fall_ends O hB hN hJ A P.swap S.fall hj jf ji hE


/-! ## 6. The number of the state falls (as for `GradeHung`) -/

theorem GrainBed.weight_nonneg (S : GrainBed r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : 0 ≤ weight r α c b b' l l' H t := by
  have h1 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).1
  have h2 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).1
  have h3 := mul_nonneg (show 0 ≤ 4 + δ / α by linarith [D.step_pos]) (Nat.cast_nonneg (α := ℝ) (∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f))
  unfold weight; linarith

theorem GrainBed.weight_le (S : GrainBed r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : weight r α c b b' l l' H t ≤ (4 + δ / α) * (4 * w.1.n) + 10 / 3 := by
  have h1 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).2
  have h2 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).2
  have h3 : ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f ≤ 4 * w.1.n := by
    refine (Finset.sum_le_card_nsmul _ _ 4 fun f _ => grade_le).trans ?_
    have := Finset.card_le_univ (Finset.univ.filter (Fo r α c))
    rw [Fintype.card_fin] at this
    rw [smul_eq_mul]; omega
  have h3' : ((∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f : ℕ) : ℝ) ≤ 4 * w.1.n := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_left h3' (show 0 ≤ 4 + δ / α by linarith [D.step_pos])
  unfold weight; linarith

/-- **One event**: no grade rises. For `i` it is the same, since `i` rests; for all others `i` is the companion on its row. -/
theorem GrainBed.grade_next (S : GrainBed r α c b b' l l' i f H t) (S' : GrainBed r α c b b' l l' i f H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hq : Fo r α c q) :
    gradeAt r α c H (t + 1) q ≤ gradeAt r α c H t q := by
  have D := O.duo
  by_cases qi : q = i
  · subst qi
    unfold gradeAt; rw [S.low.1, S.low.2, S'.low.1, S'.low.2]
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  · unfold gradeAt; rw [e1, e2]; exact grade_move g0 g1
  · unfold gradeAt
    rw [(D.look hl).2.1]
    refine (grade_look ?_).1
    exact .inl (grain_drop O ht A (S.team D) S.lead.1 S.lead'.1 hq (S.sky D A P).home P.hi.1 (Ne.symm qi) S.low.1.le hl)

/-- **One event**: the number does not rise; it falls by at least a least move if a leader has a bad look or a grade changes. -/
theorem GrainBed.weight_next (S : GrainBed r α c b b' l l' i f H t) (S' : GrainBed r α c b b' l l' i f H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f)
    (K : Kept r α c b b' l l' t) (K' : Kept r α c b b' l l' (t + 1)) :
    weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t ∧
      ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ (∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f) →
        weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t - δ / α) := by
  have D := O.duo
  have ρ0 := D.step_pos
  have R := S.sky D A P
  have le : ∀ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f ≤ gradeAt r α c H t f := fun f hf => S.grade_next S' O ht A P (Finset.mem_filter.1 hf).2
  by_cases ch : ∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f
  · obtain ⟨f, hf, k⟩ := ch
    have hm : f ∈ Finset.univ.filter (Fo r α c) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩
    have lt : ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f < ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f := Finset.sum_lt_sum le ⟨f, hm, lt_of_le_of_ne (le f hm) k⟩
    have lt' : ((∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f : ℕ) : ℝ) + 1 ≤ (∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f : ℕ) := by exact_mod_cast lt
    have h0 := mul_le_mul_of_nonneg_left lt' (show 0 ≤ 4 + δ / α by linarith)
    have h1 := (num_mem (U := PegUp r α c H (t + 1)) D (lair_aim S'.lead K'.1)).2
    have h2 := (num_mem (U := PegUp r α c H (t + 1)) D.symm (lair_aim S'.lead' K'.2)).2
    have h3 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).1
    have h4 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).1
    have : weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t - δ / α := by unfold weight; linarith
    exact ⟨by linarith, fun _ => this⟩
  have eq : ∀ f, Fo r α c f → gradeAt r α c H (t + 1) f = gradeAt r α c H t f := fun f hf => by_contra fun k => ch ⟨f, hf, k⟩
  have up : ∀ f, Fo r α c f → (PegUp r α c H (t + 1) f ↔ PegUp r α c H t f) := fun f hf => by
    have := eq f hf
    unfold gradeAt at this
    unfold PegUp; rw [← grade_two (y := (tgt r α c (t + 1) f).2), ← grade_two (y := (tgt r α c t f).2), this]
  have cg : ∀ (β : ℝ) x, pegNum r α c β H (PegUp r α c H (t + 1)) x = pegNum r α c β H (PegUp r α c H t) x := fun β x => by
    have k : ∀ Q : Fin w.1.n → Prop, (∃ f, (Half r α c β f ∧ PegUp r α c H (t + 1) f) ∧ Q f) ↔ ∃ f, (Half r α c β f ∧ PegUp r α c H t f) ∧ Q f := fun Q =>
      exists_congr fun f => and_congr_left fun _ => and_congr_right fun hf => up f hf.1
    unfold pegNum; simp only [k]
  obtain ⟨a1, a2⟩ := grade_num_next S.lead O ht A S.lead'.1.1.1 R (lair_aim S'.lead K'.1)
  obtain ⟨a3, a4⟩ := grade_num_next S.lead' O.symm ht (apart_symm A) S.lead.1.1.1 R (lair_aim S'.lead' K'.2)
  unfold weight
  rw [Finset.sum_congr rfl fun f hf => eq f (Finset.mem_filter.1 hf).2, cg, cg]
  refine ⟨by linarith, fun h => ?_⟩
  rcases h with ⟨β, p, hp, hl, hS⟩ | h
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [a2 hl hS]
    · linarith [a4 hl hS]
  · exact absurd h ch


/-! ## 7. Good looks only -/

/-- **26 epochs of `GrainBed` with good looks of the leaders only**, in which `i` never has a companion resting on its row (`free`), nor one that is not above its row with its target under it (`dry`): impossible before the start is over. After one epoch `f` and a third follower `j` are both strictly above their rows; so nobody reads a final phase, and `SevenSeenService.Busy` ends the start. (`hung_still` without the follower `k`: `i` does not move, since the state lasts.) -/
theorem grain_still (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (S : ∀ t, s ≤ t → t ≤ u → GrainBed r α c b b' l l' i f H t) (K : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t)
    (good : ∀ t, s ≤ t → t < u → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p)
    (free : ∀ t, s ≤ t → t ≤ u → ∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t)
    (dry : ∀ t, s ≤ t → t ≤ u → ∀ j, Half r α c b j → j ≠ i → ¬ ((plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j)) (E : r.EpochsBetween 26 s u) : False := by
  have D := O.duo
  obtain ⟨j, hj, ji, jf⟩ := third_ex D.symm n8 i f
  obtain ⟨m, ⟨m', E₁, hm⟩, E₂⟩ := epochs_add 1 (b := 25) E
  have hm : m' ≤ m := hm
  have mu := epochs_le E₂
  have sm : s ≤ m := E₁.1.trans hm
  -- after its first look a follower of the half that is not under its row goes down or rests, not under its row
  have down : ∀ q, Half r α c b q → q ≠ i → (∀ t, s ≤ t → t ≤ u → r.Looks t q → rowOf w.1.col H q ≤ (plc r α c t q).2) →
      ∀ t, m ≤ t → t ≤ u → rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ (plc r α c t q).2 := fun q hq qi up => by
    obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E₁ q
    have look : ∀ t, s ≤ t → t ≤ u → r.Looks t q → rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 := fun t h1 h2 hl => by
      obtain ⟨k1, k2⟩ := (S t h1 h2).ask O (by omega) A P hq qi hl
      refine ⟨?_, k1⟩
      rcases k2 with k2 | k2
      exacts [by rw [k2]; exact up t h1 h2 hl, k2.2 (up t h1 h2 hl)]
    have all : ∀ t, v + 1 ≤ t → t ≤ u → rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ (plc r α c t q).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun h => by rw [(D.look L).2.1]; exact look v v1 (by omega) L
      | succ t ht ih =>
        exact fun h => grain_step D (Q := fun x y => rowOf w.1.col H q ≤ y ∧ y ≤ x) (ih (by omega)) (fun x y γ g0 g1 h => ⟨h.1, grain_ge g0 g1 h.2 le_rfl⟩) fun hl _ => look t (by omega) (by omega) hl
    exact fun t h1 h2 => all t (by omega) h2
  have sf := down f P.hf P.ne fun t h1 h2 _ => (S t h1 h2).mate.1.1
  have sj := down j hj ji fun t h1 h2 hl => not_lt.1 fun k => dry t h1 h2 j hj ji ⟨k.le, by rw [(D.look hl).1]; exact k⟩
  have off : ∀ q, Half r α c b q → q ≠ i → (∀ t, m ≤ t → t ≤ u → rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ (plc r α c t q).2) → ∀ t, m ≤ t → t ≤ u → ¬ OnRow r α c H t q := fun q hq qi sq t h1 h2 k => by
    have S := S t (by omega) h2
    have k' : (plc r α c t q).2 = rowOf w.1.col H q := k
    exact free t (by omega) h2 q ⟨⟨P.hi.1, hq.1⟩, ⟨P.hi.2, hq.2⟩, qi.symm⟩ ⟨⟨S.low, k, le_antisymm ((sq t h1 h2).2.trans k'.le) (sq t h1 h2).1⟩, S.lead, S.lead'⟩
  have offf := off f P.hf P.ne sf
  have offj := off j hj ji sj
  have nofin : ∀ t, m ≤ t → t ≤ u → ∀ β p, Leads (plc r α c t) β p → ¬ SevenSeenService.SeesFinal r α c t p := by
    rintro t h1 h2 β p hp ⟨a, ha, X, hF⟩
    have S := S t (by omega) h2
    obtain ⟨rfl, -⟩ := (S.sky D A P).final β p a X hp hF
    exact jf (off_one D A (S.team D) hp hF hj.1 (offj t h1 h2) P.hf.1 (offf t h1 h2))
  have B : SevenSeenService.Busy r α c e b b' l l' m u := by
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait (by omega), ((S t (by omega) (by omega)).sky D A P).home⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 q => ?_⟩
    · have S := S t (by omega) (by omega)
      obtain ⟨m1, m2⟩ := K t (by omega) (by omega)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have o := SevenLastHomeOld.not_out D.b0 S.lead.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0 hp.2 o, aim_near D m1⟩, o⟩
      · have o := SevenLastHomeOld.not_out D.b0' S.lead'.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0' hp.2 o, aim_near D.symm m2⟩, o⟩
    · have no := nofin t h1 h2.le β p hp
      obtain ⟨a, ha, -, X, hI | hF⟩ := good t (by omega) (by omega) β p hp hl
      · exact ⟨⟨a, X, hI⟩, no⟩
      · exact absurd ⟨a, ha, X, hF⟩ no
    · rintro ⟨fq, ⟨hl, ne⟩, home⟩
      have S' := S (t + 1) (by omega) (by omega)
      have S := S t (by omega) h2.le
      have tm := S.team D
      have R := S.sky D A P
      have hq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm fq)
      have move : (tgt r α c (t + 1) q).2 ≠ (plc r α c t q).2 := fun k => ne (Prod.ext (by rw [aim_col D hq, (D.look hl).2.1]) k)
      have qi : q ≠ i := by
        rintro rfl
        exact move (S'.low.2.trans S.low.1.symm)
      have key : ∀ {b b' l l'}, Opn r α c e b b' l l' T → Apart r α c l l' → Half r α c b q → False := fun {b b' l l'} O A h => by
        have D := O.duo
        rcases see O (by omega) A tm h R.home hl with k | ⟨Ξ, k, k1, k2, hs, -⟩ | ⟨-, X, oth, h1', h2'⟩
        · exact move k
        · have o := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) h.1⟩ h.2 h.1.foll k1 k2).1
          rw [← hs, home b l (D.lead t), offs_base D.b0] at o
          exact lt_irrefl _ o
        · have k0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
          have hX : X = H := by linarith [oth i (Ne.symm qi) P.hi.1, rowOf_sub (w := w) H X i]
          subst hX
          by_cases qf : q = f
          · exact offj t h1 h2.le (oth j (by rw [qf]; exact jf) hj.1)
          · exact offf t h1 h2.le (oth f (Ne.symm qf) P.hf.1)
      rcases half_or D hq with h | h
      · exact key O A h
      · exact key O.symm (apart_symm A) h
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl E₂
  exact O.opn t (by omega) (.inl h2)

/-! ## 8. The state ends in time -/

/-- The state lasts, and `i` never has a companion of the kinds `free` and `dry` of `grain_still`, as long as `gradeTail` epochs are left. -/
theorem GrainBed.lasts (S : GrainBed r α c b b' l l' i f H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hE : r.EpochsBetween (gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) u T) :
    ∀ t, s ≤ t → t ≤ u → GrainBed r α c b b' l l' i f H t ∧ (∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t) ∧
      ∀ j, Half r α c b j → j ≠ i → ¬ ((plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j) := by
  have uT := epochs_le hE
  have D := O.duo
  unfold gradeTail at hE
  have free : ∀ t ≤ u, ∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t := fun t h g Q G => pegged_ends n8 O hB hN hJ A Q G (epochs_earlier h (epochs_fewer hE (by omega)))
  have dry : ∀ t ≤ u, GrainBed r α c b b' l l' i f H t → ∀ j, Half r α c b j → j ≠ i → ¬ ((plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j) := fun t h S j hj ji k =>
    grain_dip_ends n8 O hB hN hJ A ⟨P.hi, hj, ji⟩ ⟨S.low, S.lead, S.lead', k⟩ (epochs_earlier h (epochs_fewer hE (by omega)))
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => ⟨S, free _ h, dry _ h S⟩
  | succ t ht ih =>
    intro hu
    have E := epochs_earlier hu hE
    have k : GrainBed r α c b b' l l' i f H (t + 1) := by
      rcases (ih (by omega)).1.next O (by omega) A P with h | G | G | G
      · exact h
      · obtain ⟨j, hj, ji, jf⟩ := third_ex D.symm n8 i f
        exact (grain_fall_ends O hB hN hJ A P G hj ji jf (epochs_fewer E (by omega))).elim
      · exact (G.ends O hB hN hJ P.hi.1 (epochs_fewer E (by unfold sinkEpochs; omega))).elim
      · exact (G.ends O.symm hB.symm hN hJ P.hi.1 (epochs_fewer E (by unfold sinkEpochs; omega))).elim
    exact ⟨k, free _ hu, dry _ hu k⟩


/-- **No leader is sent outside** while `1 + gradeTail` epochs are left. -/
theorem GrainBed.kept (S : GrainBed r α c b b' l l' i f H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (hE : r.EpochsBetween (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : Kept r α c b b' l l' s := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have all := S.lasts n8 O hB hN hJ A P hE
  constructor
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    rw [← v3]; exact (all v v1 (by omega)).1.lead.1.1.1
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
    rw [← v3]; exact (all v v1 (by omega)).1.lead'.1.1.1

/-- **26 epochs**: the number has fallen by a least move. -/
theorem GrainBed.chunk (S : GrainBed r α c b b' l l' i f H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (E : r.EpochsBetween 26 s u) (hE : r.EpochsBetween (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) u T) :
    ∃ v ≤ u, GrainBed r α c b b' l l' i f H v ∧ Kept r α c b b' l l' v ∧ weight r α c b b' l l' H v ≤ weight r α c b b' l l' H s - δ / α := by
  have uT := epochs_le hE
  have all' := S.lasts n8 O hB hN hJ A P (epochs_fewer hE (by omega))
  have all : ∀ t, s ≤ t → t ≤ u → GrainBed r α c b b' l l' i f H t := fun t h1 h2 => (all' t h1 h2).1
  have kept : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t := fun t h1 h2 => (all t h1 h2).kept n8 O hB hN hJ A P (epochs_earlier h2 hE)
  have fall : ∀ t, s ≤ t → t ≤ u → weight r α c b b' l l' H t ≤ weight r α c b b' l l' H s := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h2 => ((all t ht (by omega)).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t ht (by omega)) (kept (t + 1) (by omega) h2)).1.trans (ih (by omega))
  by_cases ev : ∃ t, s ≤ t ∧ t < u ∧ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p
  · obtain ⟨t, h1, h2, h⟩ := ev
    refine ⟨t + 1, h2, all (t + 1) (by omega) h2, kept (t + 1) (by omega) h2, ?_⟩
    linarith [((all t h1 h2.le).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t h1 h2.le) (kept (t + 1) (by omega) h2)).2 (.inl h), fall t h1 h2.le]
  · exact (grain_still n8 O uT A P all kept (fun t h1 h2 β p hp hl => by_contra fun h => ev ⟨t, h1, h2, β, p, hp, hl, h⟩) (fun t h1 h2 => (all' t h1 h2).2.1) (fun t h1 h2 => (all' t h1 h2).2.2) E).elim

/-- **`GrainBed` ends in time**: `i` rests on its row, both leaders are in their nooks and `Apart`, and one more follower `f` of the half of `i` is `GrainMate`. Nothing is asked about any other follower. -/
theorem grain_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GrainDuet r α c b i f) (S : GrainBed r α c b b' l l' i f H s)
    (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  have ρ0 := D.step_pos
  have count : ∀ (m s : ℕ), GrainBed r α c b b' l l' i f H s → weight r α c b b' l l' H s ≤ m * (δ / α) →
      r.EpochsBetween (m * 26 + (26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)))) s T → False := by
    intro m
    induction m with
    | zero =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 26 (epochs_fewer (a' := 26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α))) E (by omega))
      obtain ⟨v, -, S', K, h2⟩ := S.chunk n8 O hB hN hJ A P E1 E2
      have := S'.weight_nonneg D K
      push_cast at h; linarith
    | succ m ih =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 26 (b := m * 26 + (26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)))) (by convert E using 1; ring)
      obtain ⟨v, vu, S', -, h2⟩ := S.chunk n8 O hB hN hJ A P E1 (epochs_fewer E2 (by omega))
      push_cast at h
      exact ih v S' (by linarith) (epochs_earlier vu E2)
  unfold railEpochs at hE
  refine count _ s S ((S.weight_le D (S.kept n8 O hB hN hJ A P (epochs_fewer hE (by omega)))).trans ?_) hE
  exact (div_le_iff₀ ρ0).1 (Nat.le_ceil (((4 + δ / α) * (4 * w.1.n) + 10 / 3) / (δ / α)))


/-! ## 9. The condition on one state, and the residual -/

/-- **The states that are settled here**, for two followers `i`, `f` of the half of `b`: a condition on the state at `t`. -/
def GrainSettled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) (i f : Fin w.1.n) : Prop :=
  GrainDuet r α c b i f ∧ (GrainBed r α c b b' l l' i f H t ∨ GrainDip r α c b b' l l' i f H t)

/-- **`grain_settled_ends`: over in time**, leaders `Apart`, even `n ≥ 8`: `i` rests on its row, and one other follower `f` of its half is `GrainMate`, or is not above its row with its target under it. -/
theorem grain_settled_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : GrainSettled r α c b b' l l' H s i f) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  obtain ⟨P, S | S⟩ := S
  · exact grain_ends n8 O hB hN hJ A P S hE
  · exact grain_dip_ends n8 O hB hN hJ A P S (epochs_fewer hE (by unfold railEpochs gradeTail; omega))

/-- **A follower `f` of the half of `i` that is not under way** is of one of the two kinds, at any height. -/
theorem grain_at_rest (P : GrainDuet r α c b i f) (hi : At r α c (rowOf w.1.col H i) t i) (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l'))
    (hf : (tgt r α c t f).2 = (plc r α c t f).2) : GrainSettled r α c b b' l l' H t i f := by
  refine ⟨P, ?_⟩
  rcases lt_or_ge (plc r α c t f).2 (rowOf w.1.col H f) with k | k
  · exact .inr ⟨hi, L, L', k.le, by rw [hf]; exact k⟩
  refine .inl ⟨hi, L, L', ⟨k, by rw [hf]; exact k⟩, ?_⟩
  rw [hf]
  rcases le_or_gt (plc r α c t f).2 H with k' | k'
  exacts [.inl ⟨le_rfl, k'⟩, .inr (.inr ⟨k', k'⟩)]

/-- **What is not `GrainMate`**: the place or the target is under the row; or the way goes from above `H` down to `H` or lower; or it goes up from a place not above `H` to `H - 1/3` or higher. -/
theorem grain_not_mate {a x y : ℝ} : ¬ GrainMate a H x y ↔ (x < a ∨ y < a) ∨ (H < x ∧ y ≤ H) ∨ (x ≤ H ∧ x < y ∧ H - 1 / 3 ≤ y) := by
  unfold GrainMate
  constructor
  · intro h
    by_contra no
    push Not at no
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := no
    refine h ⟨⟨n1, n2⟩, ?_⟩
    rcases lt_or_ge H x with k | k
    · exact .inr (.inr ⟨k, n3 k⟩)
    · rcases lt_or_ge x y with k' | k'
      · exact .inr (.inl ⟨k'.trans (n4 k k'), n4 k k'⟩)
      · exact .inl ⟨k', k⟩
  · rintro (h | h | h) ⟨⟨k1, k2⟩, k | k | k⟩
    · rcases h with h | h <;> linarith
    · rcases h with h | h <;> linarith
    · rcases h with h | h <;> linarith
    all_goals linarith [h.1, h.2, k.1, k.2]

/-- **`Grain` without the states of this file**, for either order of the leaders, any height and any two followers of one half: a condition on the state at `t`. -/
structure GrainHull (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  grain : Grain r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i f, ¬ GrainSettled r α c b b' l l' y t i f ∧ ¬ GrainSettled r α c b' b l' l y t i f

/-- **From `Grain`**: over in time, or `GrainHull` at the same time. -/
theorem grain_hull (n8 : 8 ≤ w.1.n) (h : Grain r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) t T) : GrainHull r α c b b' l l' H t T :=
  ⟨⟨⟨⟨⟨⟨⟨pulp_later h.selvage.weft.weave.splice.cord.pulp σT, h.selvage.weft.weave.splice.cord.free⟩, h.selvage.weft.weave.splice.free⟩, h.selvage.weft.weave.clear⟩, h.selvage.weft.clear⟩, h.selvage.clear⟩, h.clear⟩, fun A _ _ _ =>
    ⟨fun S => grain_settled_ends n8 O hB hN hJ A S hE, fun S => grain_settled_ends n8 O.symm hB.symm hN hJ (apart_symm A) S hE⟩⟩

/-- **What a `GrainHull` is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end, and `i` at rest on its row, in either half. Then **every other follower of the half of `i` is under way**, and its way crosses its row or a height near `H`: up from under its row, not ending under it; or down through its row; or from above `H` down to `H` or lower; or up from a place not above `H` to `H - 1/3` or higher. -/
theorem GrainHull.why (h : GrainHull r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : GrainDuet r α c b i f ∨ GrainDuet r α c b' i f)
    (hi : At r α c (rowOf w.1.col H i) t i) :
    (tgt r α c t f).2 ≠ (plc r α c t f).2 ∧
      (((plc r α c t f).2 < rowOf w.1.col H f ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2) ∨ (rowOf w.1.col H f < (plc r α c t f).2 ∧ (tgt r α c t f).2 < rowOf w.1.col H f) ∨
        (H < (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ H) ∨ ((plc r α c t f).2 ≤ H ∧ (plc r α c t f).2 < (tgt r α c t f).2 ∧ H - 1 / 3 ≤ (tgt r α c t f).2)) := by
  obtain ⟨⟨hl, -⟩, e3, -⟩ := R
  have e4 := (D.look hl).1.trans e3
  have L : Lair r α c b H (plc r α c t l) (tgt r α c t l) := by rw [hz.1, hz.2]; exact ⟨nook_end D, .inl (nook_end D)⟩
  have L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l') := by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩
  have key : ¬ GrainMate (rowOf w.1.col H f) H (plc r α c t f).2 (tgt r α c t f).2 ∧ ¬ ((plc r α c t f).2 ≤ rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f) ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2 := by
    rcases P with P | P
    · exact ⟨fun m => (h.clear A H i f).1 ⟨P, .inl ⟨hi, L, L', m⟩⟩, fun m => (h.clear A H i f).1 ⟨P, .inr ⟨hi, L, L', m⟩⟩, fun m => (h.clear A H i f).1 (grain_at_rest P hi L L' m)⟩
    · exact ⟨fun m => (h.clear A H i f).2 ⟨P, .inl ⟨hi, L', L, m⟩⟩, fun m => (h.clear A H i f).2 ⟨P, .inr ⟨hi, L', L, m⟩⟩, fun m => (h.clear A H i f).2 (grain_at_rest P hi L' L m)⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k3, ?_⟩
  rcases grain_not_mate.1 k1 with (k | k) | k | k
  · exact .inl ⟨k, not_lt.1 fun m => k2 ⟨k.le, m⟩⟩
  · exact .inr (.inl ⟨not_le.1 fun m => k2 ⟨m, k⟩, k⟩)
  · exact .inr (.inr (.inl k))
  · exact .inr (.inr (.inr k))

/-- **No pair is left while `l` is not inside**, the leaders `Apart`: one follower of the half of `l` at rest at `H` and another one at rest on its row, whatever the old targets of all other followers are. So items (1) and (2) of the task are settled beside a pair. -/
theorem GrainHull.no_pair (h : GrainHull r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1) : ¬ Pair r α c b H t f g := fun P => by
  obtain ⟨hz, R, -⟩ := h.grain.selvage.weft.weave.splice.cord.pulp.pith.core.pending O ht P h0 z0
  exact (h.why O.duo A R hz (.inl ⟨⟨P.foll.2, P.own.2⟩, ⟨P.foll.1, P.own.1⟩, P.ne⟩) P.rest.2).1 (P.rest.1.2.trans P.rest.1.1.symm)


/-- `GrainLeft` with `GrainHull` in place of `Grain`. -/
def GrainHullLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ GrainHull r α c b b' l l' H τ T)

theorem GrainHullLeft.left (h : GrainHullLeft r α c b b' l l' H s T) : GrainLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id GrainHull.grain⟩

theorem grainHullLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : GrainLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : GrainHullLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (grain_hull n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutGrain` with `GrainHull` in place of `Grain`.** -/
structure GrainHullOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ GrainHullLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`GrainHullOut` is contained in `OutGrain`.** -/
theorem GrainHullOut.outGrain (h : GrainHullOut r α c b b' l l' X t T) : OutGrain r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem grainHullOut_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutGrain r α c b b' l l' X t σ) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : GrainHullOut r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, grainHullLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `GrainHullOut`, or `InLess` as it is. -/
def GrainHullHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (GrainHullOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`GrainHullHome` is contained in `HomeGrain`.** -/
theorem GrainHullHome.homeGrain (h : GrainHullHome r α c b b' l l' t T) : HomeGrain r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp GrainHullOut.outGrain id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `GrainHullHome` for one of the leaders. Up to `T₈` as in `over_or_homeGrain`, then `railEpochs` epochs. -/
theorem over_or_grainHullHome {T₁ T₂ T₃ T₄ T₅ T₆ T₇ T₈ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T₅) (hE₆ : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₅ T₆)
    (hE₇ : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₆ T₇) (hE₈ : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₇ T₈)
    (hE₉ : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₈ T) :
    (∃ v ≤ T, Over r α c v) ∨ GrainHullHome r α c b b' l l' t T ∨ GrainHullHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeGrain D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ hE₅ hE₆ hE₇ hE₈ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₉), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => grainHullOut_of n8 O hB hN hJ h hE₉) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => grainHullOut_of n8 O.symm hB.symm hN hJ h hE₉) id⟩)


end SevenLastHomeOutPithGrain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
