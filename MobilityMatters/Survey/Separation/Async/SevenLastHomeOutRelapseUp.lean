module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapseInLeft

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: a leader that goes straight up, and one follower with an old target

Hub task 8100, after 8081 (`SevenLastHomeOutRelapseInLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of item (1) of the task, also for `n = 8`, and a smaller residual.  Item (1) is not closed in full; items (2), (3) and (4) are not closed, and no full relapse is written down as a run.

The words of `SevenLastHomeOutRelapseInLeft.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Below`, `Apart`, `Free`, `Jammed`, `JammedOldKept`, `RelapseIn` (*a relapse*), `RelapseInLeftKept`, `RelapseInLeftHue`, `RelapseInLeftRest`.
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.  The *row* of a follower under `X` is `rowOf X f`.  The *least step* is `δ / α`.

## Results

**`l'` waits** (`RelapseUpWait X d`, a condition on one state): `RelapseInLeftKept X d` holds, `l'` is not inside, place and target; `d` is not above `X`, and if it is under `X`, its target is under `X` too; and if the target of `d` is above `X`, then `d` is of the half of `l'`, and `l'` is at most `1` above `X`, place and target.
So the half of `l'` rests on `X` but maybe for `d`, and `d` is of this half, or `n ≥ 10`.

1. **`relapseUp_jammed_ends`**: a `Jammed` state in which `l'` waits, with its target straight above `X`, by more than `3/4` or by less than the least step: over in time.
2. **`relapseUp_jammed_back`**: the same with a target at most `3/4` above `X`: over in time, or `l'` looks exactly at `(b', X)` with a good view, a service of level `X`, and it has waited until then (`RelapseUpBack`).  `relapseUp_only` gives the condition for the case that `d` is the only follower off `X`.
3. **`relapseUp_only_first`**: let `d` be the only follower off `X`, of the half of `l'`, with an old target that is neither `X` nor its row, and the target of `l'` at most `3/4` above `X`.  Then the run is over in time, or the good view of 2 comes in the first epoch, and then `d` is still exactly at `X` or on its row, with this old target before it.
4. **The residual** `RelapseUpRest`, a condition on one state (`relapseUp_rest`): `RelapseInLeftRest`, and if a leader waits with its target straight above `X`, then this target is from `δ / α` to `3/4` above `X`.  `RelapseInLeftRest` is a field, so it is contained in it; what it takes out are the states of 1, for either leader, and these are over in time.
   It is not shown that the states taken out occur.
5. **`over_or_homeRelapseUp`** puts 4 and 2 into the reduction for case B with both leaders home.

## Why

* **Once `d` is above `X`, the run is over in time** (`relapseUp_fly_ends`).  In a service two followers of the half of `l'` rest on `X` and `l'`, on its base column, calls nobody; so the level is `X`, and `d` does not fit.  A final view has a level more than `1` above `X`, so no leader is there, and all followers are exactly on their rows; but `d` has a colour twin that is not above `X`.  So no leader has a good view again.
* **A target more than `3/4` above `X`.**  `l'` looks there within one epoch, without a good view, and goes out level.  If a follower is under `X`, place and target, there is no homecoming any more (`relapseUp_out_ends`).  Else all followers are still *at* `X`, and `l'` stays out high, off its home line, until one of them leaves, or for ever (`relapseUp_high_ends`).
* **A target at most `3/4` above `X`.**  At each look on the base column `l'` has a good view, which is only possible exactly at `(b', X)`; or it goes out as before; or it goes down by a step at least.  Once its target is under `X`, `relapseInLeft_sunk_ends` applies (`relapseUp_under`).
* **An old target of `d` that is neither `X` nor its row.**  Once `d`, of the half of `l'`, is off both and its way meets neither (`RelapseUpAstray`), no service fits, for only `l'` could call `d`, and `l'` is not inside.  So `l'` has no good view for ever, wherever it is.  This holds from the first look of `d` on.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`.
*Wait* is `S : RelapseUpWait` at the time given (at `s` if none is given).  *Aim* is `aim` (the target of `l'` is on its base column), *Column* is `home'` (`l'` is on its base column) and Aim, *Out* is `out` (`l`, if it is outside, has its target outside), *No home* is `hH` (no homecoming at `t`), *Leads* is `hp` (`p` is the leader of base `β` at `t`), *Looks* is `hl` (`l'` looks at `t`).
*Far* is `gt` (the target of `l'` is above `X`) and `far` (by more than `3/4`, or by less than `δ / α`).  `hE` gives the number of epochs named in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapseUp`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapseUp` for one of the two leaders; `allEpochs`, then `homeRelapseUpEpochs` |
| **`apart_relapseUp`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseUpRest` state from `s` to `T`, and a `RelapseUpBack` of a leader after it if it waits there with a target on its base column, not under `X`; `relapseUpRestEpochs` |
| **`relapseUp_rest`** | Open, Eight, Low, `h : RelapseInLeftRest` at `s`, `hE` from `s` | PROVED: `RelapseUpRest` at `s`; `relapseUpBackEpochs J N 0` |
| **`relapseUp_rest_back`** | Open, Eight, Low, `h : RelapseUpRest` at `s`, Wait, Aim, `ge` (the target of `l'` is not under `X`), `hE` from `s` | PROVED: a `RelapseUpBack` from `s` to `T`; `relapseUpBackEpochs` with `jammedOldMoves` |
| **`relapseUp_jammed_ends`** | Open, Eight, Low, `h : Jammed` at `s`, Wait, Aim, Far, `hE` from `s` | PROVED: contradiction; `relapseUpBackEpochs J N 0` |
| **`relapseUp_jammed_back`** | Open, Eight, Low, `h : Jammed` at `s`, Wait, Aim, `le` (the target of `l'` is at most `3/4` above `X`), `hE` from `s` | PROVED: a `RelapseUpBack` from `s` to `T`; `relapseUpBackEpochs` with `jammedOldMoves` |
| **`relapseUp_only_first`** | Open, Eight, Low, `h : Jammed` at `s`, Aim, `gt`, `le` (the target of `l'` is above `X`, by at most `3/4`), `hd` (`d` is of the half of `l'`), `rest` (all other followers rest on `X`), `C` (`RelapseInLeftHue d`, or `d` is at `X` with no target under `X`), `dn` (if `d` is under `X`, so is its target), `ne` (its target is neither `X` nor its row), `E` (an epoch from `s` to `u`), `hE` from `s` | PROVED: a `RelapseUpBack` before `u`, with `d` exactly at `X` or on its row and the same target height; `relapseUpBackEpochs` with `jammedOldMoves`, and `jammedOldBlind` |
| **`relapseUp_only`** | Duo, `h : Jammed` at `s`, Aim, `gt` (the target of `l'` is above `X`), `hd` (`d` is a follower), `rest` (all others rest on `X`), `side` (`d` is of the half of `l'`, or `n ≥ 10`), `C` (`RelapseInLeftHue d`, or `d` is of the half of `l'`, at `X`, with no target under `X`), `dn` (if `d` is under `X`, so is its target), `up` (if the target of `d` is above `X`, then `d` is of the half of `l'`, and the target of `l'` is at most `1` above `X`) | PROVED: `l'` waits |
| `relapseUp_wait` | Duo, `h : Jammed` at `s`, `K : RelapseInLeftKept` at `s`, `hd` (`d` is a follower), Aim, `dn`, `up` (as in `relapseUp_only`) | PROVED: `l'` waits |
| `relapseUp_jammed_out` | Duo, `h : Jammed` at `s` | PROVED: Out (`l` is not outside) |
| `relapseUp_first` | Open, Eight, Low, Apart, Hues, `hd` (`d` is of the half of `l'`), `ne` (its target at `s` is neither `X` nor its row), `E` (an epoch from `s` to `u`), `sv : s ≤ t`, `R : RelapseUpBack` from `s` at `t`, `hE` from `t` | PROVED: `t < u`, `d` has the target height it had at `s`, and is exactly at `X` or on its row; `jammedOldBlind` |
| `relapseUp_astray_ends` | Open, Eight, Low, Apart, Hues, `S : RelapseUpAstray` at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| `relapseUp_ends` | Open, Eight, Low, Apart, Hues, Wait, Column, Out, Far, `hE` from `s` | PROVED: contradiction; `relapseUpBackEpochs J N 0` |
| `relapseUp_back` | Open, Eight, Low, Apart, Hues, Wait, Column, Out, `le` (the target of `l'` is at most `3/4` above `X`), `hE` from `s` | PROVED: a `RelapseUpBack` from `s` to `T`; `relapseUpBackEpochs` with `jammedOldMoves` |
| `relapseUp_fall` | Open, Eight, Low, Apart, Hues; for all `m`, `s`: Wait, Column, Out, the target of `l'` less than `m` least steps above `X`, epochs from `s` | PROVED: the same; `relapseUpFallEpochs` with `m` |
| `relapseUp_turn` | Open, Eight, Low, Apart, Hues, Wait at `t`, Looks, `home'` (`l'` is on its base column at `t`), `ge` (it is not under `X`), Out at `t`, `hE` from `t + 1` | PROVED: a good view exactly at `(b', X)`, a service of level `X`; or `l'` waits at `t + 1`, was at most `3/4` above `X`, and goes straight down, by `δ / α` at least or to a target under `X`; `relapseHighEpochs` |
| `relapseUp_under` | Open, Eight, Low, Apart, Hues, Wait, Column, Out, `lt` (the target of `l'` is under `X`), `E` (an epoch from `s` to `u`), `hE` from `u` | PROVED: contradiction; `jammedOldBlind` |
| `RelapseUpWait.look` | Wait, Open, Eight, Low, Apart, Hues, Column, Out, `E` (an epoch from `s` to `u`), `hE` from `u` | PROVED: in this epoch `l'` looks at its old target, it has waited until then, and Out holds; `jammedOldBlind` |
| `RelapseUpWait.next` | Wait at `t`, Open, Now, Eight, Apart, Hues, No home, `bl` (if `l'` looks, it has no good view) | PROVED: the same at `t + 1`, or `RelapseUpFly` |
| `RelapseUpWait.low_next` | Wait at `t`, Open, Now, Eight, Apart, No home, `hg` (`g` is a follower), `h` (under `X`, place and target) | PROVED: `g` is so at `t + 1` |
| `RelapseUpWait.no_home` | Wait at `t`, Duo, Eight, `o` (`l'` is on its base column) | PROVED: no homecoming |
| `relapseUp_low_or` | Wait at `t`, Duo | PROVED: a follower is under `X`, place and target, or all followers are at `X` |
| `relapseUp_out_next` | Duo, No home, Out at `t` | PROVED: Out at `t + 1` |
| `relapseUp_high_ends`, `relapseUp_out_ends`, `relapseUp_fly_ends` | Open, Eight, Low, Apart, Hues, `S : RelapseUpHigh`, `RelapseUpOut`, `RelapseUpFly` at `s`, `hE` from `s` | PROVED: contradiction; `relapseHighEpochs`, `jammedOldBlind`, `jammedOldBlind` |
| `RelapseUpHigh.next` | `S : RelapseUpHigh` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1`, or `RelapseUpOut`, or `RelapseUpFly`, or `l` is outside at `t`, place and target |
| `RelapseUpHigh.look` | `S : RelapseUpHigh` at `t`, Open, Now, Looks | PROVED: `High` with the new target, or `l` is at exactly `2/5` outside |
| `RelapseUpOut.next`, `RelapseUpAstray.next` | `S` (the state at `t`), Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1`, or `RelapseUpFly` |
| `RelapseUpFly.next` | `S : RelapseUpFly` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1` |
| `RelapseUpFly.blind` | `S : RelapseUpFly` at `t`, Duo, Eight, Apart, Hues, Leads | PROVED: no good view of `p` |
| `RelapseUpAstray.blind` | `S : RelapseUpAstray` at `t`, Duo, Eight, Apart, Hues | PROVED: no good view of `l'` |
| `RelapseUpOut.blind`, `RelapseUpHigh.blind` | `S` (the state at `t`), Duo, Looks | PROVED: no good view of `l'` |
| `RelapseUpFly.no_home`, `RelapseUpOut.no_home`, `RelapseUpAstray.no_home`, `RelapseUpHigh.no_home` | `S` (the state at `t`), Duo; the first three Eight | PROVED: no homecoming |
| `relapseUp_spot` | Duo, `tm : Team` at `t`, `home'` (`l'` is on its base column at `t`), Leads, `hI` (`p` sees a service of level `Y`), `hf` (`f` is of the half of `l'`) | PROVED: `f` is at `Y` or on its row under `Y` |
| `relapseUp_final` | Duo, Apart, `tm : Team` at `t`, `lo` (no leader is more than `1` above `X`), `hg`, `pg` (the follower `g` is at `X`), Leads, `hF` (`p` sees a final phase) | PROVED: the level is above `X + 1`, and all followers are exactly on their rows under it |
| `RelapseUpRest.symm` | `h : RelapseUpRest` | PROVED: the same with the leaders exchanged |
| `RelapseUpWait`, `RelapseUpFly`, `RelapseUpOut`, `RelapseUpHigh`, `RelapseUpBack`, `RelapseUpAstray`, `RelapseUpRest`, `HomeRelapseUp`, and the numbers `relapseUpFallEpochs`, `relapseUpBackEpochs`, `relapseUpRestEpochs`, `homeRelapseUpEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **A leader that goes straight up, with only one follower `d` off `X`**, item (1).  Open are:
  * the target of `l'` from `δ / α` to `3/4` above `X`: only a `RelapseUpBack` is proved, and nothing of what follows it;
  * `d` under `X` with a target at `X` or above;
  * `d` of the half of `l'` with a target above `X`, and the target of `l'` more than `1` above `X`;
  * `d` of the half of `l`: for `n = 8`, unless `JammedOldKept` holds; for `n ≥ 10`, if its target is above `X`;
  * `RelapseInLeftHue d` fails, and `d` is not of the half of `l'`, at `X`, with no target under `X`, and `JammedOldKept` does not hold.
* **A leader that goes straight up, with two or more followers off `X`**: covered only as far as `RelapseInLeftKept` (so at most one of the half of `l'`) or `JammedOldKept` goes, with the same conditions on `d` and the same band.
* **What follows a `RelapseIn` or a `RelapseUpBack`**, item (2): neither over in time, nor a number that falls, nor an admitted run; no full relapse is written down as a run, for no `n`.  `relapseUp_first` says only when a `RelapseUpBack` can come.
* **Both leaders at rest**, item (3), for `n = 8` and in general: all of it but `RelapseInLift` for `n ≥ 10`; with `JammedOldKept` or `RelapseUpWait` only a good view of `l'` at `(b', X)` is proved.
* **The target of `l'` `Below` its home line**, item (4): nothing new.  Open as in `SevenLastHomeOutRelapseInLeft.lean`: two or more followers of the half of `l'` off `X`;
  or `n = 8` and a follower of the half of `l` off `X` goes up, or down without being the nearest, with none of this half on or under its row, place and target;
  or no follower of the half of `l` is so, and `RelapseInLeftHue d` fails, and `d` does not go up from `X`; or none is so, and two or more followers off `X` do not fit `RelapseInLeftTwo`.
* **Whether the states that `RelapseLeft`, `RelapseInLeft`, `RelapseInLeftRest` and `RelapseUpRest` take out occur**: not settled; nor whether `RelapseUpRest`, `RelapseUpBack`, `RelapseIn` or `HomeRelapseUp` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapseUp` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* `HomeRelapseUp`, like `HomeRelapseInLeft`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseUpRest` is a condition on one state.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastHomeOutRelapseUp

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo Turn)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base colOf Fol)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutCalled (At AllAt)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutStale (own_at sig_facts sig_eq half_or)
open SevenLastHomeOutSkewed (lead_ne foll_ne)
open SevenLastHomeOutHalf (Free view_exact rowOf_sub near_final rest_next lead_col apart_symm steepMoves)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred
open SevenLastHomeOutJammed
open SevenLastHomeOutJammedOld
open SevenLastHomeOutRelapse
open SevenLastHomeOutRelapseIn
open SevenLastHomeOutRelapseInLeft
open SevenLastHomeOutBack (gone_ends)
open SevenLastHomeOutReunion (break_high)
open SevenLastHomeOutHalfway (out_mix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g p : Fin w.1.n}
  {s t u T T₁ N J : ℕ} {B X Y Z β : ℝ} {a : Fin w.1.m}

/-! ## 1. Views -/

/-- **A follower of the half of `l'` in a service, `l'` on its base column**: it is at the level or on its row, for `l'` calls nobody. -/
theorem relapseUp_spot (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home' : (plc r α c t l').1 = b') (hp : Leads (plc r α c t) β p)
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Y) (hf : InHalf r α c b' f) : (plc r α c t f).2 = Y ∨ (plc r α c t f).2 = rowOf w.1.col Y f := by
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  rcases (Sv.foll f (D.inner t hf.1).foll).2 with ⟨-, h⟩ | ⟨-, -, -, β', q, hq, ho, hs, -⟩
  · exact h
  · exact (jammedOld_halves D (caller_in D home' hf.1 hq ho hs).1 hf).elim

/-- **In a final view beside a follower at `X`, no leader more than `1` above `X`**: all followers are exactly on their rows, and the level is more than `1` above `X`.  (`relapseInLeft_final` asks for leaders not above `X`.) -/
theorem relapseUp_final (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (lo : (plc r α c t l).2 ≤ X + 1 ∧ (plc r α c t l').2 ≤ X + 1) (hg : Fo r α c g) (pg : (plc r α c t g).2 = X)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : X + 1 < Z ∧ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f := by
  have hZ : X + 1 < Z := by
    have h1 := (abs_le.1 (near_final D hp hF hg)).2
    have h2 := rowOf_le w.1.col Z g
    linarith
  refine ⟨hZ, fun f hf => ?_⟩
  by_contra off
  obtain ⟨β', q, hq, qp, hq'⟩ : ∃ β' q, Leads (plc r α c t) β' q ∧ q ≠ p ∧ (plc r α c t q).2 ≤ X + 1 := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, (lead_ne D).symm, lo.2⟩
    · exact ⟨b, l, D.lead t, lead_ne D, lo.1⟩
  have no : ¬ ∃ s ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n s.1.1 ∧ s.2 = w.1.col q := by
    rintro ⟨s, hs, sf, sc⟩
    obtain ⟨j, rfl, hj⟩ := relapseIn_seen D tm hp hs sf
    exact A.2 j hj (sc.trans (lead_col D A hq))
  have fp : f ≠ p := fun h => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [(foll_ne D hf).1 h, (foll_ne D hf).2 h]
  rcases hF.2 β' hq.1 _ (SevenSeenInside.mem_seenBy qp) hq.2 with ⟨h, -⟩ | h | ⟨-, -, -, s, hs, sf, sc, -⟩ | ⟨h, -⟩
  · exact no h
  · have h : plc r α c t q = (β', Z) := h
    rw [h] at hq'
    have : Z ≤ X + 1 := hq'
    linarith
  · exact no ⟨s, hs, sf, sc⟩
  · exact off (h _ (SevenSeenInside.mem_seenBy fp) (D.inner t hf).foll)

/-! ## 2. The states -/

/-- **`l'` waits, not inside**, for any place and target of it: `RelapseInLeftKept` with the follower `d`; `d` is not above `X`, and if it is under `X` its target is so too; if the target of `d` is above `X`, then `d` is of the half of `l'`, and `l'` is at most `1` above `X`, place and target. -/
structure RelapseUpWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c d
  kept : RelapseInLeftKept r α c b b' e l X d t
  side : (plc r α c t d).2 ≤ X ∧ ((plc r α c t d).2 < X → (tgt r α c t d).2 < X)
  up : X < (tgt r α c t d).2 → InHalf r α c b' d ∧ (plc r α c t l').2 ≤ X + 1 ∧ (tgt r α c t l').2 ≤ X + 1
  off : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

/-- **`d`, of the half of `l'`, has come above `X`**: the others of this half rest on `X`; `l` is not above `X`; `l'` is not inside and at most `1` above `X`; and `RelapseInLeftKept` holds, or no other follower is above `X`.  All this for places and targets. -/
structure RelapseUpFly (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : InHalf r α c b' d
  up : X < (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  rest : RelapseInLeftKept r α c b b' e l X d t ∨ ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  place : 0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ X + 1
  aim : 0 ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ X + 1

/-! ## 3. Once `d` is above `X` -/

theorem RelapseUpFly.no_home (S : RelapseUpFly r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  have h2 := hH.1 d (D.inner t S.foll.1)
  rw [(S.half f hf fd).1] at h1
  linarith [S.up.1]

/-- **No leader has a good view**: a service would have the level `X`, but `d` is above it; and in a final view `d` and a follower of its colour would be at one height. -/
theorem RelapseUpFly.blind (S : RelapseUpFly r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.place.1).trans (offs_base D.b0').symm)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (S.half f hf fd).1
  obtain ⟨a, -, -, Y, hI | hF⟩ := hS
  · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have lY : Y - 1 / 3 ≤ (plc r α c t l).2 := by
      obtain ⟨g, hg, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
      have hg0 : Fo r α c g := D.inner 0 (inner_of tm hg)
      have h := sig_facts (H := Y) D (f := g) ⟨hg0, by rwa [D.column t hg0] at ho⟩
      rw [sig_eq D hg0] at ex
      rw [ex]
      show _ ≤ Y + s * (_ - Y)
      nlinarith [h.2.1, h.2.2.1]
    have hY : Y ≤ X := by
      rcases relapseUp_spot D tm home' hp hI hf with h | h
      · linarith
      · have := rowOf_le w.1.col Y f
        linarith [S.lead.1]
    have h1 := rowOf_le w.1.col Y d
    rcases relapseUp_spot D tm home' hp hI S.foll with h | h <;> linarith [S.up.1]
  · rcases S.rest with K | le
    · exact K.no_final D n8 A hu hp hF
    obtain ⟨-, F⟩ := relapseUp_final D A tm ⟨by linarith [S.lead.1], S.place.2⟩ hf.1 pf hp hF
    obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll.1
    have h1 := F d S.foll.1
    have h2 := F g hg
    have h3 : rowOf w.1.col Y g = rowOf w.1.col Y d := by unfold rowOf; rw [cg]
    linarith [(le g hg gd).1, S.up.1]

/-- **One event**: it lasts. -/
theorem RelapseUpFly.next (S : RelapseUpFly r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) : RelapseUpFly r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A S.place.1 (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  have PA : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ X + 1) ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ X + 1 := by
    obtain ⟨u1, u2⟩ := S.place
    obtain ⟨u3, u4⟩ := S.aim
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, relapseIn_le_mix b0 b1 u2 u4⟩, u3, u4⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 u3, mul_nonneg (sub_nonneg.2 b1) u1]
    · rw [e1]
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, S.blind D n8 A hu (D.lead' t)⟩
      exact ⟨⟨u1, u2⟩, (le_min (by norm_num) u1).trans k1, k2.trans u2⟩
  refine ⟨S.foll, ?_, fun f hf fd => rest_next D (S.half f hf fd) fun hl => ?_, ?_, ?_, PA.1, PA.2⟩
  · obtain ⟨u1, u2⟩ := S.up
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
      rw [e2, e3]
      exact ⟨SevenLastHomeOutReunion.pos_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases look S.foll.1 hl with h | ⟨m, m0, h, h', -⟩ | ⟨h, -⟩
      · rw [h]; exact u1
      · have h1 := (abs_le.1 h).2
        have h2 : (-1 : ℝ) < m := by linarith
        have h3 : -1 < m := by exact_mod_cast h2
        have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        linarith [(abs_le.1 h').1]
      · exact (jammedOld_halves D h S.foll).elim
  · rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  · rcases S.rest with K | le
    · exact (K.next O ht n8 A hu S.place.1 hH).imp id fun h => h.2.2.2.1
    refine .inr fun f hf fd => ?_
    obtain ⟨u1, u2⟩ := le f hf fd
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases look hf hl with h | ⟨m, m0, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact u1
      · linarith [relapseIn_int m0 h u1, (abs_le.1 h').2]
      · exact h.trans u1
  · obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]; exact ⟨u1, (D.symm.bad_mono hl ⟨hH, S.blind D n8 A hu (D.lead t)⟩).2.trans u1⟩

/-- **`RelapseUpFly`: over in time.** -/
theorem relapseUp_fly_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpFly r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseUpFly r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next O (by omega) n8 A hu
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).no_home D n8) (fun τ h1 h2 _ => (run τ h1 h2).blind D n8 A hu (D.lead' τ)) (fun τ h1 h2 => (run τ h1 h2).half f hf fd) hE

/-! ## 4. While `l'` waits -/

/-- No homecoming while `l'` is on its base column. -/
theorem RelapseUpWait.no_home (S : RelapseUpWait r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (o : offs b' (plc r α c t l').1 = 0) : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.kept.lead.1]) o.le h

/-- **One event while `l'` waits**, if there is no homecoming, and no good view if `l'` looks: it lasts, or `d` has come above `X`. -/
theorem RelapseUpWait.next (S : RelapseUpWait r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : RelapseUpWait r α c b b' e l l' X d (t + 1) ∨ RelapseUpFly r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  obtain ⟨s1, s2⟩ := S.side
  have L : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) ∧
      ((plc r α c t l').2 ≤ X + 1 ∧ (tgt r α c t l').2 ≤ X + 1 → (plc r α c (t + 1) l').2 ≤ X + 1 ∧ (tgt r α c (t + 1) l').2 ≤ X + 1) := by
    obtain ⟨u1, u3⟩ := S.off
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, u3⟩, fun h => ⟨relapseIn_le_mix b0 b1 h.1 h.2, h.2⟩⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 u3, mul_nonneg (sub_nonneg.2 b1) u1]
    · rw [e1]
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, bl hl⟩
      exact ⟨⟨u1, (le_min (by norm_num) u1).trans k1⟩, fun h => ⟨h.1, k2.trans h.1⟩⟩
  have Dn : (X < (plc r α c (t + 1) d).2 → X < (tgt r α c (t + 1) d).2) ∧ ((plc r α c (t + 1) d).2 < X → (tgt r α c (t + 1) d).2 < X) ∧ (X < (tgt r α c (t + 1) d).2 → X < (tgt r α c t d).2) := by
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2]
      refine ⟨fun h => ?_, fun h => ?_, id⟩
      · by_contra k
        rw [e1] at h
        exact absurd (relapseIn_le_mix b0 b1 s1 (not_lt.1 k)) (not_le.2 h)
      · by_contra k
        have p0 : (plc r α c t d).2 = X := le_antisymm s1 (not_lt.1 fun h => k (s2 h))
        have e3 : (plc r α c (t + 1) d).2 = X + γ * ((tgt r α c t d).2 - X) := by rw [e1, ← p0]; rfl
        rw [e3] at h
        linarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 k))]
    · rw [e1]
      have k := relapseInLeft_look (d := d) O ht n8 A S.off.1 (fun f hf fd => (S.kept.half f hf fd).1) S.kept.lead.1 hH S.foll hl
      have le : (tgt r α c (t + 1) d).2 ≤ (plc r α c t d).2 ∨ (tgt r α c (t + 1) d).2 < X := by
        rcases k with h | ⟨m, m0, h, h', -⟩ | ⟨-, h, -⟩
        · exact .inl h.le
        · exact .inr (by linarith [relapseIn_int m0 h s1, (abs_le.1 h').2])
        · exact .inl h
      refine ⟨fun h => absurd s1 (not_le.2 h), fun h => le.elim (fun k => k.trans_lt h) id, fun h => ?_⟩
      rcases le with k | k <;> linarith
  by_cases gt : X < (plc r α c (t + 1) d).2
  · right
    have g2 := Dn.1 gt
    obtain ⟨hd, h1⟩ := S.up (Dn.2.2 g2)
    obtain ⟨h2, h3⟩ := L.2 h1
    rcases S.kept.next O ht n8 A hu S.off.1 hH with K | ⟨-, -, half, le, lead⟩
    · exact ⟨hd, ⟨gt, g2⟩, K.half, .inl K, K.lead, ⟨L.1.1, h2⟩, L.1.2, h3⟩
    · exact ⟨hd, ⟨gt, g2⟩, half, .inr le, lead, ⟨L.1.1, h2⟩, L.1.2, h3⟩
  · left
    rcases S.kept.next O ht n8 A hu S.off.1 hH with K | ⟨-, h, -⟩
    · exact ⟨S.foll, K, ⟨not_lt.1 gt, Dn.2.1⟩, fun h => ⟨(S.up (Dn.2.2 h)).1, L.2 (S.up (Dn.2.2 h)).2⟩, L.1⟩
    · exact absurd h.1 gt

/-- **Some follower is under `X`, place and target, or all followers are at `X`.** -/
theorem relapseUp_low_or (S : RelapseUpWait r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ∀ f, Fo r α c f → (plc r α c t f).2 = X := by
  rcases S.kept.rest with ⟨g, hg, k1, k2⟩ | ⟨⟨i, R, M⟩, -⟩
  · have := rowOf_le w.1.col X g
    exact .inl ⟨g, hg.1, by linarith, by linarith⟩
  by_cases h : ∃ f, Fo r α c f ∧ (plc r α c t f).2 ≠ X
  swap
  · push Not at h; exact .inr h
  obtain ⟨f, hf, nf⟩ := h
  left
  by_cases fd : f = d
  · subst fd
    have := lt_of_le_of_ne S.side.1 nf
    exact ⟨f, hf, this, S.side.2 this⟩
  obtain rfl : f = i := by_contra fun k => nf (R f hf fd k).1
  have hb : InHalf r α c b f := (half_or D hf).resolve_right fun k => nf (S.kept.half f k fd).1
  obtain ⟨m1, m2, -⟩ := M hb fd fun k => nf k.1
  have := lt_of_le_of_ne m1 nf
  exact ⟨f, hf, this, m2.trans_lt this⟩

/-! ## 5. `l'` goes outside -/

/-- **`l'` goes outside, and some follower is under `X`**, place and target. -/
structure RelapseUpOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d g : Fin w.1.n) (t : ℕ) : Prop where
  wait : RelapseUpWait r α c b b' e l l' X d t
  foll : Fo r α c g
  low : (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X
  aim : 0 < offs b' (tgt r α c t l').1

theorem RelapseUpOut.no_home (S : RelapseUpOut r α c b b' e l l' X d g t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  have h2 := hH.1 g (D.inner t S.foll)
  rw [(S.wait.kept.half f hf fd).1] at h1
  linarith [S.low.1]

theorem RelapseUpOut.blind (S : RelapseUpOut r α c b b' e l l' X d g t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') : ¬ Snd w.1.col (plc r α c t) l' := by
  have h := S.aim
  rw [(D.look hl).1] at h
  exact SevenMixed.out_not_snd (D.lead' t) h D.b0' l'

/-- A follower under `X`, place and target, stays so. -/
theorem RelapseUpWait.low_next (S : RelapseUpWait r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hg : Fo r α c g)
    (h : (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) : (plc r α c (t + 1) g).2 < X ∧ (tgt r α c (t + 1) g).2 < X := by
  have D := O.duo
  rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨(relapseIn_le_mix b0 b1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h.1 h.2), h.2⟩
  · rw [e1]
    refine ⟨h.1, ?_⟩
    rcases relapseInLeft_look (d := d) O ht n8 A S.off.1 (fun f hf fd => (S.kept.half f hf fd).1) S.kept.lead.1 hH hg hl with k | ⟨m, m0, k, k', -⟩ | ⟨-, k, -⟩
    · rw [k]; exact h.1
    · linarith [relapseIn_int m0 k h.1.le, (abs_le.1 k').2]
    · exact k.trans_lt h.1

/-- **One event**: it lasts, or `d` has come above `X`. -/
theorem RelapseUpOut.next (S : RelapseUpOut r α c b b' e l l' X d g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    RelapseUpOut r α c b b' e l l' X d g (t + 1) ∨ RelapseUpFly r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  refine (S.wait.next O ht n8 A hu hH (S.blind D)).imp (fun W => ⟨W, S.foll, S.wait.low_next O ht n8 A hH S.foll S.low, ?_⟩) id
  rcases D.one t l' with ⟨γ, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
  · rw [e2]; exact S.aim
  · have h := S.aim
    rw [e0] at h
    exact (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨hH, S.blind D hl⟩).1

/-- **`RelapseUpOut`: over in time.** -/
theorem relapseUp_out_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpOut r α c b b' e l l' X d g s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseUpOut r α c b b' e l l' X d g τ ∨ RelapseUpFly r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).elim (fun k => k.next O (by omega) n8 A hu) fun k => .inr (k.next O (by omega) n8 A hu)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.no_home D n8) fun k => k.no_home D n8)
    (fun τ h1 h2 hl => (run τ h1 h2).elim (fun k => k.blind D hl) fun k => k.blind D n8 A hu (D.lead' τ))
    (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.wait.kept.half f hf fd) fun k => k.half f hf fd) hE

/-- **`l'` is out high** (`High`) **while all followers are at `X`**, with any old target of `d`; and `l`, if it is outside, has its target outside. -/
structure RelapseUpHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  wait : RelapseUpWait r α c b b' e l l' X d t
  flat : ∀ f, Fo r α c f → (plc r α c t f).2 = X
  high : SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1

theorem RelapseUpHigh.no_home (S : RelapseUpHigh r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have h1 := hH.1 d (D.inner t S.wait.foll)
  rw [S.flat d S.wait.foll] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  rcases S.high with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith

theorem RelapseUpHigh.blind (S : RelapseUpHigh r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') : ¬ Snd w.1.col (plc r α c t) l' := by
  have o := S.high.out
  rw [(D.look hl).1] at o
  exact SevenMixed.out_not_snd (D.lead' t) o D.b0' l'

/-- **One look of `l'`**: it stays out high, or `l` stands at exactly `2/5` outside.  (`RelapseHigh.look` asks for `JammedOldKept`.) -/
theorem RelapseUpHigh.look (S : RelapseUpHigh r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') :
    SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
  have D := O.duo
  have e0 := (D.look hl).1
  have hH := S.no_home D
  have hS := S.blind D hl
  have h := S.high
  have o := h.out
  rw [e0] at h o
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  have low : (plc r α c t l').2 < X → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') := fun h => .inr (.inr ⟨⟨h, m2.trans_lt h⟩, o, (lt_min (by norm_num) o).trans_le m1⟩)
  rcases le_or_gt (plc r α c t l').2 X with hi | hi
  · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
    · linarith
    · obtain ⟨W, ⟨f, hf, eW⟩, -, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
      have hW : W = X := eW.symm.trans (S.flat f (D.inner 0 hf))
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨-, -, k3, -⟩
      · linarith
      · linarith
      · exact .inl (low (by linarith))
      · exact .inl (.inr (.inl ⟨h, by rw [e1, k3]; linarith⟩))
    · exact .inl (low h)
  · rcases break_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS (fun f hf => S.flat f (D.inner 0 hf)) hi with
      ⟨h1, ⟨β, q, hq, ne, h2⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3, h4, h5⟩ | ⟨h2, h3⟩⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact .inr h2
      · exact absurd rfl ne
    · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
      · exact .inl (.inl ⟨h3, h, o.le, by linarith⟩)
      · linarith
      · linarith
    · exact .inl (.inl ⟨h4, h3, o.le, o.trans_le h5⟩)
    · rcases lt_or_gt_of_ne h1 with k | k
      · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
        · linarith [h3 k]
        · linarith
        · linarith
      · exact .inl (.inr (.inl ⟨k, by rw [h2]; exact k⟩))

/-- `l`, if it is outside, keeps its target outside. -/
theorem relapseUp_out_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) :
    0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1 := by
  rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact fun h => out_mix D.b0 b0 b1 out h
  · rw [e1]
    exact fun h => (lt_min (by norm_num) h).trans_le (D.symm.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead t) h D.b0 l⟩).1

/-- **One event**: it lasts; or a follower is under `X` for good (`RelapseUpOut`); or `d` has come above `X`; or `l` is outside, place and target. -/
theorem RelapseUpHigh.next (S : RelapseUpHigh r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    RelapseUpHigh r α c b b' e l l' X d (t + 1) ∨ (∃ g, RelapseUpOut r α c b b' e l l' X d g (t + 1)) ∨ RelapseUpFly r α c b b' e l l' X d (t + 1) ∨ (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) := by
  have D := O.duo
  have hH := S.no_home D
  have hi : SevenLastHomeOutReunion.High b' X (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact .inl (S.high.mix D.b0' b0 b1)
    · rw [e1]; exact S.look O ht hl
  rcases hi with hi | hi
  swap
  · have k : 0 < offs b (plc r α c t l).1 := by rw [hi]; norm_num
    exact .inr (.inr (.inr ⟨k, S.out k⟩))
  rcases S.wait.next O ht n8 A hu hH (S.blind D) with W | W
  swap
  · exact .inr (.inr (.inl W))
  rcases relapseUp_low_or W D with ⟨g, hg, lt⟩ | F
  · exact .inr (.inl ⟨g, W, hg, lt, hi.out⟩)
  · exact .inl ⟨W, F, hi, relapseUp_out_next D hH S.out⟩

/-- **`RelapseUpHigh`: over in time.** -/
theorem relapseUp_high_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpHigh r α c b b' e l l' X d s) (hE : r.EpochsBetween (relapseHighEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨g, hg, gd, -⟩ := third_in D.symm n8 d d
  have run : ∀ t, s ≤ t → t ≤ T₁ → RelapseUpHigh r α c b b' e l l' X d t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro h
      have K := ih (by omega)
      have E := epochs_fewer (epochs_earlier h E₂) (Nat.le_add_right _ _)
      rcases K.next O (by omega) n8 A hu with K' | ⟨g', K'⟩ | K' | ⟨o, o'⟩
      · exact K'
      · exact (relapseUp_out_ends O n8 hB hN hJ A hu K' E).elim
      · exact (relapseUp_fly_ends O n8 hB hN hJ A hu K' E).elim
      · exfalso
        have m : 0 < min (2 / 5) (offs b (plc r α c t l).1) := lt_min (by norm_num) o
        have m' : 0 < min (2 / 5) (offs b (tgt r α c t l).1) := lt_min (by norm_num) o'
        exact gone_ends O.symm hB.symm hN hJ (H := X) ⟨o, by linarith [K.wait.kept.lead.1]⟩ ⟨o', .inl (by linarith [K.wait.kept.lead.2])⟩ hg.1 (K.wait.kept.half g hg gd)
          (epochs_fewer (epochs_earlier (by omega) E₂) (Nat.le_add_left _ _))
  exact SevenLastHomeAlone.blind_over (O.mono hT) hB hN hJ hg.1 (fun τ a1 a2 => (run τ a1 a2).no_home D) (fun τ a1 a2 hl => (run τ a1 a2).blind D hl) (fun τ a1 a2 => (run τ a1 a2).wait.kept.half g hg gd) E₁

/-! ## 6. The way down the base column -/

/-- **What a leader that goes straight up can come to**: `l'` looks exactly at the end `(b', X)`, with a good view, a service of level `X`, and it has waited until then. -/
structure RelapseUpBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (s t : ℕ) : Prop where
  wait : ∀ τ, s ≤ τ → τ ≤ t → RelapseUpWait r α c b b' e l l' X d τ
  looks : r.Looks t l'
  place : plc r α c t l' = (b', X)
  good : Snd w.1.col (plc r α c t) l'
  serve : ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X

/-- **The next look of `l'`**, on its base column with an old target there, in the same epoch: it is at this target, and it has waited until then. -/
theorem RelapseUpWait.look (S : RelapseUpWait r α c b b' e l l' X d s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (home' : (plc r α c s l').1 = b') (aim : (tgt r α c s l').1 = b')
    (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (E : r.Epoch s u) (hE : r.EpochsBetween (jammedOldBlind J N) u T) :
    ∃ v, s ≤ v ∧ v < u ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ (∀ τ, s ≤ τ → τ ≤ v → RelapseUpWait r α c b b' e l l' X d τ) ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1) := by
  have D := O.duo
  have hT := epochs_le hE
  have run : ∀ t, s ≤ t → t ≤ u →
      (∃ v, s ≤ v ∧ v < t ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ (∀ τ, s ≤ τ → τ ≤ v → RelapseUpWait r α c b b' e l l' X d τ) ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1)) ∨
      ((∀ τ, s ≤ τ → τ ≤ t → RelapseUpWait r α c b b' e l l' X d τ) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) ∧ (plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inr ⟨fun τ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact S, out, home', rfl⟩
    | succ t h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨v, k1, k2, k3⟩ | ⟨K, k0, k1, k2⟩
      · exact .inl ⟨v, k1, by omega, k3⟩
      have W := K t h1 le_rfl
      have hH := W.no_home D n8 (by rw [k1]; exact offs_base D.b0')
      by_cases hl : r.Looks t l'
      · exact .inl ⟨t, h1, by omega, hl, (D.look hl).1.symm.trans k2, K, k0⟩
      rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl', -⟩
      swap
      · exact absurd hl' hl
      rcases W.next O (by omega) n8 A hu hH fun h => absurd h hl with W' | W'
      swap
      · exact (relapseUp_fly_ends O n8 hB hN hJ A hu W' (epochs_earlier h2 hE)).elim
      refine .inr ⟨fun τ a1 a2 => ?_, relapseUp_out_next D hH k0, ?_, e2.trans k2⟩
      · rcases Nat.le_succ_iff.1 a2 with a | rfl
        exacts [K τ a1 a, W']
      · rw [e1, k2]
        show (plc r α c t l').1 + γ * ((tgt r α c s l').1 - (plc r α c t l').1) = b'
        rw [k1, aim]; ring
  obtain ⟨v, v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 v2.le with ⟨v', k1, k2, k3⟩ | ⟨K, k, -, -⟩
  · exact ⟨v', k1, by omega, k3⟩
  · exact ⟨v, v1, v2, hl, v3, K, k⟩

/-- **`l'` waits on its base column with a target there under `X`**: over in time. -/
theorem relapseUp_under (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpWait r α c b b' e l l' X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (lt : (tgt r α c s l').2 < X) (E : r.Epoch s u) (hE : r.EpochsBetween (jammedOldBlind J N) u T) : False := by
  have D := O.duo
  obtain ⟨v, v1, v2, hl, v3, K, -⟩ := S.look O n8 hB hN hJ A hu home' aim out E hE
  have o : offs b' (tgt r α c s l').1 = 0 := by rw [aim]; exact offs_base D.b0'
  refine relapseInLeft_sunk_ends O n8 hB hN hJ A hu ⟨(K v v1 le_rfl).kept, by rw [v3]; exact ⟨o.ge, lt.le⟩, ?_⟩ (epochs_earlier v2.le hE)
  rw [(D.look hl).1, v3]
  exact ⟨o.ge, lt.le, fun _ => lt⟩

/-- **A look of `l'` on its base column, not under `X`**: a good view, exactly at `(b', X)`; or it is at most `3/4` above `X` and goes straight down, by a step at least or to a place under `X`. -/
theorem relapseUp_turn (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpWait r α c b b' e l l' X d t) (hl : r.Looks t l') (home' : (plc r α c t l').1 = b')
    (ge : X ≤ (plc r α c t l').2) (out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) (hE : r.EpochsBetween (relapseHighEpochs J N) (t + 1) T) :
    (plc r α c t l' = (b', X) ∧ Snd w.1.col (plc r α c t) l' ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X) ∨
      (RelapseUpWait r α c b b' e l l' X d (t + 1) ∧ (plc r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' ∧ (plc r α c t l').2 ≤ X + 3 / 4 ∧
        ((tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∨ (tgt r α c (t + 1) l').2 < X) ∧ (0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1)) := by
  have D := O.duo
  have ht : t + 1 ≤ T := epochs_le hE
  have E := epochs_fewer hE (Nat.le_add_right _ _)
  have o : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  have hH := S.no_home D n8 o
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨h1, h2⟩ := S.kept.level D n8 A hu o.ge (D.lead' t) hS
    exact .inl ⟨h1, hS, h2⟩
  right
  obtain ⟨-, e1, hT⟩ := D.look hl
  have nw := O.no_wait (by omega : t ≤ T)
  have W : RelapseUpWait r α c b b' e l l' X d (t + 1) := (S.next O (by omega) n8 A hu hH fun _ => hS).resolve_right fun k => relapseUp_fly_ends O n8 hB hN hJ A hu k E
  have out' := relapseUp_out_next D hH out
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (S.kept.half f hf fd).1
  by_cases no : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t l').2 ≤ (plc r α c t g).2 + 3 / 4
  · obtain ⟨h1, h2⟩ := jammedOld_drop D.n5 (D.lead' t) hT hH nw hS D.step_pos o (D.inner t hf.1) (pf.trans_le ge) no
    exact ⟨W, by rw [e1]; exact home', h1.trans home', by have := no f (D.inner t hf.1); rwa [pf] at this, h2.imp id fun h => by linarith, out'⟩
  exfalso
  push Not at no
  obtain ⟨g, hg, lt⟩ := no
  obtain ⟨β, b0, b1, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' hT hH nw hS hg lt (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  have o' : 0 < offs b' (tgt r α c (t + 1) l').1 := by rw [h1, o]; linarith
  rcases relapseUp_low_or W D with ⟨g', hg', lt'⟩ | F
  · exact relapseUp_out_ends O n8 hB hN hJ A hu ⟨W, hg', lt', o'⟩ E
  · have pg := F g (D.inner 0 hg)
    rw [e1] at pg
    exact relapseUp_high_ends O n8 hB hN hJ A hu ⟨W, F, .inl ⟨by rw [e1]; exact h2, by rw [e1]; linarith, by rw [e1]; exact o.ge, o'⟩, out'⟩ hE

/-- The epochs of a way down in `m` moves. -/
def relapseUpFallEpochs (J N m : ℕ) : ℕ := (m + 1) + relapseHighEpochs J N

/-- **`l'` on its base column with a target there, less than `m` least steps above `X`**: over in time, or a good view exactly at `(b', X)`. -/
theorem relapseUp_fall (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) :
    ∀ (m s : ℕ), RelapseUpWait r α c b b' e l l' X d s → (plc r α c s l').1 = b' → (tgt r α c s l').1 = b' → (0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) →
      (tgt r α c s l').2 < X + m * (δ / α) → r.EpochsBetween (relapseUpFallEpochs J N m) s T → ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseUpBack r α c b b' e l l' X d s v := by
  have D := O.duo
  have blind : jammedOldBlind J N ≤ relapseHighEpochs J N := Nat.le_add_right _ _
  intro m
  induction m with
  | zero =>
    intro s S home' aim out lt hE
    obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add (0 + 1) hE
    have hu' : u' ≤ u := hu'
    exact (relapseUp_under O n8 hB hN hJ A hu S home' aim out (by push_cast at lt; linarith) E (epochs_fewer (epochs_earlier hu' hE) blind)).elim
  | succ m ih =>
    intro s S home' aim out lt hE
    have hE : r.EpochsBetween (1 + relapseUpFallEpochs J N m) s T := by
      have : relapseUpFallEpochs J N (m + 1) = 1 + relapseUpFallEpochs J N m := by unfold relapseUpFallEpochs; omega
      rwa [this] at hE
    obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
    have hu' : u' ≤ u := hu'
    have hE := epochs_earlier hu' hE
    have E₁ : r.EpochsBetween (relapseHighEpochs J N) u' T := epochs_fewer hE (Nat.le_add_left _ _)
    rcases lt_or_ge (tgt r α c s l').2 X with h | ge
    · exact (relapseUp_under O n8 hB hN hJ A hu S home' aim out h E (epochs_fewer E₁ blind)).elim
    have hT := epochs_le hE
    obtain ⟨v, v1, v2, hl, v3, K, out'⟩ := S.look O n8 hB hN hJ A hu home' aim out E (epochs_fewer E₁ blind)
    rcases relapseUp_turn O n8 hB hN hJ A hu (K v v1 le_rfl) hl (by rw [v3]; exact aim) (by rw [v3]; exact ge) out' (epochs_earlier (by omega) E₁) with ⟨h1, h2, h3⟩ | ⟨W, h1, h2, -, h3, h4⟩
    · exact ⟨v, v1, by omega, K, hl, h1, h2, h3⟩
    · rw [v3] at h3
      push_cast at lt
      have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) D.step_pos.le
      obtain ⟨v', k1, k2, R⟩ := ih (v + 1) W h1 h2 h4 (by rcases h3 with h3 | h3 <;> linarith) (epochs_earlier (by omega) hE)
      refine ⟨v', by omega, k2, fun τ a1 a2 => ?_, R.looks, R.place, R.good, R.serve⟩
      rcases le_or_gt τ v with a | a
      exacts [K τ a1 a, R.wait τ a a2]

/-- The epochs of `relapseUp_back`. -/
def relapseUpBackEpochs (J N q : ℕ) : ℕ := relapseUpFallEpochs J N (q + 1)

/-- **`l'` waits on its base column with a target there, at most `3/4` above `X`**: over in time, or a good view exactly at `(b', X)`. -/
theorem relapseUp_back (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpWait r α c b b' e l l' X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (le : (tgt r α c s l').2 ≤ X + 3 / 4)
    (hE : r.EpochsBetween (relapseUpBackEpochs J N (jammedOldMoves (δ / α))) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseUpBack r α c b b' e l l' X d s v := by
  refine relapseUp_fall O n8 hB hN hJ A hu _ s S home' aim out ?_ hE
  have h := (div_le_iff₀ O.duo.step_pos).1 (Nat.le_ceil (3 / 4 / (δ / α)))
  have h' := O.duo.step_pos
  unfold jammedOldMoves
  push_cast
  linarith

/-- **`l'` waits on its base column with a target there, more than `3/4` above `X`, or above `X` by less than the least step**: over in time. -/
theorem relapseUp_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpWait r α c b b' e l l' X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (gt : X < (tgt r α c s l').2)
    (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseUpBackEpochs J N 0) s T) : False := by
  have hE : r.EpochsBetween (1 + relapseUpFallEpochs J N 0) s T := by
    have : relapseUpBackEpochs J N 0 = 1 + relapseUpFallEpochs J N 0 := by unfold relapseUpBackEpochs relapseUpFallEpochs; omega
    rwa [this] at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hE := epochs_earlier hu' hE
  have E₁ : r.EpochsBetween (relapseHighEpochs J N) u' T := epochs_fewer hE (Nat.le_add_left _ _)
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, hl, v3, K, out'⟩ := S.look O n8 hB hN hJ A hu home' aim out E (epochs_fewer E₁ (Nat.le_add_right _ _))
  rcases relapseUp_turn O n8 hB hN hJ A hu (K v v1 le_rfl) hl (by rw [v3]; exact aim) (by rw [v3]; exact gt.le) out' (epochs_earlier (by omega) E₁) with ⟨h1, -⟩ | ⟨W, h1, h2, h5, h3, h4⟩
  · exact gt.ne (congrArg Prod.snd (h1.symm.trans v3))
  · rw [v3] at h3 h5
    have lt : (tgt r α c (v + 1) l').2 < X := by
      rcases h3 with h3 | h3
      · rcases far with far | far <;> linarith
      · exact h3
    obtain ⟨u, ⟨u'', E', hu''⟩, hE⟩ := epochs_add (0 + 1) (epochs_earlier (show v + 1 ≤ u' by omega) hE)
    have hu'' : u'' ≤ u := hu''
    exact relapseUp_under O n8 hB hN hJ A hu W h1 h2 h4 lt E' (epochs_fewer (epochs_earlier hu'' hE) (Nat.le_add_right _ _))

/-! ## 7. An old target of `d` that is neither `X` nor its row -/

/-- **`d`, of the half of `l'`, is neither at `X` nor on its row, nor is on a way that meets them**, while `l'` waits. -/
structure RelapseUpAstray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  wait : RelapseUpWait r α c b b' e l l' X d t
  half : InHalf r α c b' d
  low : (plc r α c t d).2 < X ∧ (tgt r α c t d).2 < X
  off : (rowOf w.1.col X d < (plc r α c t d).2 ∧ rowOf w.1.col X d < (tgt r α c t d).2) ∨ ((plc r α c t d).2 < rowOf w.1.col X d ∧ (tgt r α c t d).2 < rowOf w.1.col X d)

theorem RelapseUpAstray.no_home (S : RelapseUpAstray r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  have h2 := hH.1 d (D.inner t S.wait.foll)
  rw [(S.wait.kept.half f hf fd).1] at h1
  linarith [S.low.1]

/-- `l'` has no good view: a service of level `X` does not fit `d`, which only `l'` could call. -/
theorem RelapseUpAstray.blind (S : RelapseUpAstray r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain ⟨h1, a, -, hI⟩ := S.wait.kept.level D n8 A hu S.wait.off.1 (D.lead' t) hS
  rcases relapseUp_spot D (SevenLastMono.team_in D z z') (by rw [h1]) (D.lead' t) hI S.half with h | h
  · linarith [S.low.1]
  · rcases S.off with k | k <;> linarith [k.1]

/-- **One event**: it lasts, or `d` has come above `X`. -/
theorem RelapseUpAstray.next (S : RelapseUpAstray r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    RelapseUpAstray r α c b b' e l l' X d (t + 1) ∨ RelapseUpFly r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  refine (S.wait.next O ht n8 A hu hH fun _ => S.blind D n8 A hu).imp (fun W => ⟨W, S.half, S.wait.low_next O ht n8 A hH S.wait.foll S.low, ?_⟩) id
  rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine S.off.imp (fun h => ⟨SevenLastHomeOutReunion.pos_mix b0 b1 h.1 h.2, h.2⟩) fun h => ⟨?_, h.2⟩
    exact (relapseIn_le_mix b0 b1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h.1 h.2)
  · rw [e1]
    rcases relapseInLeft_look (d := d) O ht n8 A S.wait.off.1 (fun f hf fd => (S.wait.kept.half f hf fd).1) S.wait.kept.lead.1 hH S.wait.foll hl with k | ⟨m, -, k, k', -⟩ | ⟨k, -⟩
    · rw [k]; exact S.off.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩
    · have off := S.off
      rw [relapseIn_row] at off ⊢
      generalize (rk (palette w.1.col) (w.1.col d) : ℤ) = q at off ⊢
      obtain ⟨a1, a2⟩ := abs_le.1 k
      obtain ⟨a3, a4⟩ := abs_le.1 k'
      refine off.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
      · have h5 : (-1 : ℝ) < ((q + m : ℤ) : ℝ) := by push_cast; linarith [h.1]
        have h6 : -1 < q + m := by exact_mod_cast h5
        have h7 : (0 : ℝ) ≤ ((q + m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ q + m)
        push_cast at h7
        linarith
      · have h5 : ((q + m : ℤ) : ℝ) < 0 := by push_cast; linarith [h.1]
        have h6 : q + m < 0 := by exact_mod_cast h5
        have h7 : ((q + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : q + m ≤ -1)
        push_cast at h7
        linarith
    · exact (jammedOld_halves D k S.half).elim

/-- **`RelapseUpAstray`: over in time**, wherever `l'` is. -/
theorem relapseUp_astray_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseUpAstray r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseUpAstray r α c b b' e l l' X d τ ∨ RelapseUpFly r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).elim (fun k => k.next O (by omega) n8 A hu) fun k => .inr (k.next O (by omega) n8 A hu)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.no_home D n8) fun k => k.no_home D n8)
    (fun τ h1 h2 _ => (run τ h1 h2).elim (fun k => k.blind D n8 A hu) fun k => k.blind D n8 A hu (D.lead' τ))
    (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.wait.kept.half f hf fd) fun k => k.half f hf fd) hE

/-- **A follower `d` of the half of `l'` with an old target that is neither `X` nor its row**: in an open run `l'` can be back at `(b', X)` with a good view only in the first epoch, before `d` looks; and then `d` is exactly at `X` or on its row, with its old target still before it. -/
theorem relapseUp_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (hd : InHalf r α c b' d) (ne : (tgt r α c s d).2 ≠ X ∧ (tgt r α c s d).2 ≠ rowOf w.1.col X d)
    (E : r.Epoch s u) (sv : s ≤ t) (R : RelapseUpBack r α c b b' e l l' X d s t) (hE : r.EpochsBetween (jammedOldBlind J N) t T) :
    t < u ∧ (tgt r α c t d).2 = (tgt r α c s d).2 ∧ ((plc r α c t d).2 = X ∨ (plc r α c t d).2 = rowOf w.1.col X d) := by
  have D := O.duo
  have key : ∀ τ, s ≤ τ → τ ≤ t → r.Looks τ d → (plc r α c τ d).2 = (tgt r α c s d).2 → False := by
    intro τ h1 h2 hl h3
    have W := R.wait τ h1 h2
    have lt : (plc r α c τ d).2 < X := lt_of_le_of_ne W.side.1 (by rw [h3]; exact ne.1)
    have e0 := congrArg Prod.snd (D.look hl).1
    have e0 : (tgt r α c τ d).2 = (plc r α c τ d).2 := e0
    refine relapseUp_astray_ends O n8 hB hN hJ A hu ⟨W, hd, ⟨lt, by rw [e0]; exact lt⟩, ?_⟩ (epochs_earlier h2 hE)
    rw [e0]
    rcases lt_or_gt_of_ne ne.2 with k | k
    · exact .inr ⟨by rw [h3]; exact k, by rw [h3]; exact k⟩
    · exact .inl ⟨by rw [h3]; exact k, by rw [h3]; exact k⟩
  have same : ∀ τ, s ≤ τ → τ ≤ t → (tgt r α c τ d).2 = (tgt r α c s d).2 := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ τ h1 ih =>
      intro h2
      have ih := ih (by omega)
      rcases D.one τ d with ⟨γ, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
      · rw [e2]; exact ih
      · exact (key τ h1 (by omega) hl (by rw [← ih, e0])).elim
  refine ⟨?_, same t sv le_rfl, ?_⟩
  · by_contra h
    obtain ⟨v, v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D E d
    exact key v v1 (by omega) hl (by rw [v3])
  · obtain ⟨z, z'⟩ := in_of_snd D R.good
    obtain ⟨a, -, hI⟩ := R.serve
    exact relapseUp_spot D (SevenLastMono.team_in D z z') (by rw [R.place]) (D.lead' t) hI hd

/-! ## 8. From a `Jammed` state -/

/-- **A `Jammed` state with `RelapseInLeftKept` and the target of `l'` straight above `X`**: `l'` waits, if `d`, when it is under `X`, has its target under `X`; and, when its target is above `X`, is of the half of `l'` and the target of `l'` is at most `1` above `X`. -/
theorem relapseUp_wait (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X s) (K : RelapseInLeftKept r α c b b' e l X d s) (hd : Fo r α c d) (aim : (tgt r α c s l').1 = b')
    (dn : (plc r α c s d).2 < X → (tgt r α c s d).2 < X) (up : X < (tgt r α c s d).2 → InHalf r α c b' d ∧ (tgt r α c s l').2 ≤ X + 1) : RelapseUpWait r α c b b' e l l' X d s := by
  have p2 := h.jarred.ajar.rejoin.ends.2
  refine ⟨hd, K, ⟨relapse_jammed_le h hd, dn⟩, fun k => ⟨(up k).1, by rw [p2]; exact le_add_of_nonneg_right zero_le_one, (up k).2⟩, ?_⟩
  rw [p2, aim]
  exact ⟨(offs_base D.b0').ge, (offs_base D.b0').ge⟩

/-- In a `Jammed` state `l` is not outside. -/
theorem relapseUp_jammed_out (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X s) : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1 := fun k => by
  rw [h.jarred.ajar.rejoin.ends.1] at k
  exact absurd (offs_base D.b0) k.ne'

/-- **`Jammed`, `l'` waits, its target straight above `X` by more than `3/4` or by less than the least step: over in time.** -/
theorem relapseUp_jammed_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseUpWait r α c b b' e l l' X d s) (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2)
    (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseUpBackEpochs J N 0) s T) : False := by
  have R := h.jarred.ajar.rejoin
  exact relapseUp_ends O n8 hB hN hJ R.apart R.hues S (by rw [R.ends.2]) aim (relapseUp_jammed_out O.duo h) gt far hE

/-- **`Jammed`, `l'` waits, its target on its base column at most `3/4` above `X`: over in time, or `l'` is back at `(b', X)` with a good view.** -/
theorem relapseUp_jammed_back (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseUpWait r α c b b' e l l' X d s) (aim : (tgt r α c s l').1 = b') (le : (tgt r α c s l').2 ≤ X + 3 / 4)
    (hE : r.EpochsBetween (relapseUpBackEpochs J N (jammedOldMoves (δ / α))) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseUpBack r α c b b' e l l' X d s v := by
  have R := h.jarred.ajar.rejoin
  exact relapseUp_back O n8 hB hN hJ R.apart R.hues S (by rw [R.ends.2]) aim (relapseUp_jammed_out O.duo h) le hE

/-- **The only follower off `X` is `d`, and a leader goes straight up**: `l'` waits. -/
theorem relapseUp_only (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X s) (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (hd : Fo r α c d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f)
    (side : InHalf r α c b' d ∨ 10 ≤ w.1.n) (C : RelapseInLeftHue r α c d ∨ (InHalf r α c b' d ∧ (plc r α c s d).2 = X ∧ X ≤ (tgt r α c s d).2))
    (dn : (plc r α c s d).2 < X → (tgt r α c s d).2 < X) (up : X < (tgt r α c s d).2 → InHalf r α c b' d ∧ (tgt r α c s l').2 ≤ X + 1) : RelapseUpWait r α c b b' e l l' X d s := by
  have tl : tgt r α c s l = (b, X) := h.rest.resolve_right fun k => by
    rw [k] at gt; exact lt_irrefl _ gt
  exact relapseUp_wait D h ⟨fun f hf fd => rest f hf.1 fd, side, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, C⟩,
    by rw [h.jarred.ajar.rejoin.ends.1, tl]; exact ⟨le_rfl, le_rfl⟩⟩ hd aim dn up

/-- **The only follower off `X` is `d`, of the half of `l'`, with an old target that is neither `X` nor its row, and `l'` goes straight up by at most `3/4`: over in time**, or `l'` is back at `(b', X)` with a good view in the first epoch, and then `d` still stands exactly at `X` or on its row
with this old target. -/
theorem relapseUp_only_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (le : (tgt r α c s l').2 ≤ X + 3 / 4)
    (hd : InHalf r α c b' d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (C : RelapseInLeftHue r α c d ∨ ((plc r α c s d).2 = X ∧ X ≤ (tgt r α c s d).2))
    (dn : (plc r α c s d).2 < X → (tgt r α c s d).2 < X) (ne : (tgt r α c s d).2 ≠ X ∧ (tgt r α c s d).2 ≠ rowOf w.1.col X d) (E : r.Epoch s u)
    (hE : r.EpochsBetween (relapseUpBackEpochs J N (jammedOldMoves (δ / α)) + jammedOldBlind J N) s T) :
    ∃ v, s ≤ v ∧ v < u ∧ RelapseUpBack r α c b b' e l l' X d s v ∧ (tgt r α c v d).2 = (tgt r α c s d).2 ∧ ((plc r α c v d).2 = X ∨ (plc r α c v d).2 = rowOf w.1.col X d) := by
  have R := h.jarred.ajar.rejoin
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have S := relapseUp_only O.duo h aim gt hd.1 rest (.inl hd) (C.imp id fun k => ⟨hd, k⟩) dn fun _ => ⟨hd, by linarith⟩
  obtain ⟨v, v1, v2, V⟩ := relapseUp_jammed_back (O.mono (epochs_le E₂)) n8 hB hN hJ h S aim le E₁
  obtain ⟨a1, a2, a3⟩ := relapseUp_first O n8 hB hN hJ R.apart R.hues hd ne E v1 V (epochs_earlier v2 E₂)
  exact ⟨v, v1, a1, V, a2, a3⟩

/-! ## 9. What is left -/

/-- **What is left of `RelapseInLeftRest`**, a condition on one state: it is `RelapseInLeftRest`; and if a leader waits (`RelapseUpWait`, for some `d`) with its target straight above `X`, then this target is from the least step `δ / α` to `3/4` above `X`. -/
structure RelapseUpRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : RelapseInLeftRest r α c b b' e l l' X t
  band : ∀ d, RelapseUpWait r α c b b' e l l' X d t → (tgt r α c t l').1 = b' → X < (tgt r α c t l').2 → X + δ / α ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 3 / 4
  band' : ∀ d, RelapseUpWait r α c b' b e l' l X d t → (tgt r α c t l).1 = b → X < (tgt r α c t l).2 → X + δ / α ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ X + 3 / 4

theorem RelapseUpRest.symm (h : RelapseUpRest r α c b b' e l l' X t) : RelapseUpRest r α c b' b e l' l X t := ⟨h.left.symm, h.band', h.band⟩

/-- **A `RelapseInLeftRest` state: over in time, or `RelapseUpRest`.** -/
theorem relapseUp_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseInLeftRest r α c b b' e l l' X s) (hE : r.EpochsBetween (relapseUpBackEpochs J N 0) s T) : RelapseUpRest r α c b b' e l l' X s := by
  have j := h.left.left.left.left.jammed
  exact ⟨h, fun d S aim gt => ⟨not_lt.1 fun k => relapseUp_jammed_ends O n8 hB hN hJ j S aim gt (.inr k) hE, not_lt.1 fun k => relapseUp_jammed_ends O n8 hB hN hJ j S aim gt (.inl k) hE⟩,
    fun d S aim gt => ⟨not_lt.1 fun k => relapseUp_jammed_ends O.symm n8 hB.symm hN hJ j.symm S aim gt (.inr k) hE, not_lt.1 fun k => relapseUp_jammed_ends O.symm n8 hB.symm hN hJ j.symm S aim gt (.inl k) hE⟩⟩

/-- **From a `RelapseUpRest` state in which `l'` waits, its target on its base column and not under `X`**, `l'` comes back to `(b', X)` with a good view, in an open run. -/
theorem relapseUp_rest_back (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseUpRest r α c b b' e l l' X s) (S : RelapseUpWait r α c b b' e l l' X d s) (aim : (tgt r α c s l').1 = b') (ge : X ≤ (tgt r α c s l').2)
    (hE : r.EpochsBetween (relapseUpBackEpochs J N (jammedOldMoves (δ / α))) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseUpBack r α c b b' e l l' X d s v := by
  refine relapseUp_jammed_back O n8 hB hN hJ h.left.left.left.left.left.jammed S aim ?_ hE
  rcases ge.eq_or_lt with k | k
  · linarith
  · exact (h.band d S aim k).2

/-- **`HomeRelapseInLeft`, and**: the `RelapseInLeftRest` state that comes from every state up to `T₁` with the leaders `Apart` and neither inside is a `RelapseUpRest`; and if a leader waits in it, with a target on its base column that is not under `X`, a `RelapseUpBack` comes after it. -/
structure HomeRelapseUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeRelapseInLeft r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseUpRest r α c b b' e l l' X v ∧
    (∀ d, RelapseUpWait r α c b b' e l l' X d v → (tgt r α c v l').1 = b' → X ≤ (tgt r α c v l').2 → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseUpBack r α c b b' e l l' X d v u) ∧
    (∀ d, RelapseUpWait r α c b' b e l' l X d v → (tgt r α c v l).1 = b → X ≤ (tgt r α c v l).2 → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseUpBack r α c b' b e l' l X d v u)

/-- The epochs of `apart_relapseUp`. -/
def relapseUpRestEpochs (J N S m q : ℕ) : ℕ := relapseInLeftRestEpochs J N S m q + (relapseUpBackEpochs J N 0 + relapseUpBackEpochs J N q)

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseUpRest` state, with a `RelapseUpBack` after it if a leader waits in it with a target on its base column, not under `X`. -/
theorem apart_relapseUp (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseUpRestEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseUpRest r α c b b' e l l' X v ∧
    (∀ d, RelapseUpWait r α c b b' e l l' X d v → (tgt r α c v l').1 = b' → X ≤ (tgt r α c v l').2 → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseUpBack r α c b b' e l l' X d v u) ∧
    (∀ d, RelapseUpWait r α c b' b e l' l X d v → (tgt r α c v l).1 = b → X ≤ (tgt r α c v l).2 → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseUpBack r α c b' b e l' l X d v u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, -, -⟩ := apart_relapseInLeft (O.mono hT) n8 hB hN hJ A F E₁
  have E := epochs_earlier h2 E₂
  have L := relapseUp_rest O n8 hB hN hJ h (epochs_fewer E (Nat.le_add_right _ _))
  have E := epochs_fewer E (Nat.le_add_left _ _)
  exact ⟨X, v, h1, h2.trans hT, L, fun d S aim ge => relapseUp_rest_back O n8 hB hN hJ L S aim ge E, fun d S aim ge => relapseUp_rest_back O.symm n8 hB.symm hN hJ L.symm S aim ge E⟩

/-- The epochs of `over_or_homeRelapseUp` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseUpEpochs (n J N S m k q : ℕ) : ℕ := homeRelapseInLeftEpochs n J N S m k q + relapseUpRestEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapseUp` for one of the leaders. -/
theorem over_or_homeRelapseUp (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseUpEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapseUp r α c b b' e l l' t T₁ T ∨ HomeRelapseUp r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseUpEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeRelapseInLeft D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapseUp O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapseUp O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapseUp

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
