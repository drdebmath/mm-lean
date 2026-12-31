module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapseUp

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: the first homecoming or good view beside one follower with an old target

Hub task 8126, after 8100 (`SevenLastHomeOutRelapseUp.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: the first half of item (3) of the task (`d` goes up from `X`, the target of `l'` more than `1` above `X`) is over in time if `d` is of the half of `l'` (`InHalf b' d`; the half of `l`, `n ≥ 10`, is open); its second half (`d` under `X`, its target at `X` or above) is reduced to one event;
and there is a smaller residual.  Item (1), what follows the good view, item (2), a full relapse as a run, and item (4), both leaders at rest, are not closed.

The words of `SevenLastHomeOutRelapseUp.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Apart`, `Hues`, `Free`, `Jammed`, `RelapseInLeftKept`, `RelapseInLeftHue`, `RelapseUpWait`, `RelapseUpBack`, `RelapseUpRest`.
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.  The *row* of a follower under `X` is `rowOf X f`.  The *least step* is `δ / α`.

## Results

1. **`relapseBand_event`**: let `RelapseInLeftKept X d` hold, and let `l'` not be inside, place and target.  Then the run is over in time, or there is a **first event** (`RelapseBandEvent`): a homecoming on `X`, or a look of `l'` exactly at `(b', X)` with a good view, a service of level `X`; and until then
   `RelapseInLeftKept` holds, `l'` is not inside, and there is no homecoming and no good view of `l'`.  Nothing is asked of the heights of `l'`, nor of the side, the place and the target of `d` beyond `RelapseInLeftKept`; `RelapseUpWait` asks for both.
2. **`relapseBand_first`**: if `d` is of the half of `l'`, and its old target is neither `X` nor its row, the event comes in the first epoch, before `d` looks, with `d` exactly at `X` or on its row.
3. **`relapseBand_tall`**: if the target of `l'` is on its base column, more than `3/4` above `X`, the event is a homecoming on `X`, not a good view.  This holds for any `d`, so also for `d` under `X` with its target at `X` or above.
4. **`relapseBand_only_rise_ends`**: let `d` be the only follower off `X`, of the half of `l'`, at `X` with its target above `X`, and let the target of `l'` be straight above `X`, by more than `3/4` (also by more than `1`) or by less than the least step: over in time.  `relapseBand_jammed_rise_ends` asks for `RelapseInLeftKept` only.
5. **The residual** `RelapseBandRest`, a condition on one state (`relapseBand_rest`): `RelapseUpRest`, and in the case of 4 the target of `l'` is from `δ / α` to `3/4` above `X`, for either leader.  `RelapseUpRest` is a field, so `RelapseBandRest` is contained in it.  What it takes out are the states of 4 in which the target of the leader is
   more than `1` above `X`, and these are over in time.  It is not shown that such states occur.
6. **`over_or_homeRelapseBand`** puts 5 and 1 into the reduction for case B with both leaders home.

## Why

* **Once `d` is above `X`, no leader has a good view, however high `l'` is** (`RelapseBandFly.blind`).  A service has the level `X`, for two followers of the half of `l'` rest there, and it does not fit `d`.  In a final view all followers are within `1/4` of their rows.  The colour twin of `d` is not above `X`, and `d` is above it, so their row is within `1/4` of `X`,
  and every follower at `X` has their colour.  So either some follower of the half of `l'` has another colour (`RelapseBandHue`), and there is no final view; or the whole half has the colour of `d`, then `RelapseInLeftHue` holds, and `RelapseInLeftKept` lasts whatever `d` does (`relapseBand_kept_next`).
* **So a leader `l'` without an event is blind for ever**, beside a follower at rest and without a homecoming, and the start is over (`SevenLastHomeAlone.blind_over`).
* **A tall target.**  At its look at the old target `l'` has no good view, for it is not at `(b', X)`; it goes out level, and its target stays outside until a homecoming.
* **`d` going up from `X`.**  At an event `d` is at `X` or on its row, and once it is above `X` it stays there; so until the event it is still at `X`.  In this time some follower is under `X` for good, or all followers are at `X` and `l'` stays out high; in both cases there is no homecoming.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a follower) with the bounds `hN`, `hJ` for `N`, `J`.
*Apart* and *Hues* are `A : Apart` and `hu : Hues`.  *Kept* is `S : RelapseInLeftKept` at the time named; *Off* is `RelapseBandOff` (`l'` not inside, place and target).  *Half* is `hd : InHalf b' d`.  *Now* is `ht : t ≤ T`; *Looks* is `hl` (`l'` looks at `t`); *No home* is `hH`; *Blind* is that a look of `l'` at `t` is no good view.
*Rise* is `p`, `up` (`d` is at `X`, its target above `X`).  *Column* is `home'`, `aim` (`l'` and its target are on its base column).  *Out* is `out` (if `l` is outside, so is its target).  *`hE` from `s`* are the epochs from `s` to `T`, their number is given.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapseBand`** | Duo, Eight, `hF` (a frame at the start), Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` to `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapseBand` for one of the two leaders; `allEpochs`, then `homeRelapseBandEpochs` |
| **`apart_relapseBand`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseBandRest` state from `s` to `T`, and a `RelapseBandEvent` of a leader after it if Kept holds there for it and some `d`; `relapseBandRestEpochs` |
| **`relapseBand_rest`** | Open, Eight, Low, `h : RelapseUpRest` at `s`, `hE` from `s` | PROVED: `RelapseBandRest` at `s`; `relapseBandAllEpochs` |
| **`relapseBand_only_rise_ends`** | Open, Eight, Low, `h : Jammed` at `s`, Half, `rest` (all other followers rest on `X`), Rise, `aim` (the target of `l'` is on its base column), `gt` (above `X`), `far` (by more than `3/4` or by less than `δ / α`), `hE` from `s` | PROVED: contradiction; `relapseUpBackEpochs J N 0 + relapseBandEpochs J N` |
| **`relapseBand_jammed_rise_ends`** | the same with Kept at `s` in place of `rest` | PROVED: contradiction; the same number |
| **`relapseBand_jammed_event`** | Open, Eight, Low, `h : Jammed` at `s`, Kept at `s`, `hE` from `s` | PROVED: a `RelapseBandEvent` from `s` to `T`; a homecoming if the target of `l'` is on its base column, more than `3/4` above `X`; `jammedOldBlind` |
| **`relapseBand_event`** | Open, Eight, Low, Apart, Hues, Kept and Off at `s`, `hE` from `s` | PROVED: a `RelapseBandEvent` from `s` to `T`; `jammedOldBlind` |
| **`relapseBand_first`** | Open, Eight, Low, Apart, Hues, Half, `ne` (the target of `d` at `s` is neither `X` nor its row), `Ep` (an epoch from `s` to `u`), `sv : s ≤ v`, `E : RelapseBandEvent` from `s` at `v`, `hE` from `v` | PROVED: `v < u`, `d` has the target height it had at `s`, and is exactly at `X` or on its row; `jammedOldBlind` |
| **`relapseBand_tall`** | Open, Eight, Low, Apart, Hues, Kept, Column at `s`, `far` (the target of `l'` is more than `3/4` above `X`), `hE` from `s` | PROVED: a `RelapseBandEvent` that is a homecoming on `X`, with the target of `l'` outside; `jammedOldBlind` |
| **`relapseBand_rise_ends`** | Open, Eight, Low, Apart, Hues, Kept, Half, Rise, Column, `far` (as before), Out at `s`, `hE` from `s` | PROVED: contradiction; `relapseBandEpochs` |
| `relapseBand_kept_next` | Kept at `t`, `C : RelapseInLeftHue d`, Open, Now, Eight, Apart, Hues, `o` (`l'` is not inside), No home | PROVED: Kept at `t + 1` |
| `relapseBand_hue` | Duo, Eight, Apart, Hues, `h` (not `RelapseBandHue d`) | PROVED: `RelapseInLeftHue d` |
| `RelapseBandFly.blind` | `S : RelapseBandFly` at `t`, Duo, Eight, Apart, Hues, `hp` (`p` is a leader) | PROVED: no good view of `p` |
| `RelapseBandFly.no_home` | `S : RelapseBandFly` at `t`, Duo, Eight | PROVED: no homecoming |
| `RelapseBandFly.next` | `S : RelapseBandFly` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1` |
| `relapseBand_above_next` | Open, Now, Eight, Apart, Half, `half` (the others of this half rest on `X`), `lead` (`l` is not above `X`), `o` (`l'` is not inside), No home, `up` (`d` is above `X`, place and target) | PROVED: `d` is so at `t + 1` |
| `RelapseBandOff.next` | Off at `t`, Duo, No home, Blind | PROVED: Off at `t + 1` |
| `RelapseBandEvent.spot` | `E : RelapseBandEvent` at `t`, Duo, Half | PROVED: `d` is at `X` or on its row at `t` |
| `RelapseBandEvent.not_above` | `E : RelapseBandEvent` from `s` at `t`, Open, Now, Eight, Apart, Half, `s ≤ v ≤ t` | PROVED: at `v`, `d` is not above `X` with its target above `X` |
| `relapseBand_base_no_home` | Kept at `t`, Duo, Eight, `home'` (`l'` is on its base column) | PROVED: no homecoming |
| `relapseBand_level` | Kept at `t`, Open, Now, Eight, Looks, `home'`, `far` (`l'` is more than `3/4` above `X`), `hS` (no good view) | PROVED: `l'` goes level to a target outside |
| `relapseBand_way` | Duo, `hz` (the target `z` is on the base column), `h` (`l'` is on its base column with the target `z`), `hl` (`l'` does not look) | PROVED: the same at `t + 1` |
| `relapseBand_out_next` | Duo, No home, Blind, `h` (the target of `l'` is outside) | PROVED: it is so at `t + 1` |
| `relapseBand_low_or` | Kept at `t`, Duo, `p` (`d` is at `X`) | PROVED: a follower is under `X`, place and target, or all followers are at `X` |
| `relapseBand_low_next` | Kept at `t`, `o` (`l'` is not inside), Open, Now, Eight, Apart, No home, `hg` (`g` is a follower), `h` (under `X`, place and target) | PROVED: `g` is so at `t + 1` |
| `relapseBand_high_no_home` | Duo, `h` (`l'` is `High`) | PROVED: no homecoming on `X` |
| `relapseBand_high_look` | Open, Now, Looks, No home, `hS` (no good view), `flat` (all followers are at `X`), `h` (`l'` is `High`) | PROVED: `High` with the new target, or `l` is at exactly `2/5` outside |
| `RelapseBandRest.symm` | `h : RelapseBandRest` | PROVED: the same with the leaders exchanged |
| `RelapseBandHue`, `RelapseBandOff`, `RelapseBandFly`, `RelapseBandEvent`, `RelapseBandRest`, `HomeRelapseBand`, and the numbers `relapseBandEpochs`, `relapseBandAllEpochs`, `relapseBandRestEpochs`, `homeRelapseBandEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.
`relapseBand_kept_next`, `RelapseBandFly`, `relapseBand_low_or`, `relapseBand_low_next` and `relapseBand_high_look` follow `RelapseInLeftKept.next`, `RelapseUpFly`, `relapseUp_low_or`, `RelapseUpWait.low_next` and `RelapseUpHigh.look` with other hypotheses.

**Not covered here.**

* **What follows a `RelapseBandEvent`**, items (1) and (2): neither over in time, nor a number that falls, nor an admitted run, neither after the good view nor after the homecoming; no full relapse is written down as a run, for no `n`.  So open are:
  * the target of `l'` from `δ / α` to `3/4` above `X`, for every `d` with `RelapseInLeftKept`: only the event is proved, and its time by `relapseBand_first`;
  * `d` under `X` with a target at `X` or above: only the event, and that it is a homecoming if the target of `l'` is more than `3/4` above `X`; it is not shown that this homecoming occurs;
  * `d` of the half of `l` (`n ≥ 10`) at `X` or above, or with a target at `X` or above: the same.
* **One follower `d` off `X` without `RelapseInLeftKept`**: `d` of the half of `l` for `n = 8`, unless `JammedOldKept` holds; and `RelapseInLeftHue d` fails, `d` is not of the half of `l'`, at `X`, with no target under `X`, and no follower of the half of `l` is on or under its row, place and target.
* **Two or more followers off `X`**: covered only as far as `RelapseInLeftKept` (so at most one of the half of `l'`) or `JammedOldKept` goes.
* **Both leaders at rest**, item (4), for `n = 8` and in general: all of it but `RelapseInLift` for `n ≥ 10`; with `RelapseInLeftKept` only the event is proved, and it can be the next look of `l'` at `(b', X)`.
* **The target of `l'` `Below` its home line**: nothing new.  Open as in `SevenLastHomeOutRelapseInLeft.lean`: two or more followers of the half of `l'` off `X`;
  or `n = 8` and a follower of the half of `l` off `X` goes up, or down without being the nearest, with none of this half on or under its row, place and target;
  or no follower of the half of `l` is so, and `RelapseInLeftHue d` fails, and `d` does not go up from `X`; or none is so, and two or more followers off `X` do not fit `RelapseInLeftTwo`.
* **Whether the states that `RelapseLeft`, `RelapseInLeft`, `RelapseInLeftRest`, `RelapseUpRest` and `RelapseBandRest` take out occur**: not settled; nor whether `RelapseBandRest`, `RelapseBandEvent`, `RelapseUpBack`, `RelapseIn` or `HomeRelapseBand` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapseBand` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* `HomeRelapseBand`, like `HomeRelapseUp`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseBandRest` is a condition on one state.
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

namespace SevenLastHomeOutRelapseBand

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
open SevenLastHomeOutRelapseUp
open SevenLastHomeOutBack (gone_ends)
open SevenLastHomeOutReunion (break_high)
open SevenLastHomeOutHalfway (out_mix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g p : Fin w.1.n}
  {s t u T T₁ N J : ℕ} {B X Y Z β : ℝ} {a : Fin w.1.m}

/-! ## 1. `RelapseInLeftKept` when `RelapseInLeftHue` holds -/

/-- **Some follower of the half of `l'`, another one than `d`, has another colour than `d`.**  A condition on the team only. -/
def RelapseBandHue (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (d : Fin w.1.n) : Prop := ∃ f, InHalf r α c b' f ∧ f ≠ d ∧ w.1.col f ≠ w.1.col d

/-- One of `RelapseInLeftHue` and `RelapseBandHue` holds. -/
theorem relapseBand_hue (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (h : ¬ RelapseBandHue r α c b' d) : RelapseInLeftHue r α c d := by
  by_contra k
  obtain ⟨i, -, -, -, F⟩ := relapseInLeft_not_hue D A hu k
  obtain ⟨f, hf, fd, fi⟩ := third_in D.symm n8 d i
  exact h ⟨f, hf, fd, (F f hf.1 fd fi).1⟩

/-- **With `RelapseInLeftHue`, `RelapseInLeftKept` lasts whatever `d` does**, while `l'` is not inside and there is no homecoming.  (`RelapseInLeftKept.next` leaves open that `d` has left `X` upwards; the proof is the same.) -/
theorem relapseBand_kept_next (S : RelapseInLeftKept r α c b b' e l X d t) (C : RelapseInLeftHue r α c d) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : RelapseInLeftKept r α c b b' e l X d (t + 1) := by
  have D := O.duo
  rcases S.next O ht n8 A hu o hH with K | ⟨-, -, half, -, lead⟩
  · exact K
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A o (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  refine ⟨half, S.side, ?_, lead⟩
  rcases S.rest with ⟨g, hg, g1, g2⟩ | ⟨⟨i, R, M⟩, -⟩
  · refine .inl ⟨g, hg, ?_⟩
    unfold RelapseInRow
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 g1 g2, g2⟩
    · rw [e1]
      refine ⟨g1, ?_⟩
      rcases look hg.1 hl with h | ⟨m, -, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact g1
      · rw [relapseIn_row] at g1 ⊢
        generalize (rk (palette w.1.col) (w.1.col g) : ℤ) = q at g1 ⊢
        have h3 := (abs_le.1 h).1
        have h4 := (abs_le.1 h').2
        have h5 : ((q + m : ℤ) : ℝ) < 0 := by push_cast; linarith
        have h6 : q + m < 0 := by exact_mod_cast h5
        have h7 : ((q + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : q + m ≤ -1)
        push_cast at h7
        linarith
      · exact h.trans g1
  by_cases mv : ∃ j, Fo r α c j ∧ j ≠ d ∧ r.Looks t j ∧ (tgt r α c (t + 1) j).2 ≠ (plc r α c t j).2
  swap
  · push Not at mv
    refine .inr ⟨⟨i, fun f hf fd fi => rest_next D (R f hf fd fi) (mv f hf fd), fun hi id' ni => ?_⟩, .inl C⟩
    obtain ⟨m1, m2, m3⟩ := M hi id' fun h => ni (rest_next D h (mv i hi.1 id'))
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      rw [e3, e2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 m2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m2)], m3⟩
    · rw [e1, mv i hi.1 id' hl]
      exact ⟨m1, le_rfl, m3⟩
  obtain ⟨j, hj, jd, hl, mv⟩ := mv
  have e1 := (D.look hl).2.1
  have keep : ∀ k, k ≠ j → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
    rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd (looks_same h'.1 hl) hk
  have same : ∀ {k y}, k ≠ j → At r α c y t k → At r α c y (t + 1) k := fun hk h => ⟨by rw [e1]; exact h.1, by rw [keep _ hk]; exact h.2⟩
  rcases look hj hl with h | ⟨m, m0, h, -, W, hW⟩ | ⟨hjb, h3, Ξ, hΞ, rows, near⟩
  · exact absurd h mv
  · exfalso
    by_cases ji : j = i
    · subst ji
      obtain ⟨f, f', ⟨hf, fd, fi⟩, ⟨hf', fd', fi'⟩, nc⟩ := C j
      exact nc (col_of_row ((hW f hf fi).symm.trans (((R f hf fd fi).1.trans (R f' hf' fd' fi').1.symm).trans (hW f' hf' fi'))))
    · rw [(R j hj jd ji).1] at h; exact relapseInLeft_small m0 h
  have XΞ : X = Ξ := by
    obtain ⟨f, hf, fi, fj, fd⟩ : ∃ f, InHalf r α c b f ∧ f ≠ i ∧ f ≠ j ∧ f ≠ d := by
      rcases S.side with hd | n10
      · obtain ⟨f, hf, fi, fj⟩ := third_in D n8 i j
        exact ⟨f, hf, fi, fj, fun h => jammedOld_halves D hf (h ▸ hd)⟩
      · exact relapseIn_four D n10 (D.lead 0).1 i j d
    rcases rows f hf fj with h | h <;> rw [(R f hf.1 fd fi).1] at h
    · exact h
    · have := rowOf_le w.1.col Ξ f
      linarith
  subst XΞ
  by_cases dm : InHalf r α c b i ∧ i ≠ d ∧ ¬ At r α c X t i ∧ j ≠ i
  · obtain ⟨hi, id', ni, ji⟩ := dm
    obtain ⟨-, m2, m3⟩ := M hi id' ni
    have h := near i hi (m3 j hjb ji jd)
    refine .inl ⟨i, hi, ?_⟩
    unfold RelapseInRow
    rw [e1, keep i (Ne.symm ji)]
    exact ⟨h.le, m2.trans h.le⟩
  have all : ∀ f, Fo r α c f → f ≠ d → f ≠ j → At r α c X t f := fun f hf fd fj => by
    by_cases fi : f = i
    · subst fi
      rcases half_or D hf with h | h
      · by_contra k
        exact dm ⟨h, fd, k, Ne.symm fj⟩
      · exact S.half f h fd
    · exact R f hf fd fi
  refine .inr ⟨⟨j, fun f hf fd fj => same fj (all f hf fd fj), fun _ _ _ => ⟨?_, by rw [e1]; exact h3, fun f hf fj fd => ?_⟩⟩, .inl C⟩
  · rw [e1]
    by_cases k : At r α c X t j
    · exact k.1.le
    by_cases ji : j = i
    · subst ji; exact (M hjb jd k).1
    · exact absurd (R j hj jd ji) k
  · refine lt_of_le_of_ne (not_lt.1 fun lt => ?_) fun h => fj (SevenRowGroups.dist_inj D.n5 D.even (D.lead t).1 h).symm
    have h1 := near f hf lt
    rw [(all f hf.1 fd fj).1] at h1
    linarith [rowOf_le w.1.col X f]

/-! ## 2. Once `d` is above `X`, at any height of `l'` -/

/-- **`l'` is not inside**, neither with its place nor with its target. -/
def RelapseBandOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop := 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

theorem RelapseBandOff.next (S : RelapseBandOff r α c b' l' t) (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : RelapseBandOff r α c b' l' (t + 1) := by
  obtain ⟨u1, u3⟩ := S
  unfold RelapseBandOff
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, u3⟩
    show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 u3, mul_nonneg (sub_nonneg.2 b1) u1]
  · rw [e1]
    exact ⟨u1, (le_min (by norm_num) u1).trans (D.bad_mono hl ⟨hH, bl hl⟩).1⟩

/-- **`d`, of the half of `l'`, has come above `X`**: the others of this half rest on `X`; `l` is not above `X`; `l'` is not inside, at any height; and `RelapseInLeftKept` holds, or no other follower is above `X` and `RelapseBandHue` holds.
All this for places and targets.  (`RelapseUpFly` asks that `l'` is at most `1` above `X`.) -/
structure RelapseBandFly (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : InHalf r α c b' d
  up : X < (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  rest : RelapseInLeftKept r α c b b' e l X d t ∨ ((∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X) ∧ RelapseBandHue r α c b' d)
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  off : RelapseBandOff r α c b' l' t

theorem RelapseBandFly.no_home (S : RelapseBandFly r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  have h2 := hH.1 d (D.inner t S.foll.1)
  rw [(S.half f hf fd).1] at h1
  linarith [S.up.1]

/-- **No leader has a good view**, however high `l'` is: a service would have the level `X`, but `d` is above it; and in a final view `d`, its colour twin, which is not above `X`, and a follower of another colour at `X` do not fit together. -/
theorem RelapseBandFly.blind (S : RelapseBandFly r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.off.1).trans (offs_base D.b0').symm)
  obtain ⟨a, -, -, Y, hI | hF⟩ := hS
  · obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
    have pf := (S.half f hf fd).1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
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
  · rcases S.rest with K | ⟨le, f, hf, fd, nc⟩
    · exact K.no_final D n8 A hu hp hF
    obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll.1
    have h1 := abs_le.1 (near_final D hp hF S.foll.1)
    have h2 := abs_le.1 (near_final D hp hF hg)
    have h3 := abs_le.1 (near_final D hp hF hf.1)
    have h4 : rowOf w.1.col Y g = rowOf w.1.col Y d := by unfold rowOf; rw [cg]
    rw [(S.half f hf fd).1] at h3
    rw [h4] at h2
    have h5 := (le g hg gd).1
    have h6 := S.up.1
    refine nc (col_of_row (X := Y) ?_)
    rw [relapseIn_row] at h1 h2 h3 ⊢
    rw [relapseIn_row]
    generalize (rk (palette w.1.col) (w.1.col d) : ℤ) = q at h1 h2 ⊢
    generalize (rk (palette w.1.col) (w.1.col f) : ℤ) = q' at h3 ⊢
    have k1 : ((q - q' : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have k2 : (-1 : ℝ) < ((q - q' : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have k3 : q - q' < 1 := by exact_mod_cast k1
    have k4 : -1 < q - q' := by exact_mod_cast k2
    rw [show q' = q by omega]

/-- **Above `X`, `d` stays above `X`**, place and target, while `l'` is not inside and there is no homecoming. -/
theorem relapseBand_above_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hd : InHalf r α c b' d) (half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f) (lead : (plc r α c t l).2 ≤ X)
    (o : 0 ≤ offs b' (plc r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (up : X < (plc r α c t d).2 ∧ X < (tgt r α c t d).2) : X < (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2 := by
  have D := O.duo
  obtain ⟨u1, u2⟩ := up
  rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
    rw [e2, e3]
    exact ⟨SevenLastHomeOutReunion.pos_mix b0 b1 u1 u2, u2⟩
  · rw [e1]
    refine ⟨u1, ?_⟩
    rcases relapseInLeft_look (d := d) O ht n8 A o (fun f hf fd => (half f hf fd).1) lead hH hd.1 hl with h | ⟨m, m0, h, h', -⟩ | ⟨h, -⟩
    · rw [h]; exact u1
    · have h1 := (abs_le.1 h).2
      have h2 : (-1 : ℝ) < m := by linarith
      have h3 : -1 < m := by exact_mod_cast h2
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith [(abs_le.1 h').1]
    · exact (jammedOld_halves D h hd).elim

/-- **One event**: it lasts. -/
theorem RelapseBandFly.next (S : RelapseBandFly r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) : RelapseBandFly r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A S.off.1 (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  refine ⟨S.foll, relapseBand_above_next O ht n8 A S.foll S.half S.lead.1 S.off.1 hH S.up, fun f hf fd => rest_next D (S.half f hf fd) fun hl => ?_, ?_, ?_, S.off.next D hH fun _ => S.blind D n8 A hu (D.lead' t)⟩
  · rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  · rcases S.rest with K | ⟨le, hq⟩
    · by_cases hq : RelapseBandHue r α c b' d
      · exact (K.next O ht n8 A hu S.off.1 hH).imp id fun h => ⟨h.2.2.2.1, hq⟩
      · exact .inl (relapseBand_kept_next K (relapseBand_hue D n8 A hu hq) O ht n8 A hu S.off.1 hH)
    refine .inr ⟨fun f hf fd => ?_, hq⟩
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

/-! ## 3. The first homecoming or good view -/

/-- **The first event that matters, at `t`**: `RelapseInLeftKept` holds from `s` to `t` and `l'` is not inside; before `t` there is no homecoming and no good view of `l'`; and at `t` there is a homecoming on `X`,
or `l'` looks exactly at `(b', X)` with a good view, a service of level `X`. -/
structure RelapseBandEvent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (s t : ℕ) : Prop where
  kept : ∀ τ, s ≤ τ → τ ≤ t → RelapseInLeftKept r α c b b' e l X d τ ∧ RelapseBandOff r α c b' l' τ
  calm : ∀ τ, s ≤ τ → τ < t → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l')
  come : HomeX (plc r α c t) X ∨ (r.Looks t l' ∧ plc r α c t l' = (b', X) ∧ Snd w.1.col (plc r α c t) l' ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X)

/-- **`RelapseInLeftKept`, and `l'` not inside: over in time, or such an event.**  Nothing is asked of the heights of `l'`, nor of the place and the target of `d`. -/
theorem relapseBand_event (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseInLeftKept r α c b b' e l X d s) (o : RelapseBandOff r α c b' l' s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d s v := by
  have D := O.duo
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  by_contra no
  have now : ∀ τ, s ≤ τ → τ ≤ T → (∀ σ, s ≤ σ → σ ≤ τ → RelapseInLeftKept r α c b b' e l X d σ ∧ RelapseBandOff r α c b' l' σ) → (∀ σ, s ≤ σ → σ < τ → (¬ ∃ H, HomeX (plc r α c σ) H) ∧ (r.Looks σ l' → ¬ Snd w.1.col (plc r α c σ) l')) →
      (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') := by
    intro τ h1 h2 K C
    obtain ⟨Kτ, oτ⟩ := K τ h1 le_rfl
    refine ⟨?_, fun hl hS => ?_⟩
    · rintro ⟨H, hH⟩
      have h := hH.1 f (D.inner τ hf.1)
      rw [(Kτ.half f hf fd).1] at h
      exact no ⟨τ, h1, h2, K, C, .inl (h ▸ hH)⟩
    · obtain ⟨k1, k2⟩ := Kτ.level D n8 A hu oτ.1 (D.lead' τ) hS
      exact no ⟨τ, h1, h2, K, C, .inr ⟨hl, k1, hS, k2⟩⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T → ((∀ σ, s ≤ σ → σ ≤ τ → RelapseInLeftKept r α c b b' e l X d σ ∧ RelapseBandOff r α c b' l' σ) ∧ ∀ σ, s ≤ σ → σ < τ → (¬ ∃ H, HomeX (plc r α c σ) H) ∧ (r.Looks σ l' → ¬ Snd w.1.col (plc r α c σ) l')) ∨
      RelapseBandFly r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨fun σ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact ⟨S, o⟩, fun σ a1 a2 => absurd a1 (by omega)⟩
    | succ τ h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨K, C⟩ | F
      swap
      · exact .inr (F.next O (by omega) n8 A hu)
      obtain ⟨c1, c2⟩ := now τ h1 (by omega) K C
      obtain ⟨Kτ, oτ⟩ := K τ h1 le_rfl
      have o' := oτ.next D c1 c2
      have go : RelapseInLeftKept r α c b b' e l X d (τ + 1) → ((∀ σ, s ≤ σ → σ ≤ τ + 1 → RelapseInLeftKept r α c b b' e l X d σ ∧ RelapseBandOff r α c b' l' σ) ∧ ∀ σ, s ≤ σ → σ < τ + 1 → (¬ ∃ H, HomeX (plc r α c σ) H) ∧ (r.Looks σ l' → ¬ Snd w.1.col (plc r α c σ) l')) := fun K' => by
        refine ⟨fun σ a1 a2 => ?_, fun σ a1 a2 => ?_⟩
        · rcases Nat.le_succ_iff.1 a2 with a | rfl
          exacts [K σ a1 a, ⟨K', o'⟩]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a | rfl
          exacts [C σ a1 a, ⟨c1, c2⟩]
      by_cases hq : RelapseBandHue r α c b' d
      · rcases Kτ.next O (by omega) n8 A hu oτ.1 c1 with K' | ⟨hd, up, half, le, lead⟩
        · exact .inl (go K')
        · exact .inr ⟨hd, up, half, .inr ⟨le, hq⟩, lead, o'⟩
      · exact .inl (go (relapseBand_kept_next Kτ (relapseBand_hue D n8 A hu hq) O (by omega) n8 A hu oτ.1 c1))
  have calm : ∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') := fun τ h1 h2 => by
    rcases run τ h1 h2 with ⟨K, C⟩ | F
    · exact now τ h1 h2 K C
    · exact ⟨F.no_home D n8, fun _ => F.blind D n8 A hu (D.lead' τ)⟩
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (calm τ h1 h2).1) (fun τ h1 h2 => (calm τ h1 h2).2)
    (fun τ h1 h2 => (run τ h1 h2).elim (fun k => (k.1 τ h1 le_rfl).1.half f hf fd) fun k => k.half f hf fd) hE

/-- At the event `d`, of the half of `l'`, is exactly at `X` or on its row; at a homecoming it is at `X`. -/
theorem RelapseBandEvent.spot (E : RelapseBandEvent r α c b b' e l l' X d s t) (D : Duo r α c e b b' l l') (hd : InHalf r α c b' d) : (plc r α c t d).2 = X ∨ (plc r α c t d).2 = rowOf w.1.col X d := by
  rcases E.come with hH | ⟨-, h1, hS, a, -, hI⟩
  · exact .inl (hH.1 d (D.inner t hd.1))
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    exact relapseUp_spot D (SevenLastMono.team_in D z z') (by rw [h1]) (D.lead' t) hI hd

/-- Before the event `d`, of the half of `l'`, is never above `X` with its target above `X`. -/
theorem RelapseBandEvent.not_above (E : RelapseBandEvent r α c b b' e l l' X d s t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hd : InHalf r α c b' d) (h1 : s ≤ v) (h2 : v ≤ t) :
    ¬ (X < (plc r α c v d).2 ∧ X < (tgt r α c v d).2) := by
  intro up
  have run : ∀ τ, v ≤ τ → τ ≤ t → X < (plc r α c τ d).2 ∧ X < (tgt r α c τ d).2 := by
    intro τ a1
    induction τ, a1 using Nat.le_induction with
    | base => exact fun _ => up
    | succ τ a1 ih =>
      intro a2
      obtain ⟨K, o⟩ := E.kept τ (h1.trans a1) (by omega)
      exact relapseBand_above_next O (by omega) n8 A hd K.half K.lead.1 o.1 (E.calm τ (h1.trans a1) (by omega)).1 (ih (by omega))
  have h := (run t h2 le_rfl).1
  have := rowOf_le w.1.col X d
  rcases E.spot O.duo hd with k | k <;> linarith

/-- **If `d`, of the half of `l'`, has an old target that is neither `X` nor its row, the event comes in the first epoch**, before `d` looks; and then `d` is exactly at `X` or on its row, with this target still before it.
(`relapseUp_first` says this for a good view and a state in which `l'` waits.) -/
theorem relapseBand_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (hd : InHalf r α c b' d) (ne : (tgt r α c s d).2 ≠ X ∧ (tgt r α c s d).2 ≠ rowOf w.1.col X d) (Ep : r.Epoch s u) (sv : s ≤ v)
    (E : RelapseBandEvent r α c b b' e l l' X d s v) (hE : r.EpochsBetween (jammedOldBlind J N) v T) :
    v < u ∧ (tgt r α c v d).2 = (tgt r α c s d).2 ∧ ((plc r α c v d).2 = X ∨ (plc r α c v d).2 = rowOf w.1.col X d) := by
  have D := O.duo
  have key : ∀ τ, s ≤ τ → τ ≤ v → r.Looks τ d → (plc r α c τ d).2 = (tgt r α c s d).2 → False := by
    intro τ h1 h2 hl h3
    obtain ⟨K, o⟩ := E.kept τ h1 h2
    have e0 : (tgt r α c τ d).2 = (plc r α c τ d).2 := congrArg Prod.snd (D.look hl).1
    rcases lt_or_gt_of_ne ne.1 with lt | gt
    · rw [← h3] at lt
      refine relapseUp_astray_ends O n8 hB hN hJ A hu ⟨⟨hd.1, K, ⟨lt.le, fun _ => by rw [e0]; exact lt⟩, fun h => absurd h (by rw [e0]; exact lt.not_gt), o⟩, hd, ⟨lt, by rw [e0]; exact lt⟩, ?_⟩ (epochs_earlier h2 hE)
      rw [e0, h3]
      exact (lt_or_gt_of_ne ne.2).elim (fun k => .inr ⟨k, k⟩) fun k => .inl ⟨k, k⟩
    · exact E.not_above O (epochs_le hE) n8 A hd h1 h2 ⟨by rw [h3]; exact gt, by rw [e0, h3]; exact gt⟩
  have same : ∀ τ, s ≤ τ → τ ≤ v → (tgt r α c τ d).2 = (tgt r α c s d).2 := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ τ h1 ih =>
      intro h2
      have ih := ih (by omega)
      rcases D.one τ d with ⟨γ, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
      · rw [e2]; exact ih
      · exact (key τ h1 (by omega) hl (by rw [← ih, e0])).elim
  refine ⟨?_, same v sv le_rfl, E.spot D hd⟩
  by_contra h
  obtain ⟨v', v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D Ep d
  exact key v' v1 (by omega) hl (by rw [v3])

/-! ## 4. A target of `l'` more than `3/4` above `X` -/

/-- `l'` on its base column with a target there: there is no homecoming. -/
theorem relapseBand_base_no_home (S : RelapseInLeftKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home' : (plc r α c t l').1 = b') : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.lead.1]) (by rw [home']; exact (offs_base D.b0').le) h

/-- **The look at a target more than `3/4` above `X` on the base column, without a good view**: `l'` goes out level. -/
theorem relapseBand_level (S : RelapseInLeftKept r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hl : r.Looks t l') (home' : (plc r α c t l').1 = b') (far : X + 3 / 4 < (plc r α c t l').2) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
  have D := O.duo
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have o : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  obtain ⟨β, b0, b1, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (relapseBand_base_no_home S D n8 home') (O.no_wait ht) hS (D.inner t hf.1) (by rw [(S.half f hf fd).1]; exact far) (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  exact ⟨by rw [h1, o]; linarith, h2⟩

/-- `l'` on its base column with the target `z` there: after an event that is not its look it is so again. -/
theorem relapseBand_way (D : Duo r α c e b b' l l') {z : ℝ × ℝ} (hz : z.1 = b') (h : (plc r α c t l').1 = b' ∧ tgt r α c t l' = z) (hl : ¬ r.Looks t l') : (plc r α c (t + 1) l').1 = b' ∧ tgt r α c (t + 1) l' = z := by
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl', -⟩
  swap
  · exact absurd hl' hl
  refine ⟨?_, e2.trans h.2⟩
  rw [e1, h.2]
  show (plc r α c t l').1 + γ * (z.1 - (plc r α c t l').1) = b'
  rw [h.1, hz]; ring

/-- A target of `l'` outside stays outside, without a homecoming and without a good view. -/
theorem relapseBand_out_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (h : 0 < offs b' (tgt r α c t l').1) : 0 < offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨γ, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
  · rw [e2]; exact h
  · rw [e0] at h
    exact (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨hH, bl hl⟩).1

/-- **The target of `l'` on its base column more than `3/4` above `X`, any place and any target of `d`: over in time, or a homecoming on `X`**, before which `l'` has no good view. -/
theorem relapseBand_tall (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseInLeftKept r α c b b' e l X d s) (home' : (plc r α c s l').1 = b') (aim : (tgt r α c s l').1 = b') (far : X + 3 / 4 < (tgt r α c s l').2)
    (hE : r.EpochsBetween (jammedOldBlind J N) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d s v ∧ HomeX (plc r α c v) X ∧ 0 < offs b' (tgt r α c v l').1 := by
  have D := O.duo
  have o0 := (offs_base D.b0').ge
  obtain ⟨v, v1, v2, E⟩ := relapseBand_event O n8 hB hN hJ A hu S ⟨by rw [home']; exact o0, by rw [aim]; exact o0⟩ hE
  have run : ∀ t, s ≤ t → t ≤ v → ((plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') ∨ 0 < offs b' (tgt r α c t l').1 := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨home', rfl⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨c1, c2⟩ := E.calm t h1 (by omega)
      rcases ih (by omega) with h | h
      swap
      · exact .inr (relapseBand_out_next D c1 c2 h)
      by_cases hl : r.Looks t l'
      · have e0 := (D.look hl).1.symm.trans h.2
        exact .inr (relapseBand_level (E.kept t h1 (by omega)).1 O (by omega) n8 hl h.1 (by rw [e0]; exact far) (c2 hl)).1
      · exact .inl (relapseBand_way D aim h hl)
  refine ⟨v, v1, v2, E, ?_⟩
  rcases run v v1 le_rfl with h | h
  · rcases E.come with hH | ⟨hl, k, -⟩
    · exact (relapseBand_base_no_home (E.kept v v1 le_rfl).1 D n8 h.1 ⟨X, hH⟩).elim
    · have e0 := congrArg Prod.snd ((D.look hl).1.symm.trans h.2)
      rw [k] at e0
      have e0 : X = (tgt r α c s l').2 := e0
      linarith
  · rcases E.come with hH | ⟨hl, k, -⟩
    · exact ⟨hH, h⟩
    · rw [(D.look hl).1, k] at h
      exact absurd (offs_base D.b0') h.ne'

/-! ## 5. `d` goes up from `X` -/

/-- **With `d` at `X`, some follower is under `X`, place and target, or all followers are at `X`.** -/
theorem relapseBand_low_or (S : RelapseInLeftKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (p : (plc r α c t d).2 = X) : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ∀ f, Fo r α c f → (plc r α c t f).2 = X := by
  rcases S.rest with ⟨g, hg, k1, k2⟩ | ⟨⟨i, R, M⟩, -⟩
  · have := rowOf_le w.1.col X g
    exact .inl ⟨g, hg.1, by linarith, by linarith⟩
  by_cases h : ∃ f, Fo r α c f ∧ (plc r α c t f).2 ≠ X
  swap
  · push Not at h; exact .inr h
  obtain ⟨f, hf, nf⟩ := h
  left
  have fd : f ≠ d := fun k => nf (by rw [k]; exact p)
  obtain rfl : f = i := by_contra fun k => nf (R f hf fd k).1
  have hb : InHalf r α c b f := (half_or D hf).resolve_right fun k => nf (S.half f k fd).1
  obtain ⟨m1, m2, -⟩ := M hb fd fun k => nf k.1
  have := lt_of_le_of_ne m1 nf
  exact ⟨f, hf, this, m2.trans_lt this⟩

/-- A follower under `X`, place and target, stays so. -/
theorem relapseBand_low_next (S : RelapseInLeftKept r α c b b' e l X d t) (o : 0 ≤ offs b' (plc r α c t l').1) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hg : Fo r α c g)
    (h : (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) : (plc r α c (t + 1) g).2 < X ∧ (tgt r α c (t + 1) g).2 < X := by
  have D := O.duo
  rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨(relapseIn_le_mix b0 b1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h.1 h.2), h.2⟩
  · rw [e1]
    refine ⟨h.1, ?_⟩
    rcases relapseInLeft_look (d := d) O ht n8 A o (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hg hl with k | ⟨m, m0, k, k', -⟩ | ⟨-, k, -⟩
    · rw [k]; exact h.1
    · linarith [relapseIn_int m0 k h.1.le, (abs_le.1 k').2]
    · exact k.trans_lt h.1

/-- `High` and all followers at `X`: no homecoming. -/
theorem relapseBand_high_no_home (D : Duo r α c e b b' l l') (h : SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) : ¬ HomeX (plc r α c t) X := fun hH => by
  obtain ⟨⟨h2, h3⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith

/-- **One look of `l'`, out high while all followers are at `X`**: it stays out high, or `l` stands at exactly `2/5` outside.  (`RelapseUpHigh.look` asks for `RelapseUpWait`; the proof is the same.) -/
theorem relapseBand_high_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (flat : ∀ f, Fo r α c f → (plc r α c t f).2 = X)
    (h : SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) : SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
  have D := O.duo
  have e0 := (D.look hl).1
  have o := h.out
  rw [e0] at h o
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  have low : (plc r α c t l').2 < X → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') := fun h => .inr (.inr ⟨⟨h, m2.trans_lt h⟩, o, (lt_min (by norm_num) o).trans_le m1⟩)
  rcases le_or_gt (plc r α c t l').2 X with hi | hi
  · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
    · linarith
    · obtain ⟨W, ⟨f, hf, eW⟩, -, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
      have hW : W = X := eW.symm.trans (flat f (D.inner 0 hf))
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨-, -, k3, -⟩
      · linarith
      · linarith
      · exact .inl (low (by linarith))
      · exact .inl (.inr (.inl ⟨h, by rw [e1, k3]; linarith⟩))
    · exact .inl (low h)
  · rcases break_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS (fun f hf => flat f (D.inner 0 hf)) hi with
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

/-- The epochs of `relapseBand_rise_ends`. -/
def relapseBandEpochs (J N : ℕ) : ℕ := jammedOldBlind J N + (1 + (J + (N + 2 + 1) + 1))

/-- **`d`, of the half of `l'`, is at `X` with its target above `X`, and `l'` goes straight up its base column to more than `3/4` above `X`, as high as it likes: over in time.** -/
theorem relapseBand_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseInLeftKept r α c b b' e l X d s) (hd : InHalf r α c b' d) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (far : X + 3 / 4 < (tgt r α c s l').2) (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (hE : r.EpochsBetween (relapseBandEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨v, v1, v2, E, hH, -⟩ := relapseBand_tall (O.mono hT) n8 hB hN hJ A hu S home' aim far E₁
  have vT := v2.trans hT
  -- `d` stays at `X`
  have stay : ∀ t, s ≤ t → t ≤ v → (plc r α c t d).2 = X ∧ X < (tgt r α c t d).2 := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨p, up⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, -, -⟩
      · have e3 : (plc r α c (t + 1) d).2 = X + γ * ((tgt r α c t d).2 - X) := by rw [e1, ← i1]; rfl
        have i2' : X < (tgt r α c (t + 1) d).2 := by rw [e2]; exact i2
        refine ⟨le_antisymm (not_lt.1 fun k => E.not_above O vT n8 A hd (by omega) h2 ⟨k, i2'⟩) ?_, i2'⟩
        rw [e3]; linarith [mul_nonneg b0 (sub_nonneg.2 i2.le)]
      · rw [e0, i1] at i2; exact (lt_irrefl _ i2).elim
  have run : ∀ t, s ≤ t → t ≤ v → (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) ∧ (((plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') ∨
      (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ((∀ f, Fo r α c f → (plc r α c t f).2 = X) ∧ SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l'))) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨out, .inl ⟨home', rfl⟩⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨c1, c2⟩ := E.calm t h1 (by omega)
      obtain ⟨K, o⟩ := E.kept t h1 (by omega)
      obtain ⟨lo, h⟩ := ih (by omega)
      refine ⟨relapseUp_out_next D c1 lo, ?_⟩
      have next := relapseBand_low_or (E.kept (t + 1) (by omega) h2).1 D (stay (t + 1) (by omega) h2).1
      rcases h with h | ⟨g, hg, h⟩ | ⟨F, h⟩
      · by_cases hl : r.Looks t l'
        swap
        · exact .inl (relapseBand_way D aim h hl)
        have e0 := (D.look hl).1.symm.trans h.2
        have fr : X + 3 / 4 < (plc r α c t l').2 := by rw [e0]; exact far
        obtain ⟨k1, k2⟩ := relapseBand_level K O (by omega) n8 hl h.1 fr (c2 hl)
        refine .inr (next.imp id fun F => ⟨F, .inl ?_⟩)
        rw [(D.look hl).2.1]
        exact ⟨k2, fr, o.1, k1⟩
      · exact .inr (.inl ⟨g, hg, relapseBand_low_next K o.1 O (by omega) n8 A c1 hg h⟩)
      · refine .inr (next.imp id fun F' => ⟨F', ?_⟩)
        rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact h.mix D.b0' b0 b1
        rw [e1]
        refine (relapseBand_high_look O (by omega) hl c1 (c2 hl) F h).resolve_right fun k => ?_
        have q : 0 < offs b (plc r α c t l).1 := by rw [k]; norm_num
        have q' := lo q
        have m : 0 < min (2 / 5) (offs b (plc r α c t l).1) := lt_min (by norm_num) q
        have m' : 0 < min (2 / 5) (offs b (tgt r α c t l).1) := lt_min (by norm_num) q'
        obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
        exact gone_ends O.symm hB.symm hN hJ (H := X) ⟨q, by linarith [K.lead.1]⟩ ⟨q', .inl (by linarith [K.lead.2])⟩ hf.1 (K.half f hf fd) (epochs_earlier (by omega) E₂)
  rcases (run v v1 le_rfl).2 with h | ⟨g, hg, h, -⟩ | ⟨-, h⟩
  · exact relapseBand_base_no_home (E.kept v v1 le_rfl).1 D n8 h.1 ⟨X, hH⟩
  · exact h.ne (hH.1 g (D.inner v hg))
  · exact relapseBand_high_no_home D h hH

/-! ## 6. From a `Jammed` state -/

/-- **`Jammed`, `d` of the half of `l'` at `X` with its target above `X`, and the target of `l'` straight above `X`, not from `δ / α` to `3/4`: over in time.** -/
theorem relapseBand_jammed_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseInLeftKept r α c b b' e l X d s) (hd : InHalf r α c b' d) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2) (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2)
    (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseUpBackEpochs J N 0 + relapseBandEpochs J N) s T) : False := by
  have R := h.jarred.ajar.rejoin
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE (Nat.le_add_left _ _)
  rcases lt_or_ge (X + 3 / 4) (tgt r α c s l').2 with k | k
  · exact relapseBand_rise_ends O n8 hB hN hJ R.apart R.hues S hd p up (by rw [R.ends.2]) aim k (relapseUp_jammed_out O.duo h) E₂
  · exact relapseUp_jammed_ends O n8 hB hN hJ h (relapseUp_wait O.duo h S hd.1 aim (fun h => absurd p h.ne) fun _ => ⟨hd, by linarith⟩) aim gt far E₁

/-- **The only follower off `X` is `d`, of the half of `l'`, going up from `X`; the target of `l'` is straight above `X`, not from `δ / α` to `3/4`: over in time.**  Also for a target of `l'` more than `1` above `X`. -/
theorem relapseBand_only_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b' d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α)
    (hE : r.EpochsBetween (relapseUpBackEpochs J N 0 + relapseBandEpochs J N) s T) : False := by
  have tl : tgt r α c s l = (b, X) := h.rest.resolve_right fun k => by
    rw [k] at gt; exact lt_irrefl _ gt
  exact relapseBand_jammed_rise_ends O n8 hB hN hJ h ⟨fun f hf fd => rest f hf.1 fd, .inl hd, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, .inr ⟨hd, p, up.le⟩⟩,
    by rw [h.jarred.ajar.rejoin.ends.1, tl]; exact ⟨le_rfl, le_rfl⟩⟩ hd p up aim gt far hE

/-- **`Jammed` with `RelapseInLeftKept`, for any `d`: over in time, or a first event.**  If the target of `l'` is more than `3/4` above `X` on its base column, it is a homecoming on `X`. -/
theorem relapseBand_jammed_event (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseInLeftKept r α c b b' e l X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d s v ∧ ((tgt r α c s l').1 = b' → X + 3 / 4 < (tgt r α c s l').2 → HomeX (plc r α c v) X) := by
  have R := h.jarred.ajar.rejoin
  by_cases k : (tgt r α c s l').1 = b' ∧ X + 3 / 4 < (tgt r α c s l').2
  · obtain ⟨v, v1, v2, E, hH, -⟩ := relapseBand_tall O n8 hB hN hJ R.apart R.hues S (by rw [R.ends.2]) k.1 k.2 hE
    exact ⟨v, v1, v2, E, fun _ _ => hH⟩
  · obtain ⟨v, v1, v2, E⟩ := relapseBand_event O n8 hB hN hJ R.apart R.hues S R.free.2 hE
    exact ⟨v, v1, v2, E, fun a1 a2 => absurd ⟨a1, a2⟩ k⟩

/-! ## 7. What is left -/

/-- **What is left of `RelapseUpRest`**, a condition on one state: it is `RelapseUpRest`; and if a leader has its target straight above `X`, and a follower `d` of its half with `RelapseInLeftKept` is at `X` with its target above `X`,
then the target of this leader is from `δ / α` to `3/4` above `X`. -/
structure RelapseBandRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : RelapseUpRest r α c b b' e l l' X t
  rise : ∀ d, RelapseInLeftKept r α c b b' e l X d t → InHalf r α c b' d → (plc r α c t d).2 = X → X < (tgt r α c t d).2 → (tgt r α c t l').1 = b' → X < (tgt r α c t l').2 → X + δ / α ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 3 / 4
  rise' : ∀ d, RelapseInLeftKept r α c b' b e l' X d t → InHalf r α c b d → (plc r α c t d).2 = X → X < (tgt r α c t d).2 → (tgt r α c t l).1 = b → X < (tgt r α c t l).2 → X + δ / α ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ X + 3 / 4

theorem RelapseBandRest.symm (h : RelapseBandRest r α c b b' e l l' X t) : RelapseBandRest r α c b' b e l' l X t := ⟨h.left.symm, h.rise', h.rise⟩

/-- The epochs of `relapseBand_rest`. -/
def relapseBandAllEpochs (J N : ℕ) : ℕ := relapseUpBackEpochs J N 0 + relapseBandEpochs J N

/-- **A `RelapseUpRest` state: over in time, or `RelapseBandRest`.** -/
theorem relapseBand_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseUpRest r α c b b' e l l' X s) (hE : r.EpochsBetween (relapseBandAllEpochs J N) s T) : RelapseBandRest r α c b b' e l l' X s := by
  have j := h.left.left.left.left.left.jammed
  exact ⟨h, fun d S hd p up aim gt => ⟨not_lt.1 fun k => relapseBand_jammed_rise_ends O n8 hB hN hJ j S hd p up aim gt (.inr k) hE, not_lt.1 fun k => relapseBand_jammed_rise_ends O n8 hB hN hJ j S hd p up aim gt (.inl k) hE⟩,
    fun d S hd p up aim gt => ⟨not_lt.1 fun k => relapseBand_jammed_rise_ends O.symm n8 hB.symm hN hJ j.symm S hd p up aim gt (.inr k) hE, not_lt.1 fun k => relapseBand_jammed_rise_ends O.symm n8 hB.symm hN hJ j.symm S hd p up aim gt (.inl k) hE⟩⟩

/-- **`HomeRelapseUp`, and**: the `RelapseUpRest` state that comes from every state up to `T₁` with the leaders `Apart` and neither inside is a `RelapseBandRest`; and if `RelapseInLeftKept` holds in it for a leader and some `d`, a `RelapseBandEvent` comes after it. -/
structure HomeRelapseBand (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeRelapseUp r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseBandRest r α c b b' e l l' X v ∧
    (∀ d, RelapseInLeftKept r α c b b' e l X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d v u) ∧ (∀ d, RelapseInLeftKept r α c b' b e l' X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b' b e l' l X d v u)

/-- The epochs of `apart_relapseBand`. -/
def relapseBandRestEpochs (J N S m q : ℕ) : ℕ := relapseUpRestEpochs J N S m q + (relapseBandAllEpochs J N + jammedOldBlind J N)

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseBandRest` state, with a `RelapseBandEvent` after it if `RelapseInLeftKept` holds in it for a leader. -/
theorem apart_relapseBand (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseBandRestEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseBandRest r α c b b' e l l' X v ∧
    (∀ d, RelapseInLeftKept r α c b b' e l X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d v u) ∧ (∀ d, RelapseInLeftKept r α c b' b e l' X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b' b e l' l X d v u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, -, -⟩ := apart_relapseUp (O.mono hT) n8 hB hN hJ A F E₁
  have E := epochs_earlier h2 E₂
  have L := relapseBand_rest O n8 hB hN hJ h (epochs_fewer E (Nat.le_add_right _ _))
  have E := epochs_fewer E (Nat.le_add_left _ _)
  have j := h.left.left.left.left.left.jammed
  have G := j.jarred.ajar.rejoin.free
  exact ⟨X, v, h1, h2.trans hT, L, fun d S => relapseBand_event O n8 hB hN hJ A j.jarred.ajar.rejoin.hues S G.2 E, fun d S => relapseBand_event O.symm n8 hB.symm hN hJ (apart_symm A) j.jarred.ajar.rejoin.hues S G.1 E⟩

/-- The epochs of `over_or_homeRelapseBand` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseBandEpochs (n J N S m k q : ℕ) : ℕ := homeRelapseUpEpochs n J N S m k q + relapseBandRestEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapseBand` for one of the leaders. -/
theorem over_or_homeRelapseBand (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseBandEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapseBand r α c b b' e l l' t T₁ T ∨ HomeRelapseBand r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseBandEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeRelapseUp D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapseBand O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapseBand O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapseBand

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
