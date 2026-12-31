module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapseBand

/-!
# Even teams, `n ≥ 10`, case B with both leaders home: the other leader's follower goes up from the home line

Hub task 8141, after 8126 (`SevenLastHomeOutRelapseBand.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task is proved in full (one follower `d` off `X`, at `X` with its target above `X`, of the half of `l`, `n ≥ 10`), and there is a smaller residual.
Item (1), what follows a `RelapseBandEvent`, item (2), a full relapse as a run, and item (4), both leaders at rest for `n = 8`, are not touched.

The words of `SevenLastHomeOutRelapseBand.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Apart`, `Hues`, `Free`, `Jammed`, `High`, `RelapseInLeftKept`, `RelapseInLeftHue`, `RelapseBandHue`, `RelapseBandRest`, `RelapseBandEvent`.
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.  The *row* of a follower under `X` is `rowOf X f`.  The *least step* is `δ / α`.

## Results

1. **`relapseEvent_only_rise_ends`**, item (3): `n ≥ 10`, a `Jammed` state, `d` of the half of `l` at `X` with its target above `X`, all other followers at rest on `X`, and the target of `l'` straight above `X`, by more than `3/4` or by less than the least step: over in time.  For every colouring that `Jammed` allows, also if `RelapseInLeftHue d` fails, so that `RelapseInLeftKept` does not hold.
   `relapseEvent_any_rise_ends` joins it with `relapseBand_only_rise_ends`: `d` of either half.
2. **`relapseEvent_jammed_rise_ends`**: the same if only `RelapseEventKept X d` holds (`RelapseInLeftKept`, or `RelapseEventRise`; `d` of the half of `l`, `n ≥ 10`), and `d` goes up from `X`, or some follower is under `X`, place and target, wherever `d` is and goes (`RelapseEventWay`).
3. **The residual** `RelapseEventRest`, a condition on one state (`relapseEvent_rest`): `RelapseBandRest`, and in the case of 2 the target of the leader is from `δ / α` to `3/4` above `X`, for either leader.  `RelapseBandRest` is a field, so the new residual is contained in it; what it takes out are the states of 2, for either leader, and these are over in time.
   It is not shown that such states occur.  `RelapseEventRest.only`: with one follower off `X`, at `X` and going up, of either half, `n ≥ 10`, only the band from `δ / α` to `3/4` is left.
4. **`over_or_homeRelapseEvent`** puts 3 into the reduction for case B with both leaders home.

## Why

* **Above `X`, `d` is not called** (`relapseEvent_up_next`).  If `l` calls a follower of its half, the others of this half are at one level `Ξ ≤ X + 1/3` or on their rows under it, and the called one is not above `Ξ` (`relapseEvent_look`).  If another follower of this half is at `X`, then `Ξ = X`.
* **Else some follower is under `X`**, place and target (`RelapseEventKept.low_or`), and it stays so (`low_next`): there is no homecoming any more, whatever `d` does.
* **The colours** (`RelapseEventRise.no_final`).  `RelapseInLeftHue d` fails if `d` and one more follower have a colour that no other follower has.  Then some follower at rest on `X`, of the half of `l'`, has another colour than `d` (`relapseBand_hue`).
  In a final view all followers are within `1/4` of their rows; `d` is not under `X`, and its colour twin is not above it, so their row is within `1/4` of `X`, and so is the row of the follower at `X`: they have one colour, a contradiction.  This lasts until a called follower is exactly on its row; from then on `RelapseInLeftKept` holds, for any `d`.
* **The first look of `l'`** at its old target is no good view, for that needs `(b', X)` exactly.  Either `l'` goes out level, and there is no homecoming: by a follower under `X`, or by `d` above `X`, or because all followers are at `X` and `l'` stays out high (`RelapseEventOut`).
  Or it was at most `3/4` above `X`, so less than a least step above it, and it goes down its base column to a target under `X` (`RelapseEventSunk`).  In both cases `l'` is blind for ever, beside a follower at rest, and the start is over (`SevenLastHomeAlone.blind_over`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`, *Ten* is `n10 : 10 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a follower) with the bounds `hN`, `hJ` for `N`, `J`.
*Apart* and *Hues* are `A : Apart` and `hu : Hues`.  *Kept* is `S : RelapseEventKept` and *Rise* is `S : RelapseEventRise`, at the time named; both contain that `d` is of the half of `l` and `10 ≤ n`.  *Way* is `W : RelapseEventWay`.  *Off* is `o` (the place of `l'` is not inside); *No home* is `hH` (no homecoming); *Now* is `ht : t ≤ T`; *Leads* is `hp` (`p` is the leader of base `β`).
*Rest* is `rest` (all other followers rest on `X`), *Up* is `p`, `up` (`d` is at `X`, its target above `X`).  *Aim* is `aim`, `gt` (the target of `l'` is on its base column, above `X`), *Far* is `far` (by more than `3/4`, or by less than `δ / α`).  *Column* is `home'` (`l'` is on its base column).  *Out* is `out` (if `l` is outside, so is its target).  `hE` are the epochs from the time named to `T`, their number is given.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapseEvent`** | Duo, Eight, `hF` (a frame at the start), Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` to `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapseEvent` for one of the two leaders; `allEpochs`, then `homeRelapseEventEpochs` |
| **`apart_relapseEvent`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseEventRest` state from `s` to `T`, and a `RelapseBandEvent` of a leader after it if `RelapseInLeftKept` holds there for it and some `d`; `relapseEventRestEpochs` |
| **`relapseEvent_rest`** | Open, Eight, Low, `h : RelapseBandRest` at `s`, `hE` from `s` | PROVED: `RelapseEventRest` at `s`; `relapseEventEpochs` |
| **`relapseEvent_only_rise_ends`** | Open, Ten, Low, `h : Jammed` at `s`, `hd` (`d` is of the half of `l`), Rest, Up, Aim, Far, `hE` from `s` | PROVED: contradiction; `relapseEventEpochs` |
| **`relapseEvent_any_rise_ends`** | the same with `hd` (`d` is a follower) | PROVED: contradiction; `relapseBandAllEpochs + relapseEventEpochs` |
| **`relapseEvent_jammed_rise_ends`** | Open, Eight, Low, `h : Jammed` at `s`, Kept, Way, Aim, Far, `hE` from `s` | PROVED: contradiction; `relapseEventEpochs` |
| **`RelapseEventRest.only`** | `h : RelapseEventRest` at `s`, Duo, Ten, `hd` (`d` is a follower), Rest, Up, Aim | PROVED: the target of `l'` is from `δ / α` to `3/4` above `X` |
| `relapseEvent_only` | Duo, Ten, `h : Jammed` at `s`, `hd` (`d` is of the half of `l`), Rest, Up, `gt` | PROVED: Kept at `s` |
| `relapseEvent_rise_ends` | Open, Eight, Low, Apart, Hues, Kept, Way, Column, Aim, Far, Out at `s`, `hE` from `s` | PROVED: contradiction; `relapseEventEpochs` |
| `relapseEvent_first_look` | Open, Eight, Apart, Hues, Kept, Way, Column, `aim`, Out at `s`, `E` (an epoch from `s` to `u`), `hT : u ≤ T` | PROVED: in this epoch `l'` looks at its old target, with Kept, Way, Out |
| `relapseEvent_out_ends`, `relapseEvent_sunk_ends` | Open, Eight, Low, Apart, Hues, `S : RelapseEventOut` or `RelapseEventSunk` at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind + (1 + jammedOldBlind)`, `jammedOldBlind` |
| `RelapseEventOut.next` | `S : RelapseEventOut` at `t`, Open, Eight, Low, Apart, Hues, `hE` from `t` (`1 + jammedOldBlind`) | PROVED: the same at `t + 1` |
| `RelapseEventOut.no_home`, `RelapseEventSunk.no_home` | `S` (the state at `t`), Duo, Eight | PROVED: no homecoming |
| `RelapseEventOut.blind`, `RelapseEventSunk.blind` | `S` (the state at `t`), Duo, `hl` (`l'` looks at `t`); the second also Eight, Apart, Hues | PROVED: no good view of `l'` |
| `RelapseEventSunk.next` | `S : RelapseEventSunk` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1` |
| `RelapseEventKept.next` | Kept at `t`, Open, Now, Eight, Apart, Hues, Off, No home | PROVED: Kept at `t + 1` |
| `RelapseEventRise.next` | Rise at `t`, Open, Now, Eight, Apart, Off, No home | PROVED: Rise or `RelapseInLeftKept` at `t + 1` |
| `RelapseEventKept.way_next` | Kept, Way at `t`, Open, Now, Eight, Apart, Off, No home | PROVED: Way at `t + 1` |
| `RelapseEventKept.low_next` | Kept at `t`, Off, Open, Now, Eight, Apart, No home, `hg` (`g` is a follower), `h` (under `X`, place and target) | PROVED: `g` is so at `t + 1` |
| `RelapseEventKept.low_or` | Kept at `t`, Duo | PROVED: a follower is under `X`, place and target, or all but `d` are at `X` |
| `RelapseEventKept.base_no_home` | Kept at `t`, Duo, Eight, Column | PROVED: no homecoming |
| `RelapseEventKept.level`, `RelapseEventRise.level` | Kept or Rise at `t`, Duo, Eight, Apart, Off, Leads, `hS` (a good view of `p`); the first also Hues | PROVED: `l'` is exactly at `(b', X)`; the second also: it is a service of level `X` |
| `RelapseEventRise.no_final` | Rise at `t`, Duo, Apart, Leads, `hF` (`p` sees a final phase) | PROVED: contradiction |
| `RelapseEventRise.le` | Rise at `t`, Duo, `hf`, `fd` (`f` is another follower than `d`) | PROVED: `f` is not above `X`, place and target |
| `RelapseEventKept.half`, `RelapseEventKept.lead` | Kept at `t` | PROVED: the half of `l'` rests on `X` but maybe for `d`; `l` is not above `X` |
| `relapseEvent_up_next` | Open, Now, Eight, Apart, `hd` (`d` is of the half of `l`), `half` (the half of `l'` rests on `X` but maybe for `d`), `lead` (`l` is not above `X`), Off, No home, `hf`, `fd`, `pf` (another follower `f` of the half of `l` is at `X`), `up` (`d` is not under `X`, its target above) | PROVED: `d` is so at `t + 1`, and above `X` if it was |
| `relapseEvent_look` | Open, Now, Eight, Apart, Off, `half`, `lo` (as `half`, `lead`, for places), No home, `hi`, `hl` (the follower `i` looks) | PROVED: the three cases of `relapseInLeft_look`, and a called follower is not above the level |
| `RelapseEventRest.symm` | `h : RelapseEventRest` | PROVED: the same with the leaders exchanged |
| `RelapseEventDown`, `RelapseEventTwo`, `RelapseEventRise`, `RelapseEventKept`, `RelapseEventWay`, `RelapseEventSunk`, `RelapseEventOut`, `RelapseEventRest`, `HomeRelapseEvent`, and the numbers `relapseEventEpochs`, `relapseEventRestEpochs`, `homeRelapseEventEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.
`relapseEvent_look` repeats the proof of `relapseInLeft_look`, whose statement does not give the height of the called follower; `RelapseEventRise.level`, `RelapseEventRise.next`, `RelapseEventKept.low_or`, `RelapseEventKept.low_next`, `RelapseEventKept.base_no_home` and `RelapseEventSunk` follow the lemmas of the same names for `RelapseInLeftKept` and `RelapseInLeftSunk`, and `relapseBand_low_or`, `relapseBand_low_next` and `relapseBand_base_no_home`.

**Not covered here.**

* **What follows a `RelapseBandEvent`**, items (1) and (2): nothing new.  Neither over in time, nor a number that falls, nor an admitted run, neither after the good view nor after the homecoming; no full relapse is written down as a run, for no `n`.  So open are:
  * the target of `l'` from `δ / α` to `3/4` above `X`, for every `d` with `RelapseInLeftKept` or `RelapseEventKept`: for `RelapseInLeftKept` only the event is proved, and for `RelapseEventRise` not even that;
  * `d` under `X` with a target at `X` or above: only the event, and that it is a homecoming if the target of `l'` is more than `3/4` above `X`.  Closed is only: `d` of the half of `l`, `RelapseEventKept`, another follower under `X`, place and target, and the target of `l'` not in the band.
* **One follower `d` off `X` without `RelapseInLeftKept`**: `d` of the half of `l` for `n = 8`, unless `JammedOldKept` holds, also if `d` goes up from `X`;
  and `RelapseInLeftHue d` fails, `d` does not go up from `X` and is not of the half of `l'` at `X` with no target under `X`, and no follower of the half of `l` is on or under its row, place and target.
* **Two or more followers off `X`**: covered only as far as `RelapseInLeftKept`, `RelapseEventRise` (so at most one of the half of `l'`) or `JammedOldKept` goes.
* **Both leaders at rest**, item (4), for `n = 8` and in general: all of it but `RelapseInLift` for `n ≥ 10`; with `RelapseInLeftKept` only the event is proved, and it can be the next look of `l'` at `(b', X)`.
* **The target of `l'` `Below` its home line**: nothing new.  Open as in `SevenLastHomeOutRelapseInLeft.lean`: two or more followers of the half of `l'` off `X`;
  or `n = 8` and a follower of the half of `l` off `X` goes up, or down without being the nearest, with none of this half on or under its row, place and target;
  or no follower of the half of `l` is so, and `RelapseInLeftHue d` fails, and `d` does not go up from `X`; or none is so, and two or more followers off `X` do not fit `RelapseInLeftTwo`.
* **Whether the states that `RelapseLeft`, `RelapseInLeft`, `RelapseInLeftRest`, `RelapseUpRest`, `RelapseBandRest` and `RelapseEventRest` take out occur**: not settled; nor whether `RelapseEventRest`, `RelapseBandEvent`, `RelapseUpBack`, `RelapseIn` or `HomeRelapseEvent` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapseEvent` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* `HomeRelapseEvent`, like `HomeRelapseBand`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseEventRest` is a condition on one state.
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

namespace SevenLastHomeOutRelapseEvent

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
open SevenLastHomeOutRelapseBand
open SevenLastHomeOutBack (gone_ends)
open SevenLastHomeOutHalfway (out_mix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g p : Fin w.1.n}
  {s t u T T₁ N J : ℕ} {B X Y Z β : ℝ} {a : Fin w.1.m}

/-! ## 1. One look of a follower -/

/-- **One look of a follower**, as in `relapseInLeft_look`, with one more fact in the last case: a follower that `l` calls is not above the level `Ξ` of the call.  (The proof is the same.) -/
theorem relapseEvent_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1) (half : ∀ f, InHalf r α c b' f → f ≠ d → (plc r α c t f).2 = X)
    (lo : (plc r α c t l).2 ≤ X) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
      (∃ m : ℤ, m ≠ 0 ∧ |(plc r α c t i).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - (X + m)| ≤ 1 / 4 ∧ ∃ W, ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 = rowOf w.1.col W f) ∨
      (InHalf r α c b i ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ ∃ Ξ, (plc r α c t i).2 ≤ Ξ ∧ Ξ ≤ X + 1 / 3 ∧ (∀ g, InHalf r α c b g → g ≠ i → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) ∧
        ∀ g, InHalf r α c b g → |colOf e g - b| < |colOf e i - b| → (plc r α c t g).2 = rowOf w.1.col Ξ g) := by
  have D := O.duo
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · left; rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · left; rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
  have tm := SevenLastMono.team_in D z z'
  by_cases mv : tgt r α c (t + 1) i = plc r α c t i
  · left; rw [mv]
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, rest, h1, h2, h3⟩
  · exact absurd h mv
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · exact absurd h mv
    by_cases ha : a = w.1.col l
    · subst ha
      right; left
      obtain ⟨j, hj, ji, jd⟩ := third_in D.symm n8 i d
      have e1 := view_exact D A V hj.1 ji
      rw [half j hj jd] at e1
      have ow := V.own.1
      have key : row W (rk (palette w.1.col) (w.1.col l)) = X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) := by
        rw [e1]; unfold rowOf row; push_cast; ring
      rw [key] at ow ez
      refine ⟨_, fun h => A.2 j hj.1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by omega)), ow, ?_, W, fun f hf fi => view_exact D A V hf fi⟩
      rw [ez]
      generalize X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) = y at ow
      obtain ⟨a1, a2⟩ := abs_le.1 ow
      obtain ⟨a3, a4⟩ := abs_le.1 hs
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg g0 (sub_nonneg.2 a4), mul_nonneg g0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a2)]
    · left
      have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t i).2 - row W (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      rw [ez, k1]; linear_combination -γ * k2
  · right; right
    obtain ⟨s1, -, s3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
    rw [← hs] at s1 s3
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    swap
    · linarith
    have hc := D.cells t
    have fol : ∀ {j}, Fo r α c j → Fol e j := fun hj => (SevenRowGroups.fol_iff D.n5 hc).2 (D.inner t hj)
    have at' : ∀ {j}, Fo r α c j → (plc r α c t j).1 = colOf e j := fun hj => SevenRowGroups.at_col D.n5 hc (fol hj)
    have mem : ∀ {j}, InHalf r α c β j → SevenPoor.In e β j := fun hj => ⟨fol hj.1, by rw [← at' hj.1]; exact own_at D hj⟩
    have hib : InHalf r α c β i := ⟨hi, by rwa [D.column t hi] at own⟩
    have C : SevenPoor.Called e w.1.col (plc r α c t) β i Ξ κ := ⟨hp.1, mem hib, k1, k2, ⟨p, hp, by rw [← at' hi]; exact hs⟩, fun g gi hg => by
      have hg' := (SevenRowGroups.fol_iff D.n5 hc).1 hg.1
      exact rest g hg'.foll (by rw [SevenRowGroups.at_col D.n5 hc hg.1]; exact hg.2) gi⟩
    exact ⟨hib, h3, Ξ, h1, by linarith, fun g hg gi => rest g (D.inner t hg.1).foll (own_at D hg) gi, fun g hg lt => SevenLooseHalves.rows_of_call tm (by omega) D.even hc C hT mv (mem hg) lt⟩

/-! ## 2. The state -/

/-- The follower `f` does not go up, or its place and its target are within `1/4` of `X + m` for one integer `m ≤ -1`. -/
def RelapseEventDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨ ∃ m : ℤ, (m : ℝ) ≤ -1 ∧ |(plc r α c t f).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - (X + m)| ≤ 1 / 4

/-- All followers but `d` and `i` rest on `X`; and `i`, if it is another one than `d`, of the half of `l`, and does not rest on `X`, is not above `X`, is `RelapseEventDown`, and is the nearest one of its half but maybe for `d`. -/
def RelapseEventTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (X : ℝ) (d i : Fin w.1.n) (t : ℕ) : Prop :=
  (∀ f, Fo r α c f → f ≠ d → f ≠ i → At r α c X t f) ∧ (InHalf r α c b i → i ≠ d → ¬ At r α c X t i → (plc r α c t i).2 ≤ X ∧ RelapseEventDown r α c X t i ∧
    ∀ f, InHalf r α c b f → f ≠ i → f ≠ d → |colOf e i - b| < |colOf e f - b|)

/-- **`d`, of the half of `l`, goes up from `X`**, `n ≥ 10`: it is not under `X`, and its target is above `X`; the half of `l'` rests on `X`, and some follower of it has another colour than `d`; `RelapseEventTwo` holds for some `i`; and `l` is not above `X`, place and target. -/
structure RelapseEventRise (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : InHalf r α c b d
  big : 10 ≤ w.1.n
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  up : X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  rest : ∃ i, RelapseEventTwo r α c b e X d i t
  hue : RelapseBandHue r α c b' d
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X

/-- **What lasts beside `d` of the half of `l`**, `n ≥ 10`: `RelapseInLeftKept` or `RelapseEventRise`. -/
structure RelapseEventKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : InHalf r α c b d
  big : 10 ≤ w.1.n
  rest : RelapseInLeftKept r α c b b' e l X d t ∨ RelapseEventRise r α c b b' e l X d t

theorem RelapseEventKept.half (S : RelapseEventKept r α c b b' e l X d t) : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f := S.rest.elim (fun k => k.half) fun k => k.half

theorem RelapseEventKept.lead (S : RelapseEventKept r α c b b' e l X d t) : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X := S.rest.elim (fun k => k.lead) fun k => k.lead

/-- All followers but `d` are not above `X`. -/
theorem RelapseEventRise.le (S : RelapseEventRise r α c b b' e l X d t) (D : Duo r α c e b b' l l') (hf : Fo r α c f) (fd : f ≠ d) : (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X := by
  by_cases k : At r α c X t f
  · exact ⟨k.1.le, k.2.le⟩
  obtain ⟨i, R, M⟩ := S.rest
  by_cases fi : f = i
  · subst fi
    have hb : InHalf r α c b f := (half_or D hf).resolve_right fun h => k (S.half f h fd)
    obtain ⟨m1, m2, -⟩ := M hb fd k
    refine ⟨m1, ?_⟩
    rcases m2 with h | ⟨m, h1, -, h2⟩
    · exact h.trans m1
    · linarith [(abs_le.1 h2).2]
  · exact absurd (R f hf fd fi) k

/-! ## 3. Good views -/

/-- No reading of a final phase: `d`, not under `X`, and its colour twin, not above `X`, are near one row, so this row is near `X`, where a follower of another colour is. -/
theorem RelapseEventRise.no_final (S : RelapseEventRise r α c b b' e l X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  obtain ⟨f, hf, fd, nc⟩ := S.hue
  obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll.1
  have h1 := abs_le.1 (near_final D hp hF S.foll.1)
  have h2 := abs_le.1 (near_final D hp hF hg)
  have h3 := abs_le.1 (near_final D hp hF hf.1)
  have h4 : rowOf w.1.col Z g = rowOf w.1.col Z d := by unfold rowOf; rw [cg]
  rw [(S.half f hf fd).1] at h3
  rw [h4] at h2
  have h5 := (S.le D hg gd).1
  have h6 := S.up.1
  refine nc (col_of_row (X := Z) ?_)
  rw [relapseIn_row] at h1 h2 h3 ⊢
  rw [relapseIn_row]
  generalize (rk (palette w.1.col) (w.1.col d) : ℤ) = q at h1 h2 ⊢
  generalize (rk (palette w.1.col) (w.1.col f) : ℤ) = q' at h3 ⊢
  have k1 : ((q - q' : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have k2 : (-1 : ℝ) < ((q - q' : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have k3 : q - q' < 1 := by exact_mod_cast k1
  have k4 : -1 < q - q' := by exact_mod_cast k2
  rw [show q' = q by omega]

/-- **A good view of a leader, `l'` not inside**: a service of level `X`, and `l'` is exactly at `(b', X)`.  (As `RelapseInLeftKept.level`.) -/
theorem RelapseEventRise.level (S : RelapseEventRise r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l' = (b', X) ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  swap
  · exact (S.no_final D A hp hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (S.half f hf fd).1
  have lY : Y - 1 / 3 ≤ (plc r α c t l).2 := by
    obtain ⟨g, hg, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
    have hg0 : Fo r α c g := D.inner 0 (inner_of tm hg)
    have h := sig_facts (H := Y) D (f := g) ⟨hg0, by rwa [D.column t hg0] at ho⟩
    rw [sig_eq D hg0] at ex
    rw [ex]
    show _ ≤ Y + s * (_ - Y)
    nlinarith [h.2.1, h.2.2.1]
  have XY : X = Y := by
    rcases relapseUp_spot D tm home' hp hI hf with h | h
    · exact pf.symm.trans h
    · have := rowOf_le w.1.col Y f
      linarith [S.lead.1]
  subst XY
  exact ⟨Prod.ext home' top, a, ha, hI⟩

theorem RelapseEventKept.level (S : RelapseEventKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : plc r α c t l' = (b', X) := S.rest.elim (fun k => (k.level D n8 A hu o hp hS).1) fun k => (k.level D n8 A o hp hS).1

/-! ## 4. One event -/

/-- **While another follower of its half is at `X`, `d` is not called from above `X`**: not under `X` with its target above `X`, it stays so; and once it is above `X`, it stays above. -/
theorem relapseEvent_up_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hd : InHalf r α c b d) (half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f) (lead : (plc r α c t l).2 ≤ X)
    (o : 0 ≤ offs b' (plc r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hf : InHalf r α c b f) (fd : f ≠ d) (pf : (plc r α c t f).2 = X) (up : X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2) :
    (X ≤ (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) ∧ (X < (plc r α c t d).2 → X < (plc r α c (t + 1) d).2) := by
  have D := O.duo
  obtain ⟨u1, u2⟩ := up
  rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
    rw [e2, e3]
    exact ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 u2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)], u2⟩, fun h => SevenLastHomeOutReunion.pos_mix b0 b1 h u2⟩
  · rw [e1]
    have u3 : X < (plc r α c t d).2 := by rw [e0] at u2; exact u2
    refine ⟨⟨u1, ?_⟩, id⟩
    rcases relapseEvent_look (d := d) O ht n8 A o (fun f hf fd => (half f hf fd).1) lead hH hd.1 hl with h | ⟨m, m0, h, h', -⟩ | ⟨-, -, Ξ, h1, h2, rows, -⟩
    · rw [h]; exact u3
    · have h1 := (abs_le.1 h).2
      have h2 : (-1 : ℝ) < m := by linarith
      have h3 : -1 < m := by exact_mod_cast h2
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith [(abs_le.1 h').1]
    · exfalso
      rcases rows f hf fd with h | h <;> rw [pf] at h
      · linarith
      · linarith [rowOf_le w.1.col Ξ f]

/-- **One event for `RelapseEventRise`**, `l'` not inside and no homecoming: it lasts, or `RelapseInLeftKept` holds, for a called follower is exactly on its row.  (Along the lines of `RelapseInLeftKept.next`.) -/
theorem RelapseEventRise.next (S : RelapseEventRise r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : RelapseEventRise r α c b b' e l X d (t + 1) ∨ RelapseInLeftKept r α c b b' e l X d (t + 1) := by
  have D := O.duo
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseEvent_look (d := d) O ht n8 A o (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  have half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X (t + 1) f := fun f hf fd => rest_next D (S.half f hf fd) fun hl => by
    rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  have lead : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have tm := SevenLastMono.team_in D z z'
        obtain ⟨-, a, -, hI⟩ := S.level D n8 A o (D.lead t) hS
        obtain ⟨Sv, -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fun ⟨_, _, _, hF⟩ => S.no_final D A (D.lead t) hF
        obtain ⟨f, hf, ho, -, s', -, -, s0, s1, -, ey, -⟩ := Sv.lead b l (D.lead t)
        have hf0 : Fo r α c f := D.inner 0 (inner_of tm hf)
        have h := (sig_facts (H := X) D (f := f) ⟨hf0, by rwa [D.column t hf0] at ho⟩).2.1
        rw [Function.update_self, sig_eq D hf0] at ey
        rw [ey]
        show X + s' * (_ - X) ≤ X
        nlinarith
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans u1
  obtain ⟨i, R, M⟩ := S.rest
  have up : X ≤ (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2 := by
    obtain ⟨f, hf, fd, fi⟩ := third_in D n8 d i
    exact (relapseEvent_up_next O ht n8 A S.foll S.half S.lead.1 o hH hf fd (R f hf.1 fd fi).1 S.up).1
  have join : ∀ i, RelapseEventTwo r α c b e X d i (t + 1) → RelapseEventRise r α c b b' e l X d (t + 1) := fun i K => ⟨S.foll, S.big, half, up, ⟨i, K⟩, S.hue, lead⟩
  by_cases mv : ∃ j, Fo r α c j ∧ j ≠ d ∧ r.Looks t j ∧ (tgt r α c (t + 1) j).2 ≠ (plc r α c t j).2
  swap
  · push Not at mv
    refine .inl (join i ⟨fun f hf fd fi => rest_next D (R f hf fd fi) (mv f hf fd), fun hi id' ni => ?_⟩)
    obtain ⟨m1, m2, m3⟩ := M hi id' fun h => ni (rest_next D h (mv i hi.1 id'))
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      unfold RelapseEventDown
      rw [e3, e2]
      rcases m2 with m2 | ⟨m, k1, k2, k3⟩
      · exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 m2)], .inl (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m2)]), m3⟩
      · obtain ⟨a1, a2⟩ := abs_le.1 k2
        obtain ⟨a3, a4⟩ := abs_le.1 k3
        have h1 : (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) - (X + m) ≤ 1 / 4 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 a4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2)]
        have h2 : -(1 / 4) ≤ (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) - (X + m) := by nlinarith [mul_nonneg b0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
        exact ⟨by linarith, .inr ⟨m, k1, abs_le.2 ⟨h2, h1⟩, k3⟩, m3⟩
    · unfold RelapseEventDown
      rw [e1, mv i hi.1 id' hl]
      exact ⟨m1, .inl le_rfl, m3⟩
  obtain ⟨j, hj, jd, hl, mv⟩ := mv
  have e1 := (D.look hl).2.1
  have keep : ∀ k, k ≠ j → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
    rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd (looks_same h'.1 hl) hk
  have same : ∀ {k y}, k ≠ j → At r α c y t k → At r α c y (t + 1) k := fun hk h => ⟨by rw [e1]; exact h.1, by rw [keep _ hk]; exact h.2⟩
  rcases look hj hl with h | ⟨m, m0, h, h', -⟩ | ⟨hjb, h3, Ξ, -, hΞ, rows, near⟩
  · exact absurd h mv
  · by_cases k : At r α c X t j
    · rw [k.1] at h; exact (relapseInLeft_small m0 h).elim
    by_cases ji : j = i
    · subst ji
      refine .inl (join j ⟨fun f hf fd fj => same fj (R f hf fd fj), fun hb _ _ => ?_⟩)
      obtain ⟨m1, -, m3⟩ := M hb jd k
      unfold RelapseEventDown
      rw [e1]
      exact ⟨m1, .inr ⟨m, relapseIn_int m0 h m1, h, h'⟩, m3⟩
    · exact absurd (R j hj jd ji) k
  have XΞ : X = Ξ := by
    obtain ⟨f, hf, fi, fj, fd⟩ := relapseIn_four D S.big (D.lead 0).1 i j d
    rcases rows f hf fj with h | h <;> rw [(R f hf.1 fd fi).1] at h
    · exact h
    · have := rowOf_le w.1.col Ξ f
      linarith
  subst XΞ
  by_cases dm : InHalf r α c b i ∧ i ≠ d ∧ ¬ At r α c X t i ∧ j ≠ i
  · obtain ⟨hi, id', ni, ji⟩ := dm
    obtain ⟨-, m2, m3⟩ := M hi id' ni
    have h := near i hi (m3 j hjb ji jd)
    refine .inr ⟨half, .inr S.big, .inl ⟨i, hi, ?_⟩, lead⟩
    unfold RelapseInRow
    rw [e1, keep i (Ne.symm ji)]
    rcases m2 with m2 | ⟨m, -, k, -⟩
    · exact ⟨h.le, m2.trans h.le⟩
    · rw [h] at k; exact (relapseIn_row_int k).elim
  have all : ∀ f, Fo r α c f → f ≠ d → f ≠ j → At r α c X t f := fun f hf fd fj => by
    by_cases fi : f = i
    · subst fi
      rcases half_or D hf with h | h
      · by_contra k
        exact dm ⟨h, fd, k, Ne.symm fj⟩
      · exact S.half f h fd
    · exact R f hf fd fi
  refine .inl (join j ⟨fun f hf fd fj => same fj (all f hf fd fj), fun _ _ _ => ⟨?_, .inl (by rw [e1]; exact h3), fun f hf fj fd => ?_⟩⟩)
  · rw [e1]; exact (S.le D hj jd).1
  · refine lt_of_le_of_ne (not_lt.1 fun lt => ?_) fun h => fj (SevenRowGroups.dist_inj D.n5 D.even (D.lead t).1 h).symm
    have h1 := near f hf lt
    rw [(all f hf.1 fd fj).1] at h1
    linarith [rowOf_le w.1.col X f]

/-- **One event for `RelapseEventKept`**: it lasts. -/
theorem RelapseEventKept.next (S : RelapseEventKept r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : RelapseEventKept r α c b b' e l X d (t + 1) := by
  refine ⟨S.foll, S.big, ?_⟩
  rcases S.rest with K | K
  · exact (K.next O ht n8 A hu o hH).imp id fun h => (jammedOld_halves O.duo S.foll h.1).elim
  · exact (K.next O ht n8 A o hH).symm

/-- **Some follower is under `X`, place and target, or all followers but `d` are at `X`.** -/
theorem RelapseEventKept.low_or (S : RelapseEventKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 = X := by
  by_cases h : ∃ f, Fo r α c f ∧ f ≠ d ∧ (plc r α c t f).2 ≠ X
  swap
  · push Not at h; exact .inr h
  obtain ⟨f, hf, fd, nf⟩ := h
  have hb : InHalf r α c b f := (half_or D hf).resolve_right fun k => nf (S.half f k fd).1
  rcases S.rest with K | K
  · rcases K.rest with ⟨g, hg, k1, k2⟩ | ⟨⟨i, R, M⟩, -⟩
    · have := rowOf_le w.1.col X g
      exact .inl ⟨g, hg.1, by linarith, by linarith⟩
    obtain rfl : f = i := by_contra fun k => nf (R f hf fd k).1
    obtain ⟨m1, m2, -⟩ := M hb fd fun k => nf k.1
    have := lt_of_le_of_ne m1 nf
    exact .inl ⟨f, hf, this, m2.trans_lt this⟩
  · obtain ⟨i, R, M⟩ := K.rest
    obtain rfl : f = i := by_contra fun k => nf (R f hf fd k).1
    obtain ⟨m1, m2, -⟩ := M hb fd fun k => nf k.1
    have := lt_of_le_of_ne m1 nf
    refine .inl ⟨f, hf, this, ?_⟩
    rcases m2 with h | ⟨m, h1, -, h2⟩
    · exact h.trans_lt this
    · linarith [(abs_le.1 h2).2]

/-- A follower under `X`, place and target, stays so.  (As `relapseBand_low_next`.) -/
theorem RelapseEventKept.low_next (S : RelapseEventKept r α c b b' e l X d t) (o : 0 ≤ offs b' (plc r α c t l').1) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hg : Fo r α c g)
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

/-- **`d` goes up, or a follower is under `X`**, place and target. -/
def RelapseEventWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ (X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2)

/-- One event: it stays so. -/
theorem RelapseEventKept.way_next (S : RelapseEventKept r α c b b' e l X d t) (W : RelapseEventWay r α c X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : RelapseEventWay r α c X d (t + 1) := by
  have low : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) → RelapseEventWay r α c X d (t + 1) := fun ⟨g, hg, h⟩ => .inl ⟨g, hg, S.low_next o O ht n8 A hH hg h⟩
  rcases W with W | up
  · exact low W
  rcases S.low_or O.duo with W | F
  · exact low W
  obtain ⟨f, hf, fd, -⟩ := third_in O.duo n8 d d
  exact .inr (relapseEvent_up_next O ht n8 A S.foll S.half S.lead.1 o hH hf fd (F f hf.1 fd) up).1

/-- `l'` on its base column: there is no homecoming. -/
theorem RelapseEventKept.base_no_home (S : RelapseEventKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home' : (plc r α c t l').1 = b') : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.lead.1]) (by rw [home']; exact (offs_base D.b0').le) h

/-! ## 5. The target of `l'` under `X` -/

/-- **`l'` goes under the end of its home line** (`RelapseInLeftSunk` with `RelapseEventKept`). -/
structure RelapseEventSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : RelapseEventKept r α c b b' e l X d t
  place : 0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ X
  aim : JammedOldUnder b' X (tgt r α c t l')

theorem RelapseEventSunk.no_home (S : RelapseEventSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  have h3 := hH.2.1 b' l' (D.lead' t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.kept.lead.1]) (by linarith [h3.1.1, h3.2, S.place.2]) h

theorem RelapseEventSunk.blind (S : RelapseEventSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hl : r.Looks t l') :
    ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  have h := S.aim
  rw [(D.look hl).1, S.kept.level D n8 A hu S.place.1 (D.lead' t) hS] at h
  exact lt_irrefl _ (h.2.2 (offs_base D.b0'))

/-- One event: it lasts. -/
theorem RelapseEventSunk.next (S : RelapseEventSunk r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) : RelapseEventSunk r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have key : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ X) ∧ JammedOldUnder b' X (tgt r α c (t + 1) l') := by
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, relapseIn_le_mix b0 b1 S.place.2 S.aim.2.1⟩, S.aim⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 S.aim.1, mul_nonneg (sub_nonneg.2 b1) S.place.1]
    · rw [e1]
      have h := S.aim
      rw [e0] at h
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, S.blind D n8 A hu hl⟩
      have k0 : 0 ≤ min (2 / 5) (offs b' (plc r α c t l').1) := le_min (by norm_num) h.1
      refine ⟨S.place, k0.trans k1, k2.trans h.2.1, fun o => k2.trans_lt (h.2.2 ?_)⟩
      by_contra k
      have := lt_min (show (0 : ℝ) < 2 / 5 by norm_num) (lt_of_le_of_ne h.1 (Ne.symm k))
      linarith
  exact ⟨S.kept.next O ht n8 A hu S.place.1 hH, key.1, key.2⟩

/-- **`RelapseEventSunk`: over in time.** -/
theorem relapseEvent_sunk_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventSunk r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseEventSunk r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next O (by omega) n8 A hu
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).no_home D n8) (fun τ h1 h2 hl => (run τ h1 h2).blind D n8 A hu hl) (fun τ h1 h2 => (run τ h1 h2).kept.half f hf fd) hE

/-! ## 6. `l'` goes out -/

/-- **`l'` goes out, and there is no homecoming**: the target of `l'` is outside; and a follower is under `X`, place and target; or `d` goes up, and it is above `X` already or `l'` is `High`, and `l`, if it is outside, has its target outside. -/
structure RelapseEventOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : RelapseEventKept r α c b b' e l X d t
  place : 0 ≤ offs b' (plc r α c t l').1
  aim : 0 < offs b' (tgt r α c t l').1
  why : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ((X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2) ∧
    (X < (plc r α c t d).2 ∨ SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1))

theorem RelapseEventOut.no_home (S : RelapseEventOut r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf fd).1] at h1
  subst h1
  rcases S.why with ⟨g, hg, h, -⟩ | ⟨-, h | h, -⟩
  · exact h.ne (hH.1 g (D.inner t hg))
  · exact h.ne' (hH.1 d (D.inner t S.kept.foll.1))
  · exact relapseBand_high_no_home D h hH

theorem RelapseEventOut.blind (S : RelapseEventOut r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  have h := S.aim
  rw [(D.look hl).1] at h
  exact absurd (in_of_snd D hS).2 h.not_ge

/-- One event: it lasts, in an open run. -/
theorem RelapseEventOut.next (S : RelapseEventOut r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (hE : r.EpochsBetween (1 + jammedOldBlind J N) t T) : RelapseEventOut r α c b b' e l l' X d (t + 1) := by
  have D := O.duo
  have ht := epochs_le hE
  have hH := S.no_home D n8
  have K := S.kept.next O ht n8 A hu S.place hH
  refine ⟨K, ?_, relapseBand_out_next D hH (fun hl => S.blind D hl) S.aim, ?_⟩
  · rcases D.one t l' with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 S.aim.le, mul_nonneg (sub_nonneg.2 b1) S.place]
    · rw [e1]; exact S.place
  have low : (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) → ∃ g, Fo r α c g ∧ (plc r α c (t + 1) g).2 < X ∧ (tgt r α c (t + 1) g).2 < X := fun ⟨g, hg, h⟩ => ⟨g, hg, S.kept.low_next S.place O ht n8 A hH hg h⟩
  rcases S.why with h | ⟨up, h, out⟩
  · exact .inl (low h)
  rcases S.kept.low_or D with h' | F
  · exact .inl (low h')
  right
  obtain ⟨f, hf, fd, -⟩ := third_in D n8 d d
  obtain ⟨u1, u2⟩ := relapseEvent_up_next O ht n8 A S.kept.foll S.kept.half S.kept.lead.1 S.place hH hf fd (F f hf.1 fd) up
  refine ⟨u1, ?_, relapseUp_out_next D hH out⟩
  by_cases k : X < (plc r α c t d).2
  · exact .inl (u2 k)
  right
  have h := h.resolve_left k
  have flat : ∀ f, Fo r α c f → (plc r α c t f).2 = X := fun f hf => by
    by_cases fd : f = d
    · rw [fd]; exact le_antisymm (not_lt.1 k) up.1
    · exact F f hf fd
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact h.mix D.b0' b0 b1
  rw [e1]
  refine (relapseBand_high_look O ht hl hH (S.blind D hl) flat h).resolve_right fun k => ?_
  have q : 0 < offs b (plc r α c t l).1 := by rw [k]; norm_num
  have q' := out q
  have m : 0 < min (2 / 5) (offs b (plc r α c t l).1) := lt_min (by norm_num) q
  have m' : 0 < min (2 / 5) (offs b (tgt r α c t l).1) := lt_min (by norm_num) q'
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact gone_ends O.symm hB.symm hN hJ (H := X) ⟨q, by linarith [S.kept.lead.1]⟩ ⟨q', .inl (by linarith [S.kept.lead.2])⟩ hf.1 (S.kept.half f hf fd) hE

/-- **`RelapseEventOut`: over in time.** -/
theorem relapseEvent_out_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventOut r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N + (1 + jammedOldBlind J N)) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → RelapseEventOut r α c b b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next O n8 hB hN hJ A hu (epochs_earlier (by omega) E₂)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over (O.mono (epochs_le E₂)) hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).no_home D n8) (fun τ h1 h2 hl => (run τ h1 h2).blind D hl) (fun τ h1 h2 => (run τ h1 h2).kept.half f hf fd) E₁

/-! ## 7. The way of `l'` on its base column -/

/-- **The next look of `l'`**, on its base column with an old target there, comes in the same epoch, at this target, and until then the state lasts. -/
theorem relapseEvent_first_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventKept r α c b b' e l X d s) (W : RelapseEventWay r α c X d s) (home' : (plc r α c s l').1 = b') (aim : (tgt r α c s l').1 = b')
    (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (E : r.Epoch s u) (hT : u ≤ T) :
    ∃ v, s ≤ v ∧ v < u ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ RelapseEventKept r α c b b' e l X d v ∧ RelapseEventWay r α c X d v ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1) := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ u →
      (∃ v, s ≤ v ∧ v < t ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ RelapseEventKept r α c b b' e l X d v ∧ RelapseEventWay r α c X d v ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1)) ∨
      (RelapseEventKept r α c b b' e l X d t ∧ RelapseEventWay r α c X d t ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) ∧ (plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inr ⟨S, W, out, home', rfl⟩
    | succ t h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨v, k1, k2, k3⟩ | ⟨K, V, k0, k⟩
      · exact .inl ⟨v, k1, by omega, k3⟩
      have hH := K.base_no_home D n8 k.1
      have o : 0 ≤ offs b' (plc r α c t l').1 := by rw [k.1]; exact (offs_base D.b0').ge
      by_cases hl : r.Looks t l'
      · exact .inl ⟨t, h1, by omega, hl, (D.look hl).1.symm.trans k.2, K, V, k0⟩
      · exact .inr ⟨K.next O (by omega) n8 A hu o hH, K.way_next V O (by omega) n8 A o hH, relapseUp_out_next D hH k0, relapseBand_way D aim k hl⟩
  obtain ⟨v, v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 v2.le with ⟨v', k1, k2, k3⟩ | ⟨K, V, k, -⟩
  · exact ⟨v', k1, by omega, k3⟩
  · exact ⟨v, v1, v2, hl, v3, K, V, k⟩

/-- The epochs of `relapseEvent_rise_ends`. -/
def relapseEventEpochs (J N : ℕ) : ℕ := 1 + (1 + (jammedOldBlind J N + (1 + jammedOldBlind J N)))

/-- **`d`, of the half of `l`, goes up from `X` (or a follower is under `X`), and `l'` goes straight up its base column, not to a target from `δ / α` to `3/4` above `X`: over in time.** -/
theorem relapseEvent_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventKept r α c b b' e l X d s) (W : RelapseEventWay r α c X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1)
    (hE : r.EpochsBetween (relapseEventEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u₀, ⟨u, E, hu₀⟩, hE⟩ := epochs_add 1 hE
  have hu₀ : u ≤ u₀ := hu₀
  have hE := epochs_earlier hu₀ hE
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, hl, v3, K, V, out⟩ := relapseEvent_first_look O n8 A hu S W home' aim out E hT
  have home : (plc r α c v l').1 = b' := by rw [v3]; exact aim
  have o : offs b' (plc r α c v l').1 = 0 := by rw [home]; exact offs_base D.b0'
  have hH := K.base_no_home D n8 home
  have hS : ¬ Snd w.1.col (plc r α c v) l' := fun hS => by
    have h := congrArg Prod.snd (v3.symm.trans (K.level D n8 A hu o.ge (D.lead' v) hS))
    exact gt.ne' h
  obtain ⟨-, e1, hTu⟩ := D.look hl
  have nw := O.no_wait (by omega : v ≤ T)
  have K' := K.next O (by omega) n8 A hu o.ge hH
  have V' := K.way_next V O (by omega) n8 A o.ge hH
  have out' := relapseUp_out_next D hH out
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (K.half f hf fd).1
  have hE := epochs_earlier (show v + 1 ≤ u by omega) hE
  by_cases no : ∀ g, Inner w.1.n (plc r α c v g).1 → (plc r α c v l').2 ≤ (plc r α c v g).2 + 3 / 4
  · obtain ⟨h1, h2⟩ := jammedOld_drop D.n5 (D.lead' v) hTu hH nw hS D.step_pos o (D.inner v hf.1) (by rw [pf, v3]; exact gt.le) no
    have h3 := no f (D.inner v hf.1)
    rw [pf, v3] at h3
    rw [pf, v3] at h2
    have lt : (tgt r α c (v + 1) l').2 < X := by
      rcases h2 with h2 | h2
      · rcases far with far | far <;> linarith
      · linarith
    have aim' : (tgt r α c (v + 1) l').1 = b' := h1.trans home
    obtain ⟨u₁, ⟨u', E', hu₁⟩, hE⟩ := epochs_add 1 hE
    have hu₁ : u' ≤ u₁ := hu₁
    have hE := epochs_earlier hu₁ hE
    obtain ⟨v', -, k2, hl', k3, K₂, -, -⟩ := relapseEvent_first_look O n8 A hu K' V' (by rw [e1]; exact home) aim' out' E' (epochs_le hE)
    have o' : offs b' (tgt r α c (v + 1) l').1 = 0 := by rw [aim']; exact offs_base D.b0'
    refine relapseEvent_sunk_ends O n8 hB hN hJ A hu ⟨K₂, by rw [k3]; exact ⟨o'.ge, lt.le⟩, ?_⟩ (epochs_fewer (epochs_earlier k2.le hE) (Nat.le_add_right _ _))
    rw [(D.look hl').1, k3]
    exact ⟨o'.ge, lt.le, fun _ => lt⟩
  push Not at no
  obtain ⟨g, hg, lt⟩ := no
  obtain ⟨β, b0, -, h1, h2, h3⟩ := break_level D.n5 (D.lead' v) D.b0' hTu hH nw hS hg lt (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  have o' : 0 < offs b' (tgt r α c (v + 1) l').1 := by rw [h1, o]; linarith
  refine relapseEvent_out_ends O n8 hB hN hJ A hu ⟨K', by rw [e1]; exact o.ge, o', ?_⟩ (epochs_fewer hE (Nat.le_add_left _ _))
  rcases V' with h | up
  · exact .inl h
  rcases K'.low_or D with h | F
  · exact .inl h
  have pg : X ≤ (plc r α c v g).2 := by
    rw [← e1]
    by_cases gd : g = d
    · rw [gd]; exact up.1
    · exact (F g (D.inner 0 hg) gd).ge
  exact .inr ⟨up, .inr (.inl ⟨by rw [e1]; exact h2, by rw [e1]; linarith, by rw [e1]; exact o.ge, o'⟩), out'⟩

/-! ## 8. From a `Jammed` state -/

/-- **`Jammed` with `RelapseEventKept` and `RelapseEventWay`** (`d`, of the half of `l`, goes up from `X`; or some follower is under `X`, place and target, and `d` is anywhere), **and the target of `l'` straight above `X`, not from `δ / α` to `3/4`: over in time.** -/
theorem relapseEvent_jammed_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseEventKept r α c b b' e l X d s) (W : RelapseEventWay r α c X d s) (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2)
    (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseEventEpochs J N) s T) : False := by
  have R := h.jarred.ajar.rejoin
  exact relapseEvent_rise_ends O n8 hB hN hJ R.apart R.hues S W (by rw [R.ends.2]) aim gt far (relapseUp_jammed_out O.duo h) hE

/-- **The only follower off `X` is `d`, of the half of `l`, going up from `X`, and `l'` goes straight up**: `RelapseEventKept`, for every colouring. -/
theorem relapseEvent_only (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (gt : X < (tgt r α c s l').2) : RelapseEventKept r α c b b' e l X d s := by
  have R := h.jarred.ajar.rejoin
  have tl : tgt r α c s l = (b, X) := h.rest.resolve_right fun k => by
    rw [k] at gt; exact lt_irrefl _ gt
  have lead : (plc r α c s l).2 ≤ X ∧ (tgt r α c s l).2 ≤ X := by rw [R.ends.1, tl]; exact ⟨le_rfl, le_rfl⟩
  have half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X s f := fun f hf fd => rest f hf.1 fd
  refine ⟨hd, n10, ?_⟩
  by_cases hq : RelapseBandHue r α c b' d
  · exact .inr ⟨hd, n10, half, ⟨p.ge, up⟩, ⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, hq, lead⟩
  · exact .inl ⟨half, .inr n10, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, .inl (relapseBand_hue D (by omega) R.apart R.hues hq)⟩, lead⟩

/-- **The only follower off `X` is `d`, of the half of `l`, going up from `X`, `n ≥ 10`; the target of `l'` is straight above `X`, not from `δ / α` to `3/4`: over in time.**  For every colouring, and as high as the targets like.  (`relapseBand_only_rise_ends` is this for `d` of the half of `l'`.) -/
theorem relapseEvent_only_rise_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseEventEpochs J N) s T) : False :=
  relapseEvent_jammed_rise_ends O (by omega) hB hN hJ h (relapseEvent_only O.duo n10 h hd rest p up gt) (.inr ⟨p.ge, up⟩) aim gt far hE

/-- **`n ≥ 10`, the only follower off `X` goes up from `X`, of either half; the target of `l'` is straight above `X`, not from `δ / α` to `3/4`: over in time.** -/
theorem relapseEvent_any_rise_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : Fo r α c d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) (far : X + 3 / 4 < (tgt r α c s l').2 ∨ (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (relapseBandAllEpochs J N + relapseEventEpochs J N) s T) : False := by
  rcases half_or O.duo hd with hd | hd
  · exact relapseEvent_only_rise_ends O n10 hB hN hJ h hd rest p up aim gt far (epochs_fewer hE (Nat.le_add_left _ _))
  · exact relapseBand_only_rise_ends O (by omega) hB hN hJ h hd rest p up aim gt far (epochs_fewer hE (Nat.le_add_right _ _))

/-! ## 9. What is left -/

/-- **What is left of `RelapseBandRest`**, a condition on one state: it is `RelapseBandRest`; and if a leader has its target straight above `X`, and `RelapseEventKept` and `RelapseEventWay` hold for a follower `d` of the half of the other leader,
then the target of this leader is from `δ / α` to `3/4` above `X`. -/
structure RelapseEventRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : RelapseBandRest r α c b b' e l l' X t
  rise : ∀ d, RelapseEventKept r α c b b' e l X d t → RelapseEventWay r α c X d t → (tgt r α c t l').1 = b' → X < (tgt r α c t l').2 → X + δ / α ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 3 / 4
  rise' : ∀ d, RelapseEventKept r α c b' b e l' X d t → RelapseEventWay r α c X d t → (tgt r α c t l).1 = b → X < (tgt r α c t l).2 → X + δ / α ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ X + 3 / 4

theorem RelapseEventRest.symm (h : RelapseEventRest r α c b b' e l l' X t) : RelapseEventRest r α c b' b e l' l X t := ⟨h.left.symm, h.rise', h.rise⟩

/-- **A `RelapseBandRest` state: over in time, or `RelapseEventRest`.** -/
theorem relapseEvent_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseBandRest r α c b b' e l l' X s) (hE : r.EpochsBetween (relapseEventEpochs J N) s T) : RelapseEventRest r α c b b' e l l' X s := by
  have j := h.left.left.left.left.left.left.jammed
  exact ⟨h, fun d S W aim gt => ⟨not_lt.1 fun k => relapseEvent_jammed_rise_ends O n8 hB hN hJ j S W aim gt (.inr k) hE, not_lt.1 fun k => relapseEvent_jammed_rise_ends O n8 hB hN hJ j S W aim gt (.inl k) hE⟩,
    fun d S W aim gt => ⟨not_lt.1 fun k => relapseEvent_jammed_rise_ends O.symm n8 hB.symm hN hJ j.symm S W aim gt (.inr k) hE, not_lt.1 fun k => relapseEvent_jammed_rise_ends O.symm n8 hB.symm hN hJ j.symm S W aim gt (.inl k) hE⟩⟩

/-- **In a `RelapseEventRest` state, `n ≥ 10`, with one follower `d` off `X` that goes up from `X`, of either half, and a leader that goes straight up, the target of this leader is from `δ / α` to `3/4` above `X`.** -/
theorem RelapseEventRest.only (h : RelapseEventRest r α c b b' e l l' X s) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hd : Fo r α c d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (aim : (tgt r α c s l').1 = b') (gt : X < (tgt r α c s l').2) : X + δ / α ≤ (tgt r α c s l').2 ∧ (tgt r α c s l').2 ≤ X + 3 / 4 := by
  have j := h.left.left.left.left.left.left.left.jammed
  rcases half_or D hd with hd | hd
  · exact h.rise d (relapseEvent_only D n10 j hd rest p up gt) (.inr ⟨p.ge, up⟩) aim gt
  · have tl : tgt r α c s l = (b, X) := j.rest.resolve_right fun k => by
      rw [k] at gt; exact lt_irrefl _ gt
    exact h.left.rise d ⟨fun f hf fd => rest f hf.1 fd, .inl hd, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, .inr ⟨hd, p, up.le⟩⟩,
      by rw [j.jarred.ajar.rejoin.ends.1, tl]; exact ⟨le_rfl, le_rfl⟩⟩ hd p up aim gt

/-- **`HomeRelapseBand`, and**: the `RelapseBandRest` state that comes from every state up to `T₁` with the leaders `Apart` and neither inside is a `RelapseEventRest`. -/
structure HomeRelapseEvent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeRelapseBand r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseEventRest r α c b b' e l l' X v ∧
    (∀ d, RelapseInLeftKept r α c b b' e l X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d v u) ∧ (∀ d, RelapseInLeftKept r α c b' b e l' X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b' b e l' l X d v u)

/-- The epochs of `apart_relapseEvent`. -/
def relapseEventRestEpochs (J N S m q : ℕ) : ℕ := relapseBandRestEpochs J N S m q + relapseEventEpochs J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseEventRest` state, with a `RelapseBandEvent` after it if `RelapseInLeftKept` holds in it for a leader. -/
theorem apart_relapseEvent (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseEventRestEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseEventRest r α c b b' e l l' X v ∧
    (∀ d, RelapseInLeftKept r α c b b' e l X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b b' e l l' X d v u) ∧ (∀ d, RelapseInLeftKept r α c b' b e l' X d v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseBandEvent r α c b' b e l' l X d v u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, k, k'⟩ := apart_relapseBand (O.mono hT) n8 hB hN hJ A F E₁
  refine ⟨X, v, h1, h2.trans hT, relapseEvent_rest O n8 hB hN hJ h (epochs_earlier h2 E₂), fun d S => ?_, fun d S => ?_⟩
  · obtain ⟨u, a1, a2, a3⟩ := k d S
    exact ⟨u, a1, a2.trans hT, a3⟩
  · obtain ⟨u, a1, a2, a3⟩ := k' d S
    exact ⟨u, a1, a2.trans hT, a3⟩

/-- The epochs of `over_or_homeRelapseEvent` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseEventEpochs (n J N S m k q : ℕ) : ℕ := homeRelapseBandEpochs n J N S m k q + relapseEventRestEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapseEvent` for one of the leaders. -/
theorem over_or_homeRelapseEvent (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseEventEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapseEvent r α c b b' e l l' t T₁ T ∨ HomeRelapseEvent r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseEventEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeRelapseBand D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapseEvent O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapseEvent O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapseEvent

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
