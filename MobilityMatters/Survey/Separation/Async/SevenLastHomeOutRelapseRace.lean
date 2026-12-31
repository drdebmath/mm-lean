module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapseEvent

/-!
# Even teams, `n ≥ 10`, case B with both leaders home: the first event while the other leader's follower goes up, and the race after it

Hub task 8153, after 8141 (`SevenLastHomeOutRelapseEvent.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task (the event for `RelapseEventRise`, `d` of the half of `l`, also with the target of `l'` from `δ / α` to `3/4` above `X`) is proved.
Of item (1), what follows the event, one case is reduced to a *race*: `d` is the only follower off `X`, it goes up from `X`, it is of the half of `l`, and another follower of this half has another colour.  The race itself is open.  Items (2), a full relapse as a run, and (4) are not closed.

The words of `SevenLastHomeOutRelapseEvent.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Apart`, `Hues`, `Jammed`, `RelapseEventKept`, `RelapseEventRise`, `RelapseEventWay`, `RelapseBandHue`, `RelapseBandFly`, `JammedOldUnder`.
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.  The *least step* is `δ / α`.  *The band* is: the target of `l'` from `δ / α` to `3/4` above `X`.

## Results

1. **`relapseRace_event`**, item (3): if `RelapseEventKept` holds (so in particular for `RelapseEventRise`) and `l'` is not inside, the run is over in time, or there is a **first event** (`RelapseRaceEvent`): a homecoming on `X`, or a look of `l'` exactly at `(b', X)` with a good view, a service of level `X`.
2. **`relapseRace_good`**, **`relapseRace_jammed_good`**: if moreover `d` goes up from `X`, or some follower is under `X`, place and target (`RelapseEventWay`), and the target of `l'` is on its base column, at any height, so also in the band, then the first event is the good view, not a homecoming, and until then `l'` has not left its base column.
3. **`relapseRace_only`**, the race: let `d` be the only follower off `X`, of the half of `l`, at `X` with its target above `X`, let another follower of this half have another colour than `d`, let the target of `l` be `(b, X)`, and the target of `l'` on its base column, at any height.
   Then the run is over in time, or the **first look of `l`** is a good view too, a service of level `X`, exactly at `(b, X)`, while `d` is still at `X` with its old target (`RelapseRaceBoth`).  This look comes in the first epoch (`RelapseRaceBoth.soon`).
4. So the run is over in time if the first look of `l` is no good view (`relapseRace_first_ends`), or if `d` has left `X` before it (`relapseRace_late_ends`).  In both cases `l'` may have had its good view, and may be inside on a signal.
   `relapseRace_hold_ends` says it from a state after the event: `RelapseRaceHold` asks nothing of the abscissa of the leader that has had the good view.

These are statements about runs; there is **no new residual** on one state.  It is not shown that the race occurs, nor that it does not.

## Why

* **The event.**  `RelapseEventKept` lasts whatever `d` does.  Without a homecoming and without a good view of `l'` this leader is blind for ever, beside a follower at rest, and the start is over (`SevenLastHomeAlone.blind_over`).
* **No homecoming.**  A look of `l'` without a good view on its base column sends it down this column; or out, and then there is no homecoming for ever (`RelapseEventOut`); or it was under `X` already, and then it is blind (`RelapseEventSunk`).  On its base column there is no homecoming.
* **The race.**  As long as `l` has had no good view it is not inside, so it calls nobody, and its half rests on `X` but for `d` (`relapseRace_still`, `RelapseRaceHold.next`).  From the event on `l'` is not above `X`.
  Once `d` is above `X`, this is `RelapseBandFly` with the leaders exchanged, which asks nothing of the abscissa of `l'`: no leader has a good view any more.  So `l` is blind for ever, unless it has a good view while `d` is still at `X`.
* **It is the first look of `l`.**  A look at `(b, X)` that is no good view sends `l` under `X`, or out on the level `X` (`relapseRace_first`), and from there it never comes back to `(b, X)`; but a good view of `l` not inside, a service of level `X`, needs `(b, X)` exactly (`RelapseRaceQuiet.first`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`, *Ten* is `n10 : 10 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a follower) with the bounds `hN`, `hJ` for `N`, `J`.
*Apart* and *Hues* are `A : Apart` and `hu : Hues`.  *Kept* is `RelapseEventKept` at the time named; it contains that `d` is of the half of `l` and `10 ≤ n`.  *Way* is `RelapseEventWay`.  *Column* is `home'`, `aim` (`l'` and its target are on its base column).  *Out* is `out` (if `l` is outside, so is its target).  *Now* is `ht : t ≤ T`; *No home* is `hH` (no homecoming); *Leads* is `hp` (`p` is the leader of base `β`).
*Single* is: `h : Jammed` at `s`, `hd` (`d` is of the half of `l`), `rest` (all other followers rest on `X`), `p₀`, `up` (`d` is at `X`, its target above `X`), `hq : RelapseBandHue r α c b d` (another follower of the half of `l` has another colour than `d`), `tl` (the target of `l` is `(b, X)`), `aim`.
*First look* is `sq`, `hl`, `first` (`l` looks at `q ≥ s` and not from `s` to `q`).  `hE` are the epochs from the time named to `T`, their number is given.  "Contradiction" means: over in time, as the run is open.
The statements of parts 2 and 3 of the file are written for `l'` as the leader without a good view and `d` of its half; `relapseRace_only` uses them with the leaders exchanged.

| Statement | Hypotheses | Status |
|---|---|---|
| **`relapseRace_event`** | Open, Eight, Low, Apart, Hues, Kept at `s`, `o : RelapseBandOff` at `s` (`l'` is not inside, place and target), `hE` from `s` | PROVED: a `RelapseRaceEvent` from `s` to `T`; `jammedOldBlind` |
| **`relapseRace_good`** | Open, Eight, Low, Apart, Hues, Kept, Way, Column, Out at `s`, `hE` from `s` | PROVED: a `RelapseRaceEvent` that is a good view of `l'` at `(b', X)`, with Way there, and `l'` on its base column until then; `relapseRaceGoodEpochs` |
| **`relapseRace_jammed_good`** | Open, Eight, Low, `h : Jammed` at `s`, Kept, Way, `aim` at `s`, `hE` from `s` | PROVED: the same; the same number |
| **`relapseRace_only`** | Open, Ten, Low, Single, `hE` from `s` | PROVED: `RelapseRaceBoth` for `l` from `s` to `T`; `relapseRaceEpochs` |
| **`relapseRace_first_ends`** | Open, Ten, Low, Single, First look, `bad` (it is no good view), `hE` from `s` | PROVED: contradiction; `relapseRaceEpochs` |
| **`relapseRace_late_ends`** | Open, Ten, Low, Single, First look, `off` (`d` is not at `X` then), `hE` from `s` | PROVED: contradiction; `relapseRaceEpochs` |
| **`relapseRace_hold_ends`** | Open, Eight, Low, Apart, Hues, `S : RelapseRaceHold` at `v`, `hE` from `v` | PROVED: `RelapseRaceHold` and `RelapseRaceBoth` at one time from `v` to `T`; `jammedOldBlind` |
| `RelapseRaceBoth.soon` | `S : RelapseRaceBoth` from `s` at `t`, Duo, `E` (an epoch from `s` to `u`) | PROVED: `t < u` |
| `relapseRace_level` | Kept at `t`, Duo, Eight, Apart, Hues, `o` (the place of `l'` is not inside), Leads, `hS` (a good view of `p`) | PROVED: `l'` is exactly at `(b', X)`, and it is a service of level `X` |
| `relapseRace_turn` | Open, Eight, Low, Apart, Hues, Kept, Way at `t`, `hl` (`l'` looks), `home` (`l'` is on its base column), Out, `hS` (no good view), `hE` from `t + 1` (`jammedOldBlind + (1 + jammedOldBlind)`) | PROVED: the new target of `l'` is on its base column |
| `relapseRace_still` | Open, Now, Eight, Apart, `o`, `o'` (no leader is inside), `half` (the half of `l'` is at `X` but maybe for `d`), No home, `hi`, `pi`, `hl` (the follower `f` is at `X` and looks) | PROVED: `f` keeps its height |
| `relapseRace_first` | Open, Now, No home, `hS` (no good view of `l'`), `hf`, `pf` (a follower is at `X`), `h` (`l'` is at `(b', X)`), `hT` (its *Turn*) | PROVED: `JammedOldUnder` for the new target |
| `relapseRace_quiet` | Duo, `h`, `h'` (`l'` is at `(b', X)`, place and target) | PROVED: `RelapseRaceQuiet` from `s` at `s` |
| `RelapseRaceQuiet.next` | `S : RelapseRaceQuiet` at `t`, Open, Now, No home, `bl` (if `l'` looks, it has no good view), `hf`, `pf` (a follower is at `X`) | PROVED: the same at `t + 1` |
| `RelapseRaceQuiet.first` | `S : RelapseRaceQuiet` at `t`, Duo, `hl`, `hS`, `hI` (`l'` looks with a good view, a service of level `X`) | PROVED: it is its first look since `s`, at `(b', X)` |
| `RelapseRaceHold.next` | `S : RelapseRaceHold` at `t`, Open, Now, Eight, Apart, `bl` | PROVED: the same at `t + 1` |
| `RelapseRaceHold.fly` | `S : RelapseRaceHold` at `t`, `h` (`d` is above `X`) | PROVED: `RelapseBandFly` |
| `RelapseRaceHold.no_home` | `S : RelapseRaceHold` at `t`, Duo, Eight | PROVED: no homecoming |
| `RelapseRaceHold.no_final` | `S : RelapseRaceHold` at `t`, Duo, Apart, Leads, `hF` (`p` sees a final phase) | PROVED: contradiction |
| `RelapseRaceHold.level` | `S : RelapseRaceHold` at `t`, Duo, Eight, Apart, Leads, `hS` | PROVED: a service of level `X` |
| `RelapseRaceEvent`, `RelapseRaceQuiet`, `RelapseRaceHold`, `RelapseRaceBoth`, and the numbers `relapseRaceGoodEpochs`, `relapseRaceEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.
`relapseRace_event`, `relapseRace_turn`, `RelapseRaceHold.no_final`, `RelapseRaceHold.level` and `RelapseRaceHold.next` follow `relapseBand_event`, a part of `relapseEvent_rise_ends`, `RelapseEventRise.no_final`, `RelapseEventRise.level` and `RelapseBandFly.next` with other hypotheses; `relapseRace_still` follows `relapseEvent_look`.

**Not covered here.**

* **The race** (`RelapseRaceBoth`): what follows if both leaders have good views while `d` is still at `X`; neither over in time, nor an admitted run; nor whether it occurs.
* **What follows the first event** in all other cases, item (1):
  * `d` of the half of `l` goes up, but all followers of this half have the colour of `d`, or another follower is off `X`: only the event (2 above);
  * `d` of the half of `l'` goes up, with the target of `l'` in the band: only the event and its time (`relapseBand_event`, `relapseBand_first`);
  * `d` under `X` with a target at `X` or above: only the event, and with `RelapseEventKept`, another follower under `X`, place and target, and the target of `l'` on its base column, that it is a good view.
* **A full relapse as a run**, item (2), for no `n`.
* **A smaller residual on one state**: none; `RelapseEventRest` stays as it is.
* **Item (4)**: `d` of the half of `l` for `n = 8`, unless `JammedOldKept` holds, also if `d` goes up from `X`: not even the event.  Both leaders at rest: nothing for `n = 8`; for `n ≥ 10` with one follower off `X`, that goes up from `X`, of the half of a leader with a follower of another colour, only the race (`relapseRace_only`, whose target of `l'` may be `(b', X)`); else as before.
* **One follower `d` off `X` without `RelapseInLeftKept`, `n ≥ 10`**: `RelapseInLeftHue d` fails, `d` does not go up from `X` and is not of the half of `l'` at `X` with no target under `X`, and no follower of the half of `l` is on or under its row, place and target.
* **Two or more followers off `X`**: covered only as far as `RelapseInLeftKept`, `RelapseEventRise` (so at most one of the half of `l'`) or `JammedOldKept` goes.
* **The target of `l'` `Below` its home line**: nothing new.  Open as in `SevenLastHomeOutRelapseInLeft.lean`: two or more followers of the half of `l'` off `X`;
  or `n = 8` and a follower of the half of `l` off `X` goes up, or down without being the nearest, with none of this half on or under its row, place and target;
  or no follower of the half of `l` is so, and `RelapseInLeftHue d` fails, and `d` does not go up from `X`; or none is so, and two or more followers off `X` do not fit `RelapseInLeftTwo`.
* **Whether the states that `RelapseLeft`, `RelapseInLeft`, `RelapseInLeftRest`, `RelapseUpRest`, `RelapseBandRest` and `RelapseEventRest` take out occur**: not settled; nor whether `RelapseEventRest`, `RelapseBandEvent`, `RelapseRaceEvent`, `RelapseUpBack`, `RelapseIn` or `HomeRelapseEvent` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at the first last step**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutRelapseRace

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
open SevenLastHomeOutRelapseEvent
open SevenLastHomeOutBack (gone_ends)
open SevenLastHomeOutHalfway (out_mix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g p : Fin w.1.n}
  {q s t u v T T₁ N J : ℕ} {B X Y Z β : ℝ} {a : Fin w.1.m} {z : ℝ × ℝ}

/-! ## 1. The first event beside `d` of the half of `l` -/

/-- **The first event that matters, at `t`**, as `RelapseBandEvent`, with `RelapseEventKept` in place of `RelapseInLeftKept`: so also if `d`, of the half of `l`, goes up. -/
structure RelapseRaceEvent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (s t : ℕ) : Prop where
  kept : ∀ τ, s ≤ τ → τ ≤ t → RelapseEventKept r α c b b' e l X d τ ∧ RelapseBandOff r α c b' l' τ
  calm : ∀ τ, s ≤ τ → τ < t → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l')
  come : HomeX (plc r α c t) X ∨ (r.Looks t l' ∧ plc r α c t l' = (b', X) ∧ Snd w.1.col (plc r α c t) l' ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X)

/-- A good view of a leader beside `RelapseEventKept`, `l'` not inside: `l'` is exactly at `(b', X)`, and it is a service of level `X`.  (`RelapseEventKept.level` gives only the first.) -/
theorem relapseRace_level (S : RelapseEventKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l' = (b', X) ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := S.rest.elim (fun k => k.level D n8 A hu o hp hS) fun k => k.level D n8 A o hp hS

/-- **`RelapseEventKept`, and `l'` not inside: over in time, or a first event.**  Nothing is asked of the place and the target of `d`, nor of the heights of `l'`. -/
theorem relapseRace_event (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventKept r α c b b' e l X d s) (o : RelapseBandOff r α c b' l' s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseRaceEvent r α c b b' e l l' X d s v := by
  have D := O.duo
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  by_contra no
  have now : ∀ τ, s ≤ τ → τ ≤ T → (∀ σ, s ≤ σ → σ ≤ τ → RelapseEventKept r α c b b' e l X d σ ∧ RelapseBandOff r α c b' l' σ) → (∀ σ, s ≤ σ → σ < τ → (¬ ∃ H, HomeX (plc r α c σ) H) ∧ (r.Looks σ l' → ¬ Snd w.1.col (plc r α c σ) l')) →
      (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') := by
    intro τ h1 h2 K C
    obtain ⟨Kτ, oτ⟩ := K τ h1 le_rfl
    refine ⟨?_, fun hl hS => ?_⟩
    · rintro ⟨H, hH⟩
      have h := hH.1 f (D.inner τ hf.1)
      rw [(Kτ.half f hf fd).1] at h
      exact no ⟨τ, h1, h2, K, C, .inl (h ▸ hH)⟩
    · obtain ⟨k1, k2⟩ := relapseRace_level Kτ D n8 A hu oτ.1 (D.lead' τ) hS
      exact no ⟨τ, h1, h2, K, C, .inr ⟨hl, k1, hS, k2⟩⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T → (∀ σ, s ≤ σ → σ ≤ τ → RelapseEventKept r α c b b' e l X d σ ∧ RelapseBandOff r α c b' l' σ) ∧ ∀ σ, s ≤ σ → σ < τ → (¬ ∃ H, HomeX (plc r α c σ) H) ∧ (r.Looks σ l' → ¬ Snd w.1.col (plc r α c σ) l') := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨fun σ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact ⟨S, o⟩, fun σ a1 a2 => absurd a1 (by omega)⟩
    | succ τ h1 ih =>
      intro h2
      obtain ⟨K, C⟩ := ih (by omega)
      obtain ⟨c1, c2⟩ := now τ h1 (by omega) K C
      obtain ⟨Kτ, oτ⟩ := K τ h1 le_rfl
      refine ⟨fun σ a1 a2 => ?_, fun σ a1 a2 => ?_⟩
      · rcases Nat.le_succ_iff.1 a2 with a | rfl
        exacts [K σ a1 a, ⟨Kτ.next O (by omega) n8 A hu oτ.1 c1, oτ.next D c1 c2⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a | rfl
        exacts [C σ a1 a, ⟨c1, c2⟩]
  have calm := fun τ h1 h2 => now τ h1 h2 (run τ h1 h2).1 (run τ h1 h2).2
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (calm τ h1 h2).1) (fun τ h1 h2 => (calm τ h1 h2).2) (fun τ h1 h2 => ((run τ h1 h2).1 τ h1 le_rfl).1.half f hf fd) hE

/-- **A look of `l'` on its base column without a good view, while `d` goes up or a follower is under `X`**: `l'` stays on its base column, or the start is over in time. -/
theorem relapseRace_turn (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (K : RelapseEventKept r α c b b' e l X d t) (V : RelapseEventWay r α c X d t) (hl : r.Looks t l') (home : (plc r α c t l').1 = b')
    (out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) (hS : ¬ Snd w.1.col (plc r α c t) l') (hE : r.EpochsBetween (jammedOldBlind J N + (1 + jammedOldBlind J N)) (t + 1) T) : (tgt r α c (t + 1) l').1 = b' := by
  have D := O.duo
  have ht : t + 1 ≤ T := epochs_le hE
  have o : offs b' (plc r α c t l').1 = 0 := by rw [home]; exact offs_base D.b0'
  have hH := K.base_no_home D n8 home
  obtain ⟨e0, e1, hT⟩ := D.look hl
  rcases lt_or_ge (plc r α c t l').2 X with lt | ge
  · refine (relapseEvent_sunk_ends O n8 hB hN hJ A hu ⟨K, ⟨o.ge, lt.le⟩, ?_⟩ (epochs_fewer (epochs_earlier (Nat.le_succ t) hE) (Nat.le_add_right _ _))).elim
    rw [e0]; exact ⟨o.ge, lt.le, fun _ => lt⟩
  have nw := O.no_wait (by omega : t ≤ T)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (K.half f hf fd).1
  by_cases no : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t l').2 ≤ (plc r α c t g).2 + 3 / 4
  · exact (jammedOld_drop D.n5 (D.lead' t) hT hH nw hS D.step_pos o (D.inner t hf.1) (pf.trans_le ge) no).1.trans home
  exfalso
  push Not at no
  obtain ⟨g, hg, lt⟩ := no
  have K' := K.next O (by omega) n8 A hu o.ge hH
  have V' := K.way_next V O (by omega) n8 A o.ge hH
  obtain ⟨β, b0, -, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' hT hH nw hS hg lt (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  have o' : 0 < offs b' (tgt r α c (t + 1) l').1 := by rw [h1, o]; linarith
  refine relapseEvent_out_ends O n8 hB hN hJ A hu ⟨K', by rw [e1]; exact o.ge, o', ?_⟩ hE
  rcases V' with h | up
  · exact .inl h
  rcases K'.low_or D with h | F
  · exact .inl h
  have pg : X ≤ (plc r α c t g).2 := by
    rw [← e1]
    by_cases gd : g = d
    · rw [gd]; exact up.1
    · exact (F g (D.inner 0 hg) gd).ge
  exact .inr ⟨up, .inr (.inl ⟨by rw [e1]; exact h2, by rw [e1]; linarith, by rw [e1]; exact o.ge, o'⟩), relapseUp_out_next D hH out⟩

/-- The epochs of `relapseRace_good`. -/
def relapseRaceGoodEpochs (J N : ℕ) : ℕ := jammedOldBlind J N + (jammedOldBlind J N + (1 + jammedOldBlind J N))

/-- **`d`, of the half of `l`, goes up from `X` (or a follower is under `X`), and `l'` is on its base column with a target there, at any height, also from `δ / α` to `3/4` above `X`**: over in time, or a first event that is no homecoming but a good view of `l'` exactly at `(b', X)`, and until then `l'` has not left its base column. -/
theorem relapseRace_good (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseEventKept r α c b b' e l X d s) (W : RelapseEventWay r α c X d s) (home' : (plc r α c s l').1 = b') (aim : (tgt r α c s l').1 = b')
    (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (hE : r.EpochsBetween (relapseRaceGoodEpochs J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseRaceEvent r α c b b' e l l' X d s v ∧ r.Looks v l' ∧ plc r α c v l' = (b', X) ∧ Snd w.1.col (plc r α c v) l' ∧ RelapseEventWay r α c X d v ∧ ∀ τ, s ≤ τ → τ ≤ v → (plc r α c τ l').1 = b' := by
  have D := O.duo
  have o0 := (offs_base D.b0').ge
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨v, v1, v2, E⟩ := relapseRace_event (O.mono hT) n8 hB hN hJ A hu S ⟨by rw [home']; exact o0, by rw [aim]; exact o0⟩ E₁
  have run : ∀ t, s ≤ t → t ≤ v → ((plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b') ∧ RelapseEventWay r α c X d t ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨home', aim⟩, W, out⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨⟨i1, i2⟩, V, k⟩ := ih (by omega)
      obtain ⟨c1, c2⟩ := E.calm t h1 (by omega)
      obtain ⟨K, o⟩ := E.kept t h1 (by omega)
      refine ⟨?_, K.way_next V O (by omega) n8 A o.1 c1, relapseUp_out_next D c1 k⟩
      by_cases hl : r.Looks t l'
      · exact ⟨by rw [(D.look hl).2.1]; exact i1, relapseRace_turn O n8 hB hN hJ A hu K V hl i1 k (c2 hl) (epochs_earlier (by omega) E₂)⟩
      · obtain ⟨j1, j2⟩ := relapseBand_way D i2 ⟨i1, rfl⟩ hl
        exact ⟨j1, by rw [j2]; exact i2⟩
  obtain ⟨⟨k1, -⟩, V, -⟩ := run v v1 le_rfl
  rcases E.come with hH | ⟨hl, h1, h2, -⟩
  · exact ((E.kept v v1 le_rfl).1.base_no_home D n8 k1 ⟨X, hH⟩).elim
  · exact ⟨v, v1, v2.trans hT, E, hl, h1, h2, V, fun τ a1 a2 => (run τ a1 a2).1.1⟩

/-- **The same from a `Jammed` state**, for every colouring that `RelapseEventKept` allows. -/
theorem relapseRace_jammed_good (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (S : RelapseEventKept r α c b b' e l X d s) (W : RelapseEventWay r α c X d s) (aim : (tgt r α c s l').1 = b') (hE : r.EpochsBetween (relapseRaceGoodEpochs J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseRaceEvent r α c b b' e l l' X d s v ∧ r.Looks v l' ∧ plc r α c v l' = (b', X) ∧ Snd w.1.col (plc r α c v) l' ∧ RelapseEventWay r α c X d v ∧ ∀ τ, s ≤ τ → τ ≤ v → (plc r α c τ l').1 = b' := by
  have R := h.jarred.ajar.rejoin
  exact relapseRace_good O n8 hB hN hJ R.apart R.hues S W (by rw [R.ends.2]) aim (relapseUp_jammed_out O.duo h) hE

/-! ## 2. A leader that has had no good view -/

/-- **While no leader is inside, a follower at `X` is not called and stays at `X`.** -/
theorem relapseRace_still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b (plc r α c t l).1) (o' : 0 ≤ offs b' (plc r α c t l').1) (half : ∀ f, InHalf r α c b' f → f ≠ d → (plc r α c t f).2 = X)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c f) (pi : (plc r α c t f).2 = X) (hl : r.Looks t f) : (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := by
  have D := O.duo
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
  have tm := SevenLastMono.team_in D z z'
  by_cases mv : tgt r α c (t + 1) f = plc r α c t f
  · rw [mv]
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, -⟩
  · exact absurd h mv
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · exact absurd h mv
    by_cases ha : a = w.1.col l
    · subst ha
      exfalso
      obtain ⟨j, hj, ji, jd⟩ := third_in D.symm n8 f d
      have e1 := view_exact D A V hj.1 ji
      rw [half j hj jd] at e1
      have ow := V.own.1
      have key : row W (rk (palette w.1.col) (w.1.col l)) = X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) := by
        rw [e1]; unfold rowOf row; push_cast; ring
      rw [key, pi] at ow
      exact relapseInLeft_small (fun h => A.2 j hj.1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by omega))) ow
    · have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t f).2 - row W (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      rw [ez, k1]; linear_combination -γ * k2
  · exfalso
    obtain ⟨s1, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
    rw [← hs] at s1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp <;> linarith

/-- **The leader `l'` has had no good view since `s`**: it is not inside and not above `X`, place and target; and it has not looked since `s` and rests at `(b', X)`, or its target is under the end of its home line (`JammedOldUnder`). -/
structure RelapseRaceQuiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (X : ℝ) (s t : ℕ) : Prop where
  off : RelapseBandOff r α c b' l' t
  low : (plc r α c t l').2 ≤ X ∧ (tgt r α c t l').2 ≤ X
  way : ((∀ σ, s ≤ σ → σ < t → ¬ r.Looks σ l') ∧ plc r α c t l' = (b', X) ∧ tgt r α c t l' = (b', X)) ∨ JammedOldUnder b' X (tgt r α c t l')

theorem relapseRace_quiet (D : Duo r α c e b b' l l') (h : plc r α c s l' = (b', X)) (h' : tgt r α c s l' = (b', X)) : RelapseRaceQuiet r α c b' l' X s s :=
  ⟨by unfold RelapseBandOff; rw [h, h']; exact ⟨(offs_base D.b0').ge, (offs_base D.b0').ge⟩, by rw [h, h']; exact ⟨le_rfl, le_rfl⟩, .inl ⟨fun σ a1 a2 => absurd a1 (by omega), h, h'⟩⟩

/-- **A look at `(b', X)` without a good view and without a homecoming**: `l'` goes down its base column, or out on the level `X`. -/
theorem relapseRace_first (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hf : Fo r α c f) (pf : (plc r α c t f).2 = X) (h : plc r α c t l' = (b', X))
    (hT : Turn w.1.col (plc r α c t) l' (δ / α) (tgt r α c (t + 1) l')) : JammedOldUnder b' X (tgt r α c (t + 1) l') := by
  have D := O.duo
  have nw := O.no_wait ht
  have o : offs b' (plc r α c t l').1 = 0 := by rw [h]; exact offs_base D.b0'
  have y : (plc r α c t l').2 = X := by rw [h]
  have dp := D.step_pos
  by_cases no : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t l').2 ≤ (plc r α c t g).2 + 3 / 4
  · obtain ⟨h1, h2⟩ := jammedOld_drop D.n5 (D.lead' t) hT hH nw hS dp o (D.inner t hf) (by rw [pf, y]) no
    rw [y, pf] at h2
    have lt : (tgt r α c (t + 1) l').2 < X := by rcases h2 with h2 | h2 <;> linarith
    exact ⟨by rw [h1, o], lt.le, fun _ => lt⟩
  push Not at no
  obtain ⟨g, hg, lt⟩ := no
  obtain ⟨β, b0, -, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' hT hH nw hS hg lt (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos dp 2]
  have o' : 0 < offs b' (tgt r α c (t + 1) l').1 := by rw [h1, o]; linarith
  exact ⟨o'.le, by rw [h2, y], fun k => absurd k o'.ne'⟩

/-- One event without a homecoming and without a good view of `l'`: it stays so.  A bad look at `(b', X)` sends `l'` down, or out on the level `X`. -/
theorem RelapseRaceQuiet.next (S : RelapseRaceQuiet r α c b' l' X s t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l')
    (hf : Fo r α c f) (pf : (plc r α c t f).2 = X) : RelapseRaceQuiet r α c b' l' X s (t + 1) := by
  have D := O.duo
  refine ⟨S.off.next D hH bl, ?_, ?_⟩
  · obtain ⟨u1, u2⟩ := S.low
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]; exact ⟨u1, (D.bad_mono hl ⟨hH, bl hl⟩).2.trans u1⟩
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · rcases S.way with ⟨no, h1, h2⟩ | h
    · by_cases hl : r.Looks t l'
      swap
      · refine .inl ⟨fun σ a1 a2 => ?_, ?_, e2.trans h2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a | rfl
          exacts [no σ a1 a, hl]
        · rw [e1, h1, h2]; exact mix_self _ _
      · obtain ⟨j1, j2, j3⟩ := D.look hl
        exact .inr (relapseRace_first O ht hH (bl hl) hf pf h1 j3)
    · rw [e2]; exact .inr h
  rcases S.way with ⟨-, h1, -⟩ | h
  · exact .inr (relapseRace_first O ht hH (bl hl) hf pf h1 hT)
  right
  rw [e0] at h
  obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, bl hl⟩
  have k0 : 0 ≤ min (2 / 5) (offs b' (plc r α c t l').1) := le_min (by norm_num) h.1
  refine ⟨k0.trans k1, k2.trans h.2.1, fun o => k2.trans_lt (h.2.2 ?_)⟩
  by_contra k
  have := lt_min (show (0 : ℝ) < 2 / 5 by norm_num) (lt_of_le_of_ne h.1 (Ne.symm k))
  linarith

/-- **A good view of a service of level `X` of such a leader is its first look since `s`**, and it stands exactly at `(b', X)`. -/
theorem RelapseRaceQuiet.first (S : RelapseRaceQuiet r α c b' l' X s t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X) :
    (∀ σ, s ≤ σ → σ < t → ¬ r.Looks σ l') ∧ plc r α c t l' = (b', X) := by
  rcases S.way with ⟨no, h, -⟩ | h
  · exact ⟨no, h⟩
  exfalso
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' S.off.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) home').1
  rw [(D.look hl).1] at h
  exact (h.2.2 o).ne top

/-! ## 3. `d` goes up while the other leader is anywhere -/

/-- **`d`, of the half of `l'`, is not under `X` and has its target above `X`** (`z` as long as it is at `X`); the others of this half rest on `X`, and one of them has another colour than `d`; no other follower and no leader is above `X`, place and target;
and `l'` has had no good view since `s`.  Nothing is asked of the abscissa of `l`: it may be inside, on a signal. -/
structure RelapseRaceHold (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (z : ℝ × ℝ) (s t : ℕ) : Prop where
  foll : InHalf r α c b' d
  up : X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  old : (plc r α c t d).2 = X → tgt r α c t d = z
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  le : ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X
  hue : RelapseBandHue r α c b' d
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  quiet : RelapseRaceQuiet r α c b' l' X s t

/-- Once `d` is above `X`, this is `RelapseBandFly`. -/
theorem RelapseRaceHold.fly (S : RelapseRaceHold r α c b' l l' X d z s t) (h : X < (plc r α c t d).2) : RelapseBandFly r α c b b' e l l' X d t := ⟨S.foll, ⟨h, S.up.2⟩, S.half, .inr ⟨S.le, S.hue⟩, S.lead, S.quiet.off⟩

theorem RelapseRaceHold.no_home (S : RelapseRaceHold r α c b' l l' X d z s t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  have h3 := hH.2.1 b' l' (D.lead' t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.lead.1]) (by linarith [h3.1.1, h3.2, S.quiet.low.1]) h

/-- No reading of a final phase (as `RelapseEventRise.no_final`). -/
theorem RelapseRaceHold.no_final (S : RelapseRaceHold r α c b' l l' X d z s t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  obtain ⟨f, hf, fd, nc⟩ := S.hue
  obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll.1
  have h1 := abs_le.1 (near_final D hp hF S.foll.1)
  have h2 := abs_le.1 (near_final D hp hF hg)
  have h3 := abs_le.1 (near_final D hp hF hf.1)
  have h4 : rowOf w.1.col Z g = rowOf w.1.col Z d := by unfold rowOf; rw [cg]
  rw [(S.half f hf fd).1] at h3
  rw [h4] at h2
  have h5 := (S.le g hg gd).1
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

/-- **A good view of a leader is a service of level `X`** (as `RelapseEventRise.level`). -/
theorem RelapseRaceHold.level (S : RelapseRaceHold r α c b' l l' X d z s t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.quiet.off.1).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  swap
  · exact (S.no_final D A hp hF).elim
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
  exact ⟨a, ha, hI⟩

/-- **One event, without a good view of `l'`**: it lasts, whatever `l` does. -/
theorem RelapseRaceHold.next (S : RelapseRaceHold r α c b' l l' X d z s t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : RelapseRaceHold r α c b' l l' X d z s (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A S.quiet.off.1 (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  obtain ⟨f₀, hf₀, fd₀, -⟩ := third_in D.symm n8 d d
  have dd : (X ≤ (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) ∧ ((plc r α c (t + 1) d).2 = X → tgt r α c (t + 1) d = z) := by
    by_cases lt : X < (plc r α c t d).2
    · obtain ⟨h1, h2⟩ := relapseBand_above_next O ht n8 A S.foll S.half S.lead.1 S.quiet.off.1 hH ⟨lt, S.up.2⟩
      exact ⟨⟨h1.le, h2⟩, fun h => absurd h h1.ne'⟩
    have p : (plc r α c t d).2 = X := le_antisymm (not_lt.1 lt) S.up.1
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
    · have e3 : (plc r α c (t + 1) d).2 = X + γ * ((tgt r α c t d).2 - X) := by rw [e1, ← p]; rfl
      rw [e2, e3]
      exact ⟨⟨by linarith [mul_nonneg b0 (sub_nonneg.2 S.up.2.le)], S.up.2⟩, fun _ => S.old p⟩
    · have h := S.up.2
      rw [e0, p] at h; exact (lt_irrefl _ h).elim
  refine ⟨S.foll, dd.1, dd.2, fun f hf fd => rest_next D (S.half f hf fd) fun hl => ?_, fun f hf fd => ?_, S.hue, ?_, S.quiet.next O ht hH bl hf₀.1 (S.half f₀ hf₀ fd₀).1⟩
  · rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  · obtain ⟨u1, u2⟩ := S.le f hf fd
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases look hf hl with h | ⟨m, m0, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact u1
      · linarith [relapseIn_int m0 h u1, (abs_le.1 h').2]
      · exact h.trans u1
  · obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have tm := SevenLastMono.team_in D z z'
        obtain ⟨a, -, hI⟩ := S.level D n8 A (D.lead t) hS
        obtain ⟨Sv, -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fun ⟨_, _, _, hF⟩ => S.no_final D A (D.lead t) hF
        obtain ⟨f, hf, ho, -, s', -, -, s0, s1, -, ey, -⟩ := Sv.lead b l (D.lead t)
        have hf0 : Fo r α c f := D.inner 0 (inner_of tm hf)
        have h := (sig_facts (H := X) D (f := f) ⟨hf0, by rwa [D.column t hf0] at ho⟩).2.1
        rw [Function.update_self, sig_eq D hf0] at ey
        rw [ey]
        show X + s' * (_ - X) ≤ X
        nlinarith
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans u1

/-- **The race, at `t`**: `l'` looks for the first time since `s`, exactly at `(b', X)`, with a good view, a service of level `X`, while `d` is still at `X` with its old target `z`; the others of the half of `l'` rest on `X`, and no other follower and no leader is above `X`, place and target. -/
structure RelapseRaceBoth (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (z : ℝ × ℝ) (s t : ℕ) : Prop where
  look : r.Looks t l'
  good : Snd w.1.col (plc r α c t) l'
  serve : ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X
  spot : plc r α c t l' = (b', X)
  first : ∀ σ, s ≤ σ → σ < t → ¬ r.Looks σ l'
  wait : (plc r α c t d).2 = X ∧ tgt r α c t d = z

/-- **`RelapseRaceHold`: over in time, or the race**, whatever `l` does. -/
theorem relapseRace_hold_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseRaceHold r α c b' l l' X d z s v) (hE : r.EpochsBetween (jammedOldBlind J N) v T) :
    ∃ τ, v ≤ τ ∧ τ ≤ T ∧ RelapseRaceHold r α c b' l l' X d z s τ ∧ RelapseRaceBoth r α c b' l l' X d z s τ := by
  have D := O.duo
  by_contra no
  have bl : ∀ τ, v ≤ τ → τ ≤ T → RelapseRaceHold r α c b' l l' X d z s τ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 K hl hS => by
    obtain ⟨a, ha, hI⟩ := K.level D n8 A (D.lead' τ) hS
    obtain ⟨k1, k2⟩ := K.quiet.first D hl hS hI
    have p : (plc r α c τ d).2 = X := le_antisymm (not_lt.1 fun k => (K.fly (b := b) (e := e) k).blind D n8 A hu (D.lead' τ) hS) K.up.1
    exact no ⟨τ, h1, h2, K, hl, hS, ⟨a, ha, hI⟩, k2, k1, p, K.old p⟩
  have run : ∀ τ, v ≤ τ → τ ≤ T → RelapseRaceHold r α c b' l l' X d z s τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next O (by omega) n8 A (bl τ h1 (by omega) (ih (by omega)))
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).no_home D n8) (fun τ h1 h2 => bl τ h1 h2 (run τ h1 h2)) (fun τ h1 h2 => (run τ h1 h2).half f hf fd) hE

/-! ## 4. From a `Jammed` state to the race -/

/-- The epochs of `relapseRace_only`. -/
def relapseRaceEpochs (J N : ℕ) : ℕ := relapseRaceGoodEpochs J N + jammedOldBlind J N

/-- **`n ≥ 10`, `Jammed`, `d` of the half of `l` is the only follower off `X`, at `X` with its target above `X`, and another follower of this half has another colour; `l` has its target at `(b, X)`, and the target of `l'` is on its base column, at any height: over in time, or the race**: the first look of `l` is a good view while `d` is still at `X`. -/
theorem relapseRace_only (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p₀ : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (hq : RelapseBandHue r α c b d) (tl : tgt r α c s l = (b, X)) (aim : (tgt r α c s l').1 = b') (hE : r.EpochsBetween (relapseRaceEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ RelapseRaceBoth r α c b l' l X d (tgt r α c s d) s τ := by
  have D := O.duo
  have n8 : 8 ≤ w.1.n := by omega
  have R := h.jarred.ajar.rejoin
  have A := R.apart
  have hu := R.hues
  have lead : (plc r α c s l).2 ≤ X ∧ (tgt r α c s l).2 ≤ X := by rw [R.ends.1, tl]; exact ⟨le_rfl, le_rfl⟩
  have K₀ : RelapseEventKept r α c b b' e l X d s := by
    refine ⟨hd, n10, ?_⟩
    have half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X s f := fun f hf fd => rest f hf.1 fd
    by_cases hq' : RelapseBandHue r α c b' d
    · exact .inr ⟨hd, n10, half, ⟨p₀.ge, up⟩, ⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, hq', lead⟩
    · exact .inl ⟨half, .inr n10, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, .inl (relapseBand_hue D n8 A hu hq')⟩, lead⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨v, v1, v2, E, hl', pv, hS', -, -⟩ := relapseRace_good (O.mono hT) n8 hB hN hJ A hu K₀ (.inr ⟨p₀.ge, up⟩) (by rw [R.ends.2]) aim (relapseUp_jammed_out D h) E₁
  by_contra no
  -- a good view of `l` up to `v` is the race
  have bl : ∀ t, s ≤ t → t ≤ v → (X ≤ (plc r α c t d).2 ∧ ((plc r α c t d).2 = X → tgt r α c t d = tgt r α c s d)) → RelapseRaceQuiet r α c b l X s t → r.Looks t l → ¬ Snd w.1.col (plc r α c t) l := by
    intro t h1 h2 U Q hl hS
    obtain ⟨K, o⟩ := E.kept t h1 h2
    obtain ⟨-, a, ha, hI⟩ := relapseRace_level K D n8 A hu o.1 (D.lead t) hS
    obtain ⟨k1, k2⟩ := Q.first D.symm hl hS hI
    obtain ⟨z, z'⟩ := in_of_snd D hS
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of (SevenLastMono.team_in D z z') (D.lead t) hI
    have p : (plc r α c t d).2 = X := by
      refine le_antisymm ?_ U.1
      rcases (Sv.foll d (D.inner t hd.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
      · exact h.le
      · have := rowOf_le w.1.col X d; linarith
      · exact h
    exact no ⟨t, h1, h2.trans (v2.trans hT), hl, hS, ⟨a, ha, hI⟩, k2, k1, p, U.2 p⟩
  have run : ∀ t, s ≤ t → t ≤ v → (∀ f, InHalf r α c b f → f ≠ d → At r α c X t f) ∧ ((X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2) ∧ ((plc r α c t d).2 = X → tgt r α c t d = tgt r α c s d)) ∧ RelapseRaceQuiet r α c b l X s t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨fun f hf fd => rest f hf.1 fd, ⟨⟨p₀.ge, up⟩, fun _ => rfl⟩, relapseRace_quiet D.symm R.ends.1 tl⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨F, ⟨U, U'⟩, Q⟩ := ih (by omega)
      obtain ⟨c1, -⟩ := E.calm t h1 (by omega)
      obtain ⟨K, o⟩ := E.kept t h1 (by omega)
      obtain ⟨f₀, hf₀, fd₀, -⟩ := third_in D n8 d d
      have ht : t ≤ T := by omega
      refine ⟨fun f hf fd => rest_next D (F f hf fd) fun hl => relapseRace_still O ht n8 A Q.off.1 o.1 (fun f hf fd => (K.half f hf fd).1) c1 hf.1 (F f hf fd).1 hl, ?_, Q.next O.symm ht c1 (bl t h1 (by omega) ⟨U.1, U'⟩ Q) hf₀.1 (F f₀ hf₀ fd₀).1⟩
      obtain ⟨k1, k2⟩ := relapseEvent_up_next O ht n8 A hd K.half K.lead.1 o.1 c1 hf₀ fd₀ (F f₀ hf₀ fd₀).1 U
      refine ⟨k1, fun h => ?_⟩
      have p : (plc r α c t d).2 = X := le_antisymm (not_lt.1 fun k => (k2 k).ne' h) U.1
      rcases D.one t d with ⟨γ, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
      · rw [e2]; exact U' p
      · have h := U.2
        rw [e0, p] at h; exact (lt_irrefl _ h).elim
  obtain ⟨F, ⟨U, U'⟩, Q⟩ := run v v1 le_rfl
  obtain ⟨K, -⟩ := E.kept v v1 le_rfl
  have low' : (plc r α c v l').2 ≤ X ∧ (tgt r α c v l').2 ≤ X := by rw [(D.look hl').1, pv]; exact ⟨le_rfl, le_rfl⟩
  have H : RelapseRaceHold r α c b l' l X d (tgt r α c s d) s v := by
    refine ⟨hd, U, U', F, fun f hf fd => ?_, hq, low', Q⟩
    have h : At r α c X v f := (half_or D hf).elim (fun k => F f k fd) fun k => K.half f k fd
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨τ, t1, t2, -, B'⟩ := relapseRace_hold_ends O.symm n8 hB.symm hN hJ (apart_symm A) hu H (epochs_earlier v2 E₂)
  exact no ⟨τ, v1.trans t1, t2, B'⟩

/-- **The race comes in the first epoch.** -/
theorem RelapseRaceBoth.soon (S : RelapseRaceBoth r α c b' l l' X d z s t) (D : Duo r α c e b b' l l') (E : r.Epoch s u) : t < u := by
  obtain ⟨q, q1, q2, hl, -⟩ := SevenLooseCut.next_look D E l'
  by_contra h
  exact S.first q q1 (by omega) hl

/-- **If the first look of `l` from `s` on is no good view, the run is over in time**, whatever `l'` sees, at any height of its target on its base column. -/
theorem relapseRace_first_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p₀ : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (hq : RelapseBandHue r α c b d) (tl : tgt r α c s l = (b, X)) (aim : (tgt r α c s l').1 = b') (sq : s ≤ q) (hl : r.Looks q l) (first : ∀ σ, s ≤ σ → σ < q → ¬ r.Looks σ l) (bad : ¬ Snd w.1.col (plc r α c q) l)
    (hE : r.EpochsBetween (relapseRaceEpochs J N) s T) : False := by
  obtain ⟨τ, h1, -, R⟩ := relapseRace_only O n10 hB hN hJ h hd rest p₀ up hq tl aim hE
  rcases lt_trichotomy τ q with k | rfl | k
  · exact first τ h1 k R.look
  · exact bad R.good
  · exact R.first q sq k hl

/-- **If `d` leaves `X` before the first look of `l`, the run is over in time.** -/
theorem relapseRace_late_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hd : InHalf r α c b d) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f) (p₀ : (plc r α c s d).2 = X) (up : X < (tgt r α c s d).2)
    (hq : RelapseBandHue r α c b d) (tl : tgt r α c s l = (b, X)) (aim : (tgt r α c s l').1 = b') (sq : s ≤ q) (hl : r.Looks q l) (first : ∀ σ, s ≤ σ → σ < q → ¬ r.Looks σ l) (off : (plc r α c q d).2 ≠ X)
    (hE : r.EpochsBetween (relapseRaceEpochs J N) s T) : False := by
  obtain ⟨τ, h1, -, R⟩ := relapseRace_only O n10 hB hN hJ h hd rest p₀ up hq tl aim hE
  rcases lt_trichotomy τ q with k | rfl | k
  · exact first τ h1 k R.look
  · exact off R.wait.1
  · exact R.first q sq k hl

end SevenLastHomeOutRelapseRace

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
