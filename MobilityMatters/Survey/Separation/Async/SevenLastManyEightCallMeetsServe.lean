module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsDrop

/-!
# Even teams, C1 with three or more colours: after `CallMeetsHeld` the service goes on

Hub task 8107, after 8085 (`SevenLastManyEightCallMeetsDrop.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task, in full, with the exception `CallMeetsLeftDrop` and without it.  Items (2), (3) and (4) are open.**

## The result, inside `Cast`

`Ξ` is the common height, `l`, `l'` lead the halves of `b`, `b'`, and `g`, the nearest follower of the half of `b`, was called first.

**While another follower than `g` rests at `Ξ` and `g` is, with its target, on its row or lower, the start does not stay open** (`callMeetsServe_ends`), whatever the places and targets of the two leaders are and however many followers are under way; `g` must not read a pattern of the final phase
while both leaders are exactly on their base columns (`CallMeetsServeReads`).  So after `CallMeetsHeld` the start is over in time, or at one time

1. **nobody but `g` rests at `Ξ` any more** (`CallMeetsServeNone`), and `CallMeetsLeftCore`, or after the exception `CallMeetsDropCore`, still holds; then all followers but at most one of each half (after the exception: two of that of `b'`) are, with their targets, on their rows or lower; or
2. only after the exception: `CallMeetsServeReads` holds, and with it the one pattern of `CallMeetsDropFits` of task 8085.

The argument starts at the coincidence, so in the residual `CallMeetsHeld` and `CallMeetsColumn` need no case of their own any more (`callMeetsServe_exact`).

## Why

* **Nobody is called lower than its row** (`callMeetsServe_tail`): one epoch later it would be under its row, no service would fit the view of a leader, and the start would be over by `CallMeetsKept.ends` (task 8043).  So a follower on its row stays there.
* **A bad look** (`callMeetsServe_bad`) sends a leader level and outwards, by `δ/α` or to `2/5` outside; or it is gone: outside its base column, or more than `1/3` under `Ξ`.  A leader that is gone has no good view any more, and the start is over (`CallMeetsServeGone.ends`).
  So every leader has a good look within `N + 1` epochs (`callMeetsServe_sees`).
* **A good look** (`callMeetsServe_good`) fits only the service of the level `Ξ` and puts the leader on the ray from `(b, Ξ)` to the signal point for one follower, the nearer ones being on their rows.
* **The count** (`callMeetsServe_farther`, `CallMeetsServeWay.next`, `CallMeetsServeRay.bad`): after a bad look the leader is farther out at the same height, and the next ray that it meets belongs to a strictly farther follower.  So it leaves its ray by a bad look at most `n` times.
* **Two epochs on the rays** (`CallMeetsServeRay.full`): the calls from before are over after one epoch, and at the next good look every follower is at `Ξ`, on its row, or on its way with its leader at rest on its signal point.  If this holds in both halves, the state is clean
  (`CallMeetsServeFull.over`), and the start is over.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".
*Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F` (in the joins).  *Off* is
`V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Base* is `K : CallMeetsLeftBase`, *Ex* is `ex : CallMeetsLeftEx` (another follower than `g` rests at `Ξ`).  *Win* is `W : CallMeetsServeWin` (Base, Ex, not `CallMeetsServeReads`,
and the floor `Ξ - 2κ - 1`), at all times from `s` to `T` if a stretch is meant.  *Tail* is `U : CallMeetsServeTail` (all targets are on the rows or higher).  *Top* is `P : CallMeetsServeTop` for `l`; *Floor* is the floor for all followers.  *Hues* is `hu` (two followers have different colours).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsServe_ends`** | Open, Eight, Low, Sizes, Hues, Top at `s`, Win from `s` to `T`, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: impossible, so the start is over |
| **`callMeetsServe_held`** | `A : CallMeetsHeld`, `K : CallMeetsLeftCore` at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: 1 above (item 1 of the task, without the exception) |
| **`callMeetsServe_heldDrop`** | `A : CallMeetsHeld`, `K : CallMeetsDropCore` at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: 1 or 2 above (item 1 of the task, with the exception) |
| **`callMeetsServe_core`**, **`callMeetsServe_dropCore`** | `K` (`CallMeetsLeftCore`; `CallMeetsDropCore`), Top, `F` (Floor) at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: the same without `CallMeetsHeld` |
| **`CallMeetsServeNone.two`**, **`CallMeetsServeNone.three`** | `Z : CallMeetsServeNone`, `K` (`CallMeetsLeftCore`; `CallMeetsDropCore`), Duo | PROVED here, one state: all followers but at most two (three) are, with their targets, on their rows or lower |
| `CallMeetsServeNone.done` | `Z`, Base, `hf` (a follower), `h` (it is calm) | PROVED here, one state |
| `callMeetsServe_last` | Open, Eight, Low, Sizes, Hues, `base`, `step` (`I` gives Base, and an event keeps it under Ex if `g` keeps its target while both leaders are on their base columns), `i0` (`I` at `s`), Top, `F` (Floor) at `s`, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: `CallMeetsServeNone`, or Ex with `CallMeetsServeReads`, at a time with `I` |
| **`callMeetsServe_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T₀` and `callMeetsServeEpochs` from `T₀` to `T` | PROVED here, over time: `CallMeetsServeAfter` |
| **`callMeetsServe_all`** | Open, Eight, Low, Sizes, Cast, Off at `v`, the same epochs | PROVED here, over time: `CallMeetsServeAll`, for either leader |
| **`callMeetsServe_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callMeetsServeJoin` epochs from `v` | PROVED here, over time: over, or `CallMeetsServeRest` |
| **`callMeetsServe_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsServeRest` are OPEN |
| **`CallMeetsServeRest.old`**, `CallMeetsServeAll.old`, `CallMeetsServeAfter.old` | `h` (the new residual, the new conditions) | PROVED here: containment in those of task 8085 |
| `callMeetsServe_count` | Open, Eight, Low, Sizes, Hues, `darkEpochs` epochs from `T'` to `T`; Win, Tail from `s`, `CallMeetsServeWay` for `l'` with `M` and for `l` with `M'`, `2n + 1 ≤ M + M' + K`, `K + 1` rounds from `s` to `T'` | PROVED here, over time: impossible |
| `callMeetsServe_round` | Open, Eight, Low, Sizes, Hues, `darkEpochs` epochs from `T'`, Win, Tail, `Q`, `Q'` (`CallMeetsServeWay` for `l'` and `l`) at `s`, one round from `s` to `v`, `vT : v ≤ T'` | PROVED here, over time: both counts are at most `n`, and one goes up |
| `callMeetsServe_tail` | Open, Low, Sizes, Win from `s` to `T`, Top at `s`, `st : s ≤ t`, `1 + darkEpochs` epochs from `t` | PROVED here, over time: Tail at `t` |
| `callMeetsServe_sees` | Open, Eight, Low, Sizes, Win from `s` to `T`, `N + 1` epochs from `s` to `u`, `darkEpochs` from `u` | PROVED here, over time: `l'` has a good look before `u` |
| `CallMeetsServeGone.ends` | `G : CallMeetsServeGone` at `s`, Open, Eight, Low, Sizes, Win from `s` to `T`, `darkEpochs` epochs from `s` | PROVED here, over time: impossible |
| `CallMeetsServeRay.phase` | `R : CallMeetsServeRay` at `s`, Open, Eight, Win, Tail from `s` to `v`, `vT : v ≤ T`, `su : s ≤ u`, two epochs from `u` to `v` | PROVED here, over time: the count is higher, or `CallMeetsServeFull` |
| `CallMeetsServeRay.full` | `R : CallMeetsServeRay` at `s`, Open, Eight, Win, Tail from `s` to `v`, `hB` (no bad look of `l'`), `vT : v ≤ T`, `E`, `E'` (two epochs) | PROVED here, over time: `CallMeetsServeFull` |
| `CallMeetsServeFull.over` | `F`, `F'` (`CallMeetsServeFull` for both halves), Duo, Base, Tail, Hues at `t` | PROVED here, one state: clean, so `Over` |
| `CallMeetsServeFull.next`, `CallMeetsServeSits.next` | the condition (`F`; `S`) at `t`, Open, Now, Eight, Win, Tail at `t` and `t + 1`, `hB` (no bad look of `l'` at `t`); for `Sits` in its place `hf` (a follower of the half) and `R`, `R'` (`CallMeetsServeRay` at `t` and `t + 1`) | PROVED here, one event |
| `CallMeetsServeWay.next`, `CallMeetsServeRay.bad` | the condition (`W`; `R`), Open, Now, Base, Ex; Tail for the first, `hB` (a bad look) for the second | PROVED here, one event: the count stays; it goes up |
| `CallMeetsServeRay.next` | `R`, Duo, Base, Ex, Tail, `hB` (no bad look), `hd` (with the direction `d`: each follower of the half rests, or the leader does) | PROVED here, one event |
| `CallMeetsServeWay.good`, `callMeetsServe_good` | `W : CallMeetsServeWay` (the first only), Base, Duo, Ex, `hl` (a look of `l'`), `hS : Snd` (a good one) | PROVED here, one look |
| `callMeetsServe_bad` | Open, Now, Base, Ex, `hB : CallMeetsServeBad` | PROVED here, one look |
| `callMeetsServe_foll` | Base, Open, Now, Eight, `stay` (`g` keeps its target while both leaders are on their base columns), Ex, `hi` (a follower) | PROVED here, one event |
| `callMeetsServe_floor`, `CallMeetsServeTop.next` | Floor, Base, Open, Now, Eight, `stay`, Ex; Top, Duo, Base, Ex | PROVED here, one event |
| `CallMeetsServeGone.next`, `CallMeetsServeGone.blind` | `G`, Base, Ex, and Open, Now for the first, Duo for the second | PROVED here, one event; one state |
| `callMeetsServe_others` | Base, Duo, `yg : y ≠ g` | PROVED here, one state: `y` is not `CallMeetsTurned` |
| `callMeetsServe_calm` | Base, Duo, `no` (not `CallMeetsServeReads`), `base` (both leaders on their base columns) | PROVED here, one event: `g` keeps its target |
| `CallMeetsServeTail.rest`, `CallMeetsServeTail.on` | Tail, Duo, Base, `hf` (a follower), `on` (it is on its row) | PROVED here: it rests; it stays there |
| `CallMeetsServeRay.hold` | `R`, Duo, `hf` (a follower of the half), `hq` (a rank from `1` to `κ`), `h` (the leader is on the signal point for them) | PROVED here, one state |
| `callMeetsServe_level`, `callMeetsServe_reach` | `tm : Team`, `n` even, `hI`, `lv`, `hc` (a view of a service of the level `Ξ`), `hp` (a leader); for the first also Eight, `cf`, `hi`, `o`, `k1`, `k2`, `h1`, `h2` (the leader is on a signal point for `i` for the level `Y`, for which the other followers of the half are good) | PROVED here, one state |
| `callMeetsServe_farther`, `callMeetsServe_one` | Duo, `hf`, `hk` (two followers of the half), shares `≥ 0`, two points of their rays (`lev`, `out`: one height, one farther out; `h`: they are one, `hq` a rank) | PROVED here |
| `callMeetsServe_near`, `callMeetsServe_rank_lt`, `callMeetsServe_rank_le`, `callMeetsServe_rk`, `callMeetsServe_hues`, `callMeetsServe_top`, `callMeetsServe_more`, `CallMeetsServeRay.weak` | as in their statements | PROVED here: small facts on ranks, colours, epochs |
| `CallMeetsServeReads`, `CallMeetsServeWin`, `CallMeetsServeSig`, `callMeetsServeRank`, `CallMeetsServeRay`, `CallMeetsServeOff`, `CallMeetsServeGone`, `CallMeetsServeWay`, `CallMeetsServeBad`, `CallMeetsServeTail`, `CallMeetsServeSits`, `CallMeetsServeFull`, `CallMeetsServeTop`, `CallMeetsServeNone`, `CallMeetsServeState`, `CallMeetsServeAfter`, `CallMeetsServeAll`, `CallMeetsServeRest`, `callMeetsServeRound`, `callMeetsServeEpochs`, `callMeetsServeJoin` | | DEFINED |
| What follows `CallMeetsServeNone`; `CallMeetsServed` with `CallMeetsKept` is a case of it (item 2 of the task) | | OPEN |
| `CallMeetsServeReads` with `CallMeetsDropFits`: impossible in an open start, over in time, or an admitted run has it (item 3 of the task) | | OPEN |
| An admitted run that reaches the exact hit, or that none does (item 4 of the task) | | OPEN |
| `CallMeetsServeRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches the exact hit, the coincidence, the exception, `CallMeetsServeState` or `CallMeetsServeRest` is given in Lean, and none is known to us; no run was searched and nothing was simulated.  So it is **not** proved that the new residual is strictly smaller on the states that runs
reach.  Every row marked PROVED is a proof; there is no computation in this file.  `CallMeetsServeAfter` speaks of three times: the coincidence `u`, a time for the states of task 8085, and a time for `CallMeetsServeState`; the last two are not ordered.

## Not covered here

* **What follows `CallMeetsServeNone`** (item 2 of the task), with the exception or without it: nobody but `g` rests at `Ξ`, some followers may still be under way, and `g` may go on under its row.  The proof here does not reach it: that a view fits only the level `Ξ` rests on the follower that waits there.
  Without it a pattern of the final phase, or of another level, may fit; and a leader under `Ξ - 1/3` may have a good view again.
* **`CallMeetsServeReads` with `CallMeetsDropFits`** (item 3 of the task), only after the exception: what `g` does then, whether an admitted run has it, and whether an admitted run has the exception `CallMeetsLeftDrop` at the coincidence at all.
* **An admitted run** that reaches the exact hit, or a proof that none does (item 4 of the task).
* **`CallMeetsServeRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit
  `CallMeetsServeAfter` holds, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then `CallMeetsServeState` comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in tasks 8023, 8043, 8065 and 8085;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **`CallMeetsServeAll` speaks of times after `v`**, up to `T`, not of the state at `v`.  Each of the states, and the exception, is a condition on one time.  Cases 3 and 4 of the residual speak, as in task 7892, also of a later time up to `T`.
* So `callMeetsServe_over_or` and `callMeetsServe_over_or_never` keep an alternative.  They need more epochs than those of task 8085: `callMeetsServeJoin`, which is `callMeetsJoin` with `J` larger by `callMeetsServeEpochs`, which is `(2n + 2)(2N + 4) + 1 + darkEpochs`.
* `CallMeetsServeRest` does not repeat the conditions of `OldLoose` on times after `t`.
* Items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsServeJoin` epochs left before `T`: `callMeetsServe_over_or_never` says nothing about it.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.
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

namespace SevenLastManyEightCallMeetsServe

open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le Foe Kin)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay
open SevenLastManyEightCallRest
open SevenLastManyEightCallLast
open SevenLastManyEightCallHit
open SevenLastManyEightCallHitLeft
open SevenLastManyEightCallMeets
open SevenLastManyEightCallMeetsLeft
open SevenLastManyEightCallMeetsDrop
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightMove (shown_eq)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k p y z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v M : ℕ} {O : Finset (Fin w.1.n)}

/-! ## 1. One look of a follower -/

/-- **A service of the level `Ξ`** in a view: every leader is at most `1/3` under `Ξ`. -/
theorem callMeetsServe_reach (tm : Team (plc r α c t) w.1.col e) (ho : ¬ Odd w.1.n) {cc : Fin w.1.n → Fin w.1.m} {X V : ℝ} (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) (lv : X + V = Ξ) (hc : ∀ j, cc j ∈ palette w.1.col)
    (hp : Leads (plc r α c t) β p) : Ξ - 1 / 3 ≤ (plc r α c t p).2 := by
  rcases callHitLeft_reach hp hI lv with h | ⟨j, s, ⟨hj, oj⟩, ⟨s0, s1⟩, h, -⟩
  · rw [h]; show Ξ - 1 / 3 ≤ Ξ; linarith
  · have pj := sig_point (Ξ := Ξ) tm.n5 ho hp.1 (tm.onCol hj) oj hj (rk_pos (hc j)) (rk_le (palette w.1.col) (cc j))
    rw [h]; exact pj.2.2.1.trans (callMeetsLeft_ray s0 s1 pj.2.1.le).1

/-- **What a service of the level `Ξ` asks, in the view of any robot `i`**, for a leader `p` that stands on a signal point for `i`, for some level `Y`, all other followers of its half being good for `Y`: `Y = Ξ`.  Without the condition `Ξ ≤ Y` of `callMeetsLeft_level`. -/
theorem callMeetsServe_level (tm : Team (plc r α c t) w.1.col e) (ho : ¬ Odd w.1.n) (n8 : 8 ≤ w.1.n) {i : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {X V Y : ℝ} {k : ℕ} (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) (lv : X + V = Ξ)
    (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) (hp : Leads (plc r α c t) β p) (hi : Foll w.1.n (plc r α c t i).1) (o : Own β (plc r α c t i).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (h1 : plc r α c t p = sig w.1.n (palette w.1.col).card β Y (plc r α c t i).1 k)
    (h2 : ∀ j, Foll w.1.n (plc r α c t j).1 → Own β (plc r α c t j).1 → j ≠ i → (plc r α c t j).2 = Y ∨ (plc r α c t j).2 = rowOf w.1.col Y j) : Y = Ξ := by
  rcases le_or_gt Ξ Y with h3 | lt
  · exact callMeetsLeft_level tm ho n8 hI lv hc cf hp hi o k1 k2 h1 h2 h3
  have n5 := tm.n5
  have pt := sig_point (Ξ := Y) n5 ho hp.1 (tm.onCol hi) o hi k1 k2
  rw [← h1] at pt
  have lo := callMeetsServe_reach tm ho hI lv hc hp
  exfalso
  obtain ⟨m, -, -, mi, -, ⟨hm, om⟩, -⟩ := others_of tm ho n8 hp.1 i
  have ry : rowOf w.1.col Ξ m ≤ Ξ - 3 / 2 := SevenLastManyEightRest.row_low Ξ m
  have eR : ∀ Z, rowOf w.1.col Z m = Z - ((rk (palette w.1.col) (w.1.col m) : ℝ) + 1 / 2) := fun _ => rfl
  have two := h2 m hm om mi
  rw [eR] at ry two
  rcases hI.2.1 _ (Shown.mem m) hm with (h | h) | ⟨b₁, hb₁, o₁, -, q, hq, wq, e1⟩
  · have h : (plc r α c t m).2 - V = X := h
    rcases two with h' | h' <;> linarith
  · have h : (plc r α c t m).2 - V = X - ((rk (palette w.1.col) (cc m) : ℝ) + 1 / 2) := h
    rw [cf m mi hm] at h
    rcases two with h' | h' <;> linarith
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    obtain rfl := own_unique hp.1 hb₁ (tm.onCol hm) om o₁
    obtain rfl : j = p := tm.lead_one ⟨hb₁, wq⟩ hp
    have e2 : plc r α c t j = sig w.1.n (palette w.1.col).card β Ξ (plc r α c t m).1 (rk (palette w.1.col) (w.1.col m)) := by
      have x1 : (plc r α c t j).1 = (sig w.1.n (palette w.1.col).card β X (plc r α c t m).1 (rk (palette w.1.col) (cc m))).1 := (Prod.ext_iff.1 e1).1
      have x2 : (plc r α c t j).2 - V = (sig w.1.n (palette w.1.col).card β X (plc r α c t m).1 (rk (palette w.1.col) (cc m))).2 := (Prod.ext_iff.1 e1).2
      rw [cf m mi hm] at x1 x2
      refine Prod.ext x1 ?_
      unfold sig at x2 ⊢
      simp only at x2 ⊢
      linarith
    exact lt.ne (one_signal (x := plc r α c t) hp.1 (tm.onCol hi) (tm.onCol hm) o om hi hm k1 k2 (rk_pos (mem_palette _ _)) (rk_le _ _) (h1.symm.trans e2)).1

/-- **`g` rests and reads a pattern of the final phase, both leaders being exactly on their base columns**, a condition on the places and targets at `t`.  This is `CallMeetsTurned` without its heights. -/
def CallMeetsServeReads (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  tgt r α c t g = plc r α c t g ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ∃ d X, SevenLastFalls.Views w.1.col (plc r α c t) g d X

/-- **What holds in the stretch**, a condition on the places and targets at `t`: `CallMeetsLeftBase`, another follower than `g` rests at `Ξ`, `g` reads no pattern of the final phase, and no follower is, with its target, lower than `Ξ - 2κ - 1`. -/
structure CallMeetsServeWin (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop extends CallMeetsLeftBase r α c Ξ g t where
  ex : CallMeetsLeftEx r α c Ξ g t
  calm : ¬ CallMeetsServeReads r α c g t
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2

/-- `g` keeps its target while both leaders are on their base columns, if it reads no pattern of the final phase. -/
theorem callMeetsServe_calm (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l')
    (no : ¬ CallMeetsServeReads r α c g t) (base : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) : tgt r α c (t + 1) g = tgt r α c t g := by
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  have tm := team_le D fun β p hp => by rw [base β p hp, SevenOver.offs_self]
  rw [e0]
  exact (SevenLastFalls.look_read tm D.even (D.inner t K.inn).foll hT base).resolve_right fun ⟨d, X, V, _⟩ => no ⟨e0, base, d, X, V⟩

/-- **One event for a follower**, if `g` keeps its target while both leaders are on their base columns: it keeps its target; or it is called, not upwards and not lower than the lowest row for `Ξ`, from `Ξ` or lower, and the leader of its half stands on a signal point for it. -/
theorem callMeetsServe_foll (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n)
    (stay : (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) (ex : CallMeetsLeftEx r α c Ξ g t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i ∨ (Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∧ (i ≠ g →
      (∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 ∧ Ξ - 1 / 3 ≤ (plc r α c t p).2) ∧ ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k) := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  have fz := (D.inner t iz).foll
  have fg := (D.inner t K.inn).foll
  have home := K.no_home D ex
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastMono.out_stay Op ht hi' hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have low : tgt r α c (t + 1) i = plc r α c t i ∨ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 :=
    callMeets_called tm D.even (Op.no_wait ht) home fz hz.2 hi'.foll hT
  rcases low with h | base | low
  · exact .inl h
  · by_cases eg : i = g
    · subst eg
      exact .inl (by rw [← e0]; exact stay base)
    · exact .inl (callMeets_stay tm D.even fz hz.2 fg K.low.1 hi'.foll eg hT base)
  rcases SevenLastBadInside.gate tm (Op.no_wait ht) home hi'.foll hT with h | ⟨cc, hc, cf, X, hX⟩
  · exact .inl h
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) home hi'.foll hT with h | base | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · by_cases eg : i = g
    · subst eg
      exact .inl (by rw [← e0]; exact stay base)
    · exact .inl (callMeets_stay tm D.even fz hz.2 fg K.low.1 hi'.foll eg hT base)
  refine .inr ⟨low, fun eg => ?_⟩
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 fg K.low.1 hc (cf g (Ne.symm eg) fg) hX
  have eY := callMeetsServe_level tm D.even n8 hI lv hc cf hp hi'.foll o k1 k2 h1 h2
  subst eY
  exact ⟨fun β p hp => ⟨not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩, callMeetsServe_reach tm D.even hI lv hc hp⟩, β, p, k, ⟨hp, hi, by rw [← D.column t hi]; exact o⟩, ⟨k1, k2⟩, by rw [h1]; unfold CallMeetsLeftSig; rw [D.column t hi]⟩

/-! ## 2. The rays of a half -/

/-- The signal point for `f`, for its own colour. -/
def CallMeetsServeSig (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (f : Fin w.1.n) : ℝ × ℝ := CallMeetsLeftSig r α c β Ξ f (rk (palette w.1.col) (w.1.col f))

/-- The number of followers of the half of `β` that are not farther from the base than `f`. -/
def callMeetsServeRank (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (f : Fin w.1.n) : ℕ :=
  (Finset.univ.filter fun j => Mate r α c β j ∧ |(plc r α c 0 j).1 - β| ≤ |(plc r α c 0 f).1 - β|).card

theorem callMeetsServe_rk (f : Fin w.1.n) : 1 ≤ rk (palette w.1.col) (w.1.col f) ∧ rk (palette w.1.col) (w.1.col f) ≤ (palette w.1.col).card := ⟨rk_pos (mem_palette _ _), rk_le _ _⟩

theorem callMeetsServe_rank_le (f : Fin w.1.n) : callMeetsServeRank r α c β f ≤ w.1.n := (Finset.card_le_univ _).trans (by simp)

theorem callMeetsServe_rank_lt (hk : Mate r α c β k) (h : |(plc r α c 0 f).1 - β| < |(plc r α c 0 k).1 - β|) : callMeetsServeRank r α c β f < callMeetsServeRank r α c β k := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun h' => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hj.2.trans h.le⟩
  · have : k ∈ Finset.univ.filter fun j => Mate r α c β j ∧ |(plc r α c 0 j).1 - β| ≤ |(plc r α c 0 f).1 - β| := by
      rw [h']; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, le_rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact absurd h (not_lt.2 this.2)

/-- A follower with a smaller rank is nearer. -/
theorem callMeetsServe_near (h : callMeetsServeRank r α c β f < callMeetsServeRank r α c β k) : |(plc r α c 0 f).1 - β| < |(plc r α c 0 k).1 - β| := by
  by_contra h'
  refine absurd h (not_lt.2 (Finset.card_le_card fun j hj => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.trans (not_lt.1 h')⟩

/-- **Two rays of one half at one height**: the point farther out is on the ray for the follower that is strictly farther. -/
theorem callMeetsServe_farther (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hk : Mate r α c b' k) {s s' : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s')
    (lev : (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ f) s).2 = (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s').2)
    (out : offs b' (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ f) s).1 < offs b' (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s').1) :
    |(plc r α c 0 f).1 - b'| < |(plc r α c 0 k).1 - b'| ∧ 0 < s' := by
  rw [parted_offs_ray D.b0', parted_offs_ray D.b0'] at out
  have lev : Ξ + s * ((CallMeetsServeSig r α c b' Ξ f).2 - Ξ) = Ξ + s' * ((CallMeetsServeSig r α c b' Ξ k).2 - Ξ) := lev
  have pf := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll (callMeetsServe_rk f).1 (callMeetsServe_rk f).2
  have pk := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hk.1) hk.2 hk.1.foll (callMeetsServe_rk k).1 (callMeetsServe_rk k).2
  change offs b' (CallMeetsServeSig r α c b' Ξ f).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ f).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsServeSig r α c b' Ξ f).1) ^ 2 + (Ξ - (CallMeetsServeSig r α c b' Ξ f).2) ^ 2 = 1 / 9 at pf
  change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ k).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsServeSig r α c b' Ξ k).1) ^ 2 + (Ξ - (CallMeetsServeSig r α c b' Ξ k).2) ^ 2 = 1 / 9 at pk
  have far := callMeetsLeft_far (Ξ := Ξ) D hf hk (callMeetsServe_rk f) (callMeetsServe_rk k)
  change (CallMeetsServeSig r α c b' Ξ k).2 ≤ (CallMeetsServeSig r α c b' Ξ f).2 → _ at far
  by_cases same : |(plc r α c 0 f).1 - b'| = |(plc r α c 0 k).1 - b'|
  · obtain rfl := callMeetsLeft_same D hf hk same
    have : s = s' := by
      have h : (s - s') * ((CallMeetsServeSig r α c b' Ξ f).2 - Ξ) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h <;> linarith [pf.2.1]
    rw [this] at out; exact absurd out (lt_irrefl _)
  generalize CallMeetsServeSig r α c b' Ξ f = F at *
  generalize CallMeetsServeSig r α c b' Ξ k = K at *
  obtain ⟨f1, f2, -, f3⟩ := pf
  obtain ⟨k1, k2, -, k3⟩ := pk
  have s1 : 0 < s' := by
    rcases s0'.eq_or_lt with h | h
    · rw [← h] at lev out
      have h : s * (F.2 - Ξ) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h
      · rw [h] at out; simp at out
      · linarith
    · exact h
  refine ⟨lt_of_le_of_ne (not_lt.1 fun lt => ?_) same, s1⟩
  have hi : F.2 < K.2 := not_le.1 fun h => absurd (far h) (not_le.2 lt)
  have h1 : s * (Ξ - F.2) = s' * (Ξ - K.2) := by linarith
  have h2 : s ≤ s' := by
    by_contra h
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (sub_pos.2 f2), mul_pos s1 (sub_pos.2 hi)]
  have h3 : offs b' K.1 < offs b' F.1 := by
    by_contra h
    nlinarith [not_lt.1 h]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 k1.le), mul_nonneg s0 (sub_nonneg.2 h3.le)]

/-! ## 3. The looks of a leader -/

/-- **On a ray**: `p` is, with its target, on the way from `(β, Ξ)` to the signal point for `f`; inwards only if `f` is on its row; and off the base all nearer followers of its half are on their rows.  `M` counts: `f` has at least the rank `M`, and all followers of lower rank
are on their rows.  With `d` also: outwards only if `f` is not on its row. -/
def CallMeetsServeRay (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (d : Prop) (M t : ℕ) : Prop :=
  (∀ j, Mate r α c β j → callMeetsServeRank r α c β j < M → (plc r α c t j).2 = rowOf w.1.col Ξ j) ∧
  ∃ f s s', (Mate r α c β f ∧ M ≤ callMeetsServeRank r α c β f) ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧
    (plc r α c t p = onWay β Ξ (CallMeetsServeSig r α c β Ξ f) s ∧ tgt r α c t p = onWay β Ξ (CallMeetsServeSig r α c β Ξ f) s') ∧
    ((s' < s → (plc r α c t f).2 = rowOf w.1.col Ξ f) ∧ (d → s < s' → (plc r α c t f).2 ≠ rowOf w.1.col Ξ f)) ∧
    (0 < s ∨ 0 < s' → ∀ j, Mate r α c β j → |(plc r α c 0 j).1 - β| < |(plc r α c 0 f).1 - β| → (plc r α c t j).2 = rowOf w.1.col Ξ j)

/-- **Away from the rays**: `p` goes level and not inwards, and it is not nearer, and its target is strictly farther out, than a point on the ray for a follower whose rank is at least `M - 1`. -/
def CallMeetsServeOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (M t : ℕ) : Prop :=
  ((tgt r α c t p).2 = (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∧
  ∃ f s, (Mate r α c β f ∧ M ≤ callMeetsServeRank r α c β f + 1) ∧ 0 ≤ s ∧ (onWay β Ξ (CallMeetsServeSig r α c β Ξ f) s).2 = (plc r α c t p).2 ∧
    offs β (onWay β Ξ (CallMeetsServeSig r α c β Ξ f) s).1 ≤ offs β (plc r α c t p).1 ∧ offs β (onWay β Ξ (CallMeetsServeSig r α c β Ξ f) s).1 < offs β (tgt r α c t p).1

/-- **Gone**: `p` is, with its target, outside its base column, or more than `1/3` under `Ξ`. -/
def CallMeetsServeGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (0 < offs β (plc r α c t p).1 ∧ 0 < offs β (tgt r α c t p).1) ∨ ((plc r α c t p).2 < Ξ - 1 / 3 ∧ (tgt r α c t p).2 < Ξ - 1 / 3)

/-- **What is known of a leader after `M` rays.** -/
def CallMeetsServeWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (M t : ℕ) : Prop :=
  M = 0 ∨ CallMeetsServeRay r α c β Ξ p False M t ∨ CallMeetsServeOff r α c β Ξ p M t ∨ CallMeetsServeGone r α c β Ξ p t

/-- **A bad look at `t`.** -/
def CallMeetsServeBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p

/-- **A bad look**: the leader is gone, or it goes level and outwards, by `δ/α` or to `2/5` outside. -/
theorem callMeetsServe_bad (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (hB : CallMeetsServeBad r α c l' t) :
    CallMeetsServeGone r α c b' Ξ l' (t + 1) ∨ ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 < offs b' (tgt r α c (t + 1) l').1) ∧
      (2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 ∨ offs b' (plc r α c t l').1 + δ / α ≤ offs b' (tgt r α c (t + 1) l').1) := by
  obtain ⟨hl, hS⟩ := hB
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  have home := K.no_home D ex
  obtain ⟨-, e1, hT⟩ := D.look hl
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨home, hS⟩
  have rg := SevenLastManyEightRest.row_low (w := w) Ξ g
  have low := K.low.1
  unfold CallMeetsServeGone
  rw [e1]
  rcases callMeetsLeft_bad (Ξ := Ξ) Op ht hl home hS K.inn (by linarith) with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
  · exact .inl (.inl ⟨by linarith, by linarith⟩)
  · exact .inl (.inr h)
  · by_cases pos : 0 < offs b' (plc r α c t l').1
    · exact .inl (.inl ⟨pos, pos.trans_le h2⟩)
    rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, hH, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, W, -, hW, t', β, b0, b1, hz, hd, hG⟩
    · exact absurd ⟨H, hH⟩ home
    · exact absurd h (Op.no_wait ht)
    · exact absurd h hS
    rcases SevenMixed.goes_far D.b0' hρ hG b0 b1 (not_lt.1 pos) hz hd with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact .inr ⟨⟨h1, by linarith⟩, .inl h⟩
    · exact .inr ⟨⟨h1, by linarith⟩, .inr (by linarith)⟩
    · have := hW g (D.inner t K.inn)
      exact .inl (.inr ⟨by linarith, by linarith⟩)
  · exact .inl (.inr ⟨by linarith, by linarith⟩)

/-- **A good look**: place and new target are on one ray for a service of the level `Ξ`, and the view of the followers of the half is that of the service. -/
theorem callMeetsServe_good (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (ex : CallMeetsLeftEx r α c Ξ g t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    CallMeetsServeRay r α c b' Ξ l' True 0 (t + 1) ∧ ∀ f, Mate r α c b' f → (plc r α c t f).2 ≤ Ξ ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f ∨ plc r α c t l' = CallMeetsServeSig r α c b' Ξ f) := by
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  have fz := (D.inner t iz).foll
  have ig := D.inner t K.inn
  have gl : g ≠ l' := fun h => ig b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have eS : ∀ d, SevenSeenInside.seenBy w.1.col (plc r α c t) l' d = Shown (plc r α c t) (fun j => if j = l' then d else w.1.col j) 0 := fun d => (shown_eq l' d).symm
  have hc : ∀ {d}, d ∈ palette w.1.col → ∀ j, (if j = l' then d else w.1.col j) ∈ palette w.1.col := fun hd j => by split_ifs; exacts [hd, mem_palette _ _]
  have cg : ∀ d, (if g = l' then d else w.1.col g) = w.1.col g := fun d => ite_eq_right gl
  obtain ⟨d, hd, -, X, h₀⟩ := hS
  have h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X := h₀
  rw [eS] at h
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 ig.foll K.low.1 (hc hd) (cg d) h
  rw [add_zero] at lv
  subst lv
  have le : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ X := fun f hf => by simpa using foll_le hf h
  rw [← eS] at hI
  obtain ⟨S, A⟩ := SevenSeenService.lead_look tm (D.lead' t) (D.look hl).2.2 hI fun ⟨d', hd', X', h'⟩ => by
    rw [eS] at h'
    exact callMeets_final fz hz.2 ig.foll K.low.1 (hc hd') (cg d') h'
  have eK : ∀ {f}, Mate r α c b' f → signalFor w.1.col (plc r α c t) b' X f = CallMeetsServeSig r α c b' X f := fun mf => by
    unfold signalFor CallMeetsServeSig CallMeetsLeftSig; rw [D.column t mf.1]
  refine ⟨⟨fun _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩, fun f mf => ⟨le f (mf.at D t).1.foll, ?_⟩⟩
  · obtain ⟨k, hk, ok, s, s', s0, s1, s0', s1', e1, e2, d1, d2⟩ := S.lead b' l' (D.lead' t)
    obtain ⟨A1, A2⟩ := A b' l' (D.lead' t)
    rw [Function.update_self] at e2 A2
    have mk : Mate r α c b' k := Mate.of D ⟨inner_of tm hk, ok⟩
    rw [(D.look hl).2.1]
    refine ⟨k, s, s', ⟨mk, Nat.zero_le _⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨by rw [← eK mk]; exact e1, by rw [← eK mk]; exact e2⟩, ⟨d2, fun _ => d1⟩, fun hs f mf near => ?_⟩
    have clear : Clear w.1.col (plc r α c t) b' X k := by
      rcases hs with h | h
      · exact A1 k hk ok s h s1 e1
      · exact A2 k hk ok s' h s1' e2
    exact clear f (mf.at D t).1.foll (mf.at D t).2 (by rw [D.column t mf.1, D.column t mk.1]; exact near)
  · obtain ⟨-, S'⟩ := SevenSeenService.serve_of tm (D.lead' t) hI |>.1.foll f (mf.at D t).1.foll
    rcases S' with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, o, sg, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D (mf.at D t).1) o (mf.at D t).2
      obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
      exact .inr (.inr (by rw [sg, eK mf]))

/-! ## 4. One event for a leader -/

/-- **Nobody is called lower than its row**, a condition on the targets at `t`. -/
def CallMeetsServeTail (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop := ∀ i, Inner w.1.n (plc r α c 0 i).1 → rowOf w.1.col Ξ i ≤ (tgt r α c t i).2

/-- A follower on its row rests. -/
theorem CallMeetsServeTail.rest (U : CallMeetsServeTail r α c Ξ t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (hf : Inner w.1.n (plc r α c 0 f).1) (on : (plc r α c t f).2 = rowOf w.1.col Ξ f) : tgt r α c t f = plc r α c t f :=
  Prod.ext (SevenLastInsideOld.tgt_fst D (D.inner t hf)) (le_antisymm (K.falls f hf) (by rw [on]; exact U f hf))

/-- It stays there. -/
theorem CallMeetsServeTail.on (U : CallMeetsServeTail r α c Ξ t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (hf : Inner w.1.n (plc r α c 0 f).1) (on : (plc r α c t f).2 = rowOf w.1.col Ξ f) : (plc r α c (t + 1) f).2 = rowOf w.1.col Ξ f := by
  obtain ⟨γ, -, -, h⟩ := callRay_event D t f
  rw [h, U.rest D K hf on, mix_self, on]

/-- **A point of two rays of one half**: it has one share on both, and off the base the follower is one. -/
theorem callMeetsServe_one (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hk : Mate r α c b' k) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) {s s' : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s')
    (h : onWay b' Ξ (CallMeetsServeSig r α c b' Ξ f) s = onWay b' Ξ (CallMeetsLeftSig r α c b' Ξ k q) s') : s = s' ∧ (0 < s → f = k) := by
  have pf := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll (callMeetsServe_rk f).1 (callMeetsServe_rk f).2
  have pk := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hk.1) hk.2 hk.1.foll hq.1 hq.2
  change offs b' (CallMeetsServeSig r α c b' Ξ f).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ f).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsServeSig r α c b' Ξ f).1) ^ 2 + (Ξ - (CallMeetsServeSig r α c b' Ξ f).2) ^ 2 = 1 / 9 at pf
  change offs b' (CallMeetsLeftSig r α c b' Ξ k q).1 < 0 ∧ (CallMeetsLeftSig r α c b' Ξ k q).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsLeftSig r α c b' Ξ k q).1) ^ 2 + (Ξ - (CallMeetsLeftSig r α c b' Ξ k q).2) ^ 2 = 1 / 9 at pk
  have h1 : offs b' (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ f) s).1 = offs b' (onWay b' Ξ (CallMeetsLeftSig r α c b' Ξ k q) s').1 := by rw [h]
  have h2 : Ξ + s * ((CallMeetsServeSig r α c b' Ξ f).2 - Ξ) = Ξ + s' * ((CallMeetsLeftSig r α c b' Ξ k q).2 - Ξ) := congrArg Prod.snd h
  rw [parted_offs_ray D.b0', parted_offs_ray D.b0'] at h1
  have h2 : s * (Ξ - (CallMeetsServeSig r α c b' Ξ f).2) = s' * (Ξ - (CallMeetsLeftSig r α c b' Ξ k q).2) := by linarith
  have sq : s ^ 2 = s' ^ 2 := by
    linear_combination (-9 * s ^ 2) * pf.2.2.2 + (9 * s' ^ 2) * pk.2.2.2 + 9 * (s * offs b' (CallMeetsServeSig r α c b' Ξ f).1 + s' * offs b' (CallMeetsLeftSig r α c b' Ξ k q).1) * h1 +
      9 * (s * (Ξ - (CallMeetsServeSig r α c b' Ξ f).2) + s' * (Ξ - (CallMeetsLeftSig r α c b' Ξ k q).2)) * h2
  have es : s = s' := (pow_left_inj₀ s0 s0' two_ne_zero).1 sq
  refine ⟨es, fun pos => ?_⟩
  subst es
  have e2 : (CallMeetsServeSig r α c b' Ξ f).2 = (CallMeetsLeftSig r α c b' Ξ k q).2 := by have := mul_left_cancel₀ pos.ne' h2; linarith
  exact callMeetsLeft_same D hf hk (le_antisymm (callMeetsLeft_far (Ξ := Ξ) D hf hk (callMeetsServe_rk f) hq e2.ge) (callMeetsLeft_far (Ξ := Ξ) D hk hf hq (callMeetsServe_rk f) e2.le))

/-- **A leader on a ray that stands on a signal point for `f`**: it is the one for the colour of `f`, and the leader rests there or `f` is on its row. -/
theorem CallMeetsServeRay.hold {d : Prop} {q : ℕ} (R : CallMeetsServeRay r α c b' Ξ l' d M t) (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) (h : plc r α c t l' = CallMeetsLeftSig r α c b' Ξ f q) :
    plc r α c t l' = CallMeetsServeSig r α c b' Ξ f ∧ ((plc r α c t f).2 = rowOf w.1.col Ξ f ∨ tgt r α c t l' = plc r α c t l') := by
  obtain ⟨-, k, s, s', ⟨mk, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨inw, -⟩, -⟩ := R
  obtain ⟨es, ek⟩ := callMeetsServe_one (Ξ := Ξ) D mk hf hq s0 zero_le_one (by rw [onWay_one, ← h, e1])
  obtain rfl := ek (by rw [es]; exact zero_lt_one)
  subst es
  refine ⟨by rw [e1, onWay_one], ?_⟩
  rcases s1'.lt_or_eq with lt | eq
  · exact .inl (inw lt)
  · exact .inr (by rw [e1, e2, eq])

theorem CallMeetsServeRay.weak {d : Prop} (R : CallMeetsServeRay r α c β Ξ p d M t) : CallMeetsServeRay r α c β Ξ p False M t := by
  obtain ⟨h1, k, s, s', h2, h3, h4, ⟨h5, -⟩, h6⟩ := R
  exact ⟨h1, k, s, s', h2, h3, h4, ⟨h5, False.elim⟩, h6⟩

/-- **A good look keeps the count.** -/
theorem CallMeetsServeWay.good (W : CallMeetsServeWay r α c b' Ξ l' M t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    CallMeetsServeRay r α c b' Ξ l' True M (t + 1) := by
  obtain ⟨e0, ep, -⟩ := D.look hl
  have G := (callMeetsServe_good K D ex hl hS).1
  rcases W with rfl | W | W | W
  · exact G
  all_goals
    obtain ⟨-, k, s, s', ⟨mk, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨d2, d1⟩, near⟩ := G
    rw [ep] at e1 d1 d2 near
    have pk := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll (callMeetsServe_rk k).1 (callMeetsServe_rk k).2
    change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ k).2 < Ξ ∧ Ξ - 1 / 3 ≤ (CallMeetsServeSig r α c b' Ξ k).2 ∧ _ at pk
  · obtain ⟨rows, f, σ, σ', ⟨mf, hM⟩, ⟨⟨σ0, σ1⟩, -⟩, ⟨e3, -⟩, -, -⟩ := W
    unfold CallMeetsServeRay
    rw [ep]
    refine ⟨rows, ?_⟩
    by_cases hk : M ≤ callMeetsServeRank r α c b' k
    · exact ⟨k, s, s', ⟨mk, hk⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨d2, d1⟩, near⟩
    have on := rows k mk (not_le.1 hk)
    obtain ⟨es, ek⟩ := callMeetsServe_one (Ξ := Ξ) D mf mk (callMeetsServe_rk k) σ0 s0 (e3.symm.trans e1)
    have z : s = 0 := by
      by_contra h
      have pos : 0 < σ := by rw [es]; exact lt_of_le_of_ne s0 (Ne.symm h)
      rw [← ek pos] at hk; exact hk hM
    have z' : s' = 0 := by
      by_contra h
      exact d1 trivial (by rw [z]; exact lt_of_le_of_ne s0' (Ne.symm h)) on
    refine ⟨f, 0, 0, ⟨mf, hM⟩, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, ⟨by rw [e1, z, onWay_zero, onWay_zero], by rw [e2, z', onWay_zero, onWay_zero]⟩, ⟨fun h => absurd h (lt_irrefl _), fun _ h => absurd h (lt_irrefl _)⟩, fun h => ?_⟩
    rcases h with h | h <;> exact absurd h (lt_irrefl _)
  · obtain ⟨-, f, σ, ⟨mf, hM⟩, σ0, lev, -, out⟩ := W
    rw [e0, e1] at out
    rw [e1] at lev
    obtain ⟨far, pos⟩ := callMeetsServe_farther (Ξ := Ξ) D mf mk σ0 s0 lev out
    have rk := callMeetsServe_rank_lt (β := b') mk far
    have near := near (.inl pos)
    unfold CallMeetsServeRay
    rw [ep]
    exact ⟨fun j mj hj => near j mj (callMeetsServe_near (by omega)), k, s, s', ⟨mk, by omega⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨d2, d1⟩, fun _ => near⟩
  · exfalso
    unfold CallMeetsServeGone at W
    rw [e1, parted_offs_ray D.b0'] at W
    have := (callMeetsLeft_ray (b := b') s0 s1 pk.2.1.le).1
    rcases W with W | W
    · nlinarith [W.1, pk.1]
    · linarith [W.1]

/-- **An event that is no bad look of the leader** keeps it on its rays. -/
theorem CallMeetsServeRay.next {d : Prop} (R : CallMeetsServeRay r α c b' Ξ l' d M t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (U : CallMeetsServeTail r α c Ξ t)
    (hB : ¬ CallMeetsServeBad r α c l' t) (hd : d → ∀ f, Mate r α c b' f → tgt r α c t f = plc r α c t f ∨ tgt r α c t l' = plc r α c t l') : CallMeetsServeRay r α c b' Ξ l' d M (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e3, e4⟩ | ⟨hl, -, -, -⟩
  swap
  · obtain ⟨h1, k, s, s', h2, h3, h4, ⟨h5, h7⟩, h6⟩ := CallMeetsServeWay.good (.inr (.inl R.weak)) D K ex hl (by by_contra h; exact hB ⟨hl, h⟩)
    exact ⟨h1, k, s, s', h2, h3, h4, ⟨h5, fun _ => h7 trivial⟩, h6⟩
  obtain ⟨rows, f, s, s', ⟨mf, hM⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨inw, outw⟩, near⟩ := R
  refine ⟨fun j mj hj => U.on D K mj.1 (rows j mj hj), f, s + γ * (s' - s), s', ⟨mf, hM⟩, ⟨⟨mix_ge g0 g1 s0 s0', mix_le g0 g1 s1 s1'⟩, s0', s1'⟩, ⟨by rw [e3, e1, e2, mix_onWay], by rw [e4, e2]⟩, ⟨fun h => ?_, fun hd' h => ?_⟩, fun h j mj hj => ?_⟩
  · exact U.on D K mf.1 (inw (by by_contra h'; exact absurd h (not_lt.2 (mix_le g0 g1 (not_lt.1 h') le_rfl))))
  · have lt : s < s' := by by_contra h'; exact absurd h (not_lt.2 (mix_ge g0 g1 (not_lt.1 h') le_rfl))
    rcases hd hd' f mf with st | st
    · obtain ⟨γ', -, -, e5⟩ := callRay_event D t f
      rw [e5, st, mix_self]
      exact outw hd' lt
    · rw [e1, e2] at st
      exact absurd (callMeetsServe_one (Ξ := Ξ) D mf mf (callMeetsServe_rk f) s0' s0 st).1 lt.ne'
  · refine U.on D K mj.1 (near ?_ j mj hj)
    by_contra h'
    push Not at h'
    have z : s = 0 := le_antisymm h'.1 s0
    have z' : s' = 0 := le_antisymm h'.2 s0'
    rw [z, z'] at h; simp at h

/-- **A leader that is gone has no good view.** -/
theorem CallMeetsServeGone.blind (G : CallMeetsServeGone r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  have fz := (D.inner t iz).foll
  have ig := D.inner t K.inn
  have gl : g ≠ l' := fun h => ig b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  have inside := SevenLooseHalt.inside_of D hS
  have tm := team_le D inside
  obtain ⟨d, hd, -, X, h₀⟩ := hS
  have hc : ∀ j, (if j = l' then d else w.1.col j) ∈ palette w.1.col := fun j => by split_ifs; exacts [hd, mem_palette _ _]
  have h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X := h₀
  rw [show SevenSeenInside.seenBy w.1.col (plc r α c t) l' d = Shown (plc r α c t) (fun j => if j = l' then d else w.1.col j) 0 from (shown_eq l' d).symm] at h
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 ig.foll K.low.1 hc (show (if g = l' then d else w.1.col g) = w.1.col g from ite_eq_right gl) h
  have := callMeetsServe_reach tm D.even hI lv hc (D.lead' t)
  rcases G with G | G
  · linarith [inside b' l' (D.lead' t), G.1]
  · linarith [G.1]

/-- **It stays gone.** -/
theorem CallMeetsServeGone.next (G : CallMeetsServeGone r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) : CallMeetsServeGone r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    unfold CallMeetsServeGone
    rw [eo, eh, e2]
    refine G.imp (fun W => ⟨?_, W.2⟩) fun W => ⟨SevenLastBadInside.mix_lt g0 g1 W.1 W.2, W.2⟩
    nlinarith [mul_nonneg g0 W.2.le, mul_nonneg (sub_nonneg.2 g1) W.1.le, W.1, W.2]
  · rcases callMeetsServe_bad Op ht K ex ⟨hl, G.blind D K ex⟩ with B | ⟨⟨k1, k2⟩, -⟩
    · exact B
    unfold CallMeetsServeGone
    rw [ep, k1]
    exact G.imp (fun W => ⟨W.1, W.1.trans k2⟩) fun W => ⟨W.1, W.1⟩

/-- **One event for the count.** -/
theorem CallMeetsServeWay.next (W : CallMeetsServeWay r α c b' Ξ l' M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (U : CallMeetsServeTail r α c Ξ t) :
    CallMeetsServeWay r α c b' Ξ l' M (t + 1) := by
  have D := Op.duo
  by_cases hB : CallMeetsServeBad r α c l' t
  · obtain ⟨e0, ep, -⟩ := D.look hB.1
    have B := callMeetsServe_bad Op ht K ex hB
    rcases W with W | W | W | W
    · exact .inl W
    · rcases B with B | ⟨⟨k1, k2⟩, -⟩
      · exact .inr (.inr (.inr B))
      obtain ⟨-, f, s, -, ⟨mf, hM⟩, ⟨⟨s0, -⟩, -⟩, ⟨e1, -⟩, -⟩ := W
      exact .inr (.inr (.inl ⟨⟨by rw [ep]; exact k1, by rw [ep]; exact k2.le⟩, f, s, ⟨mf, by omega⟩, s0, by rw [ep, e1], by rw [ep, e1], by rw [← e1]; exact k2⟩))
    · rcases B with B | ⟨⟨k1, k2⟩, -⟩
      · exact .inr (.inr (.inr B))
      obtain ⟨-, f, s, h1, s0, lev, h2, -⟩ := W
      exact .inr (.inr (.inl ⟨⟨by rw [ep]; exact k1, by rw [ep]; exact k2.le⟩, f, s, h1, s0, by rw [ep]; exact lev, by rw [ep]; exact h2, h2.trans_lt k2⟩))
    · exact .inr (.inr (.inr (W.next Op ht K ex)))
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, -, -⟩
  swap
  · exact .inr (.inl (W.good D K ex hl (by by_contra h; exact hB ⟨hl, h⟩)).weak)
  have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1]; exact offs_mix D.b0' _ _ _
  have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
  rcases W with W | W | W | W
  · exact .inl W
  · exact .inr (.inl (W.next D K ex U hB False.elim))
  · obtain ⟨⟨k1, k2⟩, f, s, h1, s0, lev, h2, h3⟩ := W
    have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [eh, k1]; ring
    exact .inr (.inr (.inl ⟨⟨by rw [e2, eh]; exact k1, by rw [eo, e2]; exact mix_le g0 g1 k2 le_rfl⟩, f, s, h1, s0, by rw [eh]; exact lev, by rw [eo]; exact mix_ge g0 g1 h2 h3.le, by rw [e2]; exact h3⟩))
  · exact .inr (.inr (.inr (W.next Op ht K ex)))

/-- **A bad look from a ray raises the count.** -/
theorem CallMeetsServeRay.bad {d : Prop} (R : CallMeetsServeRay r α c b' Ξ l' d M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (hB : CallMeetsServeBad r α c l' t) :
    CallMeetsServeWay r α c b' Ξ l' (M + 1) (t + 1) := by
  have ep := (Op.duo.look hB.1).2.1
  rcases callMeetsServe_bad Op ht K ex hB with B | ⟨⟨k1, k2⟩, -⟩
  · exact .inr (.inr (.inr B))
  obtain ⟨-, f, s, -, ⟨mf, hM⟩, ⟨⟨s0, -⟩, -⟩, ⟨e1, -⟩, -⟩ := R
  exact .inr (.inr (.inl ⟨⟨by rw [ep]; exact k1, by rw [ep]; exact k2.le⟩, f, s, ⟨mf, by omega⟩, s0, by rw [ep, e1], by rw [ep, e1], by rw [← e1]; exact k2⟩))

/-! ## 5. A half without a bad look of its leader is clean after two epochs -/

/-- **`f` has no old call**: it rests, or its leader `p` rests on the signal point for it.  With `d` it rests only at `Ξ` or on its row. -/
def CallMeetsServeSits (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p f : Fin w.1.n) (d : Prop) (t : ℕ) : Prop :=
  (tgt r α c t f = plc r α c t f ∧ (d → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)) ∨ (plc r α c t p = CallMeetsServeSig r α c β Ξ f ∧ tgt r α c t p = plc r α c t p)

/-- **The half of `β` is served as the program asks.** -/
def CallMeetsServeFull (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (M t : ℕ) : Prop :=
  CallMeetsServeRay r α c β Ξ p True M t ∧ ∀ f, Mate r α c β f → (plc r α c t f).2 ≤ Ξ ∧ CallMeetsServeSits r α c β Ξ p f True t

/-- **One event for a follower**, while its leader is on its rays before and after it. -/
theorem CallMeetsServeSits.next {d d₁ d₂ : Prop} {M' : ℕ} (S : CallMeetsServeSits r α c b' Ξ l' f d t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hf : Mate r α c b' f) (W : CallMeetsServeWin r α c Ξ g t) (W' : CallMeetsServeWin r α c Ξ g (t + 1))
    (U : CallMeetsServeTail r α c Ξ t) (U' : CallMeetsServeTail r α c Ξ (t + 1)) (R : CallMeetsServeRay r α c b' Ξ l' d₁ M t) (R' : CallMeetsServeRay r α c b' Ξ l' d₂ M' (t + 1)) : CallMeetsServeSits r α c b' Ξ l' f d (t + 1) := by
  have D := Op.duo
  have done : (plc r α c (t + 1) f).2 = rowOf w.1.col Ξ f → CallMeetsServeSits r α c b' Ξ l' f d (t + 1) := fun on => .inl ⟨U'.rest D W'.toCallMeetsLeftBase hf.1 on, fun _ => .inr on⟩
  have still : ∀ {q : ℕ}, 1 ≤ q ∧ q ≤ (palette w.1.col).card → plc r α c t l' = CallMeetsLeftSig r α c b' Ξ f q → tgt r α c t l' = plc r α c t l' → CallMeetsServeSits r α c b' Ξ l' f d (t + 1) := fun hq h st => by
    obtain ⟨γ, -, -, e1⟩ := callRay_event D t l'
    rw [st, mix_self] at e1
    obtain ⟨h1, h2⟩ := R'.hold D hf hq (e1.trans h)
    exact h2.elim done fun h2 => .inr ⟨h1, h2⟩
  rcases S with ⟨st, hd⟩ | ⟨h1, h2⟩
  swap
  · exact still (callMeetsServe_rk f) h1 h2
  obtain ⟨γ, -, -, e1⟩ := callRay_event D t f
  rw [st, mix_self] at e1
  rcases callMeetsServe_foll W.toCallMeetsLeftBase Op ht n8 (callMeetsServe_calm W.toCallMeetsLeftBase D W.calm) W.ex hf.1 with k | ⟨-, k⟩
  · exact .inl ⟨by rw [k, e1, st], by rw [e1]; exact hd⟩
  by_cases fg : f = g
  · subst fg
    have on : (plc r α c t f).2 = rowOf w.1.col Ξ f := le_antisymm W.low.1 (by rw [← st]; exact U f hf.1)
    exact done (U.on D W.toCallMeetsLeftBase hf.1 on)
  obtain ⟨-, β, p, q, ⟨hp, mf⟩, hq, h1⟩ := k fg
  obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D hf.1) mf.2 hf.2
  obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
  rcases (R.hold D hf hq h1).2 with on | st'
  · exact done (U.on D W.toCallMeetsLeftBase hf.1 on)
  · exact still hq h1 st'

/-- **One event for a served half.** -/
theorem CallMeetsServeFull.next (F : CallMeetsServeFull r α c b' Ξ l' M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (W : CallMeetsServeWin r α c Ξ g t) (W' : CallMeetsServeWin r α c Ξ g (t + 1))
    (U : CallMeetsServeTail r α c Ξ t) (U' : CallMeetsServeTail r α c Ξ (t + 1)) (hB : ¬ CallMeetsServeBad r α c l' t) : CallMeetsServeFull r α c b' Ξ l' M (t + 1) := by
  have D := Op.duo
  have R' := F.1.next D W.toCallMeetsLeftBase W.ex U hB fun _ f mf => (F.2 f mf).2.imp And.left And.right
  refine ⟨R', fun f mf => ⟨?_, (F.2 f mf).2.next Op ht n8 mf W W' U U' F.1 R'⟩⟩
  obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t f
  rw [h1]; exact mix_le g0 g1 (F.2 f mf).1 ((W.falls f mf.1).trans (F.2 f mf).1)

/-- **Two epochs on the rays**: the half is served. -/
theorem CallMeetsServeRay.full {u v : ℕ} (R : CallMeetsServeRay r α c b' Ξ l' False M s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (W : ∀ t, s ≤ t → t ≤ v → CallMeetsServeWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ v → CallMeetsServeTail r α c Ξ t)
    (hB : ∀ t, s ≤ t → t < v → ¬ CallMeetsServeBad r α c l' t) (vT : v ≤ T) (E : r.Epoch s u) (E' : r.Epoch u v) : CallMeetsServeFull r α c b' Ξ l' M v := by
  have D := Op.duo
  have uv : u ≤ v := E'.1
  have ray : ∀ t, s ≤ t → t ≤ v → CallMeetsServeRay r α c b' Ξ l' False M t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => R
    | succ t h1 ih => exact fun h2 => (ih (by omega)).next D (W t h1 (by omega)).toCallMeetsLeftBase (W t h1 (by omega)).ex (U t h1 (by omega)) (hB t h1 h2) False.elim
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E' l'
  have su : s ≤ u := E.1
  have sits : ∀ f, Mate r α c b' f → CallMeetsServeSits r α c b' Ξ l' f False q := fun f mf => by
    obtain ⟨q', p1, p2, p3, -, -⟩ := SevenLooseCut.next_look D E f
    have : ∀ t, q' ≤ t → t ≤ q → CallMeetsServeSits r α c b' Ξ l' f False t := by
      intro t h1
      induction t, h1 using Nat.le_induction with
      | base => exact fun _ => .inl ⟨(D.look p3).1, False.elim⟩
      | succ t h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) n8 mf (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (ray t (by omega) (by omega)) (ray (t + 1) (by omega) (by omega))
    exact this q (by omega) le_rfl
  have hS : Snd w.1.col (plc r α c q) l' := by by_contra h; exact hB q (by omega) (by omega) ⟨q3, h⟩
  have Wq := W q (by omega) (by omega)
  have Uq := U q (by omega) (by omega)
  have Rq := ray q (by omega) (by omega)
  obtain ⟨-, G⟩ := callMeetsServe_good Wq.toCallMeetsLeftBase D Wq.ex q3 hS
  have R1 := CallMeetsServeWay.good (.inr (.inl Rq)) D Wq.toCallMeetsLeftBase Wq.ex q3 hS
  have start : CallMeetsServeFull r α c b' Ξ l' M (q + 1) := by
    refine ⟨R1, fun f mf => ⟨by rw [(D.look q3).2.1]; exact (G f mf).1, ?_⟩⟩
    refine CallMeetsServeSits.next (t := q) ?_ Op (by omega) n8 mf Wq (W (q + 1) (by omega) (by omega)) Uq (U (q + 1) (by omega) (by omega)) Rq R1
    rcases sits f mf with ⟨st, -⟩ | h
    · rcases (G f mf).2 with h | h | h
      · exact .inl ⟨st, fun _ => .inl h⟩
      · exact .inl ⟨st, fun _ => .inr h⟩
      · rcases (Rq.hold D mf (callMeetsServe_rk f) h).2 with on | st'
        · exact .inl ⟨st, fun _ => .inr on⟩
        · exact .inr ⟨h, st'⟩
    · exact .inr h
  have : ∀ t, q + 1 ≤ t → t ≤ v → CallMeetsServeFull r α c b' Ξ l' M t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => start
    | succ t h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) n8 (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (hB t (by omega) (by omega))
  exact this v (by omega) le_rfl

/-- **Both halves served: the state is clean**, so the start is over. -/
theorem CallMeetsServeFull.over {M' : ℕ} (F : CallMeetsServeFull r α c b' Ξ l' M t) (F' : CallMeetsServeFull r α c b Ξ l M' t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (U : CallMeetsServeTail r α c Ξ t)
    (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') : Over r α c t := by
  have eK : ∀ {β f}, Mate r α c β f → signalFor w.1.col (plc r α c t) β Ξ f = CallMeetsServeSig r α c β Ξ f := fun mf => by
    unfold signalFor CallMeetsServeSig CallMeetsLeftSig; rw [D.column t mf.1]
  have half : ∀ β p, Leads (plc r α c t) β p → ∃ M, CallMeetsServeFull r α c β Ξ p M t := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, F'⟩
    · exact ⟨_, F⟩
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by
    obtain ⟨M, ⟨-, f, s, s', ⟨mf, -⟩, ⟨⟨s0, -⟩, -⟩, ⟨e1, -⟩, -⟩, -⟩ := half β p hp
    have := sig_point (Ξ := Ξ) D.n5 D.even hp.1 (parted_on_col D mf.1) mf.2 mf.1.foll (callMeetsServe_rk f).1 (callMeetsServe_rk f).2
    rw [e1, parted_offs_ray (SevenRowGroups.ne_zero D.n5 D.even hp.1)]
    exact mul_nonpos_of_nonneg_of_nonpos s0 this.1.le
  have S : Serve w.1.col (plc r α c t) (tgt r α c t) Ξ := by
    refine ⟨?_, fun f hf => ?_, fun β p hp => ?_⟩
    · obtain ⟨f, f', ⟨h1, h2⟩, h3⟩ := hu
      exact ⟨f, f', (D.inner t h1).foll, (D.inner t h2).foll, h3⟩
    · have hf : Inner w.1.n (plc r α c t f).1 := inner_of tm hf
      have hf0 := D.inner 0 hf
      refine ⟨SevenLastInsideOld.tgt_fst D hf, ?_⟩
      have key : ∃ β p, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ ∃ M, CallMeetsServeFull r α c β Ξ p M t := by
        rcases callMeetsLeft_side D hf0 with m | m
        · exact ⟨b, l, ⟨D.lead t, m⟩, _, F'⟩
        · exact ⟨b', l', ⟨D.lead' t, m⟩, _, F⟩
      obtain ⟨β, p, ⟨hp, mf⟩, M, G⟩ := key
      obtain ⟨le, ⟨st, k⟩ | ⟨h1, h2⟩⟩ := G.2 f mf
      · exact .inl ⟨st, k trivial⟩
      · exact .inr ⟨U f hf0, K.falls f hf0, le, β, p, hp, (mf.at D t).2, by rw [h1, eK mf], h2⟩
    · obtain ⟨M, ⟨-, f, s, s', ⟨mf, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨d2, d1⟩, -⟩, -⟩ := half β p hp
      exact ⟨f, (mf.at D t).1.foll, (mf.at D t).2, s, s', s0, s1, s0', s1', by rw [eK mf]; exact e1, by rw [eK mf]; exact e2, d1 trivial, d2⟩
  have A : Ord w.1.col (plc r α c t) (tgt r α c t) Ξ := fun β p hp => by
    obtain ⟨M, ⟨-, f, s, s', ⟨mf, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, -, near⟩, -⟩ := half β p hp
    have clear : 0 < s ∨ 0 < s' → Clear w.1.col (plc r α c t) β Ξ f := fun h j hj oj nj => by
      have mj : Mate r α c β j := Mate.of D ⟨inner_of tm hj, oj⟩
      exact near h j mj (by rw [D.column t mj.1, D.column t mf.1] at nj; exact nj)
    rw [e1, e2, ← eK mf]
    exact ⟨ordAt_ray tm hp.1 (mf.at D t).1.foll (mf.at D t).2 s0 s1 fun h => clear (.inl h), ordAt_ray tm hp.1 (mf.at D t).1.foll (mf.at D t).2 s0' s1' fun h => clear (.inr h)⟩
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, Ξ, .inl ⟨S, A⟩, SevenSeenService.serve_notLow tm S⟩)

/-! ## 6. The whole stretch -/

/-- `p` is, with its target, not above `Ξ`. -/
def CallMeetsServeTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t p).2 ≤ Ξ ∧ (tgt r α c t p).2 ≤ Ξ

theorem CallMeetsServeTop.next (P : CallMeetsServeTop r α c Ξ l' t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) : CallMeetsServeTop r α c Ξ l' (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · exact ⟨by rw [e1]; exact mix_le g0 g1 P.1 P.2, by rw [e2]; exact P.2⟩
  refine ⟨by rw [ep]; exact P.1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨⟨-, k, s, s', ⟨mk, -⟩, ⟨-, s0', s1'⟩, ⟨-, e2⟩, -⟩, -⟩ := callMeetsServe_good K D ex hl hS
    have pk := callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)
    rw [e2]; exact (callMeetsLeft_ray s0' s1' pk.2.1.le).2
  · exact (D.bad_mono hl ⟨K.no_home D ex, hS⟩).2.trans P.1

/-- **The floor stays.** -/
theorem callMeetsServe_floor (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2) (K : CallMeetsLeftBase r α c Ξ g t)
    (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (stay : (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) (ex : CallMeetsLeftEx r α c Ξ g t) :
    ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c (t + 1) i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 := fun i hi => by
  obtain ⟨γ, g0, g1, h1⟩ := callRay_event Op.duo t i
  refine ⟨by rw [h1]; exact mix_ge g0 g1 (F i hi).1 (F i hi).2, ?_⟩
  rcases callMeetsServe_foll K Op ht n8 stay ex hi with k | ⟨⟨k, -⟩, -⟩
  · rw [k]; exact (F i hi).2
  · exact k

/-- **A leader that is gone ends the start.** -/
theorem CallMeetsServeGone.ends (G : CallMeetsServeGone r α c b' Ξ l' s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have sT := epochs_le hE
  have run : ∀ t, s ≤ t → t ≤ T → CallMeetsServeGone r α c b' Ξ l' t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => G
    | succ t h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) (W t h1 (by omega)).toCallMeetsLeftBase (W t h1 (by omega)).ex
  rcases id G with G | G
  · obtain ⟨hB, hR⟩ := Op.rels hH
    exact Op.outside_end hB hR (N := N) G (fun t h1 h2 => (W t h1 h2).no_home D (W t h1 h2).ex) (by linarith) (epochs_fewer hE (by unfold darkEpochs; omega))
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := (W s le_rfl sT).ex
  have rest : ∀ t, s ≤ t → t ≤ T → CallMeetsRests r α c Ξ z t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => hz
    | succ t h1 ih =>
      intro h2
      have hz := ih (by omega)
      have Wt := W t h1 (by omega)
      obtain ⟨γ, -, -, e1⟩ := callRay_event D t z
      rw [hz.1, mix_self] at e1
      rcases callMeetsServe_foll Wt.toCallMeetsLeftBase Op (by omega) n8 (callMeetsServe_calm Wt.toCallMeetsLeftBase D Wt.calm) Wt.ex iz with k | ⟨-, k⟩
      · exact ⟨by rw [k, e1]; exact hz.1, by rw [e1]; exact hz.2⟩
      · have := (k zg).1 b' l' (D.lead' t)
        rcases run t h1 (by omega) with G | G
        · linarith [G.1]
        · linarith [G.1]
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := z) (y := Ξ) (F := Ξ - 2 * (palette w.1.col).card - 1) D Op.frame hH hN hJ iz
    ⟨fun τ h1 h2 => (W τ h1 h2).no_home D (W τ h1 h2).ex, fun τ h1 h2 => (run τ h1 h2).blind D (W τ h1 h2).toCallMeetsLeftBase (W τ h1 h2).ex, fun τ h1 h2 i hi => ((W τ h1 h2).floor i (D.inner 0 hi)).1,
      fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; exact ⟨h4, by rw [h3]; exact h4⟩⟩
    ⟨by linarith [G.1, hH.1], by linarith [G.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-- **Every leader has a good look within `N + 1` epochs.** -/
theorem callMeetsServe_sees {u : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) (hE : r.EpochsBetween (N + 1) s u) (hE' : r.EpochsBetween (darkEpochs J N) u T) :
    ∃ t, (s ≤ t ∧ t < u) ∧ r.Looks t l' ∧ Snd w.1.col (plc r α c t) l' := by
  by_contra no
  push Not at no
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  have uT := epochs_le hE'
  let Big : ℝ → ℕ → Prop := fun x t => CallMeetsServeGone r α c b' Ξ l' t ∨ min (2 / 5) x ≤ offs b' (tgt r α c t l').1
  have step : ∀ {x t}, s ≤ t → t < u → Big x t → Big x (t + 1) ∧ (r.Looks t l' → Big (x + δ / α) (t + 1)) := by
    intro x t h1 h2 B
    have Wt := W t h1 (by omega)
    rcases B with B | B
    · have := B.next Op (by omega) Wt.toCallMeetsLeftBase Wt.ex
      exact ⟨.inl this, fun _ => .inl this⟩
    by_cases hl : r.Looks t l'
    · rcases callMeetsServe_bad Op (by omega) Wt.toCallMeetsLeftBase Wt.ex ⟨hl, no t ⟨h1, h2⟩ hl⟩ with G | ⟨⟨-, k2⟩, k3⟩
      · exact ⟨.inl G, fun _ => .inl G⟩
      rw [(D.look hl).1] at B
      refine ⟨.inr (B.trans k2.le), fun _ => .inr ?_⟩
      rcases k3 with k3 | k3
      · exact (min_le_left _ _).trans k3
      · refine le_trans ?_ k3
        rcases min_cases (2 / 5) x with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · rw [m1] at B; exact (min_le_left _ _).trans (by linarith)
        · rw [m1] at B; exact (min_le_right _ _).trans (by linarith)
    · refine ⟨.inr ?_, fun h => absurd h hl⟩
      rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨h, -⟩
      · rw [e2]; exact B
      · exact absurd h hl
  have keep : ∀ {x t t'}, s ≤ t → t ≤ t' → t' ≤ u → Big x t → Big x t' := by
    intro x t t' h1 h2
    induction t', h2 using Nat.le_induction with
    | base => exact fun _ B => B
    | succ t' h2 ih => exact fun h3 B => (step (by omega) (by omega) (ih (by omega) B)).1
  have far : ∀ (j : ℕ) {τ v : ℕ} {x : ℝ}, s ≤ τ → v ≤ u → r.EpochsBetween j τ v → Big x τ → Big (x + j * (δ / α)) v := by
    intro j
    induction j with
    | zero => exact fun {τ v x} h1 h2 E B => by simpa using keep h1 E h2 B
    | succ j ih =>
      intro τ v x h1 h2 E B
      obtain ⟨v₁, E, E'⟩ := E
      have h4 := epochs_le E'
      obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E l'
      have B := keep (by omega) (by omega : q + 1 ≤ v₁) (by omega) ((step (by omega) (by omega) (keep h1 q1 (by omega) B)).2 q3)
      have := ih (by omega) h2 E' B
      rwa [show x + ((j + 1 : ℕ) : ℝ) * (δ / α) = x + δ / α + j * (δ / α) by push_cast; ring]
  obtain ⟨u₁, E₁, v₁, E, h2⟩ := epochs_add N hE
  have h2 : v₁ ≤ u := h2
  have h1 := epochs_le E₁
  have u₁v : u₁ ≤ v₁ := E.1
  have B₀ : Big (-(1 / 3)) s := by
    obtain ⟨u₂, F, -⟩ := hE
    obtain ⟨q, -, -, -, q4, -⟩ := SevenLooseCut.next_look D F l'
    have := (SevenCalledBack.lead_offs (D.lead' q) D.b0').1
    rw [q4] at this
    exact .inr ((min_le_right _ _).trans this.le)
  have B := far N le_rfl (by omega) E₁ B₀
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E l'
  have G : CallMeetsServeGone r α c b' Ξ l' q := by
    rcases B with G | B
    · have : ∀ t, u₁ ≤ t → t ≤ q → CallMeetsServeGone r α c b' Ξ l' t := by
        intro t k1
        induction t, k1 using Nat.le_induction with
        | base => exact fun _ => G
        | succ t k1 ih => exact fun k2 => (ih (by omega)).next Op (by omega) (W t (by omega) (by omega)).toCallMeetsLeftBase (W t (by omega) (by omega)).ex
      exact this q q1 le_rfl
    · rw [min_eq_left (by linarith [hH.1])] at B
      exact .inl ⟨by rw [q4]; linarith, by rw [q5]; linarith⟩
  exact G.ends Op n8 hH hN hJ (fun t k1 k2 => W t (by omega) k2) (epochs_earlier (by omega) hE')

/-- **No other follower than `g` reads a pattern of the final phase** while a third one rests at `Ξ`. -/
theorem callMeetsServe_others (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (yg : y ≠ g) : ¬ CallMeetsTurned r α c Ξ y t := by
  rintro ⟨-, -, ⟨z, ⟨iz, zy⟩, hz⟩, d, X, V⟩
  have h1 : |(plc r α c t z).2 - (X - ((rk (palette w.1.col) (w.1.col z) : ℝ) + 1 / 2))| ≤ 1 / 4 := (V.others z zy (D.inner t iz).foll).1
  have h2 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2))| ≤ 1 / 4 := (V.others g (Ne.symm yg) (D.inner t K.inn).foll).1
  have kz : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col z) := by exact_mod_cast (callMeetsServe_rk z).1
  have low : (plc r α c t g).2 ≤ Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := K.low.1
  rw [hz.2] at h1
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- **Whoever is called lower than its row ends the start.** -/
theorem callMeetsServe_tail (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) (P : CallMeetsServeTop r α c Ξ l s) (st : s ≤ t) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : CallMeetsServeTail r α c Ξ t := by
  have D := Op.duo
  intro y iy
  by_contra lt
  have lt := not_le.1 lt
  obtain ⟨u, E, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E y
  have top : ∀ τ, s ≤ τ → τ ≤ T → CallMeetsServeTop r α c Ξ l τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => P
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next D.symm (W τ h1 (by omega)).toCallMeetsLeftBase (W τ h1 (by omega)).ex
  have Wv := W v (by omega) (by omega)
  have K : CallMeetsKept r α c Ξ l y v := ⟨iy, ⟨by rw [v4]; exact lt.le, by rw [v5]; exact lt⟩, top v (by omega) (by omega), Wv.floor⟩
  obtain ⟨z, ⟨iz, -⟩, hz⟩ := Wv.ex
  have zy : z ≠ y := fun h => by
    have := hz.2
    rw [h, v4] at this
    linarith [SevenLastManyEightRest.row_low (w := w) Ξ y]
  refine K.ends Op hH hN hJ (by rw [v4]; exact lt) iz zy hz (fun τ h1 h2 h => ?_) (epochs_earlier (by omega) hE)
  have Wτ := W τ (by omega) h2
  by_cases yg : y = g
  · subst yg
    exact Wτ.calm ⟨h.1.2, h.2.1, h.2.2.2⟩
  · exact callMeetsServe_others Wτ.toCallMeetsLeftBase D yg h

/-- **From a ray, two epochs on**: the leader has left its rays, or its half is served. -/
theorem CallMeetsServeRay.phase {u v : ℕ} (R : CallMeetsServeRay r α c b' Ξ l' False M s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (W : ∀ t, s ≤ t → t ≤ v → CallMeetsServeWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ v → CallMeetsServeTail r α c Ξ t)
    (vT : v ≤ T) (su : s ≤ u) (hE : r.EpochsBetween 2 u v) : CallMeetsServeWay r α c b' Ξ l' (M + 1) v ∨ CallMeetsServeFull r α c b' Ξ l' M v := by
  have D := Op.duo
  have uv := epochs_le hE
  by_cases H : ∃ t, (s ≤ t ∧ t < v) ∧ CallMeetsServeBad r α c l' t
  · left
    obtain ⟨t, ⟨h1, h2⟩, hB⟩ := H
    have run : ∀ τ, s ≤ τ → τ ≤ v → (CallMeetsServeRay r α c b' Ξ l' False M τ ∧ τ ≤ t) ∨ CallMeetsServeWay r α c b' Ξ l' (M + 1) τ := by
      intro τ k1
      induction τ, k1 using Nat.le_induction with
      | base => exact fun _ => .inl ⟨R, h1⟩
      | succ τ k1 ih =>
        intro k2
        have Wτ := W τ k1 (by omega)
        rcases ih (by omega) with ⟨Rτ, k3⟩ | Rτ
        · by_cases B : CallMeetsServeBad r α c l' τ
          · exact .inr (Rτ.bad Op (by omega) Wτ.toCallMeetsLeftBase Wτ.ex B)
          · refine .inl ⟨Rτ.next D Wτ.toCallMeetsLeftBase Wτ.ex (U τ k1 (by omega)) B False.elim, ?_⟩
            rcases k3.eq_or_lt with rfl | k3
            · exact absurd hB B
            · exact k3
        · exact .inr (Rτ.next Op (by omega) Wτ.toCallMeetsLeftBase Wτ.ex (U τ k1 (by omega)))
    exact (run v (by omega) le_rfl).resolve_left fun h => by omega
  · right
    push Not at H
    have ray : ∀ τ, s ≤ τ → τ ≤ u → CallMeetsServeRay r α c b' Ξ l' False M τ := by
      intro τ k1
      induction τ, k1 using Nat.le_induction with
      | base => exact fun _ => R
      | succ τ k1 ih => exact fun k2 => (ih (by omega)).next D (W τ k1 (by omega)).toCallMeetsLeftBase (W τ k1 (by omega)).ex (U τ k1 (by omega)) (H τ ⟨k1, by omega⟩) False.elim
    obtain ⟨u₁, E, v₁, E', h⟩ := hE
    have h : v₁ ≤ v := h
    have uu : u ≤ u₁ := E.1
    have uv₁ : u₁ ≤ v₁ := E'.1
    have F := (ray u su le_rfl).full Op n8 (fun t k1 k2 => W t (by omega) (by omega)) (fun t k1 k2 => U t (by omega) (by omega)) (fun t k1 k2 => H t ⟨by omega, by omega⟩) (h.trans vT) E E'
    have : ∀ t, v₁ ≤ t → t ≤ v → CallMeetsServeFull r α c b' Ξ l' M t := by
      intro t h1
      induction t, h1 using Nat.le_induction with
      | base => exact fun _ => F
      | succ t h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) n8 (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (H t ⟨by omega, by omega⟩)
    exact this v h le_rfl

/-- The epochs of one round: both leaders have a good look, and two epochs on the rays. -/
def callMeetsServeRound (N : ℕ) : ℕ := (N + 1) + ((N + 1) + 2)

/-- **One round**, in an open start: both counts are at most `n`, and one of them has gone up. -/
theorem callMeetsServe_round {T' M' v : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (hE' : r.EpochsBetween (darkEpochs J N) T' T)
    (W : ∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ T' → CallMeetsServeTail r α c Ξ t) (Q : CallMeetsServeWay r α c b' Ξ l' M s) (Q' : CallMeetsServeWay r α c b Ξ l M' s)
    (hE : r.EpochsBetween (callMeetsServeRound N) s v) (vT : v ≤ T') :
    (M ≤ w.1.n ∧ M' ≤ w.1.n) ∧ ((CallMeetsServeWay r α c b' Ξ l' (M + 1) v ∧ CallMeetsServeWay r α c b Ξ l M' v) ∨ CallMeetsServeWay r α c b' Ξ l' M v ∧ CallMeetsServeWay r α c b Ξ l (M' + 1) v) := by
  have D := Op.duo
  have TT := epochs_le hE'
  obtain ⟨u₁, E₁, E⟩ := epochs_add _ hE
  obtain ⟨u₂, E₂, E₃⟩ := epochs_add _ E
  have t1 := epochs_le E₁
  have t2 := epochs_le E₂
  have t3 := epochs_le E₃
  have way : ∀ t, s ≤ t → t ≤ v → CallMeetsServeWay r α c b' Ξ l' M t ∧ CallMeetsServeWay r α c b Ξ l M' t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨Q, Q'⟩
    | succ t h1 ih =>
      intro h2
      have Wt := W t h1 (by omega)
      obtain ⟨q, q'⟩ := ih (by omega)
      exact ⟨q.next Op (by omega) Wt.toCallMeetsLeftBase Wt.ex (U t h1 (by omega)), q'.next Op.symm (by omega) Wt.toCallMeetsLeftBase Wt.ex (U t h1 (by omega))⟩
  obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := callMeetsServe_sees Op n8 hH hN hJ W E₁ (epochs_earlier (by omega) hE')
  obtain ⟨x', ⟨y1, y2⟩, y3, y4⟩ := callMeetsServe_sees Op.symm n8 hH.symm hN hJ (fun t h1 h2 => W t (by omega) h2) E₂ (epochs_earlier (by omega) hE')
  have Wx := W x x1 (by omega)
  have Wy := W x' (by omega) (by omega)
  have R := ((way x x1 (by omega)).1.good D Wx.toCallMeetsLeftBase Wx.ex x3 x4).weak
  have R' := ((way x' (by omega) (by omega)).2.good D.symm Wy.toCallMeetsLeftBase Wy.ex y3 y4).weak
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨-, f, -, -, ⟨-, h⟩, -⟩ := R
    exact h.trans (callMeetsServe_rank_le f)
  · obtain ⟨-, f, -, -, ⟨-, h⟩, -⟩ := R'
    exact h.trans (callMeetsServe_rank_le f)
  rcases R.phase Op n8 (fun t h1 h2 => W t (by omega) (by omega)) (fun t h1 h2 => U t (by omega) (by omega)) (by omega) (by omega) E₃ with F | F
  · exact .inl ⟨F, (way v (by omega) le_rfl).2⟩
  rcases R'.phase Op.symm n8 (fun t h1 h2 => W t (by omega) (by omega)) (fun t h1 h2 => U t (by omega) (by omega)) (by omega) (by omega) E₃ with F' | F'
  · exact .inr ⟨(way v (by omega) le_rfl).1, F'⟩
  exact absurd (F.over F' D (W v (by omega) (by omega)).toCallMeetsLeftBase (U v (by omega) vT) hu) (Op.opn v (by omega))

/-- **The count**: in every round a leader leaves its ray for good, and each does so at most `n` times. -/
theorem callMeetsServe_count {T' : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (hE' : r.EpochsBetween (darkEpochs J N) T' T) :
    ∀ (K : ℕ) {s M M' : ℕ}, (∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) → (∀ t, s ≤ t → t ≤ T' → CallMeetsServeTail r α c Ξ t) → CallMeetsServeWay r α c b' Ξ l' M s → CallMeetsServeWay r α c b Ξ l M' s →
      2 * w.1.n + 1 ≤ M + M' + K → r.EpochsBetween ((K + 1) * callMeetsServeRound N) s T' → False := by
  intro K
  induction K with
  | zero =>
    intro s M M' W U Q Q' le hE
    obtain ⟨⟨h1, h2⟩, -⟩ := callMeetsServe_round Op n8 hH hN hJ hu hE' W U Q Q' (by simpa using hE) le_rfl
    omega
  | succ K ih =>
    intro s M M' W U Q Q' le hE
    obtain ⟨v, E, hE⟩ := epochs_add (callMeetsServeRound N) (epochs_fewer hE (by rw [Nat.succ_mul (K + 1), Nat.add_comm]) : r.EpochsBetween (callMeetsServeRound N + (K + 1) * callMeetsServeRound N) s T')
    have sv := epochs_le E
    obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := callMeetsServe_round Op n8 hH hN hJ hu hE' W U Q Q' E (epochs_le hE)
    · exact ih (fun t k1 k2 => W t (by omega) k2) (fun t k1 k2 => U t (by omega) k2) h1 h2 (by omega) hE
    · exact ih (fun t k1 k2 => W t (by omega) k2) (fun t k1 k2 => U t (by omega) k2) h1 h2 (by omega) hE

/-- The epochs of the whole stretch. -/
def callMeetsServeEpochs (n J N : ℕ) : ℕ := (2 * n + 1 + 1) * callMeetsServeRound N + (1 + darkEpochs J N)

/-- **While another follower than `g` rests at `Ξ` and `g` is on its row or lower, the start does not stay open**, whatever the places and targets of the leaders are, and however many followers are under way. -/
theorem callMeetsServe_ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (P : CallMeetsServeTop r α c Ξ l s)
    (W : ∀ t, s ≤ t → t ≤ T → CallMeetsServeWin r α c Ξ g t) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) : False := by
  obtain ⟨T', E, E'⟩ := epochs_add _ hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add 1 E'
  have h1 := epochs_le E₁
  exact callMeetsServe_count Op n8 hH hN hJ hu (epochs_earlier h1 E₂) (2 * w.1.n + 1) (M := 0) (M' := 0) W (fun t h1 h2 => callMeetsServe_tail Op hH hN hJ W P h1 (epochs_earlier h2 E')) (.inl rfl) (.inl rfl) (by omega) E

/-! ## 7. The service goes on: item (1) -/

/-- **Nobody waits any more**, a condition on the places and targets at `t`: no follower but `g` rests at `Ξ`; `l` is, with its target, not above `Ξ`; and no follower is, with its target, lower than `Ξ - 2κ - 1`. -/
def CallMeetsServeNone (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ CallMeetsLeftEx r α c Ξ g t ∧ CallMeetsServeTop r α c Ξ l t ∧ ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2

/-- **The service goes on**, with whatever `I` is kept by an event while another follower rests at `Ξ` and `g` reads no pattern of the final phase: in an open start `CallMeetsServeNone` comes, or `g` reads such a pattern, at a time at which `I` holds. -/
theorem callMeetsServe_last {I : ℕ → Prop} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (base : ∀ t, I t → CallMeetsLeftBase r α c Ξ g t)
    (step : ∀ t, s ≤ t → t < T → I t → CallMeetsLeftEx r α c Ξ g t → ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) → I (t + 1)) (i0 : I s) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ I t ∧ (CallMeetsServeNone r α c Ξ l g t ∨ CallMeetsLeftEx r α c Ξ g t ∧ CallMeetsServeReads r α c g t) := by
  by_contra no
  push Not at no
  have D := Op.duo
  have run : ∀ t, s ≤ t → t ≤ T → I t ∧ CallMeetsServeTop r α c Ξ l t ∧ CallMeetsServeWin r α c Ξ g t := by
    intro t h1
    have win : ∀ {τ}, s ≤ τ → τ ≤ T → I τ → CallMeetsServeTop r α c Ξ l τ → (∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c τ i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c τ i).2) →
        I τ ∧ CallMeetsServeTop r α c Ξ l τ ∧ CallMeetsServeWin r α c Ξ g τ := fun {τ} h1 h2 i P F => by
      obtain ⟨k1, k2⟩ := no τ ⟨h1, h2⟩ i
      have ex : CallMeetsLeftEx r α c Ξ g τ := by by_contra ex; exact k1 ⟨ex, P, F⟩
      exact ⟨i, P, ⟨base _ i, ex, k2 ex, F⟩⟩
    induction t, h1 using Nat.le_induction with
    | base => exact fun h2 => win le_rfl h2 i0 P F
    | succ t h1 ih =>
      intro h2
      obtain ⟨i, P, W⟩ := ih (by omega)
      have K := W.toCallMeetsLeftBase
      have stay := callMeetsServe_calm K D W.calm
      exact win (by omega) h2 (step t h1 h2 i W.ex stay) (P.next D.symm K W.ex) (callMeetsServe_floor W.floor K Op (by omega) n8 stay W.ex)
  exact callMeetsServe_ends Op n8 hH hN hJ hu P (fun t h1 h2 => (run t h1 h2).2.2) hE

/-- The colours of the followers in a `Cast`. -/
theorem callMeetsServe_hues (C : Cast r α c l l' a) : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f' := by
  obtain ⟨f, f', ⟨h1, h2⟩, h3⟩ := C.hues
  exact ⟨f, f', ⟨h1.1, h2.1⟩, h3⟩

/-- **Item (1) without the exception**: from `CallMeetsLeftCore` the start is over in time, or at one time nobody but `g` rests at `Ξ`, and `CallMeetsLeftCore` still holds. -/
theorem callMeetsServe_core (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsServeNone r α c Ξ l g t := by
  obtain ⟨t, h, I, k | ⟨ex, -, -, d, X, V⟩⟩ := callMeetsServe_last (I := CallMeetsLeftCore r α c b b' Ξ l l' g) Op n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.toCallMeetsLeftBase) (fun t _ h2 I ex _ => I.next Op h2.le n8 C ex) K P F hE
  · exact ⟨t, h, I, k⟩
  · exact absurd V (I.no_views Op.duo C ex)

/-- **Item (1) with the exception**: from `CallMeetsDropCore` the start is over in time, or at one time nobody but `g` rests at `Ξ`, or `g` rests and reads a pattern of the final phase, both leaders being exactly on their base columns, with the one pattern of `CallMeetsDropFits`; and `CallMeetsDropCore` still holds. -/
theorem callMeetsServe_dropCore (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsServeNone r α c Ξ l g t ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := by
  have D := Op.duo
  obtain ⟨t, h, I, k⟩ := callMeetsServe_last (I := CallMeetsDropCore r α c b b' Ξ l l' g) Op n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.toCallMeetsLeftBase) (fun t _ h2 I ex stay => I.next Op h2.le n8 stay ex) K P F hE
  refine ⟨t, h, I, k.imp id ?_⟩
  rintro ⟨⟨z, ⟨iz, zg⟩, hz⟩, R⟩
  obtain ⟨-, -, d, X, V⟩ := id R
  refine ⟨R, I.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_⟩
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-- `l` is held under `Ξ`. -/
theorem callMeetsServe_top (A : CallMeetsHeld r α c b Ξ l g t) : CallMeetsServeTop r α c Ξ l t := ⟨A.inn.2.2.le, by rw [A.rest]; exact A.inn.2.2.le⟩

/-- **Item (1) as asked, without the exception**: after `CallMeetsHeld`, the target of `g` being on its row or lower, the start is over in time, or at one time nobody but `g` rests at `Ξ`. -/
theorem callMeetsServe_held (A : CallMeetsHeld r α c b Ξ l g s) (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsServeNone r α c Ξ l g t := callMeetsServe_core K Op n8 hH hN hJ C (callMeetsServe_top A) A.floor hE

/-- **Item (1) as asked, with the exception.** -/
theorem callMeetsServe_heldDrop (A : CallMeetsHeld r α c b Ξ l g s) (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsServeNone r α c Ξ l g t ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := callMeetsServe_dropCore K Op n8 hH hN hJ C (callMeetsServe_top A) A.floor hE

/-- **What `CallMeetsServeNone` leaves**: a calm follower is, with its target, on its row or lower. -/
theorem CallMeetsServeNone.done (Z : CallMeetsServeNone r α c Ξ l g t) (K : CallMeetsLeftBase r α c Ξ g t) (hf : Inner w.1.n (plc r α c 0 f).1) (h : CallMeetsLeftCalm r α c Ξ f t) : CallMeetsLeftDone r α c Ξ f t := by
  by_cases fg : f = g
  · rw [fg]; exact K.low
  · exact h.resolve_left fun h => Z.1 ⟨f, ⟨hf, fg⟩, h⟩

/-- **Without the exception** all followers but at most one of each half are, with their targets, on their rows or lower. -/
theorem CallMeetsServeNone.two (Z : CallMeetsServeNone r α c Ξ l g t) (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') :
    ∃ y y', (Mate r α c b y ∧ Mate r α c b' y') ∧ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ y → f ≠ y' → CallMeetsLeftDone r α c Ξ f t := by
  obtain ⟨⟨y, ⟨my, h⟩, -⟩, y', ⟨my', h'⟩, -⟩ := K.half
  refine ⟨y, y', ⟨my, my'⟩, fun f hf n1 n2 => Z.done K.toCallMeetsLeftBase hf ?_⟩
  rcases callMeetsLeft_side D hf with m | m
  · exact h f m n1
  · exact h' f m n2

/-- **After the exception** all but at most one of the half of `b` and two of that of `b'`. -/
theorem CallMeetsServeNone.three (Z : CallMeetsServeNone r α c Ξ l g t) (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') :
    ∃ y y₁ y₂, (Mate r α c b y ∧ Mate r α c b' y₁ ∧ Mate r α c b' y₂) ∧ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ y → f ≠ y₁ → f ≠ y₂ → CallMeetsLeftDone r α c Ξ f t := by
  obtain ⟨y, ⟨my, h⟩, -⟩ := K.one
  obtain ⟨y₁, -, ⟨m₁, -, -⟩, ⟨h', -⟩ | ⟨y₂, ⟨m₂, -, h'⟩, -⟩⟩ := K.two
  · refine ⟨y, y₁, y₁, ⟨my, m₁, m₁⟩, fun f hf n1 n2 _ => Z.done K.toCallMeetsLeftBase hf ?_⟩
    rcases callMeetsLeft_side D hf with m | m
    · exact h f m n1
    · exact h' f m n2
  · refine ⟨y, y₁, y₂, ⟨my, m₁, m₂⟩, fun f hf n1 n2 n3 => Z.done K.toCallMeetsLeftBase hf ?_⟩
    rcases callMeetsLeft_side D hf with m | m
    · exact h f m n1
    · exact h' f m n2 n3

/-! ## 8. The smaller residual -/

/-- **The states that are left**, conditions on the places and targets at the one time `t`: nobody but `g` rests at `Ξ`, and `CallMeetsLeftCore` holds; or the exception held at the coincidence `u`, `CallMeetsDropCore` holds, and nobody but `g` rests at `Ξ`, or `g` rests and reads
a pattern of the final phase, both leaders being exactly on their base columns, with the one pattern of `CallMeetsDropFits`. -/
def CallMeetsServeState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (u t : ℕ) : Prop :=
  (CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsServeNone r α c Ξ l g t) ∨
    CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsServeNone r α c Ξ l g t ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t)

/-- **What follows the coincidence**, up to `T`: it comes at a time `u` after `v`; at one time, not before `u`, one of the states of task 8085 holds; and at one time, not before `u`, `CallMeetsServeState` holds. -/
def CallMeetsServeAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u, v < u ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧
    (∃ t, (u ≤ t ∧ t ≤ T) ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)) ∧ ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsServeState r α c b b' Ξ a l l' g u t

/-- **Containment**: it implies the condition of task 8085. -/
theorem CallMeetsServeAfter.old (h : CallMeetsServeAfter r α c b b' Ξ a l l' g v T) : CallMeetsDropAfter r α c b b' Ξ a l l' g v T := by
  obtain ⟨u, h1, h2, ⟨t, ⟨h3, h4⟩, h5⟩, -⟩ := h
  exact ⟨u, t, ⟨h1, h3, h4⟩, h2, h5⟩

/-- **The exact hit, any place and target of `l'`**: the start is over in time, or `CallMeetsServeAfter`.  The argument starts at the coincidence, so it settles `CallMeetsHeld` and `CallMeetsColumn` at once. -/
theorem callMeetsServe_exact {T₀ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀)
    (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T) : CallMeetsServeAfter r α c b b' Ξ a l l' g v T := by
  have D := Op.duo
  have le := epochs_le hE'
  have Op₀ : Opn r α c e b b' l l' T₀ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, neg, near⟩ := callMeetsLeft_meets Op₀ n8 hH hN hJ C V dn A hE
  have E' := epochs_earlier (epochs_le E) hE'
  have top : CallMeetsServeTop r α c Ξ l u := ⟨Mo.high.2.le, by rw [lev.1]; exact Mo.high.2.le⟩
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · have tm := team_le D fun β p hp => by
      rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
      · rw [k, k']; exact neg.le
      · rw [k, k']; exact drop.1.1.le
    have K := callMeetsDrop_start D n8 fall M tm lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsDrop_state Op₀ n8 hH hN hJ C M.first.1 Mo near K E
    obtain ⟨t', h4, h5⟩ := callMeetsServe_dropCore K Op n8 hH hN hJ C top Mo.floor E'
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inr ⟨drop, h3⟩⟩, t', h4, .inr ⟨drop, h5⟩⟩
  · have inside : ∀ β p, Leads (plc r α c u) β p → offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact neg.le
      · obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
        · rw [h]; exact (SevenOver.offs_self _).le
        · have sp := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
          rw [e1, parted_offs_ray D.b0']
          nlinarith [sp.1]
    have K := callMeetsLeft_start D n8 fall P M (team_le D inside) lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op₀ n8 hH hN hJ C M Mo P fall lev neg near drop E
    obtain ⟨t', h4, h5⟩ := callMeetsServe_core K Op n8 hH hN hJ C top Mo.floor E'
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inl h3⟩, t', h4, .inl h5⟩

/-- **After every exact hit `CallMeetsServeAfter` holds**, up to `T`, for either leader. -/
def CallMeetsServeAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsServeAfter r α c β β' Ξ a p p' g v T

/-- It contains the condition of task 8085. -/
theorem CallMeetsServeAll.old (h : CallMeetsServeAll r α c b b' Ξ a l l' O v T) : CallMeetsDropAll r α c b b' Ξ a l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsServeAll` holds at every departure**, girt team or not. -/
theorem callMeetsServe_all {T₀ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀) (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T) : CallMeetsServeAll r α c b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsServe_exact Op n8 hH hN hJ C V dn A hE hE'
  · exact callMeetsServe_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE hE'
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsDropRest` of task 8085, with `CallMeetsServeAll` after the departure. -/
def CallMeetsServeRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsServeAll r α c b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8085. -/
theorem CallMeetsServeRest.old (h : CallMeetsServeRest r α c b b' H Ξ a e l l' s t T) : CallMeetsDropRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- The epochs of the join: those of task 8043 with `J` larger by the epochs of the stretch. -/
def callMeetsServeJoin (n J N : ℕ) : ℕ := callMeetsJoin (J + callMeetsServeEpochs n J N) N

theorem callMeetsServe_more (J X N : ℕ) : callMeetsEpochs J N + X ≤ callMeetsEpochs (J + X) N := by
  unfold callMeetsEpochs restEpochs darkEpochs
  have : J * (J + N + 5) ≤ (J + X) * (J + X + N + 5) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsServeJoin` epochs, or in the first two epochs a leader calls and `CallMeetsServeRest` holds. -/
theorem callMeetsServe_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsServeJoin w.1.n J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsServeRest r α c b b' H Ξ a e l l' s t T := by
  have hJ' : Hₗ + 8 * (palette w.1.col).card + 10 ≤ ((J + callMeetsServeEpochs w.1.n J N : ℕ) : ℝ) * (δ / α) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (callMeetsServeEpochs w.1.n J N)) D.step_pos.le]
  refine callMeetsLeft_over_or_of D n8 hF hH hN hJ' C S F hk hE fun Op _ _ _ V h => ?_
  obtain ⟨T₀, E, E'⟩ := epochs_add _ (epochs_fewer h (callMeetsServe_more J _ N))
  exact callMeetsServe_all Op n8 hH hN hJ C V E E'

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsDrop_over_or_never` of task 8085, with `CallMeetsServeRest` in place of `CallMeetsDropRest`. -/
theorem callMeetsServe_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsServeJoin w.1.n J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsServeRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsDrop_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsServe_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsServe
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
