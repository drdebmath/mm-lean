module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeets

/-!
# Even teams, C1 with three or more colours: the four states after the coincidence

Hub task 8065, after 8043 (`SevenLastManyEightCallMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallMeetsRest` becomes smaller.  Of the four states of `CallMeetsState`, `CallMeetsColumn` and `CallMeetsTurned` are
impossible but for one exception, a condition on the one time of the coincidence; `CallMeetsServed` keeps the facts of `CallMeetsKept`.  What follows `CallMeetsHeld` with `g` at rest, and an admitted run, are open.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` let `l`, `l'` be the leaders of the halves of `b`, `b'`.  After the exact hit (`CallHitLeftExact`: the follower `g`, the nearest of the half of `b`, has left `Ξ` downwards, all other followers rest at
`Ξ`, and `l` does not go to the signal point for `g`) the start is over in time, or the coincidence `CallHitLeftMeets` comes at a time `u` (`g` exactly on its row, `l` on the ray to a signal point for the next follower).  Here (`callMeetsLeft_exact`):
**the start is over within the same `callMeetsEpochs` epochs, or after the coincidence, at one time `t`, one of these holds**:

1. **`CallMeetsLeftState`**: `CallMeetsHeld` with `g` at rest on its row, or `CallMeetsServed` with the facts of `CallMeetsKept` (`l` is, with its target, not above `Ξ`, `g` is on its row or lower with its target under it, and no follower is, with its target, lower than `Ξ - 2κ - 1`); and in both `CallMeetsLeftCore`: no follower
   has a target above its place, and **in each half at most one follower is neither at rest at `Ξ` nor, with its target, on its row or lower**;
2. **the exception**: `CallMeetsLeftDrop` held at the coincidence, and one of the four states holds at `t`, the last two with the facts of `CallMeetsKept` (`CallMeetsLeftRare`).  `CallMeetsLeftDrop`: `l'` is strictly inside its base column, its target
   is straight under it, and **a signal point for a follower of its half lies on this vertical way**.

So without the exception neither `CallMeetsColumn` nor `CallMeetsTurned` occurs.

## Why

* **A count** (`CallMeetsLeftCore.count`).  In `CallMeetsColumn` and `CallMeetsTurned` a final phase is read in which only `g` may have a wrong colour `d` (`callMeets_final`).  Another follower `z` rests at `Ξ`, and `g` is on its row or lower; so the
  pattern has its rows higher than those of `Ξ`, and the rank of `d` is at least the sum of the ranks of `z` and `g` and `1`.  In `Cast` then at least three followers other than `g` are strictly between their rows and `Ξ`.
* **One for each half** (`CallMeetsLeftCore.next`).  A leader calls a follower from `Ξ` only from a signal point for it.  After that it stays on the ray to such points, or goes level and not inwards, or is outside, or more than `1/3` lower; on all these
  ways it meets no signal point for a follower that waits still.  A new follower is called on a good look only when all nearer ones are on their rows.  So at most one follower of each half is under way, and there are never three.
* **The way of `l'` before the coincidence** (`CallMeetsLeftFirst`).  Its followers rest at `Ξ` and it has only bad looks: it is on the ray to a point for a nearest follower, or level, outside, low, or straight down.  Only on the last way may it meet a
  signal point; this is the exception.
* **The facts kept** (`callMeetsLeft_leaves`): the proof of `CallMeetsHeld.leaves` with a further invariant.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from
Open says "or the start is over up to `T`".  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Core* is `K : CallMeetsLeftCore`, *Base* is `K : CallMeetsLeftBase` (Core without the count of followers under way), *Ex* is
`ex : CallMeetsLeftEx` (another follower than `g` rests at `Ξ`), *First* is `P : CallMeetsLeftFirst`, *Out* is `M : CallMeetsOut`, *Kept* is `K : CallMeetsKept`.  *Columns* are `5 ≤ n`, `n` even, a base, two followers' columns of its half, and ranks from
`1` to `κ`.  *Mates* are Duo, `hf`, `hg` (two followers of the half of `b'`), and `hq`, `hq'` (ranks from `1` to `κ`) where they occur.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsLeft_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T` | PROVED here, over time: `CallMeetsLeftAfter` (the coincidence, then 1 or 2 above) |
| **`callMeetsLeft_all`** | Open, Eight, Low, Sizes, Cast, Off, `callMeetsEpochs` epochs from `v` | PROVED here, over time: `CallMeetsLeftAll`, for either leader |
| **`callMeetsLeft_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callMeetsJoin` epochs from `v` | PROVED here, over time: over, or `CallMeetsLeftRest` |
| `callMeetsLeft_over_or_of` | as `callMeetsLeft_over_or`, but without fixing the last condition: `all` (every departure with `callMeetsEpochs` epochs after it has `I`) | PROVED here, over time: over, or the conditions of `CallMeetsLeftRest` with `I` for `CallMeetsLeftAll` |
| `callMeetsLeft_meets` | as `callMeetsLeft_exact` | PROVED here, over time: the coincidence, with the ways of `l` and `l'` |
| `callMeetsLeft_state` | Open, Eight, Low, Sizes, Cast, `M : CallHitLeftMeets`, Out, First, `fall` (`g` has no higher target), `lev`, `neg`, `near` (`l` goes level and not inwards, is strictly inside, at most `1/3`), `drop` (not `CallMeetsLeftDrop`), all at `u`, `callMeetsWay + restEpochs` epochs | PROVED here, over time: `CallMeetsLeftState` |
| **`callMeetsLeft_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsLeftRest` are OPEN |
| **`CallMeetsLeftRest.old`**, `CallMeetsLeftAll.old`, `CallMeetsLeftAfter.old` | `h` (the new residual, the new conditions) | PROVED here: containment in those of task 8043 |
| **`CallMeetsLeftCore.no_column`** | Core, Duo, Cast | PROVED here, one state: `CallMeetsColumn` fails |
| **`CallMeetsLeftCore.no_turn`** | Core, Duo, Cast | PROVED here, one state: `CallMeetsTurned` fails |
| `CallMeetsLeftCore.no_views` | Core, Duo, Cast, Ex, `V : Views` (`g` reads a pattern of the final phase) | PROVED here, one state: `False` |
| `CallMeetsLeftCore.count` | Core, Duo, Cast, `iz`, `zg`, `hz` (`z` is a follower, not `g`, and rests at `Ξ`), `hd` (`d` is in the palette), `oth`, `own` (all followers are at most `1/4` off the rows, `g` with `d`), `one` (`z` and `g`, if both off, have one colour) | PROVED here, one state: `False` |
| `CallMeetsLeftBase.count` | Base, Duo, Cast, `iz`, `zg`, `hz`, `hd`, `oth`, `own`, `one` (as in `CallMeetsLeftCore.count`) | PROVED here, one state: the ranks, and who is not calm |
| `callMeetsLeft_column` | Duo, `ig` (`g` is a follower), `h : CallMeetsColumn` | PROVED here, one state: the hypotheses of `count` |
| `callMeetsLeft_last` | Duo, Cast | PROVED here: every robot has the colour `a` or is a follower of another colour |
| `callMeetsLeft_hues` | Duo, Cast, `key` (the ranks), `foe` (all followers but `g` of other colours than `a` have that of `z`) | PROVED here: `False` |
| `CallMeetsLeftCore.next` | Core, Open, Now, Eight, Cast, Ex | PROVED here, one event |
| `CallMeetsLeftBase.half_next` | Base, `one : CallMeetsLeftOne` (of `b'`), Open, Now, Ex, `ev` (what `foll` says of each follower) | PROVED here, one event, one half |
| `CallMeetsLeftBase.look` | Base, Open, Now, Ex, `hy`, `done` (as in `way`), `hl` (`l'` looks), `W` (`y` is calm after the event, or `l'` is bound to `y`) | PROVED here, one look |
| `CallMeetsLeftBase.way` | Base, Open, Now, Ex, `hy` (a follower of the half), `done` (what is down stays down), `W` (the way of the leader at `t`) | PROVED here, one event |
| `CallMeetsLeftBase.foll` | Base, Open, Now, Eight, `stay` (`g` keeps its target while both leaders are on their base columns), Ex, `hi` (a follower) | PROVED here, one event |
| `CallMeetsLeftCore.foll` | Core, Open, Now, Eight, Cast, Ex, `hi` (a follower) | PROVED here, one event |
| `CallMeetsLeftCalm.next` | `h` (calm), Duo, `hf` (a follower of the half), `k` (what `foll` says) | PROVED here, one event |
| `CallMeetsLeftDone.next` | `h` (down), Duo, `k` (the target is kept or not higher than the place) | PROVED here, one event |
| `CallMeetsLeftBase.good` | Base, Duo, Ex, `hl` (`l'` looks), `hS` (with a good view) | PROVED here, one look |
| `callMeetsLeft_bad` | Open, Now, `hl` (`l'` looks), `home`, `hS` (no home line, no good view), `ig`, `low` (the follower `g` is at `Ξ` or lower) | PROVED here, one look |
| `CallMeetsLeftOne.at_point` | `K : CallMeetsLeftOne`, Duo, `hy`, `rest` (`y` is a follower of the half and rests at `Ξ`), `hk`, `h` (the leader is on a signal point for `y`) | PROVED here, one state |
| `CallMeetsLeftBase.no_home` | Base, Duo, Ex | PROVED here, one state |
| `CallMeetsLeftFree.bound` | `F : CallMeetsLeftFree`, Duo, `hy` (`y` is a follower of the half), `hk`, `h` (the leader is on a signal point for `y`) | PROVED here, one state |
| `CallMeetsLeftBound.same` | `B : CallMeetsLeftBound` for `y₁`, Duo, `hy`, `m₁` (two followers of the half), `rest` (`y` rests at `Ξ`), `hk`, `h` (as in `bound`) | PROVED here, one state: `y = y₁` |
| `CallMeetsLeftCore.symm` | Core | PROVED here |
| `callMeetsLeft_first` | Duo, Off, `rest` (the followers of the half of `b'` are at `Ξ`) | PROVED here, one state: First at `v` |
| `CallMeetsLeftFirst.next` | First, Open, Now, `home`, `hS` (no home line, no good view of `l'`), `ig`, `low` (the follower `g` is at `Ξ` or lower) | PROVED here, one event |
| `callMeetsLeft_start` | Duo, Eight, `W` (`g` has no higher target), First, `M : CallHitLeftMeets`, `tm : Team`, `lev` (`l` goes level and not inwards), `no` (not `CallMeetsLeftDrop`) | PROVED here, one state: Core at the coincidence |
| `callMeetsLeft_gone` | Out at `s`, Open, `pos` (`l` is outside at `s`), `s ≤ t`, Now | PROVED here, over time: `l` is outside at `t` |
| `callMeetsLeft_held` | Out and Core at `s`, Open, Eight, Cast, `ex` (`CallMeetsHeld` or `CallMeetsColumn` at some time from `s` to `T`) | PROVED here, over time: `CallMeetsHeld` with Core |
| `callMeetsLeft_leaves` | `A : CallMeetsHeld` at `s`, Open, `hg` (`g` is a follower of this half), Low, Sizes, `lt` (the target of `g` is lower than its row), `i0`, `step` (`I` holds at `s` and is kept while Ex), `restEpochs` epochs | PROVED here, over time: `CallMeetsServed` or `CallMeetsTurned`, with Kept and `I` |
| `callMeetsLeft_ends` | Kept at `s`, Open, Low, Sizes, `lt` (`g` is under its row), `iz`, `zg`, `hz` (as in `count`), `i0`, `step`, `darkEpochs` epochs | PROVED here, over time: `CallMeetsTurned` with Kept and `I` |
| `callMeetsLeft_level` | `tm : Team`, `ho` (`n` even), Eight, `hI`, `lv` (a service of the level `Ξ` fits the view of `i`), `hc`, `cf` (the shown colours are in the palette, all but that of `i` right), `hp`, `hi`, `o` (the leader of the half of the follower `i`), `k1`, `k2`, `h1` (it is on a signal point for `i` of a level `Y`), `h2` (the others of the half are at `Y` or on their rows), `h3 : Ξ ≤ Y` | PROVED here, one state: `Y = Ξ` |
| `callMeetsLeft_side` | Duo, `hf` (a follower) | PROVED here: it is of one of the halves |
| `callMeetsLeft_point`, `callMeetsLeft_same`, `callMeetsLeft_low`, `callMeetsLeft_far` | Mates (one follower in the first); `h` (one distance); `near` (the first is not farther); `le` (the point of the second is not higher) | PROVED here |
| `callMeetsLeft_deep` | Columns, `near` (the first is not farther) | PROVED here |
| `callMeetsLeft_near` | Columns, `le` (the signal point of the second is not higher) | PROVED here |
| `callMeetsLeft_ray` | `s0`, `s1` (`0 ≤ s ≤ 1`), `h` (the point is not over `Ξ`) | PROVED here |
| `CallMeetsLeftSig`, `CallMeetsLeftDone`, `CallMeetsLeftCalm`, `CallMeetsLeftFree`, `CallMeetsLeftBound`, `CallMeetsLeftOne`, `CallMeetsLeftBase`, `CallMeetsLeftCore`, `CallMeetsLeftEx`, `CallMeetsLeftFirst`, `CallMeetsLeftDrop`, `CallMeetsLeftState`, `CallMeetsLeftRare`, `CallMeetsLeftAfter`, `CallMeetsLeftAll`, `CallMeetsLeftRest` | | DEFINED |
| What follows `CallMeetsHeld` with `g` at rest, with or without Core (item 1 of the task) | | OPEN |
| What follows `CallMeetsServed` with Kept, with or without Core | | OPEN |
| `CallMeetsLeftDrop` does not occur at the coincidence, or what follows `CallMeetsColumn` and `CallMeetsTurned` after it | | OPEN |
| An admitted run that reaches the exact hit, or that none does (item 4 of the task) | | OPEN |
| `CallMeetsLeftRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches the exact hit, the coincidence, the exception, one of the states or `CallMeetsLeftRest` is given in Lean, and none is known to us; no run was searched and nothing was simulated.  So it is **not** proved that the new residual is
strictly smaller on the states that runs reach.  Every row marked PROVED is a proof; there is no computation in this file.

(Task 8085 split some proofs of this file into lemmas that need Base only; no statement of task 8065 was changed but that `half_next`, `way`, `good` and `no_home` now ask for less.)

## Not covered here

* **`CallMeetsHeld` with `g` at rest on its row** (item 1 of the task): that the service goes on.  Known here is only that at that time at most one follower of each half is under way, if the exception did not hold.
* **`CallMeetsServed`**, now with the facts of `CallMeetsKept`: all other followers have been called while the scheduler kept `g` on its row with a lower target.  What follows when `g` goes on is open.
* **The exception `CallMeetsLeftDrop`**: whether an admitted run has it at the coincidence, and, if so, what follows any of the four states; `CallMeetsColumn` and `CallMeetsTurned` are left only there.
* **An admitted run** that reaches the exact hit, or a proof that none does (item 4 of the task).
* **`CallMeetsLeftRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit
  `CallMeetsLeftAfter` holds, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then 1 or 2 of the result above comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in tasks 8023 and 8043;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **`CallMeetsLeftAll` speaks of times after `v`**, up to `T`, not of the state at `v`.  Each of the states, and the exception, is a condition on one time.  Cases 3 and 4 of the residual speak, as in task 7892, also of a later time up to `T`.
* So `callMeetsLeft_over_or` and `callMeetsLeft_over_or_never` keep an alternative.  They need the epochs of task 8043, `callMeetsJoin`, and no more.
* `CallMeetsLeftRest` does not repeat the conditions of `OldLoose` on times after `t`.
* Items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsJoin` epochs left before `T`: `callMeetsLeft_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallMeetsLeft

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate)
open SevenLastAloneAfter (darkEpochs)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le Foe Kin)
open SevenLastManyEightCalls (callEpochs UnderLine)
open SevenLastManyEightMove (shown_eq over_or_loose)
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

/-! ## 1. Heights of signal points -/

section places

variable {n κ : ℕ} {b Ξ u u' s : ℝ} {q q' : ℕ} {S : ℝ × ℝ}

/-- **No signal point for a column `u` that is not farther than `u'` is lower than the one of the last rank for `u'`.** -/
theorem callMeetsLeft_deep (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own b u') (hf' : Foll n u')
    (near : |u - b| ≤ |u' - b|) (h1 : 1 ≤ q) (h2 : q ≤ κ) : (sig n κ b Ξ u' κ).2 ≤ (sig n κ b Ξ u q).2 := by
  obtain ⟨i, i1, i2, d, H⟩ := SevenLastPairLost.sig_polar hn ho hb hu o hf κ
  obtain ⟨i', i1', i2', d', H'⟩ := SevenLastPairLost.sig_polar hn ho hb hu' o' hf' κ
  have hκ : 1 ≤ κ := h1.trans h2
  have ii : i ≤ i' := by rw [d, d'] at near; exact_mod_cast near
  have m := theta_mem i1 i2 h1 h2
  have m' := theta_mem i1' i2' hκ le_rfl
  have t : theta n κ i q ≤ theta n κ i' κ := by
    rcases ii.eq_or_lt with rfl | lt
    · have a2 : (q : ℝ) ≤ κ := by exact_mod_cast h2
      unfold theta
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact (callMeets_theta (by omega) lt h2 hκ (by omega)).le
  have k := ((H q).2 h1 h2 Ξ).2
  have k' := ((H' κ).2 hκ le_rfl Ξ).2
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [m.1, Real.pi_pos]) m'.2.le t
  linarith

/-- **A signal point that is not higher is for a column that is not nearer.** -/
theorem callMeetsLeft_near (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own b u') (hf' : Foll n u')
    (h1 : 1 ≤ q) (h2 : q ≤ κ) (h3 : 1 ≤ q') (h4 : q' ≤ κ) (le : (sig n κ b Ξ u' q').2 ≤ (sig n κ b Ξ u q).2) : |u - b| ≤ |u' - b| := by
  obtain ⟨i, i1, i2, d, H⟩ := SevenLastPairLost.sig_polar hn ho hb hu o hf κ
  obtain ⟨i', i1', i2', d', H'⟩ := SevenLastPairLost.sig_polar hn ho hb hu' o' hf' κ
  by_contra far
  have far := not_le.1 far
  have ii : i' < i := by rw [d, d'] at far; exact_mod_cast far
  have m := theta_mem i1 i2 h1 h2
  have m' := theta_mem i1' i2' h3 h4
  have k := ((H q).2 h1 h2 Ξ).2
  have k' := ((H' q').2 h3 h4 Ξ).2
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [m'.1, Real.pi_pos]) m.2.le (callMeets_theta (n := n) (by omega) ii h4 h1 (by omega))
  linarith

/-- The points of a ray are between its end and the level. -/
theorem callMeetsLeft_ray (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : S.2 ≤ Ξ) : S.2 ≤ (onWay b Ξ S s).2 ∧ (onWay b Ξ S s).2 ≤ Ξ := by
  constructor
  · show S.2 ≤ Ξ + s * (S.2 - Ξ); nlinarith
  · show Ξ + s * (S.2 - Ξ) ≤ Ξ; nlinarith

end places

/-! ## 2. The state -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f p y z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v : ℕ} {O : Finset (Fin w.1.n)}

/-- The signal point of the rank `q` for `f`, for the level `Ξ`. -/
def CallMeetsLeftSig (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (f : Fin w.1.n) (q : ℕ) : ℝ × ℝ := sig w.1.n (palette w.1.col).card β Ξ (plc r α c 0 f).1 q

/-- `f` is, with its target, on its row or lower. -/
def CallMeetsLeftDone (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t f).2 ≤ rowOf w.1.col Ξ f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col Ξ f

/-- `f` rests at `Ξ`, or it is, with its target, on its row or lower.  So a follower that is not calm has been called and is not down yet, or its target is above its row. -/
def CallMeetsLeftCalm (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := CallMeetsRests r α c Ξ f t ∨ CallMeetsLeftDone r α c Ξ f t

/-- **Ways of a leader `p` on which it calls at most one follower**, all being calm: along one ray, to a signal point for `k`, all nearer followers being down; or level and not inwards; or not inside its base column; or straight down, with no signal
point for a follower of its half on the rest of this way. -/
def CallMeetsLeftFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ k q s s', (Mate r α c β k ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ (plc r α c t p = onWay β Ξ (CallMeetsLeftSig r α c β Ξ k q) s ∧
      tgt r α c t p = onWay β Ξ (CallMeetsLeftSig r α c β Ξ k q) s') ∧ ∀ f, Mate r α c β f → |(plc r α c 0 f).1 - β| < |(plc r α c 0 k).1 - β| → CallMeetsLeftDone r α c Ξ f t) ∨
  ((tgt r α c t p).2 = (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨
  (0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1) ∨
  (((tgt r α c t p).1 = (plc r α c t p).1 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) ∧ ∀ f q, Mate r α c β f → (1 ≤ q ∧ q ≤ (palette w.1.col).card) →
      (CallMeetsLeftSig r α c β Ξ f q).1 = (plc r α c t p).1 → ¬ ((tgt r α c t p).2 ≤ (CallMeetsLeftSig r α c β Ξ f q).2 ∧ (CallMeetsLeftSig r α c β Ξ f q).2 ≤ (plc r α c t p).2))

/-- **Ways of a leader `p` on which it calls nobody but `y`**, as long as `y` is not down: not lower than the lowest signal point for `y`, all nearer followers being down; or level and not inwards, on the height of a signal point for `y`; or outside; or
more than `1/3` under `Ξ`. -/
def CallMeetsLeftBound (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p y : Fin w.1.n) (t : ℕ) : Prop :=
  ((∀ f, Mate r α c β f → |(plc r α c 0 f).1 - β| < |(plc r α c 0 y).1 - β| → CallMeetsLeftDone r α c Ξ f t) ∧
      (CallMeetsLeftSig r α c β Ξ y (palette w.1.col).card).2 ≤ (plc r α c t p).2 ∧ (CallMeetsLeftSig r α c β Ξ y (palette w.1.col).card).2 ≤ (tgt r α c t p).2) ∨
  (∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ ((plc r α c t p).2 = (CallMeetsLeftSig r α c β Ξ y q).2 ∧ (tgt r α c t p).2 = (CallMeetsLeftSig r α c β Ξ y q).2) ∧
      offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨
  (0 < offs β (plc r α c t p).1 ∧ 0 < offs β (tgt r α c t p).1) ∨
  ((plc r α c t p).2 < Ξ - 1 / 3 ∧ (tgt r α c t p).2 < Ξ - 1 / 3)

/-- **At most one follower `y` of the half of `β` is not calm**, and its leader `p` is on a way on which this stays so. -/
def CallMeetsLeftOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ y, (Mate r α c β y ∧ ∀ f, Mate r α c β f → f ≠ y → CallMeetsLeftCalm r α c Ξ f t) ∧ ((CallMeetsLeftCalm r α c Ξ y t ∧ CallMeetsLeftFree r α c β Ξ p t) ∨ CallMeetsLeftBound r α c β Ξ p y t)

/-- **The part that does not count the followers under way**: `g` is, with its target, on its row or lower, and no follower rises. -/
structure CallMeetsLeftBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c 0 g).1
  low : CallMeetsLeftDone r α c Ξ g t
  falls : ∀ i, Inner w.1.n (plc r α c 0 i).1 → (tgt r α c t i).2 ≤ (plc r α c t i).2

/-- **What is kept after the coincidence**, a condition on the places and targets at `t`: `g` is, with its target, on its row or lower; no follower rises; and in each half at most one follower is not calm. -/
structure CallMeetsLeftCore (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop extends CallMeetsLeftBase r α c Ξ g t where
  half : CallMeetsLeftOne r α c b Ξ l t ∧ CallMeetsLeftOne r α c b' Ξ l' t

/-- Another follower than `g` rests at `Ξ`. -/
def CallMeetsLeftEx (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop := ∃ z, (Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t

/-- The halves may be exchanged. -/
theorem CallMeetsLeftCore.symm (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) : CallMeetsLeftCore r α c b' b Ξ l' l g t := ⟨K.toCallMeetsLeftBase, K.half.symm⟩

/-- Every follower is in one of the two halves. -/
theorem callMeetsLeft_side (D : Duo r α c e b b' l l') (hf : Inner w.1.n (plc r α c 0 f).1) : Mate r α c b f ∨ Mate r α c b' f := by
  by_cases h : Own b (plc r α c 0 f).1
  · exact .inl ⟨hf, h⟩
  refine .inr ⟨hf, ?_⟩
  unfold Own at h ⊢
  have ne := D.ne
  rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> rw [h1] at h ne <;> rw [h2] at ne ⊢
  · exact absurd rfl ne
  · linarith
  · linarith
  · exact absurd rfl ne

/-! ## 3. The count: no pattern of the final phase fits the view of `g` -/

/-- The colour `a` is the last. -/
theorem callMeetsLeft_last (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (j : Fin w.1.n) : w.1.col j = a ∨ Foe r α c a j := by
  rcases Settle.inner_or D.n5 (D.cells 0) j with hj | ⟨β, hj⟩
  · exact or_iff_not_imp_left.2 fun h => ⟨hj, h⟩
  · exact .inl (C.leads D β j hj)

/-- **The colours**: with these ranks some follower besides `g` has a further colour, neither `a` nor that of `z`. -/
theorem callMeetsLeft_hues (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (key : rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) a)
    (foe : ∀ f, Foe r α c a f → f ≠ g → w.1.col f = w.1.col z) : False := by
  have last := callMeetsLeft_last (l := l) (l' := l') D C
  have kz : 1 ≤ rk (palette w.1.col) (w.1.col z) := rk_pos (mem_palette _ _)
  have kg : 1 ≤ rk (palette w.1.col) (w.1.col g) := rk_pos (mem_palette _ _)
  obtain ⟨f, f', ⟨hf, hf'⟩, ff⟩ := C.hues
  have gz : w.1.col g ≠ w.1.col z := fun e' => by
    refine ff ?_
    have : ∀ f, Foe r α c a f → w.1.col f = w.1.col z := fun f hf => by
      by_cases fg : f = g
      · rw [fg, e']
      · exact foe f hf fg
    rw [this f hf, this f' hf']
  have gz' : rk (palette w.1.col) (w.1.col g) ≠ rk (palette w.1.col) (w.1.col z) := fun e' => gz (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) e')
  have card : (palette w.1.col).card ≤ 3 := by
    refine (Finset.card_le_card (t := {a, w.1.col g, w.1.col z}) fun x hx => ?_).trans Finset.card_le_three
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases last j with h | h
    · exact .inl h
    · by_cases jg : j = g
      · exact .inr (.inl (by rw [jg]))
      · exact .inr (.inr (foe j h jg))
  have := rk_le (palette w.1.col) a
  omega

/-- **What a pattern of rows with some colour `d` for `g` asks**, while another follower `z` rests at `Ξ`: the rank of `d` is larger than the sum of those of `z` and `g`, and every other follower that is calm has the rank of `z`.  `one`: if `z` and `g`
are both off these rows, they are shown with one colour. -/
theorem CallMeetsLeftBase.count (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z t)
    {d : Fin w.1.m} {X : ℝ} (hd : d ∈ palette w.1.col) (oth : ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4)
    (own : |(plc r α c t g).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4) (one : (plc r α c t z).2 ≠ rowOf w.1.col X z → (plc r α c t g).2 ≠ row X (rk (palette w.1.col) d) → w.1.col z = d) :
    (rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) d ∧ rk (palette w.1.col) d ≤ rk (palette w.1.col) a) ∧
      ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col z) → ¬ CallMeetsLeftCalm r α c Ξ f t := by
  have R : ∀ Y f, rowOf w.1.col Y f = Y - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := fun _ _ => rfl
  have Rd : row X (rk (palette w.1.col) d) = X - ((rk (palette w.1.col) d : ℝ) + 1 / 2) := rfl
  have z1 := abs_le.1 (oth z zg iz)
  have g1 := abs_le.1 own
  have g2 := K.low.1
  have kz : 1 ≤ rk (palette w.1.col) (w.1.col z) := rk_pos (mem_palette _ _)
  have kg : 1 ≤ rk (palette w.1.col) (w.1.col g) := rk_pos (mem_palette _ _)
  have kz' : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col z) := by exact_mod_cast kz
  rw [hz.2] at z1 one
  rw [R] at z1 g2 one
  rw [Rd] at g1 one
  have key : rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) d := by
    by_contra no
    have no : (rk (palette w.1.col) d : ℝ) ≤ rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g) := by exact_mod_cast (by omega : rk (palette w.1.col) d ≤ rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g))
    have ez := one (fun h => by linarith [g1.1]) (fun h => by linarith [z1.2])
    have : (rk (palette w.1.col) d : ℝ) = rk (palette w.1.col) (w.1.col z) := by rw [ez]
    have kg' : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast kg
    linarith [z1.2, g1.1]
  have last := callMeetsLeft_last (l := l) (l' := l') D C
  have da : rk (palette w.1.col) d ≤ rk (palette w.1.col) a := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    rcases last j with h | h
    · rw [h]
    · exact (C.last j h).le
  have loud : ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col z) → ¬ CallMeetsLeftCalm r α c Ξ f t := fun f fg hf ne k => by
    have f1 := abs_le.1 (oth f fg hf)
    rw [R] at f1
    rcases k with k | k
    · rw [k.2] at f1
      refine ne (congrArg _ (SevenLastFalls.rk_close (mem_palette _ f) (mem_palette _ z) (abs_lt.2 ⟨?_, ?_⟩))) <;> linarith [f1.1, f1.2, z1.1, z1.2]
    · have k1 := k.1
      rw [R] at k1
      linarith [f1.1, z1.2]
  exact ⟨⟨key, da⟩, loud⟩

/-- **While another follower rests at `Ξ`, the heights are no pattern of rows with some colour `d` for `g`.**  `one`: if `z` and `g` are both off these rows, they are shown with one colour.  In such a pattern three followers besides `g` would be called
and not down yet; but there are at most two. -/
theorem CallMeetsLeftCore.count (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z t)
    {d : Fin w.1.m} {X : ℝ} (hd : d ∈ palette w.1.col) (oth : ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4)
    (own : |(plc r α c t g).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4) (one : (plc r α c t z).2 ≠ rowOf w.1.col X z → (plc r α c t g).2 ≠ row X (rk (palette w.1.col) d) → w.1.col z = d) : False := by
  obtain ⟨⟨key, da⟩, loud⟩ := K.toCallMeetsLeftBase.count D C iz zg hz hd oth own one
  obtain ⟨y, ⟨-, hy⟩, -⟩ := K.half.1
  obtain ⟨y', ⟨-, hy'⟩, -⟩ := K.half.2
  have two : ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col z) → f = y ∨ f = y' := fun f fg hf ne => by
    by_contra no
    push Not at no
    rcases callMeetsLeft_side D hf with m | m
    · exact loud f fg hf ne (hy f m no.1)
    · exact loud f fg hf ne (hy' f m no.2)
  obtain ⟨h, h', ⟨hh, hh'⟩, hne⟩ := C.kin
  have kin : ∀ {h}, Kin r α c a h → h = y ∨ h = y' := fun {h} hh => two h (fun e => by rw [← e, hh.2] at key; omega) hh.1 (by rw [hh.2]; omega)
  have foe : ∀ f, Foe r α c a f → f ≠ g → w.1.col f = w.1.col z := fun f hf fg => by
    by_contra ne
    have h3 := two f fg hf.1 fun e => ne (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) e)
    have n1 : h ≠ f := hf.ne hh
    have n2 : h' ≠ f := hf.ne hh'
    rcases kin hh with k | k <;> rcases kin hh' with k' | k' <;> rcases h3 with k'' | k'' <;>
      first
        | exact hne (k.trans k'.symm)
        | exact n1 (k.trans k''.symm)
        | exact n2 (k'.trans k''.symm)
  exact callMeetsLeft_hues D C (key.trans da) foe

/-- **`g` reads no pattern of the final phase.** -/
theorem CallMeetsLeftCore.no_views (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (ex : CallMeetsLeftEx r α c Ξ g t) {d : Fin w.1.m} {X : ℝ}
    (V : SevenLastFalls.Views w.1.col (plc r α c t) g d X) : False := by
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := ex
  refine K.count D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-- **`g` does not turn**: `CallMeetsTurned` does not occur. -/
theorem CallMeetsLeftCore.no_turn (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) : ¬ CallMeetsTurned r α c Ξ g t :=
  fun ⟨_, _, ex, _, _, V⟩ => K.no_views D C ex V

/-- **In `CallMeetsColumn` the heights are a pattern of rows** with some colour `d` for `g`, in the form that `count` uses. -/
theorem callMeetsLeft_column (D : Duo r α c e b b' l l') (ig : Inner w.1.n (plc r α c 0 g).1) (h : CallMeetsColumn r α c b Ξ l g t) : ∃ z d X, ((Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t) ∧ d ∈ palette w.1.col ∧
    (∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4) ∧ |(plc r α c t g).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4 ∧
      ((plc r α c t z).2 ≠ rowOf w.1.col X z → (plc r α c t g).2 ≠ row X (rk (palette w.1.col) d) → w.1.col z = d) := by
  obtain ⟨-, low, ⟨z, ⟨mz, zg⟩, hz⟩, i, cc, V, X, hi, hc, cf, hF⟩ := h
  have fz := (mz.at D t).1.foll
  have fg := (D.inner t ig).foll
  have ig : g = i := by
    by_contra ne
    exact callMeets_final fz hz.2 fg low.1 hc (cf g ne fg) hF
  subst ig
  have E : ∀ f, off (palette w.1.col) X (((plc r α c t f).1, (plc r α c t f).2 - V), cc f) = (plc r α c t f).2 - row (X + V) (rk (palette w.1.col) (cc f)) := fun f => by
    unfold off row; ring
  have cz := cf z zg fz
  refine ⟨z, cc g, X + V, ⟨⟨mz.1, zg⟩, hz⟩, hc g, fun f ne hf => ?_, ?_, fun h1 h2 => ?_⟩
  · have h1 := (hF.1 _ (Shown.mem f) (D.inner t hf).foll).1
    rw [E, cf f ne (D.inner t hf).foll] at h1
    exact h1
  · have h1 := (hF.1 _ (Shown.mem g) fg).1
    rwa [E] at h1
  · have := ((hF.1 _ (Shown.mem g) fg).2 (by rw [E]; exact sub_ne_zero.2 h2)).1 _ (Shown.mem z) fz (by rw [E, cz]; exact sub_ne_zero.2 h1)
    rw [← cz]; exact this

/-- **No final phase fits the view of a follower**: `CallMeetsColumn` does not occur. -/
theorem CallMeetsLeftCore.no_column (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) : ¬ CallMeetsColumn r α c b Ξ l g t := fun h => by
  obtain ⟨z, d, X, ⟨⟨iz, zg⟩, hz⟩, hd, oth, own, one⟩ := callMeetsLeft_column D K.inn h
  exact K.count D C iz zg hz hd oth own one

/-! ## 4. One event -/

/-- **What a service asks, in the view of any robot `i`**, while one follower rests at `Ξ` and `g` is on its row or lower: a leader `p` that stands on a signal point for `i`, for some level `Y` not lower than `Ξ`, all other followers of its half being good for `Y`, has
`Y = Ξ`. -/
theorem callMeetsLeft_level (tm : Team (plc r α c t) w.1.col e) (ho : ¬ Odd w.1.n) (n8 : 8 ≤ w.1.n) {i : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {X V Y : ℝ} {k : ℕ} (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) (lv : X + V = Ξ)
    (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) (hp : Leads (plc r α c t) β p) (hi : Foll w.1.n (plc r α c t i).1) (o : Own β (plc r α c t i).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (h1 : plc r α c t p = sig w.1.n (palette w.1.col).card β Y (plc r α c t i).1 k)
    (h2 : ∀ j, Foll w.1.n (plc r α c t j).1 → Own β (plc r α c t j).1 → j ≠ i → (plc r α c t j).2 = Y ∨ (plc r α c t j).2 = rowOf w.1.col Y j) (h3 : Ξ ≤ Y) : Y = Ξ := by
  have n5 := tm.n5
  have pt := sig_point (Ξ := Y) n5 ho hp.1 (tm.onCol hi) o hi k1 k2
  rw [← h1] at pt
  have up : (plc r α c t p).2 ≤ Ξ := by
    rcases callHitLeft_reach hp hI lv with h | ⟨j, s, ⟨hj, oj⟩, ⟨s0, s1⟩, h, -⟩
    · rw [h]
    · have pj := sig_point (Ξ := Ξ) n5 ho hp.1 (tm.onCol hj) oj hj (rk_pos (hc j)) (rk_le (palette w.1.col) (cc j))
      rw [h]; exact (callMeetsLeft_ray s0 s1 pj.2.1.le).2
  by_contra ne
  have gt : Ξ < Y := lt_of_le_of_ne h3 (Ne.symm ne)
  obtain ⟨m, -, -, mi, -, ⟨hm, om⟩, -⟩ := others_of tm ho n8 hp.1 i
  have ry : rowOf w.1.col Y m ≤ Y - 3 / 2 := SevenLastManyEightRest.row_low Y m
  have eR : ∀ Z, rowOf w.1.col Z m = Z - ((rk (palette w.1.col) (w.1.col m) : ℝ) + 1 / 2) := fun _ => rfl
  have fl : (plc r α c t m).2 ≤ Ξ := by have := SevenLastManyEightRest.foll_le hm (.inl hI); linarith
  have low := (h2 m hm om mi).resolve_left (fun h => by linarith)
  rcases hI.2.1 _ (Shown.mem m) hm with (h | h) | ⟨b₁, hb₁, o₁, -, q, hq, wq, e1⟩
  · have h : (plc r α c t m).2 - V = X := h
    linarith [pt.2.2.1]
  · have h : (plc r α c t m).2 - V = X - ((rk (palette w.1.col) (cc m) : ℝ) + 1 / 2) := h
    rw [cf m mi hm] at h
    rw [eR] at low
    linarith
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
    exact ne (one_signal (x := plc r α c t) hp.1 (tm.onCol hi) (tm.onCol hm) o om hi hm k1 k2 (rk_pos (mem_palette _ _)) (rk_le _ _) (h1.symm.trans e2)).1

/-- **One event for a follower**, if `g` keeps its target while both leaders are on their base columns (`stay`): it keeps its target; or it is called, not upwards, and if it rests at `Ξ`, the leader of its half stands on a signal point for it. -/
theorem CallMeetsLeftBase.foll (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n)
    (stay : (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) (ex : CallMeetsLeftEx r α c Ξ g t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (CallMeetsRests r α c Ξ i t →
      ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k) := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  have fz := (D.inner t iz).foll
  have fg := (D.inner t K.inn).foll
  have home : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H', h1, -⟩
    have h2 := h1 z (D.inner t iz)
    have h3 := h1 g (D.inner t K.inn)
    rw [hz.2] at h2
    linarith [K.low.1, SevenLastManyEightRest.row_low (w := w) Ξ g]
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastMono.out_stay Op ht hi' hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  rcases SevenLastBadInside.gate tm (Op.no_wait ht) home hi'.foll hT with h | ⟨cc, hc, cf, X, hX⟩
  · exact .inl h
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) home hi'.foll hT with h | base | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, h3, -, h5⟩
  · exact .inl h
  · by_cases eg : i = g
    · subst eg
      exact .inl (by rw [← e0]; exact stay base)
    · exact .inl (callMeets_stay tm D.even fz hz.2 fg K.low.1 hi'.foll eg hT base)
  refine .inr ⟨h5, fun hr => ⟨β, p, k, ⟨hp, hi, by rw [← D.column t hi]; exact o⟩, ⟨k1, k2⟩, ?_⟩⟩
  rw [hr.2] at h3
  have ig : g ≠ i := fun h => by
    have := K.low.1
    rw [h, hr.2] at this
    linarith [SevenLastManyEightRest.row_low (w := w) Ξ i]
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 fg K.low.1 hc (cf g ig fg) hX
  have eY := callMeetsLeft_level tm D.even n8 hI lv hc cf hp hi'.foll o k1 k2 h1 h2 h3
  rw [h1, eY]; unfold CallMeetsLeftSig; rw [D.column t hi]

/-- `CallMeetsLeftBase.foll` under Core, which gives `stay`. -/
theorem CallMeetsLeftCore.foll (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (ex : CallMeetsLeftEx r α c Ξ g t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (CallMeetsRests r α c Ξ i t →
      ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k) := by
  refine K.toCallMeetsLeftBase.foll Op ht n8 (fun base => ?_) ex hi
  have D := Op.duo
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  have tm := team_le D fun β p hp => by rw [base β p hp, SevenOver.offs_self]
  rw [e0]
  exact (SevenLastFalls.look_read tm D.even (D.inner t K.inn).foll hT base).resolve_right fun ⟨_, _, V, _⟩ => K.no_views D C ex V

/-- A signal point is strictly inside the base column, under `Ξ` and at most `1/3` lower. -/
theorem callMeetsLeft_point (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) :
    offs b' (CallMeetsLeftSig r α c b' Ξ f q).1 < 0 ∧ (CallMeetsLeftSig r α c b' Ξ f q).2 < Ξ ∧ Ξ - 1 / 3 ≤ (CallMeetsLeftSig r α c b' Ξ f q).2 :=
  have h := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll hq.1 hq.2
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Two followers of a half with one distance from the base are one. -/
theorem callMeetsLeft_same (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hg : Mate r α c b' g) (h : |(plc r α c 0 f).1 - b'| = |(plc r α c 0 g).1 - b'|) : f = g := by
  have h := parted_col_of_dist D.even (D.lead' 0).1 (parted_on_col D hf.1) (parted_on_col D hg.1) h
  rw [Settle.inner_at D.n5 (D.cells 0) hf.1, Settle.inner_at D.n5 (D.cells 0) hg.1] at h
  have h : ((e f : ℕ) : ℝ) = (e g : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast h))

/-- The lowest signal point for a farther follower is not higher than any for a nearer one. -/
theorem callMeetsLeft_low (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hg : Mate r α c b' g) (near : |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 g).1 - b'|) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) :
    (CallMeetsLeftSig r α c b' Ξ g (palette w.1.col).card).2 ≤ (CallMeetsLeftSig r α c b' Ξ f q).2 :=
  callMeetsLeft_deep D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll (parted_on_col D hg.1) hg.2 hg.1.foll near hq.1 hq.2

/-- The follower with the lower signal point is not the nearer one. -/
theorem callMeetsLeft_far (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hg : Mate r α c b' g) {q q' : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) (hq' : 1 ≤ q' ∧ q' ≤ (palette w.1.col).card)
    (le : (CallMeetsLeftSig r α c b' Ξ g q').2 ≤ (CallMeetsLeftSig r α c b' Ξ f q).2) : |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 g).1 - b'| :=
  callMeetsLeft_near D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll (parted_on_col D hg.1) hg.2 hg.1.foll hq.1 hq.2 hq'.1 hq'.2 le

/-- **A bad look of a leader** while some follower is at `Ξ` or lower: it is, with its target, `2/5` outside or farther; or it is more than `1/3` under `Ξ` and does not rise; or it goes level and not inwards; or straight down, and no follower is more than
`3/4` lower. -/
theorem callMeetsLeft_bad (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (home : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (ig : Inner w.1.n (plc r α c 0 g).1) (low : (plc r α c t g).2 ≤ Ξ) :
    (2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1) ∨ ((plc r α c t l').2 < Ξ - 1 / 3 ∧ (tgt r α c (t + 1) l').2 < Ξ - 1 / 3) ∨
      ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1) ∨
      (((tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2) ∧ (plc r α c t l').2 - 3 / 4 ≤ (plc r α c t g).2) := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨home, hS⟩
  rcases le_or_gt (2 / 5) (offs b' (plc r α c t l').1) with far | near
  · exact .inl ⟨far, by rwa [min_eq_left far] at m1⟩
  by_cases deep : (plc r α c t l').2 < Ξ - 1 / 3
  · exact .inr (.inl ⟨deep, by linarith⟩)
  obtain ⟨V, ⟨-, hm⟩, k⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 near home (Op.no_wait ht) hS
  have := hm g (D.inner t ig)
  rcases k with k | ⟨k1, k2, -⟩ | ⟨k1, k2, k3⟩
  · linarith [not_lt.1 deep]
  · exact .inr (.inr (.inl ⟨k1, k2⟩))
  · exact .inr (.inr (.inr ⟨⟨k1, k2⟩, k3.trans this⟩))

/-- There is no home line. -/
theorem CallMeetsLeftBase.no_home (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (ex : CallMeetsLeftEx r α c Ξ g t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h1, -⟩
  obtain ⟨z, ⟨iz, -⟩, hz⟩ := ex
  have h2 := h1 z (D.inner t iz)
  have h3 := h1 g (D.inner t K.inn)
  rw [hz.2] at h2
  linarith [K.low.1, SevenLastManyEightRest.row_low (w := w) Ξ g]

/-- **A good look of a leader**: place and new target are on one ray, to the signal point for a follower `k` of its half, and if one of them is not on top, all nearer followers are on their rows. -/
theorem CallMeetsLeftBase.good (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (ex : CallMeetsLeftEx r α c Ξ g t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    ∃ k q s s', (Mate r α c b' k ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ (plc r α c t l' = onWay b' Ξ (CallMeetsLeftSig r α c b' Ξ k q) s ∧
      tgt r α c (t + 1) l' = onWay b' Ξ (CallMeetsLeftSig r α c b' Ξ k q) s') ∧ (0 < s ∨ 0 < s' → ∀ f, Mate r α c b' f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 k).1 - b'| → (plc r α c t f).2 = rowOf w.1.col Ξ f) := by
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  have fz := (D.inner t iz).foll
  have ig := D.inner t K.inn
  have gl : g ≠ l' := fun h => ig b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have eS : ∀ d, SevenSeenInside.seenBy w.1.col (plc r α c t) l' d = Shown (plc r α c t) (fun j => if j = l' then d else w.1.col j) 0 := fun d => (shown_eq l' d).symm
  have hc : ∀ {d}, d ∈ palette w.1.col → ∀ j, (if j = l' then d else w.1.col j) ∈ palette w.1.col := fun hd j => by split_ifs; exacts [hd, mem_palette _ _]
  have cg : ∀ d, (if g = l' then d else w.1.col g) = w.1.col g := fun d => ite_eq_right gl
  obtain ⟨d, hd, -, X, h⟩ := hS
  have h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X := h
  rw [eS] at h
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 ig.foll K.low.1 (hc hd) (cg d) h
  rw [add_zero] at lv
  subst lv
  rw [← eS] at hI
  obtain ⟨S, A⟩ := SevenSeenService.lead_look tm (D.lead' t) (D.look hl).2.2 hI fun ⟨d', hd', X', h'⟩ => by
    rw [eS] at h'
    exact callMeets_final fz hz.2 ig.foll K.low.1 (hc hd') (cg d') h'
  obtain ⟨k, hk, ok, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S.lead b' l' (D.lead' t)
  obtain ⟨A1, A2⟩ := A b' l' (D.lead' t)
  rw [Function.update_self] at e2 A2
  have mk : Mate r α c b' k := Mate.of D ⟨inner_of tm hk, ok⟩
  have eK : signalFor w.1.col (plc r α c t) b' X k = CallMeetsLeftSig r α c b' X k (rk (palette w.1.col) (w.1.col k)) := by unfold signalFor CallMeetsLeftSig; rw [D.column t mk.1]
  refine ⟨k, _, s, s', ⟨mk, rk_pos (mem_palette _ _), rk_le _ _⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨by rw [← eK]; exact e1, by rw [← eK]; exact e2⟩, fun hs f mf near => ?_⟩
  have clear : Clear w.1.col (plc r α c t) b' X k := by
    rcases hs with h | h
    · exact A1 k hk ok s h s1 e1
    · exact A2 k hk ok s' h s1' e2
  exact clear f (mf.at D t).1.foll (mf.at D t).2 (by rw [D.column t mf.1, D.column t mk.1]; exact near)

/-- What is down stays down. -/
theorem CallMeetsLeftDone.next (h : CallMeetsLeftDone r α c Ξ f t) (D : Duo r α c e b b' l l') (k : tgt r α c (t + 1) f = tgt r α c t f ∨ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2) : CallMeetsLeftDone r α c Ξ f (t + 1) := by
  obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t f
  refine ⟨by rw [h1]; exact mix_le g0 g1 h.1 h.2, ?_⟩
  rcases k with k | k
  · rw [k]; exact h.2
  · exact k.trans h.1

/-- **One event for a calm follower**: it stays calm, or it is called from `Ξ`. -/
theorem CallMeetsLeftCalm.next (h : CallMeetsLeftCalm r α c Ξ f t) (D : Duo r α c e b b' l l') (hf : Mate r α c b' f)
    (k : tgt r α c (t + 1) f = tgt r α c t f ∨ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 ∧ (CallMeetsRests r α c Ξ f t →
      ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ f k)) :
    CallMeetsLeftCalm r α c Ξ f (t + 1) ∨ CallMeetsRests r α c Ξ f t ∧ ∃ k, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t l' = CallMeetsLeftSig r α c b' Ξ f k := by
  rcases h with h | h
  · rcases k with k | ⟨-, k⟩
    · obtain ⟨γ, -, -, h1⟩ := callRay_event D t f
      have h1 : plc r α c (t + 1) f = plc r α c t f := by rw [h1, h.1]; exact mix_self _ _
      exact .inl (.inl ⟨by rw [k, h1]; exact h.1, by rw [h1]; exact h.2⟩)
    · obtain ⟨β, p, k, ⟨hp, mf⟩, hk, h1⟩ := k h
      obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D hf.1) mf.2 hf.2
      obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
      exact .inr ⟨h, k, hk, h1⟩
  · exact .inl (.inr (h.next D (k.imp id And.left)))

/-- **A leader on such a way that stands on a signal point for `y` is bound to `y`.** -/
theorem CallMeetsLeftFree.bound (F : CallMeetsLeftFree r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (hy : Mate r α c b' y) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ (palette w.1.col).card)
    (h : plc r α c t l' = CallMeetsLeftSig r α c b' Ξ y k) : CallMeetsLeftBound r α c b' Ξ l' y t := by
  have pt := callMeetsLeft_point (Ξ := Ξ) D hy hk
  have self := callMeetsLeft_low (Ξ := Ξ) D hy hy le_rfl hk
  rcases F with ⟨j, q, s, s', ⟨mj, hq⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, near⟩ | ⟨k1, k2⟩ | ⟨k1, -⟩ | ⟨⟨-, k1⟩, k2⟩
  · have d1 := afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even (D.lead' 0).1 (parted_on_col D mj.1) mj.2 mj.1.foll hq.1 hq.2
    have d2 := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hy.1) hy.2 hy.1.foll hk.1 hk.2).2.2.2
    have e3 : onWay b' Ξ (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 j).1 q) s = sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 y).1 k := e1.symm.trans h
    rw [e3, d2] at d1
    have es : s = 1 := by nlinarith
    rw [es, onWay_one] at e3
    have e4 : (CallMeetsLeftSig r α c b' Ξ j q).2 = (CallMeetsLeftSig r α c b' Ξ y k).2 := congrArg Prod.snd e3
    obtain rfl := callMeetsLeft_same D mj hy (le_antisymm (callMeetsLeft_far D mj hy hq hk e4.ge) (callMeetsLeft_far D hy mj hk hq e4.le))
    have lo := callMeetsLeft_low (Ξ := Ξ) D hy hy le_rfl hq
    have pj := callMeetsLeft_point (Ξ := Ξ) D hy hq
    exact .inl ⟨near, by rw [h]; exact self, by rw [e2]; exact lo.trans (callMeetsLeft_ray s0' s1' pj.2.1.le).1⟩
  · exact .inr (.inl ⟨k, hk, ⟨by rw [h], by rw [k1, h]⟩, k2⟩)
  · rw [h] at k1; linarith [pt.1]
  · exact absurd ⟨by rw [← h]; exact k1, by rw [h]⟩ (k2 y k hy hk (by rw [h]))

/-- **A leader that is bound to `y₁` and stands on a signal point for `y`, which rests at `Ξ`**: `y` is `y₁`. -/
theorem CallMeetsLeftBound.same {y₁ : Fin w.1.n} (B : CallMeetsLeftBound r α c b' Ξ l' y₁ t) (D : Duo r α c e b b' l l') (hy : Mate r α c b' y) (m₁ : Mate r α c b' y₁) (rest : CallMeetsRests r α c Ξ y t) {k : ℕ}
    (hk : 1 ≤ k ∧ k ≤ (palette w.1.col).card) (h : plc r α c t l' = CallMeetsLeftSig r α c b' Ξ y k) : y = y₁ := by
  have pt := callMeetsLeft_point (Ξ := Ξ) D hy hk
  have up : ¬ CallMeetsLeftDone r α c Ξ y t := fun d => by
    have := d.1
    rw [rest.2] at this
    linarith [SevenLastManyEightRest.row_low (w := w) Ξ y]
  by_contra ne
  rcases B with ⟨near, k1, -⟩ | ⟨q, hq, ⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
  · rw [h] at k1
    have hκ : 1 ≤ (palette w.1.col).card ∧ (palette w.1.col).card ≤ (palette w.1.col).card := ⟨hk.1.trans hk.2, le_rfl⟩
    have le := callMeetsLeft_far D hy m₁ hk hκ k1
    rcases le.lt_or_eq with lt | eq
    · exact up (near y hy lt)
    · exact ne (callMeetsLeft_same D hy m₁ eq)
  · rw [h] at k1
    exact ne (callMeetsLeft_same D hy m₁ (le_antisymm (callMeetsLeft_far D hy m₁ hk hq k1.ge) (callMeetsLeft_far D m₁ hy hq hk k1.le)))
  · rw [h] at k1; linarith [pt.1]
  · rw [h] at k1; linarith [pt.2.2]

/-- **A leader on a signal point for `y`, which rests at `Ξ`**: all other followers of the half are calm, and the leader is bound to `y`. -/
theorem CallMeetsLeftOne.at_point (K : CallMeetsLeftOne r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (hy : Mate r α c b' y) (rest : CallMeetsRests r α c Ξ y t) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ (palette w.1.col).card)
    (h : plc r α c t l' = CallMeetsLeftSig r α c b' Ξ y k) : (∀ f, Mate r α c b' f → f ≠ y → CallMeetsLeftCalm r α c Ξ f t) ∧ CallMeetsLeftBound r α c b' Ξ l' y t := by
  obtain ⟨y₁, ⟨m₁, calm⟩, ⟨c₁, F⟩ | B⟩ := K
  · refine ⟨fun f mf _ => ?_, F.bound D hy hk h⟩
    by_cases h : f = y₁
    · rw [h]; exact c₁
    · exact calm f mf h
  · obtain rfl := B.same D hy m₁ rest hk h
    exact ⟨calm, B⟩

/-- **One look of the leader**, `y` being calm after it, or the leader being bound to `y`: it is on such a way after it. -/
theorem CallMeetsLeftBase.look (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (ex : CallMeetsLeftEx r α c Ξ g t) (hy : Mate r α c b' y)
    (done : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftDone r α c Ξ f t → CallMeetsLeftDone r α c Ξ f (t + 1))
    (hl : r.Looks t l') (W : CallMeetsLeftCalm r α c Ξ y (t + 1) ∨ CallMeetsLeftBound r α c b' Ξ l' y t) :
    (CallMeetsLeftCalm r α c Ξ y (t + 1) ∧ CallMeetsLeftFree r α c b' Ξ l' (t + 1)) ∨ CallMeetsLeftBound r α c b' Ξ l' y (t + 1) := by
  have D := Op.duo
  obtain ⟨-, e1, -⟩ := D.look hl
  have pl : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1]
  have low := K.low.1
  have rl := SevenLastManyEightRest.row_low (w := w) Ξ g
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · have B := callMeetsLeft_bad (Ξ := Ξ) Op ht hl (K.no_home D ex) hS K.inn (by linarith)
    rw [← pl] at B
    rcases B with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
    · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith⟩)))
    · exact .inr (.inr (.inr (.inr h)))
    · rcases W with cy | ⟨k1, k2, -⟩ | ⟨q, hq, ⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
      · exact .inl ⟨cy, .inr (.inl ⟨h1, h2⟩)⟩
      · exact .inr (.inl ⟨fun f mf h => done f mf.1 (k1 f mf h), by rw [pl]; exact k2, by rw [h1, pl]; exact k2⟩)
      · exact .inr (.inr (.inl ⟨q, hq, ⟨by rw [pl]; exact k1, by rw [h1, pl]; exact k1⟩, h2⟩))
      · exact .inr (.inr (.inr (.inl ⟨by rw [pl]; exact k1, by rw [pl] at h2; linarith⟩)))
      · exact .inr (.inr (.inr (.inr ⟨by rw [pl]; exact k1, by rw [h1, pl]; exact k1⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by linarith, by linarith⟩)))
  -- a good look
  obtain ⟨k, q, s, s', ⟨mk, hq⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨k1, k2⟩, k3⟩ := K.good D ex hl hS
  have pk := callMeetsLeft_point (Ξ := Ξ) D mk hq
  have right : ∀ f, Mate r α c b' f → (plc r α c t f).2 = rowOf w.1.col Ξ f → CallMeetsLeftDone r α c Ξ f (t + 1) := fun f mf h => done f mf.1 ⟨h.le, (K.falls f mf.1).trans h.le⟩
  have free : CallMeetsLeftCalm r α c Ξ y (t + 1) → (CallMeetsLeftCalm r α c Ξ y (t + 1) ∧ CallMeetsLeftFree r α c b' Ξ l' (t + 1)) := fun cy => by
    refine ⟨cy, ?_⟩
    by_cases h : 0 < s ∨ 0 < s'
    · exact .inl ⟨k, q, s, s', ⟨mk, hq⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨by rw [pl]; exact k1, k2⟩, fun f mf near => right f mf (k3 h f mf near)⟩
    · push Not at h
      refine .inr (.inr (.inl ⟨?_, ?_⟩))
      · rw [pl, k1, le_antisymm h.1 s0, onWay_zero]; exact (SevenOver.offs_self b').ge
      · rw [k2, le_antisymm h.2 s0', onWay_zero]; exact (SevenOver.offs_self b').ge
  have ray := callMeetsLeft_ray (b := b') s0 s1 pk.2.1.le
  have ray' := callMeetsLeft_ray (b := b') s0' s1' pk.2.1.le
  rw [← k1] at ray
  rw [← k2] at ray'
  rcases W with cy | ⟨h1, h2, -⟩ | ⟨q', hq', ⟨h1, -⟩, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact .inl (free cy)
  · rcases lt_or_ge |(plc r α c 0 y).1 - b'| |(plc r α c 0 k).1 - b'| with lt | le
    · by_cases h : 0 < s ∨ 0 < s'
      · exact .inl (free (.inr (right y hy (k3 h y hy lt))))
      · push Not at h
        have e3 : (tgt r α c (t + 1) l').2 = Ξ := by rw [k2, le_antisymm h.2 s0', onWay_zero]
        exact .inr (.inl ⟨fun f mf h => done f mf.1 (h1 f mf h), by rw [pl]; exact h2, by rw [e3]; exact (callMeetsLeft_point D hy ⟨hq.1.trans hq.2, le_rfl⟩).2.1.le⟩)
    · exact .inr (.inl ⟨fun f mf h => done f mf.1 (h1 f mf h), by rw [pl]; exact h2, (callMeetsLeft_low D mk hy le hq).trans ray'.1⟩)
  · have py := callMeetsLeft_point (Ξ := Ξ) D hy hq'
    have s2 : 0 < s := s0.lt_of_ne fun h => by
      rw [k1, ← h, onWay_zero] at h1
      have h1 : Ξ = _ := h1
      linarith [py.2.1]
    rcases lt_or_ge |(plc r α c 0 y).1 - b'| |(plc r α c 0 k).1 - b'| with lt | le
    · exact .inl (free (.inr (right y hy (k3 (.inl s2) y hy lt))))
    · obtain rfl := callMeetsLeft_same D mk hy (le_antisymm le (callMeetsLeft_far D hy mk hq' hq (by rw [← h1]; exact ray.1)))
      exact .inr (.inl ⟨fun f mf h => right f mf (k3 (.inl s2) f mf h), by rw [pl, h1]; exact callMeetsLeft_low D mk mk le_rfl hq', (callMeetsLeft_low D mk mk le_rfl hq).trans ray'.1⟩)
  · exact absurd hS (SevenMixed.out_not_snd (D.lead' t) h1 D.b0' l')
  · linarith [ray.1, pk.2.2]

/-- **One event for the leader**, `y` being the only follower of its half that may be not calm: it stays on such a way. -/
theorem CallMeetsLeftBase.way (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (ex : CallMeetsLeftEx r α c Ξ g t) (hy : Mate r α c b' y)
    (done : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftDone r α c Ξ f t → CallMeetsLeftDone r α c Ξ f (t + 1))
    (W : (CallMeetsLeftCalm r α c Ξ y (t + 1) ∧ CallMeetsLeftFree r α c b' Ξ l' t) ∨ CallMeetsLeftBound r α c b' Ξ l' y t) :
    (CallMeetsLeftCalm r α c Ξ y (t + 1) ∧ CallMeetsLeftFree r α c b' Ξ l' (t + 1)) ∨ CallMeetsLeftBound r α c b' Ξ l' y (t + 1) := by
  have D := Op.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, -, -⟩
  · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have y1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    have x1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
    have pos : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1 → 0 < offs b' (plc r α c (t + 1) l').1 := fun h1 h2 => by
      rw [o1]
      rcases g0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 g1) h1.le]
    rcases W with ⟨cy, ⟨k, q, s, s', hk, ⟨⟨s0, s1⟩, hs'⟩, ⟨k1, k2⟩, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨⟨k1, k2⟩, k3⟩⟩ | ⟨k1, k2, k3⟩ | ⟨q, hq, ⟨k1, k2⟩, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine .inl ⟨cy, .inl ⟨k, q, s + γ * (s' - s), s', hk, ⟨⟨mix_ge g0 g1 s0 hs'.1, mix_le g0 g1 s1 hs'.2⟩, hs'⟩, ⟨by rw [e1, k1, k2, mix_onWay], by rw [e2, k2]⟩, fun f mf h => done f mf.1 (k3 f mf h)⟩⟩
    · exact .inl ⟨cy, .inr (.inl ⟨by rw [e2, y1, k1]; ring, by rw [e2, o1]; exact mix_le g0 g1 k2 le_rfl⟩)⟩
    · exact .inl ⟨cy, .inr (.inr (.inl ⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, by rw [e2]; exact k2⟩))⟩
    · have x2 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 := by rw [x1, k1]; ring
      have y2 : (plc r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by rw [y1]; exact mix_le g0 g1 le_rfl k2
      refine .inl ⟨cy, .inr (.inr (.inr ⟨⟨by rw [e2, x2, k1], by rw [e2, y1]; exact mix_ge g0 g1 k2 le_rfl⟩, fun f q mf hq h ⟨h1, h2⟩ => ?_⟩))⟩
      rw [x2] at h
      rw [e2] at h1
      exact k3 f q mf hq h ⟨h1, h2.trans y2⟩
    · exact .inr (.inl ⟨fun f mf h => done f mf.1 (k1 f mf h), by rw [y1]; exact mix_ge g0 g1 k2 k3, by rw [e2]; exact k3⟩)
    · exact .inr (.inr (.inl ⟨q, hq, ⟨by rw [y1, k1, k2]; ring, by rw [e2]; exact k2⟩, by rw [e2, o1]; exact mix_le g0 g1 k3 le_rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨pos k1 k2, by rw [e2]; exact k2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by rw [y1]; exact SevenLastBadInside.mix_lt g0 g1 k1 k2, by rw [e2]; exact k2⟩)))
  exact K.look Op ht ex hy done hl (W.imp And.left id)

/-- **One event for one half.** -/
theorem CallMeetsLeftBase.half_next (K : CallMeetsLeftBase r α c Ξ g t) (one : CallMeetsLeftOne r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (ex : CallMeetsLeftEx r α c Ξ g t)
    (ev : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (CallMeetsRests r α c Ξ i t →
      ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k)) :
    CallMeetsLeftOne r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  have done : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftDone r α c Ξ f t → CallMeetsLeftDone r α c Ξ f (t + 1) := fun f hf h => h.next D ((ev hf).imp id And.left)
  by_cases call : ∃ y k, (Mate r α c b' y ∧ CallMeetsRests r α c Ξ y t) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t l' = CallMeetsLeftSig r α c b' Ξ y k
  · obtain ⟨y, k, ⟨hy, rest⟩, hk, h⟩ := call
    obtain ⟨calm, B⟩ := one.at_point D hy rest hk h
    refine ⟨y, ⟨hy, fun f mf fy => ((calm f mf fy).next D mf (ev mf.1)).resolve_right fun ⟨_, k', hk', h'⟩ => fy ?_⟩, K.way Op ht ex hy done (.inr B)⟩
    have e4 : (CallMeetsLeftSig r α c b' Ξ f k').2 = (CallMeetsLeftSig r α c b' Ξ y k).2 := by rw [← h, ← h']
    exact callMeetsLeft_same D mf hy (le_antisymm (callMeetsLeft_far D mf hy hk' hk e4.ge) (callMeetsLeft_far D hy mf hk hk' e4.le))
  have keep : ∀ f, Mate r α c b' f → CallMeetsLeftCalm r α c Ξ f t → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun f mf h =>
    (h.next D mf (ev mf.1)).resolve_right fun ⟨rest, k, hk, h⟩ => call ⟨f, k, ⟨mf, rest⟩, hk, h⟩
  obtain ⟨y, ⟨hy, calm⟩, W⟩ := one
  exact ⟨y, ⟨hy, fun f mf fy => keep f mf (calm f mf fy)⟩, K.way Op ht ex hy done (W.imp (And.imp (keep y hy) id) id)⟩

/-- **One event.** -/
theorem CallMeetsLeftCore.next (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (ex : CallMeetsLeftEx r α c Ξ g t) :
    CallMeetsLeftCore r α c b b' Ξ l l' g (t + 1) := by
  have D := Op.duo
  refine ⟨⟨K.inn, K.low.next D ((K.foll Op ht n8 C ex K.inn).imp id And.left), fun i hi => ?_⟩, K.half_next K.half.1 Op.symm ht ex (K.foll Op ht n8 C ex), K.half_next K.half.2 Op ht ex (K.foll Op ht n8 C ex)⟩
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, -⟩
  · rw [e2, e1]; exact mix_ge g0 g1 (K.falls i hi) le_rfl
  · rw [e1]
    rcases K.foll Op ht n8 C ex hi with k | ⟨k, -⟩
    · rw [k, e0]
    · exact k

/-! ## 5. The way of `l'` before the coincidence -/

/-- **The way of `l'` while it has only bad looks and its followers rest at `Ξ`**: along the ray to a signal point for a nearest follower; or level and not inwards; or not inside its base column; or more than `1/3` under `Ξ`; or straight down. -/
def CallMeetsLeftFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ k q s s', (Mate r α c β k ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ (plc r α c t p = onWay β Ξ (CallMeetsLeftSig r α c β Ξ k q) s ∧
      tgt r α c t p = onWay β Ξ (CallMeetsLeftSig r α c β Ξ k q) s') ∧ ∀ f, Mate r α c β f → |(plc r α c 0 k).1 - β| ≤ |(plc r α c 0 f).1 - β|) ∨
  ((tgt r α c t p).2 = (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨
  (0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1) ∨
  ((plc r α c t p).2 < Ξ - 1 / 3 ∧ (tgt r α c t p).2 < Ξ - 1 / 3) ∨
  ((tgt r α c t p).1 = (plc r α c t p).1 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2)

/-- **The way of `l'` at the departure**, any place and target of it: `l` and all followers but `g`, one of the other half, rest at `Ξ`. -/
theorem callMeetsLeft_first (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (rest : ∀ f, Mate r α c b' f → (plc r α c v f).2 = Ξ) : CallMeetsLeftFirst r α c b' Ξ l' v := by
  by_cases hl : l' ∈ O
  · obtain ⟨-, γ, g0, g1, h⟩ := V.way l' hl
    have top : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by
      have ne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
      unfold PartedTop; rw [ite_eq_right ne, ite_eq_left rfl]
    have u := (V.lead.2 hl).1
    refine .inr (.inr (.inl ⟨?_, u⟩))
    rw [h, top]
    show 0 ≤ offs b' (b' + γ * ((tgt r α c v l').1 - b'))
    rw [offs_mix D.b0', SevenOver.offs_self]
    nlinarith
  -- on a ray; the nearer followers are on their rows, so there are none
  obtain ⟨tm, hC⟩ := V.row
  obtain ⟨k, s, s', mk, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, -, -⟩ := V.ray D hl
  have eK : signalFor w.1.col (plc r α c v) b' Ξ k = CallMeetsLeftSig r α c b' Ξ k (rk (palette w.1.col) (w.1.col k)) := by unfold signalFor CallMeetsLeftSig; rw [D.column v mk.1]
  by_cases hs : 0 < s ∨ 0 < s'
  swap
  · push Not at hs
    refine .inr (.inr (.inl ⟨?_, ?_⟩))
    · rw [e1, le_antisymm hs.1 s0, onWay_zero]; exact (SevenOver.offs_self b').ge
    · rw [e2, le_antisymm hs.2 s0', onWay_zero]; exact (SevenOver.offs_self b').ge
  refine .inl ⟨k, _, s, s', ⟨mk, rk_pos (mem_palette _ _), rk_le _ _⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨by rw [← eK]; exact e1, by rw [← eK]; exact e2⟩, fun f mf => ?_⟩
  by_contra near
  have near := not_le.1 near
  have spot : ∀ {f}, Mate r α c b' f → (PartedSpot r α c b b' Ξ l l' O v f).1 = (plc r α c v f).1 ∧ (PartedSpot r α c b b' Ξ l l' O v f).2 = Ξ := fun {f} mf => by
    have h := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
    refine ⟨h.1, ?_⟩
    by_cases hO : f ∈ O
    · exact h.2 hO
    · unfold PartedSpot; rw [ite_eq_right hO]; exact rest f mf
  have fk : Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v k).1 := by rw [(spot mk).1]; exact (mk.at D v).1.foll
  have p1 : PartedSpot r α c b b' Ξ l l' O v l' = plc r α c v l' := by unfold PartedSpot; rw [ite_eq_right hl]
  have p2 : PartedAim r α c b b' Ξ l l' O v l' = tgt r α c v l' := by unfold PartedAim; rw [ite_eq_right hl]
  have A : Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h.2
    exfalso
    have h1 := (abs_le.1 (F'.foll k fk).2.1).2
    unfold gap at h1
    rw [(spot mk).2] at h1
    linarith [rowOf_le w.1.col Ξ k]
  have hL : Leads (PartedSpot r α c b b' Ξ l l' O v) b' l' := ⟨(D.lead' v).1, by rw [p1]; exact (D.lead' v).2⟩
  have es : signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) b' Ξ k = signalFor w.1.col (plc r α c v) b' Ξ k := by unfold signalFor; rw [(spot mk).1]
  have ok : Own b' (PartedSpot r α c b b' Ξ l l' O v k).1 := by rw [(spot mk).1]; exact (mk.at D v).2
  have clear : Clear w.1.col (PartedSpot r α c b b' Ξ l l' O v) b' Ξ k := by
    rcases hs with h | h
    · exact (A b' l' hL).1 k fk ok s h s1 (by rw [p1, es]; exact e1)
    · exact (A b' l' hL).2 k fk ok s' h s1' (by rw [p2, es]; exact e2)
  have h1 := clear f (by rw [(spot mf).1]; exact (mf.at D v).1.foll) (by rw [(spot mf).1]; exact (mf.at D v).2) (by rw [(spot mf).1, (spot mk).1, D.column v mf.1, D.column v mk.1]; exact near)
  rw [(spot mf).2] at h1
  linarith [rowOf_le w.1.col Ξ f]

/-- **One event** without a good look keeps this way. -/
theorem CallMeetsLeftFirst.next (P : CallMeetsLeftFirst r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (home : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (ig : Inner w.1.n (plc r α c 0 g).1) (low : (plc r α c t g).2 ≤ Ξ) : CallMeetsLeftFirst r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have y1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    have x1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
    rcases P with ⟨k, q, s, s', hk, ⟨⟨s0, s1⟩, hs'⟩, ⟨k1, k2⟩, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact .inl ⟨k, q, s + γ * (s' - s), s', hk, ⟨⟨mix_ge g0 g1 s0 hs'.1, mix_le g0 g1 s1 hs'.2⟩, hs'⟩, ⟨by rw [e1, k1, k2, mix_onWay], by rw [e2, k2]⟩, k3⟩
    · exact .inr (.inl ⟨by rw [e2, y1, k1]; ring, by rw [e2, o1]; exact mix_le g0 g1 k2 le_rfl⟩)
    · exact .inr (.inr (.inl ⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, by rw [e2]; exact k2⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rw [y1]; exact SevenLastBadInside.mix_lt g0 g1 k1 k2, by rw [e2]; exact k2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by rw [e2, x1, k1]; ring, by rw [e2, y1]; exact mix_ge g0 g1 k2 le_rfl⟩)))
  have pl : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1]
  have B := callMeetsLeft_bad (Ξ := Ξ) Op ht hl home hS ig low
  rw [← pl] at B
  rcases B with ⟨h1, h2⟩ | h | h | ⟨h, -⟩
  · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))

/-- **The exception**, a condition on the place and the target of `l'` at the one time `t`: `l'` is strictly inside its base column, its target is straight under it, and **a signal point for a follower of its half lies on this way**. -/
def CallMeetsLeftDrop (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (offs β (plc r α c t p).1 < 0 ∧ (tgt r α c t p).1 = (plc r α c t p).1) ∧ ∃ f q, (Mate r α c β f ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (CallMeetsLeftSig r α c β Ξ f q).1 = (plc r α c t p).1 ∧
    (tgt r α c t p).2 ≤ (CallMeetsLeftSig r α c β Ξ f q).2 ∧ (CallMeetsLeftSig r α c β Ξ f q).2 ≤ (plc r α c t p).2

/-- **At the coincidence** the state of this file holds, but for the exception. -/
theorem callMeetsLeft_start (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (W : (tgt r α c t g).2 ≤ (plc r α c t g).2) (P : CallMeetsLeftFirst r α c b' Ξ l' t) (M : CallHitLeftMeets r α c b b' Ξ l l' g t)
    (tm : Team (plc r α c t) w.1.col e) (lev : (tgt r α c t l).2 = (plc r α c t l).2 ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1) (no : ¬ CallMeetsLeftDrop r α c b' Ξ l' t) :
    CallMeetsLeftCore r α c b b' Ξ l l' g t := by
  have low : CallMeetsLeftDone r α c Ξ g t := ⟨M.right.1.le, M.right.2⟩
  have calm : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftCalm r α c Ξ f t := fun f hf => by
    by_cases fg : f = g
    · rw [fg]; exact .inr low
    · exact .inl (M.rest f hf fg)
  refine ⟨⟨M.first.1.1, low, fun i hi => ?_⟩, ⟨g, ⟨M.first.1, fun f mf _ => calm f mf.1⟩, .inl ⟨calm g M.first.1.1, .inr (.inl lev)⟩⟩, ?_⟩
  · by_cases ig : i = g
    · rw [ig]; exact W
    · rw [(M.rest i hi ig).1]
  obtain ⟨y, -, -, -, -, ⟨hy, oy⟩, -⟩ := others_of tm D.even n8 (D.lead' t).1 g
  have my : Mate r α c b' y := Mate.of D ⟨inner_of tm hy, oy⟩
  have one : CallMeetsLeftFree r α c b' Ξ l' t → CallMeetsLeftOne r α c b' Ξ l' t := fun F => ⟨y, ⟨my, fun f mf _ => calm f mf.1⟩, .inl ⟨calm y my.1, F⟩⟩
  rcases P with ⟨k, q, s, s', hk, hs, h, near⟩ | h | h | h | h
  · exact one (.inl ⟨k, q, s, s', hk, hs, h, fun f mf lt => absurd (near f mf) (not_le.2 lt)⟩)
  · exact one (.inr (.inl h))
  · exact one (.inr (.inr (.inl h)))
  · exact ⟨y, ⟨my, fun f mf _ => calm f mf.1⟩, .inr (.inr (.inr (.inr h)))⟩
  · by_cases out : 0 ≤ offs b' (plc r α c t l').1
    · exact one (.inr (.inr (.inl ⟨out, by rw [h.1]; exact out⟩)))
    · exact one (.inr (.inr (.inr ⟨h, fun f q mf hq e1 k => no ⟨⟨not_le.1 out, h.1⟩, f, q, ⟨mf, hq⟩, e1, k⟩⟩)))

/-! ## 6. Until `l` is held -/

/-- **Once `l` is outside it stays outside.** -/
theorem callMeetsLeft_gone (M : CallMeetsOut r α c b b' Ξ h l l' g s) (Op : Opn r α c e b b' l l' T) (pos : 0 < offs b (plc r α c s l).1) (st : s ≤ t) (ht : t ≤ T) : 0 < offs b (plc r α c t l).1 := by
  have D := Op.duo
  suffices H : (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) ∧ CallMeetsLeftDone r α c Ξ g t ∧ CallMeetsLeftEx r α c Ξ g t from H.1.1
  induction t, st using Nat.le_induction with
  | base =>
    obtain ⟨z, ⟨mz, zg⟩, hz⟩ := M.ex
    exact ⟨⟨pos, pos.trans_le M.fwd⟩, M.low, z, ⟨mz.1, zg⟩, hz⟩
  | succ t st ih =>
    obtain ⟨⟨p1, p2⟩, low, z, ⟨iz, zg⟩, hz⟩ := ih (by omega)
    have stay : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun {i} hi => by
      rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
      · exact e2
      · rw [e0]; exact SevenLastMono.out_stay Op (by omega) (D.inner t hi) hT (D.lead t) p1
    have home : ¬ ∃ H, HomeX (plc r α c t) H := by
      rintro ⟨H', h1, -⟩
      have h2 := h1 z (D.inner t iz)
      have h3 := h1 g (D.inner t M.mate.1)
      rw [hz.2] at h2
      linarith [low.1, SevenLastManyEightRest.row_low (w := w) Ξ g]
    refine ⟨?_, low.next D (.inl (stay M.mate.1)), z, ⟨iz, zg⟩, ?_⟩
    · rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
        refine ⟨?_, by rw [e2]; exact p2⟩
        rw [o1]
        rcases g0.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_pos h p2, mul_nonneg (sub_nonneg.2 g1) p1.le]
      · have k := (D.symm.bad_mono hl ⟨home, SevenMixed.out_not_snd (D.lead t) p1 D.b0 l⟩).1
        exact ⟨by rw [e1]; exact p1, (lt_min (by norm_num) p1).trans_le k⟩
    · obtain ⟨γ, -, -, h1⟩ := callRay_event D t z
      have h1 : plc r α c (t + 1) z = plc r α c t z := by rw [h1, hz.1]; exact mix_self _ _
      exact ⟨by rw [stay iz, h1]; exact hz.1, by rw [h1]; exact hz.2⟩

/-- **From the coincidence to the first time at which `l` is held**: the state is kept, and `CallMeetsColumn` does not come. -/
theorem callMeetsLeft_held (M : CallMeetsOut r α c b b' Ξ h l l' g s) (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a)
    (ex : ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsHeld r α c b Ξ l g t ∨ CallMeetsColumn r α c b Ξ l g t)) : ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsHeld r α c b Ξ l g t ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t := by
  have D := Op.duo
  obtain ⟨⟨st, tT⟩, hit⟩ := Nat.find_spec ex
  have first : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ (CallMeetsHeld r α c b Ξ l g τ ∨ CallMeetsColumn r α c b Ξ l g τ) := fun τ h1 h2 h => Nat.find_min ex h2 ⟨⟨h1, by omega⟩, h⟩
  generalize Nat.find ex = t at *
  have run : ∀ τ, s ≤ τ → τ ≤ t → CallMeetsOut r α c b b' Ξ h l l' g τ ∧ CallMeetsLeftCore r α c b b' Ξ l l' g τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨M, K⟩
    | succ τ h1 ih =>
      intro h2
      obtain ⟨M, K⟩ := ih (by omega)
      have no := first τ h1 (by omega)
      have inn : offs b (plc r α c τ l).1 ≤ 0 := not_lt.1 fun pos => by
        have k := callMeetsLeft_gone M Op pos (by omega : τ ≤ t) tT
        rcases hit with h | h
        · linarith [h.inn.1]
        · rw [h.base.1, SevenOver.offs_self] at k; exact lt_irrefl _ k
      obtain ⟨z, ⟨mz, zg⟩, hz⟩ := M.ex
      exact ⟨(M.next Op (by omega) inn (fun h => no (.inl h)) (fun h => no (.inr h))).1, K.next Op (by omega) n8 C ⟨z, ⟨mz.1, zg⟩, hz⟩⟩
  obtain ⟨-, K'⟩ := run t st le_rfl
  exact ⟨t, ⟨st, tT⟩, hit.resolve_right (K'.no_column D C), K'⟩

/-! ## 7. The target of `g` is lower than its row -/

/-- **`CallMeetsKept.ends` with the facts kept**: `g` turns at a time at which `CallMeetsKept` holds, and with it whatever else `I` is kept so far. -/
theorem callMeetsLeft_ends {I : ℕ → Prop} (K : CallMeetsKept r α c Ξ l g s) (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (lt : (plc r α c s g).2 < rowOf w.1.col Ξ g) (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z s)
    (i0 : I s) (step : ∀ τ, s ≤ τ → τ < T → CallMeetsLeftEx r α c Ξ g τ → I τ → I (τ + 1)) (hE : r.EpochsBetween (darkEpochs J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsTurned r α c Ξ g t ∧ CallMeetsKept r α c Ξ l g t) ∧ I t := by
  by_contra no
  push Not at no
  have run : ∀ t, s ≤ t → t ≤ T → (CallMeetsKept r α c Ξ l g t ∧ I t) ∧ (plc r α c t g).2 < rowOf w.1.col Ξ g ∧ CallMeetsRests r α c Ξ z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨K, i0⟩, lt, hz⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨K', i'⟩, lt', hz'⟩ := ih (by omega)
      obtain ⟨k1, k2⟩ := K'.next Op (by omega) iz zg hz' fun h => no t ⟨ht, by omega⟩ ⟨h, K'⟩ i'
      exact ⟨⟨k1, step t ht (by omega) ⟨z, ⟨iz, zg⟩, hz'⟩ i'⟩, k2 lt'⟩
  exact K.ends Op hH hN hJ lt iz zg hz (fun t h1 h2 h => no t ⟨h1, h2⟩ ⟨h, (run t h1 h2).1.1⟩ (run t h1 h2).1.2) hE

/-- **`CallMeetsHeld.leaves` with the facts kept**: `CallMeetsServed` or `CallMeetsTurned` comes at a time at which `CallMeetsKept` holds, and with it whatever else `I` is kept so far. -/
theorem callMeetsLeft_leaves {I : ℕ → Prop} (A : CallMeetsHeld r α c b Ξ l g s) (Op : Opn r α c e b b' l l' T) (hg : Mate r α c b g) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (lt : (tgt r α c s g).2 < rowOf w.1.col Ξ g) (i0 : I s) (step : ∀ τ, s ≤ τ → τ < T → CallMeetsLeftEx r α c Ξ g τ → I τ → I (τ + 1))
    (hE : r.EpochsBetween (restEpochs J N) s T) : ∃ t, (s ≤ t ∧ t ≤ T) ∧ ((CallMeetsServed r α c Ξ g t ∨ CallMeetsTurned r α c Ξ g t) ∧ CallMeetsKept r α c Ξ l g t) ∧ I t := by
  by_contra no
  push Not at no
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have run : ∀ t, s ≤ t → t ≤ u → (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (CallMeetsKept r α c Ξ l g t ∧ I t) ∧ CallMeetsLeftEx r α c Ξ g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨z, ⟨mz, zg⟩, hz⟩ := A.wait
      exact fun _ => ⟨A.right.1, ⟨⟨hg.1, ⟨A.right.1.le, lt⟩, ⟨A.inn.2.2.le, by rw [A.rest]; exact A.inn.2.2.le⟩, A.floor⟩, i0⟩, z, ⟨mz.1, zg⟩, hz⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨right, ⟨K, i⟩, ex₀⟩ := ih (by omega)
      have i' := step t ht (by omega) ex₀ i
      obtain ⟨z, ⟨iz, zg⟩, hz⟩ := ex₀
      have K' := (K.next Op (by omega) iz zg hz fun h => no t ⟨ht, by omega⟩ ⟨.inr h, K⟩ i).1
      by_cases ex : CallMeetsLeftEx r α c Ξ g (t + 1)
      · obtain ⟨z', ⟨iz', zg'⟩, hz'⟩ := id ex
        refine ⟨K'.low.1.antisymm (not_lt.1 fun lt' => ?_), ⟨K', i'⟩, ex⟩
        obtain ⟨τ, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := callMeetsLeft_ends (I := I) K' Op hH hN hJ lt' iz' zg' hz' i' (fun τ h1 h2 => step τ (by omega) h2) (epochs_earlier hT hE)
        exact no τ ⟨by omega, h2⟩ ⟨.inr h3, h4⟩ h5
      refine absurd i' (no (t + 1) ⟨by omega, by omega⟩ ⟨.inl ⟨⟨?_, K'.low.2⟩, fun f hf fg h => ex ⟨f, ⟨hf, fg⟩, h⟩⟩, K'⟩)
      rcases D.one t z with ⟨γ, -, -, h, e2⟩ | ⟨-, -, e1, -⟩
      · have h : plc r α c (t + 1) z = plc r α c t z := by rw [h, hz.1]; exact mix_self _ _
        exact absurd ⟨z, ⟨iz, zg⟩, by rw [e2, h]; exact hz.1, by rw [h]; exact hz.2⟩ ex
      · rw [e1]; exact right
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D E g
  have k := (run q q1 (by omega)).1
  rw [q4] at k
  exact absurd k lt.ne

/-! ## 8. The exact hit -/

/-- **The two states that are left if the exception does not hold at the coincidence**, conditions on the places and targets at the one time `t`: `l` is held and `g` rests on its row; or `CallMeetsServed` with the facts of `CallMeetsKept`; and in both
`CallMeetsLeftCore`: in each half at most one follower has been called and is not down. -/
def CallMeetsLeftState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop :=
  ((CallMeetsHeld r α c b Ξ l g t ∧ (tgt r α c t g).2 = rowOf w.1.col Ξ g) ∨ (CallMeetsServed r α c Ξ g t ∧ CallMeetsKept r α c Ξ l g t)) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t

/-- **After the exception**: the four states of task 8043, `CallMeetsServed` and `CallMeetsTurned` with the facts of `CallMeetsKept`. -/
def CallMeetsLeftRare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  (CallMeetsHeld r α c b Ξ l g t ∧ (tgt r α c t g).2 = rowOf w.1.col Ξ g) ∨ CallMeetsColumn r α c b Ξ l g t ∨ ((CallMeetsServed r α c Ξ g t ∨ CallMeetsTurned r α c Ξ g t) ∧ CallMeetsKept r α c Ξ l g t)

/-- **What follows the coincidence**, up to `T`: it comes at a time `u` after `v`, and at one time `t`, not before `u`, `CallMeetsLeftState` holds; or the exception holds at `u`, and `CallMeetsLeftRare` at `t`. -/
def CallMeetsLeftAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u t, (v < u ∧ u ≤ t ∧ t ≤ T) ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsLeftRare r α c b Ξ l g t)

/-- **Containment**: it implies the condition of task 8043. -/
theorem CallMeetsLeftAfter.old (h : CallMeetsLeftAfter r α c b b' Ξ l l' g v T) : CallMeetsAfter r α c b b' Ξ l l' g v T := by
  obtain ⟨u, t, h1, h2, h3⟩ := h
  refine ⟨u, t, h1, h2, ?_⟩
  rcases h3 with ⟨h | ⟨h, -⟩, -⟩ | ⟨-, h | h | ⟨h | h, -⟩⟩
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The coincidence with what the way to it gives**, at one time `u`: the state after it, the ways of `l` and of `l'`, and `callMeetsWay` with `restEpochs` epochs are left. -/
theorem callMeetsLeft_meets (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) : ∃ u, (v < u ∧ r.EpochsBetween (callMeetsWay N + restEpochs J N) u T) ∧
      CallHitLeftMeets r α c b b' Ξ l l' g u ∧ CallMeetsOut r α c b b' Ξ (plc r α c u l).2 l l' g u ∧ CallMeetsLeftFirst r α c b' Ξ l' u ∧ (tgt r α c u g).2 ≤ (plc r α c u g).2 ∧
      ((tgt r α c u l).2 = (plc r α c u l).2 ∧ offs b (plc r α c u l).1 ≤ offs b (tgt r α c u l).1) ∧ offs b (plc r α c u l).1 < 0 ∧ -(1 / 3) ≤ offs b (plc r α c u l).1 := by
  have D := Op.duo
  obtain ⟨q, E₁, E₂⟩ := epochs_add _ hE
  have qT := epochs_le E₂
  have ex := callHitLeft_exact ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT)⟩ n8 hH hN hJ C V dn A E₁
  obtain ⟨⟨vu, uq⟩, M⟩ := Nat.find_spec ex
  have first : ∀ τ, v < τ → τ < Nat.find ex → ¬ CallHitLeftMeets r α c b b' Ξ l l' g τ := fun τ h1 h2 h => Nat.find_min ex h2 ⟨⟨h1, by omega⟩, h⟩
  generalize Nat.find ex = u at *
  obtain ⟨W, -, up⟩ := A.wait D V dn
  have start : CallMeetsLane r α c b Ξ l g (tgt r α c v l) v := .inl ⟨⟨(callLast_in D V dn.1 dn.2.1.1 A.2.1.1 A.2.1.2).1, rfl⟩, up⟩
  have other : ∀ f, Mate r α c b' f → f ≠ g := fun f mf h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (parted_on_col D mf.1) (h ▸ W.first.1.2) mf.2)
  have start' : CallMeetsLeftFirst r α c b' Ξ l' v := callMeetsLeft_first D V fun f mf => (W.rest f mf.1 (other f mf)).2
  have run : ∀ τ, v ≤ τ → τ ≤ u → (CallHitLeftWait r α c b Ξ l g (tgt r α c v l) τ ∧ CallMeetsLane r α c b Ξ l g (tgt r α c v l) τ) ∧ CallMeetsLeftFirst r α c b' Ξ l' τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨W, start⟩, start'⟩
    | succ τ h1 ih =>
      intro h2
      obtain ⟨⟨W', P⟩, P'⟩ := ih (by omega)
      have no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g τ := by
        rcases h1.eq_or_lt with rfl | h1
        · exact fun M => absurd up (not_lt.2 M.right.2)
        · exact first τ h1 (by omega)
      exact ⟨⟨W'.next Op (by omega) n8 C no, P.next Op (by omega) n8 C W' no⟩, P'.next Op (by omega) (W'.no_home D C) (W'.bad D n8 C no (D.lead' τ)) W'.first.1.1 W'.deep.2.2.le⟩
  obtain ⟨⟨W', P⟩, P'⟩ := run u vu.le le_rfl
  have L := P.level D M
  have Mo := P.out D n8 W' M
  exact ⟨u, ⟨vu, epochs_earlier uq E₂⟩, M, Mo, P', W'.deep.2.1, L.1, L.2.1, L.2.2.2.2⟩

/-- **From the coincidence, without the exception**: the start is over in time, or `CallMeetsLeftState` holds at one time. -/
theorem callMeetsLeft_state {u : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : CallHitLeftMeets r α c b b' Ξ l l' g u) (Mo : CallMeetsOut r α c b b' Ξ (plc r α c u l).2 l l' g u)
    (P' : CallMeetsLeftFirst r α c b' Ξ l' u) (fall : (tgt r α c u g).2 ≤ (plc r α c u g).2) (lev : (tgt r α c u l).2 = (plc r α c u l).2 ∧ offs b (plc r α c u l).1 ≤ offs b (tgt r α c u l).1)
    (neg : offs b (plc r α c u l).1 < 0) (near : -(1 / 3) ≤ offs b (plc r α c u l).1) (drop : ¬ CallMeetsLeftDrop r α c b' Ξ l' u) (E₂ : r.EpochsBetween (callMeetsWay N + restEpochs J N) u T) :
    ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsLeftState r α c b b' Ξ l l' g t := by
  have D := Op.duo
  obtain ⟨q', E₃, E₄⟩ := epochs_add _ E₂
  have qT' := epochs_le E₄
  have Oq : Opn r α c e b b' l l' q' := ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT')⟩
  have hit := Mo.ends Oq hH hN near E₃
  have inside : ∀ β p, Leads (plc r α c u) β p → offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact neg.le
    · obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
      · rw [h]; exact (SevenOver.offs_self _).le
      · have sp := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
        rw [e1, parted_offs_ray D.b0']
        nlinarith [sp.1]
  have K := callMeetsLeft_start D n8 fall P' M (team_le D inside) lev drop
  obtain ⟨t, ⟨h1, h2⟩, A', K'⟩ := callMeetsLeft_held Mo K Oq n8 C hit
  rcases A'.right.2.eq_or_lt with k | k
  · exact ⟨t, ⟨h1, h2.trans qT'⟩, .inl ⟨A', k⟩, K'⟩
  obtain ⟨t', ⟨h3, h4⟩, ⟨h | h, k'⟩, K''⟩ := callMeetsLeft_leaves (I := CallMeetsLeftCore r α c b b' Ξ l l' g) A' Op M.first.1 hH hN hJ k K' (fun τ _ h2 ex K => K.next Op h2.le n8 C ex) (epochs_earlier h2 E₄)
  · exact ⟨t', ⟨h1.trans h3, h4⟩, .inr ⟨h, k'⟩, K''⟩
  · exact absurd h (K''.no_turn D C)

/-- **The exact hit, any place and target of `l'`**: the start is over within `callMeetsEpochs` epochs, or `CallMeetsLeftAfter`. -/
theorem callMeetsLeft_exact (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) : CallMeetsLeftAfter r α c b b' Ξ l l' g v T := by
  have D := Op.duo
  obtain ⟨u, ⟨vu, E₂⟩, M, Mo, P', fall, lev, neg, near⟩ := callMeetsLeft_meets Op n8 hH hN hJ C V dn A hE
  obtain ⟨q', E₃, E₄⟩ := epochs_add _ E₂
  have qT' := epochs_le E₄
  have Oq : Opn r α c e b b' l l' q' := ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT')⟩
  have hit := Mo.ends Oq hH hN near E₃
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · obtain ⟨t, ⟨h1, h2⟩, A' | h⟩ := hit
    swap
    · exact ⟨u, t, ⟨vu, h1, h2.trans qT'⟩, M, .inr ⟨drop, .inr (.inl h)⟩⟩
    rcases A'.right.2.eq_or_lt with k | k
    · exact ⟨u, t, ⟨vu, h1, h2.trans qT'⟩, M, .inr ⟨drop, .inl ⟨A', k⟩⟩⟩
    obtain ⟨t', ⟨h3, h4⟩, h, -⟩ := callMeetsLeft_leaves (I := fun _ => True) A' Op M.first.1 hH hN hJ k trivial (fun _ _ _ _ _ => trivial) (epochs_earlier h2 E₄)
    exact ⟨u, t', ⟨vu, h1.trans h3, h4⟩, M, .inr ⟨drop, .inr (.inr h)⟩⟩
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op n8 hH hN hJ C M Mo P' fall lev neg near drop E₂
  exact ⟨u, t, ⟨vu, h1, h2⟩, M, .inl h3⟩

/-! ## 9. The smaller residual -/

/-- **After every exact hit `CallMeetsLeftAfter` holds**, up to `T`, for either leader. -/
def CallMeetsLeftAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsLeftAfter r α c β β' Ξ p p' g v T

/-- It contains the condition of task 8043. -/
theorem CallMeetsLeftAll.old (h : CallMeetsLeftAll r α c b b' Ξ l l' O v T) : CallMeetsFree r α c b b' Ξ l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsLeftAll` holds at every departure**, girt team or not. -/
theorem callMeetsLeft_all (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) :
    CallMeetsLeftAll r α c b b' Ξ l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsLeft_exact Op n8 hH hN hJ C V dn A hE
  · exact callMeetsLeft_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsRest` of task 8043, with `CallMeetsLeftAll` after the departure. -/
def CallMeetsLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsLeftAll r α c b b' Ξ l l' O v T

/-- **Containment**: the new residual implies the one of task 8043. -/
theorem CallMeetsLeftRest.old (h : CallMeetsLeftRest r α c b b' H Ξ a e l l' s t T) : CallMeetsRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsJoin` epochs, or in the first two epochs a leader calls and the conditions of `CallMeetsLeftRest` hold, with any condition `I` for `CallMeetsLeftAll` that every departure
with `callMeetsEpochs` epochs after it has (`all`). -/
theorem callMeetsLeft_over_or_of {I : ℝ → Finset (Fin w.1.n) → ℕ → Prop} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsJoin J N) v T)
    (all : Opn r α c e b b' l l' T → ∀ Ξ O q, PartedOff r α c b b' H Ξ a e l l' O q → r.EpochsBetween (callMeetsEpochs J N) q T → I Ξ O q) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧
      SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
        CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ I Ξ O v := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk (epochs_fewer hE (by unfold callMeetsJoin; omega))).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 (epochs_fewer hE (by unfold callMeetsJoin callMeetsEpochs callEpochs SevenLastManyEightAligned.lateEpochs restEpochs; omega : 1 + (2 + callMeetsEpochs J N) ≤ callMeetsJoin J N))
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₅ : r.EpochsBetween (callMeetsEpochs J N) q T := epochs_earlier (qu.trans hu) (epochs_fewer hE (by omega))
  have hE₂ : r.EpochsBetween (2 + restEpochs J N) q T := epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold callMeetsEpochs; omega))
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T := epochs_fewer hE₂ (by omega)
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ⟨callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩, callRest_free Op n8 hH hN hJ C W' hE₂, callLast_free Op n8 hH hN hJ C W' hE₄,
    callHit_free Op n8 hH hN hJ C W' h3.1 hE₄, all Op _ _ _ W' hE₅⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsJoin` epochs, or in the first two epochs a leader calls and `CallMeetsLeftRest` holds. -/
theorem callMeetsLeft_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsJoin J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsLeftRest r α c b b' H Ξ a e l l' s t T := 
  callMeetsLeft_over_or_of D n8 hF hH hN hJ C S F hk hE fun Op _ _ _ V h => callMeetsLeft_all Op n8 hH hN hJ C V h

/-- **The join, from a rest**, `n ≥ 8`: as `callMeets_over_or_never` of task 8043, with `CallMeetsLeftRest` in place of `CallMeetsRest`. -/
theorem callMeetsLeft_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsJoin J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsLeftRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeets_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsLeft_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
