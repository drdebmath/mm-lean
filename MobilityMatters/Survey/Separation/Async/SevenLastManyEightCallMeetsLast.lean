module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsAlone

/-!
# Even teams, C1 with three or more colours: after the last call from the common height

Hub task 8138, after 8123 (`SevenLastManyEightCallMeetsAlone.lean`) and 8107 (`SevenLastManyEightCallMeetsServe.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: after `CallMeetsAloneNone` of task 8123 (items (1) and (2) of the task) the start is over in time, or at a first later time another pattern than the service of the level `Ξ`
is read, one of three (`CallMeetsLastTurn`).  Whether the start is over in time after that is OPEN, and items (3) and (4) are OPEN.**

## The result, inside `Cast`

`Ξ` is the common height, `l`, `l'` lead the halves of `b`, `b'`, and `g`, the nearest follower of the half of `b`, was called first.  At `CallMeetsAloneNone` the last follower that rested at `Ξ` has just been called.  **Only the level `Ξ` is read** at `t` (`CallMeetsLastOnly`) if there is no home line and, when no
leader is outside its base column, no view with the true colours of the other followers fits a final phase, or a service of another level.

* **(over)** While only the level `Ξ` is read the start does not stay open (`callMeetsLast_ends`).  This is the count of task 8107, without its hypothesis that a follower rests at `Ξ`; that was used only to force the level.  In its place comes: the followers other than any one robot have two colours (`CallMeetsLastHues`, from `Cast`).
* **(first time)** So in an open start there is, within `callMeetsLastEpochs` epochs, a **first** time `t'` after `CallMeetsAloneNone` at which something else is read (`CallMeetsLastNext`); up to it only the level `Ξ` is read.  At `t'` one of these holds:
  1. **the final phase** (`CallMeetsLastFinal`): both leaders are inside, and a view fits a final phase of a level from `Ξ - 1/3` to `Ξ + 1/4`;
  2. **a lower level** (`CallMeetsLastLower`): both leaders are inside, and a view fits a service of a level at most `1/3` lower than `Ξ`, while a follower is called lower than its row or three followers are exactly at that level;
  3. **a home line** (`CallMeetsLastHome`): all followers are at one height, at least `3/2` under `Ξ`, both leaders are on the home lines to it, and `l` is, with its target, outside its base column.
* **(without the exception)** From `CallMeetsLeftCore` it is the final phase, or a follower is called lower than its row (`CallMeetsLastSunk`).

**A service whose level is the height of a follower on its row**, the case named in task 8123, is not what comes first (`callMeetsLast_turn`): such a level is at least `3/2` under `Ξ`, no leader is above the level of a pattern that fits (`callMeetsLast_lead_le`), and `l` is not lower than `Ξ - 1/3` inside its base column (`CallMeetsLastHigh`),
which holds at the coincidence and is kept by every event up to the first time.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".
*Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F` (in the joins).
*Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Base* is `K : CallMeetsLeftBase`; *Ex* is `ex : CallMeetsLeftEx` (another follower than `g` rests at `Ξ`); *Only* is `V : CallMeetsLastOnly`.
*Win* is `W : CallMeetsLastWin` (Base, Only, `CallMeetsLastHues`, and the floor `Ξ - 2κ - 1`), at all times of the stretch if a stretch is meant.  *Tail* is `U : CallMeetsServeTail` (no target is lower than the row).  *Top* is `P : CallMeetsServeTop`; *High* is `L : CallMeetsLastHigh`; *Floor* is `F`, the floor for all followers.
*Hues* is `hu : CallMeetsLastHues`.  *Keep* is `Q : CallMeetsLastKeep` (Base, Floor, Top and High for `l`, and a second follower `g'` on its row or lower).  *Last* is `L : CallMeetsAloneLast`; *None* is `Z : CallMeetsAloneNone`.  *Team* is `tm : Team`, *Even* is `ho`, *Colours* is `hc` (all shown colours are of the palette).
*True* is `cf`: the followers other than the viewer are shown with their colours.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsLast_core`** | `K : CallMeetsLeftCore`, Ex, Top, High for `l`, Floor at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` to `T₁` and `callMeetsLastEpochs` from `T₁` to `T` | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsLastNext` with the final phase or `CallMeetsLastSunk` (item 1 up to this state) |
| **`callMeetsLast_dropCore`** | `K : CallMeetsDropCore`, and the same | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsLastNext`; or `CallMeetsServeReads` with `CallMeetsDropFits` (item 2 up to this state) |
| **`callMeetsLast_ends`** | Open, Eight, Low, Sizes, Top for `l` at `s`, Win from `s` to `T`, `callMeetsLastEpochs` epochs from `s` | PROVED here, over time: impossible, so the start is over |
| **`callMeetsLast_first`** | Keep at `s`, Open, Eight, Low, Sizes, Hues, `callMeetsLastEpochs` epochs from `s` | PROVED here, over time: a first time at which not Only, with `CallMeetsLastTurn` |
| `callMeetsLast_next` | None, Last, Base, High for `l` at `s`, `on` (all followers but `z`, `y`, `y'` are exactly on their rows), `hd` (with `d` there is no `y'`), Open, Eight, Low, Sizes, Cast, `callMeetsLastEpochs` epochs from `s` | PROVED here, over time: `CallMeetsLastNext` |
| **`callMeetsLast_turn`** | Duo, Eight, Base, `ig`, `low` (a second follower `g'` on its row or lower), High for `l`, `no` (not Only) at `t` | PROVED here, one state: `CallMeetsLastTurn` |
| `callMeetsLast_start` | Last, Duo, Base, `ig`, `low` (a second follower `g'` on its row or lower) at `t` | PROVED here, one state: Only |
| `callMeetsLast_three` | Duo, Eight, Team, `falls` (no target is higher than the place), True, `hI` (a service), `lt` (its level is lower than `Ξ`), `no` (not `CallMeetsLastSunk`) | PROVED here, one state: three followers are exactly at that level |
| `callMeetsLast_final` | `B : CallMeetsLastTurn`, Duo, Cast, Base, `on` (all followers but `z` and `y` are exactly on their rows), `no` (not `CallMeetsLastSunk`) | PROVED here, one state: `CallMeetsLastFinal` |
| `callMeetsLast_no_home` | Duo, Cast, Base, `on`, `no` as before | PROVED here, one state: no home line |
| `callMeetsLast_fifth`, `callMeetsLast_team` | Duo, Eight, Team; Last, Duo | PROVED here, one state: a follower beside any four robots; Team |
| `callMeetsLast_on` | Win, Open, Now, Eight, `h` (a follower is called lower than its row, or the followers with `R` are exactly on their rows) at `t` | PROVED here, one event: `h` at `t + 1` |
| `CallMeetsLastKeep.next`, `CallMeetsLastKeep.win` | Keep, Only at `t`, Hues; Open, Now, Eight for the first | PROVED here, one event: Keep at `t + 1`; Win at `t` |
| **`callMeetsLast_high_next`**, `callMeetsLast_high_ex` | High for `l'`, Open, Now, Base, Only; Ex in place of Only | PROVED here, one event: High at `t + 1` |
| `callMeetsLast_high_step` | High for `l'`, Duo, `home` (no home line), `good`, `bad` (what a good look and a bad look give) | PROVED here, one event |
| `callMeetsLast_high_meets` | `M : CallHitLeftMeets`, Duo, `lev` (the target of `l` is at its height) | PROVED here, one state: High for `l` at the coincidence |
| `callMeetsLast_lead_le` | Team, Even, `hp` (`p` is a leader), Colours, `h` (a view fits) | PROVED here, one view: `p` is not above the level |
| **`callMeetsLast_lead`** | `hp`, Colours, `hF` (a final phase), `up` (`p` is less than `3/2` under the level) | PROVED here, one view: `p` is exactly at `(β, X + v)`; or on its base column with a follower shown with its colour exactly `1/4` off the row; or all followers are exactly on their rows, as shown.  Not used in the joins |
| `callMeetsLast_ge` | `hf` (a follower), `cf` (shown with its colour), `hI` (a service) | PROVED here, one view: it is not lower than its row for that level |
| `callMeetsLast_stay` | Team, Even, Colours, `hI` (a service), `no` (no final phase of the same level), True, `hi` (a follower), `hT` (its look), `base` (both leaders on their base columns), `hu` (two others have different colours) | PROVED here, one look: it stays |
| `callMeetsLast_foll` | Win, Open, Now, Eight, `hi` (a follower) | PROVED here, one event |
| `callMeetsLast_view`, `callMeetsLast_good`, `callMeetsLast_gone_blind` | Only, Duo; `hS` (a good view) for the first two, `hl` (a look of `l'`) for the second, `G : CallMeetsServeGone` for the third | PROVED here, one state; one look; one state |
| `callMeetsLast_bad` | Open, Now, Base, Only, `hB : CallMeetsServeBad` | PROVED here, one look |
| `callMeetsLast_way_good` | `W : CallMeetsServeWay`, Duo, Only, `hl` (a look of `l'`), `hS` (a good one) | PROVED here, one look |
| `callMeetsLast_ray_next` | `R : CallMeetsServeRay`, Duo, Base, Only, Tail, `hB` (no bad look), `hd` (with the direction `d`: each follower of the half rests, or the leader does) | PROVED here, one event |
| `callMeetsLast_gone_next`, `callMeetsLast_way_next`, `callMeetsLast_ray_bad` | the condition (`G`; `W`; `R`), Open, Now, Base, Only; Tail for the second, `hB` (a bad look) for the third | PROVED here, one event |
| `callMeetsLast_full_next`, `callMeetsLast_sits_next` | the condition (`F`; `S`) at `t`, Open, Now, Eight, Win, Tail at `t` and `t + 1`, `hB` (no bad look of `l'` at `t`); for the second in its place `hf` (a follower of the half) and `R`, `R'` (`CallMeetsServeRay` at `t` and `t + 1`) | PROVED here, one event |
| `callMeetsLast_top_next` | Top, Duo, Only | PROVED here, one event |
| `callMeetsLast_base_next` | Win, Open, Now, Eight | PROVED here, one event: Base and Floor at `t + 1` |
| `callMeetsLast_gone_ends` | `G : CallMeetsServeGone` at `s`, Open, Eight, Low, Sizes, Win from `s` to `T`, `1 + darkEpochs` epochs from `s` | PROVED here, over time: impossible |
| `callMeetsLast_below` | Win, Open, Now, `hy`, `lt` (a follower `y` is lower than its row) | PROVED here, one state: the others keep their targets, no leader has a good view |
| `callMeetsLast_tail` | Open, Low, Sizes, Win from `s` to `T`, Top for `l` at `s`, `st : s ≤ t`, `2 + darkEpochs` epochs from `t` | PROVED here, over time: Tail at `t` |
| `callMeetsLast_sees` | Open, Eight, Low, Sizes, Win from `s` to `T`, `N + 1` epochs from `s` to `u`, `1 + darkEpochs` from `u` | PROVED here, over time: `l'` has a good look before `u` |
| `callMeetsLast_ray_full` | `R : CallMeetsServeRay` at `s`, Open, Eight, Win, Tail from `s` to `v`, `hB` (no bad look of `l'`), `vT : v ≤ T`, `E`, `E'` (two epochs) | PROVED here, over time: `CallMeetsServeFull` |
| `callMeetsLast_ray_phase` | `R` at `s`, Open, Eight, Win, Tail from `s` to `v`, `vT : v ≤ T`, `su : s ≤ u`, two epochs from `u` to `v` | PROVED here, over time: the count is higher, or `CallMeetsServeFull` |
| `callMeetsLast_round` | Open, Eight, Low, Sizes, `1 + darkEpochs` epochs from `T'`, Win, Tail, `Q`, `Q'` (`CallMeetsServeWay` for `l'` and `l`) at `s`, one round from `s` to `v`, `vT : v ≤ T'` | PROVED here, over time: both counts are at most `n`, and one goes up |
| `callMeetsLast_count` | Open, Eight, Low, Sizes, `1 + darkEpochs` epochs from `T'` to `T`; Win, Tail from `s`, `CallMeetsServeWay` for `l'` with `M` and for `l` with `M'`, `2n + 1 ≤ M + M' + K`, `K + 1` rounds from `s` to `T'` | PROVED here, over time: impossible |
| `callMeetsLast_hues`, `CallMeetsLastHues.any` | Cast; Hues | PROVED here |
| **`callMeetsLast_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T₀`, `callMeetsServeEpochs` from `T₀` to `T₁`, `callMeetsLastEpochs` from `T₁` to `T` | PROVED here, over time: `CallMeetsLastAfter` |
| **`callMeetsLast_all`** | Open, Eight, Low, Sizes, Cast, Off at `v`, the same epochs | PROVED here, over time: `CallMeetsLastAll`, for either leader |
| **`callMeetsLast_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `hE` (`callMeetsLastJoin` epochs from `v`) | PROVED here, over time: over, or `CallMeetsLastRest` |
| **`callMeetsLast_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsLastRest` are OPEN |
| **`CallMeetsLastState.old`**, `CallMeetsLastAfter.old`, `CallMeetsLastAll.old`, **`CallMeetsLastRest.old`** | `h` (the new condition) | PROVED here: containment in those of task 8123 |
| `CallMeetsLastOnly`, `CallMeetsLastHues`, `CallMeetsLastWin`, `CallMeetsLastHigh`, `CallMeetsLastSunk`, `CallMeetsLastFinal`, `CallMeetsLastLower`, `CallMeetsLastHome`, `CallMeetsLastTurn`, `CallMeetsLastKeep`, `CallMeetsLastNext`, `CallMeetsLastState`, `CallMeetsLastAfter`, `CallMeetsLastAll`, `CallMeetsLastRest`, `callMeetsLastEpochs`, `callMeetsLastJoin` | | DEFINED |
| What follows `CallMeetsLastTurn`, without the exception (item 1) and with it (item 2): over in time, or an admitted run that is never over | | OPEN |
| `CallMeetsServeReads` with `CallMeetsDropFits`: impossible in an open start, over in time, or an admitted run has it (item 3) | | OPEN |
| An admitted run that reaches the exact hit, or that none does (item 4) | | OPEN |
| `CallMeetsLastRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

**In which sense the residual is smaller.**  `CallMeetsLastNext` is asked in addition to `CallMeetsAloneNone`, at a first later time.  What it takes out, the runs in which after `CallMeetsAloneNone` only the level `Ξ` is read for `callMeetsLastEpochs` epochs, is settled: the start is over (`callMeetsLast_ends`).
Each of the three patterns is a condition on the places and targets at one time.  No run that reaches one of these states is given in Lean, and none is known to us; so it is **not** proved that the residual is strictly smaller on the states that runs reach.
Every row marked PROVED is a proof; there is no computation in this file, no run was searched and nothing was simulated.

## Not covered here

* **What follows `CallMeetsLastTurn`** (items 1 and 2 of the task).  The final phase is also the regular end of the service, so it cannot be left out as a coincidence; a robot may then have a target of the final phase while another still has one for `Ξ`, or while a follower is under way.  For the same reason what follows a lower level
  and a home line is open, and whether an admitted run has them at all.  No Lean attempt was made on it.
* **`CallMeetsServeReads` with `CallMeetsDropFits`** (item 3), only after the exception: what `g` does then, whether an admitted run has it, and whether an admitted run has the exception `CallMeetsLeftDrop` at the coincidence at all.
* **An admitted run** that reaches the exact hit, or a proof that none does (item 4).
* **`CallMeetsLastRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit
  `CallMeetsLastAfter` holds, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then `CallMeetsLastState` comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in tasks 8023, 8043, 8065, 8085, 8107 and 8123;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **`CallMeetsLastAfter` speaks of four times**: the coincidence `u`, a time for the states of task 8085, a time for `CallMeetsAloneNone`, and the first later time of `CallMeetsLastNext`; the second and the third are not ordered.
* `CallMeetsLastRest` does not repeat the conditions of `OldLoose` on times after `t`.  Cases 3 and 4 of it speak, as in task 7892, also of a later time up to `T`.
* Items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsLastJoin` epochs left before `T`: `callMeetsLast_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallMeetsLast

open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenSeenService (halfOf)
open SevenOver (HomeX WaitX)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of sigOf_eq)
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
open SevenLastManyEightCallMeetsServe
open SevenLastManyEightCallMeetsAlone
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightMove (shown_eq)


/-! ## 1. One view -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col cc : Fin n → Fin m} {e : Fin n ≃ Fin n} {v X β ρ : ℝ} {f i p : Fin n} {y : ℝ × ℝ}

/-- A leader is not above the level of a pattern. -/
theorem callMeetsLast_lead_le (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hc : ∀ j, cc j ∈ palette col) (h : InService n (palette col) (Shown x cc v) X ∨ InFinal n (palette col) (Shown x cc v) X) :
    (x p).2 ≤ X + v := by
  have ray : Reach n (palette col) (Shown x cc v) β X ((x p).1, (x p).2 - v) → (x p).2 ≤ X + v := by
    rintro (h | ⟨q', hq', hf, hw', ⟨s, s0, s1, -, h2⟩, -⟩)
    · have : (x p).2 - v = X := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq'
      have h3 : (sigOf n (palette col) β X (((x j).1, (x j).2 - v), cc j)).2 < X := (sig_point tm.n5 ho hp.1 (tm.onCol hf) hw' hf (rk_pos (hc j)) (rk_le _ _)).2.1
      have h2 : (x p).2 - v - X = s * ((sigOf n (palette col) β X (((x j).1, (x j).2 - v), cc j)).2 - X) := h2
      nlinarith
  rcases h with h | h
  · exact ray (h.2.2 β hp.1 _ (Shown.mem p) hp.2)
  rcases h.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, -, h1⟩ | h1 | ⟨-, -, h1, -⟩ | ⟨-, h1 | ⟨-, -, -, h1⟩⟩
  · have h1 : (x p).2 - v = X - ((rk (palette col) (cc p) : ℝ) + 1 / 2) := h1
    have : (0 : ℝ) ≤ rk (palette col) (cc p) := Nat.cast_nonneg _
    linarith
  · have : (x p).2 - v = X := congrArg Prod.snd h1
    linarith
  · have h1 : (x p).2 - v ≤ X := h1
    linarith
  · exact ray h1
  · have h1 : (x p).2 - v ≤ X := h1
    linarith

/-- **Where a leader less than `3/2` under the level `X + v` is in a pattern of the final phase**: exactly at `(β, X + v)`; or on its base column, a follower shown with its colour being exactly `1/4` off its row; or all followers are exactly on their rows, as they are shown. -/
theorem callMeetsLast_lead (hp : Leads x β p) (hc : ∀ j, cc j ∈ palette col) (hF : InFinal n (palette col) (Shown x cc v) X) (up : X + v - 3 / 2 < (x p).2) :
    x p = (β, X + v) ∨ ((x p).1 = β ∧ ∃ q, (Foll n (x q).1 ∧ cc q = cc p) ∧ |(x q).2 - row (X + v) (rk (palette col) (cc q))| = 1 / 4) ∨
      ∀ q, Foll n (x q).1 → (x q).2 = row (X + v) (rk (palette col) (cc q)) := by
  rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, -, h1⟩ | h1 | ⟨h1, -, -, q, hq, hf, cq, -, h2⟩ | ⟨h1, -⟩
  · have h1 : (x p).2 - v = X - ((rk (palette col) (cc p) : ℝ) + 1 / 2) := h1
    have : (1 : ℝ) ≤ rk (palette col) (cc p) := by exact_mod_cast rk_pos (hc p)
    linarith
  · have h2 : (x p).1 = β := congrArg Prod.fst h1
    have h3 : (x p).2 - v = X := congrArg Prod.snd h1
    exact .inl (Prod.ext h2 (by show (x p).2 = X + v; linarith))
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have h2 : |(x j).2 - v - (X - ((rk (palette col) (cc j) : ℝ) + 1 / 2))| = 1 / 4 := h2
    refine .inr (.inl ⟨h1, j, ⟨hf, cq⟩, ?_⟩)
    rw [← h2]; congr 1; unfold row; ring
  · refine .inr (.inr fun q hq => ?_)
    have h1 : (x q).2 - v = X - ((rk (palette col) (cc q) : ℝ) + 1 / 2) := h1 _ (Shown.mem q) hq
    unfold row; linarith

/-- A follower that is shown with its colour is not lower than its row for the level of a service. -/
theorem callMeetsLast_ge (hf : Foll n (x f).1) (cf : cc f = col f) (hI : InService n (palette col) (Shown x cc v) X) : rowOf col (X + v) f ≤ (x f).2 := by
  have r1 : rowOf col (X + v) f = X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl
  have k0 : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
  rw [r1]
  rcases hI.2.1 _ (Shown.mem f) hf with (h | h) | ⟨-, -, -, ⟨h, -⟩, -⟩
  · have h : (x f).2 - v = X := h
    linarith
  · have h : (x f).2 - v = X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := h
    rw [cf] at h; linarith
  · have h : X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) < (x f).2 - v := h
    rw [cf] at h; linarith

/-- **With both leaders on their base columns a follower stays**, if a service fits its view and no final phase of the same level does, and two other followers have different colours. -/
theorem callMeetsLast_stay (tm : Team x col e) (ho : ¬ Odd n) (hc : ∀ j, cc j ∈ palette col) (hI : InService n (palette col) (Shown x cc (x i).2) X) (no : ¬ InFinal n (palette col) (Shown x cc (x i).2) X)
    (cf : ∀ f, f ≠ i → Foll n (x f).1 → cc f = col f) (hi : Foll n (x i).1) (hT : Turn col x i ρ y) (base : ∀ β p, Leads x β p → (x p).1 = β)
    (hu : ∃ f f', (Foll n (x f).1 ∧ Foll n (x f').1) ∧ (f ≠ i ∧ f' ≠ i) ∧ col f ≠ col f') : y = x i := by
  refine (SevenLastFalls.look_read tm ho hi hT base).resolve_right fun ⟨a, X', V, _⟩ => ?_
  have k1 : ∀ {d}, d ∈ palette col → (1 : ℝ) ≤ rk (palette col) d := fun hd => by exact_mod_cast rk_pos hd
  have good : ∀ f, Foll n (x f).1 → (x f).2 = X + (x i).2 ∨ (x f).2 = X + (x i).2 - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := fun f hf => by
    rcases hI.2.1 _ (Shown.mem f) hf with (h | h) | ⟨b, hb, o, -, q, hq, wq, e1⟩
    · have h : (x f).2 - (x i).2 = X := h
      exact .inl (by linarith)
    · have h : (x f).2 - (x i).2 = X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := h
      exact .inr (by linarith)
    · exfalso
      obtain ⟨j, rfl⟩ := Shown.ex hq
      have e2 : (x j).1 = (sig n (palette col).card b X (x f).1 (rk (palette col) (cc f))).1 := (Prod.ext_iff.1 e1).1
      have pt := (sig_point (Ξ := X) tm.n5 ho hb (tm.onCol hf) o hf (rk_pos (hc f)) (rk_le (palette col) (cc f))).1
      rw [← e2, base b j ⟨hb, wq⟩, SevenOver.offs_self] at pt
      exact lt_irrefl _ pt
  have gp : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (X' - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f h1 h2 => (V.others f h1 h2).1
  have own : |(x i).2 - (X' - ((rk (palette col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
  obtain ⟨u, u', ⟨hu1, hu2⟩, ⟨n1, n2⟩, ne⟩ := hu
  have on : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = X + (x i).2 - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := fun f fi hf => by
    refine (good f hf).resolve_left fun top => ?_
    have h1 := (abs_le.1 (gp f fi hf)).2
    have h2 := k1 (mem_palette col f)
    have all : ∀ j, j ≠ i → Foll n (x j).1 → (x j).2 = X + (x i).2 := fun j ji hj => (good j hj).resolve_right fun h => by
      have h3 := (abs_le.1 (gp j ji hj)).1
      rw [h, cf j ji hj] at h3
      linarith
    have a1 := abs_le.1 (gp u n1 hu1)
    have a2 := abs_le.1 (gp u' n2 hu2)
    rw [all u n1 hu1] at a1
    rw [all u' n2 hu2] at a2
    exact ne (SevenLastFalls.rk_close (mem_palette _ u) (mem_palette _ u') (abs_lt.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩))
  have a1 := abs_le.1 (gp u n1 hu1)
  rw [on u n1 hu1, cf u n1 hu1] at a1
  have oi : (x i).2 = X + (x i).2 - ((rk (palette col) (cc i) : ℝ) + 1 / 2) := (good i hi).resolve_left fun h => by
    have := (abs_le.1 own).2
    have h2 := k1 V.mem
    linarith [a1.1]
  refine no ⟨fun q hq hf => ?_, fun b hb q hq wq => ?_⟩
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have z : off (palette col) X (((x j).1, (x j).2 - (x i).2), cc j) = 0 := by
      show (x j).2 - (x i).2 - (X - ((rk (palette col) (cc j) : ℝ) + 1 / 2)) = 0
      by_cases ji : j = i
      · rw [ji]; linarith
      · linarith [on j ji hf]
    rw [z]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    refine .inr (.inl ?_)
    rcases hI.2.2 b hb _ hq wq with h | ⟨q, hq', hf, o, ⟨s, -, -, h1, h2⟩, -⟩
    · exact h
    · obtain ⟨k, rfl⟩ := Shown.ex hq'
      have pt := (sig_point (Ξ := X) tm.n5 ho hb (tm.onCol hf) o hf (rk_pos (hc k)) (rk_le (palette col) (cc k))).1
      have h1 : (x j).1 - b = s * ((sig n (palette col).card b X (x k).1 (rk (palette col) (cc k))).1 - b) := h1
      have h2 : (x j).2 - (x i).2 - X = s * ((sigOf n (palette col) b X (((x k).1, (x k).2 - (x i).2), cc k)).2 - X) := h2
      have hj : (x j).1 = b := base b j ⟨hb, wq⟩
      rw [hj, sub_self] at h1
      have s0 : s = 0 := (mul_eq_zero.1 h1.symm).resolve_right fun h => by
        rw [sub_eq_zero.1 h, SevenOver.offs_self] at pt
        exact lt_irrefl _ pt
      rw [s0, zero_mul] at h2
      exact Prod.ext hj (by show (x j).2 - (x i).2 = X; linarith)

end views

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f k p y y' z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v M : ℕ} {O : Finset (Fin w.1.n)}

/-! ## 2. Only the level `Ξ` is read -/

/-- **Only the level `Ξ` is read**, a condition on the places at `t`: there is no home line; and if no leader is outside its base column, no robot `i` has a view, with any colours for itself and for the leaders and the true ones for the other followers, that fits a pattern of
the final phase, or a service of another level than `Ξ`. -/
def CallMeetsLastOnly (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r α c t) H) ∧ ((∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) → ∀ (i : Fin w.1.n) (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), (∀ j, cc j ∈ palette w.1.col) →
    (∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) → ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∧ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X → X + V = Ξ))

/-- Beside every robot two followers have different colours. -/
def CallMeetsLastHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) : Prop :=
  ∀ i, ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ (f ≠ i ∧ f' ≠ i) ∧ w.1.col f ≠ w.1.col f'

theorem CallMeetsLastHues.any (h : CallMeetsLastHues r α c) (i : Fin w.1.n) : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f' :=
  let ⟨f, f', h1, _, h3⟩ := h i
  ⟨f, f', h1, h3⟩

theorem callMeetsLast_hues (C : Cast r α c l l' a) : CallMeetsLastHues r α c := fun i => by
  obtain ⟨k, hk, ki⟩ := C.kin' i
  obtain ⟨f, hf, fi⟩ := C.foe i
  exact ⟨k, f, ⟨hk.1, hf.1⟩, ⟨ki, fi⟩, by rw [hk.2]; exact hf.2.symm⟩

/-- **What holds in the stretch**, a condition on the places and targets at `t`: `CallMeetsServeWin` of task 8107 with `CallMeetsLastOnly` in place of the follower that rests at `Ξ`, and without the condition on the view of `g`. -/
structure CallMeetsLastWin (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop extends CallMeetsLeftBase r α c Ξ g t where
  only : CallMeetsLastOnly r α c Ξ t
  hues : CallMeetsLastHues r α c
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2

/-- **One event for a follower**, also for `g`: it keeps its target; or it is called, not upwards and not lower than the lowest row for `Ξ`, no leader is outside or more than `1/3` under `Ξ`, and the leader of its half stands on a signal point for it. -/
theorem callMeetsLast_foll (W : CallMeetsLastWin r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i ∨ (plc r α c (t + 1) i = plc r α c t i ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∧
      (∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 ∧ Ξ - 1 / 3 ≤ (plc r α c t p).2) ∧ ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastMono.out_stay Op ht hi' hT hp h)
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have tm := team_le D ins
  rcases SevenLastBadInside.gate tm (Op.no_wait ht) W.only.1 hi'.foll hT with h | ⟨cc, hc, cf, X, hX⟩
  · exact .inl h
  obtain ⟨no, lv⟩ := W.only.2 ins i cc _ X hc cf
  have hI := hX.resolve_right no
  have lv := lv hI
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) W.only.1 hi'.foll hT with h | base | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · obtain ⟨f, f', ⟨h1, h2⟩, h3⟩ := W.hues i
    exact .inl (callMeetsLast_stay tm D.even hc hI no cf hi'.foll hT base ⟨f, f', ⟨(D.inner t h1).foll, (D.inner t h2).foll⟩, h3⟩)
  have eY := callMeetsServe_level tm D.even n8 hI lv hc cf hp hi'.foll o k1 k2 h1 h2
  subst eY
  have a4 : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  have a5 : row Y k = Y - ((k : ℝ) + 1 / 2) := rfl
  exact .inr ⟨⟨by rw [e1], by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], h5⟩, fun β p hp => ⟨ins β p hp, callMeetsServe_reach tm D.even hI lv hc hp⟩, β, p, k, ⟨hp, hi, by rw [← D.column t hi]; exact o⟩, ⟨k1, k2⟩, by rw [h1]; unfold CallMeetsLeftSig; rw [D.column t hi]⟩

/-- **A good view of a leader** fits a service of the level `Ξ`. -/
theorem callMeetsLast_view (V : CallMeetsLastOnly r α c Ξ t) (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) p) : (∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0) ∧
    ∃ cc X, ((∀ j, cc j ∈ palette w.1.col) ∧ ∀ f, f ≠ p → cc f = w.1.col f) ∧ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc 0) X ∧ X + 0 = Ξ := by
  have ins := SevenLooseHalt.inside_of D hS
  obtain ⟨d, hd, -, X, h₀⟩ := hS
  have hc : ∀ j, (if j = p then d else w.1.col j) ∈ palette w.1.col := fun j => by split_ifs; exacts [hd, mem_palette _ _]
  have cf : ∀ f, f ≠ p → (if f = p then d else w.1.col f) = w.1.col f := fun f h => ite_eq_right h
  have h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) X := h₀
  rw [show SevenSeenInside.seenBy w.1.col (plc r α c t) p d = Shown (plc r α c t) (fun j => if j = p then d else w.1.col j) 0 from (shown_eq p d).symm] at h
  obtain ⟨no, lv⟩ := V.2 ins p _ 0 X hc fun f h _ => cf f h
  have hI := h.resolve_right no
  exact ⟨ins, _, X, ⟨hc, cf⟩, hI, lv hI⟩

/-! ## 3. The looks of a leader, and the count, as in task 8107 -/

/-- **A bad look**: the leader is gone, or it goes level and outwards, by `δ/α` or to `2/5` outside. -/
theorem callMeetsLast_bad (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) (hB : CallMeetsServeBad r α c l' t) :
    CallMeetsServeGone r α c b' Ξ l' (t + 1) ∨ ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 < offs b' (tgt r α c (t + 1) l').1) ∧
      (2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 ∨ offs b' (plc r α c t l').1 + δ / α ≤ offs b' (tgt r α c (t + 1) l').1) := by
  obtain ⟨hl, hS⟩ := hB
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  have home := V.1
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
theorem callMeetsLast_good (V : CallMeetsLastOnly r α c Ξ t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    CallMeetsServeRay r α c b' Ξ l' True 0 (t + 1) ∧ ∀ f, Mate r α c b' f → (plc r α c t f).2 ≤ Ξ ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f ∨ plc r α c t l' = CallMeetsServeSig r α c b' Ξ f) := by
  have ins := SevenLooseHalt.inside_of D hS
  have tm := team_le D ins
  have eS : ∀ d, SevenSeenInside.seenBy w.1.col (plc r α c t) l' d = Shown (plc r α c t) (fun j => if j = l' then d else w.1.col j) 0 := fun d => (shown_eq l' d).symm
  have hc : ∀ {d}, d ∈ palette w.1.col → ∀ j, (if j = l' then d else w.1.col j) ∈ palette w.1.col := fun hd j => by split_ifs; exacts [hd, mem_palette _ _]
  have cf : ∀ d f, f ≠ l' → Foll w.1.n (plc r α c t f).1 → (if f = l' then d else w.1.col f) = w.1.col f := fun d f h _ => ite_eq_right h
  obtain ⟨d, hd, -, X, h₀⟩ := hS
  have h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l' d) X := h₀
  rw [eS] at h
  obtain ⟨no, lv⟩ := V.2 ins l' _ 0 X (hc hd) (cf d)
  have hI := h.resolve_right no
  have lv := lv hI
  rw [add_zero] at lv
  subst lv
  have le : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ X := fun f hf => by simpa using foll_le hf h
  rw [← eS] at hI
  obtain ⟨S, A⟩ := SevenSeenService.lead_look tm (D.lead' t) (D.look hl).2.2 hI fun ⟨d', hd', X', h'⟩ => by
    rw [eS] at h'
    exact (V.2 ins l' _ 0 X' (hc hd') (cf d')).1 h'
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


/-- **A good look keeps the count.** -/
theorem callMeetsLast_way_good (W : CallMeetsServeWay r α c b' Ξ l' M t) (D : Duo r α c e b b' l l') (V : CallMeetsLastOnly r α c Ξ t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    CallMeetsServeRay r α c b' Ξ l' True M (t + 1) := by
  obtain ⟨e0, ep, -⟩ := D.look hl
  have G := (callMeetsLast_good V D hl hS).1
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
theorem callMeetsLast_ray_next {d : Prop} (R : CallMeetsServeRay r α c b' Ξ l' d M t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) (U : CallMeetsServeTail r α c Ξ t)
    (hB : ¬ CallMeetsServeBad r α c l' t) (hd : d → ∀ f, Mate r α c b' f → tgt r α c t f = plc r α c t f ∨ tgt r α c t l' = plc r α c t l') : CallMeetsServeRay r α c b' Ξ l' d M (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e3, e4⟩ | ⟨hl, -, -, -⟩
  swap
  · obtain ⟨h1, k, s, s', h2, h3, h4, ⟨h5, h7⟩, h6⟩ := callMeetsLast_way_good (.inr (.inl R.weak)) D V hl (by by_contra h; exact hB ⟨hl, h⟩)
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
theorem callMeetsLast_gone_blind (G : CallMeetsServeGone r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (V : CallMeetsLastOnly r α c Ξ t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨ins, cc, X, ⟨hc, -⟩, hI, lv⟩ := callMeetsLast_view V D hS
  have := callMeetsServe_reach (team_le D ins) D.even hI lv hc (D.lead' t)
  rcases G with G | G
  · linarith [ins b' l' (D.lead' t), G.1]
  · linarith [G.1]


/-- **It stays gone.** -/
theorem callMeetsLast_gone_next (G : CallMeetsServeGone r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) : CallMeetsServeGone r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    unfold CallMeetsServeGone
    rw [eo, eh, e2]
    refine G.imp (fun W => ⟨?_, W.2⟩) fun W => ⟨SevenLastBadInside.mix_lt g0 g1 W.1 W.2, W.2⟩
    nlinarith [mul_nonneg g0 W.2.le, mul_nonneg (sub_nonneg.2 g1) W.1.le, W.1, W.2]
  · rcases callMeetsLast_bad Op ht K V ⟨hl, callMeetsLast_gone_blind G D V⟩ with B | ⟨⟨k1, k2⟩, -⟩
    · exact B
    unfold CallMeetsServeGone
    rw [ep, k1]
    exact G.imp (fun W => ⟨W.1, W.1.trans k2⟩) fun W => ⟨W.1, W.1⟩

/-- **One event for the count.** -/
theorem callMeetsLast_way_next (W : CallMeetsServeWay r α c b' Ξ l' M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) (U : CallMeetsServeTail r α c Ξ t) :
    CallMeetsServeWay r α c b' Ξ l' M (t + 1) := by
  have D := Op.duo
  by_cases hB : CallMeetsServeBad r α c l' t
  · obtain ⟨e0, ep, -⟩ := D.look hB.1
    have B := callMeetsLast_bad Op ht K V hB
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
    · exact .inr (.inr (.inr (callMeetsLast_gone_next W Op ht K V)))
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, -, -⟩
  swap
  · exact .inr (.inl (callMeetsLast_way_good W D V hl (by by_contra h; exact hB ⟨hl, h⟩)).weak)
  have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1]; exact offs_mix D.b0' _ _ _
  have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
  rcases W with W | W | W | W
  · exact .inl W
  · exact .inr (.inl (callMeetsLast_ray_next W D K V U hB False.elim))
  · obtain ⟨⟨k1, k2⟩, f, s, h1, s0, lev, h2, h3⟩ := W
    have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [eh, k1]; ring
    exact .inr (.inr (.inl ⟨⟨by rw [e2, eh]; exact k1, by rw [eo, e2]; exact mix_le g0 g1 k2 le_rfl⟩, f, s, h1, s0, by rw [eh]; exact lev, by rw [eo]; exact mix_ge g0 g1 h2 h3.le, by rw [e2]; exact h3⟩))
  · exact .inr (.inr (.inr (callMeetsLast_gone_next W Op ht K V)))

/-- **A bad look from a ray raises the count.** -/
theorem callMeetsLast_ray_bad {d : Prop} (R : CallMeetsServeRay r α c b' Ξ l' d M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) (hB : CallMeetsServeBad r α c l' t) :
    CallMeetsServeWay r α c b' Ξ l' (M + 1) (t + 1) := by
  have ep := (Op.duo.look hB.1).2.1
  rcases callMeetsLast_bad Op ht K V hB with B | ⟨⟨k1, k2⟩, -⟩
  · exact .inr (.inr (.inr B))
  obtain ⟨-, f, s, -, ⟨mf, hM⟩, ⟨⟨s0, -⟩, -⟩, ⟨e1, -⟩, -⟩ := R
  exact .inr (.inr (.inl ⟨⟨by rw [ep]; exact k1, by rw [ep]; exact k2.le⟩, f, s, ⟨mf, by omega⟩, s0, by rw [ep, e1], by rw [ep, e1], by rw [← e1]; exact k2⟩))

/-- **One event for a follower**, while its leader is on its rays before and after it. -/
theorem callMeetsLast_sits_next {d d₁ d₂ : Prop} {M' : ℕ} (S : CallMeetsServeSits r α c b' Ξ l' f d t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hf : Mate r α c b' f) (W : CallMeetsLastWin r α c Ξ g t) (W' : CallMeetsLastWin r α c Ξ g (t + 1))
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
  rcases callMeetsLast_foll W Op ht n8 hf.1 with k | ⟨-, -, β, p, q, ⟨hp, mf⟩, hq, h1⟩
  · exact .inl ⟨by rw [k, e1, st], by rw [e1]; exact hd⟩
  obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D hf.1) mf.2 hf.2
  obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
  rcases (R.hold D hf hq h1).2 with on | st'
  · exact done (U.on D W.toCallMeetsLeftBase hf.1 on)
  · exact still hq h1 st'

/-- **One event for a served half.** -/
theorem callMeetsLast_full_next (F : CallMeetsServeFull r α c b' Ξ l' M t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (W : CallMeetsLastWin r α c Ξ g t) (W' : CallMeetsLastWin r α c Ξ g (t + 1))
    (U : CallMeetsServeTail r α c Ξ t) (U' : CallMeetsServeTail r α c Ξ (t + 1)) (hB : ¬ CallMeetsServeBad r α c l' t) : CallMeetsServeFull r α c b' Ξ l' M (t + 1) := by
  have D := Op.duo
  have R' := callMeetsLast_ray_next F.1 D W.toCallMeetsLeftBase W.only U hB fun _ f mf => (F.2 f mf).2.imp And.left And.right
  refine ⟨R', fun f mf => ⟨?_, callMeetsLast_sits_next (F.2 f mf).2 Op ht n8 mf W W' U U' F.1 R'⟩⟩
  obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t f
  rw [h1]; exact mix_le g0 g1 (F.2 f mf).1 ((W.falls f mf.1).trans (F.2 f mf).1)

/-- **Two epochs on the rays**: the half is served. -/
theorem callMeetsLast_ray_full {u v : ℕ} (R : CallMeetsServeRay r α c b' Ξ l' False M s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (W : ∀ t, s ≤ t → t ≤ v → CallMeetsLastWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ v → CallMeetsServeTail r α c Ξ t)
    (hB : ∀ t, s ≤ t → t < v → ¬ CallMeetsServeBad r α c l' t) (vT : v ≤ T) (E : r.Epoch s u) (E' : r.Epoch u v) : CallMeetsServeFull r α c b' Ξ l' M v := by
  have D := Op.duo
  have uv : u ≤ v := E'.1
  have ray : ∀ t, s ≤ t → t ≤ v → CallMeetsServeRay r α c b' Ξ l' False M t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => R
    | succ t h1 ih => exact fun h2 => callMeetsLast_ray_next (ih (by omega)) D (W t h1 (by omega)).toCallMeetsLeftBase (W t h1 (by omega)).only (U t h1 (by omega)) (hB t h1 h2) False.elim
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E' l'
  have su : s ≤ u := E.1
  have sits : ∀ f, Mate r α c b' f → CallMeetsServeSits r α c b' Ξ l' f False q := fun f mf => by
    obtain ⟨q', p1, p2, p3, -, -⟩ := SevenLooseCut.next_look D E f
    have : ∀ t, q' ≤ t → t ≤ q → CallMeetsServeSits r α c b' Ξ l' f False t := by
      intro t h1
      induction t, h1 using Nat.le_induction with
      | base => exact fun _ => .inl ⟨(D.look p3).1, False.elim⟩
      | succ t h1 ih => exact fun h2 => callMeetsLast_sits_next (ih (by omega)) Op (by omega) n8 mf (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (ray t (by omega) (by omega)) (ray (t + 1) (by omega) (by omega))
    exact this q (by omega) le_rfl
  have hS : Snd w.1.col (plc r α c q) l' := by by_contra h; exact hB q (by omega) (by omega) ⟨q3, h⟩
  have Wq := W q (by omega) (by omega)
  have Uq := U q (by omega) (by omega)
  have Rq := ray q (by omega) (by omega)
  obtain ⟨-, G⟩ := callMeetsLast_good Wq.only D q3 hS
  have R1 := callMeetsLast_way_good (.inr (.inl Rq)) D Wq.only q3 hS
  have start : CallMeetsServeFull r α c b' Ξ l' M (q + 1) := by
    refine ⟨R1, fun f mf => ⟨by rw [(D.look q3).2.1]; exact (G f mf).1, ?_⟩⟩
    refine callMeetsLast_sits_next (t := q) ?_ Op (by omega) n8 mf Wq (W (q + 1) (by omega) (by omega)) Uq (U (q + 1) (by omega) (by omega)) Rq R1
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
    | succ t h1 ih => exact fun h2 => callMeetsLast_full_next (ih (by omega)) Op (by omega) n8 (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (hB t (by omega) (by omega))
  exact this v (by omega) le_rfl

/-! ## 4. The whole stretch -/

theorem callMeetsLast_top_next (P : CallMeetsServeTop r α c Ξ l' t) (D : Duo r α c e b b' l l') (V : CallMeetsLastOnly r α c Ξ t) : CallMeetsServeTop r α c Ξ l' (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · exact ⟨by rw [e1]; exact mix_le g0 g1 P.1 P.2, by rw [e2]; exact P.2⟩
  refine ⟨by rw [ep]; exact P.1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨⟨-, k, s, s', ⟨mk, -⟩, ⟨-, s0', s1'⟩, ⟨-, e2⟩, -⟩, -⟩ := callMeetsLast_good V D hl hS
    have pk := callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)
    rw [e2]; exact (callMeetsLeft_ray s0' s1' pk.2.1.le).2
  · exact (D.bad_mono hl ⟨V.1, hS⟩).2.trans P.1

/-- **One event keeps the conditions of the stretch** that do not speak of views. -/
theorem callMeetsLast_base_next (W : CallMeetsLastWin r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) : CallMeetsLeftBase r α c Ξ g (t + 1) ∧
    ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c (t + 1) i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 := by
  have D := Op.duo
  refine ⟨⟨W.inn, W.low.next D ((callMeetsLast_foll W Op ht n8 W.inn).imp id fun h => h.1.2.2), fun i hi => ?_⟩, fun i hi => ?_⟩
  · rcases callMeetsLast_foll W Op ht n8 hi with k | ⟨⟨k, -, k'⟩, -⟩
    · obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t i
      rw [k, h1]; exact mix_ge g0 g1 (W.falls i hi) le_rfl
    · rw [k]; exact k'
  · obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t i
    refine ⟨by rw [h1]; exact mix_ge g0 g1 (W.floor i hi).1 (W.floor i hi).2, ?_⟩
    rcases callMeetsLast_foll W Op ht n8 hi with k | ⟨⟨-, k, -⟩, -⟩
    · rw [k]; exact (W.floor i hi).2
    · exact k

/-- **A leader that is gone ends the start**: nobody is called any more, so after one epoch `g` rests for good. -/
theorem callMeetsLast_gone_ends (G : CallMeetsServeGone r α c b' Ξ l' s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) (hE : r.EpochsBetween (1 + darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → CallMeetsServeGone r α c b' Ξ l' t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => G
    | succ t h1 ih => exact fun h2 => callMeetsLast_gone_next (ih (by omega)) Op (by omega) (W t h1 (by omega)).toCallMeetsLeftBase (W t h1 (by omega)).only
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E g
  rcases run q q1 (by omega) with G' | G'
  · obtain ⟨hB, hR⟩ := Op.rels hH
    exact Op.outside_end hB hR (N := N) G' (fun t h1 h2 => (W t (by omega) h2).only.1) (by linarith) (epochs_fewer (epochs_earlier (by omega) hE) (by unfold darkEpochs; omega))
  have ig := (W q q1 (by omega)).inn
  have rest : ∀ t, q ≤ t → t ≤ T → tgt r α c t g = plc r α c t g ∧ (plc r α c t g).2 = (plc r α c q g).2 := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨(D.look q3).1, rfl⟩
    | succ t h1 ih =>
      intro h2
      have hz := ih (by omega)
      obtain ⟨γ, -, -, e1⟩ := callRay_event D t g
      rw [hz.1, mix_self] at e1
      rcases callMeetsLast_foll (W t (by omega) (by omega)) Op (by omega) n8 ig with k | ⟨-, k, -⟩
      · exact ⟨by rw [k, e1]; exact hz.1, by rw [e1]; exact hz.2⟩
      · have := k b' l' (D.lead' t)
        rcases run t (by omega) (by omega) with G | G
        · linarith [G.1]
        · linarith [G.1]
  obtain ⟨u₀, h1, h2⟩ := dark_over (s := q) (k := g) (y := (plc r α c q g).2) (F := Ξ - 2 * (palette w.1.col).card - 1) D Op.frame hH hN hJ ig
    ⟨fun τ h1 h2 => (W τ (by omega) h2).only.1, fun τ h1 h2 => callMeetsLast_gone_blind (run τ (by omega) h2) D (W τ (by omega) h2).only, fun τ h1 h2 i hi => ((W τ (by omega) h2).floor i (D.inner 0 hi)).1,
      fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; exact ⟨h4, by rw [h3]; exact h4⟩⟩
    ⟨by linarith [G'.1, hH.1], by linarith [G'.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact Op.opn u₀ h1 h2


/-- **Every leader has a good look within `N + 1` epochs.** -/
theorem callMeetsLast_sees {u : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) (hE : r.EpochsBetween (N + 1) s u) (hE' : r.EpochsBetween (1 + darkEpochs J N) u T) :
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
    · have := callMeetsLast_gone_next B Op (by omega) Wt.toCallMeetsLeftBase Wt.only
      exact ⟨.inl this, fun _ => .inl this⟩
    by_cases hl : r.Looks t l'
    · rcases callMeetsLast_bad Op (by omega) Wt.toCallMeetsLeftBase Wt.only ⟨hl, no t ⟨h1, h2⟩ hl⟩ with G | ⟨⟨-, k2⟩, k3⟩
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
        | succ t k1 ih => exact fun k2 => callMeetsLast_gone_next (ih (by omega)) Op (by omega) (W t (by omega) (by omega)).toCallMeetsLeftBase (W t (by omega) (by omega)).only
      exact this q q1 le_rfl
    · rw [min_eq_left (by linarith [hH.1])] at B
      exact .inl ⟨by rw [q4]; linarith, by rw [q5]; linarith⟩
  exact callMeetsLast_gone_ends G Op n8 hH hN hJ (fun t k1 k2 => W t (by omega) k2) (epochs_earlier (by omega) hE')

/-- **While a follower `y` is lower than its row**, all others keep their targets, and no leader has a good view. -/
theorem callMeetsLast_below (W : CallMeetsLastWin r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (hy : Inner w.1.n (plc r α c 0 y).1) (lt : (plc r α c t y).2 < rowOf w.1.col Ξ y) :
    (∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ y → tgt r α c (t + 1) i = tgt r α c t i) ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have D := Op.duo
  have fy := (D.inner t hy).foll
  refine ⟨fun i hi iy => ?_, fun β p hp hS => ?_⟩
  · have hi' := D.inner t hi
    rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact e2
    rw [e0]
    by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := out
      exact SevenLastMono.out_stay Op ht hi' hT hp h
    have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
    refine (SevenLastBadInside.gate (team_le D ins) (Op.no_wait ht) W.only.1 hi'.foll hT).resolve_right ?_
    rintro ⟨cc, hc, cf, X, hX⟩
    obtain ⟨no, lv⟩ := W.only.2 ins i cc _ X hc cf
    have hI := hX.resolve_right no
    have := callMeetsLast_ge fy (cf y (Ne.symm iy) fy) hI
    rw [lv hI] at this
    exact absurd lt (not_lt.2 this)
  · obtain ⟨ins, cc, X, ⟨-, cf⟩, hI, lv⟩ := callMeetsLast_view W.only D hS
    have := callMeetsLast_ge fy (cf y fun h => D.inner t hy β hp.1 (h ▸ hp.2)) hI
    rw [lv] at this
    exact absurd lt (not_lt.2 this)

/-- **Whoever is called lower than its row ends the start**: when it is under its row all others freeze, and no leader has a good view any more. -/
theorem callMeetsLast_tail (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) (P : CallMeetsServeTop r α c Ξ l s) (st : s ≤ t) (hE : r.EpochsBetween (2 + darkEpochs J N) t T) : CallMeetsServeTail r α c Ξ t := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro y iy
  by_contra lt
  have lt := not_le.1 lt
  obtain ⟨u, ⟨u₁, E₁, u₂, E₂, hu⟩, hE⟩ := epochs_add 2 hE
  have hu : u₂ ≤ u := hu
  have uT := epochs_le hE
  have t1 : t ≤ u₁ := E₁.1
  have t2 : u₁ ≤ u₂ := E₂.1
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E₁ y
  have low : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ y).2 < rowOf w.1.col Ξ y := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => by rw [v4]; exact lt
    | succ τ h1 ih =>
      intro h2
      have h3 := ih (by omega)
      obtain ⟨γ, g0, g1, h4⟩ := callRay_event D τ y
      rw [h4]; exact SevenLastBadInside.mix_lt g0 g1 h3 (((W τ (by omega) (by omega)).falls y iy).trans_lt h3)
  have top : ∀ τ, s ≤ τ → τ ≤ T → CallMeetsServeTop r α c Ξ l τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => P
    | succ τ h1 ih => exact fun h2 => callMeetsLast_top_next (ih (by omega)) D.symm (W τ h1 (by omega)).only
  obtain ⟨k, -, ⟨ik, -⟩, ⟨ky, -⟩, -⟩ := (W t st (by omega)).hues y
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E₂ k
  have rest : ∀ τ, q ≤ τ → τ ≤ T → tgt r α c τ k = plc r α c τ k ∧ (plc r α c τ k).2 = (plc r α c q k).2 := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨(D.look q3).1, rfl⟩
    | succ τ h1 ih =>
      intro h2
      have hz := ih (by omega)
      obtain ⟨γ, -, -, e1⟩ := callRay_event D τ k
      rw [hz.1, mix_self] at e1
      have := (callMeetsLast_below (W τ (by omega) (by omega)) Op (by omega) iy (low τ (by omega) (by omega))).1 k ik ky
      exact ⟨by rw [this, e1]; exact hz.1, by rw [e1]; exact hz.2⟩
  have Pq := top q (by omega) (by omega)
  obtain ⟨u₀, h1, h2⟩ := dark_over (s := q) (k := k) (y := (plc r α c q k).2) (F := Ξ - 2 * (palette w.1.col).card - 1) D.symm Op.frame hH.symm hN hJ ik
    ⟨fun τ h1 h2 => (W τ (by omega) h2).only.1, fun τ h1 h2 => (callMeetsLast_below (W τ (by omega) h2) Op h2 iy (low τ (by omega) h2)).2 b l (D.lead τ),
      fun τ h1 h2 i hi => ((W τ (by omega) h2).floor i (D.inner 0 hi)).1, fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; exact ⟨h4, by rw [h3]; exact h4⟩⟩
    ⟨by linarith [Pq.1, hH.1], by linarith [Pq.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact Op.opn u₀ h1 h2


/-- **From a ray, two epochs on**: the leader has left its rays, or its half is served. -/
theorem callMeetsLast_ray_phase {u v : ℕ} (R : CallMeetsServeRay r α c b' Ξ l' False M s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (W : ∀ t, s ≤ t → t ≤ v → CallMeetsLastWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ v → CallMeetsServeTail r α c Ξ t)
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
          · exact .inr (callMeetsLast_ray_bad Rτ Op (by omega) Wτ.toCallMeetsLeftBase Wτ.only B)
          · refine .inl ⟨callMeetsLast_ray_next Rτ D Wτ.toCallMeetsLeftBase Wτ.only (U τ k1 (by omega)) B False.elim, ?_⟩
            rcases k3.eq_or_lt with rfl | k3
            · exact absurd hB B
            · exact k3
        · exact .inr (callMeetsLast_way_next Rτ Op (by omega) Wτ.toCallMeetsLeftBase Wτ.only (U τ k1 (by omega)))
    exact (run v (by omega) le_rfl).resolve_left fun h => by omega
  · right
    push Not at H
    have ray : ∀ τ, s ≤ τ → τ ≤ u → CallMeetsServeRay r α c b' Ξ l' False M τ := by
      intro τ k1
      induction τ, k1 using Nat.le_induction with
      | base => exact fun _ => R
      | succ τ k1 ih => exact fun k2 => callMeetsLast_ray_next (ih (by omega)) D (W τ k1 (by omega)).toCallMeetsLeftBase (W τ k1 (by omega)).only (U τ k1 (by omega)) (H τ ⟨k1, by omega⟩) False.elim
    obtain ⟨u₁, E, v₁, E', h⟩ := hE
    have h : v₁ ≤ v := h
    have uu : u ≤ u₁ := E.1
    have uv₁ : u₁ ≤ v₁ := E'.1
    have F := callMeetsLast_ray_full (ray u su le_rfl) Op n8 (fun t k1 k2 => W t (by omega) (by omega)) (fun t k1 k2 => U t (by omega) (by omega)) (fun t k1 k2 => H t ⟨by omega, by omega⟩) (h.trans vT) E E'
    have : ∀ t, v₁ ≤ t → t ≤ v → CallMeetsServeFull r α c b' Ξ l' M t := by
      intro t h1
      induction t, h1 using Nat.le_induction with
      | base => exact fun _ => F
      | succ t h1 ih => exact fun h2 => callMeetsLast_full_next (ih (by omega)) Op (by omega) n8 (W t (by omega) (by omega)) (W (t + 1) (by omega) (by omega)) (U t (by omega) (by omega)) (U (t + 1) (by omega) (by omega)) (H t ⟨by omega, by omega⟩)
    exact this v h le_rfl

/-- **One round**, in an open start: both counts are at most `n`, and one of them has gone up. -/
theorem callMeetsLast_round {T' M' v : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE' : r.EpochsBetween (1 + darkEpochs J N) T' T)
    (W : ∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) (U : ∀ t, s ≤ t → t ≤ T' → CallMeetsServeTail r α c Ξ t) (Q : CallMeetsServeWay r α c b' Ξ l' M s) (Q' : CallMeetsServeWay r α c b Ξ l M' s)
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
      exact ⟨callMeetsLast_way_next q Op (by omega) Wt.toCallMeetsLeftBase Wt.only (U t h1 (by omega)), callMeetsLast_way_next q' Op.symm (by omega) Wt.toCallMeetsLeftBase Wt.only (U t h1 (by omega))⟩
  obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := callMeetsLast_sees Op n8 hH hN hJ W E₁ (epochs_earlier (by omega) hE')
  obtain ⟨x', ⟨y1, y2⟩, y3, y4⟩ := callMeetsLast_sees Op.symm n8 hH.symm hN hJ (fun t h1 h2 => W t (by omega) h2) E₂ (epochs_earlier (by omega) hE')
  have Wx := W x x1 (by omega)
  have Wy := W x' (by omega) (by omega)
  have R := (callMeetsLast_way_good (way x x1 (by omega)).1 D Wx.only x3 x4).weak
  have R' := (callMeetsLast_way_good (way x' (by omega) (by omega)).2 D.symm Wy.only y3 y4).weak
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨-, f, -, -, ⟨-, h⟩, -⟩ := R
    exact h.trans (callMeetsServe_rank_le f)
  · obtain ⟨-, f, -, -, ⟨-, h⟩, -⟩ := R'
    exact h.trans (callMeetsServe_rank_le f)
  rcases callMeetsLast_ray_phase R Op n8 (fun t h1 h2 => W t (by omega) (by omega)) (fun t h1 h2 => U t (by omega) (by omega)) (by omega) (by omega) E₃ with F | F
  · exact .inl ⟨F, (way v (by omega) le_rfl).2⟩
  rcases callMeetsLast_ray_phase R' Op.symm n8 (fun t h1 h2 => W t (by omega) (by omega)) (fun t h1 h2 => U t (by omega) (by omega)) (by omega) (by omega) E₃ with F' | F'
  · exact .inr ⟨(way v (by omega) le_rfl).1, F'⟩
  exact absurd (F.over F' D (W v (by omega) (by omega)).toCallMeetsLeftBase (U v (by omega) vT) ((W v (by omega) (by omega)).hues.any g)) (Op.opn v (by omega))

/-- **The count**: in every round a leader leaves its ray for good, and each does so at most `n` times. -/
theorem callMeetsLast_count {T' : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE' : r.EpochsBetween (1 + darkEpochs J N) T' T) :
    ∀ (K : ℕ) {s M M' : ℕ}, (∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) → (∀ t, s ≤ t → t ≤ T' → CallMeetsServeTail r α c Ξ t) → CallMeetsServeWay r α c b' Ξ l' M s → CallMeetsServeWay r α c b Ξ l M' s →
      2 * w.1.n + 1 ≤ M + M' + K → r.EpochsBetween ((K + 1) * callMeetsServeRound N) s T' → False := by
  intro K
  induction K with
  | zero =>
    intro s M M' W U Q Q' le hE
    obtain ⟨⟨h1, h2⟩, -⟩ := callMeetsLast_round Op n8 hH hN hJ hE' W U Q Q' (by simpa using hE) le_rfl
    omega
  | succ K ih =>
    intro s M M' W U Q Q' le hE
    obtain ⟨v, E, hE⟩ := epochs_add (callMeetsServeRound N) (epochs_fewer hE (by rw [Nat.succ_mul (K + 1), Nat.add_comm]) : r.EpochsBetween (callMeetsServeRound N + (K + 1) * callMeetsServeRound N) s T')
    have sv := epochs_le E
    obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := callMeetsLast_round Op n8 hH hN hJ hE' W U Q Q' E (epochs_le hE)
    · exact ih (fun t k1 k2 => W t (by omega) k2) (fun t k1 k2 => U t (by omega) k2) h1 h2 (by omega) hE
    · exact ih (fun t k1 k2 => W t (by omega) k2) (fun t k1 k2 => U t (by omega) k2) h1 h2 (by omega) hE

/-- The epochs of the whole stretch: those of task 8107 and one more. -/
def callMeetsLastEpochs (n J N : ℕ) : ℕ := (2 * n + 1 + 1) * callMeetsServeRound N + (2 + darkEpochs J N)

/-- **While only the level `Ξ` is read the start does not stay open**, whether a follower rests at `Ξ` or not, and however many followers are under way.  Of the leaders only `CallMeetsServeTop` for `l` at `s` is assumed, and what `CallMeetsLastWin` says. -/
theorem callMeetsLast_ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : CallMeetsServeTop r α c Ξ l s) (W : ∀ t, s ≤ t → t ≤ T → CallMeetsLastWin r α c Ξ g t) (hE : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) s T) : False := by
  obtain ⟨T', E, E'⟩ := epochs_add _ hE
  exact callMeetsLast_count Op n8 hH hN hJ (epochs_fewer E' (by omega)) (2 * w.1.n + 1) (M := 0) (M' := 0) W (fun t h1 h2 => callMeetsLast_tail Op hH hN hJ W P h1 (epochs_earlier h2 E')) (.inl rfl) (.inl rfl) (by omega) E

/-! ## 5. The leader `l` does not come down inside its base column -/

/-- **`p` is high**: it is, with its target, at `Ξ - 1/3` or higher; or it is, with its target, outside its base column. -/
def CallMeetsLastHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (Ξ - 1 / 3 ≤ (plc r α c t p).2 ∧ Ξ - 1 / 3 ≤ (tgt r α c t p).2) ∨ (0 < offs β (plc r α c t p).1 ∧ 0 < offs β (tgt r α c t p).1)

/-- One event, from what a good look and a bad look give. -/
theorem callMeetsLast_high_step (L : CallMeetsLastHigh r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (home : ¬ ∃ H, HomeX (plc r α c t) H)
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → CallMeetsServeRay r α c b' Ξ l' True 0 (t + 1))
    (bad : CallMeetsServeBad r α c l' t → CallMeetsServeGone r α c b' Ξ l' (t + 1) ∨ (tgt r α c (t + 1) l').2 = (plc r α c t l').2) : CallMeetsLastHigh r α c b' Ξ l' (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have eh : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    unfold CallMeetsLastHigh
    rw [eo, eh, e2]
    refine L.imp (fun h => ⟨SevenLastBadInside.mix_ge g0 g1 h.1 h.2, h.2⟩) fun h => ⟨?_, h.2⟩
    have := SevenLastBadInside.mix_lt (q := 0) g0 g1 (neg_lt_zero.2 h.1) (neg_lt_zero.2 h.2)
    linarith
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨-, k, s, s', ⟨mk, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, -⟩ := good hl hS
    have pk := callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)
    exact .inl ⟨by rw [e1]; exact pk.2.2.trans (callMeetsLeft_ray s0 s1 pk.2.1.le).1, by rw [e2]; exact pk.2.2.trans (callMeetsLeft_ray s0' s1' pk.2.1.le).1⟩
  rcases L with L | L
  · rcases bad ⟨hl, hS⟩ with (G | G) | k
    · exact .inr G
    · rw [ep] at G; exact absurd G.1 (not_lt.2 L.1)
    · exact .inl ⟨by rw [ep]; exact L.1, by rw [k]; exact L.1⟩
  · exact .inr ⟨by rw [ep]; exact L.1, (lt_min (by norm_num) L.1).trans_le (D.bad_mono hl ⟨home, hS⟩).1⟩

/-- While only the level `Ξ` is read. -/
theorem callMeetsLast_high_next (L : CallMeetsLastHigh r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (V : CallMeetsLastOnly r α c Ξ t) : CallMeetsLastHigh r α c b' Ξ l' (t + 1) :=
  callMeetsLast_high_step L Op.duo V.1 (fun hl hS => (callMeetsLast_good V Op.duo hl hS).1) fun hB => (callMeetsLast_bad Op ht K V hB).imp id fun h => h.1.1

/-- While another follower than `g` rests at `Ξ`. -/
theorem callMeetsLast_high_ex (L : CallMeetsLastHigh r α c b' Ξ l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) : CallMeetsLastHigh r α c b' Ξ l' (t + 1) :=
  callMeetsLast_high_step L Op.duo (K.no_home Op.duo ex) (fun hl hS => (callMeetsServe_good K Op.duo ex hl hS).1) fun hB => (callMeetsServe_bad Op ht K ex hB).imp id fun h => h.1.1

/-- **At the coincidence `l` is high.** -/
theorem callMeetsLast_high_meets (M : CallHitLeftMeets r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (lev : (tgt r α c t l).2 = (plc r α c t l).2) : CallMeetsLastHigh r α c b Ξ l t := by
  obtain ⟨k, s, p, ⟨⟨mk, -⟩, -⟩, ⟨⟨s0, s1⟩, hp⟩, e1, -⟩ := M.rays
  have pk := callMeetsLeft_point (Ξ := Ξ) D.symm mk hp
  have h : Ξ - 1 / 3 ≤ (plc r α c t l).2 := by rw [e1]; exact pk.2.2.trans (callMeetsLeft_ray s0.le s1 pk.2.1.le).1
  exact .inl ⟨h, by rw [lev]; exact h⟩

/-! ## 6. The first time at which another pattern is read -/

/-- **A follower is called lower than its row.** -/
def CallMeetsLastSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop := ∃ y, Inner w.1.n (plc r α c 0 y).1 ∧ (tgt r α c t y).2 < rowOf w.1.col Ξ y

/-- **The final phase is read**, a condition on the places at `t`: no leader is outside its base column, and the view of some robot `i`, the other followers being shown with their colours, fits a pattern of the final phase, for a level `X + V` from `Ξ - 1/3` to `Ξ + 1/4`.  The colours of `i` and of the leaders are free, and it is not said that `i` looks at `t`. -/
def CallMeetsLastFinal (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  (∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) ∧ ∃ (i : Fin w.1.n) (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), ((∀ j, cc j ∈ palette w.1.col) ∧ ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) ∧
    (Ξ - 1 / 3 ≤ X + V ∧ X + V ≤ Ξ + 1 / 4) ∧ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X

/-- **A service of a lower level is read**, a condition on the places and targets at `t`: the level is at most `1/3` lower than `Ξ`, and a follower is called lower than its row, or three followers are exactly at this level.  As in `CallMeetsLastFinal` the colours of `i` and of the leaders are free, and no look at `t` is asked. -/
def CallMeetsLastLower (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  (∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) ∧ ∃ (i : Fin w.1.n) (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), ((∀ j, cc j ∈ palette w.1.col) ∧ ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) ∧
    (Ξ - 1 / 3 ≤ X + V ∧ X + V < Ξ) ∧ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∧
    (CallMeetsLastSunk r α c Ξ t ∨ ∃ f₁ f₂ f₃, (Inner w.1.n (plc r α c 0 f₁).1 ∧ Inner w.1.n (plc r α c 0 f₂).1 ∧ Inner w.1.n (plc r α c 0 f₃).1) ∧ (f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃) ∧
      (plc r α c t f₁).2 = X + V ∧ (plc r α c t f₂).2 = X + V ∧ (plc r α c t f₃).2 = X + V)

/-- **A home line is read**, a condition on the places and targets at `t`: all followers are at one height, at least `3/2` under `Ξ`, both leaders are on the home lines to it, and `l` is, with its target, outside its base column. -/
def CallMeetsLastHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ H, HomeX (plc r α c t) H ∧ H ≤ Ξ - 3 / 2) ∧ 0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1

/-- **Another pattern is read**, one of the three. -/
def CallMeetsLastTurn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop := CallMeetsLastFinal r α c Ξ t ∨ CallMeetsLastLower r α c Ξ t ∨ CallMeetsLastHome r α c b Ξ l t

/-- **A service of a level under `Ξ`**, no follower being called lower than its row: three followers are exactly at this level. -/
theorem callMeetsLast_three (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (falls : ∀ i, Inner w.1.n (plc r α c 0 i).1 → (tgt r α c t i).2 ≤ (plc r α c t i).2) {i : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {X V : ℝ}
    (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) (lt : X + V < Ξ) (no : ¬ CallMeetsLastSunk r α c Ξ t) :
    ∃ f₁ f₂ f₃, (Inner w.1.n (plc r α c 0 f₁).1 ∧ Inner w.1.n (plc r α c 0 f₂).1 ∧ Inner w.1.n (plc r α c 0 f₃).1) ∧ (f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃) ∧ (plc r α c t f₁).2 = X + V ∧ (plc r α c t f₂).2 = X + V ∧ (plc r α c t f₃).2 = X + V := by
  have sg : ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ i → (plc r α c t f).2 ≠ X + V → ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β (X + V) f := fun f hf fi ne => by
    have i0 := D.inner 0 (inner_of tm hf)
    have ge : rowOf w.1.col Ξ f ≤ (plc r α c t f).2 := (not_lt.1 fun h => no ⟨f, i0, h⟩).trans (falls f i0)
    have r1 : rowOf w.1.col Ξ f = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := rfl
    rcases hI.2.1 _ (Shown.mem f) hf with (h | h) | ⟨β, hb, o, -, q, hq, wq, e1⟩
    · have h : (plc r α c t f).2 - V = X := h
      exact absurd (by linarith) ne
    · have h : (plc r α c t f).2 - V = X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2) := h
      rw [cf f fi hf] at h
      linarith
    · obtain ⟨p, rfl⟩ := Shown.ex hq
      refine ⟨β, p, ⟨hb, wq⟩, o, ?_⟩
      rw [cf f fi hf] at e1
      exact sigOf_eq (Prod.ext_iff.1 e1).1 (Prod.ext_iff.1 e1).2
  let A : Finset (Fin w.1.n) := Finset.univ.filter fun f => Foll w.1.n (plc r α c t f).1 ∧ (plc r α c t f).2 = X + V
  have one : ∀ β, Base w.1.n β → ((halfOf (plc r α c t) β) \ (insert i A)).card ≤ 1 := fun β hβ => by
    refine Finset.card_le_one.2 fun f hf f' hf' => ?_
    simp only [halfOf, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or, not_and] at hf hf'
    obtain ⟨⟨h1, o1⟩, h2, h3⟩ := hf
    obtain ⟨⟨h1', o1'⟩, h2', h3'⟩ := hf'
    obtain ⟨γ, p, hp, o, k⟩ := sg f h1 h2 (h3 h1)
    obtain ⟨γ', p', hp', o', k'⟩ := sg f' h1' h2' (h3' h1')
    obtain rfl := own_unique hβ hp.1 (tm.onCol h1) o1 o
    obtain rfl := own_unique hβ hp'.1 (tm.onCol h1') o1' o'
    obtain rfl := tm.lead_one hp hp'
    exact tm.foll_inj h1 h1' (one_signal (x := plc r α c t) hβ (tm.onCol h1) (tm.onCol h1') o1 o1' h1 h1' (rk_pos (mem_palette _ _)) (rk_le _ _) (rk_pos (mem_palette _ _)) (rk_le _ _) (k.symm.trans k')).2
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  have h3' := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have a1 := one b (D.lead t).1
  have a2 := one b' (D.lead' t).1
  have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun f hf hf' => by
    simp only [halfOf, Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.1) hf.2 hf'.2)
  have a3 := Finset.card_union_of_disjoint dis
  have a4 := Finset.le_card_sdiff (insert i A) (halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b')
  have a5 := Finset.card_insert_le i A
  rw [Finset.union_sdiff_distrib] at a4
  have a6 := a4.trans (Finset.card_union_le _ _)
  obtain ⟨f₁, f₂, f₃, m1, m2, m3, n1, n2, n3⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < A.card)
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2 m3
  exact ⟨f₁, f₂, f₃, ⟨D.inner 0 (inner_of tm m1.1), D.inner 0 (inner_of tm m2.1), D.inner 0 (inner_of tm m3.1)⟩, ⟨n1, n2, n3⟩, m1.2, m2.2, m3.2⟩

/-- **What is read if not only the level `Ξ`**, while `l` is high and `g` and another follower `g'` are on their rows or lower: one of the three.  A service of a level that is the height of a follower on its row does not occur: both leaders would be inside and at least `3/2` under `Ξ`. -/
theorem callMeetsLast_turn (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (K : CallMeetsLeftBase r α c Ξ g t) (ig : Inner w.1.n (plc r α c 0 g').1 ∧ g' ≠ g) (low : CallMeetsLeftDone r α c Ξ g' t) (L : CallMeetsLastHigh r α c b Ξ l t)
    (no : ¬ CallMeetsLastOnly r α c Ξ t) : CallMeetsLastTurn r α c b Ξ l t := by
  by_cases home : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, hH⟩ := home
    have h1 : (plc r α c t g).2 = H := hH.1 g (D.inner t K.inn)
    have h2 : H ≤ Ξ - 3 / 2 := by rw [← h1]; exact K.low.1.trans (SevenLastManyEightRest.row_low _ _)
    obtain ⟨⟨-, h3⟩, h4⟩ := hH.2.1 b l (D.lead t)
    exact .inr (.inr ⟨⟨H, hH, h2⟩, L.resolve_left fun h => by linarith [h.1]⟩)
  by_cases ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0
  swap
  · exact (no ⟨home, fun h => absurd h ins⟩).elim
  have tm := team_le D ins
  have hl : Ξ - 1 / 3 ≤ (plc r α c t l).2 := (L.resolve_right fun h => absurd h.1 (not_lt.2 (ins b l (D.lead t)))).1
  have done : ∀ i, ∃ j, (Inner w.1.n (plc r α c 0 j).1 ∧ j ≠ i) ∧ CallMeetsLeftDone r α c Ξ j t := fun i => by
    by_cases h : g = i
    · exact ⟨g', ⟨ig.1, h ▸ ig.2⟩, low⟩
    · exact ⟨g, ⟨K.inn, h⟩, K.low⟩
  by_contra none
  refine no ⟨home, fun _ i cc V X hc cf => ?_⟩
  obtain ⟨j, ⟨ij, ji⟩, dj⟩ := done i
  have fj := (D.inner t ij).foll
  refine ⟨fun hF => none (.inl ⟨ins, i, cc, V, X, ⟨hc, cf⟩, ⟨hl.trans (callMeetsLast_lead_le tm D.even (D.lead t) hc (.inr hF)), ?_⟩, hF⟩), fun hI => by_contra fun ne => none (.inr (.inl ?_))⟩
  · have h1 : |(plc r α c t j).2 - V - (X - ((rk (palette w.1.col) (cc j) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem j) fj).1
    have h2 : (plc r α c t j).2 ≤ Ξ - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := dj.1
    rw [cf j ji fj] at h1
    linarith [(abs_le.1 h1).1]
  · have lt := lt_of_le_of_ne (callMeetsAlone_level fj dj.1 (cf j ji fj) hI).1 ne
    exact ⟨ins, i, cc, V, X, ⟨hc, cf⟩, ⟨hl.trans (callMeetsLast_lead_le tm D.even (D.lead t) hc (.inl hI)), lt⟩, hI, or_iff_not_imp_left.2 fun no => callMeetsLast_three D n8 tm K.falls cf hI lt no⟩

/-- **What is kept up to the first time**, a condition on the places and targets at `t`. -/
structure CallMeetsLastKeep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g g' : Fin w.1.n) (t : ℕ) : Prop extends CallMeetsLeftBase r α c Ξ g t where
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2
  top : CallMeetsServeTop r α c Ξ l t
  high : CallMeetsLastHigh r α c b Ξ l t
  other : (Inner w.1.n (plc r α c 0 g').1 ∧ g' ≠ g) ∧ CallMeetsLeftDone r α c Ξ g' t

theorem CallMeetsLastKeep.win (Q : CallMeetsLastKeep r α c b Ξ l g g' t) (V : CallMeetsLastOnly r α c Ξ t) (hu : CallMeetsLastHues r α c) : CallMeetsLastWin r α c Ξ g t := ⟨Q.toCallMeetsLeftBase, V, hu, Q.floor⟩

/-- One event. -/
theorem CallMeetsLastKeep.next (Q : CallMeetsLastKeep r α c b Ξ l g g' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (V : CallMeetsLastOnly r α c Ξ t) (hu : CallMeetsLastHues r α c) : CallMeetsLastKeep r α c b Ξ l g g' (t + 1) := by
  have W := Q.win V hu
  obtain ⟨K, F⟩ := callMeetsLast_base_next W Op ht n8
  exact ⟨K, F, callMeetsLast_top_next Q.top Op.duo.symm V, callMeetsLast_high_next Q.high Op.symm ht Q.toCallMeetsLeftBase V, Q.other.1, Q.other.2.next Op.duo ((callMeetsLast_foll W Op ht n8 Q.other.1.1).imp id fun h => h.1.2.2)⟩

/-- **The first time**, in an open start: if `callMeetsLastEpochs` epochs lie between `s` and `T`, another pattern is read at a time up to `T`, for the first time.  (The bound in epochs is that of the least such `T`.) -/
theorem callMeetsLast_first (Q : CallMeetsLastKeep r α c b Ξ l g g' s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : CallMeetsLastHues r α c) (hE : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ (∀ τ, s ≤ τ → τ < t → CallMeetsLastOnly r α c Ξ τ) ∧ (∀ τ, s ≤ τ → τ ≤ t → CallMeetsLastKeep r α c b Ξ l g g' τ) ∧ ¬ CallMeetsLastOnly r α c Ξ t ∧ CallMeetsLastTurn r α c b Ξ l t := by
  have keep : ∀ t, t ≤ T → (∀ τ, s ≤ τ → τ < t → CallMeetsLastOnly r α c Ξ τ) → ∀ τ, s ≤ τ → τ ≤ t → CallMeetsLastKeep r α c b Ξ l g g' τ := by
    intro t ht V τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => Q
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) n8 (V τ h1 (by omega)) hu
  have ex : ∃ t, (s ≤ t ∧ t ≤ T) ∧ ¬ CallMeetsLastOnly r α c Ξ t := by
    by_contra no
    push Not at no
    exact callMeetsLast_ends Op n8 hH hN hJ Q.top (fun t h1 h2 => (keep T le_rfl (fun τ h1 h2 => no τ ⟨h1, h2.le⟩) t h1 h2).win (no t ⟨h1, h2⟩) hu) hE
  obtain ⟨⟨h1, h2⟩, h3⟩ := Nat.find_spec ex
  have first : ∀ τ, s ≤ τ → τ < Nat.find ex → CallMeetsLastOnly r α c Ξ τ := fun τ h4 h5 => by_contra fun h => Nat.find_min ex h5 ⟨⟨h4, by omega⟩, h⟩
  have K := keep _ h2 first
  have Kt := K _ h1 le_rfl
  exact ⟨_, ⟨h1, h2⟩, first, K, h3, callMeetsLast_turn Op.duo n8 Kt.toCallMeetsLeftBase Kt.other.1 Kt.other.2 Kt.high h3⟩

/-! ## 7. Without the exception: the final phase, or a follower called lower than its row -/

/-- **Who is on its row stays there**, or some follower has been called lower than its row, and then that stays so. -/
theorem callMeetsLast_on (W : CallMeetsLastWin r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) {R : Fin w.1.n → Prop} (h : CallMeetsLastSunk r α c Ξ t ∨ ∀ f, Inner w.1.n (plc r α c 0 f).1 → R f → (plc r α c t f).2 = rowOf w.1.col Ξ f) :
    CallMeetsLastSunk r α c Ξ (t + 1) ∨ ∀ f, Inner w.1.n (plc r α c 0 f).1 → R f → (plc r α c (t + 1) f).2 = rowOf w.1.col Ξ f := by
  have D := Op.duo
  by_cases sk : CallMeetsLastSunk r α c Ξ t
  · obtain ⟨y, iy, lt⟩ := sk
    refine .inl ⟨y, iy, ?_⟩
    rcases D.one t y with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
    · rw [e2]; exact lt
    · rcases callMeetsLast_foll W Op ht n8 iy with k | ⟨⟨-, -, k⟩, -⟩
      · rw [k]; exact lt
      · rw [← e0] at k; exact k.trans_lt lt
  · have U : CallMeetsServeTail r α c Ξ t := fun i hi => not_lt.1 fun h => sk ⟨i, hi, h⟩
    exact .inr fun f hf hR => U.on D W.toCallMeetsLeftBase hf (h.resolve_left sk f hf hR)

/-- **No home line** if all followers but two are exactly on their rows and no follower is called lower than its row. -/
theorem callMeetsLast_no_home (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (K : CallMeetsLeftBase r α c Ξ g t) (on : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y → (plc r α c t f).2 = rowOf w.1.col Ξ f)
    (no : ¬ CallMeetsLastSunk r α c Ξ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  have ge : ∀ f, Inner w.1.n (plc r α c 0 f).1 → rowOf w.1.col Ξ f ≤ H := fun f hf => by
    rw [← h1 f (D.inner t hf)]
    exact (not_lt.1 fun h => no ⟨f, hf, h⟩).trans (K.falls f hf)
  have eq : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y → rowOf w.1.col Ξ f = H := fun f hf n => by rw [← on f hf n]; exact h1 f (D.inner t hf)
  have R : ∀ f, rowOf w.1.col Ξ f = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := fun _ => rfl
  obtain ⟨h, h', ⟨kh, kh'⟩, hh⟩ := C.kin
  obtain ⟨f, f', ⟨hf, hf'⟩, ff⟩ := C.hues
  have apart : ∀ {u v}, Kin r α c a u → Foe r α c a v → u ≠ v := fun hu hv e' => hv.2 (e' ▸ hu.2)
  have lt : (rk (palette w.1.col) (w.1.col f) : ℝ) < rk (palette w.1.col) a := by exact_mod_cast C.last f hf
  have kin : ∀ {u}, Kin r α c a u → u = z ∨ u = y := fun {u} hu => by
    by_contra n
    push Not at n
    have e1 := eq u hu.1 n
    have e2 := ge f hf.1
    rw [R] at e1 e2
    rw [hu.2] at e1
    linarith
  have foe : ∀ {v}, Foe r α c a v → v ≠ z ∧ v ≠ y := fun {v} hv => by
    have n1 := apart kh hv
    have n2 := apart kh' hv
    rcases kin kh with k | k <;> rcases kin kh' with k' | k'
    · exact absurd (k.trans k'.symm) hh
    · exact ⟨fun h => n1 (k.trans h.symm), fun h => n2 (k'.trans h.symm)⟩
    · exact ⟨fun h => n2 (k'.trans h.symm), fun h => n1 (k.trans h.symm)⟩
    · exact absurd (k.trans k'.symm) hh
  have e1 := (eq f hf.1 (foe hf)).trans (eq f' hf'.1 (foe hf')).symm
  rw [R, R] at e1
  exact ff (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by exact_mod_cast (by linarith : (rk (palette w.1.col) (w.1.col f) : ℝ) = rk (palette w.1.col) (w.1.col f'))))

/-- **All followers but two exactly on their rows, none called lower**: only the final phase is left. -/
theorem callMeetsLast_final (B : CallMeetsLastTurn r α c b Ξ l t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (K : CallMeetsLeftBase r α c Ξ g t)
    (on : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y → (plc r α c t f).2 = rowOf w.1.col Ξ f) (no : ¬ CallMeetsLastSunk r α c Ξ t) : CallMeetsLastFinal r α c Ξ t := by
  rcases B with B | ⟨-, i, cc, V, X, -, ⟨h1, -⟩, -, B⟩ | ⟨⟨H, hH, -⟩, -⟩
  · exact B
  · obtain ⟨f₁, f₂, f₃, ⟨i1, i2, i3⟩, ⟨n1, n2, n3⟩, e1, e2, e3⟩ := B.resolve_left no
    have key : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = X + V → f = z ∨ f = y := fun {f} hf e' => by
      by_contra n
      push Not at n
      have h2 := on f hf n
      linarith [SevenLastManyEightRest.row_low (w := w) Ξ f]
    rcases key i1 e1 with k1 | k1 <;> rcases key i2 e2 with k2 | k2 <;> rcases key i3 e3 with k3 | k3 <;>
      first
        | exact absurd (k1.trans k2.symm) n1
        | exact absurd (k1.trans k3.symm) n2
        | exact absurd (k2.trans k3.symm) n3
  · exact absurd ⟨H, hH⟩ (callMeetsLast_no_home D C K on no)

/-! ## 8. From `CallMeetsAloneNone` -/

/-- Four followers do not make up the team. -/
theorem callMeetsLast_fifth (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (x₁ x₂ x₃ x₄ : Fin w.1.n) : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ x₁ ∧ f ≠ x₂ ∧ f ≠ x₃ ∧ f ≠ x₄ := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  have h3' := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun f hf hf' => by
    simp only [halfOf, Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.1) hf.2 hf'.2)
  have a3 := Finset.card_union_of_disjoint dis
  have a5 : ({x₁, x₂, x₃, x₄} : Finset (Fin w.1.n)).card ≤ 4 := Finset.card_le_four
  obtain ⟨f, hf, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : ({x₁, x₂, x₃, x₄} : Finset (Fin w.1.n)).card < (halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b').card)
  simp only [halfOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨f, D.inner 0 (inner_of tm (hf.elim And.left And.left)), hn⟩

/-- At the last call no leader is outside its base column. -/
theorem callMeetsLast_team (L : CallMeetsAloneLast r α c Ξ g z t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by
  rcases L.lead β p hp with h | ⟨k, q, s, ⟨mk, hq, -⟩, ⟨s0, -⟩, h, -⟩
  · rw [h]; exact (SevenOver.offs_self _).le
  · have := sig_point (Ξ := Ξ) D.n5 D.even hp.1 (parted_on_col D mk.1) mk.2 mk.1.foll hq.1 hq.2
    rw [h, parted_offs_ray (SevenRowGroups.ne_zero D.n5 D.even hp.1)]
    exact mul_nonpos_of_nonneg_of_nonpos s0 this.1.le

/-- **At the last call only the level `Ξ` is read**, also by `g`: `z` is still at `Ξ`, and two other followers are on their rows. -/
theorem callMeetsLast_start (L : CallMeetsAloneLast r α c Ξ g z t) (D : Duo r α c e b b' l l') (K : CallMeetsLeftBase r α c Ξ g t) (ig : Inner w.1.n (plc r α c 0 g').1 ∧ g' ≠ g) (low : CallMeetsLeftDone r α c Ξ g' t) : CallMeetsLastOnly r α c Ξ t := by
  have fz := D.inner t L.inn.1
  refine ⟨fun ⟨H, h1, _⟩ => ?_, fun _ i cc V X hc cf => ?_⟩
  · have h2 := h1 z fz
    have h3 := h1 g (D.inner t K.inn)
    rw [L.top.1] at h2
    linarith [K.low.1, SevenLastManyEightRest.row_low (w := w) Ξ g]
  · obtain ⟨j, ij, ji, dj⟩ : ∃ j, Inner w.1.n (plc r α c 0 j).1 ∧ j ≠ i ∧ CallMeetsLeftDone r α c Ξ j t := by
      by_cases h : g = i
      · exact ⟨g', ig.1, h ▸ ig.2, low⟩
      · exact ⟨g, K.inn, h, K.low⟩
    have fj := (D.inner t ij).foll
    exact ⟨callMeets_final fz.foll L.top.1 fj dj.1 hc (cf j ji fj), fun hI => (callMeets_fit fz.foll L.top.1 fj dj.1 hc (cf j ji fj) (.inl hI)).2.1⟩

/-- **What follows**, up to `T`: at a first later time `t'` another pattern than the level `Ξ` is read, `CallMeetsLastTurn`; with `d` it is the final phase, or a follower is called lower than its row. -/
def CallMeetsLastNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (d : Prop) (t T : ℕ) : Prop :=
  ∃ t', (t < t' ∧ t' ≤ T) ∧ (∀ τ, t ≤ τ → τ < t' → CallMeetsLastOnly r α c Ξ τ) ∧ CallMeetsLastTurn r α c b Ξ l t' ∧ (d → CallMeetsLastFinal r α c Ξ t' ∨ CallMeetsLastSunk r α c Ξ t')

/-- From the last call, all followers but `z`, `y` and `y'` being exactly on their rows; with `d` there is no `y'`. -/
theorem callMeetsLast_next {d : Prop} (Z : CallMeetsAloneNone r α c Ξ l g s) (L : CallMeetsAloneLast r α c Ξ g z s) (K : CallMeetsLeftBase r α c Ξ g s) (Lh : CallMeetsLastHigh r α c b Ξ l s)
    (on : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → f ≠ y' → (plc r α c s f).2 = rowOf w.1.col Ξ f) (hd : d → y' = y) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) s T) : CallMeetsLastNext r α c b Ξ l d s T := by
  have D := Op.duo
  have hu := callMeetsLast_hues C
  obtain ⟨g', i', n1, n2, n3, n4⟩ := callMeetsLast_fifth D n8 (callMeetsLast_team L D) z y y' g
  have o' := on g' i' n1 n2 n3
  have low : CallMeetsLeftDone r α c Ξ g' s := ⟨o'.le, by rw [← o']; exact K.falls g' i'⟩
  have V := callMeetsLast_start L D K ⟨i', n4⟩ low
  obtain ⟨t, ⟨h1, h2⟩, first, keep, no, B⟩ := callMeetsLast_first ⟨K, Z.1.2.2, Z.1.2.1, Lh, ⟨i', n4⟩, low⟩ Op n8 hH hN hJ hu hE
  refine ⟨t, ⟨lt_of_le_of_ne h1 fun h => no (h ▸ V), h2⟩, first, B, fun hd' => ?_⟩
  have run : ∀ τ, s ≤ τ → τ ≤ t → CallMeetsLastSunk r α c Ξ τ ∨ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y → (plc r α c τ f).2 = rowOf w.1.col Ξ f := by
    intro τ h3
    induction τ, h3 using Nat.le_induction with
    | base => exact fun _ => .inr fun f hf n => on f hf n.1 n.2 (by rw [hd hd']; exact n.2)
    | succ τ h3 ih => exact fun h4 => callMeetsLast_on ((keep τ h3 (by omega)).win (first τ h3 h4) hu) Op (by omega) n8 (ih (by omega))
  by_cases sk : CallMeetsLastSunk r α c Ξ t
  · exact .inr sk
  · exact .inl (callMeetsLast_final B D C (keep t h1 le_rfl).toCallMeetsLeftBase ((run t h1 le_rfl).resolve_left sk) sk)

/-- **Item (1)**: from `CallMeetsLeftCore`, while another follower rests at `Ξ` and `l` is high, the start is over in time, or `CallMeetsAloneNone` holds at one time, and from it up to a first later time only the level `Ξ` is read; then the final phase is read, or some other pattern
while a follower is called lower than its row. -/
theorem callMeetsLast_core {T₁ : ℕ} (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsLastNext r α c b Ξ l True t T := by
  have le := epochs_le hE'
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I'⟩, Z | ⟨ex, -, -, d, X, V⟩⟩ := callMeetsAlone_last (I := fun t => CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex _ => ⟨I.1.next Op₁ h2.le n8 C ex, callMeetsLast_high_ex I.2 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex⟩) ⟨K, L⟩ ex P F hE
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, hy⟩ := Lz.two Z.1 I Op.duo
    exact ⟨t, h, I, Z, callMeetsLast_next (y := y) (y' := y) Z Lz I.toCallMeetsLeftBase I' (fun f hf n1 n2 _ => hy f hf n1 n2) (fun _ => rfl) Op n8 hH hN hJ C (epochs_earlier h.2 hE')⟩
  · exact absurd V (I.no_views Op.duo C ex)

/-- **Item (2)**: the same from `CallMeetsDropCore`, with all three patterns; or `CallMeetsServeReads` with `CallMeetsDropFits`. -/
theorem callMeetsLast_dropCore {T₁ : ℕ} (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsLastNext r α c b Ξ l False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := by
  have le := epochs_le hE'
  have D := Op.duo
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I'⟩, k⟩ := callMeetsAlone_last (I := fun t => CallMeetsDropCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex stay => ⟨I.1.next Op₁ h2.le n8 stay ex, callMeetsLast_high_ex I.2 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex⟩) ⟨K, L⟩ ex P F hE
  refine ⟨t, h, I, k.imp (fun Z => ⟨Z, ?_⟩) ?_⟩
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, y', hy⟩ := Lz.three Z.1 I D
    exact callMeetsLast_next Z Lz I.toCallMeetsLeftBase I' hy False.elim Op n8 hH hN hJ C (epochs_earlier h.2 hE')
  rintro ⟨⟨z, ⟨iz, zg⟩, hz⟩, R⟩
  obtain ⟨-, -, d, X, V⟩ := id R
  refine ⟨R, I.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_⟩
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-! ## 9. The smaller residual -/

/-- **The states that are left**: `CallMeetsAloneState` of task 8123, with `CallMeetsLastNext` after `CallMeetsAloneNone`. -/
def CallMeetsLastState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (u t T : ℕ) : Prop :=
  (CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsLastNext r α c b Ξ l True t T) ∨
    CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsLastNext r α c b Ξ l False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t)

/-- **Containment.** -/
theorem CallMeetsLastState.old {u : ℕ} (h : CallMeetsLastState r α c b b' Ξ a l l' g u t T) : CallMeetsAloneState r α c b b' Ξ a l l' g u t :=
  h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.imp And.left id⟩

/-- **What follows the coincidence**, up to `T`: `CallMeetsAloneAfter` of task 8123, with `CallMeetsLastState` in place of `CallMeetsAloneState`. -/
def CallMeetsLastAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u, v < u ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧
    (∃ t, (u ≤ t ∧ t ≤ T) ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)) ∧ ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsLastState r α c b b' Ξ a l l' g u t T

/-- **Containment**: it implies the condition of task 8123. -/
theorem CallMeetsLastAfter.old (h : CallMeetsLastAfter r α c b b' Ξ a l l' g v T) : CallMeetsAloneAfter r α c b b' Ξ a l l' g v T := by
  obtain ⟨u, h1, h2, h3, t, h4, h5⟩ := h
  exact ⟨u, h1, h2, h3, t, h4, h5.old⟩

/-- **The exact hit, any place and target of `l'`**: the start is over in time, or `CallMeetsLastAfter`. -/
theorem callMeetsLast_exact {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀)
    (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) T₁ T) : CallMeetsLastAfter r α c b b' Ξ a l l' g v T := by
  have D := Op.duo
  have le₁ := epochs_le hE₁
  have le := (epochs_le hE').trans le₁
  have Op₀ : Opn r α c e b b' l l' T₀ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, neg, near⟩ := callMeetsLeft_meets Op₀ n8 hH hN hJ C V dn A hE
  have E' := epochs_earlier (epochs_le E) hE'
  have Lh := callMeetsLast_high_meets M D lev.1
  have top : CallMeetsServeTop r α c Ξ l u := ⟨Mo.high.2.le, by rw [lev.1]; exact Mo.high.2.le⟩
  have ex : CallMeetsLeftEx r α c Ξ g u := by
    obtain ⟨z, ⟨mz, zg⟩, hz⟩ := Mo.ex
    exact ⟨z, ⟨mz.1, zg⟩, hz⟩
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · have tm := team_le D fun β p hp => by
      rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
      · rw [k, k']; exact neg.le
      · rw [k, k']; exact drop.1.1.le
    have K := callMeetsDrop_start D n8 fall M tm lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsDrop_state Op₀ n8 hH hN hJ C M.first.1 Mo near K E
    obtain ⟨t', h4, h5⟩ := callMeetsLast_dropCore K ex Op n8 hH hN hJ C top Lh Mo.floor E' hE₁
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inr ⟨drop, h3⟩⟩, t', ⟨h4.1, h4.2.trans le₁⟩, .inr ⟨drop, h5⟩⟩
  · have inside : ∀ β p, Leads (plc r α c u) β p → offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact neg.le
      · obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
        · rw [h]; exact (SevenOver.offs_self _).le
        · have sp := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
          rw [e1, parted_offs_ray D.b0']
          nlinarith [sp.1]
    have K := callMeetsLeft_start D n8 fall P M (team_le D inside) lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op₀ n8 hH hN hJ C M Mo P fall lev neg near drop E
    obtain ⟨t', h4, h5⟩ := callMeetsLast_core K ex Op n8 hH hN hJ C top Lh Mo.floor E' hE₁
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inl h3⟩, t', ⟨h4.1, h4.2.trans le₁⟩, .inl h5⟩

/-- **After every exact hit `CallMeetsLastAfter` holds**, up to `T`, for either leader. -/
def CallMeetsLastAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsLastAfter r α c β β' Ξ a p p' g v T

/-- It contains the condition of task 8123. -/
theorem CallMeetsLastAll.old (h : CallMeetsLastAll r α c b b' Ξ a l l' O v T) : CallMeetsAloneAll r α c b b' Ξ a l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsLastAll` holds at every departure**, girt team or not. -/
theorem callMeetsLast_all {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀) (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsLastEpochs w.1.n J N) T₁ T) : CallMeetsLastAll r α c b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsLast_exact Op n8 hH hN hJ C V dn A hE hE' hE₁
  · exact callMeetsLast_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE hE' hE₁
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsAloneRest` of task 8123, with `CallMeetsLastAll` after the departure. -/
def CallMeetsLastRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsLastAll r α c b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8123. -/
theorem CallMeetsLastRest.old (h : CallMeetsLastRest r α c b b' H Ξ a e l l' s t T) : CallMeetsAloneRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- The epochs of the join: those of task 8043 with `J` larger by the epochs of the two stretches. -/
def callMeetsLastJoin (n J N : ℕ) : ℕ := callMeetsJoin (J + (callMeetsServeEpochs n J N + callMeetsLastEpochs n J N)) N

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsLastJoin` epochs, or in the first two epochs a leader calls and `CallMeetsLastRest` holds. -/
theorem callMeetsLast_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsLastJoin w.1.n J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsLastRest r α c b b' H Ξ a e l l' s t T := by
  have hJ' : Hₗ + 8 * (palette w.1.col).card + 10 ≤ ((J + (callMeetsServeEpochs w.1.n J N + callMeetsLastEpochs w.1.n J N) : ℕ) : ℝ) * (δ / α) := by
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (callMeetsServeEpochs w.1.n J N + callMeetsLastEpochs w.1.n J N)) D.step_pos.le
    push_cast at h0 ⊢
    linarith
  refine callMeetsLeft_over_or_of D n8 hF hH hN hJ' C S F hk hE fun Op _ _ _ V h => ?_
  obtain ⟨T₀, E, E'⟩ := epochs_add _ (epochs_fewer h (callMeetsServe_more J _ N))
  obtain ⟨T₁, E', E₁⟩ := epochs_add _ E'
  exact callMeetsLast_all Op n8 hH hN hJ C V E E' E₁

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsAlone_over_or_never` of task 8123, with `CallMeetsLastRest` in place of `CallMeetsAloneRest`, and `callMeetsLastJoin` epochs in place of `callMeetsServeJoin`. -/
theorem callMeetsLast_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsLastJoin w.1.n J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsLastRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsServe_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsLast_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩



end runs
end SevenLastManyEightCallMeetsLast
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
