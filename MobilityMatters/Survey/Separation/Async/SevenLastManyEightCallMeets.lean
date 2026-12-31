module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallHitLeft

/-!
# Even teams, C1 with three or more colours: what follows the coincidence `CallHitLeftMeets`

Hub task 8043, after 8023 (`SevenLastManyEightCallHitLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallHitLeftRest` becomes smaller.  Item (1) of the task is not closed: after the coincidence the start
is over in time, or one of four states comes, each a condition on one time.  Item (2), a run that reaches the coincidence, and item (3) are open.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` let `l`, `l'` be the leaders of the halves of `b`, `b'`.  After **the exact hit** (`CallHitLeftExact`, task 8023: the follower `g`, the nearest of the half of `b`, has left `Ξ` downwards, all other
followers rest at `Ξ`, and `l` does not go to the signal point for `g`) the start is over in time or **the coincidence** `CallHitLeftMeets` comes: `g` exactly on its row, with its target there or lower, and `l` on the ray to a signal point for the
next follower of its half.  Here (`callMeets_exact`): **the start is over within `callMeetsEpochs` epochs, or after the coincidence, at one time `t`, one of these holds** (`CallMeetsState`):

1. **held, `g` at rest** (`CallMeetsHeld`, and the target of `g` is its row): `l` rests strictly inside its base column, under `Ξ` and at most `1/3` lower; `g` is exactly on its row; another follower of this half rests at `Ξ`; and **a service of the
   level `Ξ` fits the view of `l`**, with some colour for `l`.  So the service goes on, for this view;
2. **column** (`CallMeetsColumn`): `l` is exactly in its base column, under `Ξ` and at most `1/3` lower, another follower of this half rests at `Ξ`, and a final phase fits the view of some follower;
3. **served** (`CallMeetsServed`): `g` is still exactly on its row, with a lower target, and **no other follower rests at `Ξ`**;
4. **turned** (`CallMeetsTurned`): `g` rests under its row, both leaders are exactly on their base columns, another follower rests at `Ξ`, and `g` reads a pattern of the final phase.

So these runs are over in time: `l` goes on to a place outside its base column and is not stopped inside with a good view, and no final phase fits while it is exactly in its base column; and, if `l` is held and the target of `g` is lower than its row,
`g` leaves the row while another follower still rests at `Ξ`, and does not turn.

## Why

* **Up to the first coincidence `l` has only bad looks** (`CallMeetsLane`).  After its first way it goes straight down, if `g` is at most `3/4` lower than `l`, or level and outwards, if `g` is more than `3/4` lower.  If `g` has a target on its row or lower,
  a straight way is the one under a signal point for `g`, and this meets no ray of a farther column (`callMeets_straight`: the points of such a ray are farther inside).  So at the first coincidence `l` is on a level way outwards (`CallMeetsLane.level`).
* **From then on `l` stays on its height `h`** and does not go inside, as long as it has no good look (`CallMeetsOut.next`), whatever `l'` and the followers do: `g` is at least `7/6` lower.  Two signal points of one height are for one column
  (`callMeets_column`), so `l` calls at most one more follower of its half, and another one still rests at `Ξ` (`CallMeetsOut.ex`); `8 ≤ n` is used here.  Each look brings `l` farther by the least move `δ/α`, or to `2/5` or farther.  Once `l` is
  outside, the state `Off` of task 7812 ends the start.
* **While one follower is at `Ξ` and `g` is on its row or lower**, no final phase fits a view of a robot other than `g`, and a service only with the level `Ξ` and `g` exactly on its row (`callMeets_final`, `callMeets_fit`).  So a good look of `l` means
  that it is held (`CallMeetsOut.good`).
* **Held, with a lower target of `g`**: `g` leaves its row within one epoch.  If then another follower `z` rests at `Ξ`, no view but that of `g` fits anything any more; `z` stays for ever, `l` has no good look any more, `g` only sinks, unless it turns; and
  `dark_over` ends the start (`CallMeetsKept.ends`, `CallMeetsHeld.leaves`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded
from Open says "or the start is over up to `T`".  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`; *Wait* is `W : CallHitLeftWait` of task 8023.
*Lane* is `P : CallMeetsLane`, *Out* is `M : CallMeetsOut`, *Kept* is `K : CallMeetsKept`; *Rests* is `iz`, `hz` (`z` is a follower and rests at `Ξ`), and `zg` (it is not `g`) where named.  For one state: *Team* is `tm`, `ho` (`n` even);
*Level* is `hz`, `zΞ` (the follower `z` is at `Ξ`), `hg`, `low` (the follower `g` is on its row or lower).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeets_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T` | PROVED here, over time: `CallMeetsAfter` (the coincidence, then one of the four states) |
| **`callMeets_free`** | Open, Eight, Low, Sizes, Cast, Off, `callMeetsEpochs` epochs from `v` | PROVED here, over time: `CallMeetsFree`, for either leader |
| **`callMeets_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callMeetsJoin` epochs from `v` | PROVED here, over time: over, or `CallMeetsRest` |
| **`callMeets_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsRest` are OPEN |
| **`CallMeetsRest.old`**, `CallMeetsFree.old` | `h` (the new residual, the new condition) | PROVED here: containment in those of task 8023 |
| `CallMeetsOut.ends` | Open, Low, `hN`, Out at `s`, `hs` (`l` is at most `1/3` inside), `callMeetsWay` epochs | PROVED here, over time: `CallMeetsHeld` or `CallMeetsColumn` at some time |
| `CallMeetsHeld.leaves` | Open, Low, Sizes, `A : CallMeetsHeld` at `s`, `hg` (`g` is a follower of this half), `lt` (the target of `g` is lower than its row), `restEpochs` epochs | PROVED here, over time: `CallMeetsServed` or `CallMeetsTurned` at some time |
| `CallMeetsKept.ends` | Open, Low, Sizes, Kept at `s`, `lt` (`g` is under its row), Rests at `s` with `zg`, `no` (`g` does not turn from `s` to `T`), `darkEpochs` epochs | PROVED here, over time: `False` |
| `CallMeetsLane.next` | Lane, Open, Now, Eight, Cast, Wait, `no` (no coincidence at `t`) | PROVED here, one event |
| `CallMeetsOut.next` | Out, Open, Now, `inn` (`l` is not outside), `held`, `no` (`l` is not held; not `CallMeetsColumn`) | PROVED here, one event |
| `CallMeetsOut.foll` | Out, Open, Now, `inn`, `no` (not `CallMeetsColumn`), `hi` (a follower) | PROVED here, one event |
| `CallMeetsKept.next` | Kept, Open, Now, Rests with `zg`, `no` (`g` does not turn at `t`) | PROVED here, one event |
| `CallMeetsLane.level` | Lane, Duo, `M : CallHitLeftMeets` | PROVED here, one state |
| `CallMeetsLane.out` | Lane, Duo, Eight, Wait, `M : CallHitLeftMeets` | PROVED here, one state |
| `CallMeetsOut.good` | Out, Duo, `inn` (`l` is not outside), `rest` (`l` rests), `hS` (`l` has a good view) | PROVED here, one state |
| `CallMeetsOut.ex`, `CallMeetsOut.under`, `CallMeetsOut.no_home` | Out; Duo in the last | PROVED here, one state |
| `CallMeetsKept.no_home` | Kept, Duo, Rests | PROVED here, one state |
| `CallMeetsKept.view` | Kept, Duo, Rests, `hp` (a leader), `hd` (a colour of the palette), `h` (something fits its view) | PROVED here, one state |
| `callMeets_final` | Level, `hc`, `cg` (the shown colours are in the palette, that of `g` is right) | PROVED here, one state |
| `callMeets_fit` | Level, `hc`, `cg`, `h` (something fits) | PROVED here, one state |
| `callMeets_called` | Team, `hW`, `hH` (no waiting line, no home line), `hz`, `zΞ`, `hi`, `hT` (the look of a follower) | PROVED here, one look |
| `callMeets_stay` | Team, Level, `hi`, `ig` (a follower other than `g`), `hT` (its look), `home` (both leaders on their base columns) | PROVED here, one look |
| `callMeets_straight` | `5 ≤ n`, `n` even, a base, two followers' columns of its half, `far` (the second is farther), ranks from `1` to `κ`, `s1 : s ≤ 1` | PROVED here |
| `callMeets_column` | `5 ≤ n`, `n` even, a base, two followers' columns of its half, ranks from `1` to `κ`, `e` (the signal points have one height) | PROVED here |
| `callMeets_theta` | `0 < n`, `0 < κ`, `i < i'`, `q ≤ κ`, `1 ≤ q'` | PROVED here |
| `CallMeetsLane`, `CallMeetsRests`, `CallMeetsHeld`, `CallMeetsColumn`, `CallMeetsOut`, `CallMeetsServed`, `CallMeetsTurned`, `CallMeetsKept`, `CallMeetsState`, `CallMeetsAfter`, `CallMeetsFree`, `CallMeetsRest`, `callMeetsWay`, `callMeetsEpochs`, `callMeetsJoin` | | DEFINED |
| What follows each of the four states of `CallMeetsState` | | OPEN |
| `CallMeetsRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches the exact hit, the coincidence, one of the four states or `CallMeetsRest` is given in Lean, and none is known to us; no run was searched and nothing was simulated.  So it is **not** proved that the new residual is strictly smaller
on the states that runs reach.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallMeetsRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, **after every exact hit the
  coincidence comes and then one of the four states**, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then one of the four states comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in task 8023;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **What follows the four states** (hand remarks, not theorems).  *Held, `g` at rest*: the service may go on as it should; nothing is said of the target of `l'` or of the other half, whose followers may have been called, also for wrong ranks.  *Column*: the
  view that fits is that of one follower, which may then move.  *Served*: the leaders have called all other followers while the scheduler kept `g` on its row; when `g` goes on, the service or the final phase is spoiled.  *Turned*: `g` may go back up.
* **`CallMeetsFree` speaks of times after `v`**, up to `T`, not of the state at `v`.  Each of the four states is a condition on one time.  Cases 3 and 4 of the residual speak, as in task 7892, also of a later time up to `T`.
* So `callMeets_over_or` and `callMeets_over_or_never` keep an alternative.  They need more epochs after the first two than those of task 8023: `callMeetsJoin` in place of `callEpochs`.
* `CallMeetsRest` does not repeat the conditions of `OldLoose` on times after `t`.
* **Item (2) of the task**: a run that reaches `CallHitLeftMeets`, or a proof that none does.
* **Item (3) of the task**, which is items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsJoin` epochs left before `T`: `callMeets_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallMeets

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (callEpochs)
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

/-! ## 1. Signal points for different columns -/

section places

variable {n κ : ℕ} {b Ξ u u' s : ℝ} {q q' : ℕ}

/-- The signal angles of a nearer column are smaller, for all ranks. -/
theorem callMeets_theta {i i' : ℕ} (hn : 0 < n) (h : i < i') (h1 : q ≤ κ) (h2 : 1 ≤ q') (hκ : 0 < κ) : theta n κ i q < theta n κ i' q' := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have a1 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
  have a2 : (q : ℝ) ≤ κ := by exact_mod_cast h1
  have a3 : (1 : ℝ) ≤ q' := by exact_mod_cast h2
  unfold theta
  exact mul_lt_mul_of_pos_right (by nlinarith) (div_pos Real.pi_pos (mul_pos n0 k0))

/-- **A leader straight under a signal point for `u` is on no ray of a farther column**: the points of such a ray are farther inside or on the base column. -/
theorem callMeets_straight (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own b u') (hf' : Foll n u')
    (far : |u - b| < |u' - b|) (h1 : 1 ≤ q) (h2 : q ≤ κ) (h3 : 1 ≤ q') (h4 : q' ≤ κ) (s1 : s ≤ 1) :
    offs b (sig n κ b Ξ u q).1 < offs b (onWay b Ξ (sig n κ b Ξ u' q') s).1 := by
  obtain ⟨i, i1, i2, e, H⟩ := SevenLastPairLost.sig_polar hn ho hb hu o hf κ
  obtain ⟨i', i1', i2', e', H'⟩ := SevenLastPairLost.sig_polar hn ho hb hu' o' hf' κ
  have lt : i < i' := by rw [e, e'] at far; exact_mod_cast far
  rw [parted_offs_ray (SevenRowGroups.ne_zero hn ho hb), ((H q).2 h1 h2 Ξ).1, ((H' q').2 h3 h4 Ξ).1]
  have t := callMeets_theta (n := n) (by omega) lt h2 h3 (by omega)
  have m := theta_mem i1 i2 h1 h2
  have m' := theta_mem i1' i2' h3 h4
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi m.1.le (by linarith [m'.2, Real.pi_pos]) t
  have c' := Real.cos_pos_of_mem_Ioo ⟨by linarith [m'.1, Real.pi_pos], m'.2⟩
  nlinarith

/-- **Two signal points of one height are for one column.** -/
theorem callMeets_column (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own b u') (hf' : Foll n u')
    (h1 : 1 ≤ q) (h2 : q ≤ κ) (h3 : 1 ≤ q') (h4 : q' ≤ κ) (e : (sig n κ b Ξ u q).2 = (sig n κ b Ξ u' q').2) : u = u' := by
  obtain ⟨i, i1, i2, d, H⟩ := SevenLastPairLost.sig_polar hn ho hb hu o hf κ
  obtain ⟨i', i1', i2', d', H'⟩ := SevenLastPairLost.sig_polar hn ho hb hu' o' hf' κ
  have m := theta_mem i1 i2 h1 h2
  have m' := theta_mem i1' i2' h3 h4
  have k := ((H q).2 h1 h2 Ξ).2
  have k' := ((H' q').2 h3 h4 Ξ).2
  have t : theta n κ i q = theta n κ i' q' := Real.injOn_sin ⟨by linarith [m.1, Real.pi_pos], m.2.le⟩ ⟨by linarith [m'.1, Real.pi_pos], m'.2.le⟩ (by linarith)
  have ii : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd t (callMeets_theta (by omega) h h2 h3 (by omega)).ne
    · exact h
    · exact absurd t.symm (callMeets_theta (by omega) h h4 h1 (by omega)).ne
  exact parted_col_of_dist ho hb hu hu' (by rw [d, d', ii])

end places

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ v X ρ : ℝ} {g i z : Fin n} {cc : Fin n → Fin m} {y : ℝ × ℝ}

/-- **No final phase fits while one follower is at `Ξ` and `g` is on its row or lower**, in a view of a robot that sees the colour of `g`. -/
theorem callMeets_final (hz : Foll n (x z).1) (zΞ : (x z).2 = Ξ) (hg : Foll n (x g).1) (low : (x g).2 ≤ rowOf col Ξ g) (hc : ∀ j, cc j ∈ palette col) (cg : cc g = col g) :
    ¬ InFinal n (palette col) (Shown x cc v) X := fun hF => by
  have r1 : rowOf col Ξ g = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := rfl
  have kz : (1 : ℝ) ≤ rk (palette col) (cc z) := by exact_mod_cast rk_pos (hc z)
  have h1 : |(x z).2 - v - (X - ((rk (palette col) (cc z) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem z) hz).1
  have h2 : |(x g).2 - v - (X - ((rk (palette col) (cc g) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem g) hg).1
  rw [cg] at h2
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- **What fits while one follower is at `Ξ` and `g` is on its row or lower**, in a view of a robot that sees the colour of `g`: only a service of the level `Ξ`, and `g` is exactly on its row. -/
theorem callMeets_fit (hz : Foll n (x z).1) (zΞ : (x z).2 = Ξ) (hg : Foll n (x g).1) (low : (x g).2 ≤ rowOf col Ξ g) (hc : ∀ j, cc j ∈ palette col) (cg : cc g = col g)
    (h : InService n (palette col) (Shown x cc v) X ∨ InFinal n (palette col) (Shown x cc v) X) : InService n (palette col) (Shown x cc v) X ∧ X + v = Ξ ∧ (x g).2 = rowOf col Ξ g := by
  have r1 : rowOf col Ξ g = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := rfl
  have kg : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
  have zX := foll_le hz h
  have hI := h.resolve_right (callMeets_final hz zΞ hg low hc cg)
  refine ⟨hI, ?_⟩
  rcases hI.2.1 _ (Shown.mem g) hg with (h1 | h1) | ⟨-, -, -, ⟨h1, -⟩, -⟩
  · have h1 : (x g).2 - v = X := h1
    linarith
  · have h1 : (x g).2 - v = X - ((rk (palette col) (cc g) : ℝ) + 1 / 2) := h1
    rw [cg] at h1
    constructor <;> linarith
  · have h1 : X - ((rk (palette col) (cc g) : ℝ) + 1 / 2) < (x g).2 - v := h1
    rw [cg] at h1
    linarith

/-- **One look of a follower while some follower is at `Ξ`**: it stays, or both leaders are on their base columns, or it is called down, not lower than `Ξ - 2κ - 1`. -/
theorem callMeets_called (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hz : Foll n (x z).1) (zΞ : (x z).2 = Ξ) (hi : Foll n (x i).1) (hT : Turn col x i ρ y) :
    y = x i ∨ (∀ β p, Leads x β p → (x p).1 = β) ∨ Ξ - 2 * (palette col).card - 1 ≤ y.2 ∧ y.2 ≤ (x i).2 := by
  rcases SevenLastBadInside.gate tm hW hH hi hT with h | ⟨cc, hc, -, X, hX⟩
  · exact .inl h
  rcases SevenSeenService.foll_look tm hW hH hi hT with h | home | ⟨β, p, hp, o, Y, k, k1, k2, h1, -, -, h4, h5⟩
  · exact .inl h
  · exact .inr (.inl home)
  refine .inr (.inr ⟨?_, h5⟩)
  have a1 := foll_le hz hX
  have a2 := SevenLastManyEightRest.lead_ge tm ho hp hc hX
  have a3 := (sig_point (Ξ := Y) tm.n5 ho hp.1 (tm.onCol hi) o hi k1 k2).2.1
  rw [← h1] at a3
  have a4 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have a5 : row Y k = Y - ((k : ℝ) + 1 / 2) := rfl
  linarith

/-- **With both leaders on their base columns** a follower other than `g` stays. -/
theorem callMeets_stay (tm : Team x col e) (ho : ¬ Odd n) (hz : Foll n (x z).1) (zΞ : (x z).2 = Ξ) (hg : Foll n (x g).1) (low : (x g).2 ≤ rowOf col Ξ g) (hi : Foll n (x i).1) (ig : i ≠ g)
    (hT : Turn col x i ρ y) (home : ∀ β p, Leads x β p → (x p).1 = β) : y = x i := by
  refine (SevenLastFalls.look_read tm ho hi hT home).resolve_right fun ⟨d, X, V, _⟩ => ?_
  have r1 : rowOf col Ξ g = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := rfl
  have h2 : |(x g).2 - (X - ((rk (palette col) (col g) : ℝ) + 1 / 2))| ≤ 1 / 4 := (V.others g (Ne.symm ig) hg).1
  by_cases zi : z = i
  · have h1 : |(x i).2 - (X - ((rk (palette col) d : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
    have kz : (1 : ℝ) ≤ rk (palette col) d := by exact_mod_cast rk_pos V.mem
    rw [← zi, zΞ] at h1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  · have h1 : |(x z).2 - (X - ((rk (palette col) (col z) : ℝ) + 1 / 2))| ≤ 1 / 4 := (V.others z zi hz).1
    have kz : (1 : ℝ) ≤ rk (palette col) (col z) := by exact_mod_cast rk_pos (mem_palette col z)
    rw [zΞ] at h1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

end views

/-! ## 2. Up to the first coincidence -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v : ℕ} {O : Finset (Fin w.1.n)} {z₀ : ℝ × ℝ}

/-- **The way of `l` while it has only bad looks.**  On its first way, to `z₀`, on no signal point for `g`; or straight, and if `g` has a target on its row or lower, then straight under a signal point for `g`; or level and outwards, more than `3/4`
above `g`; or more than `1/3` under `Ξ`; or not inside its base column. -/
def CallMeetsLane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (z₀ : ℝ × ℝ) (t : ℕ) : Prop :=
  (((PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c t l) ∧ PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀) ∧ tgt r α c t l = z₀) ∧ rowOf w.1.col Ξ g < (tgt r α c t g).2) ∨
  ((tgt r α c t l).1 = (plc r α c t l).1 ∧ (rowOf w.1.col Ξ g < (tgt r α c t g).2 ∨
    ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (plc r α c t l).1 = (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1)) ∨
  ((tgt r α c t l).2 = (plc r α c t l).2 ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2) ∨
  ((plc r α c t l).2 < Ξ - 1 / 3 ∧ (tgt r α c t l).2 < Ξ - 1 / 3) ∨
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1)

/-- **One event** before the coincidence keeps the way. -/
theorem CallMeetsLane.next (P : CallMeetsLane r α c b Ξ l g z₀ t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t)
    (no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g t) : CallMeetsLane r α c b Ξ l g z₀ (t + 1) := by
  have D := Op.duo
  have mg := W.first.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have home := W.no_home D C
  have bad := W.bad D n8 C no (D.lead t)
  -- what the event does to the follower `g`
  have ph : rowOf w.1.col Ξ g < (tgt r α c t g).2 → rowOf w.1.col Ξ g < (tgt r α c (t + 1) g).2 ∨
      plc r α c (t + 1) = plc r α c t ∧ ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q := fun up => by
    rcases W.call Op ht n8 C with k | ⟨k, q, hq, k3, -⟩
    · exact .inl (by rw [k]; exact up)
    · exact .inr ⟨k, q, hq, k3⟩
  have fall : (plc r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
    obtain ⟨γ, g0, g1, h⟩ := callRay_event D t g
    rw [h]; exact mix_le g0 g1 le_rfl W.deep.2.1
  have str : (rowOf w.1.col Ξ g < (tgt r α c t g).2 ∨ ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (plc r α c t l).1 = (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1) →
      (plc r α c (t + 1) l).1 = (plc r α c t l).1 → (rowOf w.1.col Ξ g < (tgt r α c (t + 1) g).2 ∨
        ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (plc r α c (t + 1) l).1 = (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1) := by
    rintro (h | ⟨q, hq, h⟩) same
    · exact (ph h).imp id fun ⟨_, q, hq, k⟩ => ⟨q, hq, by rw [same, k]⟩
    · exact .inr ⟨q, hq, by rw [same, h]⟩
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have y1 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    have x1 : (plc r α c (t + 1) l).1 = (plc r α c t l).1 + γ * ((tgt r α c t l).1 - (plc r α c t l).1) := by rw [e1]; rfl
    rcases P with ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine .inl ⟨⟨⟨?_, k2⟩, by rw [e2, k3]⟩, (ph k4).resolve_right fun ⟨_, q, hq, k⟩ => k1.2 q hq.1 hq.2 k⟩
      rw [e1, k3]
      exact k1.mix D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll k2 g0 g1
    · have same : (plc r α c (t + 1) l).1 = (plc r α c t l).1 := by rw [x1, k1]; ring
      exact .inr (.inl ⟨by rw [e2, same, k1], str k2 same⟩)
    · have same : (plc r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [y1, k1]; ring
      exact .inr (.inr (.inl ⟨by rw [e2, same, k1], by rw [e2, o1]; exact mix_le g0 g1 k2 le_rfl, by rw [same]; linarith⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rw [y1]; exact SevenLastBadInside.mix_lt g0 g1 k1 k2, by rw [e2]; exact k2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, by rw [e2]; exact k2⟩)))
  -- a bad look
  obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨home, bad⟩
  have pl : plc r α c (t + 1) l = plc r α c t l := by rw [e1]
  have pg : plc r α c (t + 1) g = plc r α c t g := by rw [e1]
  rcases le_or_gt (2 / 5) (offs b (plc r α c t l).1) with far | near
  · refine .inr (.inr (.inr (.inr ⟨by rw [pl]; linarith, ?_⟩)))
    rw [min_eq_left far] at m1; linarith
  obtain ⟨V, ⟨⟨j, hj, jV⟩, hm⟩, k⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT near home (Op.no_wait ht) bad
  have low := hm g (mg.at D t).1
  have deep := W.deep.2.2
  rcases k with k | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · exact .inr (.inr (.inr (.inl ⟨by rw [pl]; linarith, by linarith⟩)))
  · have jg : j = g := by
      by_contra jg
      have := (W.rest j (D.inner 0 hj) jg).2
      linarith [W.low.1]
    exact .inr (.inr (.inl ⟨by rw [pl]; exact k1, by rw [pl]; exact k2, by rw [pl, pg, ← jg, jV]; exact k3⟩))
  · have one : (rowOf w.1.col Ξ g < (tgt r α c t g).2 ∨ ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (plc r α c t l).1 = (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1) →
        CallMeetsLane r α c b Ξ l g z₀ (t + 1) := fun k => .inr (.inl ⟨by rw [pl]; exact k1, str k (by rw [pl])⟩)
    rcases P with ⟨-, k4⟩ | ⟨-, k4⟩ | ⟨-, -, k4⟩ | ⟨k4, -⟩ | ⟨k4, -⟩
    · exact one (.inl k4)
    · exact one k4
    · linarith
    · exact .inr (.inr (.inr (.inl ⟨by rw [pl]; exact k4, by linarith⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by rw [pl]; exact k4, by rw [k1]; exact k4⟩)))

/-- **At the first coincidence `l` is on a level way outwards**, strictly inside its base column, under `Ξ` and at most `1/3` lower. -/
theorem CallMeetsLane.level (P : CallMeetsLane r α c b Ξ l g z₀ t) (D : Duo r α c e b b' l l') (M : CallHitLeftMeets r α c b b' Ξ l l' g t) :
    ((tgt r α c t l).2 = (plc r α c t l).2 ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1) ∧ offs b (plc r α c t l).1 < 0 ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < Ξ ∧ -(1 / 3) ≤ offs b (plc r α c t l).1 := by
  obtain ⟨k, s, p, ⟨⟨mk, kg⟩, near⟩, ⟨⟨s0, s1⟩, p1, p2⟩, e1, -⟩ := M.rays
  have mg := M.first.1
  have ck := parted_on_col D mk.1
  have cg := parted_on_col D mg.1
  have sp := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ck mk.2 mk.1.foll p1 p2
  have o1 : offs b (plc r α c t l).1 = s * offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 k).1 p).1 := by rw [e1, parted_offs_ray D.b0]
  have y1 : (plc r α c t l).2 = Ξ + s * ((sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 k).1 p).2 - Ξ) := by rw [e1]; rfl
  have neg : offs b (plc r α c t l).1 < 0 := by rw [o1]; nlinarith [sp.1]
  have hi : Ξ - 1 / 3 ≤ (plc r α c t l).2 := by rw [y1]; nlinarith [sp.2.1, sp.2.2.1]
  refine ⟨?_, neg, hi, by rw [y1]; nlinarith [sp.2.1], by rw [o1]; nlinarith [sp.1, sp.2.2.2, sq_nonneg (Ξ - (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 k).1 p).2)]⟩
  have down := M.right.2
  rcases P with ⟨-, k4⟩ | ⟨-, k4 | ⟨q, hq, k4⟩⟩ | ⟨k1, k2, -⟩ | ⟨k4, -⟩ | ⟨k4, -⟩
  · linarith
  · linarith
  · have tm0 : |(plc r α c 0 g).1 - b| < |(plc r α c 0 k).1 - b| := by
      refine (M.first.2 k mk).lt_of_ne fun h => ?_
      have h := parted_col_of_dist D.even (D.lead 0).1 cg ck h
      have i0 := Settle.inner_at D.n5 (D.cells 0) mg.1
      have i1 := Settle.inner_at D.n5 (D.cells 0) mk.1
      rw [i0, i1] at h
      have h : ((e g : ℕ) : ℝ) = (e k : ℕ) := by linarith
      exact kg (e.injective (Fin.ext (by exact_mod_cast h.symm)))
    have := callMeets_straight (Ξ := Ξ) D.n5 D.even (D.lead 0).1 cg mg.2 mg.1.foll ck mk.2 mk.1.foll tm0 hq.1 hq.2 p1 p2 s1
    rw [← e1, k4] at this
    exact absurd this (lt_irrefl _)
  · exact ⟨k1, k2⟩
  · linarith
  · linarith

/-! ## 3. After the coincidence -/

/-- `f` rests at the height `Ξ`. -/
def CallMeetsRests (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = Ξ

/-- **`l` is held**, a condition on the places and targets at `t`.  `l` rests strictly inside its base column, under `Ξ` and at most `1/3` lower; `g` is exactly on its row, with its target there or lower; another follower `z` of this half rests at
`Ξ`; no follower is, with its target, lower than `Ξ - 2κ - 1`; and a service of the level `Ξ` fits the view of `l`, with some colour `d` for `l`. -/
structure CallMeetsHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop where
  rest : tgt r α c t l = plc r α c t l
  inn : offs b (plc r α c t l).1 < 0 ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < Ξ
  right : (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col Ξ g
  wait : ∃ z, (Mate r α c b z ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2
  fits : ∃ d ∈ palette w.1.col, InService w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = l then d else w.1.col j) 0) Ξ

/-- **`l` is exactly in its base column**, under `Ξ` and at most `1/3` lower, `g` is on its row or lower, another follower of this half rests at `Ξ`, and **a final phase fits the view of some follower `i`**: the places with some colours,
right for all followers but `i`. -/
structure CallMeetsColumn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop where
  base : (plc r α c t l).1 = b ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < Ξ
  low : (plc r α c t g).2 ≤ rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col Ξ g
  wait : ∃ z, (Mate r α c b z ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t
  fits : ∃ (i : Fin w.1.n) (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), Inner w.1.n (plc r α c t i).1 ∧ (∀ j, cc j ∈ palette w.1.col) ∧ (∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) ∧
    InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X

/-- **The state after the coincidence.**  `l` is on the height `h`, from `Ξ - 1/3` to under `Ξ`, with its target not farther inside; `g` is on its row or lower, with its target; the followers of this half other than `g` rest at `Ξ`, but for at most one
`y`, which has a signal point on the height `h`; no follower is, with its target, lower than `Ξ - 2κ - 1`; `l'` does not go inside from `2/5` or farther out. -/
structure CallMeetsOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ h : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  high : Ξ - 1 / 3 ≤ h ∧ h < Ξ
  lead : (plc r α c t l).2 = h ∧ (tgt r α c t l).2 = h
  fwd : offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1
  mate : Mate r α c b g
  low : (plc r α c t g).2 ≤ rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col Ξ g
  rim : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2
  two : ∃ f f', f ≠ f' ∧ (Mate r α c b f ∧ f ≠ g) ∧ Mate r α c b f' ∧ f' ≠ g
  wait : (∀ f, Mate r α c b f → f ≠ g → CallMeetsRests r α c Ξ f t) ∨ ∃ y p, (Mate r α c b y ∧ 1 ≤ p ∧ p ≤ (palette w.1.col).card) ∧ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 y).1 p).2 = h ∧
    ∀ f, Mate r α c b f → f ≠ g → f ≠ y → CallMeetsRests r α c Ξ f t

/-- Some follower of this half still rests at `Ξ`. -/
theorem CallMeetsOut.ex (M : CallMeetsOut r α c b b' Ξ h l l' g t) : ∃ z, (Mate r α c b z ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t := by
  obtain ⟨f, f', ne, hf, hf'⟩ := M.two
  rcases M.wait with k | ⟨y, p, -, -, k⟩
  · exact ⟨f, hf, k f hf.1 hf.2⟩
  by_cases fy : f = y
  · exact ⟨f', hf', k f' hf'.1 hf'.2 fun h => ne (fy.trans h.symm)⟩
  · exact ⟨f, hf, k f hf.1 hf.2 fy⟩

/-- `g`, with its target, is `7/6` lower than `l`. -/
theorem CallMeetsOut.under (M : CallMeetsOut r α c b b' Ξ h l l' g t) : (plc r α c t g).2 ≤ h - 7 / 6 ∧ (tgt r α c t g).2 ≤ h - 7 / 6 := by
  have h1 := SevenLastManyEightRest.row_low (w := w) Ξ g
  constructor <;> linarith [M.low.1, M.low.2, M.high.1]

theorem CallMeetsOut.no_home (M : CallMeetsOut r α c b b' Ξ h l l' g t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h1, h2, -⟩
  obtain ⟨⟨-, h3⟩, h4⟩ := h2 b l (D.lead t)
  have h5 := h1 g (M.mate.at D t).1
  linarith [M.under.1, M.lead.1]

/-- **A good view of `l` fits a service of the level `Ξ`**, and `l` is strictly inside: so it is held, if it rests. -/
theorem CallMeetsOut.good (M : CallMeetsOut r α c b b' Ξ h l l' g t) (D : Duo r α c e b b' l l') (inn : offs b (plc r α c t l).1 ≤ 0) (rest : tgt r α c t l = plc r α c t l)
    (hS : Snd w.1.col (plc r α c t) l) : CallMeetsHeld r α c b Ξ l g t := by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, hX⟩ := hS
  rw [← shown_eq] at hX
  obtain ⟨z, ⟨mz, zg⟩, hz⟩ := M.ex
  have hc : ∀ j, (if j = l then d else w.1.col j) ∈ palette w.1.col := fun j => by split_ifs; exacts [hd, mem_palette _ _]
  have ig := (M.mate.at D t).1
  obtain ⟨hI, lv, right⟩ := callMeets_fit (mz.at D t).1.foll hz.2 ig.foll M.low.1 hc (show (if g = l then d else w.1.col g) = w.1.col g from ite_eq_right fun h : g = l => ig b (D.lead t).1 (h ▸ (D.lead t).2)) hX
  rw [add_zero] at lv
  subst lv
  refine ⟨rest, ⟨inn.lt_of_ne fun h0 => ?_, by rw [M.lead.1]; exact M.high.1, by rw [M.lead.1]; exact M.high.2⟩, ⟨right, M.low.2⟩, ⟨z, ⟨mz, zg⟩, hz⟩, M.floor, d, hd, hI⟩
  have h1 : (plc r α c t l).2 = X + 0 := congrArg Prod.snd (lead_in_service tm D.even (D.lead t) h0.ge hc hI)
  linarith [M.lead.1, M.high.2]

/-- **One event for a follower**: it keeps its target; or it is called down, and if it rests at `Ξ` and is of this half, then `l` is on a signal point for it. -/
theorem CallMeetsOut.foll (M : CallMeetsOut r α c b b' Ξ h l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (inn : offs b (plc r α c t l).1 ≤ 0) (no : ¬ CallMeetsColumn r α c b Ξ l g t)
    {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i ∨ ((tgt r α c (t + 1) i).2 ≤ (tgt r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2) ∧ Team (plc r α c t) w.1.col e ∧
      (Mate r α c b i → i ≠ g → CallMeetsRests r α c Ξ i t → ∃ k, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 i).1 k) := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastMono.out_stay Op ht hi' hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have hg := M.mate.at D t
  rcases inn.eq_or_lt with zero | neg
  · rcases SevenLastBadInside.gate tm (Op.no_wait ht) (M.no_home D) hi'.foll hT with h | ⟨cc, hc, cf, X, hI | hF⟩
    · exact .inl h
    · obtain ⟨z, ⟨mz, -⟩, hz⟩ := M.ex
      have h1 : (plc r α c t l).2 = X + (plc r α c t i).2 := congrArg Prod.snd (lead_in_service tm D.even (D.lead t) zero.ge hc hI)
      have h2 := foll_le (mz.at D t).1.foll (.inl hI)
      linarith [hz.2, M.lead.1, M.high.2]
    · refine (no ⟨⟨SevenReturns.offs_inj D.b0 (by rw [zero, SevenOver.offs_self]), by rw [M.lead.1]; exact M.high.1, by rw [M.lead.1]; exact M.high.2⟩, M.low, M.ex, i, cc, _, X, hi', hc, cf, hF⟩).elim
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) (M.no_home D) hi'.foll hT with h | home | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, h3, -, h5⟩
  · exact .inl h
  · rw [home b l (D.lead t), SevenOver.offs_self] at neg
    exact absurd neg (lt_irrefl _)
  obtain ⟨z, ⟨mz, -⟩, hz⟩ := M.ex
  rcases callMeets_called tm D.even (Op.no_wait ht) (M.no_home D) (mz.at D t).1.foll hz.2 hi'.foll hT with h | home | fl
  · exact .inl h
  · rw [home b l (D.lead t), SevenOver.offs_self] at neg
    exact absurd neg (lt_irrefl _)
  refine .inr ⟨⟨h5, fl.1⟩, tm, fun mi ig hr => ?_⟩
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) o (mi.at D t).2
  obtain rfl := tm.lead_one hp (D.lead t)
  have eY : Y = Ξ := by
    have r1 : rowOf w.1.col Ξ g = Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := rfl
    have r2 : rowOf w.1.col Y g = Y - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := rfl
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    rw [hr.2] at h3
    rcases h2 g hg.1.foll hg.2 (Ne.symm ig) with h | h <;> linarith [M.low.1]
  exact ⟨k, ⟨k1, k2⟩, by rw [← D.column t hi, ← eY]; exact h1⟩

/-- **One event** while `l` is not outside, not held, and no final phase fits a view with `l` in its base column. -/
theorem CallMeetsOut.next (M : CallMeetsOut r α c b b' Ξ h l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (inn : offs b (plc r α c t l).1 ≤ 0) (held : ¬ CallMeetsHeld r α c b Ξ l g t)
    (no : ¬ CallMeetsColumn r α c b Ξ l g t) : CallMeetsOut r α c b b' Ξ h l l' g (t + 1) ∧ offs b (tgt r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 ∧
      (r.Looks t l → 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1 ∨ offs b (tgt r α c t l).1 + δ / α ≤ offs b (tgt r α c (t + 1) l).1) := by
  have D := Op.duo
  have home := M.no_home D
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have low : (plc r α c (t + 1) g).2 ≤ rowOf w.1.col Ξ g ∧ (tgt r α c (t + 1) g).2 ≤ rowOf w.1.col Ξ g := by
    obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t g
    refine ⟨by rw [h1]; exact mix_le g0 g1 M.low.1 M.low.2, ?_⟩
    rcases M.foll Op ht inn no M.mate.1 with k | ⟨⟨k, -⟩, -⟩
    · rw [k]; exact M.low.2
    · exact k.trans M.low.2
  have floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c (t + 1) i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 := fun i hi => by
    obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t i
    refine ⟨by rw [h1]; exact mix_ge g0 g1 (M.floor i hi).1 (M.floor i hi).2, ?_⟩
    rcases M.foll Op ht inn no hi with k | ⟨⟨-, k⟩, -⟩
    · rw [k]; exact (M.floor i hi).2
    · exact k
  have rim : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 → 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have i' : offs b' (plc r α c t l').1 ≤ 0 := SevenLooseHalt.inside_of D hS b' l' (D.lead' t)
      rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
      · intro h1
        rw [e2]
        by_contra h2
        rw [e1] at h1
        have h1 : 2 / 5 ≤ offs b' ((plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1)) := h1
        rw [offs_mix D.b0'] at h1
        exact absurd h1 (not_le.2 (SevenLastBadInside.mix_lt g0 g1 (by linarith) (not_le.1 h2)))
      · intro h1; rw [e1] at h1; linarith
    · exact SevenLastManyEightRest.rim_next D home hS M.rim
  -- the followers of this half
  have keep : ∀ f, Mate r α c b f → f ≠ g → CallMeetsRests r α c Ξ f t → CallMeetsRests r α c Ξ f (t + 1) ∨
      Team (plc r α c t) w.1.col e ∧ ∃ k, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 f).1 k := fun f mf fg hr => by
    rcases M.foll Op ht inn no mf.1 with k | ⟨-, tm, k⟩
    · obtain ⟨γ, -, -, h⟩ := callRay_event D t f
      have h : plc r α c (t + 1) f = plc r α c t f := by rw [h, hr.1]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
      exact .inl ⟨by rw [k, h]; exact hr.1, by rw [h]; exact hr.2⟩
    · exact .inr ⟨tm, k mf fg hr⟩
  have same : ∀ {f y p k}, Team (plc r α c t) w.1.col e → Mate r α c b f → Mate r α c b y → (1 ≤ p ∧ p ≤ (palette w.1.col).card) → (1 ≤ k ∧ k ≤ (palette w.1.col).card) →
      (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 y).1 p).2 = h → plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 f).1 k → f = y := fun {f y p k} tm mf my hp hk h1 h2 => by
    have h3 := callMeets_column (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mf.1) mf.2 mf.1.foll (parted_on_col D my.1) my.2 my.1.foll hk.1 hk.2 hp.1 hp.2 (by rw [← h2, h1]; exact M.lead.1)
    exact tm.foll_inj (mf.at D t).1.foll (my.at D t).1.foll (by rw [D.column t mf.1, D.column t my.1, h3])
  have wait : (∀ f, Mate r α c b f → f ≠ g → CallMeetsRests r α c Ξ f (t + 1)) ∨ ∃ y p, (Mate r α c b y ∧ 1 ≤ p ∧ p ≤ (palette w.1.col).card) ∧
      (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 y).1 p).2 = h ∧ ∀ f, Mate r α c b f → f ≠ g → f ≠ y → CallMeetsRests r α c Ξ f (t + 1) := by
    rcases M.wait with k | ⟨y, p, ⟨my, hp⟩, e1, k⟩
    · by_cases all : ∀ f, Mate r α c b f → f ≠ g → CallMeetsRests r α c Ξ f (t + 1)
      · exact .inl all
      push Not at all
      obtain ⟨y, my, yg, hy⟩ := all
      obtain ⟨tm, p, hp, e1⟩ := (keep y my yg (k y my yg)).resolve_left hy
      have e2 : (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 y).1 p).2 = h := by rw [← e1]; exact M.lead.1
      exact .inr ⟨y, p, ⟨my, hp⟩, e2, fun f mf fg fy => (keep f mf fg (k f mf fg)).resolve_right fun ⟨_, q, hq, e3⟩ => fy (same tm mf my hp hq e2 e3)⟩
    · exact .inr ⟨y, p, ⟨my, hp⟩, e1, fun f mf fg fy => (keep f mf fg (k f mf fg fy)).resolve_right fun ⟨tm, q, hq, e3⟩ => fy (same tm mf my hp hq e1 e3)⟩
  by_cases hl : r.Looks t l
  swap
  · obtain ⟨γ, g0, g1, e1, e2⟩ := (D.one t l).resolve_right fun k => hl k.1
    have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have y1 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    refine ⟨⟨M.high, ⟨by rw [y1, M.lead.1, M.lead.2]; ring, by rw [e2]; exact M.lead.2⟩, by rw [e2, o1]; exact mix_le g0 g1 M.fwd le_rfl, M.mate, low, rim, floor, M.two, wait⟩, by rw [e2], fun k => absurd k hl⟩
  obtain ⟨e0, e1, hT⟩ := D.look hl
  have bad : ¬ Snd w.1.col (plc r α c t) l := fun hS => held (M.good D inn e0 hS)
  have pl : plc r α c (t + 1) l = plc r α c t l := by rw [e1]
  have u1 := M.under.1
  have h1 := M.lead.1
  have go : (tgt r α c (t + 1) l).2 = h ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 := by
    obtain ⟨V, ⟨-, hm⟩, k⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by linarith) home (Op.no_wait ht) bad
    have := hm g (M.mate.at D t).1
    rcases k with k | ⟨k1, k2, -⟩ | ⟨-, -, k⟩
    · linarith
    · exact ⟨k1.trans h1, k2⟩
    · linarith
  refine ⟨⟨M.high, ⟨by rw [pl]; exact h1, go.1⟩, by rw [pl]; exact go.2, M.mate, low, rim, floor, M.two, wait⟩, by rw [e0]; exact go.2, fun _ => ?_⟩
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead t) D.b0 hT with ⟨H', hH, -⟩ | ⟨hW, -⟩ | ⟨h1, -⟩ | ⟨-, -, V, -, hm, t', γ, g0, g1, hz, hd, hG⟩
  · exact absurd ⟨H', hH⟩ home
  · exact absurd hW (Op.no_wait ht)
  · exact absurd h1 bad
  have := hm g (M.mate.at D t).1
  rw [e0]
  rcases SevenMixed.goes_far D.b0 D.step_pos hG g0 g1 inn hz hd with ⟨k, -⟩ | ⟨-, -, k⟩ | ⟨-, k⟩
  · exact .inl k
  · rw [h1, go.1] at k; exact .inr (by linarith)
  · linarith [go.1]

/-- The epochs in which `l` comes outside and the start ends then. -/
def callMeetsWay (N : ℕ) : ℕ := (N + 1) + (N + 2)

/-- **From the state after the coincidence** the start is over within `callMeetsWay` epochs, or at one time `l` is held or in its base column in the ways above. -/
theorem CallMeetsOut.ends (M : CallMeetsOut r α c b b' Ξ h l l' g s) (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hs : -(1 / 3) ≤ offs b (plc r α c s l).1) (hE : r.EpochsBetween (callMeetsWay N) s T) : ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsHeld r α c b Ξ l g t ∨ CallMeetsColumn r α c b Ξ l g t) := by
  by_contra no
  push Not at no
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have uT := epochs_le E₂
  -- `l` does not come outside before `u`
  have inn : ∀ τ, s ≤ τ → τ ≤ u → CallMeetsOut r α c b b' Ξ h l l' g τ → offs b (plc r α c τ l).1 ≤ 0 := fun τ h1 h2 M => by
    by_contra pos
    have pos := not_le.1 pos
    have k := M.under
    have F : SevenLastManyEightRest.Off r α c b' b h l' l g τ := ⟨⟨pos, pos.trans_le M.fwd⟩, M.rim, (M.mate.at D τ).1, ⟨by linarith [k.1], by linarith [k.2]⟩, .inl M.lead⟩
    exact F.ends Op.symm hH.symm hN (epochs_earlier h2 E₂)
  have run : ∀ τ, s ≤ τ → τ ≤ u → CallMeetsOut r α c b b' Ξ h l l' g τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => M
    | succ τ h1 ih =>
      intro h2
      have M := ih (by omega)
      have k := no τ ⟨h1, by omega⟩
      exact (M.next Op (by omega) (inn τ h1 (by omega) M) k.1 k.2).1
  have step : ∀ τ, s ≤ τ → τ < u → offs b (tgt r α c τ l).1 ≤ offs b (tgt r α c (τ + 1) l).1 ∧
      (r.Looks τ l → 2 / 5 ≤ offs b (tgt r α c (τ + 1) l).1 ∨ offs b (tgt r α c τ l).1 + δ / α ≤ offs b (tgt r α c (τ + 1) l).1) := fun τ h1 h2 => by
    have k := no τ ⟨h1, by omega⟩
    have M := run τ h1 h2.le
    exact (M.next Op (by omega) (inn τ h1 h2.le M) k.1 k.2).2
  have mono : ∀ {τ τ'}, s ≤ τ → τ ≤ τ' → τ' ≤ u → offs b (tgt r α c τ l).1 ≤ offs b (tgt r α c τ' l).1 := fun {τ τ'} h1 h2 => by
    induction τ', h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ τ' h2 ih => exact fun h3 => (ih (by omega)).trans (step τ' (by omega) (by omega)).1
  have far : ∀ (j : ℕ) {τ v : ℕ} {x : ℝ}, s ≤ τ → v ≤ u → r.EpochsBetween j τ v → x ≤ offs b (tgt r α c τ l).1 → 2 / 5 ≤ offs b (tgt r α c v l).1 ∨ x + j * (δ / α) ≤ offs b (tgt r α c v l).1 := by
    intro j
    induction j with
    | zero => exact fun {τ v x} h1 h2 E h3 => .inr (by simpa using h3.trans (mono h1 E h2))
    | succ j ih =>
      intro τ v x h1 h2 E h3
      obtain ⟨v₁, E, E'⟩ := E
      have h4 := epochs_le E'
      obtain ⟨q, q1, q2, q3, -, q5⟩ := SevenLooseCut.next_look D E l
      have h5 := mono (τ := q + 1) (τ' := v₁) (by omega) (by omega) (by omega)
      rcases (step q (by omega) (by omega)).2 q3 with k | k
      · exact .inl ((k.trans h5).trans (mono (by omega) h4 h2))
      · rw [q5] at k
        refine (ih (x := x + δ / α) (by omega) h2 E' (by linarith)).imp id fun k => ?_
        push_cast; linarith
  obtain ⟨v, E₁, v₁, E, h2⟩ := epochs_add _ E₁
  have h2 : v₁ ≤ u := h2
  have h1 := epochs_le E₁
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D E l
  have k := inn q (by omega) (by omega) (run q (by omega) (by omega))
  rw [q4] at k
  rcases far N le_rfl (by have := epochs_le (show r.EpochsBetween 1 v u from ⟨v₁, E, h2⟩); omega) E₁ (hs.trans M.fwd) with k' | k'
  · linarith
  · linarith [hH.1]

/-! ## 4. The target of `g` is lower than its row -/

/-- **Nobody waits at `Ξ` any more, and `g` has not left its row yet**, a condition on the places and targets at `t`: `g` is exactly on its row with a lower target, and no other follower rests at `Ξ`. -/
def CallMeetsServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 < rowOf w.1.col Ξ g) ∧ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → ¬ CallMeetsRests r α c Ξ f t

/-- **`g` rests under its row and reads a pattern of the final phase**, a condition on the places and targets at `t`: both leaders are exactly on their base columns, another follower rests at `Ξ`, and all followers fit the rows of one level
`X` within `1/4`, `g` with some colour `d`. -/
def CallMeetsTurned (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t g).2 < rowOf w.1.col Ξ g ∧ tgt r α c t g = plc r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
    (∃ z, (Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t) ∧ ∃ d X, SevenLastFalls.Views w.1.col (plc r α c t) g d X

/-- What holds while some follower other than `g` rests at `Ξ`: `l` is, with its target, not above `Ξ`, no follower is, with its target, lower than `Ξ - 2κ - 1`. -/
structure CallMeetsKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c 0 g).1
  low : (plc r α c t g).2 ≤ rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 < rowOf w.1.col Ξ g
  lead : (plc r α c t l).2 ≤ Ξ ∧ (tgt r α c t l).2 ≤ Ξ
  floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2

theorem CallMeetsKept.no_home (K : CallMeetsKept r α c Ξ l g t) (D : Duo r α c e b b' l l') {z : Fin w.1.n} (iz : Inner w.1.n (plc r α c 0 z).1) (hz : CallMeetsRests r α c Ξ z t) :
    ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h1, -⟩
  have h2 := h1 z (D.inner t iz)
  have h3 := h1 g (D.inner t K.inn)
  rw [hz.2] at h2
  linarith [K.low.1, SevenLastManyEightRest.row_low (w := w) Ξ g]

/-- **A good view of a leader** fits only services of the level `Ξ`, and then `g` is exactly on its row. -/
theorem CallMeetsKept.view (K : CallMeetsKept r α c Ξ l g t) (D : Duo r α c e b b' l l') {z p : Fin w.1.n} {β X : ℝ} {d : Fin w.1.m} (iz : Inner w.1.n (plc r α c 0 z).1) (hz : CallMeetsRests r α c Ξ z t)
    (hp : Leads (plc r α c t) β p) (hd : d ∈ palette w.1.col)
    (h : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) X ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) X) :
    InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) X ∧ X = Ξ ∧ (plc r α c t g).2 = rowOf w.1.col Ξ g := by
  have eS : SevenSeenInside.seenBy w.1.col (plc r α c t) p d = Shown (plc r α c t) (fun j => if j = p then d else w.1.col j) 0 := (shown_eq p d).symm
  rw [eS] at h ⊢
  have ig := D.inner t K.inn
  obtain ⟨h1, h2, h3⟩ := callMeets_fit (D.inner t iz).foll hz.2 ig.foll K.low.1 (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (show (if g = p then d else w.1.col g) = w.1.col g from ite_eq_right fun h' : g = p => ig β hp.1 (h' ▸ hp.2)) h
  exact ⟨h1, by rwa [add_zero] at h2, h3⟩

/-- **One event**: every other follower keeps its target if `g` is not on its row; and what is kept stays, unless `g` turns. -/
theorem CallMeetsKept.next (K : CallMeetsKept r α c Ξ l g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) {z : Fin w.1.n} (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z t)
    (no : ¬ CallMeetsTurned r α c Ξ g t) : CallMeetsKept r α c Ξ l g (t + 1) ∧
      ((plc r α c t g).2 < rowOf w.1.col Ξ g → (plc r α c (t + 1) g).2 < rowOf w.1.col Ξ g ∧ CallMeetsRests r α c Ξ z (t + 1)) := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have home := K.no_home D iz hz
  have fz := (D.inner t iz).foll
  have ig := D.inner t K.inn
  have foll : ∀ i, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i ∨
      (Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (tgt r α c t i).2) ∧ (i ≠ g → (plc r α c t g).2 = rowOf w.1.col Ξ g) := fun i hi => by
    have hi' := D.inner t hi
    rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl e2
    by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := out
      exact .inl ((SevenLastMono.out_stay Op ht hi' hT hp h).trans e0.symm)
    have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
    rw [e0]
    rcases callMeets_called tm D.even (Op.no_wait ht) home fz hz.2 hi'.foll hT with h | base | h
    · exact .inl h
    · by_cases eg : i = g
      · subst eg
        refine .inl ((SevenLastFalls.look_read tm D.even hi'.foll hT base).resolve_right fun ⟨d, X, V, _⟩ => no ⟨⟨?_, e0⟩, base, ⟨z, ⟨iz, zg⟩, hz⟩, d, X, V⟩)
        rw [← e0]; exact K.low.2
      · exact .inl (callMeets_stay tm D.even fz hz.2 ig.foll K.low.1 hi'.foll eg hT base)
    · rcases SevenLastBadInside.gate tm (Op.no_wait ht) home hi'.foll hT with k | ⟨cc, hc, cf, X, hX⟩
      · exact .inl k
      · exact .inr ⟨h, fun eg => (callMeets_fit fz hz.2 ig.foll K.low.1 hc (cf g (Ne.symm eg) ig.foll) hX).2.2⟩
  have lead : (plc r α c (t + 1) l).2 ≤ Ξ ∧ (tgt r α c (t + 1) l).2 ≤ Ξ := by
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1]; exact ⟨mix_le g0 g1 K.lead.1 K.lead.2, K.lead.2⟩
    rw [e1]
    refine ⟨K.lead.1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l
    · have tm := team_le D (SevenLooseHalt.inside_of D hS)
      obtain ⟨d, hd, -, X, h⟩ := id hS
      obtain ⟨hI, rfl, -⟩ := K.view D iz hz (D.lead t) hd h
      exact (SevenLastMono.service_target tm D.even (D.lead t) hT hI fun ⟨d', hd', X', h'⟩ => by
        rw [show SevenSeenInside.seenBy w.1.col (plc r α c t) l d' = Shown (plc r α c t) (fun j => if j = l then d' else w.1.col j) 0 from (shown_eq l d').symm] at h'
        exact callMeets_final fz hz.2 ig.foll K.low.1 (fun j => by split_ifs; exacts [hd', mem_palette _ _]) (show (if g = l then d' else w.1.col g) = w.1.col g from ite_eq_right fun h : g = l => ig b (D.lead t).1 (h ▸ (D.lead t).2)) h').2
    · exact (D.symm.bad_mono hl ⟨home, hS⟩).2.trans K.lead.1
  obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t g
  refine ⟨⟨K.inn, ⟨by rw [h1]; exact mix_le g0 g1 K.low.1 K.low.2.le, ?_⟩, lead, fun i hi => ?_⟩, fun lt => ⟨by rw [h1]; exact SevenLastBadInside.mix_lt g0 g1 lt K.low.2, ?_⟩⟩
  · rcases foll g K.inn with k | ⟨⟨-, k⟩, -⟩
    · rw [k]; exact K.low.2
    · exact k.trans_lt K.low.2
  · obtain ⟨γ, g0, g1, h1⟩ := callRay_event D t i
    refine ⟨by rw [h1]; exact mix_ge g0 g1 (K.floor i hi).1 (K.floor i hi).2, ?_⟩
    rcases foll i hi with k | ⟨⟨k, -⟩, -⟩
    · rw [k]; exact (K.floor i hi).2
    · exact k
  · rcases foll z iz with k | ⟨-, k⟩
    · obtain ⟨γ, -, -, h⟩ := callRay_event D t z
      have h : plc r α c (t + 1) z = plc r α c t z := by rw [h, hz.1]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
      exact ⟨by rw [k, h]; exact hz.1, by rw [h]; exact hz.2⟩
    · exact absurd (k zg) lt.ne

/-- **`g` is under its row while another follower rests at `Ξ`**: the start is over in time, or `g` turns. -/
theorem CallMeetsKept.ends (K : CallMeetsKept r α c Ξ l g s) (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (lt : (plc r α c s g).2 < rowOf w.1.col Ξ g) {z : Fin w.1.n} (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z s)
    (no : ∀ t, s ≤ t → t ≤ T → ¬ CallMeetsTurned r α c Ξ g t) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → CallMeetsKept r α c Ξ l g t ∧ (plc r α c t g).2 < rowOf w.1.col Ξ g ∧ CallMeetsRests r α c Ξ z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨K, lt, hz⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨K', lt', hz'⟩ := ih (by omega)
      obtain ⟨k1, k2⟩ := K'.next Op (by omega) iz zg hz' (no t ht (by omega))
      exact ⟨k1, k2 lt'⟩
  have snd : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l := fun τ h1 h2 hS => by
    obtain ⟨K', lt', hz'⟩ := run τ h1 h2
    obtain ⟨d, hd, -, X, h⟩ := hS
    exact absurd (K'.view D iz hz' (D.lead τ) hd h).2.2 lt'.ne
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := z) (y := Ξ) (F := Ξ - 2 * (palette w.1.col).card - 1) D.symm Op.frame hH.symm hN hJ iz
    ⟨fun τ h1 h2 => (run τ h1 h2).1.no_home D iz (run τ h1 h2).2.2, snd, fun τ h1 h2 i hi => ((run τ h1 h2).1.floor i (D.inner 0 hi)).1,
      fun τ h1 h2 => by obtain ⟨h3, h4⟩ := (run τ h1 h2).2.2; exact ⟨h4, by rw [h3]; exact h4⟩⟩
    ⟨by linarith [K.lead.1, hH.1], by linarith [K.lead.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-- **`l` is held and the target of `g` is lower than its row**: `g` leaves its row within one epoch; the start is over in time, or before `g` has left nobody else rests at `Ξ` any more, or `g` turns later. -/
theorem CallMeetsHeld.leaves (A : CallMeetsHeld r α c b Ξ l g s) (Op : Opn r α c e b b' l l' T) (hg : Mate r α c b g) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (lt : (tgt r α c s g).2 < rowOf w.1.col Ξ g) (hE : r.EpochsBetween (restEpochs J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsServed r α c Ξ g t ∨ CallMeetsTurned r α c Ξ g t) := by
  by_contra no
  push Not at no
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have run : ∀ t, s ≤ t → t ≤ u → (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ CallMeetsKept r α c Ξ l g t ∧ ∃ z, (Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨z, ⟨mz, zg⟩, hz⟩ := A.wait
      exact fun _ => ⟨A.right.1, ⟨hg.1, ⟨A.right.1.le, lt⟩, ⟨A.inn.2.2.le, by rw [A.rest]; exact A.inn.2.2.le⟩, A.floor⟩, z, ⟨mz.1, zg⟩, hz⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨right, K, z, ⟨iz, zg⟩, hz⟩ := ih (by omega)
      have K' := (K.next Op (by omega) iz zg hz (no t ⟨ht, by omega⟩).2).1
      by_cases ex : ∃ z, (Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g) ∧ CallMeetsRests r α c Ξ z (t + 1)
      · obtain ⟨z', ⟨iz', zg'⟩, hz'⟩ := id ex
        refine ⟨K'.low.1.antisymm (not_lt.1 fun lt' => ?_), K', ex⟩
        exact K'.ends Op hH hN hJ lt' iz' zg' hz' (fun τ h1 h2 => (no τ ⟨by omega, h2⟩).2) (epochs_earlier hT hE)
      -- a look of `z`: so `g` has not moved
      refine absurd ⟨⟨?_, K'.low.2⟩, fun f hf fg h => ex ⟨f, ⟨hf, fg⟩, h⟩⟩ (no (t + 1) ⟨by omega, by omega⟩).1
      rcases D.one t z with ⟨γ, -, -, h, e2⟩ | ⟨-, -, e1, -⟩
      · have h : plc r α c (t + 1) z = plc r α c t z := by rw [h, hz.1]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
        exact absurd ⟨z, ⟨iz, zg⟩, by rw [e2, h]; exact hz.1, by rw [h]; exact hz.2⟩ ex
      · rw [e1]; exact right
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D E g
  have k := (run q q1 (by omega)).1
  rw [q4] at k
  exact absurd k lt.ne

/-! ## 5. The exact hit -/

/-- The epochs for the exact hit: `restEpochs` up to the coincidence, `callMeetsWay` until `l` is held, and `restEpochs` after that. -/
def callMeetsEpochs (J N : ℕ) : ℕ := restEpochs J N + (callMeetsWay N + restEpochs J N)

/-- **The four states that are left**, each a condition on the places and targets at the one time `t`: `l` is held and `g` rests on its row; or `l` is in its base column and a final phase fits a view; or nobody but `g` waits at `Ξ` and `g`
is about to leave its row; or `g` rests under its row and reads a pattern of the final phase. -/
def CallMeetsState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  (CallMeetsHeld r α c b Ξ l g t ∧ (tgt r α c t g).2 = rowOf w.1.col Ξ g) ∨ CallMeetsColumn r α c b Ξ l g t ∨ CallMeetsServed r α c Ξ g t ∨ CallMeetsTurned r α c Ξ g t

/-- **What follows the coincidence**, up to `T`: it comes at a time `u` after `v`, and at one time `t`, not before `u`, one of the four states holds. -/
def CallMeetsAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u t, (v < u ∧ u ≤ t ∧ t ≤ T) ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧ CallMeetsState r α c b Ξ l g t

/-- **The first coincidence starts a level way outwards.** -/
theorem CallMeetsLane.out (P : CallMeetsLane r α c b Ξ l g z₀ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (W : CallHitLeftWait r α c b Ξ l g z₀ t) (M : CallHitLeftMeets r α c b b' Ξ l l' g t) :
    CallMeetsOut r α c b b' Ξ (plc r α c t l).2 l l' g t := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, -⟩ := P.level D M
  have i' : offs b' (plc r α c t l').1 ≤ 0 := by
    obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
    · rw [h]; exact (SevenOver.offs_self b').le
    · have sp := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
      rw [e1, parted_offs_ray D.b0']
      nlinarith [sp.1]
  have tm := team_le D fun β p hp => by
    rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
    · rw [k, k']; exact h3.le
    · rw [k, k']; exact i'
  obtain ⟨f, f', ne, fg, fg', hf, hf'⟩ := others_of tm D.even n8 (D.lead t).1 g
  have mate : ∀ {f}, Foll w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1 → Mate r α c b f := fun {f} h => by
    have i0 := D.inner 0 (inner_of tm h.1)
    exact ⟨i0, by rw [← D.column t i0]; exact h.2⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have floor : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c t i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c t i).2 := fun i hi => by
    by_cases ig : i = g
    · rw [ig]; constructor <;> linarith [W.deep.1, W.deep.2.1]
    · obtain ⟨k1, k2⟩ := M.rest i hi ig
      rw [k1, k2]; constructor <;> linarith
  exact ⟨⟨h4, h5⟩, ⟨rfl, h1⟩, h2, M.first.1, ⟨M.right.1.le, M.right.2⟩, fun h => by linarith, floor, ⟨f, f', ne, ⟨mate hf, fg⟩, mate hf', fg'⟩, .inl fun f mf fg => M.rest f mf.1 fg⟩

/-- **The exact hit, any place and target of `l'`, whatever the target of `g` is at the coincidence**: the start is over within `callMeetsEpochs` epochs, or `CallMeetsAfter`. -/
theorem callMeets_exact (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) : CallMeetsAfter r α c b b' Ξ l l' g v T := by
  have D := Op.duo
  obtain ⟨q, E₁, E₂⟩ := epochs_add _ hE
  have qT := epochs_le E₂
  have ex := callHitLeft_exact ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT)⟩ n8 hH hN hJ C V dn A E₁
  obtain ⟨⟨vu, uq⟩, M⟩ := Nat.find_spec ex
  have first : ∀ τ, v < τ → τ < Nat.find ex → ¬ CallHitLeftMeets r α c b b' Ξ l l' g τ := fun τ h1 h2 h => Nat.find_min ex h2 ⟨⟨h1, by omega⟩, h⟩
  generalize Nat.find ex = u at *
  obtain ⟨W, -, up⟩ := A.wait D V dn
  have start : CallMeetsLane r α c b Ξ l g (tgt r α c v l) v := .inl ⟨⟨(callLast_in D V dn.1 dn.2.1.1 A.2.1.1 A.2.1.2).1, rfl⟩, up⟩
  have run : ∀ τ, v ≤ τ → τ ≤ u → CallHitLeftWait r α c b Ξ l g (tgt r α c v l) τ ∧ CallMeetsLane r α c b Ξ l g (tgt r α c v l) τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨W, start⟩
    | succ τ h1 ih =>
      intro h2
      obtain ⟨W', P⟩ := ih (by omega)
      have no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g τ := by
        rcases h1.eq_or_lt with rfl | h1
        · exact fun M => absurd up (not_lt.2 M.right.2)
        · exact first τ h1 (by omega)
      exact ⟨W'.next Op (by omega) n8 C no, P.next Op (by omega) n8 C W' no⟩
  obtain ⟨W', P⟩ := run u vu.le le_rfl
  obtain ⟨q', E₃, E₄⟩ := epochs_add _ E₂
  have qT' := epochs_le E₄
  obtain ⟨t, ⟨h1, h2⟩, h⟩ := (P.out D n8 W' M).ends ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT')⟩ hH hN (P.level D M).2.2.2.2 (epochs_earlier uq E₃)
  rcases h with A' | h
  swap
  · exact ⟨u, t, ⟨vu, h1, h2.trans qT'⟩, M, .inr (.inl h)⟩
  rcases A'.right.2.eq_or_lt with k | k
  · exact ⟨u, t, ⟨vu, h1, h2.trans qT'⟩, M, .inl ⟨A', k⟩⟩
  obtain ⟨t', ⟨h3, h4⟩, h⟩ := A'.leaves Op M.first.1 hH hN hJ k (epochs_earlier h2 E₄)
  exact ⟨u, t', ⟨vu, h1.trans h3, h4⟩, M, .inr (.inr h)⟩

/-! ## 6. The smaller residual -/

/-- **After every exact hit `CallMeetsAfter` holds**, up to `T`, for either leader. -/
def CallMeetsFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsAfter r α c β β' Ξ p p' g v T

/-- It contains the condition of task 8023. -/
theorem CallMeetsFree.old (h : CallMeetsFree r α c b b' Ξ l l' O v T) : CallHitLeftFree r α c b b' Ξ l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => by
  obtain ⟨u, t, ⟨k1, k2, k3⟩, k4, -⟩ := h β p β' p' g h1 h2 h3 h4 h5
  exact ⟨u, ⟨k1, k2.trans k3⟩, k4⟩

/-- **In a start that stays open `CallMeetsFree` holds at every departure**, girt team or not. -/
theorem callMeets_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) :
    CallMeetsFree r α c b b' Ξ l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeets_exact Op n8 hH hN hJ C V dn A hE
  · exact callMeets_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE
  · exact (ne rfl).elim

/-- **The residual**: `CallHitLeftRest` of task 8023, with `CallMeetsFree` after the departure. -/
def CallMeetsRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsFree r α c b b' Ξ l l' O v T

/-- **Containment**: the new residual implies the one of task 8023. -/
theorem CallMeetsRest.old (h : CallMeetsRest r α c b b' H Ξ a e l l' s t T) : CallHitLeftRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- The epochs of the join after the first two. -/
def callMeetsJoin (J N : ℕ) : ℕ := 2 + (callEpochs J N + callMeetsWay N)

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsJoin` epochs, or in the first two epochs a leader calls and `CallMeetsRest` holds. -/
theorem callMeets_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsJoin J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsRest r α c b b' H Ξ a e l l' s t T := by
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
    callHit_free Op n8 hH hN hJ C W' h3.1 hE₄, callMeets_free Op n8 hH hN hJ C W' hE₅⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `callHitLeft_over_or_never` of task 8023, with `CallMeetsRest` in place of `CallHitLeftRest` and `callMeetsJoin` epochs in place of `callEpochs`. -/
theorem callMeets_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsJoin J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callHitLeft_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeets_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeets
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
