module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightAfterCall

/-!
# Even teams, C1 with three or more colours: the other leader on the ray of its nearest follower, and a half served in part

Hub task 7925, after 7908 (`SevenLastManyEightAfterCall.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.  A larger part of case 3a than in task 7908 is over in time, and the residual is smaller.  None of 3a, 3b, 3c is
closed in full, so the join keeps an alternative.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` a follower `g` with an old target has left downwards.  Let `l` be the leader of its half and `l'` the other one.  `CallRayAlone`, a condition on the places and targets at `v`, says: `g` is the
only **follower** with an old target, the target of `l` is the signal point for `g` (this is 3a), and one of these holds:

* **(top)** `l'` is, with its target, not strictly inside its base column, and beside every robot a follower of its half is at `Ξ`.  Task 7908 asked for all followers of this half at `Ξ`; here the others may be on their rows;
* **(ray)** `l'` may be strictly inside: every follower of its half is at `Ξ`, the target of `l'` is less than `1/3` from `(b', Ξ)`, so it is on no signal point, and some follower is with its target more than `13/12` under `Ξ`.

**Then the start is over within `1 + restEpochs` epochs** (`CallRayAlone.ends`), for `g` of any colour, girt team or not.  The new residual `CallRayLeft` is smaller than `AfterCallLeft` of task 7908 (`CallRayLeft.old`) in three ways:

1. `CallRayAlone` is excluded **outside the disjunction** (`CallRayFree`), so also for teams that are not girt, and in the cases 2, 4 and 5;
2. `CallRayAlone` contains `AfterCallAlone` (`AfterCallAlone.callRay`);
3. in case 3 no second follower of the half of `g` waits under another follower (`CallRaySingle`): of two such followers the farther one is never called (`PartedCallsLater` of task 7892).

## Why (ray) is over

* **Before `l` stands on the point for `g`** no view fits: a follower at `Ξ` and the height of `l'` keep the level of every service between `Ξ` and `Ξ + 1/3`, so `g` is neither at the level nor on its row, and `l` is not on its signal point (`CallRayWalk.shut`).
* **If `l'` has not looked when `l` arrives**, the state is a service in order: over.
* **If `l'` has looked**, the view was bad.  As some follower is more than `3/4` under `l'`, it goes sideways and outwards (`callRay_flat`).  While it still stands on the ray, the service may go on (`CallRayHeld`), but no follower of its half is called.
* **Once it has left the ray**, every service that fits has the level `Ξ`, for two followers of its half are there (`callRay_level`), and the only ray open to `l'` is that of its nearest follower `f`.  At its height this ray has one point, which `l'` has left outwards:
  no service fits (`callRay_shut`).  The follower `f`, which does not know its own colour, sees no signal either, for `l'` is less than `1/3` from `(b', Ξ)`.  So `l'` never has a good view again, and the start is over (`dark_over`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a step
of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are
`hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Walk*, *Held*, *Wane*, *Nest*, *Exit*, *Gone* are the states `CallRayWalk`, …, at `t` (at `s` for `.ends`).
*Two* is `two` (the half of `l` has a follower besides `g`; it holds for `n ≥ 8`).  *Short* is `short` (`l` is not on the signal point yet), *There* is `there` (it is).  *Place* is `L` (`CallRayStay` or `CallRayExit`).  *Bad* is `hB` (no home line, and `l'` has
no good view).  *Keep* is `nx` (every Nest at `t` is one at the next time).  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Alone* is `A : CallRayAlone`.  *Girt* is `hθ`, `G` (`LooseGuards` at some `θ > H - 1/4`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`CallRayAlone.ends`** | Open, Eight, Low, Sizes, Cast, Off, Down, Alone at `v`, `1 + restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`callRay_free`** | Open, Eight, Low, Sizes, Cast, Off, `1 + restEpochs` epochs from `v` | PROVED here, over time: `CallRayFree` |
| **`callRay_single`** | Open, Low, Sizes, Cast, Off, `hΞ : Ξ ≤ H + 1/4`, Girt, `hp` (`p` leads `β`), `hg` (`g` is high), `ab` (a follower stays above `g`), `restEpochs` epochs from `v` | PROVED here, over time: `CallRaySingle` |
| **`callRay_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `CallRayLeft` |
| **`callRay_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallRayLeft` are OPEN |
| `CallRayWalk.ends` | Open, Low, Sizes, Cast, Two, Walk, `1 + restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRayHeld.ends` | Open, Low, Sizes, Cast, Held, `restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRayWane.ends` | Open, Low, Sizes, Cast, Wane, `darkEpochs` epochs from `s` | PROVED here, over time: `False` |
| **`CallRayLeft.old`** | Duo, Eight, `h` (the new residual) | PROVED here: containment in the one of task 7908 |
| `CallRayRest.old` | Duo, Eight, Off, `h` | PROVED here: the same, at `v` |
| `AfterCallAlone.callRay` | Duo, Eight, Off, `A : AfterCallAlone` | PROVED here, one state: `CallRayAlone` |
| `CallRayAlone.walk` | Duo, Eight, Off, Down, Alone | PROVED here, one state: Walk or Wane |
| `callRay_read` | `h : ¬ CallRayAlone` | PROVED here, one state |
| `CallRayWalk.next` | Open, Now, Cast, Walk, Two, Short | PROVED here, one event |
| `CallRayWalk.foll` | the same, and `hi` (a follower) | PROVED here, one event |
| `CallRayWalk.served` | Duo, Cast, Walk, There | PROVED here, one state: over, or Held |
| `CallRayWalk.arrived` | Duo, Cast, Walk, There, `mf`, `hs`, `h1`, `h2`, `hf` (`l'` and `z` on the ray of `f`, outwards; if `z` is not on top, `f` is at `Ξ` and the nearest) | PROVED here, one state |
| `CallRayWalk.not_over`, `CallRayWalk.blind` | Duo, Cast, Walk, Short | PROVED here, one state |
| `CallRayWalk.shut` | Duo, Walk, Short, `cg` (the shown colour of `g` is right) | PROVED here, one state |
| `CallRayWalk.no_final` | Duo, Cast, Walk, `cf` (the shown colours of all followers but `i` are right) | PROVED here, one state |
| `CallRayWalk.no_rows` | Duo, Cast, Walk, `h` (all followers but `i` are within `1/4` of rows) | PROVED here, one state: `False` |
| `CallRayWalk.team`, `CallRayWalk.inside` | Duo, Walk | PROVED here, one state |
| `CallRayWalk.le` | Walk, `hf` (a follower) | PROVED here, one state |
| `CallRayHeld.next` | Duo, Held | PROVED here, one event: Held or Wane |
| `CallRayWane.next`, `CallRayWane.quiet` | Open, Now, Cast, Wane | PROVED here, one event |
| `callRay_side` | Duo, Bad, Place, Keep | PROVED here, one event |
| `callRay_look` | Duo, `hl` (`l'` looks), Bad, Place, Keep | PROVED here, one event |
| `callRay_flat` | Duo, `hl`, Bad, Nest, `neg` (`l'` is strictly inside), `low` (at most `1/3` under `Ξ`) | PROVED here, one event |
| `callRay_leave` | Duo, Exit, Keep, `g0`, `g1`, `e1`, `e2` (a move of positive length) | PROVED here: Gone |
| `callRay_event` | Duo | PROVED here, one event |
| `CallRayNest.next` | Duo, Nest, `st` (the half keeps its target height), `dn` (no target rises over its place) | PROVED here, one event |
| `CallRayExit.hold` | Exit, Keep, `e1`, `e2` (`l'` waits) | PROVED here |
| `CallRayExit.ne` | Exit | PROVED here, one state |
| `CallRayGone.low` | Duo, Gone | PROVED here, one state |
| `callRay_place` | Place | PROVED here, one state |
| `callRay_mute` | Duo, Place | PROVED here, one state |
| `callRay_true` | Duo, Off, `hf`, `of` (a follower of the half of `β` in the state put back) | PROVED here, one state |
| `callRay_half` | Duo, Eight, Off, `hβ` (a base) | PROVED here, one state |
| `callRay_under` | `h1`, `h2` (not inside, under `Ξ`) | PROVED here |
| `callRay_level` | `tm` (a team), `hl`, `hc`, `hI` (a service fits), `hh`, `hk`, `ne` (two followers of the half at `Ξ`), `low` (`l'` at `Ξ` or lower) | PROVED here, one state |
| `callRay_shut` | `tm`, `ho` (`n` even), `hl`, `hc`, `hI`, `hf`, `all`, `near`, `hk`, `ne` (the half at `Ξ`, `f` the nearest), `cf` (its shown colour is right), `s0`, `hy`, `o`, `neg` (`l'` beside the ray) | PROVED here, one state: `False` |
| `callRay_mate`, `callRay_one` | `tm`, `S` (a service), `mute` (`l'` on no signal point), and `hl`, `hf`, `o`, or `two` (the two leaders) | PROVED here, one state |
| `CallRayNest`, `CallRayStay`, `CallRayExit`, `CallRayGone`, `CallRayWane`, `CallRayHeld`, `CallRayWalk`, `CallRayAlone`, `CallRaySingle`, `CallRayFree`, `CallRayRest`, `CallRayLeft` | | DEFINED |
| `CallRayLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `CallRayWalk`, `CallRayAlone` or `CallRayLeft` is given in Lean, and none is known to us; no run was searched.  `CallRayWalk.not_over` says that a Walk that is short of the point is not over already; nothing of this kind is
proved for the departures at which `l'` has left the top.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallRayLeft`.**  At the first departure `v` `CallRayAlone` holds for no follower that has left downwards, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds (`callRay_read`):
     (3a) the target of its leader is the signal point for `g`, and
       another follower has an old target too: one of the other half, or one of the half of `g` that is not, with its target, more than `1/2` above its row under another follower;
       or `l'` is, with its target, not strictly inside, and at most one follower of its half is at `Ξ`;
       or `l'` or its target is strictly inside, and a follower of its half is not at `Ξ`, or its target is at least `1/3` from `(b', Ξ)` (this is a signal point: both leaders call), or no follower is with its target more than `13/12` under `Ξ`;
     (3b) `g` has a lower colour than `a`, and its leader is on the ray to the signal point for `g`, but its target is another point of the ray;
     (3c) the leader is on the ray of a nearer follower.
     In time `g` is called (task 7892); what follows that call is open in all of these.  **3b and 3c were not treated here**;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
* **Why these parts of 3a are left.**  If the target of `l'` is a signal point, its follower can get the right call after `l'` has looked, and goes on when `l'` leaves; then two followers are under way.  If followers of its half are on their rows, `l'` meets their rays
  on its way out, and views can be good there.  If no follower is `13/12` under `Ξ`, `l'` can go straight down and meet a signal point of a wrong rank.  These are hand remarks, not theorems.
* So `callRay_over_or` and `callRay_over_or_never` keep an alternative.  Its cases 3 and 4 speak, as in task 7892, also of a later time up to `T`; what is taken out here are conditions on the state at `v` alone.
* `CallRayLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `callRay_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallRay

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of reach_ge)
open SevenLastManyEightRest (restEpochs foll_le Blind)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink not_underLine_top callEpochs shut_under top_no_signal serve_of_order serve_band)
open SevenLastManyEightMove (shown_eq over_or_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall

/-! ## 1. Places: a leader that has left the ray of its nearest follower -/

section places

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' Ξ s v X : ℝ} {l l' f h k : Fin n} {c : Fin n → Fin m}

/-- **Two followers of one half at `Ξ`, their leader at `Ξ` or lower**: every service that fits has the level `Ξ`. -/
theorem callRay_level (tm : Team x col e) (hl : Leads x b' l') (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X)
    (hh : (Foll n (x h).1 ∧ Own b' (x h).1) ∧ (x h).2 = Ξ) (hk : (Foll n (x k).1 ∧ Own b' (x k).1) ∧ (x k).2 = Ξ) (ne : h ≠ k) (low : (x l').2 ≤ Ξ) : X + v = Ξ := by
  have a2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  have key : ∀ {j}, (Foll n (x j).1 ∧ Own b' (x j).1) ∧ (x j).2 = Ξ → X + v = Ξ ∨ x l' = sig n (palette col).card b' (X + v) (x j).1 (rk (palette col) (c j)) := fun {j} hj => by
    rcases svc_any tm hl hj.1.1 hj.1.2 hI with h1 | h1 | ⟨-, h1⟩
    · exact .inl (h1.symm.trans hj.2)
    · have := row_below (col := col) (X + v) (c j) (hc j)
      rw [← h1, hj.2] at this
      linarith
    · exact .inr h1
  rcases key hh with h1 | h1
  · exact h1
  rcases key hk with h2 | h2
  · exact h2
  exact (ne (tm.foll_inj hh.1.1 hk.1.1 (one_signal hl.1 (tm.onCol hh.1.1) (tm.onCol hk.1.1) hh.1.2 hk.1.2 hh.1.1 hk.1.1 (rk_pos (hc h)) (rk_le _ _) (rk_pos (hc k)) (rk_le _ _) (h1.symm.trans h2)).2)).elim

/-- **No service fits a leader beside the ray of its nearest follower `f`**, if all followers of its half are at `Ξ` and the shown colour of `f` is right: the leader is strictly inside, at the height of a point of the ray, and farther out than this point. -/
theorem callRay_shut (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X)
    (hf : Foll n (x f).1 ∧ Own b' (x f).1) (all : ∀ k, Foll n (x k).1 → Own b' (x k).1 → (x k).2 = Ξ) (near : ∀ k, Foll n (x k).1 → Own b' (x k).1 → |(x f).1 - b'| ≤ |(x k).1 - b'|)
    (hk : Foll n (x k).1 ∧ Own b' (x k).1) (ne : k ≠ f) (cf : c f = col f) (s0 : 0 < s) (hy : (x l').2 = Ξ + s * ((signalFor col x b' Ξ f).2 - Ξ))
    (o : s * offs b' (signalFor col x b' Ξ f).1 < offs b' (x l').1) (neg : offs b' (x l').1 < 0) : False := by
  have hb := SevenRowGroups.ne_zero tm.n5 ho hl.1
  obtain ⟨s1, s2, -, -⟩ := sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hf.1) hf.2 hf.1 (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
  have hS : signalFor col x b' Ξ f = sig n (palette col).card b' Ξ (x f).1 (rk (palette col) (col f)) := rfl
  rw [← hS] at s1 s2
  have lv : X + v = Ξ := callRay_level tm hl hc hI ⟨hk, all k hk.1 hk.2⟩ ⟨hf, all f hf.1 hf.2⟩ ne (by rw [hy]; nlinarith)
  rcases hI.2.2 b' hl.1 _ (Shown.mem l') hl.2 with h | ⟨y, hy', hw, oy, ⟨q, q0, -, e1, e2⟩, hr⟩
  · have h1 : (x l').1 = b' := (Prod.ext_iff.1 h).1
    rw [h1, SevenOver.offs_self] at neg
    exact lt_irrefl _ neg
  obtain ⟨j, rfl⟩ := Shown.ex hy'
  have jf : j = f := by
    have h1 : ¬ |(x f).1 - b'| < |(x j).1 - b'| := fun h1 => by
      have h2 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := hr _ (Shown.mem f) hf.1 hf.2 h1
      rw [all f hf.1 hf.2] at h2
      have : (0 : ℝ) ≤ rk (palette col) (c f) := Nat.cast_nonneg _
      linarith
    exact tm.foll_inj hw hf.1 (parted_col_of_dist ho hl.1 (tm.onCol hw) (tm.onCol hf.1) (le_antisymm (not_lt.1 h1) (near j hw oy)))
  subst jf
  have e1 : (x l').1 - b' = q * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := e1
  have e2 : (x l').2 - v - X = q * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).2 - X) := e2
  rw [cf] at e1 e2
  have e3 : (sig n (palette col).card b' X (x j).1 (rk (palette col) (col j))).2 - X = (signalFor col x b' Ξ j).2 - Ξ := by
    show X - _ - X = Ξ - _ - Ξ; ring
  have e4 : (sig n (palette col).card b' X (x j).1 (rk (palette col) (col j))).1 = (signalFor col x b' Ξ j).1 := rfl
  rw [e3] at e2
  rw [e4] at e1
  have qs : q = s := by
    have h1 : (q - s) * ((signalFor col x b' Ξ j).2 - Ξ) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  have h1 : (x l').1 = b' + q * ((signalFor col x b' Ξ j).1 - b') := by linarith
  have h2 : offs b' (x l').1 = q * offs b' (signalFor col x b' Ξ j).1 := by rw [h1, offs_mix hb, SevenOver.offs_self]; ring
  rw [h2, qs] at o
  exact lt_irrefl _ o

/-- In a service the followers of a leader that is on no signal point of its half rest. -/
theorem callRay_mate (tm : Team x col e) (S : Serve col x y Ξ) (hl : Leads x b' l') (mute : ∀ f, Foll n (x f).1 → Own b' (x f).1 → x l' ≠ signalFor col x b' Ξ f)
    (hf : Foll n (x f).1) (o : Own b' (x f).1) : y f = x f := by
  rcases (S.foll f hf).2 with ⟨h, -⟩ | ⟨-, -, -, β, q, hq, oq, h1, -⟩
  · exact h
  exfalso
  obtain rfl := own_unique hl.1 hq.1 (tm.onCol hf) o oq
  obtain rfl := tm.lead_one hl hq
  exact mute f hf o h1

/-- **In a service with one leader on no signal point at most one follower does not rest at the level or on its row.** -/
theorem callRay_one (tm : Team x col e) (S : Serve col x y Ξ) (mute : ∀ f, Foll n (x f).1 → Own b' (x f).1 → x l' ≠ signalFor col x b' Ξ f)
    (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) :
    ∃ g, ∀ f, Foll n (x f).1 → f ≠ g → y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) := by
  by_cases h : ∃ g, Foll n (x g).1 ∧ ¬ (y g = x g ∧ ((x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g))
  swap
  · push Not at h
    exact ⟨l', fun f hf _ => h f hf⟩
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, fun f hf fg => ?_⟩
  by_contra h'
  have key : ∀ j, Foll n (x j).1 → ¬ (y j = x j ∧ ((x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j)) → Base n b ∧ Own b (x j).1 ∧ x l = signalFor col x b Ξ j := by
    intro j hj h
    obtain ⟨-, -, -, β, q, hq, oq, h1, -⟩ := (S.foll j hj).2.resolve_left h
    rcases two β q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hq.1, oq, h1⟩
    · exact absurd h1 (mute j hj oq)
  obtain ⟨hb, o1, s1⟩ := key f hf h'
  obtain ⟨-, o2, s2⟩ := key g hg h
  exact fg (ray_one (col := col) (Ξ := Ξ) tm hb hf o1 hg o2 one_pos le_rfl zero_le_one le_rfl (by rw [onWay_one, onWay_one, ← s1, ← s2])).2

end places

/-! ## 2. The states -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ θ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)}

/-- **All followers of the half of `b'` rest at `Ξ`**, `f` is the nearest one, and some follower of the team is with its target more than `13/12` under `Ξ`. -/
structure CallRayNest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop where
  mate : Mate r α c b' f
  near : ∀ k, Mate r α c b' k → |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 k).1 - b'|
  all : ∀ k, Mate r α c b' k → (plc r α c t k).2 = Ξ ∧ (tgt r α c t k).2 = Ξ
  low : ∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c t q).2 < Ξ - 13 / 12 ∧ (tgt r α c t q).2 < Ξ - 13 / 12

/-- **The leader `l'` is on top with its target, or on the ray of its nearest follower with a target farther on the ray, short of the signal point.** -/
def CallRayStay (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t l' = (b', Ξ) ∧ tgt r α c t l' = (b', Ξ)) ∨ ∃ f s s', CallRayNest r α c b' Ξ f t ∧ (0 ≤ s ∧ s ≤ s' ∧ s' < 1) ∧
    plc r α c t l' = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s ∧ tgt r α c t l' = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s'

/-- **The leader `l'` is about to leave**: it is on top with a target under its home line, or on the ray of its nearest follower with a target at its height and farther out. -/
def CallRayExit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t l' = (b', Ξ) ∧ UnderLine b' Ξ (tgt r α c t l')) ∨ ∃ f s, CallRayNest r α c b' Ξ f t ∧ (0 < s ∧ s < 1) ∧
    plc r α c t l' = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s ∧ (tgt r α c t l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 < offs b' (tgt r α c t l').1

/-- **The leader `l'` has left**: it is under its home line with its target; or strictly inside, at the height of a point of the ray of its nearest follower and farther out than this point, with a target at this height and not farther in. -/
def CallRayGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l')) ∨ ∃ f s, CallRayNest r α c b' Ξ f t ∧ (0 < s ∧ s < 1) ∧
    ((plc r α c t l').2 = Ξ + s * ((AfterCallPoint r α c b' Ξ f).2 - Ξ) ∧ (tgt r α c t l').2 = (plc r α c t l').2) ∧
    (s * offs b' (AfterCallPoint r α c b' Ξ f).1 < offs b' (plc r α c t l').1 ∧ offs b' (plc r α c t l').1 < 0) ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1

/-- **`l'` has left the service**: beside every robot a follower of its half rests at `Ξ`; every follower is, with its target, between `Ξ` and its row, and all but at most one rest at `Ξ` or on their rows. -/
structure CallRayWane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop where
  gone : CallRayGone r α c b' Ξ l' t
  pair : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c t k).2 = Ξ ∧ (tgt r α c t k).2 = Ξ
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (rowOf w.1.col Ξ g ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Ξ) ∧ rowOf w.1.col Ξ g ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ Ξ
  one : ∃ g, ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → (tgt r α c t f).2 = (plc r α c t f).2 ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)

/-- **`l'` is about to leave, and did it rest where it is, the state would be a service in order**; beside every robot a follower of its half is at `Ξ`. -/
structure CallRayHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (t : ℕ) : Prop where
  exit : CallRayExit r α c b' Ξ l' t
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (plc r α c t l')) Ξ
  pair : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c t k).2 = Ξ

/-- **The leader `l` goes to the signal point for `g`**: as `AfterCallWalk` of task 7908, but the followers of the half of `l'` are at `Ξ` or on their rows, beside every robot one of them at `Ξ`; and `l'` stays, or is about to leave. -/
structure CallRayWalk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)
  wait : Mate r α c b g ∧ (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2
  near : ∀ k, Mate r α c b k → |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b| → (plc r α c t k).2 = rowOf w.1.col Ξ k
  pair : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c t k).2 = Ξ
  side : CallRayStay r α c b' Ξ l' t ∨ CallRayExit r α c b' Ξ l' t
  way : ∃ s, (0 ≤ s ∧ s ≤ 1) ∧ plc r α c t l = onWay b Ξ (AfterCallPoint r α c b Ξ g) s ∧ tgt r α c t l = AfterCallPoint r α c b Ξ g

/-! ## 3. The leader `l'` alone -/

/-- The next state, if the followers of the half keep their targets and no target rises over the place. -/
theorem CallRayNest.next (D : Duo r α c e b b' l l') (M : CallRayNest r α c b' Ξ f t) (st : ∀ k, Mate r α c b' k → (tgt r α c (t + 1) k).2 = Ξ)
    (dn : ∀ k, Inner w.1.n (plc r α c 0 k).1 → (tgt r α c (t + 1) k).2 = (tgt r α c t k).2 ∨ (tgt r α c (t + 1) k).2 ≤ (plc r α c (t + 1) k).2) : CallRayNest r α c b' Ξ f (t + 1) := by
  obtain ⟨h1, h2, h3, q, hq, q1, q2⟩ := M
  have q3 : (plc r α c (t + 1) q).2 < Ξ - 13 / 12 := plc_mix D (P := (· < Ξ - 13 / 12)) (fun x y γ g0 g1 h1 h2 => SevenLastBadInside.mix_lt g0 g1 h1 h2) q1 q2
  refine ⟨h1, h2, fun k hk => ⟨plc_mix D (P := (· = Ξ)) (fun x y γ _ _ hx hy => by show x + γ * (y - x) = _; rw [hx, hy]; ring) (h3 k hk).1 (h3 k hk).2, st k hk⟩, q, hq, q3, ?_⟩
  rcases dn q hq with h | h
  · rw [h]; exact q2
  · linarith

/-- Where a leader that stays or is about to leave is: on top, or on the ray of its nearest follower. -/
theorem callRay_place (L : CallRayStay r α c b' Ξ l' t ∨ CallRayExit r α c b' Ξ l' t) : plc r α c t l' = (b', Ξ) ∨
    ∃ f s, CallRayNest r α c b' Ξ f t ∧ (0 < s ∧ s < 1) ∧ plc r α c t l' = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s := by
  rcases L with (h | ⟨f, s, s', M, ⟨h1, h2, h3⟩, h4, -⟩) | (h | ⟨f, s, M, h1, h2, -⟩)
  · exact .inl h.1
  · rcases h1.eq_or_lt with rfl | h1
    · exact .inl (by rw [h4, onWay_zero])
    · exact .inr ⟨f, s, M, ⟨h1, by linarith⟩, h4⟩
  · exact .inl h.1
  · exact .inr ⟨f, s, M, h1, h2⟩

/-- Such a leader is not outside, not above `Ξ`, and on no signal point of the level `Ξ`. -/
theorem callRay_mute (D : Duo r α c e b b' l l') (L : CallRayStay r α c b' Ξ l' t ∨ CallRayExit r α c b' Ξ l' t) :
    (offs b' (plc r α c t l').1 ≤ 0 ∧ (plc r α c t l').2 ≤ Ξ) ∧ ∀ f, Mate r α c b' f → plc r α c t l' ≠ signalFor w.1.col (plc r α c t) b' Ξ f := by
  have key : ∀ f, Mate r α c b' f → (offs b' (signalFor w.1.col (plc r α c t) b' Ξ f).1) ^ 2 + (Ξ - (signalFor w.1.col (plc r α c t) b' Ξ f).2) ^ 2 = 1 / 9 := fun f hf => by
    have := (afterCall_point (Ξ := Ξ) D.symm hf).2.2.2
    unfold AfterCallPoint at this
    unfold signalFor
    rwa [D.column t hf.1]
  rcases callRay_place L with h | ⟨f, s, M, ⟨s0, s1⟩, h⟩
  · rw [h]
    refine ⟨⟨(SevenOver.offs_self b').le, le_rfl⟩, fun f hf h1 => ?_⟩
    have h2 := key f hf
    rw [← h1] at h2
    have h2 : (offs b' b') ^ 2 + (Ξ - Ξ) ^ 2 = 1 / 9 := h2
    rw [SevenOver.offs_self] at h2; norm_num at h2
  · obtain ⟨p1, p2, -, p4⟩ := afterCall_point (Ξ := Ξ) D.symm M.mate
    have e1 : offs b' (plc r α c t l').1 = s * offs b' (AfterCallPoint r α c b' Ξ f).1 := by rw [h, parted_offs_ray D.b0']
    have e2 : (plc r α c t l').2 = Ξ + s * ((AfterCallPoint r α c b' Ξ f).2 - Ξ) := by rw [h]; rfl
    refine ⟨⟨by rw [e1]; nlinarith, by rw [e2]; nlinarith⟩, fun f' hf h1 => ?_⟩
    have h2 := key f' hf
    rw [← h1, e1, e2] at h2
    have h3 : s ^ 2 * (1 / 9) = 1 / 9 := by linear_combination h2 - s ^ 2 * p4
    nlinarith

theorem callRay_under {q : ℝ × ℝ} (h1 : 0 ≤ offs b' q.1) (h2 : q.2 < Ξ) : UnderLine b' Ξ q :=
  ⟨h1, by have : 0 ≤ min (offs b' q.1) (2 / 5) := le_min h1 (by norm_num); linarith⟩

/-- **The leader leaves**: from `CallRayExit` a move of positive length ends in `CallRayGone`. -/
theorem callRay_leave (D : Duo r α c e b b' l l') (E : CallRayExit r α c b' Ξ l' t) (nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f v) {γ : ℝ} (g0 : 0 < γ) (g1 : γ ≤ 1)
    (e1 : plc r α c v l' = partWay (plc r α c t l') (tgt r α c t l') γ) (e2 : tgt r α c v l' = tgt r α c t l') : CallRayGone r α c b' Ξ l' v := by
  rcases E with ⟨h1, h2⟩ | ⟨f, s, M, ⟨s0, s1⟩, h1, h2, h3⟩
  · refine .inl ⟨?_, by rw [e2]; exact h2⟩
    rw [e1, h1]
    refine .mix D.b0' ?_ h2 g0 g1
    show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
    rw [SevenOver.offs_self]; norm_num
  · obtain ⟨p1, p2, -, -⟩ := afterCall_point (Ξ := Ξ) D.symm M.mate
    have o1 : offs b' (plc r α c t l').1 = s * offs b' (AfterCallPoint r α c b' Ξ f).1 := by rw [h1, parted_offs_ray D.b0']
    have y1 : (plc r α c t l').2 = Ξ + s * ((AfterCallPoint r α c b' Ξ f).2 - Ξ) := by rw [h1]; rfl
    have o2 : offs b' (plc r α c v l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have y2 : (plc r α c v l').2 = (plc r α c t l').2 := by rw [e1, SevenOver.part_snd, h2]; ring
    have o3 : offs b' (plc r α c v l').1 ≤ offs b' (tgt r α c t l').1 := by rw [o2]; exact mix_le g0.le g1 h3.le le_rfl
    have o4 : offs b' (plc r α c t l').1 < offs b' (plc r α c v l').1 := by rw [o2]; nlinarith
    rcases lt_or_ge (offs b' (plc r α c v l').1) 0 with h | h
    · exact .inr ⟨f, s, nx f M, ⟨s0, s1⟩, ⟨by rw [y2, y1], by rw [e2, y2, h2]⟩, ⟨by rw [← o1]; exact o4, h⟩, by rw [e2]; exact o3⟩
    · have low : (plc r α c t l').2 < Ξ := by rw [y1]; nlinarith
      exact .inl ⟨callRay_under h (by rw [y2]; exact low), by rw [e2]; exact callRay_under (h.trans o3) (by rw [h2]; exact low)⟩

/-- **A look without a good view of a leader strictly inside**, at most `1/3` under `Ξ`, when some follower is more than `13/12` under `Ξ`: it keeps its height and does not go inwards. -/
theorem callRay_flat (D : Duo r α c e b b' l l') (hl : r.Looks t l') (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') (M : CallRayNest r α c b' Ξ f t)
    (neg : offs b' (plc r α c t l').1 < 0) (low : Ξ - 1 / 3 ≤ (plc r α c t l').2) :
    (tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  obtain ⟨q, hq, q1, -⟩ := M.low
  exact parted_side_look D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hB.1 hB.2 (by linarith) (D.inner t hq) (by linarith)

/-- **A look without a good view of a leader that is on top or on the ray**: it stays, or it is about to leave. -/
theorem callRay_look (D : Duo r α c e b b' l l') (hl : r.Looks t l') (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (L : CallRayStay r α c b' Ξ l' t ∨ CallRayExit r α c b' Ξ l' t) (nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f (t + 1)) :
    CallRayStay r α c b' Ξ l' (t + 1) ∨ CallRayExit r α c b' Ξ l' (t + 1) := by
  have e1 : plc r α c (t + 1) l' = plc r α c t l' := by rw [(D.look hl).2.1]
  rcases callRay_place L with h | ⟨f, s, M, ⟨s0, s1⟩, h⟩
  · obtain ⟨h1, h2⟩ := D.bad_mono hl hB
    rw [h] at h1 h2
    have h1 : min (2 / 5) (offs b' b') ≤ _ := h1
    have h2 : _ ≤ Ξ := h2
    rw [SevenOver.offs_self, min_eq_right (by norm_num)] at h1
    by_cases h3 : (tgt r α c (t + 1) l').2 < Ξ + min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) / 4
    · exact .inr (.inl ⟨by rw [e1, h], h1, h3⟩)
    refine .inl (.inl ⟨by rw [e1, h], ?_⟩)
    have h4 : (0 : ℝ) ≤ min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) := le_min h1 (by norm_num)
    have h5 : min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) = 0 := by linarith [not_lt.1 h3]
    have h6 : offs b' (tgt r α c (t + 1) l').1 = 0 := by
      rcases min_choice (offs b' (tgt r α c (t + 1) l').1) (2 / 5) with h | h <;> rw [h] at h5
      · exact h5
      · norm_num at h5
    exact Prod.ext (SevenReturns.offs_inj D.b0' (by rw [h6, SevenOver.offs_self])) (by show _ = Ξ; linarith [not_lt.1 h3])
  · obtain ⟨p1, p2, p3, -⟩ := afterCall_point (Ξ := Ξ) D.symm M.mate
    have o1 : offs b' (plc r α c t l').1 = s * offs b' (AfterCallPoint r α c b' Ξ f).1 := by rw [h, parted_offs_ray D.b0']
    have y1 : (plc r α c t l').2 = Ξ + s * ((AfterCallPoint r α c b' Ξ f).2 - Ξ) := by rw [h]; rfl
    obtain ⟨h1, h2⟩ := callRay_flat D hl hB M (by rw [o1]; nlinarith) (by rw [y1]; nlinarith)
    rcases h2.eq_or_lt with h2 | h2
    · refine .inl (.inr ⟨f, s, s, nx f M, ⟨s0.le, le_rfl, s1⟩, by rw [e1, h], ?_⟩)
      rw [← h]; exact Prod.ext (SevenReturns.offs_inj D.b0' h2.symm) h1
    · exact .inr (.inr ⟨f, s, nx f M, ⟨s0, s1⟩, by rw [e1, h], by rw [e1, h1], by rw [e1]; exact h2⟩)

/-- A move, or a look of one robot. -/
theorem callRay_event (D : Duo r α c e b b' l l') (t : ℕ) (i : Fin w.1.n) : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ := by
  rcases D.one t i with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · exact ⟨γ, g0, g1, e1⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [e1]; unfold partWay; simp⟩

/-! ## 4. After `l'` has left -/

/-- **After `l'` has left** there is no home line, `l'` has no good view, and every follower that looks stays. -/
theorem CallRayWane.quiet (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : CallRayWane r α c b' Ξ l' t) :
    ((¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → tgt r α c (t + 1) k = tgt r α c t k := by
  have D := Op.duo
  obtain ⟨k₁, -, mk₁, k₁Ξ, -⟩ := M.pair l
  obtain ⟨k₂, ne, mk₂, k₂Ξ, -⟩ := M.pair k₁
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H', h1, h2, -⟩
    obtain rfl : H' = Ξ := (h1 k₁ (mk₁.at D t).1).symm.trans k₁Ξ
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2 b' l' (D.lead' t)
    rcases M.gone with ⟨h, -⟩ | ⟨f, s, -, -, -, ⟨-, h⟩, -⟩
    · have h6 := h.2
      rw [h5, min_eq_left h4] at h6
      exact lt_irrefl _ h6
    · linarith
  have done : Blind r α c t → ((¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → tgt r α c (t + 1) k = tgt r α c t k :=
    fun hB => ⟨⟨hH, hB.not_snd D l'⟩, fun k hk => hB.stay Op ht hH (D.inner t hk)⟩
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · exact done (.inl out)
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have at_ : ∀ i, ∃ k, k ≠ i ∧ Foll w.1.n (plc r α c t k).1 ∧ (plc r α c t k).2 = Ξ := fun i => by
    obtain ⟨k, ki, hk, kΞ, -⟩ := M.pair i
    exact ⟨k, ki, (hk.at D t).1.foll, kΞ⟩
  have top : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ Ξ := fun f hf => (M.band f (inn hf)).1.2
  have last : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ a → rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a := fun f hf h => C.last f ⟨inn hf, h⟩
  have kin : ∃ h h', ((Foll w.1.n (plc r α c t h).1 ∧ w.1.col h = a) ∧ Foll w.1.n (plc r α c t h').1 ∧ w.1.col h' = a) ∧ h ≠ h' := by
    obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.kin
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩
  have hues : ∃ f f', ((Foll w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ a) ∧ Foll w.1.n (plc r α c t f').1 ∧ w.1.col f' ≠ a) ∧ w.1.col f ≠ w.1.col f' := by
    obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩
  obtain ⟨g, hg⟩ := M.one
  rcases M.gone with ⟨h, -⟩ | ⟨f, s, N, ⟨s0, s1⟩, ⟨y1, -⟩, ⟨o1, neg⟩, -⟩
  · exact done (.inr (shut_under (a := a) tm D.even (D.lead' t) h at_ top ⟨g, fun f hf fg => (hg f (inn hf) fg).2⟩ last kin hues))
  -- `l'` is strictly inside, beside the ray
  have hf := N.mate.at D t
  have eP : signalFor w.1.col (plc r α c t) b' Ξ f = AfterCallPoint r α c b' Ξ f := by unfold AfterCallPoint signalFor; rw [D.column t N.mate.1]
  obtain ⟨p1, p2, p3, p4⟩ := afterCall_point (Ξ := Ξ) D.symm N.mate
  have mt : ∀ {k}, Foll w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → Mate r α c b' k := fun hk ok => Mate.of D ⟨inner_of tm hk, ok⟩
  obtain ⟨k, kf, mk, kΞ, -⟩ := M.pair f
  have hk := mk.at D t
  have shut : ∀ {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}, (∀ j, cc j ∈ palette w.1.col) → cc f = w.1.col f → ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun hc cf hI =>
    callRay_shut tm D.even (D.lead' t) hc hI ⟨hf.1.foll, hf.2⟩ (fun k h1 h2 => (N.all k (mt h1 h2)).1)
      (fun k h1 h2 => by rw [D.column t N.mate.1, D.column t (mt h1 h2).1]; exact N.near k (mt h1 h2)) ⟨hk.1.foll, hk.2⟩ kf cf s0 (by rw [eP]; exact y1) (by rw [eP]; exact o1) neg
  have fin : ∀ {i : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}, (∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) →
      ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun {i cc V X} cf hF => by
    refine afterCall_no_rows (a := a) (g := g) (Ξ := Ξ) (i := i) (Y := X + V) at_ top (fun f hf fg => (hg f (inn hf) fg).2) last kin hues fun f hf h => ?_
    have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]
  have fl : f ≠ l' := fun h => hf.1 b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  refine ⟨⟨hH, ?_⟩, fun i hi => ?_⟩
  · rintro ⟨d, hd, -, X, h⟩
    rw [← shown_eq] at h
    rcases h with h | h
    · exact shut (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (ite_eq_right fl) h
    · exact fin (i := l') (fun f hf _ => ite_eq_right hf) h
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  have hW := Op.no_wait ht
  rcases SevenLastBadInside.gate tm hW hH hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  rcases hS with hS | hS
  swap
  · exact (fin cf hS).elim
  by_cases fi : f = i
  swap
  · exact (shut hc (cf f fi hf.1.foll) hS).elim
  subst fi
  rcases SevenSeenService.foll_look tm hW hH hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, e1, h2, -⟩
  · exact h
  · rw [home b' l' (D.lead' t), SevenOver.offs_self] at neg
    exact (lt_irrefl _ neg).elim
  exfalso
  obtain rfl := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) o hf.2
  obtain rfl := tm.lead_one hp (D.lead' t)
  obtain ⟨-, q2, q3, q4⟩ := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hi'.foll) o hi'.foll k1 k2
  rw [← e1] at q2 q3 q4
  have low : (plc r α c t p).2 < Ξ := by rw [y1]; nlinarith
  have eY : Y = Ξ := by
    rcases h2 k hk.1.foll hk.2 kf with h | h
    · rw [← h, kΞ]
    · have h3 := row_below (col := w.1.col) Y (w.1.col k) (mem_palette _ _)
      have h4 : (plc r α c t k).2 = row Y (rk (palette w.1.col) (w.1.col k)) := h
      rw [← h4, kΞ] at h3
      linarith
  rw [eY, y1] at q4
  have h5 : (offs β (plc r α c t p).1) ^ 2 < (s * offs β (AfterCallPoint r α c β Ξ f).1) ^ 2 := by nlinarith
  have h6 : s ^ 2 * (1 / 9) > 1 / 9 := by rw [← p4]; nlinarith
  nlinarith

/-- One event. -/
theorem CallRayWane.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : CallRayWane r α c b' Ξ l' t) : CallRayWane r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  obtain ⟨hB, keep⟩ := M.quiet Op ht C
  have go := callRay_event D t
  have still : ∀ {k}, Mate r α c b' k → (plc r α c t k).2 = Ξ → (tgt r α c t k).2 = Ξ → (plc r α c (t + 1) k).2 = Ξ := fun {k} _ h1 h2 => by
    obtain ⟨γ, -, -, h⟩ := go k
    rw [h, SevenOver.part_snd, h1, h2]; ring
  refine ⟨?_, fun i => ?_, fun g hg => ?_, ?_⟩
  · rcases M.gone with ⟨u1, u2⟩ | ⟨f, s, N, ⟨s0, s1⟩, ⟨y1, y2⟩, ⟨o1, neg⟩, o2⟩
    · left
      rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine ⟨?_, u2⟩
        rcases g0.eq_or_lt with rfl | g0
        · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]; exact u1
        · exact .mix D.b0' u1.weak u2 g0 g1
      · have h := D.bad_mono hl hB
        rw [e1]
        exact ⟨u1, u1.sink h.1 h.2⟩
    · obtain ⟨p1, p2, p3, -⟩ := afterCall_point (Ξ := Ξ) D.symm N.mate
      have N' : CallRayNest r α c b' Ξ f (t + 1) := N.next D (fun k hk => by rw [keep k hk.1]; exact (N.all k hk).2) fun k hk => .inl (by rw [keep k hk])
      have low : (plc r α c t l').2 < Ξ := by rw [y1]; nlinarith
      rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have o3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
        have y3 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [e1, SevenOver.part_snd, y2]; ring
        have o4 : offs b' (plc r α c t l').1 ≤ offs b' (plc r α c (t + 1) l').1 := by rw [o3]; exact mix_ge g0 g1 le_rfl o2
        have o5 : offs b' (plc r α c (t + 1) l').1 ≤ offs b' (tgt r α c t l').1 := by rw [o3]; exact mix_le g0 g1 o2 le_rfl
        rcases lt_or_ge (offs b' (plc r α c (t + 1) l').1) 0 with h | h
        · exact .inr ⟨f, s, N', ⟨s0, s1⟩, ⟨by rw [y3, y1], by rw [e2, y3, y2]⟩, ⟨o1.trans_le o4, h⟩, by rw [e2]; exact o5⟩
        · exact .inl ⟨callRay_under h (by rw [y3]; exact low), by rw [e2]; exact callRay_under (h.trans o5) (by rw [y2]; exact low)⟩
      · obtain ⟨h1, h2⟩ := callRay_flat D hl hB N neg (by rw [y1]; nlinarith)
        rw [CallRayGone, e1]
        exact .inr ⟨f, s, N', ⟨s0, s1⟩, ⟨y1, h1⟩, ⟨o1, neg⟩, h2⟩
  · obtain ⟨k, ki, hk, h1, h2⟩ := M.pair i
    exact ⟨k, ki, hk, still hk h1 h2, by rw [keep k hk.1]; exact h2⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    obtain ⟨γ, g0, g1, h5⟩ := go g
    rw [h5, SevenOver.part_snd, keep g hg]
    exact ⟨⟨mix_ge g0 g1 h1 h3, mix_le g0 g1 h2 h4⟩, h3, h4⟩
  · obtain ⟨g, hg⟩ := M.one
    refine ⟨g, fun f hf fg => ?_⟩
    obtain ⟨h1, h2⟩ := hg f hf fg
    obtain ⟨γ, -, -, h3⟩ := go f
    rw [h3, SevenOver.part_snd, keep f hf, h1, sub_self, mul_zero, add_zero]; exact ⟨rfl, h2⟩

theorem CallRayGone.low (D : Duo r α c e b b' l l') (G : CallRayGone r α c b' Ξ l' t) : (plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10 := by
  rcases G with ⟨h1, h2⟩ | ⟨f, s, N, ⟨s0, -⟩, ⟨y1, y2⟩, -⟩
  · exact ⟨by linarith [h1.2, min_le_right (offs b' (plc r α c t l').1) (2 / 5)], by linarith [h2.2, min_le_right (offs b' (tgt r α c t l').1) (2 / 5)]⟩
  · have p2 := (afterCall_point (Ξ := Ξ) D.symm N.mate).2.1
    have : (plc r α c t l').2 ≤ Ξ := by rw [y1]; nlinarith
    rw [y2]; exact ⟨by linarith, by linarith⟩

/-- **After `l'` has left** the start is over in time. -/
theorem CallRayWane.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : CallRayWane r α c b' Ξ l' s) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k, -, hk, k1, k2⟩ := M.pair l
  have run : ∀ t, s ≤ t → t ≤ T → CallRayWane r α c b' Ξ l' t ∧ (plc r α c t k).2 = Ξ ∧ (tgt r α c t k).2 = Ξ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨M, k1, k2⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨γ, -, -, h⟩ := callRay_event D t k
      exact ⟨h1.next Op (by omega) C, by rw [h, SevenOver.part_snd, h2, h3]; ring, by rw [(h1.quiet Op (by omega) C).2 k hk.1]; exact h3⟩
  have L := M.gone.low D
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D Op.frame hH hN hJ hk.1
    ⟨fun τ h1 h2 => ((run τ h1 h2).1.quiet Op h2 C).1.1, fun τ h1 h2 => ((run τ h1 h2).1.quiet Op h2 C).1.2,
      fun τ h1 h2 i hi => by
        have h3 := ((run τ h1 h2).1.band i (D.inner 0 hi)).1.1
        have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
        have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        linarith,
      fun τ h1 h2 => (run τ h1 h2).2⟩
    ⟨by linarith [L.1, hH.1], by linarith [L.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-! ## 5. While `l'` is about to leave -/

theorem CallRayExit.ne (E : CallRayExit r α c b' Ξ l' t) : tgt r α c t l' ≠ plc r α c t l' := fun h => by
  rcases E with ⟨h1, h2⟩ | ⟨-, -, -, -, -, -, h2⟩
  · rw [h, h1] at h2; exact not_underLine_top h2
  · rw [h] at h2; exact lt_irrefl _ h2

/-- The leader waits: place and target are the same at `v`. -/
theorem CallRayExit.hold (E : CallRayExit r α c b' Ξ l' t) (nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f v) (e1 : plc r α c v l' = plc r α c t l')
    (e2 : tgt r α c v l' = tgt r α c t l') : CallRayExit r α c b' Ξ l' v := by
  rcases E with h | ⟨f, s, M, h⟩
  · left; rw [e1, e2]; exact h
  · right; refine ⟨f, s, nx f M, ?_⟩; rw [e1, e2]; exact h

/-- **One event while `l'` is about to leave**: the service goes on, or `l'` has left. -/
theorem CallRayHeld.next (D : Duo r α c e b b' l l') (L : CallRayHeld r α c b' Ξ e l' t) : CallRayHeld r α c b' Ξ e l' (t + 1) ∨ CallRayWane r α c b' Ξ l' (t + 1) := by
  obtain ⟨E, tm, hC, pair⟩ := L
  have mute := (callRay_mute D (.inr E)).2
  have fl : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → f ≠ l' := fun h h' => D.inner t h b' (D.lead' t).1 (h' ▸ (D.lead' t).2)
  have mt : ∀ {k}, Foll w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → Mate r α c b' k := fun hk ok => Mate.of D ⟨inner_of tm hk, ok⟩
  obtain ⟨k, -, hk, kΞ⟩ := pair l
  have still : ∀ {y : Fin w.1.n → ℝ × ℝ}, Service.InOrder w.1.col (plc r α c t) y Ξ → ∀ g, Mate r α c b' g → y g = plc r α c t g := fun hC g hg =>
    callRay_mate tm (serve_of_order hC (hk.at D t).1.foll kΞ) (D.lead' t) (fun f h1 h2 => mute f (mt h1 h2)) (hg.at D t).1.foll (hg.at D t).2
  have rest : ∀ g, Mate r α c b' g → tgt r α c t g = plc r α c t g := fun g hg => by
    have := still hC g hg
    rwa [Function.update_of_ne (fl hg.1)] at this
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have il' : i ≠ l' := fun h => E.ne (by rw [← h]; exact q1)
    have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    have ho := SevenLastHeld.order_look tm hC q3 (by rw [Function.update_of_ne il']; exact q1)
    have ex : Function.update (Function.update (tgt r α c t) l' (plc r α c t l')) i (tgt r α c (t + 1) i) = Function.update (tgt r α c (t + 1)) l' (plc r α c t l') := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_of_ne il']
      rw [Function.update_of_ne hj]
      by_cases hj' : j = l'
      · rw [hj', Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj', Function.update_of_ne hj', oth j hj]
    rw [ex] at ho
    have nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f (t + 1) := fun f M => M.next D (fun j hj => by
        have := still ho j hj
        rw [Function.update_of_ne (fl hj.1)] at this
        rw [this]; exact (M.all j hj).1) fun j hj => .inr (by
        have h := ((serve_of_order ho (hk.at D t).1.foll kΞ).foll j (D.inner t hj).foll).2
        rw [Function.update_of_ne (fl hj)] at h
        rw [q2]
        rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h)
    exact .inl ⟨E.hold nx (by rw [q2]) (oth l' il'.symm), by rw [q2]; exact tm, by rw [q2]; exact ho, by rw [q2]; exact pair⟩
  -- a move
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f (t + 1) := fun f M => M.next D (fun j hj => by rw [e2]; exact (M.all j hj).2) fun j _ => .inl (by rw [e2])
  have pair' : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c (t + 1) k).2 = Ξ := fun i => by
    obtain ⟨k, ki, hk, h⟩ := pair i
    exact ⟨k, ki, hk, by rw [e1, rest k hk, mix_self]; exact h⟩
  have hs := Service.inOrder_stop tm hC (s := fun i => if i = l' then 0 else β i) (fun i => by
    by_cases hi : i = l'
    · simp [hi]
    · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
  have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) l' (plc r α c t l') j) ((fun i => if i = l' then (0 : ℝ) else β i) j)) =
      Function.update (plc r α c (t + 1)) l' (plc r α c t l') := by
    funext j
    by_cases hj : j = l'
    · rw [hj, Function.update_self, Function.update_self, mix_self]
    · simp only [ite_eq_right hj]
      rw [Function.update_of_ne hj, Function.update_of_ne hj, e1]
  rw [ex, ← funext e2] at hs
  rcases (b0 l').eq_or_lt with hz | hz
  · have hp' : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1, ← hz]; unfold partWay; simp
    rw [← hp', Function.update_eq_self] at hs
    exact .inl ⟨E.hold nx hp' (e2 l'), hs.1, hs.2, pair'⟩
  -- `l'` has left
  obtain ⟨tm', hC'⟩ := hs
  have pf : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Function.update (plc r α c (t + 1)) l' (plc r α c t l') f = plc r α c (t + 1) f ∧
      Function.update (tgt r α c (t + 1)) l' (plc r α c t l') f = tgt r α c (t + 1) f := fun h => ⟨Function.update_of_ne (fl h) _ _, Function.update_of_ne (fl h) _ _⟩
  have ff : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Foll w.1.n (Function.update (plc r α c (t + 1)) l' (plc r α c t l') f).1 := fun h => by
    rw [(pf h).1]; exact (D.inner (t + 1) h).foll
  obtain ⟨k', -, hk', kΞ'⟩ := pair' l
  have S' := serve_of_order hC' (ff hk'.1) (by rw [(pf hk'.1).1]; exact kΞ')
  have two : ∀ β p, Leads (Function.update (plc r α c (t + 1)) l' (plc r α c t l')) β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
    rintro β p ⟨h1, h2⟩
    by_cases h : p = l'
    · rw [h, Function.update_self] at h2
      exact .inr ⟨wide_unique D.n5 h1 (D.lead' 0).1 h2 (D.lead' t).2, h⟩
    · rw [Function.update_of_ne h] at h2
      exact D.third ⟨h1, h2⟩
  have mute' : ∀ f, Foll w.1.n (Function.update (plc r α c (t + 1)) l' (plc r α c t l') f).1 → Own b' (Function.update (plc r α c (t + 1)) l' (plc r α c t l') f).1 →
      Function.update (plc r α c (t + 1)) l' (plc r α c t l') l' ≠ signalFor w.1.col (Function.update (plc r α c (t + 1)) l' (plc r α c t l')) b' Ξ f := fun f h1 h2 => by
    have fl' : f ≠ l' := fun h => by
      rw [h, Function.update_self] at h1
      exact tm.not_foll (D.lead' t) h1
    have h3 := inner_of tm' h1
    rw [Function.update_of_ne fl'] at h2 h3
    have hf : Mate r α c b' f := Mate.of D ⟨h3, h2⟩
    have := mute f hf
    rw [Function.update_self]
    unfold signalFor at this ⊢
    rwa [Function.update_of_ne fl', D.column (t + 1) hf.1, ← D.column t hf.1]
  obtain ⟨g, hg⟩ := callRay_one tm' S' mute' two
  refine .inr ⟨callRay_leave D E nx hz (b1 l') (e1 l') (e2 l'), fun i => ?_, fun g hg => ?_, g, fun f hf fg => ?_⟩
  · obtain ⟨k, ki, hk, h⟩ := pair i
    exact ⟨k, ki, hk, by rw [e1, rest k hk, mix_self]; exact h, by rw [e2, rest k hk]; exact h⟩
  · have h := serve_band S' (ff hg)
    rwa [(pf hg).1, (pf hg).2] at h
  · have h := hg f (ff hf) fg
    rw [(pf hf).1, (pf hf).2] at h
    exact ⟨congrArg Prod.snd h.1, h.2⟩

/-- **From a service that `l'` is about to leave the start is over in time.** -/
theorem CallRayHeld.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (L : CallRayHeld r α c b' Ξ e l' s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  have run : ∀ t, s ≤ t → t ≤ T → CallRayHeld r α c b' Ξ e l' t ∨ CallRayWane r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl L
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next D
      · exact .inr (h.next Op (by omega) C)
  rcases run v v1 (by omega) with h | h
  · exact h.exit.ne (D.look v3).1
  · exact h.ends Op hH hN hJ C (epochs_earlier (by omega) hE)

/-! ## 6. While `l` is on its way to the signal point for `g` -/

theorem CallRayWalk.inside (D : Duo r α c e b b' l l') (W : CallRayWalk r α c b b' Ξ l l' g t) : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨s, ⟨s0, -⟩, h, -⟩ := W.way
    rw [h, parted_offs_ray D.b0]
    exact mul_nonpos_of_nonneg_of_nonpos s0 (afterCall_point D W.wait.1).1.le
  · exact (callRay_mute D W.side).1.1

theorem CallRayWalk.team (D : Duo r α c e b b' l l') (W : CallRayWalk r α c b b' Ξ l l' g t) : Team (plc r α c t) w.1.col e := team_le D (W.inside D)

/-- **No service fits before `l` stands on the point**, if the shown colour of `g` is right. -/
theorem CallRayWalk.shut (D : Duo r α c e b b' l l') (W : CallRayWalk r α c b b' Ξ l l' g t) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}
    (cg : cc g = w.1.col g) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun hI => by
  have tm := W.team D
  obtain ⟨k, -, hk, kΞ⟩ := W.pair l
  have a1 := foll_le (hk.at D t).1.foll (.inl hI)
  have a2 : X - 1 / 3 ≤ (plc r α c t l').2 - V := reach_ge (hI.2.2 b' (D.lead' t).1 _ (Shown.mem l') (D.lead' t).2)
  have a3 := (callRay_mute D W.side).1.2
  have hg := W.wait.1.at D t
  rcases svc_any tm (D.lead t) hg.1.foll hg.2 hI with h | h | ⟨-, h⟩
  · linarith [W.wait.2.1.2]
  · rw [cg] at h
    have h : (plc r α c t g).2 = X + V - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := h
    have h2 : Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) + 1 / 2 < (plc r α c t g).2 := W.wait.2.1.1
    linarith
  · rw [cg, D.column t W.wait.1.1] at h
    obtain ⟨s, -, e3, -⟩ := W.way
    have p1 := (afterCall_point (Ξ := Ξ) D W.wait.1).1
    have h1 : offs b (plc r α c t l).1 = offs b (AfterCallPoint r α c b Ξ g).1 := by rw [h]; rfl
    rw [e3, parted_offs_ray D.b0] at h1
    have s1 : s = 1 := by
      have : (s - 1) * offs b (AfterCallPoint r α c b Ξ g).1 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    exact short (by rw [e3, s1, onWay_one])

theorem CallRayWalk.le (W : CallRayWalk r α c b b' Ξ l l' g t) {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) : (plc r α c t f).2 ≤ Ξ := by
  by_cases fg : f = g
  · rw [fg]; exact W.wait.2.1.2.le
  · rcases (W.rest f hf fg).2 with h | h
    · exact h.le
    · linarith [rowOf_le w.1.col Ξ f]

/-- No rows fit then. -/
theorem CallRayWalk.no_rows (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) {i : Fin w.1.n} {Y : ℝ}
    (h : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → |(plc r α c t f).2 - (Y - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  have tm := W.team D
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  refine afterCall_no_rows (a := a) (g := g) (Ξ := Ξ) (fun i => ?_) (fun f hf => W.le (inn hf)) (fun f hf fg => (W.rest f (inn hf) fg).2) (fun f hf h => C.last f ⟨inn hf, h⟩) ?_ ?_ h
  · obtain ⟨k, ki, hk, kΞ⟩ := W.pair i
    exact ⟨k, ki, (hk.at D t).1.foll, kΞ⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.kin
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩

/-- No final phase fits then. -/
theorem CallRayWalk.no_final (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) {i : Fin w.1.n}
    {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ} (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) :
    ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun hF => by
  refine W.no_rows (i := i) (Y := X + V) D C fun f hf h => ?_
  have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
  rw [cf f hf h] at h1
  rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]

/-- **Before `l` stands on the point** there is no homecoming, and no leader has a good view. -/
theorem CallRayWalk.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have hg := (W.wait.1.at D t).1
  constructor
  · rintro ⟨H', h1, -⟩
    obtain ⟨k, -, hk, kΞ⟩ := W.pair l
    linarith [h1 g hg, h1 k (hk.at D t).1, W.wait.2.1.2]
  · rintro β p hp ⟨d, hd, -, X, h⟩
    rw [← shown_eq] at h
    rcases h with h | h
    · exact W.shut D short (ite_eq_right fun h' : g = p => hg β hp.1 (h' ▸ hp.2)) h
    · exact W.no_final (i := p) D C (fun f hf _ => ite_eq_right hf) h

/-- **Such a state is not over**, so `CallRayWalk.ends` takes out states that are not over already. -/
theorem CallRayWalk.not_over (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) :
    ¬ Over r α c t := by
  obtain ⟨hH, hS⟩ := W.blind D C short
  rintro (h | h | ⟨H', h1, -⟩)
  · have k := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero] at k
    refine hS b l (D.lead t) ⟨w.1.col l, mem_palette _ _, ?_⟩
    have e : (fun j => (plc r α c t j, if j = l then w.1.col l else w.1.col j)) = fun j => (plc r α c t j, w.1.col j) := by
      funext j; split_ifs with hj
      · rw [hj]
      · rfl
    rw [e]; exact k
  · have k : offs b' (plc r α c t l').1 = 2 / 5 := (h b' l' (D.lead' t)).1.1
    linarith [(callRay_mute D W.side).1.1]
  · exact hH (SevenMixed.home_x.1 ⟨H', h1⟩)

/-- **Before `l` stands on the point every follower keeps its target.** -/
theorem CallRayWalk.foll (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t)
    (two : ∃ k, Mate r α c b k ∧ k ≠ g) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  have tm := W.team D
  have hW := Op.no_wait ht
  have hB := (W.blind D C short).1
  rcases SevenLastBadInside.gate tm hW hB hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  rcases hS with hS | hS
  swap
  · exact (W.no_final D C cf hS).elim
  have hg := W.wait.1.at D t
  by_cases ig : i = g
  swap
  · exact (W.shut D short (cf g (Ne.symm ig) hg.1.foll) hS).elim
  subst ig
  rcases SevenSeenService.foll_look tm hW hB hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, e1, h2, -⟩
  · exact h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X', V, -⟩
    · exact h
    · exact (W.no_rows (i := i) (Y := X') D C fun f hf h => (V.others f hf h).1).elim
  exfalso
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) o hg.2
  obtain rfl := tm.lead_one hp (D.lead t)
  have XY := partedCalls_level tm D.even hp hc hS ⟨hi'.foll, o⟩ k1 k2 e1
  have hX : Ξ ≤ X + (plc r α c t i).2 := by
    obtain ⟨z, -, hz, zΞ⟩ := W.pair p
    linarith [foll_le (hz.at D t).1.foll (.inl hS)]
  obtain ⟨s, ⟨s0, s1⟩, e3, -⟩ := W.way
  have pt := afterCall_point (Ξ := Ξ) D W.wait.1
  have sp := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hi'.foll) o hi'.foll k1 k2
  have low : (plc r α c t p).2 ≤ Ξ := by rw [e3]; show Ξ + s * (_ - Ξ) ≤ Ξ; nlinarith [pt.2.1]
  obtain ⟨k, hk, ki⟩ := two
  have hk' := hk.at D t
  have eY : Y = Ξ := by
    have h3 := sp.2.2.1
    rw [← e1] at h3
    rcases h2 k hk'.1.foll hk'.2 ki with h4 | h4 <;> rcases (W.rest k hk.1 ki).2 with h5 | h5
    · rw [← h4, h5]
    · linarith [rowOf_le w.1.col Ξ k]
    · linarith [rowOf_le w.1.col Y k]
    · have h6 : (plc r α c t k).2 = Y - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := h4
      have h7 : (plc r α c t k).2 = Ξ - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := h5
      linarith
  have h3 := sp.2.2.2
  rw [eY] at h3 e1
  rw [← e1, e3] at h3
  have h4 := afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even hp.1 (parted_on_col D W.wait.1.1) W.wait.1.2 W.wait.1.1.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) _)
  have h5 : s ^ 2 / 9 = 1 / 9 := h4.symm.trans h3
  have h6 : s = 1 := by nlinarith
  exact short (by rw [e3, h6, onWay_one])

/-- **One event for `l'`**, if it has no good view: it stays, or is about to leave, or has left. -/
theorem callRay_side (D : Duo r α c e b b' l l') (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') (L : CallRayStay r α c b' Ξ l' t ∨ CallRayExit r α c b' Ξ l' t)
    (nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f (t + 1)) :
    (CallRayStay r α c b' Ξ l' (t + 1) ∨ CallRayExit r α c b' Ξ l' (t + 1)) ∨ CallRayGone r α c b' Ξ l' (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, -, -⟩
  swap
  · exact .inl (callRay_look D hl hB L nx)
  rcases L with (⟨h1, h2⟩ | ⟨f, s, s', M, ⟨s0, s1, s2⟩, h1, h2⟩) | E
  · exact .inl (.inl (.inl ⟨by rw [e1, h1, h2, mix_self], by rw [e2, h2]⟩))
  · refine .inl (.inl (.inr ⟨f, s + γ * (s' - s), s', nx f M, ⟨by nlinarith, by nlinarith, s2⟩, ?_, by rw [e2, h2]⟩))
    rw [e1, h1, h2]
    refine Prod.ext ?_ ?_
    · show b' + s * (_ - b') + γ * (b' + s' * (_ - b') - (b' + s * (_ - b'))) = b' + (s + γ * (s' - s)) * (_ - b'); ring
    · show Ξ + s * (_ - Ξ) + γ * (Ξ + s' * (_ - Ξ) - (Ξ + s * (_ - Ξ))) = Ξ + (s + γ * (s' - s)) * (_ - Ξ); ring
  · rcases g0.eq_or_lt with rfl | g0
    · exact .inl (.inr (E.hold nx (by rw [e1]; unfold partWay; simp) e2))
    · exact .inr (callRay_leave D E nx g0 g1 e1 e2)

/-- **One event** before `l` stands on the point: it is still on its way, or there; or `l'` has left. -/
theorem CallRayWalk.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t)
    (two : ∃ k, Mate r α c b k ∧ k ≠ g) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) : CallRayWalk r α c b b' Ξ l l' g (t + 1) ∨ CallRayWane r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  have keep : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → tgt r α c (t + 1) f = tgt r α c t f := fun hf => W.foll Op ht C two short hf
  have go := callRay_event D t
  have still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f := fun f hf fg => by
    obtain ⟨γ, -, -, h⟩ := go f
    rw [h, (W.rest f hf fg).1, mix_self]
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c (t + 1) f = plc r α c (t + 1) f ∧ ((plc r α c (t + 1) f).2 = Ξ ∨ (plc r α c (t + 1) f).2 = rowOf w.1.col Ξ f) :=
    fun f hf fg => by rw [still f hf fg, keep hf]; exact W.rest f hf fg
  obtain ⟨mg, ⟨g1, g2⟩, g3, g4⟩ := W.wait
  have hw : (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c (t + 1) g).2 ∧
      (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 := by
    obtain ⟨γ, c0, c1, h⟩ := go g
    have h1 := mix_ge c0 c1 g4 le_rfl
    have h2 := mix_le c0 c1 le_rfl g4
    rw [keep mg.1, h, SevenOver.part_snd]
    exact ⟨⟨g3.trans_le h1, h2.trans_lt g2⟩, g3, h1⟩
  have pair : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c (t + 1) k).2 = Ξ ∧ (tgt r α c (t + 1) k).2 = Ξ := fun i => by
    obtain ⟨k, ki, hk, kΞ⟩ := W.pair i
    have kg : k ≠ g := fun h => by rw [h] at kΞ; linarith
    exact ⟨k, ki, hk, by rw [still k hk.1 kg]; exact kΞ, by rw [keep hk.1, (W.rest k hk.1 kg).1]; exact kΞ⟩
  have nx : ∀ f, CallRayNest r α c b' Ξ f t → CallRayNest r α c b' Ξ f (t + 1) := fun f M => M.next D (fun k hk => by rw [keep hk.1]; exact (M.all k hk).2) fun k hk => .inl (by rw [keep hk])
  have hB := W.blind D C short
  rcases callRay_side D ⟨hB.1, hB.2 b' l' (D.lead' t)⟩ W.side nx with h | h
  · refine .inl ⟨rest, ⟨mg, hw⟩, fun k hk nk => ?_, fun i => ?_, h, ?_⟩
    · rw [still k hk.1 fun h => by rw [h] at nk; exact lt_irrefl _ nk]; exact W.near k hk nk
    · obtain ⟨k, h1, h2, h3, -⟩ := pair i
      exact ⟨k, h1, h2, h3⟩
    · obtain ⟨s, ⟨s0, s1⟩, e1, e2⟩ := W.way
      obtain ⟨γ, c0, c1, h⟩ := go l
      refine ⟨s + γ * (1 - s), ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [h, e1, e2]
        refine Prod.ext ?_ ?_
        · show b + s * (_ - b) + γ * (_ - (b + s * (_ - b))) = b + (s + γ * (1 - s)) * (_ - b); ring
        · show Ξ + s * (_ - Ξ) + γ * (_ - (Ξ + s * (_ - Ξ))) = Ξ + (s + γ * (1 - s)) * (_ - Ξ); ring
      · rcases D.one t l with ⟨-, -, -, -, h⟩ | ⟨-, h, -, -⟩
        · rw [h]; exact e2
        · exact absurd (h.symm.trans e2) short
  · refine .inr ⟨h, pair, fun f hf => ?_, g, fun f hf fg => ?_⟩
    · by_cases fg : f = g
      · subst fg; exact ⟨⟨by linarith [hw.1.1], hw.1.2.le⟩, by linarith [hw.2.1], hw.2.2.trans hw.1.2.le⟩
      · have h := rest f hf fg
        have h1 := rowOf_le w.1.col Ξ f
        rw [h.1]
        rcases h.2 with h | h <;> rw [h] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := rest f hf fg
      exact ⟨by rw [h.1], h.2⟩

/-- **When `l` stands on the point**, the state is a service in order, if `l'` goes outwards on the ray of its nearest follower that is not on its row, or rests on top. -/
theorem CallRayWalk.arrived (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) (there : plc r α c t l = AfterCallPoint r α c b Ξ g) {z : ℝ × ℝ}
    {s s' : ℝ} (mf : Mate r α c b' f) (hs : 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1) (h1 : plc r α c t l' = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s) (h2 : z = onWay b' Ξ (AfterCallPoint r α c b' Ξ f) s')
    (hf : 0 < s' → (plc r α c t f).2 = Ξ ∧ ∀ k, Mate r α c b' k → |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 k).1 - b'|) :
    Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' z) Ξ := by
  have tm := W.team D
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have up : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Function.update (tgt r α c t) l' z f = tgt r α c t f := fun h => Function.update_of_ne (parted_not_lead D h).2 _ _
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have ul : Function.update (tgt r α c t) l' z l = plc r α c t l := by
    obtain ⟨-, -, -, h⟩ := W.way
    rw [Function.update_of_ne ne, h, there]
  have hg := W.wait.1.at D t
  have sg : plc r α c t l = signalFor w.1.col (plc r α c t) b Ξ g := by rw [there]; unfold AfterCallPoint signalFor; rw [D.column t W.wait.1.1]
  have pt := afterCall_point (Ξ := Ξ) D W.wait.1
  have pt' := afterCall_point (Ξ := Ξ) D.symm mf
  have sf : AfterCallPoint r α c b' Ξ f = signalFor w.1.col (plc r α c t) b' Ξ f := by unfold AfterCallPoint signalFor; rw [D.column t mf.1]
  have hf' := mf.at D t
  have gr := W.wait.2
  obtain ⟨s0, s1, s2⟩ := hs
  have clear : 0 < s' → Clear w.1.col (plc r α c t) b' Ξ f := fun h k hk ok nk => by
    have mk : Mate r α c b' k := Mate.of D ⟨inner_of tm hk, ok⟩
    rw [D.column t mk.1, D.column t mf.1] at nk
    exact absurd ((hf h).2 k mk) (not_le.2 nk)
  refine ⟨.inl ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ hβ => ?_⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', (D.inner t h1.1).foll, (D.inner t h2.1).foll, ne⟩
  · rw [up (inn hf)]
    refine ⟨SevenLastManyEightCalls.target_on_column D (inn hf) t, ?_⟩
    by_cases fg : f = g
    · subst fg
      exact .inr ⟨by linarith [gr.2.1], gr.2.2, gr.1.2.le, b, l, D.lead t, hg.2, sg, ul⟩
    · exact .inl (W.rest f (inn hf) fg)
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, hg.1.foll, hg.2, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one]; exact sg, by rw [onWay_one, ul]; exact sg,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · refine ⟨f, hf'.1.foll, hf'.2, s, s', s0, s1.trans s2, s0.trans s1, s2, by rw [← sf]; exact h1, by rw [Function.update_self, ← sf]; exact h2, fun h => ?_, fun h => absurd h (not_lt.2 s1)⟩
      rw [(hf (s0.trans_lt h)).1]
      linarith [rowOf_le w.1.col Ξ f]
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h : OrdAt w.1.col (plc r α c t) β Ξ (plc r α c t p) := by
        rw [sg, ← onWay_one β Ξ (signalFor w.1.col (plc r α c t) β Ξ g)]
        refine ordAt_ray tm hp.1 hg.1.foll hg.2 zero_le_one le_rfl fun _ k hk ok nk => W.near k (Mate.of D ⟨inner_of tm hk, ok⟩) ?_
        rwa [D.column t (inn hk), D.column t W.wait.1.1] at nk
      rw [ul]; exact ⟨h, h⟩
    · rw [Function.update_self, h1, h2, sf]
      exact ⟨ordAt_ray tm hp.1 hf'.1.foll hf'.2 s0 (s1.trans s2) fun h => clear (h.trans_le s1), ordAt_ray tm hp.1 hf'.1.foll hf'.2 (s0.trans s1) s2 clear⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := pt.1
      rw [← there, hβ, SevenOver.offs_self] at h
      exact absurd h (lt_irrefl _)
    · rw [h1]
      have hκ : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast (rk_pos (mem_palette w.1.col p)).trans (rk_le _ _)
      show Ξ - (((palette w.1.col).card : ℝ) + 1 / 2) ≤ Ξ + s * ((AfterCallPoint r α c β Ξ f).2 - Ξ)
      nlinarith [pt'.2.2.1, pt'.2.1]

/-- **When `l` stands on the point** the start is over, or the service goes on until `l'` leaves. -/
theorem CallRayWalk.served (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRayWalk r α c b b' Ξ l l' g t) (there : plc r α c t l = AfterCallPoint r α c b Ξ g) :
    Over r α c t ∨ CallRayHeld r α c b' Ξ e l' t := by
  have tm := W.team D
  have top : plc r α c t l' = (b', Ξ) → Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', Ξ)) Ξ := fun h => by
    obtain ⟨k, -, hk, -⟩ := W.pair l
    exact W.arrived (f := k) (s := 0) (s' := 0) D C there hk ⟨le_rfl, le_rfl, zero_le_one⟩ (by rw [onWay_zero, h]) (by rw [onWay_zero]) fun h => absurd h (lt_irrefl _)
  rcases W.side with (⟨h1, h2⟩ | ⟨f, s, s', M, ⟨s0, s1, s2⟩, h1, h2⟩) | E
  · have h := top h1
    rw [← h2, Function.update_eq_self] at h
    exact .inl (parted_over_of_order D ⟨tm, h⟩)
  · have h := W.arrived D C there M.mate ⟨s0, s1, s2.le⟩ h1 h2 fun _ => ⟨(M.all f M.mate).1, M.near⟩
    rw [Function.update_eq_self] at h
    exact .inl (parted_over_of_order D ⟨tm, h⟩)
  · refine .inr ⟨E, tm, ?_, W.pair⟩
    rcases E with ⟨h1, -⟩ | ⟨f, s, M, ⟨s0, s1⟩, h1, -⟩
    · rw [h1]; exact top h1
    · exact W.arrived D C there M.mate ⟨s0.le, le_rfl, s1.le⟩ h1 h1 fun _ => ⟨(M.all f M.mate).1, M.near⟩

/-- **The way of `l` to the signal point for `g` ends the start in time.** -/
theorem CallRayWalk.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (two : ∃ k, Mate r α c b k ∧ k ≠ g)
    (W : CallRayWalk r α c b b' Ξ l l' g s) (hE : r.EpochsBetween (1 + restEpochs J N) s T) : False := by
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨-, -, -, aim⟩ := W.way
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l
  rw [aim] at v4
  have run : ∀ t, s ≤ t → t ≤ v → CallRayWalk r α c b b' Ξ l l' g t ∨ CallRayHeld r α c b' Ξ e l' t ∨ CallRayWane r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl W
    | succ t ht ih =>
      intro hT
      have held : CallRayHeld r α c b' Ξ e l' t → CallRayWalk r α c b b' Ξ l l' g (t + 1) ∨ CallRayHeld r α c b' Ξ e l' (t + 1) ∨ CallRayWane r α c b' Ξ l' (t + 1) := fun h => .inr (h.next D)
      rcases ih (by omega) with h | h | h
      · by_cases there : plc r α c t l = AfterCallPoint r α c b Ξ g
        · exact held ((h.served D C there).resolve_left (Op.opn t (by omega)))
        · exact (h.next Op (by omega) C two there).imp id .inr
      · exact held h
      · exact .inr (.inr (h.next Op (by omega) C))
  have hE' := epochs_earlier (by omega : v ≤ u) hE
  rcases run v v1 le_rfl with h | h | h
  · exact ((h.served D C v4).resolve_left (Op.opn v (by omega))).ends Op hH hN hJ C hE'
  · exact h.ends Op hH hN hJ C hE'
  · obtain ⟨u₁, h1, h2⟩ := epochs_add 1 hE'
    exact h.ends Op hH hN hJ C (epochs_earlier (epochs_le h1) h2)

/-! ## 7. The larger part of case 3a that is over -/

/-- **Case 3a, two ways of the other half**, a condition on the state at `v`: `g` is the only follower of `O`, the target of `l` is the signal point for `g`, and
(top) `l'` is, with its target, not strictly inside its base column (it may be in `O`), and beside every robot a follower of its half is at `Ξ`; or
(ray) every follower of the half of `l'` is at `Ξ`, the target of `l'` is less than `1/3` from `(b', Ξ)`, so on no signal point, and some follower is with its target more than `13/12` under `Ξ`. -/
def CallRayAlone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  ((∀ f ∈ O, Inner w.1.n (plc r α c 0 f).1 → f = g) ∧ tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g) ∧
    (((0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1) ∧ ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c v k).2 = Ξ) ∨
      ((∀ k, Mate r α c b' k → (plc r α c v k).2 = Ξ) ∧ (offs b' (tgt r α c v l').1) ^ 2 + (Ξ - (tgt r α c v l').2) ^ 2 < 1 / 9 ∧
        ∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12))

/-- A robot that is a follower in the state put back is one in the run. -/
theorem callRay_true (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hf : Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1)
    (of : Own β (PartedSpot r α c b b' Ξ l l' O v f).1) : Mate r α c β f := by
  rcases Settle.inner_or D.n5 (D.cells 0) f with h | ⟨β', h⟩
  · exact Mate.of D ⟨D.inner v h, by rw [← (parted_spot_foll D h).1]; exact of⟩
  exfalso
  have h1 := inner_of V.row.1 hf
  have hs : (PartedSpot r α c b b' Ξ l l' O v f).1 = β' ∨ PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f := by
    unfold PartedSpot
    split_ifs
    · left
      unfold PartedTop
      rcases D.third h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_left rfl]
      · have ne : l ≠ f := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
        rw [ite_eq_right ne.symm, ite_eq_left rfl]
    · exact .inr rfl
  rcases hs with hs | hs
  · refine hf β' h.1 ?_
    rw [hs]; unfold Near; norm_num
  · rw [hs] at h1
    exact D.inner 0 h1 β' h.1 h.2

/-- For `n ≥ 8` a half has a follower beside every robot. -/
theorem callRay_half (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hβ : Base w.1.n β) (i : Fin w.1.n) : ∃ k, Mate r α c β k ∧ k ≠ i := by
  obtain ⟨f, -, -, fi, -, ⟨hf, of⟩, -⟩ := others_of V.row.1 D.even n8 hβ i
  exact ⟨f, callRay_true D V hf of, fi⟩

/-- **Such a departure is a way to the signal point for `g`**, or `l'` has left the top. -/
theorem CallRayAlone.walk (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallRayAlone r α c b b' Ξ l l' O v g) :
    CallRayWalk r α c b b' Ξ l l' g v ∨ CallRayWane r α c b' Ξ l' v := by
  obtain ⟨⟨only, aim⟩, A⟩ := A
  obtain ⟨hg, ⟨mg, hi, hi'⟩, pl, lt⟩ := dn
  have hb := (D.lead v).1
  have aim' : tgt r α c v l = AfterCallPoint r α c b Ξ g := by rw [aim]; unfold AfterCallPoint signalFor; rw [D.column v mg.1]
  have pt := afterCall_point (Ξ := Ξ) D mg
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have hl : l ∉ O := fun h => by
    have := (V.lead.1 h).1
    rw [aim'] at this; linarith [pt.1]
  -- the two ways, with a condition on the places of the followers in both
  have pair : ∀ i, ∃ k, k ≠ i ∧ Mate r α c b' k ∧ (plc r α c v k).2 = Ξ := fun i => by
    rcases A with ⟨-, h⟩ | ⟨h, -⟩
    · exact h i
    · obtain ⟨k, hk, ki⟩ := callRay_half D n8 V (D.lead' 0).1 i
      exact ⟨k, ki, hk, h k hk⟩
  have mute : ∀ f, Mate r α c b' f → tgt r α c v l' ≠ AfterCallPoint r α c b' Ξ f := fun f hf h => by
    have q := afterCall_point (Ξ := Ξ) D.symm hf
    rw [← h] at q
    rcases A with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    · linarith [q.1]
    · linarith [q.2.2.2]
  obtain ⟨tm, hC⟩ := V.row
  have sp : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → (PartedSpot r α c b b' Ξ l l' O v f).1 = (plc r α c v f).1 := fun hf => (parted_spot_foll D hf).1
  have ff : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf]; exact (D.inner v hf).foll
  have es : ∀ {f} β, Inner w.1.n (plc r α c 0 f).1 → signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) β Ξ f = AfterCallPoint r α c β Ξ f := fun β hf => by
    unfold signalFor AfterCallPoint; rw [sp hf, D.column v hf]
  have own : ∀ {β f}, Mate r α c β f → Own β (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf.1]; exact (hf.at D v).2
  have out : ∀ {f}, f ∉ O → PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f ∧ PartedAim r α c b b' Ξ l l' O v f = tgt r α c v f := fun h => by
    unfold PartedSpot PartedAim; exact ⟨ite_eq_right h, ite_eq_right h⟩
  obtain ⟨S, Ao⟩ : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ ∧ Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h
    exfalso
    have h1 := (abs_le.1 (F'.foll g (ff mg.1)).2.1).2
    unfold gap at h1
    rw [(parted_spot_foll D mg.1).2 hg] at h1
    linarith [rowOf_le w.1.col Ξ g]
  have ldl : Leads (PartedSpot r α c b b' Ξ l l' O v) b l := ⟨hb, by rw [(out hl).1]; exact (D.lead v).2⟩
  have same : ∀ {f} {s : ℝ}, Mate r α c b f → 0 ≤ s → s ≤ 1 → tgt r α c v l = onWay b Ξ (AfterCallPoint r α c b Ξ f) s → 1 = s ∧ g = f := fun {f s} hf s0 s1 h => by
    refine ray_one (Ξ := Ξ) tm hb (ff mg.1) (own mg) (ff hf.1) (own hf) one_pos le_rfl s0 s1 ?_
    rw [es b mg.1, es b hf.1, onWay_one, ← h, aim']
  -- the other followers rest
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f) := fun f hf fg => by
    have fO : f ∉ O := fun h => fg (only f h hf)
    have h := (S.foll f (ff hf)).2
    rw [(out fO).1, (out fO).2] at h
    refine h.resolve_right ?_
    rintro ⟨-, -, -, β, q, hq, oq, h1, h2⟩
    have mf : Mate r α c β f := Mate.of D ⟨D.inner v hf, oq⟩
    rw [es β hf] at h1
    rcases Settle.inner_or D.n5 (D.cells 0) q with iq | ⟨β', iq⟩
    · exact inner_of tm (ff iq) β hq.1 hq.2
    rcases D.third iq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain rfl : β = b := wide_unique D.n5 hq.1 hb hq.2 ldl.2
      rw [(out hl).1, (out hl).2] at h2
      rw [(out hl).1] at h1
      exact fg (same (s := 1) mf zero_le_one le_rfl (by rw [onWay_one, h2, h1])).2.symm
    · by_cases qO : q ∈ O
      · have h3 : PartedSpot r α c b b' Ξ l q O v q = (b', Ξ) := by unfold PartedSpot PartedTop; rw [ite_eq_left qO, ite_eq_right ne.symm, ite_eq_left rfl]
        have := (sig_point (Ξ := Ξ) D.n5 D.even hq.1 (parted_on_col D mf.1) mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)).2.1
        have h1 : _ = sig w.1.n (palette w.1.col).card β Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f)) := h1
        rw [← h1, h3] at this
        exact lt_irrefl _ this
      · rw [(out qO).1, (out qO).2] at h2
        rw [(out qO).1] at h1
        obtain rfl : β = b' := wide_unique D.n5 hq.1 (D.lead' v).1 (by have := hq.2; rwa [(out qO).1] at this) (D.lead' v).2
        exact mute f mf (h2.trans h1)
  obtain ⟨γ, c0, c1, y, -⟩ := V.height D hg mg.1
  have fall : (tgt r α c v g).2 ≤ (plc r α c v g).2 := by rw [y]; nlinarith
  -- the leader `l`
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, -⟩ := (V.symm D).ray D.symm hl
  have eS : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := fun hf => by unfold AfterCallPoint signalFor; rw [D.column v hf]
  rw [eS mf.1] at e1 e2
  obtain ⟨-, rfl⟩ := same mf s0' s1' e2
  have walk : CallRayStay r α c b' Ξ l' v ∨ CallRayExit r α c b' Ξ l' v → CallRayWalk r α c b b' Ξ l l' g v := fun h1 => by
    refine ⟨rest, ⟨mg, ⟨hi, pl⟩, hi', fall⟩, fun k hk nk => ?_, pair, h1, s, ⟨s0, s1⟩, e1, aim'⟩
    have kg : k ≠ g := fun h => by rw [h] at nk; exact lt_irrefl _ nk
    have h := (Ao b l ldl).2 g (ff mg.1) (own mg) 1 one_pos le_rfl (by rw [onWay_one, (out hl).2, es b mg.1]; exact aim') k (ff hk.1) (own hk)
      (by rw [sp hk.1, sp mg.1, D.column v hk.1, D.column v mg.1]; exact nk)
    rwa [(out fun h => kg (only k h hk.1)).1] at h
  by_cases hl' : l' ∈ O
  · have under := V.lead.2 hl'
    obtain ⟨-, γ, c0, c1, h⟩ := V.way l' hl'
    have ht : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by unfold PartedTop; rw [ite_eq_right ne.symm, ite_eq_left rfl]
    rw [ht] at h
    rcases c0.eq_or_lt with rfl | c0
    · exact .inl (walk (.inr (.inl ⟨by rw [h]; unfold partWay; simp, under⟩)))
    refine .inr ⟨.inl ⟨?_, under⟩, fun i => ?_, fun f hf => ?_, g, fun f hf fg => ?_⟩
    · rw [h]
      refine .mix D.b0' ?_ under c0 c1
      show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
      rw [SevenOver.offs_self]; norm_num
    · obtain ⟨k, ki, hk, kΞ⟩ := pair i
      exact ⟨k, ki, hk, kΞ, by rw [(rest k hk.1 fun h => by rw [h] at kΞ; linarith).1]; exact kΞ⟩
    · by_cases fg : f = g
      · subst fg; exact ⟨⟨by linarith, pl.le⟩, by linarith, lt.le⟩
      · have h := rest f hf fg
        have h1 := rowOf_le w.1.col Ξ f
        rw [h.1]
        rcases h.2 with h | h <;> rw [h] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := rest f hf fg
      exact ⟨by rw [h.1], h.2⟩
  -- `l'` is on a ray
  have ldl' : Leads (PartedSpot r α c b b' Ξ l l' O v) b' l' := ⟨(D.lead' v).1, by rw [(out hl').1]; exact (D.lead' v).2⟩
  obtain ⟨f, hf, of, q, q', q0, q1, q0', q1', e3, e4, -, back⟩ := S.lead b' l' ldl'
  have mf' : Mate r α c b' f := callRay_true D V hf of
  rw [(out hl').1, es b' mf'.1] at e3
  rw [(out hl').2, es b' mf'.1] at e4
  obtain ⟨p1, p2, p3, p4⟩ := afterCall_point (Ξ := Ξ) D.symm mf'
  have o1 : offs b' (plc r α c v l').1 = q * offs b' (AfterCallPoint r α c b' Ξ f).1 := by rw [e3, parted_offs_ray D.b0']
  have o2 : offs b' (tgt r α c v l').1 = q' * offs b' (AfterCallPoint r α c b' Ξ f).1 := by rw [e4, parted_offs_ray D.b0']
  by_cases ins : 0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1
  · have z1 : q = 0 := by nlinarith [ins.1]
    have z2 : q' = 0 := by nlinarith [ins.2]
    rw [z1, onWay_zero] at e3
    rw [z2, onWay_zero] at e4
    exact .inl (walk (.inl (.inl ⟨e3, e4⟩)))
  obtain ⟨mate, near3, low⟩ := A.resolve_left fun h => ins h.1
  have mg' : ∀ k, Mate r α c b' k → k ≠ g := fun k hk h => by have := mate k hk; rw [h] at this; linarith
  have at_ : ∀ k, Mate r α c b' k → PartedSpot r α c b b' Ξ l l' O v k = plc r α c v k := fun k hk => (out fun h => mg' k hk (only k h hk.1)).1
  have qq : q ≤ q' := not_lt.1 fun h => by
    have h1 := back h
    rw [at_ f mf', mate f mf'] at h1
    linarith [rowOf_le w.1.col Ξ f]
  have q2 : q' < 1 := by
    have y2 : (tgt r α c v l').2 = Ξ + q' * ((AfterCallPoint r α c b' Ξ f).2 - Ξ) := by rw [e4]; rfl
    rw [o2, y2] at near3
    have : q' ^ 2 * (1 / 9) < 1 / 9 := by rw [← p4] ; rw [← p4] at near3; linarith [near3]
    nlinarith
  have pos : 0 < q' := q0'.lt_of_ne fun h => ins ⟨by rw [o1, show q = 0 by linarith]; simp, by rw [o2, ← h]; simp⟩
  have clear := (Ao b' l' ldl').2 f hf of q' pos q1' (by rw [(out hl').2, es b' mf'.1]; exact e4)
  refine .inl (walk (.inl (.inr ⟨f, q, q', ⟨mf', fun k hk => not_lt.1 fun h => ?_, fun k hk => ⟨mate k hk, ?_⟩, low⟩, ⟨q0, qq, q2⟩, e3, e4⟩)))
  · have h1 := clear k (ff hk.1) (own hk) (by rw [sp hk.1, sp mf'.1, D.column v hk.1, D.column v mf'.1]; exact h)
    rw [at_ k hk, mate k hk] at h1
    linarith [rowOf_le w.1.col Ξ k]
  · rw [(rest k hk.1 (mg' k hk)).1]; exact mate k hk

/-- **This part of case 3a is over in time**, for a follower `g` of any colour, girt team or not. -/
theorem CallRayAlone.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallRayAlone r α c b b' Ξ l l' O v g) (hE : r.EpochsBetween (1 + restEpochs J N) v T) : False := by
  have D := Op.duo
  rcases A.walk D n8 V dn with W | M
  · exact W.ends Op hH hN hJ C (callRay_half D n8 V (D.lead 0).1 g) hE
  · obtain ⟨u, h1, h2⟩ := epochs_add 1 hE
    obtain ⟨u', h3, h4⟩ := epochs_add 1 h2
    exact M.ends Op hH hN hJ C (epochs_earlier ((epochs_le h1).trans (epochs_le h3)) h4)

/-- The part of task 7908 is contained in it. -/
theorem AfterCallAlone.callRay (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : PartedOff r α c b b' H Ξ a e l l' O v) (A : AfterCallAlone r α c b b' Ξ l l' O v g) :
    CallRayAlone r α c b b' Ξ l l' O v g := by
  obtain ⟨h1, h2, h3, h4⟩ := A
  refine ⟨⟨h1, h2⟩, .inl ⟨h3, fun i => ?_⟩⟩
  obtain ⟨k, hk, ki⟩ := callRay_half D n8 V (D.lead' 0).1 i
  exact ⟨k, ki, hk, h4 k hk⟩

/-- **What it leaves of case 3**, read.  Another follower has an old target; or the target of `l` is not the signal point for `g` (3b, 3c); or `l'` is, with its target, not strictly inside, and at most one follower of its half is at `Ξ`;
or `l'` or its target is strictly inside, and a follower of its half is not at `Ξ`, or its target is at least `1/3` from `(b', Ξ)`, or no follower is with its target more than `13/12` under `Ξ`. -/
theorem callRay_read (h : ¬ CallRayAlone r α c b b' Ξ l l' O v g) :
    (∃ f ∈ O, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ g) ∨ tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g ∨
      ((0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1) ∧ ∃ i, ∀ k, Mate r α c b' k → (plc r α c v k).2 = Ξ → k = i) ∨
      ((offs b' (plc r α c v l').1 < 0 ∨ offs b' (tgt r α c v l').1 < 0) ∧ ((∃ k, Mate r α c b' k ∧ (plc r α c v k).2 ≠ Ξ) ∨
        1 / 9 ≤ (offs b' (tgt r α c v l').1) ^ 2 + (Ξ - (tgt r α c v l').2) ^ 2 ∨
        ∀ q, Inner w.1.n (plc r α c 0 q).1 → (plc r α c v q).2 < Ξ - 13 / 12 → Ξ - 13 / 12 ≤ (tgt r α c v q).2)) := by
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n3, n4⟩ := no
  refine h ⟨⟨n1, n2⟩, ?_⟩
  by_cases ins : 0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1
  · refine .inl ⟨ins, fun i => ?_⟩
    obtain ⟨k, h1, h2, h3⟩ := n3 ins i
    exact ⟨k, h3, h1, h2⟩
  · have ins : offs b' (plc r α c v l').1 < 0 ∨ offs b' (tgt r α c v l').1 < 0 := by
      by_contra h'
      push Not at h'
      exact ins h'
    exact .inr (n4 ins)

/-! ## 8. A second follower that waits in the half of `g`, and the smaller residual -/

/-- **Two waiting followers in one half**: no follower `j` other than `g` in the half of `g` is, with its target, more than `1/2` above its row while another follower stays above it. -/
def CallRaySingle (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ β : ℝ) (v : ℕ) (g : Fin w.1.n) : Prop :=
  ∀ j, j ≠ g → PartedCallsHigh r α c Ξ β v j → ∀ h, ¬ PartedCallsOver r α c v j h

/-- **In a girt team that stays open this holds**: of two such followers the farther one is never called. -/
theorem callRay_single (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : Ξ ≤ H + 1 / 4) (hθ : H - 1 / 4 < θ)
    (G : LooseGuards r α c θ a v) (hp : PartedCallsLead b b' l l' β p) (hg : PartedCallsHigh r α c Ξ β v g) (ab : ∃ h, PartedCallsOver r α c v g h) (hE : r.EpochsBetween (restEpochs J N) v T) :
    CallRaySingle r α c Ξ β v g := fun j jg hj h hh => by
  have D := Op.duo
  have L := partedCalls_later_both Op hH hN hJ C V hΞ hθ G hp hg ab hE
  have L' := partedCalls_later_both Op hH hN hJ C V hΞ hθ G hp hj ⟨h, hh⟩ hE
  have hb : Base w.1.n β := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [(D.lead 0).1, (D.lead' 0).1]
  have h1 := parted_col_of_dist D.even hb (parted_on_col D hj.1.1) (parted_on_col D hg.1.1) (le_antisymm (not_lt.1 (L'.2 g hg)) (not_lt.1 (L.2 j hj)))
  have sj := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D hj.1.1
  have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D hg.1.1
  exact jg (V.row.1.foll_inj (by rw [sj.1]; exact (D.inner v hj.1.1).foll) (by rw [sg.1]; exact (D.inner v hg.1.1).foll) (by rw [sj.1, sg.1, D.column v hj.1.1, D.column v hg.1.1, h1]))

/-- **`CallRayAlone` holds for no follower that has left downwards**, for either leader: a condition on the state at `v`. -/
def CallRayFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → ¬ CallRayAlone r α c β β' Ξ p p' O v g

/-- **What is left at a departure `v`**: `CallRayFree`, in all cases; and one of the five cases of task 7892, case 3 with `CallRaySingle`. -/
def CallRayRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  CallRayFree r α c b b' Ξ l l' O v ∧ ((∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a v) ∨ PartedCallsTwo r α c b b' Ξ l l' O v ∨
    (∃ β p g, PartedCallsLead b b' l l' β p ∧ (PartedCallsThree r α c Ξ a O v β p g ∧ CallRaySingle r α c Ξ β v g) ∧
      ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p g) ∨
    (∃ h, PartedCallsFour r α c Ξ O v h ∧ ∀ β p j, PartedCallsLead b b' l l' β p → PartedCallsHigh r α c Ξ β v j → (plc r α c v j).2 ≤ Ξ → (tgt r α c v j).2 ≤ Ξ →
      ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p j) ∨
    ∃ g, PartedCallsFive r α c H Ξ a O v g)

/-- **Containment at `v`**: the new residual implies the one of task 7908. -/
theorem CallRayRest.old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : PartedOff r α c b b' H Ξ a e l l' O v) (h : CallRayRest r α c b b' H Ξ a l l' O v T) :
    AfterCallRest r α c b b' H Ξ a l l' O v T := by
  obtain ⟨F, h⟩ := h
  refine h.imp id (Or.imp id (Or.imp (fun ⟨β, p, g, h1, h2, h3⟩ => ⟨β, p, g, h1, ⟨h2.1, fun β' p' hp' ne A => F β p β' p' g h1 hp' ne h2.1.1 ?_⟩, h3⟩) id))
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl ne
  · exact AfterCallAlone.callRay D n8 V A
  · exact AfterCallAlone.callRay D.symm n8 (V.symm D) A
  · exact absurd rfl ne

/-- **In a start that stays open `CallRayFree` holds at every departure**, girt team or not. -/
theorem callRay_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (1 + restEpochs J N) v T) :
    CallRayFree r α c b b' Ξ l l' O v := by
  intro β p β' p' g hp hp' ne dn A
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne rfl
  · exact A.ends Op n8 hH hN hJ C V dn hE
  · exact A.ends Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn hE
  · exact ne rfl

/-- **The residual**: as `AfterCallLeft` of task 7908, with `CallRayRest`. -/
def CallRayLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 7908. -/
theorem CallRayLeft.old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : CallRayLeft r α c b b' H Ξ a e l l' s t T) : AfterCallLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6.old D n8 h5⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `CallRayLeft` holds. -/
theorem callRay_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallRayLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `afterCall_over_or_never`, with `CallRayLeft` in place of `AfterCallLeft`. -/
theorem callRay_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallRayLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (afterCall_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callRay_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallRay
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
