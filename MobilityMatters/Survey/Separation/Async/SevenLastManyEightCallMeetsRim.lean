module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsFinal

/-!
# Even teams, C1 with three or more colours: the final phase after the last call, one follower is left

Hub task 8166, after 8152 (`SevenLastManyEightCallMeetsFinal.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result on item (1): at the first time `t'` the condition `CallMeetsFinalLeft` of task 8152 is narrowed to `CallMeetsRimLeft`, a condition on the one state at `t'` about one follower.
Whether the start is over in time from `CallMeetsRimLeft` is OPEN, and items (2), (3) and (4) of the task are OPEN.**

## The result, inside `Cast`

`Ξ` is the common height of the service; `l`, `l'` lead the halves of `b`, `b'`.  At `t'` a view fits a final phase of a level from `Ξ - 1/3` to `Ξ + 1/4` (`CallMeetsLastFinal`), for the first time after the last call, and no follower has a target lower than its row (not `CallMeetsLastSunk`).
`CallMeetsFinalLeft` has three cases: a follower whose height is not `Fit`; a leader on its base column with its target strictly inside; a leader strictly inside without an ordinary way.

* **The two cases about a leader do not occur alone** (`callMeetsRim_way`).  If a leader has no ordinary way at `t'`, a follower is *astray* (`CallMeetsRimAstray`): exactly on the row of another colour, all other followers being exactly on their rows.
* **The case of the follower is narrowed** (`callMeetsRim_left`).  Some follower `f` is not `Fit` and above its row; the leader of its half is, with its target, strictly under `Ξ`; and both leaders are exactly on their base columns with no target strictly inside, or `f` is astray.
* **Containment** is `CallMeetsRimLeft.old`: `CallMeetsRimLeft` is a part of the first case of `CallMeetsFinalLeft`.  What is taken out is settled: in an open start it does not occur at `t'` (`callMeetsRim_next`).

## Why

Two facts about each leader `p` are kept event by event from the departure to `t'` (`CallMeetsRimKeep`), under what `CallMeetsRimStep` says of each event.

* `CallMeetsRimWay`: `p` is with its target on one ray to a true signal point; or level and not inwards; or not inside; or more than `1/3` under `Ξ`; or straight down, and then all followers of its half but one still rest at `Ξ`, because one vertical line meets signal points for one follower only (`callMeetsRim_line`).
* `CallMeetsRimHeld`: while a follower `y` of its half is under way, `p` is gone or, with its target, under the rays for the followers nearer than `y`.

At a final phase no follower is at the height `Ξ` (`callMeetsRim_none`), so `p` does not go straight down and does not start inwards from `(b, Ξ)`; and strictly inside it is on a ray to a true signal point, or a follower is astray (`callMeetsRim_inside`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame`.  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the
leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F` (in the joins).  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is
`A : CallHitLeftExact`.  *Base* is `K : CallMeetsLeftBase`; *Ex* is `ex : CallMeetsLeftEx`; *Top* is `P : CallMeetsServeTop`; *High* is `CallMeetsLastHigh`; *Floor* is the floor `Ξ - 2κ - 1` for all followers.  *Final* is `B : CallMeetsLastFinal`.  *Beside* is `ex` (beside every robot some follower is exactly on its row).
*Held*, *Way* and *Step* are `CallMeetsRimHeld`, `CallMeetsRimWay` and `CallMeetsRimStep`; *Keep* is Held and Way, for both leaders if no leader is named.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsRim_next`** | `Z : CallMeetsAloneNone`, `L : CallMeetsAloneLast`, Base, High for `l`, Keep at `s`, `on` (all followers but `z`, `y`, `y'` are exactly on their rows), `hd` (with `d` there is no `y'`), Open, Eight, Low, Sizes, Cast, `callMeetsFinalMore` epochs from `s` | PROVED here, over time: `CallMeetsRimNext` |
| **`callMeetsRim_left`** | `F : CallMeetsFinalLeft`, Final, Duo, Eight, `falls` (no target is above the place), `no` (not `CallMeetsLastSunk`), Beside, Keep at `t` | PROVED here, one state: `CallMeetsRimLeft` |
| **`callMeetsRim_way`** | Final, Way for `l'`, Duo, Eight, Beside | PROVED here, one state: `l'` has an ordinary way, or a follower is astray |
| `callMeetsRim_inside` | Final, Duo, Beside, `hin` (`l'` is strictly inside) | PROVED here, one state: a follower is astray, or all are on their rows and `l'` is on a ray to a true signal point |
| `CallMeetsRimNext.left` | `h : CallMeetsRimNext` with `d` true | PROVED here: at the first time `CallMeetsLastSunk`, or the final phase with `CallMeetsRimLeft` |
| `CallMeetsRimHeld.next`, `CallMeetsRimWay.next`, `CallMeetsRimKeep.next` | Held and Way for `l'`, Step, Open, Now | PROVED here, one event: Held, Way, and both at `t + 1` |
| `callMeetsRim_step_ex` | Base, Ex, Open, Now, Eight, `stay` (if both leaders are on their bases, `g` gets no new target) | PROVED here, one event: Step |
| `callMeetsRim_step_only` | `W : CallMeetsLastWin`, Open, Now, Eight | PROVED here, one event: Step |
| `callMeetsRim_step_rest` | `home` (no home line), `ig`, `low` (`g` is a follower, not above `Ξ`), `bad` (no good view of `l'`), Duo, `rest`, `rest'` (all followers of the half rest at `Ξ` at `t` and `t + 1`) | PROVED here, one event: Step |
| `callMeetsRim_first` | Duo, Off, `rest` (all followers of the half of `b'` rest at `Ξ`) | PROVED here, one state: Way for `l'` at the departure |
| **`callMeetsRim_meets`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact, `callMeetsEpochs` epochs from `v` | PROVED here, over time: the coincidence of task 8085, with Keep |
| **`callMeetsRim_core`** | `K : CallMeetsLeftCore`, Ex, Top, High for `l`, Keep, Floor at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` to `T₁` and `callMeetsFinalMore` from `T₁` to `T` | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsRimNext` with `d` true |
| **`callMeetsRim_dropCore`** | `K : CallMeetsDropCore`, and the same | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsRimNext` with `d` false; or `CallMeetsServeReads` with `CallMeetsDropFits` |
| **`callMeetsRim_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact, `callMeetsEpochs` epochs from `v` to `T₀`, `callMeetsServeEpochs` to `T₁`, `callMeetsFinalMore` to `T` | PROVED here, over time: `CallMeetsRimAfter` |
| `callMeetsRim_all` | Open, Eight, Low, Sizes, Cast, Off, the same epochs | PROVED here, over time: `CallMeetsRimAll` |
| **`callMeetsRim_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, two epochs from `s` to `v`, `callMeetsFinalJoin` epochs from `v` to `T` | PROVED here, over time: over, or `CallMeetsRimRest` |
| **`callMeetsRim_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs from `s` | PROVED here, over time: over, or what is left in task 8152 with `CallMeetsRimRest` in place of `CallMeetsFinalRest` |
| `CallMeetsRimLeft.old`, `CallMeetsRimNext.old`, `CallMeetsRimStates.old`, `CallMeetsRimAfter.old`, `CallMeetsRimAll.old`, `CallMeetsRimRest.old` | `h` (the new condition) | PROVED here: **containment** in the conditions of task 8152 |
| `callMeetsRim_line` | Duo | PROVED here, geometry: all signal points on one vertical line are for one follower of the half |
| `callMeetsRim_none` | Final, `hf` (`f` is a follower) | PROVED here, one state: `f` is not at the height `Ξ` |
| `callMeetsRim_sig`, `callMeetsRim_ray` | Duo, `hy` (`y` is in the half of `b'`), `hq` (a rank), and `s0` (`0 < s`) for the ray | PROVED here, geometry: `CallMeetsRimUnder` on a signal point for `y`, and on its ray |
| `CallMeetsRimUnder.out`, `CallMeetsRimUnder.mix` | `h : CallMeetsRimUnder`; Duo, `h1`, `h2` (not higher, not farther inside); or `h'` (the same at a second point), `hb` (`b' ≠ 0`), `g0`, `g1` (a part `γ` of the way) | PROVED here, geometry: it is kept |
| `callMeetsRim_quiet` | Duo, `mk` (`k` is in the half of `b'`), `s0`, `s1` (`0 ≤ s ≤ 1`) | PROVED here, geometry: a point of a ray to a true signal point is quiet and at most `1/3` from `(b', Ξ)` |
| `callMeetsRim_rests` | `R` (`f` rests at `Ξ`), Duo, `k` (it keeps its target) | PROVED here, one event: it still rests at `Ξ` |
| `callMeetsRim_held` | `h` (`l'` is gone or under the rays), Step, Open, Now, `my`, `up` (`y` is in the half and above its row) | PROVED here, one event: `h` at `t + 1` |
| `CallMeetsRimUnder`, `CallMeetsRimHeld`, `CallMeetsRimWay`, `CallMeetsRimStep`, `CallMeetsRimKeep`, `CallMeetsRimAstray`, `CallMeetsRimLeft`, `CallMeetsRimNext`, `CallMeetsRimStates`, `CallMeetsRimAfter`, `CallMeetsRimAll`, `CallMeetsRimRest` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`CallMeetsRimLeft` at the first time** (rest of item (1)): a follower above its row at a height that is not `Fit`, with both leaders on their base columns, or astray.  It is not shown that an admitted run reaches such a state, nor that none does.
* **`CallMeetsLastSunk`** at the first time, a follower called lower than its row; and, from `CallMeetsDropCore`, **`CallMeetsLastLower`** and **`CallMeetsLastHome`** (item (2)).
* **`CallMeetsServeReads` with `CallMeetsDropFits`** (item (3)).
* **Whether an admitted run reaches the exact hit** (item (4)).
* The other parts of the residual of task 8152, which `CallMeetsRimRest` keeps (`OldMove`, `PartedState`, `CallRayRest` and the conditions of the departure), and what `callMeetsRim_over_or_never` leaves beside it: `LeaderLeft` and `EightLeft`.
* `n = 6`, odd teams, the correctness of the whole program, and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyEightCallMeetsRim

open SevenLastManyEightCallMeetsLast
open SevenLastManyEightCallMeetsFinal
open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenOver (HomeX WaitX part_fst part_snd offs_self)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero sg colOf Fol)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate)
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
open SevenLastInsideOld (row_under)
open SevenHaltSix (Rim Fit base_of_offs)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k p y y' z : Fin w.1.n} {a : Fin w.1.m} {s t T N J v : ℕ} {O : Finset (Fin w.1.n)}

/-! ## 1. Under the rays of the nearer followers -/

/-- **`q` is strictly under `Ξ` and strictly under the rays for all followers of the half of `β` that are nearer than `y`**: at its height each of these rays is farther inside. -/
def CallMeetsRimUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (y : Fin w.1.n) (q : ℝ × ℝ) : Prop :=
  q.2 < Ξ ∧ ∀ k, Mate r α c β k → |(plc r α c 0 k).1 - β| < |(plc r α c 0 y).1 - β| →
    offs β (CallMeetsServeSig r α c β Ξ k).1 * (Ξ - q.2) < offs β q.1 * (Ξ - (CallMeetsServeSig r α c β Ξ k).2)

/-- Every signal point for `y`, also for a wrong rank, is there. -/
theorem callMeetsRim_sig (D : Duo r α c e b b' l l') (hy : Mate r α c b' y) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) : CallMeetsRimUnder r α c b' Ξ y (CallMeetsLeftSig r α c b' Ξ y q) := by
  refine ⟨(callMeetsLeft_point D hy hq).2.1, fun k hk near => ?_⟩
  have pk := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hk.1) hk.2 hk.1.foll (callMeetsServe_rk k).1 (callMeetsServe_rk k).2
  have py := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hy.1) hy.2 hy.1.foll hq.1 hq.2
  change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ k).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsServeSig r α c b' Ξ k).1) ^ 2 + (Ξ - (CallMeetsServeSig r α c b' Ξ k).2) ^ 2 = 1 / 9 at pk
  change offs b' (CallMeetsLeftSig r α c b' Ξ y q).1 < 0 ∧ (CallMeetsLeftSig r α c b' Ξ y q).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsLeftSig r α c b' Ξ y q).1) ^ 2 + (Ξ - (CallMeetsLeftSig r α c b' Ξ y q).2) ^ 2 = 1 / 9 at py
  have low : (CallMeetsLeftSig r α c b' Ξ y q).2 < (CallMeetsServeSig r α c b' Ξ k).2 := by
    by_contra h
    exact absurd near (not_lt.2 (callMeetsLeft_far D hy hk hq (callMeetsServe_rk k) (not_lt.1 h)))
  obtain ⟨k1, k2, -, k4⟩ := pk
  obtain ⟨y1, y2, -, y4⟩ := py
  generalize offs b' (CallMeetsServeSig r α c b' Ξ k).1 = A at *
  generalize (CallMeetsServeSig r α c b' Ξ k).2 = B at *
  generalize offs b' (CallMeetsLeftSig r α c b' Ξ y q).1 = A' at *
  generalize (CallMeetsLeftSig r α c b' Ξ y q).2 = B' at *
  have h1 : A < A' := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  nlinarith [mul_pos (sub_pos.2 k2) (sub_pos.2 h1), mul_pos (neg_pos.2 k1) (sub_pos.2 low)]

/-- And every other point of the ray to it. -/
theorem callMeetsRim_ray (D : Duo r α c e b b' l l') (hy : Mate r α c b' y) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) {s : ℝ} (s0 : 0 < s) : CallMeetsRimUnder r α c b' Ξ y (onWay b' Ξ (CallMeetsLeftSig r α c b' Ξ y q) s) := by
  obtain ⟨h1, h2⟩ := callMeetsRim_sig (Ξ := Ξ) D hy hq
  refine ⟨?_, fun k hk near => ?_⟩
  · show Ξ + s * ((CallMeetsLeftSig r α c b' Ξ y q).2 - Ξ) < Ξ
    nlinarith
  · have h3 := mul_lt_mul_of_pos_left (h2 k hk near) s0
    rw [parted_offs_ray D.b0']
    show _ * (Ξ - (Ξ + s * ((CallMeetsLeftSig r α c b' Ξ y q).2 - Ξ))) < _
    linarith

/-- Outwards and downwards one stays there. -/
theorem CallMeetsRimUnder.out {q q' : ℝ × ℝ} (h : CallMeetsRimUnder r α c b' Ξ y q) (D : Duo r α c e b b' l l') (h1 : q'.2 ≤ q.2) (h2 : offs b' q.1 ≤ offs b' q'.1) : CallMeetsRimUnder r α c b' Ξ y q' := by
  refine ⟨h1.trans_lt h.1, fun k hk near => ?_⟩
  have pk := callMeetsLeft_point (Ξ := Ξ) D hk (callMeetsServe_rk k)
  change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ k).2 < Ξ ∧ _ at pk
  have h3 := h.2 k hk near
  nlinarith [mul_nonneg (neg_pos.2 pk.1).le (sub_nonneg.2 h1), mul_nonneg (sub_pos.2 pk.2.1).le (sub_nonneg.2 h2)]

/-- And on the way between two such points. -/
theorem CallMeetsRimUnder.mix {q q' : ℝ × ℝ} {γ : ℝ} (h : CallMeetsRimUnder r α c b' Ξ y q) (h' : CallMeetsRimUnder r α c b' Ξ y q') (hb : b' ≠ 0) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : CallMeetsRimUnder r α c b' Ξ y (partWay q q' γ) := by
  refine ⟨by rw [part_snd]; exact SevenLastBadInside.mix_lt g0 g1 h.1 h'.1, fun k hk near => ?_⟩
  rw [part_fst, part_snd, offs_mix hb]
  have := SevenLastBadInside.mix_lt (q := 0) g0 g1 (sub_neg.2 (h.2 k hk near)) (sub_neg.2 (h'.2 k hk near))
  linarith

/-! ## 2. What is kept of a leader -/

/-- **`p` has not gone back**, a condition on the places and targets at `t`: for each follower `y` of its half that is under way (it does not rest at `Ξ`, and is not, with its target, on its row or lower) `p` is gone, or it is, with its target, under the rays for the nearer followers. -/
def CallMeetsRimHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ y, Mate r α c β y → CallMeetsLeftCalm r α c Ξ y t ∨ CallMeetsServeGone r α c β Ξ p t ∨ CallMeetsRimUnder r α c β Ξ y (plc r α c t p) ∧ CallMeetsRimUnder r α c β Ξ y (tgt r α c t p)

/-- **The ways of a leader `p`**, a condition on the places and targets at `t`: (ray) on one ray to the true signal point for a follower `k`, inwards to `(β, Ξ)` only if `k` is on its row or lower, and away from `(β, Ξ)` only while `k` rests at `Ξ`; or (level) level and not inwards; or
(rim) not inside; or (low) more than `1/3` under `Ξ`, and not from the base column inwards; or (dive) straight down, and all followers of the half but one rest at `Ξ` and have no signal point on this vertical line. -/
def CallMeetsRimWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ k s s', Mate r α c β k ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ (plc r α c t p = onWay β Ξ (CallMeetsServeSig r α c β Ξ k) s ∧ tgt r α c t p = onWay β Ξ (CallMeetsServeSig r α c β Ξ k) s') ∧
      (s' < s → (plc r α c t k).2 ≤ rowOf w.1.col Ξ k) ∧ (s = 0 → 0 < s' → CallMeetsRests r α c Ξ k t)) ∨
  ((tgt r α c t p).2 = (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨
  (0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1) ∨
  (((plc r α c t p).2 < Ξ - 1 / 3 ∧ (tgt r α c t p).2 < Ξ - 1 / 3) ∧ (0 ≤ offs β (plc r α c t p).1 → 0 ≤ offs β (tgt r α c t p).1)) ∨
  (((tgt r α c t p).1 = (plc r α c t p).1 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) ∧
    ∃ y, ∀ f, Mate r α c β f → f ≠ y → CallMeetsRests r α c Ξ f t ∧ ∀ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card → (CallMeetsLeftSig r α c β Ξ f q).1 ≠ (plc r α c t p).1)

/-- **One vertical line meets signal points for one follower only.** -/
theorem callMeetsRim_line (D : Duo r α c e b b' l l') (x : ℝ) : ∃ y, ∀ f, Mate r α c b' f → f ≠ y → ∀ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card → (CallMeetsLeftSig r α c b' Ξ f q).1 ≠ x := by
  by_cases h : ∃ y q, (Mate r α c b' y ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (CallMeetsLeftSig r α c b' Ξ y q).1 = x
  swap
  · exact ⟨l, fun f mf _ q hq e1 => h ⟨f, q, ⟨mf, hq⟩, e1⟩⟩
  obtain ⟨y, q₀, ⟨my, hq₀⟩, e₀⟩ := h
  refine ⟨y, fun f mf ne q hq e1 => ne ?_⟩
  have pf := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mf.1) mf.2 mf.1.foll hq.1 hq.2
  have py := sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D my.1) my.2 my.1.foll hq₀.1 hq₀.2
  change _ ∧ (CallMeetsLeftSig r α c b' Ξ f q).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsLeftSig r α c b' Ξ f q).1) ^ 2 + (Ξ - (CallMeetsLeftSig r α c b' Ξ f q).2) ^ 2 = 1 / 9 at pf
  change _ ∧ (CallMeetsLeftSig r α c b' Ξ y q₀).2 < Ξ ∧ _ ∧ (offs b' (CallMeetsLeftSig r α c b' Ξ y q₀).1) ^ 2 + (Ξ - (CallMeetsLeftSig r α c b' Ξ y q₀).2) ^ 2 = 1 / 9 at py
  obtain ⟨-, f2, -, f4⟩ := pf
  obtain ⟨-, y2, -, y4⟩ := py
  rw [e1] at f4
  rw [e₀] at y4
  have eq : (CallMeetsLeftSig r α c b' Ξ f q).2 = (CallMeetsLeftSig r α c b' Ξ y q₀).2 := by nlinarith
  exact callMeetsLeft_same D mf my (le_antisymm (callMeetsLeft_far D mf my hq hq₀ eq.ge) (callMeetsLeft_far D my mf hq₀ hq eq.le))

theorem callMeetsRim_rests (R : CallMeetsRests r α c Ξ f t) (D : Duo r α c e b b' l l') (k : tgt r α c (t + 1) f = tgt r α c t f) : CallMeetsRests r α c Ξ f (t + 1) := by
  obtain ⟨γ, -, -, h⟩ := callRay_event D t f
  rw [R.1, mix_self] at h
  exact ⟨by rw [k, h, R.1], by rw [h]; exact R.2⟩

/-- **What one event gives**, a condition on the event at `t`: no home line; `g` is at least `5/4` under `Ξ`, or all followers of the half of `β` rest at `Ξ` before and after; no follower of the half rises; it keeps its target or it is called, not upwards, and then it is on its row or lower, or `p` stands on
a signal point for it; and a good look of `p` is one at the service of the level `Ξ`. -/
structure CallMeetsRimStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p g : Fin w.1.n) (t : ℕ) : Prop where
  home : ¬ ∃ H, HomeX (plc r α c t) H
  inn : Inner w.1.n (plc r α c 0 g).1 ∧ (plc r α c t g).2 ≤ Ξ
  deep : (plc r α c t g).2 ≤ Ξ - 5 / 4 ∨ ∀ f, Mate r α c β f → CallMeetsRests r α c Ξ f (t + 1)
  falls : ∀ f, Mate r α c β f → (tgt r α c t f).2 ≤ (plc r α c t f).2
  foll : ∀ f, Mate r α c β f → tgt r α c (t + 1) f = tgt r α c t f ∨ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 ∧
    (CallMeetsLeftDone r α c Ξ f t ∨ ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ f q)
  good : r.Looks t p → Snd w.1.col (plc r α c t) p → CallMeetsServeRay r α c β Ξ p True 0 (t + 1) ∧
    ∀ f, Mate r α c β f → (plc r α c t f).2 ≤ Ξ ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f ∨ plc r α c t p = CallMeetsServeSig r α c β Ξ f)

/-- **One event of the leader while `y` is under way.** -/
theorem callMeetsRim_held (h : CallMeetsServeGone r α c b' Ξ l' t ∨ CallMeetsRimUnder r α c b' Ξ y (plc r α c t l') ∧ CallMeetsRimUnder r α c b' Ξ y (tgt r α c t l')) (E : CallMeetsRimStep r α c b' Ξ l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (my : Mate r α c b' y) (up : rowOf w.1.col Ξ y < (plc r α c t y).2) :
    CallMeetsServeGone r α c b' Ξ l' (t + 1) ∨ CallMeetsRimUnder r α c b' Ξ y (plc r α c (t + 1) l') ∧ CallMeetsRimUnder r α c b' Ξ y (tgt r α c (t + 1) l') := by
  have D := Op.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · rw [e2, e1]
    rcases h with (h | h) | h
    · refine .inl (.inl ⟨?_, by rw [e2]; exact h.2⟩)
      rw [e1, part_fst, offs_mix D.b0']
      have := SevenLastBadInside.mix_lt (q := 0) g0 g1 (neg_lt_zero.2 h.1) (neg_lt_zero.2 h.2)
      linarith
    · exact .inl (.inr ⟨by rw [e1, part_snd]; exact SevenLastBadInside.mix_lt g0 g1 h.1 h.2, by rw [e2]; exact h.2⟩)
    · exact .inr ⟨h.1.mix h.2 D.b0' g0 g1, h.2⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨-, k, s, s', ⟨mk, -⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, ⟨inw, -⟩, near⟩ := (E.good hl hS).1
    have pk := callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)
    change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 ∧ (CallMeetsServeSig r α c b' Ξ k).2 < Ξ ∧ Ξ - 1 / 3 ≤ (CallMeetsServeSig r α c b' Ξ k).2 at pk
    rw [ep] at e1 inw near
    rcases h with h | ⟨h, -⟩
    · exfalso
      unfold CallMeetsServeGone at h
      rw [e1, parted_offs_ray D.b0'] at h
      have := (callMeetsLeft_ray (b := b') s0 s1 pk.2.1.le).1
      rcases h with h | h
      · nlinarith [h.1, pk.1]
      · linarith [h.1]
    have sp : 0 < s := by
      refine lt_of_le_of_ne s0 fun h0 => ?_
      rw [e1, ← h0, onWay_zero] at h
      exact lt_irrefl _ h.1
    obtain rfl : y = k := by
      rcases lt_trichotomy |(plc r α c 0 k).1 - b'| |(plc r α c 0 y).1 - b'| with h1 | h1 | h1
      · have h2 := h.2 k mk h1
        rw [e1, parted_offs_ray D.b0'] at h2
        change _ * (Ξ - (Ξ + s * ((CallMeetsServeSig r α c b' Ξ k).2 - Ξ))) < _ at h2
        exact absurd h2 (not_lt.2 (le_of_eq (by ring)))
      · exact (callMeetsLeft_same D mk my h1).symm
      · exact absurd (near (.inl sp) y my h1) up.ne'
    have le : s ≤ s' := not_lt.1 fun lt => up.ne' (inw lt)
    rw [ep]
    exact .inr ⟨h, by rw [e2]; exact callMeetsRim_ray D my (callMeetsServe_rk y) (sp.trans_le le)⟩
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨E.home, hS⟩
    unfold CallMeetsServeGone
    rw [ep]
    have key : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 → (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 ∨ (plc r α c t l').2 < Ξ - 1 / 3 ∧ (tgt r α c (t + 1) l').2 < Ξ - 1 / 3) ∨
        CallMeetsRimUnder r α c b' Ξ y (plc r α c t l') ∧ CallMeetsRimUnder r α c b' Ξ y (tgt r α c (t + 1) l') := fun le => by
      rcases h with (h | h) | ⟨h, -⟩
      · exact .inl (.inl ⟨h.1, h.1.trans_le le⟩)
      · exact .inl (.inr ⟨h.1, m2.trans_lt h.1⟩)
      · exact .inr ⟨h, h.out D m2 le⟩
    rcases callMeetsLeft_bad (Ξ := Ξ) Op ht hl E.home hS E.inn.1 E.inn.2 with ⟨h1, h2⟩ | h1 | h1 | ⟨⟨h1, -⟩, -⟩
    · exact .inl (.inl ⟨by linarith, by linarith⟩)
    · exact .inl (.inr h1)
    · exact key h1.2
    · exact key (by rw [h1])

/-- **One event** keeps `CallMeetsRimHeld`. -/
theorem CallMeetsRimHeld.next (A : CallMeetsRimHeld r α c b' Ξ l' t) (W : CallMeetsRimWay r α c b' Ξ l' t) (E : CallMeetsRimStep r α c b' Ξ l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) : CallMeetsRimHeld r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  intro y my
  by_cases dn : (plc r α c t y).2 ≤ rowOf w.1.col Ξ y
  · exact .inl (.inr (CallMeetsLeftDone.next ⟨dn, (E.falls y my).trans dn⟩ D ((E.foll y my).imp id And.left)))
  rw [not_le] at dn
  rcases A y my with (R | R) | h
  · rcases E.foll y my with k | ⟨-, k | ⟨q, hq, sg⟩⟩
    · exact .inl (.inl (callMeetsRim_rests R D k))
    · exact absurd k.1 (not_le.2 dn)
    have py := callMeetsLeft_point (Ξ := Ξ) D my hq
    have U : CallMeetsRimUnder r α c b' Ξ y (plc r α c t l') := by rw [sg]; exact callMeetsRim_sig D my hq
    refine .inr (callMeetsRim_held (.inr ⟨U, ?_⟩) E Op ht my dn)
    rcases W with ⟨k, s, s', mk, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, inw, -⟩ | h | h | h | ⟨h, -⟩
    · obtain ⟨es, ek⟩ := callMeetsServe_one (Ξ := Ξ) D mk my hq s0 zero_le_one (by rw [onWay_one, ← e1, sg])
      obtain rfl := ek (by rw [es]; exact one_pos)
      have le : s ≤ s' := not_lt.1 fun lt => absurd (inw lt) (not_le.2 dn)
      rw [e2]
      exact callMeetsRim_ray D my (callMeetsServe_rk k) (by rw [es] at le; linarith)
    · exact U.out D h.1.le h.2
    · rw [sg] at h; exact absurd h.1 (not_le.2 py.1)
    · rw [sg] at h; exact absurd h.1.1 (not_lt.2 py.2.2)
    · exact U.out D h.2 (by rw [h.1])
  · exact absurd R.1 (not_le.2 dn)
  · exact .inr (callMeetsRim_held h E Op ht my dn)

/-- **One event** keeps `CallMeetsRimWay`. -/
theorem CallMeetsRimWay.next (W : CallMeetsRimWay r α c b' Ξ l' t) (A : CallMeetsRimHeld r α c b' Ξ l' t) (E : CallMeetsRimStep r α c b' Ξ l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) : CallMeetsRimWay r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  -- a follower that rests at `Ξ` still rests if `l'` is on no signal point for it
  have stay : ∀ f, Mate r α c b' f → CallMeetsRests r α c Ξ f t → (∀ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card → plc r α c t l' ≠ CallMeetsLeftSig r α c b' Ξ f q) → CallMeetsRests r α c Ξ f (t + 1) := fun f mf R no => by
    rcases E.foll f mf with k | ⟨-, k | ⟨q, hq, sg⟩⟩
    · exact callMeetsRim_rests R D k
    · have := k.1; rw [R.2] at this; linarith [row_under Ξ w.1.col f]
    · exact absurd sg (no q hq)
  have top : ∀ {s : ℝ} {k : Fin w.1.n}, s = 0 → plc r α c t l' = onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s → plc r α c t l' = (b', Ξ) := fun h h' => by rw [h', h, onWay_zero]
  have off : plc r α c t l' = (b', Ξ) → ∀ f, Mate r α c b' f → ∀ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card → plc r α c t l' ≠ CallMeetsLeftSig r α c b' Ξ f q := fun h f mf q hq h' => by
    have := (callMeetsLeft_point (Ξ := Ξ) D mf hq).2.1
    rw [← h', h] at this
    exact lt_irrefl _ this
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, ep, -⟩
  · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have y1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    have x1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
    rcases W with ⟨k, s, s', mk, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨k1, k2⟩, inw, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨⟨k1, k2⟩, k3⟩ | ⟨⟨k1, k2⟩, y, k3⟩
    · refine .inl ⟨k, s + γ * (s' - s), s', mk, ⟨⟨mix_ge g0 g1 s0 s0', mix_le g0 g1 s1 s1'⟩, s0', s1'⟩, ⟨by rw [e1, k1, k2, mix_onWay], by rw [e2, k2]⟩, fun lt => ?_, fun z pos => ?_⟩
      · obtain ⟨γ', h0, h1, h2⟩ := callRay_event D t k
        have h3 := inw (by by_contra h; exact absurd lt (not_lt.2 (mix_le g0 g1 (not_lt.1 h) le_rfl)))
        rw [h2]
        exact mix_le h0 h1 h3 ((E.falls k mk).trans h3)
      · have z0 : s = 0 := by
          by_contra h
          have := SevenLastBadInside.mix_lt (q := 0) g0 g1 (neg_lt_zero.2 (lt_of_le_of_ne s0 (Ne.symm h))) (neg_lt_zero.2 pos)
          linarith
        exact stay k mk (k3 z0 pos) (off (top z0 k1) k mk)
    · exact .inr (.inl ⟨by rw [e2, y1, k1]; ring, by rw [e2, o1]; exact mix_le g0 g1 k2 le_rfl⟩)
    · exact .inr (.inr (.inl ⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, by rw [e2]; exact k2⟩))
    · refine .inr (.inr (.inr (.inl ⟨⟨by rw [y1]; exact SevenLastBadInside.mix_lt g0 g1 k1 k2, by rw [e2]; exact k2⟩, fun h => ?_⟩)))
      rw [e2]
      by_contra lt
      rw [not_le] at lt
      have h1 : offs b' (plc r α c t l').1 < 0 := not_le.1 fun h => absurd (k3 h) (not_le.2 lt)
      rw [o1] at h
      exact absurd (SevenLastBadInside.mix_lt g0 g1 h1 lt) (not_lt.2 h)
    · have x2 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 := by rw [x1, k1]; ring
      refine .inr (.inr (.inr (.inr ⟨⟨by rw [e2, x2, k1], by rw [e2, y1]; exact mix_ge g0 g1 k2 le_rfl⟩, y, fun f mf ne => ⟨stay f mf (k3 f mf ne).1 fun q hq h => (k3 f mf ne).2 q hq (by rw [h]), by rw [x2]; exact (k3 f mf ne).2⟩⟩)))
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨⟨-, k, s, s', ⟨mk, -⟩, hs, ⟨e1, e2⟩, ⟨inw, outw⟩, -⟩, G⟩ := E.good hl hS
    refine .inl ⟨k, s, s', mk, hs, ⟨e1, e2⟩, fun lt => (inw lt).le, fun z pos => ?_⟩
    have ne := outw trivial (by rw [z]; exact pos)
    rw [ep] at ne e1
    have at0 := top z e1
    have hk : (plc r α c t k).2 = Ξ := by
      rcases (G k mk).2 with h | h | h
      · exact h
      · exact absurd h ne
      · exact absurd h (off at0 k mk _ (callMeetsServe_rk k))
    refine stay k mk ?_ (off at0 k mk)
    rcases A k mk with (R | R) | (h | h) | ⟨h, -⟩
    · exact R
    · have := R.1; rw [hk] at this; linarith [row_under Ξ w.1.col k]
    · rw [at0, offs_self] at h; exact absurd h.1 (lt_irrefl _)
    · rw [at0] at h; have : Ξ < Ξ - 1 / 3 := h.1; linarith
    · rw [at0] at h; exact absurd h.1 (lt_irrefl _)
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨E.home, hS⟩
    have m3 : 0 ≤ offs b' (plc r α c t l').1 → 0 ≤ offs b' (tgt r α c (t + 1) l').1 := fun h => (le_min (by norm_num) h).trans m1
    unfold CallMeetsRimWay
    rw [ep]
    rcases callMeetsLeft_bad (Ξ := Ξ) Op ht hl E.home hS E.inn.1 E.inn.2 with ⟨h1, h2⟩ | h1 | h1 | ⟨h1, h2⟩
    · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
    · exact .inr (.inr (.inr (.inl ⟨h1, m3⟩)))
    · exact .inr (.inl h1)
    · rcases E.deep with h3 | h3
      · exact .inr (.inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, m3⟩)))
      · obtain ⟨y, hy⟩ := callMeetsRim_line (Ξ := Ξ) D (plc r α c t l').1
        exact .inr (.inr (.inr (.inr ⟨h1, y, fun f mf ne => ⟨h3 f mf, hy f mf ne⟩⟩)))

/-! ## 3. The final phase -/

/-- The points of a ray to a true signal point are quiet, and in the closed disc of radius `1/3`. -/
theorem callMeetsRim_quiet (D : Duo r α c e b b' l l') (mk : Mate r α c b' k) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : SevenRowGroups.Quiet e w.1.col b' Ξ (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s) ∧
    (offs b' (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s).1) ^ 2 + (Ξ - (onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s).2) ^ 2 ≤ 1 / 9 := by
  have hf : Fol e k := (SevenRowGroups.fol_iff D.n5 (D.cells 0)).2 mk.1
  have ec : (plc r α c 0 k).1 = colOf e k := SevenRowGroups.at_col D.n5 (D.cells 0) hf
  have es : CallMeetsServeSig r α c b' Ξ k = sg e w.1.col b' Ξ k := by unfold CallMeetsServeSig CallMeetsLeftSig sg; rw [ec]
  obtain ⟨h1, h2⟩ := SevenRowGroups.quiet_ray (col := w.1.col) (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 hf (by rw [← ec]; exact mk.2) s0 s1
  rw [es]
  refine ⟨h1, ?_⟩
  have h2 : (offs b' (onWay b' Ξ (sg e w.1.col b' Ξ k) s).1) ^ 2 + (Ξ - (onWay b' Ξ (sg e w.1.col b' Ξ k) s).2) ^ 2 = s ^ 2 / 9 := h2
  rw [h2]; nlinarith

/-- **In a final phase no follower is at `Ξ`**, whatever its shown colour is. -/
theorem callMeetsRim_none (B : CallMeetsLastFinal r α c Ξ t) (hf : Foll w.1.n (plc r α c t f).1) : (plc r α c t f).2 ≠ Ξ := fun h => by
  obtain ⟨-, i, cc, V, X, ⟨hc, -⟩, ⟨-, hX⟩, hI⟩ := B
  have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hI.1 _ (Shown.mem f) hf).1
  have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (cc f) := by exact_mod_cast rk_pos (hc f)
  have := (abs_le.1 h1).2
  linarith

/-- **`f` is exactly on the row of another colour than its own**, and all other followers are exactly on their rows. -/
def CallMeetsRimAstray (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ d ∈ palette w.1.col, d ≠ w.1.col f ∧ (plc r α c t f).2 = row Ξ (rk (palette w.1.col) d)) ∧ ∀ j, Inner w.1.n (plc r α c 0 j).1 → j ≠ f → (plc r α c t j).2 = rowOf w.1.col Ξ j

/-- **A final phase with a leader strictly inside**: all followers are exactly on their rows, or one is astray; and if none is, the leader is on a ray to a true signal point. -/
theorem callMeetsRim_inside (B : CallMeetsLastFinal r α c Ξ t) (D : Duo r α c e b b' l l') (ex : ∀ i, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ (plc r α c t f).2 = rowOf w.1.col Ξ f) (hin : offs b' (plc r α c t l').1 < 0) :
    (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ CallMeetsRimAstray r α c Ξ f t) ∨ (∀ j, Inner w.1.n (plc r α c 0 j).1 → (plc r α c t j).2 = rowOf w.1.col Ξ j) ∧
      ∃ k s, Mate r α c b' k ∧ (0 ≤ s ∧ s ≤ 1) ∧ plc r α c t l' = onWay b' Ξ (CallMeetsServeSig r α c b' Ξ k) s := by
  have tm := team_le D B.1
  obtain ⟨-, i, cc, V, X, ⟨hc, cf⟩, -, hI⟩ := B
  have hne : (plc r α c t l').1 ≠ b' := fun h1 => by rw [h1, offs_self] at hin; exact lt_irrefl _ hin
  obtain ⟨right, R⟩ : (∀ j, Foll w.1.n (plc r α c t j).1 → (plc r α c t j).2 - V = X - ((rk (palette w.1.col) (cc j) : ℝ) + 1 / 2)) ∧ Reach w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) b' X ((plc r α c t l').1, (plc r α c t l').2 - V) := by
    rcases hI.2 b' (D.lead' t).1 _ (Shown.mem l') (D.lead' t).2 with h1 | h1 | h1 | ⟨h2, h1 | h1⟩
    · exact absurd h1.2.1 hne
    · exact absurd (congrArg Prod.fst h1) hne
    · exact absurd h1.1 hne
    · exact ⟨fun j hj => h2 _ (Shown.mem j) hj, h1⟩
    · exact absurd h1.2.1 hne
  have rr : ∀ j, rowOf w.1.col Ξ j = Ξ - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := fun _ => rfl
  have lev : X + V = Ξ := by
    obtain ⟨k, ik, ki, ek⟩ := ex i
    have fk := (D.inner t ik).foll
    have e1 := right k fk
    rw [cf k ki fk, ek, rr] at e1
    linarith
  by_cases ci : Foll w.1.n (plc r α c t i).1 ∧ cc i ≠ w.1.col i
  · refine .inl ⟨i, D.inner 0 (inner_of tm ci.1), ⟨cc i, hc i, ci.2, ?_⟩, fun j hj ji => ?_⟩
    · have := right i ci.1
      unfold row; linarith
    · have fj := (D.inner t hj).foll
      have := right j fj
      rw [cf j ji fj] at this
      rw [rr]; linarith
  have true' : ∀ j, Foll w.1.n (plc r α c t j).1 → cc j = w.1.col j := fun j hj => by
    by_cases ji : j = i
    · subst ji; by_contra h; exact ci ⟨hj, h⟩
    · exact cf j ji hj
  refine .inr ⟨fun j hj => ?_, ?_⟩
  · have fj := (D.inner t hj).foll
    have := right j fj
    rw [true' j fj] at this
    rw [rr]; linarith
  rcases R with R | ⟨q, hq, hF, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
  · exact absurd (congrArg Prod.fst R) hne
  obtain ⟨j, rfl⟩ := Shown.ex hq
  have hF : Foll w.1.n (plc r α c t j).1 := hF
  have ij := inner_of tm hF
  have mj : Mate r α c b' j := Mate.of D ⟨ij, ho⟩
  refine ⟨j, s, mj, ⟨s0, s1⟩, ?_⟩
  have e1 : (plc r α c t l').1 - b' = s * ((sig w.1.n (palette w.1.col).card b' X (plc r α c t j).1 (rk (palette w.1.col) (cc j))).1 - b') := e1
  have e2 : (plc r α c t l').2 - V - X = s * ((sig w.1.n (palette w.1.col).card b' X (plc r α c t j).1 (rk (palette w.1.col) (cc j))).2 - X) := e2
  rw [true' j hF, D.column t mj.1] at e1 e2
  have e3 : (CallMeetsServeSig r α c b' Ξ j).2 - Ξ = (sig w.1.n (palette w.1.col).card b' X (plc r α c 0 j).1 (rk (palette w.1.col) (w.1.col j))).2 - X := by
    show Ξ - Real.sin _ / 3 - Ξ = X - Real.sin _ / 3 - X
    ring
  refine Prod.ext ?_ ?_
  · show _ = b' + s * ((CallMeetsServeSig r α c b' Ξ j).1 - b')
    have e1 : (plc r α c t l').1 - b' = s * ((CallMeetsServeSig r α c b' Ξ j).1 - b') := e1
    linarith
  · show _ = Ξ + s * ((CallMeetsServeSig r α c b' Ξ j).2 - Ξ)
    rw [e3]; linarith

/-- **The leaders are settled**: at a final phase a leader with `CallMeetsRimWay` has an ordinary way, unless a follower is astray. -/
theorem callMeetsRim_way (B : CallMeetsLastFinal r α c Ξ t) (W : CallMeetsRimWay r α c b' Ξ l' t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (ex : ∀ i, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ (plc r α c t f).2 = rowOf w.1.col Ξ f) :
    (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ CallMeetsRimAstray r α c Ξ f t) ∨ CallMeetsFinalWay r α c e b' Ξ l' t := by
  have hb := D.b0'
  have none : ∀ {f}, Mate r α c b' f → ¬ CallMeetsRests r α c Ξ f t := fun mf R => callMeetsRim_none B (mf.at D t).1.foll R.2
  have ins := B.1 b' l' (D.lead' t)
  rcases ins.lt_or_eq with neg | zero
  swap
  · refine .inr (.inl ⟨zero.ge, ?_, fun h => absurd h (by rw [zero]; exact lt_irrefl _)⟩)
    rcases W with ⟨k, s, s', mk, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨k1, k2⟩, -, k3⟩ | ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨h, -⟩
    · have pk := (callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)).1
      change offs b' (CallMeetsServeSig r α c b' Ξ k).1 < 0 at pk
      rw [k1, parted_offs_ray hb] at zero
      have z := (mul_eq_zero.1 zero).resolve_right pk.ne
      have z' : s' = 0 := le_antisymm (not_lt.1 fun pos => none mk (k3 z pos)) s0'
      rw [k2, z', parted_offs_ray hb, zero_mul]
    · exact zero.ge.trans h
    · exact h.2
    · exact h zero.ge
    · rw [h.1]; exact zero.ge
  rcases callMeetsRim_inside B D ex neg with h | ⟨-, j, σ, mj, ⟨σ0, σ1⟩, e0⟩
  · exact .inl h
  refine .inr (.inr ⟨neg, ?_⟩)
  have pj := callMeetsLeft_point (Ξ := Ξ) D mj (callMeetsServe_rk j)
  have hj := callMeetsLeft_ray (b := b') σ0 σ1 pj.2.1.le
  have hj1 : Ξ - 1 / 3 ≤ (plc r α c t l').2 := by rw [e0]; exact pj.2.2.trans hj.1
  have hj2 : (plc r α c t l').2 ≤ Ξ := by rw [e0]; exact hj.2
  obtain ⟨qu, disc⟩ := callMeetsRim_quiet (Ξ := Ξ) D mj σ0 σ1
  rw [← e0] at qu disc
  have level : (tgt r α c t l').2 = (plc r α c t l').2 → offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 → SevenRowGroups.Calm e w.1.col b' Ξ (plc r α c t l') (tgt r α c t l') := fun h1 h2 γ g0 g1 => by
    have o1 : offs b' (partWay (plc r α c t l') (tgt r α c t l') γ).1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [part_fst]; exact offs_mix hb _ _ _
    have y1 : (partWay (plc r α c t l') (tgt r α c t l') γ).2 = (plc r α c t l').2 := by rw [part_snd, h1]; ring
    have le : offs b' (plc r α c t l').1 ≤ offs b' (partWay (plc r α c t l') (tgt r α c t l') γ).1 := by rw [o1]; exact mix_ge g0 g1 le_rfl h2
    rcases le.eq_or_lt with h | lt
    · rwa [show partWay (plc r α c t l') (tgt r α c t l') γ = plc r α c t l' from Prod.ext (SevenReturns.offs_inj hb h.symm) y1]
    by_cases pos : 0 ≤ offs b' (partWay (plc r α c t l') (tgt r α c t l') γ).1
    · exact .inl pos
    refine .inr (.inr (.inr (.inl ?_)))
    rw [y1]
    rw [not_le] at pos
    nlinarith
  rcases W with ⟨k, s, s', mk, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨k1, k2⟩, -, -⟩ | ⟨h1, h2⟩ | h | ⟨h, -⟩ | ⟨⟨h1, h2⟩, y, h3⟩
  · have pk := callMeetsLeft_point (Ξ := Ξ) D mk (callMeetsServe_rk k)
    have hk := callMeetsLeft_ray (b := b') s0' s1' pk.2.1.le
    refine ⟨fun γ g0 g1 => ?_, ⟨hj1, hj2⟩, by rw [k2]; exact pk.2.2.trans hk.1, by rw [k2]; exact hk.2⟩
    rw [k1, k2, mix_onWay]
    exact (callMeetsRim_quiet D mk (mix_ge g0 g1 s0 s0') (mix_le g0 g1 s1 s1')).1
  · exact ⟨level h1 h2, ⟨hj1, hj2⟩, by rw [h1]; exact hj1, by rw [h1]; exact hj2⟩
  · exact absurd h.1 (not_le.2 neg)
  · exact absurd h.1 (not_lt.2 hj1)
  · exfalso
    obtain ⟨f, -, -, fy, -, ⟨hf, of⟩, -⟩ := others_of (team_le D B.1) D.even n8 (D.lead' t).1 y
    have mf : Mate r α c b' f := Mate.of D ⟨inner_of (team_le D B.1) hf, of⟩
    exact none mf (h3 f mf fy).1

/-- **What is left of the final phase**, a condition on the one state at `t` about **one follower `f`**: `f` is above its row, at a height that is not allowed for a true caller; the leader `p` of its half is, with its target, strictly under `Ξ`; and both leaders are exactly on their base columns, with no
target strictly inside, or `f` is astray: exactly on the row of another colour, all other followers being exactly on their rows. -/
def CallMeetsRimLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f, (Inner w.1.n (plc r α c 0 f).1 ∧ ¬ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f)) ∧ rowOf w.1.col Ξ f < (plc r α c t f).2 ∧
    (∃ β p, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ (plc r α c t p).2 < Ξ ∧ (tgt r α c t p).2 < Ξ) ∧
    ((((plc r α c t l).1 = b ∧ 0 ≤ offs b (tgt r α c t l).1) ∧ (plc r α c t l').1 = b' ∧ 0 ≤ offs b' (tgt r α c t l').1) ∨ CallMeetsRimAstray r α c Ξ f t)

/-- **Containment**: it is a part of `CallMeetsFinalLeft`, its first case. -/
theorem CallMeetsRimLeft.old (h : CallMeetsRimLeft r α c b b' Ξ l l' t) : CallMeetsFinalLeft r α c e b b' Ξ l l' t := by
  obtain ⟨f, h, -⟩ := h
  exact .inl ⟨f, h⟩

/-- **Of `CallMeetsFinalLeft` only this is left** at a final phase, if no follower is called lower than its row and both leaders have their ways. -/
theorem callMeetsRim_left (F : CallMeetsFinalLeft r α c e b b' Ξ l l' t) (B : CallMeetsLastFinal r α c Ξ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (falls : ∀ i, Inner w.1.n (plc r α c 0 i).1 → (tgt r α c t i).2 ≤ (plc r α c t i).2) (no : ¬ CallMeetsLastSunk r α c Ξ t)
    (ex : ∀ i, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ (plc r α c t f).2 = rowOf w.1.col Ξ f) (A : CallMeetsRimHeld r α c b Ξ l t ∧ CallMeetsRimWay r α c b Ξ l t) (A' : CallMeetsRimHeld r α c b' Ξ l' t ∧ CallMeetsRimWay r α c b' Ξ l' t) : CallMeetsRimLeft r α c b b' Ξ l l' t := by
  have ge : ∀ f, Inner w.1.n (plc r α c 0 f).1 → rowOf w.1.col Ξ f ≤ (plc r α c t f).2 := fun f hf => (not_lt.1 fun h => no ⟨f, hf, h⟩).trans (falls f hf)
  -- the leader of the half of a follower above its row
  have under : ∀ {β p f}, Leads (plc r α c t) β p → CallMeetsRimHeld r α c β Ξ p t → Mate r α c β f → rowOf w.1.col Ξ f < (plc r α c t f).2 → (plc r α c t p).2 < Ξ ∧ (tgt r α c t p).2 < Ξ := fun {β p f} hp A mf up => by
    rcases A f mf with (R | R) | (h | h) | h
    · exact absurd R.2 (callMeetsRim_none B (D.inner t mf.1).foll)
    · exact absurd R.1 (not_le.2 up)
    · exact absurd h.1 (not_lt.2 (B.1 β p hp))
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨h.1.1, h.2.1⟩
  have lead : ∀ f, Inner w.1.n (plc r α c 0 f).1 → rowOf w.1.col Ξ f < (plc r α c t f).2 → ∃ β p, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ (plc r α c t p).2 < Ξ ∧ (tgt r α c t p).2 < Ξ := fun f hf up => by
    rcases callMeetsLeft_side D hf with o | o
    · exact ⟨b, l, ⟨D.lead t, o⟩, under (D.lead t) A.1 o up⟩
    · exact ⟨b', l', ⟨D.lead' t, o⟩, under (D.lead' t) A'.1 o up⟩
  have astray : (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ CallMeetsRimAstray r α c Ξ f t) → CallMeetsRimLeft r α c b b' Ξ l l' t := by
    rintro ⟨f, hf, S⟩
    obtain ⟨⟨d, hd, ne, h⟩, -⟩ := id S
    have g1 : gap w.1.col (plc r α c t) Ξ f = (rk (palette w.1.col) (w.1.col f) : ℝ) - rk (palette w.1.col) d := by
      show (plc r α c t f).2 - (Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = _
      rw [h]; unfold row; ring
    have g2 : 0 ≤ gap w.1.col (plc r α c t) Ξ f := sub_nonneg.2 (ge f hf)
    have lt : rk (palette w.1.col) d < rk (palette w.1.col) (w.1.col f) := lt_of_le_of_ne (by rw [g1] at g2; exact_mod_cast sub_nonneg.1 g2) fun h => ne (rk_eq_of_mem hd (mem_palette _ _) h)
    have g3 : 1 ≤ gap w.1.col (plc r α c t) Ξ f := by
      have : (rk (palette w.1.col) d : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast lt
      rw [g1]; linarith
    have up : rowOf w.1.col Ξ f < (plc r α c t f).2 := by
      have : 1 ≤ (plc r α c t f).2 - rowOf w.1.col Ξ f := g3
      linarith
    exact ⟨f, ⟨hf, fun h => by have := (abs_le.1 h.1).2; linarith⟩, up, lead f hf up, .inr S⟩
  rcases callMeetsRim_way B A.2 D.symm n8 ex with h | W
  · exact astray h
  rcases callMeetsRim_way B A'.2 D n8 ex with h | W'
  · exact astray h
  obtain ⟨f, hf, nf⟩ := (F.resolve_right fun h => h.elim (fun h => h W) fun h => h W')
  have ne : (plc r α c t f).2 ≠ rowOf w.1.col Ξ f := fun h => nf (by rw [show gap w.1.col (plc r α c t) Ξ f = 0 from sub_eq_zero.2 h]; exact .zero)
  have up := lt_of_le_of_ne (ge f hf) (Ne.symm ne)
  by_cases neg : offs b (plc r α c t l).1 < 0
  · rcases callMeetsRim_inside B D.symm ex neg with h | ⟨h, -⟩
    · exact astray h
    · exact absurd (h f hf) ne
  by_cases neg' : offs b' (plc r α c t l').1 < 0
  · rcases callMeetsRim_inside B D ex neg' with h | ⟨h, -⟩
    · exact astray h
    · exact absurd (h f hf) ne
  have R := W.resolve_right fun h => neg h.1
  have R' := W'.resolve_right fun h => neg' h.1
  exact ⟨f, ⟨hf, nf⟩, up, lead f hf up, .inl ⟨⟨base_of_offs D.b0 (le_antisymm (B.1 b l (D.lead t)) R.1), R.2.1⟩, base_of_offs D.b0' (le_antisymm (B.1 b' l' (D.lead' t)) R'.1), R'.2.1⟩⟩

/-! ## 4. The two stretches -/

/-- **The two together**, for a leader `p`. -/
def CallMeetsRimKeep (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := CallMeetsRimHeld r α c β Ξ p t ∧ CallMeetsRimWay r α c β Ξ p t

/-- One event. -/
theorem CallMeetsRimKeep.next (A : CallMeetsRimKeep r α c b' Ξ l' t) (E : CallMeetsRimStep r α c b' Ξ l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) : CallMeetsRimKeep r α c b' Ξ l' (t + 1) :=
  ⟨A.1.next A.2 E Op ht, A.2.next A.1 E Op ht⟩

/-- **While another follower than `g` rests at `Ξ`** each event is as `CallMeetsRimStep` says. -/
theorem callMeetsRim_step_ex (K : CallMeetsLeftBase r α c Ξ g t) (ex : CallMeetsLeftEx r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n)
    (stay : (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) : CallMeetsRimStep r α c b' Ξ l' g t := by
  have D := Op.duo
  have rg := row_under Ξ w.1.col g
  have low := K.low.1
  refine ⟨K.no_home D ex, ⟨K.inn, by linarith [SevenLastManyEightRest.row_low (w := w) Ξ g]⟩, .inl (by linarith [SevenLastManyEightRest.row_low (w := w) Ξ g]), fun f mf => K.falls f mf.1, fun f mf => ?_, fun hl hS => callMeetsServe_good K D ex hl hS⟩
  rcases callMeetsServe_foll K Op ht n8 stay ex mf.1 with k | ⟨⟨-, k⟩, h⟩
  · exact .inl k
  refine .inr ⟨k, ?_⟩
  by_cases fg : f = g
  · rw [fg]; exact .inl K.low
  obtain ⟨-, β, p, q, ⟨hp, mf'⟩, hq, h1⟩ := h fg
  obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D mf.1) mf'.2 mf.2
  obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
  exact .inr ⟨q, hq, h1⟩

/-- **While only the level `Ξ` is read** too. -/
theorem callMeetsRim_step_only (W : CallMeetsLastWin r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) : CallMeetsRimStep r α c b' Ξ l' g t := by
  have D := Op.duo
  have low := W.low.1
  refine ⟨W.only.1, ⟨W.inn, by linarith [SevenLastManyEightRest.row_low (w := w) Ξ g]⟩, .inl (by linarith [SevenLastManyEightRest.row_low (w := w) Ξ g]), fun f mf => W.falls f mf.1, fun f mf => ?_, fun hl hS => callMeetsLast_good W.only D hl hS⟩
  rcases callMeetsLast_foll W Op ht n8 mf.1 with k | ⟨⟨-, -, k⟩, -, β, p, q, ⟨hp, mf'⟩, hq, h1⟩
  · exact .inl k
  obtain rfl := own_unique hp.1 (D.lead' 0).1 (parted_on_col D mf.1) mf'.2 mf.2
  obtain rfl : p = l' := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
  exact .inr ⟨k, .inr ⟨q, hq, h1⟩⟩

/-- **While all followers of the half rest at `Ξ`** and `l'` has no good view. -/
theorem callMeetsRim_step_rest (home : ¬ ∃ H, HomeX (plc r α c t) H) (ig : Inner w.1.n (plc r α c 0 g).1) (low : (plc r α c t g).2 ≤ Ξ) (bad : ¬ Snd w.1.col (plc r α c t) l') (D : Duo r α c e b b' l l')
    (rest : ∀ f, Mate r α c b' f → CallMeetsRests r α c Ξ f t) (rest' : ∀ f, Mate r α c b' f → CallMeetsRests r α c Ξ f (t + 1)) : CallMeetsRimStep r α c b' Ξ l' g t := by
  refine ⟨home, ⟨ig, low⟩, .inr rest', fun f mf => by rw [(rest f mf).1], fun f mf => .inl ?_, fun _ hS => absurd hS bad⟩
  obtain ⟨γ, -, -, h⟩ := callRay_event D t f
  rw [(rest f mf).1, mix_self] at h
  rw [(rest' f mf).1, h, (rest f mf).1]

/-- **The way of `l'` at the departure**, all followers of its half being at `Ξ`: on a ray to a true signal point, not inwards; or not inside. -/
theorem callMeetsRim_first (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (rest : ∀ f, Mate r α c b' f → CallMeetsRests r α c Ξ f v) : CallMeetsRimWay r α c b' Ξ l' v := by
  by_cases hl : l' ∈ O
  · obtain ⟨-, γ, g0, g1, h⟩ := V.way l' hl
    have top : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by
      have ne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
      unfold PartedTop; rw [ite_eq_right ne, ite_eq_left rfl]
    have u := (V.lead.2 hl).1
    refine .inr (.inr (.inl ⟨?_, u⟩))
    rw [h, top]
    show 0 ≤ offs b' (b' + γ * ((tgt r α c v l').1 - b'))
    rw [offs_mix D.b0', offs_self]
    nlinarith
  obtain ⟨tm, hC⟩ := V.row
  obtain ⟨F, hF, iF⟩ := V.foll
  have sF := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D iF
  have S : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h.1
    exfalso
    have h1 := (abs_le.1 (F'.foll F (by rw [sF.1]; exact (D.inner v iF).foll)).2.1).2
    unfold gap at h1
    rw [sF.2 hF] at h1
    linarith [rowOf_le w.1.col Ξ F]
  have p1 : PartedSpot r α c b b' Ξ l l' O v l' = plc r α c v l' := by unfold PartedSpot; rw [ite_eq_right hl]
  have p2 : PartedAim r α c b b' Ξ l l' O v l' = tgt r α c v l' := by unfold PartedAim; rw [ite_eq_right hl]
  have hL : Leads (PartedSpot r α c b b' Ξ l l' O v) b' l' := ⟨(D.lead' v).1, by rw [p1]; exact (D.lead' v).2⟩
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, -, back⟩ := S.lead b' l' hL
  have tr : Inner w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 := inner_of tm hf
  have fi : Inner w.1.n (plc r α c 0 f).1 := by
    rcases Settle.inner_or D.n5 (D.cells 0) f with h | ⟨β, h⟩
    · exact h
    exfalso
    have hs : (PartedSpot r α c b b' Ξ l l' O v f).1 = β ∨ PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f := by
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
    · refine hf β h.1 ?_
      rw [hs]; unfold Near; norm_num
    · rw [hs] at tr
      exact D.inner 0 tr β h.1 h.2
  have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D fi
  have mf : Mate r α c b' f := ⟨fi, by rw [← D.column v fi, ← sf.1]; exact of⟩
  have hi : (PartedSpot r α c b b' Ξ l l' O v f).2 = Ξ := by
    by_cases hO : f ∈ O
    · exact sf.2 hO
    · unfold PartedSpot; rw [ite_eq_right hO]; exact (rest f mf).2
  have es : signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) b' Ξ f = CallMeetsServeSig r α c b' Ξ f := by unfold signalFor CallMeetsServeSig CallMeetsLeftSig; rw [sf.1, D.column v fi]
  refine .inl ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨by rw [← p1, e1, es], by rw [← p2, e2, es]⟩, fun h => ?_, fun _ _ => rest f mf⟩
  have h1 := back h
  rw [hi] at h1
  linarith [rowOf_le w.1.col Ξ f]

/-- **Up to the coincidence**, as `callMeetsLeft_meets` of task 8085, and there both leaders have the ways of this file. -/
theorem callMeetsRim_meets (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) : ∃ u, (v < u ∧ r.EpochsBetween (callMeetsWay N + restEpochs J N) u T) ∧
      CallHitLeftMeets r α c b b' Ξ l l' g u ∧ CallMeetsOut r α c b b' Ξ (plc r α c u l).2 l l' g u ∧ CallMeetsLeftFirst r α c b' Ξ l' u ∧ (tgt r α c u g).2 ≤ (plc r α c u g).2 ∧
      ((tgt r α c u l).2 = (plc r α c u l).2 ∧ offs b (plc r α c u l).1 ≤ offs b (tgt r α c u l).1) ∧ (offs b (plc r α c u l).1 < 0 ∧ -(1 / 3) ≤ offs b (plc r α c u l).1) ∧ CallMeetsRimKeep r α c b Ξ l u ∧ CallMeetsRimKeep r α c b' Ξ l' u := by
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
  have calm : ∀ {τ}, (∀ f, Mate r α c b' f → CallMeetsRests r α c Ξ f τ) → CallMeetsRimHeld r α c b' Ξ l' τ := fun h y my => .inl (.inl (h y my))
  have run : ∀ τ, v ≤ τ → τ ≤ u → (CallHitLeftWait r α c b Ξ l g (tgt r α c v l) τ ∧ CallMeetsLane r α c b Ξ l g (tgt r α c v l) τ) ∧ CallMeetsLeftFirst r α c b' Ξ l' τ ∧ CallMeetsRimWay r α c b' Ξ l' τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨W, start⟩, callMeetsLeft_first D V fun f mf => (W.rest f mf.1 (other f mf)).2, callMeetsRim_first D V fun f mf => W.rest f mf.1 (other f mf)⟩
    | succ τ h1 ih =>
      intro h2
      obtain ⟨⟨W', P⟩, P', Q⟩ := ih (by omega)
      have no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g τ := by
        rcases h1.eq_or_lt with rfl | h1
        · exact fun M => absurd up (not_lt.2 M.right.2)
        · exact first τ h1 (by omega)
      have W₁ := W'.next Op (by omega) n8 C no
      have home := W'.no_home D C
      have bad := W'.bad D n8 C no (D.lead' τ)
      have R := fun f mf => W'.rest f mf.1 (other f mf)
      exact ⟨⟨W₁, P.next Op (by omega) n8 C W' no⟩, P'.next Op (by omega) home bad W'.first.1.1 W'.deep.2.2.le,
        Q.next (calm R) (callMeetsRim_step_rest home W'.first.1.1 W'.deep.2.2.le bad D R fun f mf => W₁.rest f mf.1 (other f mf)) Op (by omega)⟩
  obtain ⟨⟨W', P⟩, P', Q⟩ := run u vu.le le_rfl
  have L := P.level D M
  have Mo := P.out D n8 W' M
  refine ⟨u, ⟨vu, epochs_earlier uq E₂⟩, M, Mo, P', W'.deep.2.1, L.1, ⟨L.2.1, L.2.2.2.2⟩, ⟨fun y my => .inl ?_, .inr (.inl L.1)⟩, calm fun f mf => M.rest f mf.1 (other f mf), Q⟩
  by_cases yg : y = g
  · rw [yg]; exact .inr ⟨M.right.1.le, M.right.2⟩
  · exact .inl (M.rest y my.1 yg)

/-! ## 5. The first time -/

/-- **What follows**, up to `T`: `CallMeetsFinalNext` of task 8152, where at the first time the final phase is read only with `CallMeetsRimLeft`, or while a follower is called lower than its row. -/
def CallMeetsRimNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (d : Prop) (t T : ℕ) : Prop :=
  ∃ t', (t < t' ∧ t' ≤ T) ∧ (∀ τ, t ≤ τ → τ < t' → CallMeetsLastOnly r α c Ξ τ) ∧ CallMeetsLastTurn r α c b Ξ l t' ∧ (d → CallMeetsLastFinal r α c Ξ t' ∨ CallMeetsLastSunk r α c Ξ t') ∧
    (CallMeetsLastFinal r α c Ξ t' → CallMeetsRimLeft r α c b b' Ξ l l' t' ∨ CallMeetsLastSunk r α c Ξ t')

/-- **Containment.** -/
theorem CallMeetsRimNext.old {d : Prop} (h : CallMeetsRimNext r α c b b' Ξ l l' d t T) : CallMeetsFinalNext r α c e b b' Ξ l l' d t T := by
  obtain ⟨t', h1, h2, h3, h4, h5⟩ := h
  exact ⟨t', h1, h2, h3, h4, fun F => (h5 F).imp CallMeetsRimLeft.old id⟩

/-- **With `d`**: at the first time a follower is called lower than its row, or the final phase is read with `CallMeetsRimLeft`. -/
theorem CallMeetsRimNext.left (h : CallMeetsRimNext r α c b b' Ξ l l' True t T) :
    ∃ t', (t < t' ∧ t' ≤ T) ∧ (∀ τ, t ≤ τ → τ < t' → CallMeetsLastOnly r α c Ξ τ) ∧ (CallMeetsLastSunk r α c Ξ t' ∨ CallMeetsLastFinal r α c Ξ t' ∧ CallMeetsRimLeft r α c b b' Ξ l l' t') := by
  obtain ⟨t', h1, h2, -, h4, h5⟩ := h
  refine ⟨t', h1, h2, ?_⟩
  rcases h4 trivial with F | sk
  · exact (h5 F).symm.imp id fun L => ⟨F, L⟩
  · exact .inl sk

/-- **From the last call**, as `callMeetsFinal_next` of task 8152, both leaders having their ways at `s`. -/
theorem callMeetsRim_next {d : Prop} (Z : CallMeetsAloneNone r α c Ξ l g s) (L : CallMeetsAloneLast r α c Ξ g z s) (K : CallMeetsLeftBase r α c Ξ g s) (Lh : CallMeetsLastHigh r α c b Ξ l s) (A : CallMeetsRimKeep r α c b Ξ l s ∧ CallMeetsRimKeep r α c b' Ξ l' s)
    (on : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → f ≠ y' → (plc r α c s f).2 = rowOf w.1.col Ξ f) (hd : d → y' = y) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) s T) : CallMeetsRimNext r α c b b' Ξ l l' d s T := by
  have D := Op.duo
  have hu := callMeetsLast_hues C
  obtain ⟨t, ⟨h1, h2⟩, first, B, hd', fin⟩ := callMeetsFinal_next Z L K Lh on hd Op n8 hH hN hJ C hE
  refine ⟨t, ⟨h1, h2⟩, first, B, hd', fun F => ?_⟩
  have run : ∀ τ, s ≤ τ → τ ≤ t → (CallMeetsLeftBase r α c Ξ g τ ∧ ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c τ i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c τ i).2) ∧
      (CallMeetsRimKeep r α c b Ξ l τ ∧ CallMeetsRimKeep r α c b' Ξ l' τ) ∧ (CallMeetsLastSunk r α c Ξ τ ∨ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y ∧ f ≠ y' → (plc r α c τ f).2 = rowOf w.1.col Ξ f) := by
    intro τ h3
    induction τ, h3 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨K, Z.1.2.2⟩, A, .inr fun f hf n => on f hf n.1 n.2.1 n.2.2⟩
    | succ τ h3 ih =>
      intro h4
      obtain ⟨⟨K', fl⟩, ⟨A1, A2⟩, o⟩ := ih (by omega)
      have W : CallMeetsLastWin r α c Ξ g τ := ⟨K', first τ h3 (by omega), hu, fl⟩
      exact ⟨callMeetsLast_base_next W Op (by omega) n8, ⟨A1.next (callMeetsRim_step_only W Op.symm (by omega) n8) Op.symm (by omega), A2.next (callMeetsRim_step_only W Op (by omega) n8) Op (by omega)⟩, callMeetsLast_on W Op (by omega) n8 o⟩
  obtain ⟨⟨K', -⟩, ⟨A1, A2⟩, o⟩ := run t h1.le le_rfl
  by_cases sk : CallMeetsLastSunk r α c Ξ t
  · exact .inr sk
  refine .inl (callMeetsRim_left ((fin F).resolve_right sk) F D n8 K'.falls sk (fun i => ?_) A1 A2)
  obtain ⟨f, hf, m1, m2, m3, m4⟩ := callMeetsLast_fifth D n8 (team_le D F.1) z y y' i
  exact ⟨f, hf, m4, o.resolve_left sk f hf ⟨m1, m2, m3⟩⟩

/-- **From `CallMeetsLeftCore`**, as `callMeetsFinal_core` of task 8152, with `CallMeetsRimNext`. -/
theorem callMeetsRim_core {T₁ : ℕ} (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s) (A : CallMeetsRimKeep r α c b Ξ l s ∧ CallMeetsRimKeep r α c b' Ξ l' s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsRimNext r α c b b' Ξ l l' True t T := by
  have le := epochs_le hE'
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I', A⟩, Z | ⟨ex, -, -, d, X, V⟩⟩ := callMeetsAlone_last (I := fun t => CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t ∧ CallMeetsRimKeep r α c b Ξ l t ∧ CallMeetsRimKeep r α c b' Ξ l' t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex stay => ⟨I.1.next Op₁ h2.le n8 C ex, callMeetsLast_high_ex I.2.1 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex, I.2.2.1.next (callMeetsRim_step_ex I.1.toCallMeetsLeftBase ex Op₁.symm h2.le n8 stay) Op₁.symm h2.le,
      I.2.2.2.next (callMeetsRim_step_ex I.1.toCallMeetsLeftBase ex Op₁ h2.le n8 stay) Op₁ h2.le⟩) ⟨K, L, A⟩ ex P F hE
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, hy⟩ := Lz.two Z.1 I Op.duo
    exact ⟨t, h, I, Z, callMeetsRim_next (y := y) (y' := y) Z Lz I.toCallMeetsLeftBase I' A (fun f hf n1 n2 _ => hy f hf n1 n2) (fun _ => rfl) Op n8 hH hN hJ C (epochs_earlier h.2 hE')⟩
  · exact absurd V (I.no_views Op.duo C ex)

/-- **From `CallMeetsDropCore`**, as `callMeetsFinal_dropCore` of task 8152, with `CallMeetsRimNext`. -/
theorem callMeetsRim_dropCore {T₁ : ℕ} (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s) (A : CallMeetsRimKeep r α c b Ξ l s ∧ CallMeetsRimKeep r α c b' Ξ l' s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsRimNext r α c b b' Ξ l l' False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := by
  have le := epochs_le hE'
  have D := Op.duo
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I', A⟩, k⟩ := callMeetsAlone_last (I := fun t => CallMeetsDropCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t ∧ CallMeetsRimKeep r α c b Ξ l t ∧ CallMeetsRimKeep r α c b' Ξ l' t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex stay => ⟨I.1.next Op₁ h2.le n8 stay ex, callMeetsLast_high_ex I.2.1 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex, I.2.2.1.next (callMeetsRim_step_ex I.1.toCallMeetsLeftBase ex Op₁.symm h2.le n8 stay) Op₁.symm h2.le,
      I.2.2.2.next (callMeetsRim_step_ex I.1.toCallMeetsLeftBase ex Op₁ h2.le n8 stay) Op₁ h2.le⟩) ⟨K, L, A⟩ ex P F hE
  refine ⟨t, h, I, k.imp (fun Z => ⟨Z, ?_⟩) ?_⟩
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, y', hy⟩ := Lz.three Z.1 I D
    exact callMeetsRim_next Z Lz I.toCallMeetsLeftBase I' A hy False.elim Op n8 hH hN hJ C (epochs_earlier h.2 hE')
  rintro ⟨⟨z, ⟨iz, zg⟩, hz⟩, R⟩
  obtain ⟨-, -, d, X, V⟩ := id R
  refine ⟨R, I.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_⟩
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-! ## 6. The smaller residual -/

/-- **The states that are left**: `CallMeetsFinalStates` of task 8152, with `CallMeetsRimNext` in place of `CallMeetsFinalNext`. -/
def CallMeetsRimStates (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (u t T : ℕ) : Prop :=
  (CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsRimNext r α c b b' Ξ l l' True t T) ∨
    CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsRimNext r α c b b' Ξ l l' False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t)

/-- **Containment.** -/
theorem CallMeetsRimStates.old {u : ℕ} (h : CallMeetsRimStates r α c b b' Ξ a l l' g u t T) : CallMeetsFinalStates r α c e b b' Ξ a l l' g u t T :=
  h.imp (fun h => ⟨h.1, h.2.1, h.2.2.old⟩) fun h => ⟨h.1, h.2.1, h.2.2.imp (fun k => ⟨k.1, k.2.old⟩) id⟩

/-- **What follows the coincidence**, up to `T`: `CallMeetsFinalAfter` of task 8152, with `CallMeetsRimStates` in place of `CallMeetsFinalStates`. -/
def CallMeetsRimAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u, v < u ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧
    (∃ t, (u ≤ t ∧ t ≤ T) ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)) ∧ ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsRimStates r α c b b' Ξ a l l' g u t T

/-- **Containment**: it implies the condition of task 8152. -/
theorem CallMeetsRimAfter.old (h : CallMeetsRimAfter r α c b b' Ξ a l l' g v T) : CallMeetsFinalAfter r α c e b b' Ξ a l l' g v T := by
  obtain ⟨u, h1, h2, h3, t, h4, h5⟩ := h
  exact ⟨u, h1, h2, h3, t, h4, h5.old⟩

/-- **The exact hit, any place and target of `l'`**: the start is over in time, or `CallMeetsRimAfter`. -/
theorem callMeetsRim_exact {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀)
    (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) : CallMeetsRimAfter r α c b b' Ξ a l l' g v T := by
  have D := Op.duo
  have le₁ := epochs_le hE₁
  have le := (epochs_le hE').trans le₁
  have Op₀ : Opn r α c e b b' l l' T₀ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, ⟨neg, near⟩, Ku⟩ := callMeetsRim_meets Op₀ n8 hH hN hJ C V dn A hE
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
    obtain ⟨t', h4, h5⟩ := callMeetsRim_dropCore K ex Op n8 hH hN hJ C top Lh Ku Mo.floor E' hE₁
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
    obtain ⟨t', h4, h5⟩ := callMeetsRim_core K ex Op n8 hH hN hJ C top Lh Ku Mo.floor E' hE₁
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inl h3⟩, t', ⟨h4.1, h4.2.trans le₁⟩, .inl h5⟩

/-- **After every exact hit `CallMeetsRimAfter` holds**, up to `T`, for either leader. -/
def CallMeetsRimAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsRimAfter r α c β β' Ξ a p p' g v T

/-- It contains the condition of task 8152. -/
theorem CallMeetsRimAll.old (h : CallMeetsRimAll r α c b b' Ξ a l l' O v T) : CallMeetsFinalAll r α c e b b' Ξ a l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsRimAll` holds at every departure**, girt team or not. -/
theorem callMeetsRim_all {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀) (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) : CallMeetsRimAll r α c b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsRim_exact Op n8 hH hN hJ C V dn A hE hE' hE₁
  · exact callMeetsRim_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE hE' hE₁
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsFinalRest` of task 8152, with `CallMeetsRimAll` after the departure. -/
def CallMeetsRimRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsRimAll r α c b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8152. -/
theorem CallMeetsRimRest.old (h : CallMeetsRimRest r α c b b' H Ξ a e l l' s t T) : CallMeetsFinalRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsFinalJoin` epochs, or in the first two epochs a leader calls and `CallMeetsRimRest` holds. -/
theorem callMeetsRim_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsFinalJoin w.1.n J N (SevenStartEnds.size δ w.1)) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsRimRest r α c b b' H Ξ a e l l' s t T := by
  have hJ' : Hₗ + 8 * (palette w.1.col).card + 10 ≤ ((J + (callMeetsServeEpochs w.1.n J N + callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) : ℕ) : ℝ) * (δ / α) := by
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (callMeetsServeEpochs w.1.n J N + callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1))) D.step_pos.le
    push_cast at h0 ⊢
    linarith
  refine callMeetsLeft_over_or_of D n8 hF hH hN hJ' C S F hk hE fun Op _ _ _ V h => ?_
  obtain ⟨T₀, E, E'⟩ := epochs_add _ (epochs_fewer h (callMeetsServe_more J _ N))
  obtain ⟨T₁, E', E₁⟩ := epochs_add _ E'
  exact callMeetsRim_all Op n8 hH hN hJ C V E E' E₁

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsFinal_over_or_never` of task 8152, with `CallMeetsRimRest` in place of `CallMeetsFinalRest`.
The clause with `CallMeetsRimRest` speaks only of rounds with `callMeetsFinalJoin` epochs left before `T`; the hypothesis on the epochs does not promise that there are such rounds. -/
theorem callMeetsRim_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsFinalJoin w.1.n J N (SevenStartEnds.size δ w.1)) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsRimRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsServe_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsRim_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsRim
end
