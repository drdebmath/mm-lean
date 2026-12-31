module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallHit

/-!
# Even teams, C1 with three or more colours: the exact hit, and the one coincidence that can follow it

Hub task 8023, after 8005 (`SevenLastManyEightCallHit.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallHitLeft` becomes smaller.  Item (1) of the task, the exact hit with `l'` not in `O`, is not
closed: it is over in time, or one state, the coincidence below, comes later.  Items (2), (3) and (4) are open.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` let `l`, `l'` be the leaders of the halves of `b`, `b'`, and `O` the set of the robots with old targets.  **The exact hit** (`CallHitLeftExact`): a follower `g`, the nearest of its half (the one of `b`),
has left `Ξ` downwards; all other followers rest at `Ξ`; `l` is not in `O`, and its target is not the signal point for `g`.  Nothing is said of `l'`: it may be in `O` or not, on its ray, at rest or under way.

**Then the start is over within `restEpochs` epochs, or at one time `u` after `v` the coincidence `CallHitLeftMeets` holds** (`callHitLeft_exact`), a condition on the places and targets at `u` alone:

* all followers but `g` still rest at `Ξ`; `g` stands **exactly on its own row**, with its target there or lower;
* `l` has come past a signal point for `g` of a rank `q` **larger** than its own: with its target it is not above it and not inside it;
* `l` is **on the ray to a signal point for the next follower `k`** of its half, not on top;
* `l'` is on top, or **on the ray to a signal point for the nearest follower `k'`** of its half;
* of the ranks of these two rays, for `k` and `k'`, one at least is the true one.

`g` may be called any number of times before, for any ranks, and the leaders may do what they like.

## Why

* A robot other than `g` sees the true colour of `g`.  While the others are at `Ξ`, a service that fits its view has the level `Ξ` (`callLast_level` of task 7983), so `g` is exactly on its row, or `l` is on the signal point for `g` of the true rank
  (`callHitLeft_fit`).  No final phase fits (`callHit_rows` of task 8005).
* `l` never comes to that signal point (`CallHitLeftWait.miss`): it goes first to a point of the ray that is less far inside, and as long as it has no good view it goes only down or outwards.
* `g` has a target on its row or lower only if it was called for a rank larger than its own; `l` was then on the signal point of this rank, and since then it is not above it and not inside it.  So it is under the ray for `g` (`callHitLeft_deeper`), and
  a service needs it on the ray of the next follower.
* So without the coincidence no leader ever has a good view and no follower but `g` changes its target; `g` only sinks, not lower than its lowest row; the start is over by `dark_over`.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so `False` as a conclusion
says that the start is over up to `T`.  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Wait* is `W : CallHitLeftWait`; *No* is
`no : ¬ CallHitLeftMeets` at the time of the state.  For one state: *Team* is `tm`, `ho` (`n` even); *Fits* is `hI` (a service fits the shown places).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callHitLeft_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `restEpochs` epochs from `v` to `T` | PROVED here, over time: `CallHitLeftMeets` at some `u`, `v < u ≤ T` |
| **`callHitLeft_free`** | Open, Eight, Low, Sizes, Cast, Off, `restEpochs` epochs from `v` | PROVED here, over time: `CallHitLeftFree`, for either leader |
| **`callHitLeft_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `CallHitLeftRest` |
| **`callHitLeft_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallHitLeftRest` are OPEN |
| **`CallHitLeftRest.old`** | `h` (the new residual) | PROVED here: containment in the one of task 8005 |
| **`callHitLeft_read`** | Duo, Off, Down, `rest` (all followers but `g` rest at `Ξ` or on their rows), `hl : l ∉ O`, `aim` (the target of `l` is not the signal point for `g`), `h : CallRestFree`, `h' : CallLastFree`, `h'' : CallHitFree`, `h₃ : CallHitLeftFree` | PROVED here: `l'` is not in `O` and on a ray of its half, and the coincidence comes at some `u`, `v < u ≤ T` |
| `CallHitLeftExact.not_over` | Duo, Eight, Cast, Off, Down, Exact | PROVED here, one state: the start is not over at `v` |
| `CallHitLeftExact.wait` | Duo, Off, Down, Exact | PROVED here, one state: Wait at `v` |
| `CallHitLeftWait.ends` | Open, Eight, Low, Sizes, Cast, Wait at `s`, `no` (no coincidence from `s` to `T`), `darkEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallHitLeftWait.next` | Open, Now, Eight, Cast, Wait, No | PROVED here, one event |
| `CallHitLeftWait.lead` | Duo, Wait, `hB` (no home line, and `l` has no good view) | PROVED here, one event |
| `CallHitLeftWait.call` | Open, Now, Eight, Cast, Wait | PROVED here, one event |
| `CallHitLeftWait.stay` | Open, Now, Eight, Cast, Wait, No, `hi`, `gi` (a follower other than `g`) | PROVED here, one event |
| `CallHitLeftWait.bad` | Duo, Eight, Cast, Wait, No, `hp` (a leader) | PROVED here, one state |
| `CallHitLeftWait.closed` | Duo, Eight, Cast, Wait, No, `tm`, `gi` (the viewer is not `g`), `hc`, `cf` (the shown colours are in the palette, and right for all followers but the viewer) | PROVED here, one state |
| `CallHitLeftWait.at`, `CallHitLeftWait.no_home`, `CallHitLeftWait.miss` | Wait; and Duo with `tm` in the first, Duo and Cast in the second | PROVED here, one state |
| `callHitLeft_ex` | Cast | PROVED here |
| `callHitLeft_fit` | Team, Eight, `hl` (`l` leads the half of `b`), `low` (`l` is not above `Ξ`), `all` (all followers but `g` are at `Ξ`), `hg`, `lt` (`g` is of this half, under `Ξ`), `no` (`l` is not on the signal point for `g`), `hc`, `cg` (the shown colours are in the palette, that of `g` is right), Fits | PROVED here, one state |
| `callHitLeft_reach` | `hp` (a leader), Fits, `lv` (its level is `Ξ`) | PROVED here, one state |
| `callHitLeft_deeper` | `5 ≤ n`, `n` even, a base, a follower's column of its half, ranks `1 ≤ q < q' ≤ κ` | PROVED here |
| `CallHitLeftPast`, `CallHitLeftMeets`, `CallHitLeftWait`, `CallHitLeftExact`, `CallHitLeftFree`, `CallHitLeftRest` | | DEFINED |
| What follows the coincidence `CallHitLeftMeets` | | OPEN |
| `CallHitLeftRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches the exact hit, the coincidence, `CallHitGoes` or `CallHitLeftRest` is given in Lean, and none is known to us; no run was searched.  So it is **not** proved that the new residual is strictly smaller on the states that runs reach.
Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallHitLeftRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit the
  coincidence comes, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the exact hit without the coincidence;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **After the coincidence** (hand remarks, not theorems).  A service fits a view again.  If the target of `g` is lower than its row, `g` leaves the row within an epoch, but until then the other robots may act many times: `l` and `l'` can go on and call.
  If its target is its row, `g` stays there, and the service may go on as it should.  Both are open.
* **`CallHitLeftFree` speaks of a time after `v`**, up to `T`, not of the state at `v`: whether the coincidence comes depends on the scheduler, since `l'` may look late.  The coincidence itself is a condition on one state.  Cases 3 and 4 of the residual speak, as
  in task 7892, also of a later time up to `T`.
* So `callHitLeft_over_or` and `callHitLeft_over_or_never` keep an alternative.
* `CallHitLeftRest` does not repeat the conditions of `OldLoose` on times after `t`.
* **Items (2), (3) and (4) of the task**: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `callHitLeft_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallHitLeft

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix offs_inj)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate)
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

/-! ## 1. Places: what a service asks when all followers but `g` are at `Ξ` -/

section places

variable {n m κ : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β Ξ v X u : ℝ} {l l' g p : Fin n} {c : Fin n → Fin m} {S z : ℝ × ℝ} {q q' : ℕ}

/-- **Where a leader is in a service of the level `Ξ`**: on top, or on the ray to a signal point for a follower of its half, all nearer ones of which are on the rows of their shown colours. -/
theorem callHitLeft_reach (hp : Leads x β p) (hI : InService n (palette col) (Shown x c v) X) (lv : X + v = Ξ) :
    x p = (β, Ξ) ∨ ∃ k s, (Foll n (x k).1 ∧ Own β (x k).1) ∧ (0 ≤ s ∧ s ≤ 1) ∧ x p = onWay β Ξ (sig n (palette col).card β Ξ (x k).1 (rk (palette col) (c k))) s ∧
      ∀ j, Foll n (x j).1 → Own β (x j).1 → |(x j).1 - β| < |(x k).1 - β| → (x j).2 = row Ξ (rk (palette col) (c j)) := by
  rcases hI.2.2 β hp.1 _ (Shown.mem p) hp.2 with h | ⟨y, hy, hw, oy, ⟨s, s0, s1, e1, e2⟩, hr⟩
  · have h1 : (x p).1 = β := (Prod.ext_iff.1 h).1
    have h2 : (x p).2 - v = X := (Prod.ext_iff.1 h).2
    exact .inl (Prod.ext h1 (by show (x p).2 = Ξ; linarith))
  obtain ⟨k, rfl⟩ := Shown.ex hy
  have e1 : (x p).1 - β = s * ((sig n (palette col).card β Ξ (x k).1 (rk (palette col) (c k))).1 - β) := e1
  have e2 : (x p).2 - v - X = s * ((sig n (palette col).card β X (x k).1 (rk (palette col) (c k))).2 - X) := e2
  have e3 : (sig n (palette col).card β X (x k).1 (rk (palette col) (c k))).2 - X = (sig n (palette col).card β Ξ (x k).1 (rk (palette col) (c k))).2 - Ξ := by
    unfold sig; ring
  rw [e3] at e2
  refine .inr ⟨k, s, ⟨hw, oy⟩, ⟨s0, s1⟩, Prod.ext ?_ ?_, fun j hj oj near => ?_⟩
  · show (x p).1 = β + s * _; linarith
  · show (x p).2 = Ξ + s * _; linarith
  · have h5 : (x j).2 - v = X - ((rk (palette col) (c j) : ℝ) + 1 / 2) := hr _ (Shown.mem j) hj oj near
    show (x j).2 = Ξ - ((rk (palette col) (c j) : ℝ) + 1 / 2)
    linarith

/-- **A larger rank is strictly lower** on the circle of the signal points for one column. -/
theorem callHitLeft_deeper (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (h1 : 1 ≤ q) (h : q < q') (h2 : q' ≤ κ) :
    offs b (sig n κ b Ξ u q).1 < offs b (sig n κ b Ξ u q').1 ∧ (sig n κ b Ξ u q').2 < (sig n κ b Ξ u q).2 := by
  have s := sig_point (Ξ := Ξ) hn ho hb hu o hf h1 (h.le.trans h2)
  have s' := sig_point (Ξ := Ξ) hn ho hb hu o hf (h1.trans h.le) h2
  have k1 : offs b (sig n κ b Ξ u q).1 < offs b (sig n κ b Ξ u q').1 := by
    obtain ⟨i, i1, i2, -, H⟩ := SevenLastPairLost.sig_polar hn ho hb hu o hf κ
    rw [((H q).2 h1 (h.le.trans h2) Ξ).1, ((H q').2 (h1.trans h.le) h2 Ξ).1]
    have h3 : theta n κ i q < theta n κ i q' := by
      have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have k0 : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
      have qq : (q : ℝ) < q' := by exact_mod_cast h
      unfold theta
      exact mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (mul_pos n0 k0))
    have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (theta_mem i1 i2 h1 (h.le.trans h2)).1.le (by linarith [(theta_mem i1 i2 (h1.trans h.le) h2).2, Real.pi_pos]) h3
    linarith
  exact ⟨k1, by nlinarith [s.1, s.2.1, s.2.2.2, s'.1, s'.2.1, s'.2.2.2]⟩

/-- **A service with all followers but `g` at `Ξ`**, shown with the colour of `g`, the leader `l` of `g` not on the signal point for `g`: `g` is exactly on its row, and both leaders are on top or on such rays of the level `Ξ`. -/
theorem callHitLeft_fit (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (low : (x l).2 ≤ Ξ) (all : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ)
    (hg : Foll n (x g).1 ∧ Own b (x g).1) (lt : (x g).2 < Ξ) (no : x l ≠ sig n (palette col).card b Ξ (x g).1 (rk (palette col) (col g))) (hc : ∀ j, c j ∈ palette col) (cg : c g = col g)
    (hI : InService n (palette col) (Shown x c v) X) :
    (x g).2 = rowOf col Ξ g ∧ ∀ β p, Leads x β p → x p = (β, Ξ) ∨ ∃ k s, (Foll n (x k).1 ∧ Own β (x k).1) ∧ (0 ≤ s ∧ s ≤ 1) ∧
      x p = onWay β Ξ (sig n (palette col).card β Ξ (x k).1 (rk (palette col) (c k))) s ∧ ∀ j, Foll n (x j).1 → Own β (x j).1 → |(x j).1 - β| < |(x k).1 - β| → j = g := by
  have lv := callLast_level tm ho n8 hl low all hc hI
  constructor
  · rcases svc_any tm hl hg.1 hg.2 hI with h | h | ⟨-, h⟩
    · linarith
    · rw [lv, cg] at h; exact h
    · rw [lv, cg] at h; exact (no h).elim
  · intro β p hp
    refine (callHitLeft_reach hp hI lv).imp id fun ⟨k, s, h1, h2, h3, h4⟩ => ⟨k, s, h1, h2, h3, fun j hj oj near => ?_⟩
    by_contra jg
    have h5 := h4 j hj oj near
    have h6 := row_below (col := col) Ξ (c j) (hc j)
    rw [← h5, all j hj jg] at h6
    linarith

end places

/-! ## 2. The states -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v q : ℕ} {O : Finset (Fin w.1.n)} {z₀ : ℝ × ℝ}

/-- The leader `l` is, with its target, not above and not inside the signal point of the rank `q` for `g`. -/
def CallHitLeftPast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (q t : ℕ) : Prop :=
  ((plc r α c t l).2 ≤ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).2 ∧ (tgt r α c t l).2 ≤ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).2) ∧
    offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 ≤ offs b (plc r α c t l).1 ∧
    offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 ≤ offs b (tgt r α c t l).1

/-- **The coincidence**, a condition on the places and targets at the one time `t`.  All followers but `g` rest at `Ξ`; `g` is the nearest of its half (the one of `b`), it is **exactly on its row**, and its target is not above it;
the leader `l` of `g` has come past a signal point for `g` of a rank `q` larger than its own: it is not above it and not inside it; **`l` is on the ray to a signal point (rank `p`) for the next follower `k`** of its half; and **`l'` is on top,
or on the ray to a signal point (rank `p'`) for the nearest follower `k'`** of its half.  One of the two ranks is the true one. -/
structure CallHitLeftMeets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = Ξ
  first : Mate r α c b g ∧ ∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|
  right : (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col Ξ g
  past : ∃ q, (rk (palette w.1.col) (w.1.col g) < q ∧ q ≤ (palette w.1.col).card) ∧ CallHitLeftPast r α c b Ξ l g q t
  rays : ∃ k s p, ((Mate r α c b k ∧ k ≠ g) ∧ ∀ j, Mate r α c b j → |(plc r α c 0 j).1 - b| < |(plc r α c 0 k).1 - b| → j = g) ∧ ((0 < s ∧ s ≤ 1) ∧ 1 ≤ p ∧ p ≤ (palette w.1.col).card) ∧
    plc r α c t l = onWay b Ξ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 k).1 p) s ∧
    (plc r α c t l' = (b', Ξ) ∨ ∃ k' s' p', (Mate r α c b' k' ∧ ∀ j, Mate r α c b' j → |(plc r α c 0 k').1 - b'| ≤ |(plc r α c 0 j).1 - b'|) ∧ ((0 ≤ s' ∧ s' ≤ 1) ∧ 1 ≤ p' ∧ p' ≤ (palette w.1.col).card) ∧
      plc r α c t l' = onWay b' Ξ (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 k').1 p') s' ∧ (p = rk (palette w.1.col) (w.1.col k) ∨ p' = rk (palette w.1.col) (w.1.col k')))

/-- **The state that is kept while the coincidence does not come.**  All followers but `g` rest at `Ξ`; `g`, the nearest of its half, is under `Ξ` and does not rise; `l`, with its target, is not above `Ξ`, and (way) on its first way, to `z₀`, on no
signal point for `g`, or (broken) not farther inside than `z₀`, and does not go up or inwards; and the target of `g` is above its row, or `l` has come past a signal point for `g` of a rank larger than its own.  Nothing is said of `l'`. -/
structure CallHitLeftWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (z₀ : ℝ × ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = Ξ
  first : Mate r α c b g ∧ ∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|
  deep : Ξ - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ
  low : (plc r α c t l).2 ≤ Ξ ∧ (tgt r α c t l).2 ≤ Ξ
  aim : offs b (AfterCallPoint r α c b Ξ g).1 < offs b z₀.1 ∧ offs b z₀.1 ≤ 2 / 5
  lane : ((PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c t l) ∧ PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀) ∧ tgt r α c t l = z₀) ∨
    (offs b z₀.1 ≤ offs b (plc r α c t l).1 ∧ offs b z₀.1 ≤ offs b (tgt r α c t l).1) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ min (2 / 5) (offs b (plc r α c t l).1) ≤ offs b (tgt r α c t l).1
  phase : rowOf w.1.col Ξ g < (tgt r α c t g).2 ∨ ∃ q, (rk (palette w.1.col) (w.1.col g) < q ∧ q ≤ (palette w.1.col).card) ∧ CallHitLeftPast r α c b Ξ l g q t

/-- A follower other than `g` is at `Ξ`. -/
theorem callHitLeft_ex (C : Cast r α c l l' a) (g : Fin w.1.n) : ∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 := by
  obtain ⟨f, f', ⟨h1, h2⟩, ne⟩ := C.kin
  by_cases h : f = g
  · exact ⟨f', fun h' => ne (by rw [h, h']), h2.1⟩
  · exact ⟨f, h, h1.1⟩

theorem CallHitLeftWait.no_home (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h1, -⟩
  obtain ⟨z, zg, hz⟩ := callHitLeft_ex C g
  have h2 := h1 z (D.inner t hz)
  have h3 := h1 g (D.inner t W.first.1.1)
  rw [(W.rest z hz zg).2] at h2
  linarith [W.deep.2.2]

/-- The leader `l` is never on the signal point for `g` of the true rank: this point is farther inside than `z₀`. -/
theorem CallHitLeftWait.miss (W : CallHitLeftWait r α c b Ξ l g z₀ t) : plc r α c t l ≠ AfterCallPoint r α c b Ξ g := fun h => by
  rcases W.lane with ⟨⟨k, -⟩, -⟩ | ⟨⟨k, -⟩, -⟩
  · exact k.2 _ (rk_pos (mem_palette _ _)) (rk_le _ _) h
  · rw [h] at k; linarith [W.aim.1]

/-- The places of such a state are in order in the sense of task 8005. -/
theorem CallHitLeftWait.at (D : Duo r α c e b b' l l') (W : CallHitLeftWait r α c b Ξ l g z₀ t) (tm : Team (plc r α c t) w.1.col e) : CallHitX (plc r α c t) w.1.col b b' Ξ := by
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have hg := W.first.1.at D t
  refine ⟨fun f hf o => (W.rest f (inn hf) fun h => ?_).2, fun f hf => ?_, fun j k hj hk near => .inl (W.rest k (inn hk.1) fun h => ?_).2⟩
  · rw [h] at o
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (parted_on_col D hg.1) hg.2 o)
  · by_cases h : f = g
    · rw [h]; exact W.deep.2.2.le
    · exact (W.rest f (inn hf) h).2.le
  · rw [h, D.column t (inn hj.1), D.column t W.first.1.1] at near
    exact absurd near (not_lt.2 (W.first.2 j ⟨inn hj.1, by rw [← D.column t (inn hj.1)]; exact hj.2⟩))

/-- **Without the coincidence nothing fits** a view of a robot other than `g`. -/
theorem CallHitLeftWait.closed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t) (no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g t)
    (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n} (gi : g ≠ i) {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ} (hc : ∀ j, cc j ∈ palette w.1.col)
    (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) :
    ¬ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) := by
  have hg := W.first.1.at D t
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have mate : ∀ {β f}, Foll w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → Mate r α c β f := fun {β f} h o => ⟨inn h, by rw [← D.column t (inn h)]; exact o⟩
  rintro (hS | hF)
  swap
  · obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
    refine callHit_rows (i := i) (Y := X + V) (W.at D tm) tm D.even n8 (D.lead t).1 (D.lead' t).1 D.ne.symm last kin hues fun f hf h => ?_
    have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]
  have eS : sig w.1.n (palette w.1.col).card b Ξ (plc r α c t g).1 (rk (palette w.1.col) (w.1.col g)) = AfterCallPoint r α c b Ξ g := by unfold AfterCallPoint; rw [D.column t W.first.1.1]
  obtain ⟨right, reach⟩ := callHitLeft_fit (g := g) tm D.even n8 (D.lead t) W.low.1 (fun f hf fg => (W.rest f (inn hf) fg).2) ⟨hg.1.foll, hg.2⟩ W.deep.2.2
    (by rw [eS]; exact W.miss) hc (cf g gi hg.1.foll) hS
  have down : (tgt r α c t g).2 ≤ rowOf w.1.col Ξ g := right ▸ W.deep.2.1
  obtain ⟨q, hq, past⟩ := W.phase.resolve_left (not_lt.2 down)
  have cg := parted_on_col D W.first.1.1
  have deeper := callHitLeft_deeper (Ξ := Ξ) D.n5 D.even (D.lead 0).1 cg W.first.1.2 W.first.1.1.foll (rk_pos (mem_palette w.1.col g)) hq.1 hq.2
  have sq := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 cg W.first.1.2 W.first.1.1.foll ((rk_pos (mem_palette w.1.col g)).trans hq.1.le) hq.2
  -- the leader `l` is on the ray of a follower other than `g`
  obtain ⟨k, s, ⟨hk, ok⟩, ⟨s0, s1⟩, e1, n1⟩ := (reach b l (D.lead t)).resolve_left fun h => by
    have h1 := past.1.1
    rw [h] at h1
    have h1 : Ξ ≤ _ := h1
    linarith [sq.2.1]
  have kg : k ≠ g := fun h => by
    rw [h, cf g gi hg.1.foll, eS] at e1
    have h1 := past.1.1
    rw [e1] at h1
    have h1 : Ξ + s * ((AfterCallPoint r α c b Ξ g).2 - Ξ) ≤ _ := h1
    have h2 := (afterCall_point (Ξ := Ξ) D W.first.1).2.1
    have h3 : _ < (AfterCallPoint r α c b Ξ g).2 := deeper.2
    nlinarith
  have s0 : 0 < s := s0.lt_of_ne fun h => by
    rw [← h] at e1
    have h1 := past.1.1
    rw [e1] at h1
    have h1 : Ξ + 0 * _ ≤ _ := h1
    linarith [sq.2.1]
  refine no ⟨W.rest, W.first, ⟨right, down⟩, ⟨q, hq, past⟩, k, s, rk (palette w.1.col) (cc k), ⟨⟨mate hk ok, kg⟩, fun j mj near => ?_⟩, ⟨⟨s0, s1⟩, rk_pos (hc k), rk_le _ _⟩, ?_, ?_⟩
  · exact n1 j (mj.at D t).1.foll (mj.at D t).2 (by rw [D.column t mj.1, D.column t (inn hk)]; exact near)
  · rw [← D.column t (inn hk)]; exact e1
  refine (reach b' l' (D.lead' t)).imp id fun ⟨k', s', ⟨hk', ok'⟩, hs', e1', n1'⟩ => ⟨k', s', rk (palette w.1.col) (cc k'), ⟨mate hk' ok', fun j mj => ?_⟩, ⟨hs', rk_pos (hc k'), rk_le _ _⟩, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 := n1' j (mj.at D t).1.foll (mj.at D t).2 (by rw [D.column t mj.1, D.column t (inn hk')]; exact h)
    rw [h1] at mj
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 cg W.first.1.2 mj.2)
  · rw [← D.column t (inn hk')]; exact e1'
  · by_cases ki : k = i
    · have ki' : k' ≠ i := fun h => by
        rw [h, ← ki] at ok'
        exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk) ok ok')
      exact .inr (by rw [cf k' ki' hk'])
    · exact .inl (by rw [cf k ki hk])

/-- **Without the coincidence no leader has a good view.** -/
theorem CallHitLeftWait.bad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t) (no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g t)
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  exact W.closed (i := p) D n8 C no tm (fun h' => (W.first.1.at D t).1 β hp.1 (h' ▸ hp.2)) (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h

/-! ## 3. One event -/

/-- **Every other follower keeps its target.** -/
theorem CallHitLeftWait.stay (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t)
    (no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g t) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) (gi : g ≠ i) : tgt r α c (t + 1) i = tgt r α c t i := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastMono.out_stay Op ht hi' hT hp h
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  rcases SevenLastBadInside.gate tm (Op.no_wait ht) (W.no_home D C) hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  · exact (W.closed D n8 C no tm gi hc cf hS).elim

/-- **One event for `g`**: it keeps its target; or it is called to the row of a rank `q`, and `l` stands on the signal point of this rank for `g`. -/
theorem CallHitLeftWait.call (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t) :
    tgt r α c (t + 1) g = tgt r α c t g ∨ plc r α c (t + 1) = plc r α c t ∧ ∃ q, (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧
      plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q ∧ row Ξ q ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  have D := Op.duo
  have hg := W.first.1.at D t
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastMono.out_stay Op ht hg.1 hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) (W.no_home D C) hg.1.foll hT with h | home | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, -, h4, h5⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm D.even hg.1.foll hT home with h | ⟨a', X', V, -⟩
    · exact .inl h
    · obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
      exact (callHit_rows (i := g) (Y := X') (W.at D tm) tm D.even n8 (D.lead t).1 (D.lead' t).1 D.ne.symm last kin hues fun f hf h => (V.others f hf h).1).elim
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hg.1.foll) o hg.2
  obtain rfl := tm.lead_one hp (D.lead t)
  have sp := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hg.1.foll) hg.2 hg.1.foll k1 k2
  rw [← h1] at sp
  obtain ⟨m, -, -, mg, -, ⟨hm, om⟩, -⟩ := others_of tm D.even n8 hp.1 g
  have eY : Y = Ξ := by
    have h3 := h2 m hm om mg
    rw [(W.rest m (D.inner 0 (inner_of tm hm)) mg).2] at h3
    rcases h3 with h3 | h3
    · exact h3.symm
    · have h6 := row_below (col := w.1.col) Y (w.1.col m) (mem_palette _ _)
      have h7 : rowOf w.1.col Y m = row Y (rk (palette w.1.col) (w.1.col m)) := rfl
      linarith [W.low.1, sp.2.2.1]
  rw [eY] at h1 h4
  exact .inr ⟨e1, k, ⟨k1, k2⟩, by rw [← D.column t W.first.1.1]; exact h1, h4, h5⟩

/-- **One event for `l`**, if it has no good view: it stays on its way, and past every signal point that it has passed. -/
theorem CallHitLeftWait.lead (D : Duo r α c e b b' l l') (W : CallHitLeftWait r α c b Ξ l g z₀ t) (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l) :
    (((plc r α c (t + 1) l).2 ≤ Ξ ∧ (tgt r α c (t + 1) l).2 ≤ Ξ) ∧
      (((PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c (t + 1) l) ∧ PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀) ∧ tgt r α c (t + 1) l = z₀) ∨
        (offs b z₀.1 ≤ offs b (plc r α c (t + 1) l).1 ∧ offs b z₀.1 ≤ offs b (tgt r α c (t + 1) l).1) ∧ (tgt r α c (t + 1) l).2 ≤ (plc r α c (t + 1) l).2 ∧
          min (2 / 5) (offs b (plc r α c (t + 1) l).1) ≤ offs b (tgt r α c (t + 1) l).1)) ∧
      ∀ q, 1 ≤ q → q ≤ (palette w.1.col).card → CallHitLeftPast r α c b Ξ l g q t → CallHitLeftPast r α c b Ξ l g q (t + 1) := by
  have mg := W.first.1
  have D' := D.symm
  obtain ⟨h1, h2⟩ := W.low
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have y1 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    refine ⟨⟨by rw [e2, y1]; exact ⟨mix_le g0 g1 h1 h2, h2⟩, ?_⟩, fun q _ _ ⟨⟨p1, p2⟩, p3, p4⟩ => ?_⟩
    · rw [e2]
      rcases W.lane with ⟨⟨k1, k2⟩, k3⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
      · refine .inl ⟨⟨?_, k2⟩, k3⟩
        rw [e1, k3]
        exact k1.mix D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll k2 g0 g1
      · refine .inr ⟨⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, k2⟩, by rw [y1]; exact mix_ge g0 g1 k3 le_rfl, ?_⟩
        rcases min_le_iff.1 k4 with k | k
        · exact (min_le_left _ _).trans k
        · exact (min_le_right _ _).trans (by rw [o1]; exact mix_le g0 g1 k le_rfl)
    · unfold CallHitLeftPast
      rw [e2]
      exact ⟨⟨by rw [y1]; exact mix_le g0 g1 p1 p2, p2⟩, by rw [o1]; exact mix_ge g0 g1 p3 p4, p4⟩
  · obtain ⟨m1, m2⟩ := D'.bad_mono hl hB
    refine ⟨⟨by rw [e1]; exact ⟨h1, m2.trans h1⟩, .inr ?_⟩, fun q q1 q2 ⟨⟨p1, _⟩, p3, _⟩ => ?_⟩
    · have k : offs b z₀.1 ≤ offs b (plc r α c t l).1 := by
        rcases W.lane with ⟨-, k3⟩ | ⟨⟨k1, -⟩, -⟩
        · rw [← e0, k3]
        · exact k1
      rw [e1]
      exact ⟨⟨k, (le_min W.aim.2 k).trans m1⟩, m2, m1⟩
    · have sq := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll q1 q2
      unfold CallHitLeftPast
      rw [e1]
      exact ⟨⟨p1, m2.trans p1⟩, p3, (le_min (by linarith [sq.1]) p3).trans m1⟩

/-- **One event**: without the coincidence the state is kept. -/
theorem CallHitLeftWait.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ t)
    (no : ¬ CallHitLeftMeets r α c b b' Ξ l l' g t) : CallHitLeftWait r α c b Ξ l g z₀ (t + 1) := by
  have D := Op.duo
  obtain ⟨⟨low, lane⟩, past⟩ := W.lead D ⟨W.no_home D C, W.bad D n8 C no (D.lead t)⟩
  have mg := W.first.1
  have rank := rk_pos (mem_palette w.1.col g)
  obtain ⟨d1, d2, d3⟩ := W.deep
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c (t + 1) f = plc r α c (t + 1) f ∧ (plc r α c (t + 1) f).2 = Ξ := fun f hf fg => by
    obtain ⟨k1, k2⟩ := W.rest f hf fg
    obtain ⟨γ, -, -, h⟩ := callRay_event D t f
    have h : plc r α c (t + 1) f = plc r α c t f := by rw [h, k1]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
    rw [W.stay Op ht n8 C no hf (Ne.symm fg), h]
    exact ⟨k1, k2⟩
  rcases W.call Op ht n8 C with k | ⟨k, q, ⟨q1, q2⟩, k3, k4, k5⟩
  · obtain ⟨γ, c0, c1, h⟩ := callRay_event D t g
    have h : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [h]; rfl
    refine ⟨rest, W.first, ⟨by rw [k]; exact d1, by rw [k, h]; exact mix_ge c0 c1 d2 le_rfl, by rw [h]; exact (mix_le c0 c1 le_rfl d2).trans_lt d3⟩, low, W.aim, lane, ?_⟩
    rw [k]
    exact W.phase.imp id fun ⟨q, hq, h⟩ => ⟨q, hq, past q (rank.trans hq.1.le) hq.2 h⟩
  · have h6 : row Ξ q = Ξ - ((q : ℝ) + 1 / 2) := rfl
    have h7 : (q : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast q2
    refine ⟨rest, W.first, ⟨by linarith, by rw [k]; exact k5, by rw [k]; exact d3⟩, low, W.aim, lane, ?_⟩
    by_cases up : rowOf w.1.col Ξ g < (tgt r α c (t + 1) g).2
    · exact .inl up
    -- the leader has broken from `z₀`, and stands on the signal point
    have sq := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll q1 q2
    obtain ⟨⟨j1, -⟩, j3, j4⟩ := W.lane.resolve_left fun ⟨⟨k1, _⟩, _⟩ => k1.2 q q1 q2 k3
    have larger : rk (palette w.1.col) (w.1.col g) < q := by
      by_contra h
      have h8 := callLast_order (X := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll q1 (not_lt.1 h) (rk_le (palette w.1.col) _)
      have h9 : offs b (AfterCallPoint r α c b Ξ g).1 < _ := W.aim.1
      rw [k3] at j1
      exact absurd (j1.trans h8) (not_le.2 h9)
    refine .inr ⟨q, ⟨larger, q2⟩, past q q1 q2 ⟨⟨by rw [k3], by rw [← k3]; exact j3⟩, by rw [k3], ?_⟩⟩
    rw [k3] at j4
    exact (min_le_iff.1 j4).elim (fun h => by linarith [sq.1]) id

/-- **Without the coincidence the start is over in time**, whatever the two leaders do. -/
theorem CallHitLeftWait.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : CallHitLeftWait r α c b Ξ l g z₀ s)
    (no : ∀ t, s ≤ t → t ≤ T → ¬ CallHitLeftMeets r α c b b' Ξ l l' g t) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → CallHitLeftWait r α c b Ξ l g z₀ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => W
    | succ t ht ih => exact fun hT => (ih (by omega)).next Op (by omega) n8 C (no t ht (by omega))
  obtain ⟨k, kg, hk⟩ := callHitLeft_ex C g
  have low : ∀ τ, s ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → Ξ - (palette w.1.col).card - 1 / 2 ≤ (plc r α c τ i).2 := fun τ h1 h2 i hi => by
    have R := run τ h1 h2
    by_cases ig : i = g
    · rw [ig]; exact R.deep.1.trans R.deep.2.1
    · rw [(R.rest i (D.inner 0 hi) ig).2]; linarith
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D.symm Op.frame hH.symm hN hJ hk
    ⟨fun τ h1 h2 => (run τ h1 h2).no_home D C, fun τ h1 h2 => (run τ h1 h2).bad D n8 C (no τ h1 h2) (D.lead τ), low,
      fun τ h1 h2 => by obtain ⟨h3, h4⟩ := (run τ h1 h2).rest k hk kg; exact ⟨h4, by rw [h3]; exact h4⟩⟩
    ⟨by linarith [W.low.1, hH.1], by linarith [W.low.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-! ## 4. The exact hit -/

/-- **The exact hit**, a condition on the state at `v`; `g` has left downwards, `l` leads its half.  All other followers rest at `Ξ`; `l` is not in `O`, and its target is not the signal point for `g`; `g` is the nearest of its half.  Nothing is said
of `l'`. -/
def CallHitLeftExact (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ (plc r α c v f).2 = Ξ) ∧ (l ∉ O ∧ tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) ∧
    ∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|

/-- **From such a departure to the state of this file**, with the target of `l` for `z₀`. -/
theorem CallHitLeftExact.wait (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) :
    CallHitLeftWait r α c b Ξ l g (tgt r α c v l) v ∧ offs b (plc r α c v l).1 ≤ 0 ∧ rowOf w.1.col Ξ g < (tgt r α c v g).2 := by
  have fall := callRest_fall D V dn
  obtain ⟨hg, ⟨mg, -, hi'⟩, pl, -⟩ := dn
  obtain ⟨rest, ⟨hl, aim⟩, near⟩ := A
  obtain ⟨⟨i1, i2⟩, hh, -, ins⟩ := callLast_in D V hg mg hl aim
  have up : rowOf w.1.col Ξ g < (tgt r α c v g).2 := by linarith
  have h4 : rowOf w.1.col Ξ g = Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := rfl
  have h5 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  refine ⟨⟨rest, ⟨mg, near⟩, ⟨by linarith, fall, pl⟩, hh, ⟨?_, ?_⟩, .inl ⟨⟨i1, i2⟩, rfl⟩, .inl up⟩, ins, up⟩
  · obtain ⟨f, s, s', mf, ⟨-, s0', s1'⟩, -, e2, -, far⟩ := (V.symm D).ray D.symm hl
    have eS : signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := by unfold AfterCallPoint signalFor; rw [D.column v mf.1]
    rw [eS] at e2
    have e3 : offs b (tgt r α c v l).1 = s' * offs b (AfterCallPoint r α c b Ξ f).1 := by rw [e2, parted_offs_ray D.b0]
    have neg := (afterCall_point (Ξ := Ξ) D mg).1
    rw [e3]
    rcases s0'.eq_or_lt with k | pos
    · rw [← k]; linarith
    have fg : f = g := by
      have k := parted_col_of_dist D.even (D.lead 0).1 (parted_on_col D mf.1) (parted_on_col D mg.1) (le_antisymm (far (.inr pos) g hg mg) (near f mf))
      have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
      have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
      exact V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, D.column v mf.1, D.column v mg.1, k])
    subst fg
    have lt : s' < 1 := s1'.lt_of_ne fun k => aim (by rw [e2, k, onWay_one, eS])
    nlinarith
  · nlinarith [i2.1, sq_nonneg (Ξ - (tgt r α c v l).2)]

/-- **The exact hit, for any place and target of `l'`**: the start is over within `restEpochs` epochs, or the coincidence comes at one time after `v`. -/
theorem callHitLeft_exact (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (restEpochs J N) v T) : ∃ u, (v < u ∧ u ≤ T) ∧ CallHitLeftMeets r α c b b' Ξ l l' g u := by
  obtain ⟨W, -, up⟩ := A.wait Op.duo V dn
  by_contra no
  push Not at no
  refine W.ends Op n8 hH hN hJ C (fun t h1 h2 M => ?_) (epochs_fewer hE (by unfold restEpochs; omega))
  rcases h1.eq_or_lt with rfl | h1
  · exact absurd up (not_lt.2 M.right.2)
  · exact no t ⟨h1, h2⟩ M

/-- **Such a departure is not over already.** -/
theorem CallHitLeftExact.not_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) : ¬ Over r α c v := by
  obtain ⟨W, ins, up⟩ := A.wait D V dn
  have bad := W.bad D n8 C (fun M => absurd up (not_lt.2 M.right.2)) (D.lead v)
  rintro (h | h | ⟨H', h1, -⟩)
  · have k := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero] at k
    refine bad ⟨w.1.col l, mem_palette _ _, ?_⟩
    have e : (fun j => (plc r α c v j, if j = l then w.1.col l else w.1.col j)) = fun j => (plc r α c v j, w.1.col j) := by
      funext j; split_ifs with hj
      · rw [hj]
      · rfl
    rw [e]; exact k
  · have k : offs b (plc r α c v l).1 = 2 / 5 := (h b l (D.lead v)).1.1
    linarith
  · exact W.no_home D C (SevenMixed.home_x.1 ⟨H', h1⟩)

/-! ## 5. The smaller residual -/

/-- **After every exact hit the coincidence comes**, up to `T`, for either leader. -/
def CallHitLeftFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    ∃ u, (v < u ∧ u ≤ T) ∧ CallHitLeftMeets r α c β β' Ξ p p' g u

/-- **In a start that stays open `CallHitLeftFree` holds at every departure**, girt team or not. -/
theorem callHitLeft_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (restEpochs J N) v T) :
    CallHitLeftFree r α c b b' Ξ l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callHitLeft_exact Op n8 hH hN hJ C V dn A hE
  · exact callHitLeft_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE
  · exact (ne rfl).elim

/-- **The residual**: `CallHitLeft` of task 8005, with `CallHitLeftFree` after the departure. -/
def CallHitLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallHitLeftFree r α c b b' Ξ l l' O v T

/-- **Containment**: the new residual implies the one of task 8005. -/
theorem CallHitLeftRest.old (h : CallHitLeftRest r α c b b' H Ξ a e l l' s t T) : CallHitLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **What is left of the cases 3b and 3c when all other followers rest at `Ξ` or on their rows** and `l` is not in `O`: `l'` is not in `O` and is on a ray of its half (`callHit_read` of task 8005), and at one time `u` after `v`, up to `T`, **the
coincidence** `CallHitLeftMeets` holds. -/
theorem callHitLeft_read (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (hl : l ∉ O) (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) (h : CallRestFree r α c b b' Ξ l l' O v) (h' : CallLastFree r α c b b' Ξ l l' O v)
    (h'' : CallHitFree r α c b b' Ξ a l l' O v) (h₃ : CallHitLeftFree r α c b b' Ξ l l' O v T) :
    (l' ∉ O ∧ ∃ f s s', Mate r α c b' f ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s ∧
      tgt r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s') ∧ ∃ u, (v < u ∧ u ≤ T) ∧ CallHitLeftMeets r α c b b' Ξ l l' g u := by
  have ne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have k := h b l b' l' g (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) ne dn
  have k' := (h' b l (.inl ⟨rfl, rfl⟩)).1.1 g dn
  obtain ⟨all, near, -⟩ := callLast_read D V dn rest hl aim k k'
  exact ⟨callHit_read D V dn rest hl aim k k' h''.1, h₃ b l b' l' g (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) ne dn ⟨fun f hf fg => ⟨(rest f hf fg).1, all f hf fg⟩, ⟨hl, aim⟩, near⟩⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `CallHitLeftRest` holds. -/
theorem callHitLeft_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallHitLeftRest r α c b b' H Ξ a e l l' s t T := by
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
  have hE₂ : r.EpochsBetween (2 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T := epochs_fewer hE₂ (by omega)
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ⟨callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩, callRest_free Op n8 hH hN hJ C W' hE₂, callLast_free Op n8 hH hN hJ C W' hE₄,
    callHit_free Op n8 hH hN hJ C W' h3.1 hE₄, callHitLeft_free Op n8 hH hN hJ C W' hE₄⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `callHit_over_or_never` of task 8005, with `CallHitLeftRest` in place of `CallHitLeft`. -/
theorem callHitLeft_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallHitLeftRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callHit_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callHitLeft_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallHitLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
