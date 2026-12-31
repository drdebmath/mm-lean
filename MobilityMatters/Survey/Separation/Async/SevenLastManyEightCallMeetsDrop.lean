module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsLeft

/-!
# Even teams, C1 with three or more colours: the exception `CallMeetsLeftDrop`

Hub task 8085, after 8065 (`SevenLastManyEightCallMeetsLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task, and that not in full.  The exception is not excluded; but after it `CallMeetsColumn` and `CallMeetsTurned` are left only
in one pattern of colours and places (`CallMeetsDropFits`), and never with a third follower of the colour of the leaders or with five colours or more.  Items (2), (3) and (4) are open.**

## The result, inside `Cast`

`Ξ` is the common height, `l`, `l'` lead the halves of `b`, `b'`, and `g`, the nearest follower of the half of `b`, was called first.  `CallMeetsLeftDrop` at the coincidence `u`: `l'` is strictly inside its base column, its target is straight under it, and a signal point for a
follower of its half lies on this way.  Then (`callMeetsDrop_state`) the start is over in time, or at one time `t` `CallMeetsDropCore` holds (no follower has a target above its place, `g` is on its row or lower; **at most one follower of the half of `b` and at most two of that of `b'`
are neither at rest at `Ξ` nor, with the target, on their rows or lower**), with one of these:

1. `CallMeetsHeld` with `g` at rest on its row;
2. `CallMeetsServed` with the facts of `CallMeetsKept`;
3. `CallMeetsColumn`, or `CallMeetsTurned` with `CallMeetsKept`, **and then `CallMeetsDropFits`**: exactly three followers besides `g` are under way, the only two followers of the colour `a` of the leaders and one follower `u` of a further colour, one of the three in the half of `b` and two
   in that of `b'`; all others but `g` rest at `Ξ` and have one colour; the rank of `a` is at least the sum of the ranks of this colour and of that of `g`, and `1`; and there are at most four colours.

## Why

* **A vertical line meets at most one signal point of a half** (`callMeetsDrop_circle`): they all lie on one quarter circle about the point of the base on the height `Ξ`.  So on its way straight down `l'` calls one follower `y` only.
* **After that at most one more** (`CallMeetsDropBut.next`).  At its next look `l'` goes level and not inwards, or on a ray to a signal point with all nearer followers on their rows, or is outside or low: a new way straight down needs a follower at most `3/4` lower, and `g` is lower than that.  On these
  ways the argument of task 8065 holds with `y` left out.  A second follower can be called: `y` may still stand at `Ξ` with its new target (by hand; no run is given).
* **The count** of task 8065 with three followers under way in place of two (`CallMeetsDropCore.fits`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".
*Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Off* is
`V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Base* is `CallMeetsLeftBase`, *Core* is `K : CallMeetsDropCore`, *Out* is `CallMeetsOut`, *Kept* is `CallMeetsKept`, *Ex* is `ex : CallMeetsLeftEx` (another follower
than `g` rests at `Ξ`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsDrop_state`** | Open, Eight, Low, Sizes, Cast, `mg` (`g` is of the half of `b`), Out, `near` (`l` is at most `1/3` inside) and Core at `u`, `callMeetsWay + restEpochs` epochs from `u` | PROVED here, over time: `CallMeetsDropState` at one time |
| **`callMeetsDrop_start`** | Duo, Eight, `fall` (`g` has no higher target), `M : CallHitLeftMeets`, `tm : Team`, `lev` (`l` goes level and not inwards), `drop : CallMeetsLeftDrop` | PROVED here, one state: Core at the coincidence |
| **`CallMeetsDropCore.fits`** | Core, Duo, Cast, `iz`, `zg`, `hz` (`z` is a follower, not `g`, and rests at `Ξ`), `hd` (`d` is in the palette), `oth`, `own` (all followers are at most `1/4` off the rows, `g` with `d`), `one` (`z` and `g`, if both off, have one colour) | PROVED here, one state: `CallMeetsDropFits` |
| **`CallMeetsDropCore.column`**, **`CallMeetsDropCore.turned`** | Core, Duo, Cast, `h` (`CallMeetsColumn`; `CallMeetsTurned`) | PROVED here, one state: `CallMeetsDropFits` |
| **`CallMeetsDropFits.colours`** | `F : CallMeetsDropFits`, Duo, Cast | PROVED here: exactly two followers of the colour `a`, all others but `g` and one of one colour, at most four colours |
| **`CallMeetsDropState.free`** | `h : CallMeetsDropState`, Duo, Cast, `big` (three followers of the colour `a`, or five colours or more) | PROVED here, one state: only 1 or 2 above |
| **`callMeetsDrop_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T` | PROVED here, over time: `CallMeetsDropAfter` |
| **`callMeetsDrop_all`** | Open, Eight, Low, Sizes, Cast, Off, `callMeetsEpochs` epochs from `v` | PROVED here, over time: `CallMeetsDropAll`, for either leader |
| **`callMeetsDrop_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callMeetsJoin` epochs from `v` | PROVED here, over time: over, or `CallMeetsDropRest` |
| **`callMeetsDrop_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsDropRest` are OPEN |
| **`CallMeetsDropRest.old`**, `CallMeetsDropAll.old`, `CallMeetsDropAfter.old`, `CallMeetsDropState.old` | `h` (the new residual, the new conditions) | PROVED here: containment in those of task 8065 |
| `callMeetsDrop_held` | Out and Core at `s`, Open, Eight, `ex` (`CallMeetsHeld` or `CallMeetsColumn` at some time from `s` to `T`) | PROVED here, over time: one of them at a time with Core |
| `CallMeetsDropCore.kept` | Core, `A : CallMeetsKept`, Open, Now, Eight, Ex, `no` (not `CallMeetsTurned`) | PROVED here, one event: Core and Kept stay |
| `callMeetsDrop_stay` | Out, Open, Now, `no` (not `CallMeetsColumn`), `base` (both leaders are on their base columns) | PROVED here, one event: `g` keeps its target |
| `CallMeetsDropCore.next` | Core, Open, Now, Eight, `stay` (`g` keeps its target while both leaders are on their base columns), Ex | PROVED here, one event |
| `CallMeetsDropBut.next` | `B : CallMeetsDropBut`, Base, Open, Now, Ex, `hy'`, `ne` (`y'` is another follower of the half than `y`), `ev` (what `CallMeetsLeftBase.foll` says of each follower) | PROVED here, one event, one half |
| `callMeetsDrop_same` | Duo, `hf`, `hg` (two followers of the half of `b'`), `hq`, `hq'` (ranks from `1` to `κ`), `h` (signal points on one vertical line) | PROVED here: they are one |
| `callMeetsDrop_circle` | `5 ≤ n`, `n` even, a base, two followers' columns of its half, ranks from `1` to `κ`, `e` (one abscissa) | PROVED here: one distance from the base |
| `CallMeetsDropWay`, `CallMeetsDropBut`, `CallMeetsDropCore`, `CallMeetsDropFits`, `CallMeetsDropState`, `CallMeetsDropAfter`, `CallMeetsDropAll`, `CallMeetsDropRest` | | DEFINED |
| `CallMeetsLeftDrop` does not occur at the coincidence, or an admitted run has it; what follows `CallMeetsColumn` and `CallMeetsTurned` with `CallMeetsDropFits` | | OPEN |
| What follows `CallMeetsHeld` with `g` at rest (item 2 of the task) | | OPEN |
| What follows `CallMeetsServed` with Kept (item 3 of the task) | | OPEN |
| An admitted run that reaches the exact hit, or that none does (item 4 of the task) | | OPEN |
| `CallMeetsDropRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches the exact hit, the coincidence, the exception, `CallMeetsDropFits` or `CallMeetsDropRest` is given in Lean, and none is known to us; no run was searched and nothing was simulated.  So it is **not** proved that the new residual is strictly smaller on the states that
runs reach, nor that `CallMeetsDropFits` can hold.  Every row marked PROVED is a proof; there is no computation in this file.  `CallMeetsDropAfter` speaks of two times if the exception occurs: the exception at `u`, the state at `t`.

## Not covered here

* **The exception itself**: whether an admitted run has `CallMeetsLeftDrop` at the coincidence.  If it has, `CallMeetsColumn` and `CallMeetsTurned` are left for teams with exactly two followers of the colour `a`, at most four colours and the pattern of `CallMeetsDropFits`; what follows them is open.
* **`CallMeetsHeld` with `g` at rest on its row** (item 2 of the task), with the exception or without it: that the service goes on.
* **`CallMeetsServed`** with the facts of `CallMeetsKept` (item 3 of the task), with the exception or without it: what follows when `g` goes on.
* **An admitted run** that reaches the exact hit, or a proof that none does (item 4 of the task).
* **`CallMeetsDropRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit
  `CallMeetsDropAfter` holds, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then `CallMeetsLeftState`, or after the exception `CallMeetsDropState`, comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in tasks 8023, 8043 and 8065;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **`CallMeetsDropAll` speaks of times after `v`**, up to `T`, not of the state at `v`.  Each of the states, and the exception, is a condition on one time.  Cases 3 and 4 of the residual speak, as in task 7892, also of a later time up to `T`.
* So `callMeetsDrop_over_or` and `callMeetsDrop_over_or_never` keep an alternative.  They need the epochs of task 8043, `callMeetsJoin`, and no more.
* `CallMeetsDropRest` does not repeat the conditions of `OldLoose` on times after `t`.
* Items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsJoin` epochs left before `T`: `callMeetsDrop_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallMeetsDrop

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

/-! ## 1. A vertical line meets one signal point -/

/-- **Two signal points of one half on one vertical line are for one column**: all of them lie on one quarter circle about the point of the base on the height `Ξ`. -/
theorem callMeetsDrop_circle {n κ : ℕ} {b Ξ u u' : ℝ} {q q' : ℕ} (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own b u') (hf' : Foll n u')
    (h1 : 1 ≤ q ∧ q ≤ κ) (h2 : 1 ≤ q' ∧ q' ≤ κ) (e : (sig n κ b Ξ u q).1 = (sig n κ b Ξ u' q').1) : |u - b| = |u' - b| := by
  rcases lt_trichotomy |u - b| |u' - b| with h | h | h
  · have k := callMeets_straight (Ξ := Ξ) (s := 1) hn ho hb hu o hf hu' o' hf' h h1.1 h1.2 h2.1 h2.2 le_rfl
    rw [onWay_one, e] at k; exact absurd k (lt_irrefl _)
  · exact h
  · have k := callMeets_straight (Ξ := Ξ) (s := 1) hn ho hb hu' o' hf' hu o hf h h2.1 h2.2 h1.1 h1.2 le_rfl
    rw [onWay_one, e] at k; exact absurd k (lt_irrefl _)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f p y y' z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v : ℕ} {O : Finset (Fin w.1.n)}

/-- **Two followers of a half with signal points on one vertical line are one.** -/
theorem callMeetsDrop_same (D : Duo r α c e b b' l l') (hf : Mate r α c b' f) (hg : Mate r α c b' g) {q q' : ℕ} (hq : 1 ≤ q ∧ q ≤ (palette w.1.col).card) (hq' : 1 ≤ q' ∧ q' ≤ (palette w.1.col).card)
    (h : (CallMeetsLeftSig r α c b' Ξ f q).1 = (CallMeetsLeftSig r α c b' Ξ g q').1) : f = g :=
  callMeetsLeft_same D hf hg (callMeetsDrop_circle D.n5 D.even (D.lead' 0).1 (parted_on_col D hf.1) hf.2 hf.1.foll (parted_on_col D hg.1) hg.2 hg.1.foll hq hq' h)

/-! ## 2. The state: one follower more -/

/-- **The way of the exception**: `p` goes straight down, and every signal point for a follower of its half on the rest of this way is one for `y`. -/
def CallMeetsDropWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p y : Fin w.1.n) (t : ℕ) : Prop :=
  ((tgt r α c t p).1 = (plc r α c t p).1 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) ∧ ∀ f q, Mate r α c β f → (1 ≤ q ∧ q ≤ (palette w.1.col).card) →
      (CallMeetsLeftSig r α c β Ξ f q).1 = (plc r α c t p).1 → (tgt r α c t p).2 ≤ (CallMeetsLeftSig r α c β Ξ f q).2 ∧ (CallMeetsLeftSig r α c β Ξ f q).2 ≤ (plc r α c t p).2 → f = y

/-- **At most one follower besides `y` is not calm** in the half of `β`, and its leader `p` is on a way on which this stays so. -/
def CallMeetsDropBut (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p y : Fin w.1.n) (t : ℕ) : Prop :=
  ((∀ f, Mate r α c β f → f ≠ y → CallMeetsLeftCalm r α c Ξ f t) ∧ (CallMeetsLeftFree r α c β Ξ p t ∨ CallMeetsDropWay r α c β Ξ p y t)) ∨
    ∃ y₂, (Mate r α c β y₂ ∧ y₂ ≠ y ∧ ∀ f, Mate r α c β f → f ≠ y → f ≠ y₂ → CallMeetsLeftCalm r α c Ξ f t) ∧ CallMeetsLeftBound r α c β Ξ p y₂ t

/-- **What is kept after the coincidence with the exception**, a condition on the places and targets at `t`: `g` is, with its target, on its row or lower; no follower rises; in the half of `b` at most one follower is not calm, in that of `b'` at most two. -/
structure CallMeetsDropCore (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop extends CallMeetsLeftBase r α c Ξ g t where
  one : CallMeetsLeftOne r α c b Ξ l t
  two : ∃ y y', (Mate r α c b' y ∧ Mate r α c b' y' ∧ y' ≠ y) ∧ CallMeetsDropBut r α c b' Ξ l' y t

/-! ## 3. One event -/

/-- **One event for the half with the exception**; `ev` is what `CallMeetsLeftBase.foll` says of each follower. -/
theorem CallMeetsDropBut.next (B : CallMeetsDropBut r α c b' Ξ l' y t) (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (ex : CallMeetsLeftEx r α c Ξ g t)
    (hy' : Mate r α c b' y') (ne : y' ≠ y)
    (ev : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (CallMeetsRests r α c Ξ i t →
      ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ i k)) :
    CallMeetsDropBut r α c b' Ξ l' y (t + 1) := by
  have D := Op.duo
  have done : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftDone r α c Ξ f t → CallMeetsLeftDone r α c Ξ f (t + 1) := fun f hf h => h.next D ((ev hf).imp id And.left)
  have keep : ∀ {f}, Mate r α c b' f → (∀ k, (1 ≤ k ∧ k ≤ (palette w.1.col).card) → CallMeetsRests r α c Ξ f t → plc r α c t l' ≠ CallMeetsLeftSig r α c b' Ξ f k) →
      CallMeetsLeftCalm r α c Ξ f t → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun mf no h => (h.next D mf (ev mf.1)).resolve_right fun ⟨rest, k, hk, h⟩ => no k hk rest h
  by_cases call : ∃ y₁ k, (Mate r α c b' y₁ ∧ y₁ ≠ y ∧ CallMeetsRests r α c Ξ y₁ t) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t l' = CallMeetsLeftSig r α c b' Ξ y₁ k
  · obtain ⟨y₁, k, ⟨m₁, n₁, rest⟩, hk, h⟩ := call
    obtain ⟨calm, B⟩ : (∀ f, Mate r α c b' f → f ≠ y → f ≠ y₁ → CallMeetsLeftCalm r α c Ξ f t) ∧ CallMeetsLeftBound r α c b' Ξ l' y₁ t := by
      rcases B with ⟨calm, F | V⟩ | ⟨y₂, ⟨m₂, n₂, calm⟩, B⟩
      · exact ⟨fun f mf h1 _ => calm f mf h1, F.bound D m₁ hk h⟩
      · exact (n₁ (V.2 y₁ k m₁ hk (by rw [h]) ⟨by rw [← h]; exact V.1.2, by rw [h]⟩)).elim
      · obtain rfl := B.same D m₁ m₂ rest hk h
        exact ⟨calm, B⟩
    have calm' : ∀ f, Mate r α c b' f → f ≠ y → f ≠ y₁ → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun f mf h1 h2 =>
      keep mf (fun k' hk' _ h' => h2 (callMeetsDrop_same (Ξ := Ξ) D mf m₁ hk' hk (by rw [← h, ← h']))) (calm f mf h1 h2)
    rcases K.way Op ht ex m₁ done (.inr B) with ⟨cy, F⟩ | B
    · refine .inl ⟨fun f mf h1 => ?_, .inl F⟩
      by_cases h2 : f = y₁
      · rw [h2]; exact cy
      · exact calm' f mf h1 h2
    · exact .inr ⟨y₁, ⟨m₁, n₁, calm'⟩, B⟩
  have keep' : ∀ f, Mate r α c b' f → f ≠ y → CallMeetsLeftCalm r α c Ξ f t → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun f mf fy => keep mf fun k hk rest h => call ⟨f, k, ⟨mf, fy, rest⟩, hk, h⟩
  rcases B with ⟨calm, W⟩ | ⟨y₂, ⟨m₂, n₂, calm⟩, B⟩
  · have all : ∀ f, Mate r α c b' f → f ≠ y → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun f mf h => keep' f mf h (calm f mf h)
    have fin : (CallMeetsLeftCalm r α c Ξ y' (t + 1) ∧ CallMeetsLeftFree r α c b' Ξ l' (t + 1)) ∨ CallMeetsLeftBound r α c b' Ξ l' y' (t + 1) → CallMeetsDropBut r α c b' Ξ l' y (t + 1) := by
      rintro (⟨-, F⟩ | B)
      · exact .inl ⟨all, .inl F⟩
      · exact .inr ⟨y', ⟨hy', ne, fun f mf h _ => all f mf h⟩, B⟩
    rcases W with F | ⟨⟨k1, k2⟩, k3⟩
    · exact fin (K.way Op ht ex hy' done (.inl ⟨all y' hy' ne, F⟩))
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · have x2 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 := by
        rw [e1]; show _ + γ * ((tgt r α c t l').1 - (plc r α c t l').1) = _; rw [k1]; ring
      have y1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      refine .inl ⟨all, .inr ⟨⟨by rw [e2, x2, k1], by rw [e2, y1]; exact mix_ge g0 g1 k2 le_rfl⟩, fun f q mf hq h ⟨h1, h2⟩ => ?_⟩⟩
      rw [x2] at h
      rw [e2] at h1
      exact k3 f q mf hq h ⟨h1, h2.trans (by rw [y1]; exact mix_le g0 g1 le_rfl k2)⟩
    · exact fin (K.look Op ht ex hy' done hl (.inl (all y' hy' ne)))
  · have calm' : ∀ f, Mate r α c b' f → f ≠ y → f ≠ y₂ → CallMeetsLeftCalm r α c Ξ f (t + 1) := fun f mf h1 h2 => keep' f mf h1 (calm f mf h1 h2)
    rcases K.way Op ht ex m₂ done (.inr B) with ⟨cy, F⟩ | B
    · refine .inl ⟨fun f mf h1 => ?_, .inl F⟩
      by_cases h2 : f = y₂
      · rw [h2]; exact cy
      · exact calm' f mf h1 h2
    · exact .inr ⟨y₂, ⟨m₂, n₂, calm'⟩, B⟩

/-- **One event**, if `g` keeps its target while both leaders are on their base columns. -/
theorem CallMeetsDropCore.next (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n)
    (stay : (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) (ex : CallMeetsLeftEx r α c Ξ g t) : CallMeetsDropCore r α c b b' Ξ l l' g (t + 1) := by
  have D := Op.duo
  have B := K.toCallMeetsLeftBase
  have ev : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → _ := fun {i} hi => B.foll Op ht n8 stay ex hi
  obtain ⟨y, y', ⟨hy, hy', ne⟩, two⟩ := K.two
  refine ⟨⟨K.inn, K.low.next D ((ev K.inn).imp id And.left), fun i hi => ?_⟩, B.half_next K.one Op.symm ht ex ev, y, y', ⟨hy, hy', ne⟩, two.next B Op ht ex hy' ne ev⟩
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, -⟩
  · rw [e2, e1]; exact mix_ge g0 g1 (K.falls i hi) le_rfl
  · rw [e1]
    rcases ev hi with k | ⟨k, -⟩
    · rw [k, e0]
    · exact k

/-- **At the coincidence with the exception** the state holds. -/
theorem callMeetsDrop_start (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (fall : (tgt r α c t g).2 ≤ (plc r α c t g).2) (M : CallHitLeftMeets r α c b b' Ξ l l' g t) (tm : Team (plc r α c t) w.1.col e)
    (lev : (tgt r α c t l).2 = (plc r α c t l).2 ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1) (drop : CallMeetsLeftDrop r α c b' Ξ l' t) : CallMeetsDropCore r α c b b' Ξ l l' g t := by
  have low : CallMeetsLeftDone r α c Ξ g t := ⟨M.right.1.le, M.right.2⟩
  have calm : ∀ f, Inner w.1.n (plc r α c 0 f).1 → CallMeetsLeftCalm r α c Ξ f t := fun f hf => by
    by_cases fg : f = g
    · rw [fg]; exact .inr low
    · exact .inl (M.rest f hf fg)
  obtain ⟨⟨-, x⟩, y, q, ⟨hy, hq⟩, e1, h1, h2⟩ := drop
  obtain ⟨y', -, -, ne, -, ⟨fy, oy⟩, -⟩ := others_of tm D.even n8 (D.lead' t).1 y
  refine ⟨⟨M.first.1.1, low, fun i hi => ?_⟩, ⟨g, ⟨M.first.1, fun f mf _ => calm f mf.1⟩, .inl ⟨calm g M.first.1.1, .inr (.inl lev)⟩⟩,
    y, y', ⟨hy, Mate.of D ⟨inner_of tm fy, oy⟩, ne⟩, .inl ⟨fun f mf _ => calm f mf.1, .inr ⟨⟨x, h1.trans h2⟩, fun f k mf hk h _ => callMeetsDrop_same (Ξ := Ξ) D mf hy hk hq (h.trans e1.symm)⟩⟩⟩
  by_cases ig : i = g
  · rw [ig]; exact fall
  · rw [(M.rest i hi ig).1]

/-! ## 4. What a pattern of the final phase asks -/

/-- **The one pattern that is left**, a condition on the colours and on the places and targets at `t`.  Exactly three followers besides `g` are under way: `x` and `x'`, the only followers of the colour `a`, and `u`, of a further colour; one of the three is of the half of `b`,
two are of that of `b'`.  All other followers but `g` rest at `Ξ` and have one colour, that of `z`; and the heights are within `1/4` of the rows of one level `X`, `g` with a colour `d` whose rank is larger than the sum of those of `z` and `g`. -/
def CallMeetsDropFits (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ x x' u z : Fin w.1.n, ((Kin r α c a x ∧ Kin r α c a x' ∧ x ≠ x') ∧ (Foe r α c a u ∧ u ≠ g) ∧ (Foe r α c a z ∧ z ≠ g) ∧ w.1.col u ≠ w.1.col z) ∧
    ((¬ CallMeetsLeftCalm r α c Ξ x t ∧ ¬ CallMeetsLeftCalm r α c Ξ x' t ∧ ¬ CallMeetsLeftCalm r α c Ξ u t) ∧ CallMeetsRests r α c Ξ z t) ∧
    (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → f ≠ x → f ≠ x' → f ≠ u → w.1.col f = w.1.col z ∧ CallMeetsRests r α c Ξ f t) ∧
    ((Mate r α c b u ∧ Mate r α c b' x ∧ Mate r α c b' x') ∨ (Mate r α c b' u ∧ Mate r α c b x ∧ Mate r α c b' x')) ∧
    ∃ d X, (rk (palette w.1.col) (w.1.col z) + rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) d ∧ rk (palette w.1.col) d ≤ rk (palette w.1.col) a) ∧
      (∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4) ∧ |(plc r α c t g).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4

/-- **The count**: a pattern of rows with some colour `d` for `g`, while `z` rests at `Ξ`, is the one of `CallMeetsDropFits`. -/
theorem CallMeetsDropCore.fits (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (iz : Inner w.1.n (plc r α c 0 z).1) (zg : z ≠ g) (hz : CallMeetsRests r α c Ξ z t)
    {d : Fin w.1.m} {X : ℝ} (hd : d ∈ palette w.1.col) (oth : ∀ f, f ≠ g → Inner w.1.n (plc r α c 0 f).1 → |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4)
    (own : |(plc r α c t g).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4) (one : (plc r α c t z).2 ≠ rowOf w.1.col X z → (plc r α c t g).2 ≠ row X (rk (palette w.1.col) d) → w.1.col z = d) :
    CallMeetsDropFits r α c b b' Ξ a g t := by
  obtain ⟨⟨key, da⟩, loud⟩ := K.toCallMeetsLeftBase.count D C iz zg hz hd oth own one
  have rkeq : ∀ {i j : Fin w.1.n}, rk (palette w.1.col) (w.1.col i) = rk (palette w.1.col) (w.1.col j) → w.1.col i = w.1.col j := fun h => rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h
  -- at most one follower of the half of `b`, and two of that of `b'`, are not calm
  have n1 : ∀ {f f'}, Mate r α c b f → Mate r α c b f' → ¬ CallMeetsLeftCalm r α c Ξ f t → ¬ CallMeetsLeftCalm r α c Ξ f' t → f = f' := fun {f f'} m m' h h' => by
    obtain ⟨y, ⟨-, hy⟩, -⟩ := K.one
    rw [not_imp_comm.1 (hy f m) h, not_imp_comm.1 (hy f' m') h']
  have n2 : ∀ {f f' f''}, Mate r α c b' f → Mate r α c b' f' → Mate r α c b' f'' → ¬ CallMeetsLeftCalm r α c Ξ f t → ¬ CallMeetsLeftCalm r α c Ξ f' t → ¬ CallMeetsLeftCalm r α c Ξ f'' t →
      f = f' ∨ f = f'' ∨ f' = f'' := fun {f f' f''} m m' m'' h h' h'' => by
    obtain ⟨y, y', -, ⟨calm, -⟩ | ⟨y₂, ⟨-, -, calm⟩, -⟩⟩ := K.two
    · exact .inl ((not_imp_comm.1 (calm f m) h).trans (not_imp_comm.1 (calm f' m') h').symm)
    · have k : ∀ {j}, Mate r α c b' j → ¬ CallMeetsLeftCalm r α c Ξ j t → j = y ∨ j = y₂ := fun {j} m h => or_iff_not_imp_left.2 fun h1 => not_imp_comm.1 (calm j m h1) h
      rcases k m h with k1 | k1 <;> rcases k m' h' with k2 | k2 <;> rcases k m'' h'' with k3 | k3 <;>
        first
          | exact .inl (k1.trans k2.symm)
          | exact .inr (.inl (k1.trans k3.symm))
          | exact .inr (.inr (k2.trans k3.symm))
  have kin : ∀ {x}, Kin r α c a x → x ≠ g ∧ ¬ CallMeetsLeftCalm r α c Ξ x t := fun {x} hx => by
    have xg : x ≠ g := fun h => by rw [← h, hx.2] at key; omega
    exact ⟨xg, loud x xg hx.1 (by rw [hx.2]; omega)⟩
  obtain ⟨x, x', ⟨hx, hx'⟩, ne⟩ := C.kin
  obtain ⟨u, hu, ug, uz⟩ : ∃ u, Foe r α c a u ∧ u ≠ g ∧ w.1.col u ≠ w.1.col z := by
    by_contra no
    push Not at no
    exact callMeetsLeft_hues D C (key.trans da) no
  have fz : Foe r α c a z := ⟨iz, fun h => by rw [h] at key; omega⟩
  have qu := loud u ug hu.1 fun h => uz (rkeq h)
  have qx := (kin hx).2
  have qx' := (kin hx').2
  have ux : u ≠ x := fun h => hu.2 (h ▸ hx.2)
  have ux' : u ≠ x' := fun h => hu.2 (h ▸ hx'.2)
  have calm : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ x → f ≠ x' → f ≠ u → CallMeetsLeftCalm r α c Ξ f t := fun f hf h1 h2 h3 => by
    by_contra q
    rcases callMeetsLeft_side D hf with m | m <;> rcases callMeetsLeft_side D hx.1 with m1 | m1 <;> rcases callMeetsLeft_side D hx'.1 with m2 | m2 <;> rcases callMeetsLeft_side D hu.1 with m3 | m3 <;>
      first
        | exact h1 (n1 m m1 q qx)
        | exact h2 (n1 m m2 q qx')
        | exact h3 (n1 m m3 q qu)
        | exact ne (n1 m1 m2 qx qx')
        | exact ux (n1 m3 m1 qu qx)
        | exact ux' (n1 m3 m2 qu qx')
        | exact (n2 m1 m2 m3 qx qx' qu).elim ne (Or.elim · (fun h => ux h.symm) fun h => ux' h.symm)
        | exact (n2 m m1 m2 q qx qx').elim h1 (Or.elim · h2 ne)
        | exact (n2 m m1 m3 q qx qu).elim h1 (Or.elim · h3 fun h => ux h.symm)
        | exact (n2 m m2 m3 q qx' qu).elim h2 (Or.elim · h3 fun h => ux' h.symm)
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → f ≠ x → f ≠ x' → f ≠ u → w.1.col f = w.1.col z ∧ CallMeetsRests r α c Ξ f t := fun f hf fg h1 h2 h3 => by
    have q := calm f hf h1 h2 h3
    have ec : w.1.col f = w.1.col z := rkeq (by_contra fun h => loud f fg hf h q)
    refine ⟨ec, q.resolve_right fun k => ?_⟩
    have k1 := (abs_le.1 (oth f fg hf)).1
    have k2 := (abs_le.1 (oth z zg iz)).2
    have er : rowOf w.1.col X f = rowOf w.1.col X z := by unfold rowOf; rw [ec]
    rw [er] at k1
    rw [hz.2] at k2
    linarith [k.1, SevenLastManyEightRest.row_low (w := w) Ξ f]
  have pack : ∀ {x x' : Fin w.1.n}, Kin r α c a x → Kin r α c a x' → x ≠ x' → (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → f ≠ x → f ≠ x' → f ≠ u → w.1.col f = w.1.col z ∧ CallMeetsRests r α c Ξ f t) →
      ((Mate r α c b u ∧ Mate r α c b' x ∧ Mate r α c b' x') ∨ (Mate r α c b' u ∧ Mate r α c b x ∧ Mate r α c b' x')) → CallMeetsDropFits r α c b b' Ξ a g t := fun {x x'} hx hx' ne rest h =>
    ⟨x, x', u, z, ⟨⟨hx, hx', ne⟩, ⟨hu, ug⟩, ⟨fz, zg⟩, uz⟩, ⟨⟨(kin hx).2, (kin hx').2, qu⟩, hz⟩, rest, h, d, X, ⟨key, da⟩, oth, own⟩
  rcases callMeetsLeft_side D hx.1 with m1 | m1 <;> rcases callMeetsLeft_side D hx'.1 with m2 | m2 <;> rcases callMeetsLeft_side D hu.1 with m3 | m3
  · exact (ne (n1 m1 m2 qx qx')).elim
  · exact (ne (n1 m1 m2 qx qx')).elim
  · exact (ux (n1 m3 m1 qu qx)).elim
  · exact pack hx hx' ne rest (.inr ⟨m3, m1, m2⟩)
  · exact (ux' (n1 m3 m2 qu qx')).elim
  · exact pack hx' hx ne.symm (fun f hf h1 h2 h3 h4 => rest f hf h1 h3 h2 h4) (.inr ⟨m3, m2, m1⟩)
  · exact pack hx hx' ne rest (.inl ⟨m3, m1, m2⟩)
  · exact ((n2 m1 m2 m3 qx qx' qu).elim ne (Or.elim · (fun h => ux h.symm) fun h => ux' h.symm)).elim

/-- **The colours of the pattern**: exactly two followers have the colour `a`, exactly one besides `g` has another colour than `a` and than `z`, and there are at most four colours.  A condition on the team, not on the state. -/
theorem CallMeetsDropFits.colours (F : CallMeetsDropFits r α c b b' Ξ a g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) : (∃ x x', x ≠ x' ∧ ∀ f, Kin r α c a f ↔ f = x ∨ f = x') ∧
    (∃ u z, w.1.col u ≠ w.1.col z ∧ ∀ f, Foe r α c a f → f ≠ g → f ≠ u → w.1.col f = w.1.col z) ∧ (palette w.1.col).card ≤ 4 := by
  obtain ⟨x, x', u, z, ⟨⟨hx, hx', ne⟩, ⟨hu, ug⟩, ⟨hz, zg⟩, uz⟩, -, rest, -, d, X, ⟨key, da⟩, -⟩ := F
  have foe : ∀ f, Foe r α c a f → f ≠ g → f ≠ u → w.1.col f = w.1.col z := fun f hf h1 h2 => (rest f hf.1 h1 (hf.ne hx).symm (hf.ne hx').symm h2).1
  refine ⟨⟨x, x', ne, fun f => ⟨fun hf => ?_, ?_⟩⟩, ⟨u, z, uz, foe⟩, ?_⟩
  · by_contra no
    push Not at no
    have fg : f ≠ g := fun h => by rw [← h, hf.2] at key; omega
    exact hz.2 ((rest f hf.1 fg no.1 no.2 fun h => hu.2 (h ▸ hf.2)).1.symm.trans hf.2)
  · rintro (rfl | rfl)
    exacts [hx, hx']
  · refine (Finset.card_le_card (t := {a, w.1.col g, w.1.col z, w.1.col u}) fun q hq => ?_).trans Finset.card_le_four
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases callMeetsLeft_last (l := l) (l' := l') D C j with h | h
    · exact .inl h
    by_cases jg : j = g
    · exact .inr (.inl (by rw [jg]))
    by_cases ju : j = u
    · exact .inr (.inr (.inr (by rw [ju])))
    · exact .inr (.inr (.inl (foe j h jg ju)))

/-- **`CallMeetsColumn` needs the pattern.** -/
theorem CallMeetsDropCore.column (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (h : CallMeetsColumn r α c b Ξ l g t) : CallMeetsDropFits r α c b b' Ξ a g t := by
  obtain ⟨z, d, X, ⟨⟨iz, zg⟩, hz⟩, hd, oth, own, one⟩ := callMeetsLeft_column D K.inn h
  exact K.fits D C iz zg hz hd oth own one

/-- **`CallMeetsTurned` needs the pattern.** -/
theorem CallMeetsDropCore.turned (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (h : CallMeetsTurned r α c Ξ g t) : CallMeetsDropFits r α c b b' Ξ a g t := by
  obtain ⟨-, -, ⟨z, ⟨iz, zg⟩, hz⟩, d, X, V⟩ := h
  refine K.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-! ## 5. The two stretches after the coincidence -/

/-- **`g` keeps its target while both leaders are on their base columns**, until `CallMeetsColumn` comes. -/
theorem callMeetsDrop_stay (M : CallMeetsOut r α c b b' Ξ h l l' g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (no : ¬ CallMeetsColumn r α c b Ξ l g t) (base : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) :
    tgt r α c (t + 1) g = tgt r α c t g := by
  have D := Op.duo
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  have tm := team_le D fun β p hp => by rw [base β p hp, SevenOver.offs_self]
  have hb := base b l (D.lead t)
  have hg := (M.mate.at D t).1
  rw [e0]
  rcases SevenLastBadInside.gate tm (Op.no_wait ht) (M.no_home D) hg.foll hT with h | ⟨cc, hc, cf, X, hI | hF⟩
  · exact h
  · obtain ⟨z, ⟨mz, -⟩, hz⟩ := M.ex
    have h1 : (plc r α c t l).2 = X + (plc r α c t g).2 := congrArg Prod.snd (lead_in_service tm D.even (D.lead t) (by rw [hb, SevenOver.offs_self]) hc hI)
    have h2 := foll_le (mz.at D t).1.foll (.inl hI)
    linarith [hz.2, M.lead.1, M.high.2]
  · exact (no ⟨⟨hb, by rw [M.lead.1]; exact M.high.1, by rw [M.lead.1]; exact M.high.2⟩, M.low, M.ex, g, cc, _, X, hg, hc, cf, hF⟩).elim

/-- **From the coincidence to the first time at which `l` is held or `CallMeetsColumn` holds**: the state is kept. -/
theorem callMeetsDrop_held (M : CallMeetsOut r α c b b' Ξ h l l' g s) (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (ex : ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsHeld r α c b Ξ l g t ∨ CallMeetsColumn r α c b Ξ l g t)) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ (CallMeetsHeld r α c b Ξ l g t ∨ CallMeetsColumn r α c b Ξ l g t) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t := by
  obtain ⟨⟨st, tT⟩, hit⟩ := Nat.find_spec ex
  have first : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ (CallMeetsHeld r α c b Ξ l g τ ∨ CallMeetsColumn r α c b Ξ l g τ) := fun τ h1 h2 h => Nat.find_min ex h2 ⟨⟨h1, by omega⟩, h⟩
  generalize Nat.find ex = t at *
  have run : ∀ τ, s ≤ τ → τ ≤ t → CallMeetsOut r α c b b' Ξ h l l' g τ ∧ CallMeetsDropCore r α c b b' Ξ l l' g τ := by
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
      exact ⟨(M.next Op (by omega) inn (fun h => no (.inl h)) (fun h => no (.inr h))).1, K.next Op (by omega) n8 (callMeetsDrop_stay M Op (by omega) fun h => no (.inr h)) ⟨z, ⟨mz.1, zg⟩, hz⟩⟩
  exact ⟨t, ⟨st, tT⟩, hit, (run t st le_rfl).2⟩

/-- **One event while the target of `g` is lower than its row**, and `g` does not turn. -/
theorem CallMeetsDropCore.kept (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (A : CallMeetsKept r α c Ξ l g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ex : CallMeetsLeftEx r α c Ξ g t)
    (no : ¬ CallMeetsTurned r α c Ξ g t) : CallMeetsDropCore r α c b b' Ξ l l' g (t + 1) ∧ CallMeetsKept r α c Ξ l g (t + 1) := by
  have D := Op.duo
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  refine ⟨K.next Op ht n8 (fun base => ?_) ex, (A.next Op ht iz zg hz no).1⟩
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  have tm := team_le D fun β p hp => by rw [base β p hp, SevenOver.offs_self]
  rw [e0]
  exact (SevenLastFalls.look_read tm D.even (D.inner t K.inn).foll hT base).resolve_right fun ⟨d, X, V, _⟩ => no ⟨⟨by rw [← e0]; exact A.low.2, e0⟩, base, ex, d, X, V⟩

/-! ## 6. The exact hit -/

/-- **The states that are left after the exception**, conditions on the places and targets at the one time `t`: `l` is held and `g` rests on its row; or `CallMeetsServed` with the facts of `CallMeetsKept`; or `CallMeetsColumn` or `CallMeetsTurned`, **and then only with the
one pattern of `CallMeetsDropFits`**.  In all of them at most one follower of the half of `b` and two of that of `b'` have been called and are not down. -/
def CallMeetsDropState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (t : ℕ) : Prop :=
  ((CallMeetsHeld r α c b Ξ l g t ∧ (tgt r α c t g).2 = rowOf w.1.col Ξ g) ∨ (CallMeetsServed r α c Ξ g t ∧ CallMeetsKept r α c Ξ l g t) ∨
    (CallMeetsColumn r α c b Ξ l g t ∨ CallMeetsTurned r α c Ξ g t ∧ CallMeetsKept r α c Ξ l g t) ∧ CallMeetsDropFits r α c b b' Ξ a g t) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t

/-- It is a case of `CallMeetsLeftRare` of task 8065. -/
theorem CallMeetsDropState.old (h : CallMeetsDropState r α c b b' Ξ a l l' g t) : CallMeetsLeftRare r α c b Ξ l g t := by
  rcases h with ⟨h | ⟨h, k⟩ | ⟨h | ⟨h, k⟩, -⟩, -⟩
  · exact .inl h
  · exact .inr (.inr ⟨.inl h, k⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨.inr h, k⟩)

/-- **With a third follower of the colour `a`, or with five colours or more, neither `CallMeetsColumn` nor `CallMeetsTurned` is left.** -/
theorem CallMeetsDropState.free (h : CallMeetsDropState r α c b b' Ξ a l l' g t) (D : Duo r α c e b b' l l') (C : Cast r α c l l' a)
    (big : (∃ x x' x'', (Kin r α c a x ∧ Kin r α c a x' ∧ Kin r α c a x'') ∧ x ≠ x' ∧ x ≠ x'' ∧ x' ≠ x'') ∨ 5 ≤ (palette w.1.col).card) :
    (CallMeetsHeld r α c b Ξ l g t ∧ (tgt r α c t g).2 = rowOf w.1.col Ξ g) ∨ (CallMeetsServed r α c Ξ g t ∧ CallMeetsKept r α c Ξ l g t) := by
  rcases h.1 with h | h | ⟨-, F⟩
  · exact .inl h
  · exact .inr h
  exfalso
  obtain ⟨⟨y, y', -, k⟩, -, k4⟩ := F.colours D C
  rcases big with ⟨x, x', x'', ⟨h1, h2, h3⟩, n1, n2, n3⟩ | big
  · rcases (k x).1 h1 with rfl | rfl <;> rcases (k x').1 h2 with rfl | rfl <;> rcases (k x'').1 h3 with rfl | rfl <;> simp_all
  · omega

/-- **From the coincidence with the exception**: the start is over in time, or `CallMeetsDropState` holds at one time. -/
theorem callMeetsDrop_state {u : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (mg : Mate r α c b g) (Mo : CallMeetsOut r α c b b' Ξ h l l' g u) (near : -(1 / 3) ≤ offs b (plc r α c u l).1)
    (K : CallMeetsDropCore r α c b b' Ξ l l' g u) (hE : r.EpochsBetween (callMeetsWay N + restEpochs J N) u T) : ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsDropState r α c b b' Ξ a l l' g t := by
  have D := Op.duo
  obtain ⟨q, E₁, E₂⟩ := epochs_add _ hE
  have qT := epochs_le E₂
  have Oq : Opn r α c e b b' l l' q := ⟨D, Op.frame, fun t h => Op.opn t (h.trans qT)⟩
  obtain ⟨t, ⟨h1, h2⟩, A | A, K'⟩ := callMeetsDrop_held Mo K Oq n8 (Mo.ends Oq hH hN near E₁)
  swap
  · exact ⟨t, ⟨h1, h2.trans qT⟩, .inr (.inr ⟨.inl A, K'.column D C A⟩), K'⟩
  rcases A.right.2.eq_or_lt with k | k
  · exact ⟨t, ⟨h1, h2.trans qT⟩, .inl ⟨A, k⟩, K'⟩
  have turn : ∀ {τ}, CallMeetsTurned r α c Ξ g τ → CallMeetsKept r α c Ξ l g τ → CallMeetsDropCore r α c b b' Ξ l l' g τ → CallMeetsDropState r α c b b' Ξ a l l' g τ := fun h k K =>
    ⟨.inr (.inr ⟨.inr ⟨h, k⟩, K.turned D C h⟩), K⟩
  obtain ⟨t', ⟨h3, h4⟩, ⟨h, k'⟩, I⟩ := callMeetsLeft_leaves
    (I := fun τ => (CallMeetsDropCore r α c b b' Ξ l l' g τ ∧ CallMeetsKept r α c Ξ l g τ) ∨ ∃ τ', (t ≤ τ' ∧ τ' ≤ τ) ∧ CallMeetsDropState r α c b b' Ξ a l l' g τ') A Op mg hH hN hJ k
    (.inl ⟨K', mg.1, ⟨A.right.1.le, k⟩, ⟨A.inn.2.2.le, by rw [A.rest]; exact A.inn.2.2.le⟩, A.floor⟩)
    (fun τ h3 h4 ex I => by
      rcases I with ⟨K, k⟩ | ⟨τ', ⟨h5, h6⟩, I⟩
      · by_cases tu : CallMeetsTurned r α c Ξ g τ
        · exact .inr ⟨τ, ⟨h3, by omega⟩, turn tu k K⟩
        · exact .inl (K.kept k Op h4.le n8 ex tu)
      · exact .inr ⟨τ', ⟨h5, by omega⟩, I⟩) (epochs_earlier h2 E₂)
  rcases I with ⟨K, -⟩ | ⟨τ', ⟨h5, h6⟩, I⟩
  · rcases h with h | h
    · exact ⟨t', ⟨h1.trans h3, h4⟩, .inr (.inl ⟨h, k'⟩), K⟩
    · exact ⟨t', ⟨h1.trans h3, h4⟩, turn h k' K⟩
  · exact ⟨τ', ⟨h1.trans h5, h6.trans h4⟩, I⟩

/-- **What follows the coincidence**, up to `T`: it comes at a time `u` after `v`, and at one time `t`, not before `u`, `CallMeetsLeftState` holds; or the exception holds at `u`, and `CallMeetsDropState` at `t`. -/
def CallMeetsDropAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u t, (v < u ∧ u ≤ t ∧ t ≤ T) ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)

/-- **Containment**: it implies the condition of task 8065. -/
theorem CallMeetsDropAfter.old (h : CallMeetsDropAfter r α c b b' Ξ a l l' g v T) : CallMeetsLeftAfter r α c b b' Ξ l l' g v T := by
  obtain ⟨u, t, h1, h2, h3⟩ := h
  exact ⟨u, t, h1, h2, h3.imp id (And.imp id CallMeetsDropState.old)⟩

/-- **The exact hit, any place and target of `l'`**: the start is over within `callMeetsEpochs` epochs, or `CallMeetsDropAfter`. -/
theorem callMeetsDrop_exact (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) : CallMeetsDropAfter r α c b b' Ξ a l l' g v T := by
  have D := Op.duo
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, neg, near⟩ := callMeetsLeft_meets Op n8 hH hN hJ C V dn A hE
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · have tm := team_le D fun β p hp => by
      rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
      · rw [k, k']; exact neg.le
      · rw [k, k']; exact drop.1.1.le
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsDrop_state Op n8 hH hN hJ C M.first.1 Mo near (callMeetsDrop_start D n8 fall M tm lev drop) E
    exact ⟨u, t, ⟨vu, h1, h2⟩, M, .inr ⟨drop, h3⟩⟩
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op n8 hH hN hJ C M Mo P fall lev neg near drop E
    exact ⟨u, t, ⟨vu, h1, h2⟩, M, .inl h3⟩

/-! ## 7. The smaller residual -/

/-- **After every exact hit `CallMeetsDropAfter` holds**, up to `T`, for either leader. -/
def CallMeetsDropAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsDropAfter r α c β β' Ξ a p p' g v T

/-- It contains the condition of task 8065. -/
theorem CallMeetsDropAll.old (h : CallMeetsDropAll r α c b b' Ξ a l l' O v T) : CallMeetsLeftAll r α c b b' Ξ l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsDropAll` holds at every departure**, girt team or not. -/
theorem callMeetsDrop_all (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T) :
    CallMeetsDropAll r α c b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsDrop_exact Op n8 hH hN hJ C V dn A hE
  · exact callMeetsDrop_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsLeftRest` of task 8065, with `CallMeetsDropAll` after the departure. -/
def CallMeetsDropRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsDropAll r α c b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8065. -/
theorem CallMeetsDropRest.old (h : CallMeetsDropRest r α c b b' H Ξ a e l l' s t T) : CallMeetsLeftRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsJoin` epochs, or in the first two epochs a leader calls and `CallMeetsDropRest` holds. -/
theorem callMeetsDrop_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsJoin J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsDropRest r α c b b' H Ξ a e l l' s t T :=
  callMeetsLeft_over_or_of D n8 hF hH hN hJ C S F hk hE fun Op _ _ _ V h => callMeetsDrop_all Op n8 hH hN hJ C V h

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsLeft_over_or_never` of task 8065, with `CallMeetsDropRest` in place of `CallMeetsLeftRest`. -/
theorem callMeetsDrop_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsJoin J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsDropRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsLeft_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsDrop_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsDrop
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
