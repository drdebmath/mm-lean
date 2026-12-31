module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSomeFalse
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFollJoin

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the reductions without a false start

Hub task 7990, after 7966 (`SevenLastHomeOutSomeFalse.lean`) and 7967 (`SevenLastHomeOutFollJoin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  An *old target* is one from a look before the
present state.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders are at their ends, and `l'` looks and has a good view, but `l` still has an old target straight below.  `SomeFalse` is a false start in one of the two orders of the
leaders, at some time; `StaleStart` is one at which some follower has its target off `H`.  A follower is **`Near`** `H` if its place and its target are within `1/4` of `H`, and on `H` unless no other follower has its colour (and there are two colours).
`Falls`: `l` goes below its home line, `l'` is not inside, and all followers are `Near`.

## Results

1. **`near_ends`**: a false start at which all followers are `Near` `H` is over in time.  Up to now this was known only with all targets on `H` (`start_ends`).  **`falls_over`**: so `Falls`, with `l` going down on its column, is over in time, for any colours.
2. **One joint residual with no false start** (`over_or_homeNext`, `over_or_outNext`): case B with both leaders home is over in time, or `HomeNext`.  Its part `OutNext` is `OutJoin` of 7967 without any `SomeFalse` and without the case `Falsely`.
   **It is contained in both old residuals**: `OutNext.outJoin`, `OutNext.outCome`, `HomeNext.homeJoin`, `HomeNext.homeCome`.  What it takes out of `OutJoin` is over in time: each `SomeFalse` that the reductions leave comes from a state that is itself over in time.
3. **From `Called`** (`calledNext_of`, `over_or_calledNext`): over in time, or `CalledNext`, which is part of `CalledTo` and of `OldFoll ∨ LeadHome`.
4. **`StaleStart` with any history** (`farStale_of`): over in time, or `FarStale`: at this very false start some follower is not `Near` (`FarStart`, a condition on one state): its old target is more than `1/4` off `H`, or it is off `H` and either the other
   followers have two colours or all followers have one colour.  `FarStale` is contained in `StaleStart`.  It is **not** shown that a `FarStart` occurs in an admitted run, nor that it is over in time.  No reduction of this file leaves one.

## Why

* **Where the false starts came from.**  `rest_ends`, `still_ends` and `arrives` leave one only from a state with all followers at rest; 7966 closed these (`rest_over`, `still_over`, `arrives_over`).  `hue_ends`, `sunk_ends` and `inside_ends` leave one only from
  `Falls`, or from a state that keeps all followers `Near`.  So `near_ends` and `falls_over` close all of them.
* **`near_ends`.**  Let `f` be the one follower with an old target off `H`; all others have the colour of `g` and rest.  The known way leads from a false start to the first `Lift`, where all followers are on their rows under a level `Z ≠ H`.  `Pace` is what holds in
  between: `f` is near `H`, or it is more than `1/4` below, and at most one follower has been called.
* **No second call.**  The signals for all followers lie on one circle about `(b', H)`.  So a place straight below a signal point is on no ray of the service (`ray_exact`), and `l'`, once it is `Held` in the column of a signal, gets no good view that would send
  it to another follower.  Hence at the `Lift` some follower of the colour of `g` is still on `H`, against the rows under `Z`.
* The other proofs of parts 3 to 5 follow the accepted ones (7852, 7853, 7860, 7967) step by step, with the closed cases taken out and larger numbers of epochs.  The accepted files are not changed.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no
leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders
exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Colours* is `hu : Hues` (two followers have different colours).  `hE` gives the number of epochs in the last column.  In an open run "over in time" is a contradiction, so it does not
appear in the conclusions with Open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`near_ends`** | Open, Eight, Low, `F : FalseStart` at `s`, `near` (all followers are `Near` `H` at `s`), `hE` | PROVED: contradiction; `startEpochs` |
| **`falls_over`** | `S : Falls` at `s`, `hx` (the target of `l` is on its column), Open, Eight, Low, `hE` | PROVED: contradiction; `nearEpochs` |
| **`far_of_false`** | Open, Eight, Low, `F : FalseStart` at `s`, `hE` | PROVED: `FarStart` at `s`; `startEpochs` |
| **`farStale_of`** | Open, Eight, Low, `h : StaleStart` up to `T₁`, `hE` from `T₁` on | PROVED: `FarStale` up to `T₁`; `startEpochs` |
| **`over_or_homeNext`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeNext` for one of the two leaders; `homeNextEpochs` |
| **`over_or_outNext`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutNext`; `homeNextEpochs` |
| `outNext_of` | Open, Eight, Low, Rooted, Home, Read, `h : OutCalled` up to `T₁`, `hE` from `T₁` on (`nextEpochs`), `hE'` from `t` on (`outEpochs N`) | PROVED: `OutNext` |
| **`calledNext_of`** | Open, Eight, Low, `h : Called` at `s`, `hE` | PROVED: `CalledNext`; `nextEpochs` |
| `over_or_calledNext` | Duo, Eight, Bounds, `h` (`Called` at `s` for one of the two leaders), `hE` | PROVED: over in time, or `CalledNext` for one of the two leaders; `nextEpochs` |
| `restNext_of` | Open, Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `RestNext`; `comeEpochs + settleEpochs` |
| `endedNext_of`; `arrivedNext_of`; `insideNext_of` | Open, Eight, Low, `h : Homed` up to `T₁` and `hE` from `T₁` on; `h : Arrived`, `hE`; `h : Inside`, `hE` | PROVED: `EndedNext`; `ArrivedNext`; `InsideNext`; `settleEpochs` twice, `tailEpochs` |
| `hue_over` | Open, Eight, Colours, Low, `F : AllAt` at `s` (all followers rest on `H`), `home'` (`l'` rests at its end), `home` (`l` is on its base column), `o` (the target of `l` is not inside), `ne` (if it is outside, `l` is not at the height `H`), `hE` | PROVED: `Rising` at some time; `hueEpochs` |
| `arrived_over`; `inside_over` | Open, Eight, Low, `h : Arrived`; `h : Inside`; `hE` | PROVED: `Rising` at some time, or `Inside` at `s`; `Rising` or `Crossing` at some time; `arrivedEpochs`; `insideEpochs` |
| `sunk_over` | `F : AllAt` at `s`, `S : Sunk` (for `l'`), `o` (`l` is not outside), Open, Eight, Colours, Low, `hE` | PROVED: `Crossing` at some time; `sunkEpochs` |
| `away_over` | Open, Eight, Low, `rest` (all followers rest, at any heights), `p`, `z` (place and target of `l'` are outside), `hE` | PROVED: `Homed`; `awayEpochs` |
| `two_over` | Open, Eight, Low, `E₁`, `E₂` (two epochs), `hx` (a leader is outside all through them), `hE` after them | PROVED: `Homed`; `awayEpochs` |
| `homed_or_back` | Open, Eight, Low, `hH : HomeX` at `s`, `hE` | PROVED: `Homed`, or `Back` at some time with `awayEpochs` left; `backEpochs` |
| `homed_or_meets` | Open, Eight, Low, `hH : HomeX` at `s`, `S : Back` at `τ`, `hg`, `gH` (the follower `g` has its target on `H` at `s`), `hE` from `τ` on | PROVED: `Homed` or `Meets`; `startEpochs` |
| `oldFoll_over` | Open, Eight, Low, `h : OldFoll` at `s`, `hE` | PROVED: `FollHomed`; `backEpochs` |
| `ray_exact` | Duo, `hi`, `hj` (`i`, `j` are in the half of `l'`), `k1`, `k2` (`k` from 1 to the number of colours), `s0`, `s1` (`0 ≤ s ≤ 1`), `hP` (`P` is on the ray to the signal for `j`), `h1`, `h2` (`P` is in the column of the `k`-th signal for `i`, not above it) | PROVED: `j = i` and `s = 1` |
| `good_way` | Duo, `K : Stand`, `tm : Team` at `t`, `gH` (`g` is on `H`), `hl` (`l'` looks), `home`, `lH` (`l` is on its base column, at the height `H`), `hI` (the view is one of a service) | PROVED: the service is on `H`, and `l'` is on the ray to a signal |
| `row_apart` | `K : Stand` | PROVED: the row of the leaders is at least `1` off `H` |
| `pace_lead` | `S : Pace` at `t`, `hf` (`f` is in the half of `l'`), Open, `ht : t ≤ T`, `K : Stand`, `Pl : Plain`, `nb` (nobody is `Beneath`), `hl` (`l'` looks), `good` (a good view is one of a service, with `l` at the height `H`) | PROVED: `Pace` with the new target of `l'` |
| `pace_foll` | `S`, `hf`, Open, `ht`, Eight, `K`, `Pl`, `nb` as before, `hi`, `hl` (the follower `i` looks), `hq`, `hq'` (`q'` has the new target of `i` and the old ones of the others) | PROVED: `Pace` with `q'` |
| `pace_next` | `S`, `hf`, Open, `ht`, Eight, `K`, `Pl`, `nb` as before, `nb'` (no follower but `f` is under `H` with its target after the event), `good` (as before, if `l'` looks) | PROVED: `Pace` at `t + 1` |
| `pace_run` | Open, Eight, `K : Stand`, `hf`, `one` (all followers but `f` have the colour of `g`), `S : Pace` at `s`, `sv`, `vT` (`s ≤ v ≤ T`), `half` (the half of `l` rests on `H` at `s`), `base` (from `s` to `v`: `l` is not inside, `l'` is not above `H`, no homecoming), `good` (as before, from `s` to `v`), `rows` (at `v` all followers are on their rows under `Z`) | PROVED: `Pace` at `v` |
| `Pace.on`; `Pace.congr`; `Pace.move` | `S : Pace`; and `hj`, `jf` (a follower other than `f`); and `hf`, `h` (the same heights for all followers); and `hb` (`b' ≠ 0`), `b0`, `b1` (`0 ≤ β ≤ 1`), `h` (each robot goes part of its way), `nb` (no follower but `f` gets under `H` with its target) | PROVED: it is on `H`; `Pace`; `Pace` after a move |
| `leg_mix`; `Held.mix`; `Held.side` | `h : Leg`; `h : Held`; both with `hb`, `b0`, `b1` as before; `h : Held` | PROVED: the same after a part of the way; if the place is not inside, the target is not |
| `OutNext.outJoin`, `OutNext.outCome`; `HomeNext.homeJoin`, `HomeNext.homeCome`; `CalledNext.calledTo`, `CalledNext.come`; `InsideNext.insideTo`, `ArrivedNext.arrivedTo`, `RestNext.restTo`, `EndedNext.endedTo`, `FollNext.follTo`; `FarStale.staleStart` | `h`, the smaller residual | PROVED: the older residual, at the same times |
| `Homed.symm`; `Homed.mono`; `homed_of` | `h : Homed`; also `h0`, `h'` (a longer time); `h` (`Arrived` at some time for one of the leaders), `h0` | PROVED: `Homed` |
| `Held`, `Pace`, `FarStart`, `FarStale`, `Homed`, `FollHomed`, `InsideNext`, `ArrivedNext`, `RestNext`, `EndedNext`, `FollNext`, `CalledNext`, `OutNext`, `HomeNext`; `nearEpochs`, `hueEpochs`, `arrivedEpochs`, `sunkEpochs`, `insideEpochs`, `awayEpochs`, `backEpochs`, `tailEpochs`, `settleEpochs`, `nextEpochs`, `homeNextEpochs` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run for this file.

**Not covered here.**  These cases stay open:

* **`FarStart`**: a false start with a follower that is not `Near`, as in 4.  Neither a run nor a proof that it is over in time is given.  It matters only for a `SomeFalse` that is given with no history.
* **What `HomeNext` still leaves after `Arrived`**: `Rising` and then `Stalled` or `Spoiled`; `Inside` and then `Crossing`.  Taken over as they are.
* **What it still leaves of an old target of a follower**: `MeetsLeft`, if a follower rests on `H`; `Back`, if none does (in case B then with a `Misread` before).  Taken over as they are.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeNext` is stated for one only.
* Strictness: that a run reaches one of the states taken out is not proved, only that they are over in time and the containments.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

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

namespace SevenLastHomeOutStaleStart

/-! ## 1. From a false start beside one old target near `H` to the first `Lift` -/

section chain

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeOutLess (Fo Hues Two FalseStart Falls third_one)
open SevenLastHomeOutFalse (Halfway Served half_two falseEpochs servedEpochs)
open SevenLastHomeFew (hull)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained
open SevenLastHomeOutStale (half_or own_at sig_facts foll_of)
open SevenLastHomeOutSkewed (Plain Beneath Leg Calm look beneath_next third_half foll_ne same_col keep_side straight_mix)
open SevenLastHomeOutSomeFalse (startEpochs start_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i j f : Fin w.1.n}
  {s t v T T₁ N J k : ℕ} {H B Z β L a : ℝ} {P Q Q' : ℝ × ℝ} {p q p' q' : Fin w.1.n → ℝ}

/-- **`l'` in the column of a signal for the follower `i`**, at the signal point or straight below it, with its target straight below its place; or `Deep`. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (i : Fin w.1.n) (P Q : ℝ × ℝ) : Prop :=
  ((Q.1 = P.1 ∧ Q.2 ≤ P.2) ∧ offs b' P.1 < 0 ∧ ∃ k : ℕ, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ P.1 = (sig w.1.n (palette w.1.col).card b' H (plc r α c 0 i).1 k).1 ∧
    P.2 ≤ (sig w.1.n (palette w.1.col).card b' H (plc r α c 0 i).1 k).2) ∨ SevenLastHomeOutSkewed.Deep b' H P Q

/-- **From a false start to the first `Lift`, beside one old target near `H`**, of the follower `f`; all other followers are on `H`.  `P`, `Q` are place and target of `l'`; `p`, `q` the heights of places and targets.  One of:

* `f` is within `1/4` of `H`, place and target, the others rest, and `l'` is on its `Leg`;
* the same for `f`, but another follower `i` was called and is still on `H`, and `l'` is `Held` for `i`;
* `f` is within `1/4` of `H`, its target is not more than `1/4` above `H`, the others rest, and `l'` is `Held` for `f`;
* `f` is more than `1/4` below `H`, place and target, and the others rest. -/
def Pace (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H L : ℝ) (f : Fin w.1.n) (P Q : ℝ × ℝ) (p q : Fin w.1.n → ℝ) : Prop :=
  ((|p f - H| ≤ 1 / 4 ∧ |q f - H| ≤ 1 / 4) ∧ (∀ j, Fo r α c j → j ≠ f → p j = H ∧ q j = H) ∧ Leg r α c b' H P Q) ∨
  ((|p f - H| ≤ 1 / 4 ∧ |q f - H| ≤ 1 / 4) ∧ ∃ i, (InHalf r α c b' i ∧ i ≠ f) ∧ (∀ j, Fo r α c j → j ≠ f → j ≠ i → p j = H ∧ q j = H) ∧ (p i = H ∧ q i ≤ H) ∧ Held r α c b' H i P Q) ∨
  ((|p f - H| ≤ 1 / 4 ∧ q f ≤ H + 1 / 4) ∧ (∀ j, Fo r α c j → j ≠ f → p j = H ∧ q j = H) ∧ Held r α c b' H f P Q) ∨
  ((p f < H - 1 / 4 ∧ q f < H - 1 / 4) ∧ (∀ j, Fo r α c j → j ≠ f → p j = H ∧ q j = H) ∧ (q f ≤ p f ∨ (|p f - L| ≤ 1 / 4 ∧ |q f - L| ≤ 1 / 4)) ∧ (0 ≤ offs b' P.1 → 0 ≤ offs b' Q.1))

/-- All followers but `f` are on `H`. -/
theorem Pace.on (S : Pace r α c b' H L f P Q p q) (hj : Fo r α c j) (jf : j ≠ f) : p j = H := by
  rcases S with ⟨-, h, -⟩ | ⟨-, i, -, h, h', -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact (h j hj jf).1
  · by_cases ji : j = i
    · rw [ji]; exact h'.1
    · exact (h j hj jf ji).1
  · exact (h j hj jf).1
  · exact (h j hj jf).1

theorem Pace.congr (S : Pace r α c b' H L f P Q p q) (hf : Fo r α c f) (h : ∀ j, Fo r α c j → p' j = p j ∧ q' j = q j) : Pace r α c b' H L f P Q p' q' := by
  have ef := h f hf
  unfold Pace
  rw [ef.1, ef.2]
  rcases S with ⟨h0, h1, h2⟩ | ⟨h0, i, hi, h1, h2, h3⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact .inl ⟨h0, fun j hj n => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj n, h2⟩
  · exact .inr (.inl ⟨h0, i, hi, fun j hj n n' => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj n n', by rw [(h i hi.1.1).1, (h i hi.1.1).2]; exact h2, h3⟩)
  · exact .inr (.inr (.inl ⟨h0, fun j hj n => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj n, h2⟩))
  · exact .inr (.inr (.inr ⟨h0, fun j hj n => by rw [(h j hj).1, (h j hj).2]; exact h1 j hj n, h2⟩))

theorem leg_mix (h : Leg r α c b' H P Q) (hb : b' ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Leg r α c b' H (partWay P Q β) Q := by
  rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨f, hf, s, s', ⟨s0, ss, s1⟩, rfl, rfl⟩ | k
  · refine .inl ⟨?_, k2⟩
    show 0 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix hb]; exact Settle.le_mix b0 b1 k1 k2
  · exact .inr (.inl ⟨by rw [straight_mix k1]; exact k1, Settle.le_mix b0 b1 k2 le_rfl⟩)
  · exact .inr (.inr (.inl ⟨f, hf, s + β * (s' - s), s', ⟨Settle.le_mix b0 b1 s0 (s0.trans ss), Settle.mix_le b0 b1 ss le_rfl, s1⟩, mix_onWay _ _ _ _ _ _, rfl⟩))
  · exact .inr (.inr (.inr (k.mix hb b0 b1)))

theorem Held.mix (h : Held r α c b' H i P Q) (hb : b' ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Held r α c b' H i (partWay P Q β) Q := by
  rcases h with ⟨⟨m1, m2⟩, m3, k, hk, m4, m5⟩ | m
  · left
    rw [straight_mix m1]
    exact ⟨⟨m1, Settle.le_mix b0 b1 m2 le_rfl⟩, m3, k, hk, m4, (Settle.mix_le b0 b1 le_rfl m2).trans m5⟩
  · exact .inr (m.mix hb b0 b1)

theorem Held.side (h : Held r α c b' H i P Q) : 0 ≤ offs b' P.1 → 0 ≤ offs b' Q.1 := by
  rcases h with ⟨-, m, -⟩ | m
  · exact fun h => absurd h (not_le.2 m)
  · exact m.2

/-- **The robots move**: `Pace` is kept, if nobody else than `f` leaves `H`. -/
theorem Pace.move (S : Pace r α c b' H L f P Q p q) (hb : b' ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : ∀ j, ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ p' j = p j + a * (q j - p j))
    (nb : ∀ j, Fo r α c j → j ≠ f → ¬ (p' j < H ∧ q j < H)) : Pace r α c b' H L f (partWay P Q β) Q p' q := by
  have rest : ∀ {j}, p j = H ∧ q j = H → p' j = H ∧ q j = H := fun {j} hj => by
    obtain ⟨a, -, -, ha⟩ := h j
    rw [ha, hj.1, hj.2]; exact ⟨by ring, rfl⟩
  obtain ⟨a, a0, a1, ha⟩ := h f
  rcases S with ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, i, hi, h1, ⟨h2, h2'⟩, h3⟩ | ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, h1, h2, h3⟩
  · exact .inl ⟨⟨by rw [ha]; exact near_mix h0 h0' a0 a1, h0'⟩, fun j hj n => rest (h1 j hj n), leg_mix h2 hb b0 b1⟩
  · refine .inr (.inl ⟨⟨by rw [ha]; exact near_mix h0 h0' a0 a1, h0'⟩, i, hi, fun j hj n n' => rest (h1 j hj n n'), ⟨?_, h2'⟩, h3.mix hb b0 b1⟩)
    obtain ⟨a', a0', a1', ha'⟩ := h i
    have le : p' i ≤ H := by rw [ha', h2]; nlinarith
    refine le.antisymm (not_lt.1 fun lt => nb i hi.1.1 hi.2 ⟨lt, ?_⟩)
    refine lt_of_le_of_ne h2' fun h' => lt.ne ?_
    rw [ha', h2, h']; ring
  · obtain ⟨n1, n2⟩ := abs_le.1 h0
    have up : p' f ≤ H + 1 / 4 := by rw [ha]; exact Settle.mix_le a0 a1 (by linarith) h0'
    by_cases lo : H - 1 / 4 ≤ p' f
    · exact .inr (.inr (.inl ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, h0'⟩, fun j hj n => rest (h1 j hj n), h2.mix hb b0 b1⟩))
    have lo := not_le.1 lo
    have qp : q f ≤ p' f := by
      rw [ha] at lo ⊢
      have : q f ≤ p f := by
        by_contra hn
        nlinarith [mul_nonneg a0 (sub_nonneg.2 (not_le.1 hn).le)]
      exact Settle.le_mix a0 a1 this le_rfl
    exact .inr (.inr (.inr ⟨⟨lo, qp.trans_lt lo⟩, fun j hj n => rest (h1 j hj n), .inl qp, keep_side hb h2.side b0 b1⟩))
  · refine .inr (.inr (.inr ⟨⟨by rw [ha]; exact SevenLastBadInside.mix_lt a0 a1 h0 h0', h0'⟩, fun j hj n => rest (h1 j hj n), ?_, keep_side hb h3 b0 b1⟩))
    refine h2.imp (fun m => ?_) fun ⟨m1, m2⟩ => ⟨by rw [ha]; exact near_mix m1 m2 a0 a1, m2⟩
    rw [ha]; exact Settle.le_mix a0 a1 m le_rfl

/-- **The rays of a service do not reach below a signal point**: a place in the column of a signal for `i`, at its height or lower, is on the ray to the signal for `j` only if it is this signal point, and then `j = i`. -/
theorem ray_exact (D : Duo r α c e b b' l l') (hi : InHalf r α c b' i) (hj : InHalf r α c b' j) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hP : P = onWay b' H (signalFor w.1.col (plc r α c 0) b' H j) s) (h1 : P.1 = (sig w.1.n (palette w.1.col).card b' H (plc r α c 0 i).1 k).1)
    (h2 : P.2 ≤ (sig w.1.n (palette w.1.col).card b' H (plc r α c 0 i).1 k).2) : j = i ∧ s = 1 := by
  have on : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
  obtain ⟨a1, a2, -, a4⟩ := sig_facts (H := H) D.symm hj
  obtain ⟨c1, c2, -, c4⟩ := SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead' 0).1 (on hi.1) hi.2 (Inner.foll hi.1) k1 k2
  have e1 : offs b' P.1 = s * offs b' (signalFor w.1.col (plc r α c 0) b' H j).1 := by
    rw [hP]; show offs b' (b' + s * (_ - b')) = _
    rw [offs_mix D.b0', offs_base D.b0']; ring
  have e2 : H - P.2 = s * (H - (signalFor w.1.col (plc r α c 0) b' H j).2) := by
    rw [hP]; show H - (H + s * (_ - H)) = _
    ring
  have e3 : offs b' P.1 ^ 2 + (H - P.2) ^ 2 = s ^ 2 * (1 / 9) := by rw [e1, e2, ← a4]; ring
  rw [← h1] at c4
  have e4 : (H - (sig w.1.n (palette w.1.col).card b' H (plc r α c 0 i).1 k).2) ^ 2 ≤ (H - P.2) ^ 2 := by nlinarith
  have hs : s = 1 := by
    refine s1.antisymm ?_
    by_contra hn
    nlinarith [not_le.1 hn]
  refine ⟨?_, hs⟩
  have e5 : P = signalFor w.1.col (plc r α c 0) b' H j := by rw [hP, hs]; unfold onWay; ext <;> simp
  rw [e5] at h1
  exact same_col D (t := 0) hj.1 hi.1 (SevenMixed.sig_col (D.lead' 0).1 (on hj.1) hj.2 (Inner.foll hj.1) (on hi.1) hi.2 (Inner.foll hi.1) (rk_pos (mem_palette w.1.col j)) (rk_le _ _) k1 k2 h1)

/-- **A good view of `l'`** of a service, while `l` is on its base column at the height `H` and `g` is on `H`: the places are those of a service on `H`, and `l'` is on the ray to a signal, inwards only if its follower is on its row. -/
theorem good_way (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (tm : Team (plc r α c t) w.1.col e) (gH : (plc r α c t g).2 = H) (hl : r.Looks t l') (home : (plc r α c t l).1 = b) (lH : (plc r α c t l).2 = H)
    {a : Fin w.1.m} {Ξ : ℝ} (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Ξ) :
    Serve w.1.col (plc r α c t) (plc r α c t) H ∧ ((plc r α c t l').1 = b' → plc r α c t l' = (b', H)) ∧
      ∃ j, InHalf r α c b' j ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c t l' = onWay b' H (signalFor w.1.col (plc r α c 0) b' H j) s ∧
        tgt r α c (t + 1) l' = onWay b' H (signalFor w.1.col (plc r α c 0) b' H j) s' ∧ (s' < s → (plc r α c t j).2 = rowOf w.1.col H j) := by
  obtain rfl : H = Ξ := lH.symm.trans (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead t) home).1
  obtain ⟨Sv, Od⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
  refine ⟨Sv, fun h => Prod.ext h (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) h).1, ?_⟩
  have new := look_order tm (⟨.inl ⟨Sv, Od⟩, SevenSeenService.serve_notLow tm Sv⟩ : Service.InOrder w.1.col (plc r α c t) (plc r α c t) H) (D.look hl).2.2 rfl
  rcases new.1 with ⟨Sv', -⟩ | F
  swap
  · exfalso
    have x0 : gap w.1.col (plc r α c t) H g = 0 := by
      by_contra hn
      obtain ⟨β, q, hq, hc, -⟩ := F.back g (D.inner t K.mg.1).foll hn
      exact K.apart.2 g K.mg.1 (hc.2.1.trans (lead_col D K.apart hq))
    have := rowOf_le w.1.col H g
    unfold gap at x0
    linarith
  obtain ⟨j, hj, ho, s, s', s0, s1, s0', s1', ex, ey, -, down⟩ := Sv'.lead b' l' (D.lead' t)
  have hj' : Fo r α c j := D.inner 0 (inner_of tm hj)
  rw [SevenLastHomeOutStale.sig_eq D hj'] at ex ey
  rw [Function.update_self] at ey
  exact ⟨j, ⟨hj', by rw [← D.column t hj']; exact ho⟩, s, s', ⟨s0, s1, s0', s1'⟩, ex, ey, down⟩

/-- **A look of `l'`**: `Pace` is kept.  `good`: a good view is one of a service, with `l` at the height `H`; `nb`: nobody is `Beneath`. -/
theorem pace_lead (S : Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2) (hf : InHalf r α c b' f)
    (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (Pl : Plain r α c b l l' H t) (nb : ¬ Beneath r α c Z t f) (hl : r.Looks t l')
    (good : Snd w.1.col (plc r α c t) l' → (plc r α c t l).2 = H ∧ ∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Ξ) :
    Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c (t + 1) l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2 := by
  have D := O.duo
  have top := Pl.top
  have κ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have deep_ray : ∀ {j s}, InHalf r α c b' j → 0 ≤ s → s ≤ 1 → plc r α c t l' = onWay b' H (signalFor w.1.col (plc r α c 0) b' H j) s → ¬ SevenLastHomeOutSkewed.Deep b' H (plc r α c t l') (tgt r α c t l') := by
    intro j s hj s0 s1 h h'
    have h1 := (sig_facts (H := H) D.symm hj).2.2.1
    have h2 := (sig_facts (H := H) D.symm hj).2.1
    have h3 := h'.1.1
    rw [h] at h3
    have h3 : H + s * ((signalFor w.1.col (plc r α c 0) b' H j).2 - H) < H - 1 / 3 := h3
    nlinarith
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · -- a good view
    obtain ⟨lH, a, Ξ, hI⟩ := good hS
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z Pl.lead).trans (offs_base D.b0).symm)
    obtain ⟨Sv, end', j, hj, s, s', ⟨s0, s1, s0', s1'⟩, ex, ey, down⟩ := good_way D K tm (Pl.half g K.mg).1 hl home lH hI
    -- the follower of this signal is not on its row if it is near `H`
    have up : |(plc r α c t j).2 - H| ≤ 1 / 4 → s ≤ s' := fun h => not_lt.1 fun h' => by
      have h1 := down h'
      have h2 := (abs_le.1 h).1
      linarith [rowOf_le w.1.col H j]
    have held : ∀ {i}, InHalf r α c b' i → |(plc r α c t i).2 - H| ≤ 1 / 4 → Held r α c b' H i (plc r α c t l') (tgt r α c t l') → Held r α c b' H i (plc r α c t l') (tgt r α c (t + 1) l') := by
      intro i hi near h
      rcases h with ⟨-, m3, k, ⟨k1, k2⟩, m4, m5⟩ | h
      · obtain ⟨rfl, rfl⟩ := ray_exact D hi hj k1 k2 s0 s1 ex m4 m5
        obtain rfl : s' = 1 := s1'.antisymm (up near)
        rw [ey, ← ex]
        exact .inl ⟨⟨rfl, le_rfl⟩, m3, k, ⟨k1, k2⟩, m4, m5⟩
      · exact absurd h (deep_ray hj s0 s1 ex)
    rcases S with ⟨h0, h1, -⟩ | ⟨h0, i, hi, h1, h2, h3⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩
    · refine .inl ⟨h0, h1, .inr (.inr (.inl ⟨j, hj, s, s', ⟨s0, up ?_, s1'⟩, ex, ey⟩))⟩
      by_cases jf : j = f
      · rw [jf]; exact h0.1
      · have := (h1 j hj.1 jf).1
        simp only at this
        rw [this, sub_self, abs_zero]; norm_num
    · refine .inr (.inl ⟨h0, i, hi, h1, h2, held hi.1 ?_ h3⟩)
      have := h2.1
      simp only at this
      rw [this, sub_self, abs_zero]; norm_num
    · exact .inr (.inr (.inl ⟨h0, h1, held hf h0.1 h2⟩))
    · refine .inr (.inr (.inr ⟨h0, h1, h2, fun h => ?_⟩))
      exfalso
      have pl' := end' (offs_inj D.b0' ((le_antisymm z' h).trans (offs_base D.b0').symm))
      have h4 : (plc r α c t f).2 < H - 1 / 4 := h0.1
      rcases (Sv.foll f (D.inner t hf.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, q, hq, ho, hsg, -⟩
      · linarith
      · have h5 : (plc r α c t f).2 < rowOf w.1.col Z f := by rw [h]; unfold rowOf row; linarith [K.level.2]
        exact nb ⟨h5, h2.elim (fun k => lt_of_le_of_lt k h5) fun k => SevenLastHomeOutSkewed.near_low K hf.1 k.1 k.2 h5.le⟩
      · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hsg (no_signal_home tm D.even hq.1 (Prod.ext home lH) (D.inner t hf.1).foll ho)
        · exact absurd hsg (no_signal_home tm D.even hq.1 pl' (D.inner t hf.1).foll ho)
  · -- a bad view
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨Pl.calm, hS⟩
    have side : 0 ≤ offs b' (plc r α c t l').1 → 0 ≤ offs b' (tgt r α c (t + 1) l').1 := fun h => (le_min (by norm_num) h).trans m1
    have down : |(plc r α c t f).2 - H| ≤ 1 / 4 → offs b' (plc r α c t l').1 < 0 → (tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∨ SevenLastHomeOutSkewed.Deep b' H (plc r α c t l') (tgt r α c (t + 1) l') := fun near h => by
      obtain ⟨W, ⟨⟨g₀, hg₀, eW⟩, -⟩, h'⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith) Pl.calm (O.no_wait ht) hS
      obtain ⟨n1, n2⟩ : H - 1 / 4 ≤ W ∧ W ≤ H + 1 / 4 := by
        rw [← eW]
        by_cases gf : g₀ = f
        · obtain ⟨n1, n2⟩ := abs_le.1 near
          rw [gf]; exact ⟨by linarith, by linarith⟩
        · have : (plc r α c t g₀).2 = H := S.on (D.inner 0 hg₀) gf
          rw [this]; exact ⟨by linarith, by linarith⟩
      rcases h' with h' | ⟨-, -, h'⟩ | ⟨h', -, -⟩
      · exact .inr ⟨⟨by linarith, by linarith⟩, side⟩
      · linarith
      · exact .inl h'
    have held : ∀ {i}, |(plc r α c t f).2 - H| ≤ 1 / 4 → Held r α c b' H i (plc r α c t l') (tgt r α c t l') → Held r α c b' H i (plc r α c t l') (tgt r α c (t + 1) l') := by
      intro i near h
      rcases h with ⟨-, m3, m4⟩ | h
      · rcases down near m3 with h' | h'
        exacts [.inl ⟨⟨h', m2⟩, m3, m4⟩, .inr h']
      · exact .inr ⟨⟨h.1.1, m2.trans_lt h.1.1⟩, side⟩
    rcases S with ⟨h0, h1, -⟩ | ⟨h0, i, hi, h1, h2, h3⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, -⟩
    · refine .inl ⟨h0, h1, ?_⟩
      rcases le_or_gt 0 (offs b' (plc r α c t l').1) with h | h
      · exact .inl ⟨h, side h⟩
      · rcases down h0.1 h with h' | h'
        exacts [.inr (.inl ⟨h', m2⟩), .inr (.inr (.inr h'))]
    · exact .inr (.inl ⟨h0, i, hi, h1, h2, held h0.1 h3⟩)
    · exact .inr (.inr (.inl ⟨h0, h1, held h0.1 h2⟩))
    · exact .inr (.inr (.inr ⟨h0, h1, h2, side⟩))

/-- The row of the colour of the leaders is at least `1` from `H`. -/
theorem row_apart (K : Stand r α c b l l' g H Z) : leadRow w H g l ≤ H - 1 ∨ H + 1 ≤ leadRow w H g l := by
  unfold leadRow
  rcases rank_ne (K.apart.2 g K.mg.1) with h | h
  · left; linarith
  · right; linarith

/-- **A look of a follower**: `Pace` is kept. -/
theorem pace_foll (S : Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2) (hf : InHalf r α c b' f)
    (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (Pl : Plain r α c b l l' H t) (nb : ¬ Beneath r α c Z t f)
    (hi : Fo r α c i) (hl : r.Looks t i) (hq : ∀ j, j ≠ i → q' j = (tgt r α c t j).2) (hq' : q' i = (tgt r α c (t + 1) i).2) :
    Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) q' := by
  have D := O.duo
  have far := row_apart K
  have on := fun {j} (hj : Fo r α c j) (jf : j ≠ f) => (S.on hj jf : (plc r α c t j).2 = H)
  have nf : ∀ {y : ℝ}, |y - H| ≤ 1 / 4 → ¬ |y - leadRow w H g l| ≤ 1 / 4 := fun h h' => by
    obtain ⟨a1, a2⟩ := abs_le.1 h
    obtain ⟨a3, a4⟩ := abs_le.1 h'
    rcases far with h | h <;> linarith
  have z0 : |H - H| ≤ 1 / 4 := by rw [sub_self, abs_zero]; norm_num
  unfold Pace at S ⊢
  simp only at S ⊢
  rcases look O ht K (fun j hj => (Pl.half j hj).1) Pl.lead Pl.calm hi hl with h | ⟨-, n1, n2⟩ | ⟨Ξ, k, ⟨k1, k2⟩, mi, tm, hs, good, low⟩
  · -- it stays
    rw [h] at hq'
    have oth : ∀ {j}, Fo r α c j → j ≠ f → (tgt r α c t j).2 = H → q' j = H := fun {j} hj jf h' => by
      by_cases ji : j = i
      · rw [ji, hq', ← ji]; exact on hj jf
      · rw [hq j ji]; exact h'
    have ff : q' f = (plc r α c t f).2 ∨ q' f = (tgt r α c t f).2 := by
      by_cases fi : f = i
      · left; rw [fi]; exact hq'
      · right; exact hq f fi
    rcases S with ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, i', hi', h1, ⟨h2, h2'⟩, h3⟩ | ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, h1, h2, h3⟩
    · exact .inl ⟨⟨h0, by rcases ff with k | k <;> rw [k] <;> assumption⟩, fun j hj jf => ⟨(h1 j hj jf).1, oth hj jf (h1 j hj jf).2⟩, h2⟩
    · refine .inr (.inl ⟨⟨h0, by rcases ff with k | k <;> rw [k] <;> assumption⟩, i', hi', fun j hj jf ji => ⟨(h1 j hj jf ji).1, oth hj jf (h1 j hj jf ji).2⟩, ⟨h2, ?_⟩, h3⟩)
      by_cases ii : i' = i
      · rw [ii, hq', ← ii]; exact h2.le
      · rw [hq i' ii]; exact h2'
    · refine .inr (.inr (.inl ⟨⟨h0, ?_⟩, fun j hj jf => ⟨(h1 j hj jf).1, oth hj jf (h1 j hj jf).2⟩, h2⟩))
      rcases ff with k | k <;> rw [k]
      · linarith [(abs_le.1 h0).2]
      · exact h0'
    · refine .inr (.inr (.inr ⟨⟨h0, by rcases ff with k | k <;> rw [k] <;> assumption⟩, fun j hj jf => ⟨(h1 j hj jf).1, oth hj jf (h1 j hj jf).2⟩, ?_, h3⟩))
      rcases ff with k | k <;> rw [k]
      · exact .inl le_rfl
      · exact h2
  · -- it takes the colour of the leaders
    by_cases fi : i = f
    swap
    · exact absurd n1 (nf (by rw [on hi fi]; exact z0))
    subst fi
    have oth : ∀ {j}, j ≠ i → q' j = (tgt r α c t j).2 := fun {j} h => hq j h
    rcases S with ⟨⟨h0, -⟩, -⟩ | ⟨⟨h0, -⟩, -⟩ | ⟨⟨h0, -⟩, -⟩ | ⟨⟨h0, h0'⟩, h1, -, h3⟩
    · exact absurd n1 (nf h0)
    · exact absurd n1 (nf h0)
    · exact absurd n1 (nf h0)
    · refine .inr (.inr (.inr ⟨⟨h0, ?_⟩, fun j hj jf => ⟨(h1 j hj jf).1, by rw [oth jf]; exact (h1 j hj jf).2⟩, .inr ⟨n1, by rw [hq']; exact n2⟩, h3⟩))
      rw [hq']
      obtain ⟨a1, a2⟩ := abs_le.1 n1
      obtain ⟨a3, a4⟩ := abs_le.1 n2
      rcases far with h | h <;> linarith
  · -- it is called, and the level is `H`
    have hi' := D.inner 0 hi
    have onc : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
    have sg := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (onc hi) mi.2 hi'.foll k1 k2
    rw [← hs] at sg
    obtain ⟨G, hG, G1, G2⟩ := third_half D n8 tm i f
    obtain rfl : Ξ = H := by
      rcases good G hG G1 with h | h
      · exact h.symm.trans (on hG.1 G2)
      · have := on hG.1 G2
        linarith [rowOf_le w.1.col Ξ G, sg.2.2.1, Pl.top]
    have shallow : ¬ SevenLastHomeOutSkewed.Deep b' Ξ (plc r α c t l') (tgt r α c t l') := fun h' => by linarith [h'.1.1, sg.2.2.1]
    -- `l'` calls nobody else from the column of a signal for `i'`
    have one : ∀ {i'}, Fo r α c i' → Own b' (plc r α c 0 i').1 → Held r α c b' Ξ i' (plc r α c t l') (tgt r α c t l') → i = i' := by
      intro i' h1 h2 h
      rcases h with ⟨-, -, k', ⟨k3, k4⟩, h, -⟩ | h
      · rw [hs] at h
        exact same_col D (t := 0) hi h1 (SevenMixed.sig_col (D.lead' t).1 (onc hi) mi.2 hi'.foll (onc h1) h2 (Inner.foll h1) k1 k2 k3 k4 h)
      · exact absurd h shallow
    have low' : q' i ≤ (plc r α c t i).2 := by rw [hq']; exact low
    rcases S with ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, i', hi'', h1, ⟨h2, h2'⟩, h3⟩ | ⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, h1, h2, h3⟩
    · have hd : Held r α c b' Ξ i (plc r α c t l') (tgt r α c t l') := by
        refine .inl ⟨?_, sg.1, k, ⟨k1, k2⟩, by rw [hs], by rw [hs]⟩
        rcases h2 with ⟨h2, -⟩ | h2 | ⟨j, hj, s, s', ⟨s0, ss, s1⟩, ex, ey⟩ | h2
        · exact absurd h2 (not_le.2 sg.1)
        · exact h2
        · obtain ⟨-, rfl⟩ := ray_exact D mi hj k1 k2 s0 (ss.trans s1) ex (by rw [hs]) (by rw [hs])
          obtain rfl : s' = 1 := s1.antisymm ss
          rw [ey, ← ex]; exact ⟨rfl, le_rfl⟩
        · exact absurd h2 shallow
      by_cases fi : i = f
      · subst fi
        exact .inr (.inr (.inl ⟨⟨h0, low'.trans (by linarith [(abs_le.1 h0).2])⟩, fun j hj jf => ⟨(h1 j hj jf).1, by rw [hq j jf]; exact (h1 j hj jf).2⟩, hd⟩))
      · exact .inr (.inl ⟨⟨h0, by rw [hq f (Ne.symm fi)]; exact h0'⟩, i, ⟨mi, fi⟩, fun j hj jf ji => ⟨(h1 j hj jf).1, by rw [hq j ji]; exact (h1 j hj jf).2⟩, ⟨on hi fi, low'.trans (on hi fi).le⟩, hd⟩)
    · obtain rfl := one hi''.1.1 hi''.1.2 h3
      exact .inr (.inl ⟨⟨h0, by rw [hq f (Ne.symm hi''.2)]; exact h0'⟩, i, hi'', fun j hj jf ji => ⟨(h1 j hj jf ji).1, by rw [hq j ji]; exact (h1 j hj jf ji).2⟩, ⟨h2, low'.trans h2.le⟩, h3⟩)
    · obtain rfl := one hf.1 hf.2 h2
      exact .inr (.inr (.inl ⟨⟨h0, low'.trans (by linarith [(abs_le.1 h0).2])⟩, fun j hj jf => ⟨(h1 j hj jf).1, by rw [hq j jf]; exact (h1 j hj jf).2⟩, h2⟩))
    · by_cases fi : i = f
      · subst fi
        exact .inr (.inr (.inr ⟨⟨h0, low'.trans_lt h0⟩, fun j hj jf => ⟨(h1 j hj jf).1, by rw [hq j jf]; exact (h1 j hj jf).2⟩, .inl low', h3⟩))
      · exfalso
        rcases good f hf (Ne.symm fi) with h | h
        · linarith
        · have h4 : (plc r α c t f).2 < rowOf w.1.col Z f := by rw [h]; unfold rowOf row; linarith [K.level.2]
          exact nb ⟨h4, h2.elim (fun k => lt_of_le_of_lt k h4) fun k => SevenLastHomeOutSkewed.near_low K hf.1 k.1 k.2 h4.le⟩

/-- **One event keeps `Pace`.**  `nb`, `nb'`: nobody is `Beneath`, now and after the event. -/
theorem pace_next (S : Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2) (hf : InHalf r α c b' f)
    (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (Pl : Plain r α c b l l' H t) (nb : ¬ Beneath r α c Z t f)
    (nb' : ∀ j, Fo r α c j → j ≠ f → ¬ ((plc r α c (t + 1) j).2 < H ∧ (tgt r α c (t + 1) j).2 < H))
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → (plc r α c t l).2 = H ∧ ∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Ξ) :
    Pace r α c b' H (leadRow w H g l) f (plc r α c (t + 1) l') (tgt r α c (t + 1) l') (fun j => (plc r α c (t + 1) j).2) fun j => (tgt r α c (t + 1) j).2 := by
  have D := O.duo
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨-, e1, -⟩ := D.look hi
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    rw [e1]
    by_cases il' : i = l'
    · rw [il'] at hi keep
      exact (pace_lead S hf O ht K Pl nb hi (good hi)).congr hf.1 fun j hj => ⟨rfl, by rw [keep j (foll_ne D hj).2]⟩
    rw [keep l' (Ne.symm il')]
    by_cases il : i = l
    · rw [il] at keep
      exact Pace.congr S hf.1 fun j hj => ⟨rfl, by rw [keep j (foll_ne D hj).1]⟩
    · exact pace_foll S hf O ht n8 K Pl nb (foll_of D il il') hi (fun j hj => by rw [keep j hj]) rfl
  · push Not at hk
    have mv := fun k => (D.one t k).resolve_right fun h => hk k h.1
    have et : ∀ j, tgt r α c (t + 1) j = tgt r α c t j := fun j => (mv j).choose_spec.2.2.2
    obtain ⟨β, b0, b1, e1, e2⟩ := mv l'
    rw [e1, e2]
    refine Pace.congr (p := fun j => (plc r α c (t + 1) j).2) (q := fun j => (tgt r α c t j).2) (Pace.move S D.b0' b0 b1 (fun j => ?_) fun j hj jf => ?_) hf.1 fun j _ => ⟨rfl, by rw [et j]⟩
    · obtain ⟨a, a0, a1, h1, -⟩ := mv j
      exact ⟨a, a0, a1, by rw [h1]; rfl⟩
    · have := nb' j hj jf
      rwa [et j] at this

/-- **`Pace` from the false start at `s` to the `Lift` at `v`.**  `one`: all followers but `f` have the colour of `g`; `rows`: at `v` all followers are on their rows under `Z`. -/
theorem pace_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (one : ∀ j, Fo r α c j → j ≠ f → w.1.col j = w.1.col g)
    (S : Pace r α c b' H (leadRow w H g l) f (plc r α c s l') (tgt r α c s l') (fun j => (plc r α c s j).2) fun j => (tgt r α c s j).2) (sv : s ≤ v) (vT : v ≤ T)
    (half : ∀ j, InHalf r α c b j → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H)
    (base : ∀ t, s ≤ t → t ≤ v → 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l').2 ≤ H ∧ ¬ ∃ H, HomeX (plc r α c t) H)
    (good : ∀ t, s ≤ t → t < v → r.Looks t l' → Snd w.1.col (plc r α c t) l' → (plc r α c t l).2 = H ∧ ∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Ξ)
    (rows : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col Z j) :
    Pace r α c b' H (leadRow w H g l) f (plc r α c v l') (tgt r α c v l') (fun j => (plc r α c v j).2) fun j => (tgt r α c v j).2 := by
  have D := O.duo
  -- the half of `l` rests
  have plain : ∀ t, s ≤ t → t ≤ v → Plain r α c b l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => ⟨half, (base s le_rfl h).1, (base s le_rfl h).2.1, (base s le_rfl h).2.2⟩
    | succ t ht ih =>
      intro h
      have S := ih (by omega)
      obtain ⟨q1, q2, q3⟩ := base (t + 1) (by omega) h
      refine ⟨fun j hj => ?_, q1, q2, q3⟩
      obtain ⟨h1, h2⟩ := S.half j hj
      rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [h1, h2]; ring, h2⟩
      · rw [e1]
        refine ⟨h1, ?_⟩
        rcases look O (by omega) K (fun j hj => (S.half j hj).1) S.lead S.calm hj.1 hl with k | ⟨-, k, -⟩ | ⟨-, -, -, k, -⟩
        · exact k.trans h1
        · rw [h1] at k; exact absurd k (leadRow_far K.apart K.mg.1)
        · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.2) D.ne
  -- nobody is `Beneath`, as this would last up to `v`
  have hQ : ∀ t, s ≤ t → t ≤ v → ∀ j, Fo r α c j → ¬ Beneath r α c Z t j := by
    intro t ht tv j hj hB
    have : ∀ x, t ≤ x → x ≤ v → Beneath r α c Z x j := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact fun _ => hB
      | succ x hx ih => exact fun h => beneath_next O (by omega) K (plain x (by omega) (by omega)) hj (ih (by omega))
    exact (this v tv le_rfl).1.ne (rows j hj)
  have lev : ∀ j, Fo r α c j → j ≠ f → rowOf w.1.col Z j = H := fun j hj jf => by rw [← K.lev]; unfold rowOf; rw [one j hj jf]
  have run : ∀ t, s ≤ t → t ≤ v →
      Pace r α c b' H (leadRow w H g l) f (plc r α c t l') (tgt r α c t l') (fun j => (plc r α c t j).2) fun j => (tgt r α c t j).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro h
      refine pace_next (ih (by omega)) hf O (by omega) n8 K (plain t ht (by omega)) (hQ t ht (by omega) f hf.1) (fun j hj jf h' => hQ (t + 1) (by omega) h j hj ?_) (good t ht (by omega))
      unfold SevenLastHomeOutSkewed.Beneath
      rw [lev j hj jf]; exact h'
  exact run v sv le_rfl

/-! ## 2. A false start with all followers `Near` ends the start -/

/-- **A false start with all followers `Near` `H` is over in time**: any colours, any history; one follower of a colour of its own may have an old target up to `1/4` off `H`. -/
theorem near_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : FalseStart r α c b b' l l' H s) (near : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H s j)
    (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  by_cases rest : ∀ j, Fo r α c j → (tgt r α c s j).2 = H
  · exact start_ends O n8 hB hN hJ F rest hE
  push Not at rest
  obtain ⟨f, hf0, ne⟩ := rest
  have ntwo : ¬ Two r α c f := fun h => ne ((near f hf0).2 (.inl h)).2
  have hu : Hues r α c := by_contra fun h => ne ((near f hf0).2 (.inr h)).2
  have hue : ∀ {i j}, i ≠ f → j ≠ f → Fo r α c i → Fo r α c j → w.1.col i = w.1.col j := fun {i j} h1 h2 h3 h4 => by
    by_contra hc
    exact ntwo ⟨i, j, h1, h2, h3, h4, hc⟩
  -- the other followers rest
  have others : ∀ j, Fo r α c j → j ≠ f → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H := fun j hj jf => by
    refine (near j hj).2 (.inl ?_)
    obtain ⟨q, hq, qj, qf, -⟩ := third_one D n8 j f f
    refine ⟨f, q, jf.symm, qj, hf0, hq, fun h => ?_⟩
    obtain ⟨i, i', hi, hi', hc⟩ := hu
    have all : ∀ q', Fo r α c q' → w.1.col q' = w.1.col f := fun q' hq' => by
      by_cases qf' : q' = f
      · rw [qf']
      · exact (hue qf' qf hq' hq).trans h.symm
    exact hc ((all i hi).trans (all i' hi').symm)
  obtain ⟨⟨hl, hS⟩, pH, p1, p2, p3, p4⟩ := id F
  have al : tgt r α c s l' = (b', H) := (D.look hl).1.trans p2
  have S₀ : Falls r α c b b' l l' H s := by
    refine ⟨near, by rw [p1]; exact (offs_base D.b0).ge, by rw [p1, offs_base D.b0]; norm_num, ⟨by rw [p3]; exact (offs_base D.b0).ge, by rw [p3, offs_base D.b0]; norm_num; exact p4⟩, ?_, .inl hu⟩
    rw [p2, al]; exact ⟨(offs_base D.b0').ge, (offs_base D.b0').ge⟩
  obtain ⟨-, -, t4⟩ := SevenLastHomeOutFalse.served_of S₀ D n8 (by rw [p1, p3]) hl hS
  have hE := epochs_fewer hE (Nat.le_add_left _ _)
  unfold SevenLastHomeOutDropped.fallEpochs SevenLastHomeOutSkewed.dropAllEpochs at hE
  obtain ⟨T₄, E, E₅⟩ := epochs_add _ hE
  obtain ⟨T₂, E, E₃⟩ := epochs_add _ E
  obtain ⟨T₃, E₃, E₄⟩ := epochs_add _ E₃
  have E₂ : r.EpochsBetween (servedEpochs J N) s T₂ := epochs_fewer E (by unfold falseEpochs; exact Nat.le_add_left _ _)
  have q2 := epochs_le E₃
  have q3 := epochs_le E₄
  have q4 := epochs_le E₅
  have tm := SevenLastMono.team_in D (t := s) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  obtain ⟨g₀, -, hg, og, tg⟩ := half_two D n8 hu tm l
  -- the first `Halfway` at `x`
  obtain ⟨x₀, x1, x2, x3⟩ := t4.ends (O.mono (by omega)) n8 hu hB hN hJ hg og tg E₂
  have ex : ∃ x, s ≤ x ∧ Halfway r α c b b' l l' H x := ⟨x₀, x1, x3⟩
  have xT : Nat.find ex ≤ T₂ := (Nat.find_min' ex ⟨x1, x3⟩).trans x2
  obtain ⟨y1, X⟩ := Nat.find_spec ex
  have mx : ∀ t, s ≤ t → t < Nat.find ex → ¬ Halfway r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = x at xT y1 X mx
  have sv : ∀ t, s ≤ t → t ≤ x → Served r α c b b' l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => t4
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) n8 hu (mx t ht (by omega)) hg og tg).1
  -- the first `Lift` at `v`
  have E₃ := epochs_earlier xT E₃
  obtain ⟨v₀, v1, v2, v3⟩ := halfway_or_lift X (O.mono (by omega)) n8 hu hB hN hJ E₃
  have ev : ∃ v, x ≤ v ∧ Lift r α c b b' l l' H v := ⟨v₀, v1, v3⟩
  have vT : Nat.find ev ≤ T₃ := (Nat.find_min' ev ⟨v1, v3⟩).trans v2
  obtain ⟨w1, L⟩ := Nat.find_spec ev
  have mv : ∀ t, x ≤ t → t < Nat.find ev → ¬ Lift r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ev h2 ⟨h1, h3⟩
  generalize Nat.find ev = v at vT w1 L mv
  have tx := SevenLastMono.team_in D (t := x) (by rw [X.home, offs_base D.b0]) (by rw [X.home', offs_base D.b0'])
  obtain ⟨g, g', Cr⟩ := crew_of D n8 tx (X.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases Cr.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', Cr.mg', h1, h2⟩
  have kp : ∀ t, x ≤ t → t ≤ v → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of X.serv D hu X.home X.home' Cr, past_of X.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) Cr (mv t ht (by omega))).1, h2.next h1 O (by omega) Cr L.apart mh gh hc⟩
  obtain ⟨Kv, Pv⟩ := kp v w1 le_rfl
  obtain ⟨g₁, Z, K, A⟩ := aloft_of L Kv Pv D n8 hu Cr
  -- at the `Lift` all followers are on their rows under `Z`
  have rows : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col Z j := by
    obtain ⟨β, p, a, Z', -, -, -, hr⟩ := L.view
    have h1 := hr g₁ K.mg.1
    have h2 := (A.rest g₁ K.mg).1
    have h3 := K.lev
    intro j hj
    have h4 := hr j hj
    unfold gap rowOf row at h1 h4
    unfold rowOf row at h3 ⊢
    linarith
  -- `f` is the follower of another colour, and it is in the half of `l'`
  obtain ⟨G, hG, Gf, -⟩ := third_half D.symm n8 tx f f
  have one : ∀ j, Fo r α c j → j ≠ f → w.1.col j = w.1.col g₁ := fun j hj jf => (hue jf Gf hj hG.1).trans (K.half G hG)
  have cf : w.1.col f ≠ w.1.col g₁ := by
    obtain ⟨m, hm, cm⟩ := K.low
    by_cases mf : m = f
    · rwa [mf] at cm
    · exact absurd (one m hm mf) cm
  have hf : InHalf r α c b' f := (half_or D hf0).resolve_left fun h => cf (K.half f h)
  have fb : ∀ j, InHalf r α c b j → j ≠ f := fun j hj h => cf (by rw [← h]; exact K.half j hj)
  have Pc := pace_run O n8 K hf one (s := s) (v := v) (.inl ⟨(near f hf0).1, others, .inl (by rw [p2, al]; exact ⟨(offs_base D.b0').ge, (offs_base D.b0').ge⟩)⟩) (y1.trans w1) (by omega)
    (fun j hj => others j hj.1 (fb j hj))
    (fun t h1 h2 => by
      rcases le_total t x with h | h
      · have S := sv t h1 h
        exact ⟨S.place.1, S.other.1, S.no_home D hg (S.rest D hg og tg).1⟩
      · have S := (kp t h h2).1
        exact ⟨S.place.1, S.other.1, S.no_home D Cr⟩)
    (fun t h1 h2 hl hS => by
      obtain ⟨z, z'⟩ := in_of_snd D hS
      have tt := SevenLastMono.team_in D z z'
      obtain ⟨a, ha, -, Ξ, hI⟩ := id hS
      rcases lt_or_ge t x with h | h
      · have S := sv t h1 h.le
        refine ⟨(S.good D n8 hu (mx t h1 h) (D.lead' t) hl hS).1, a, Ξ, hI.resolve_right fun hF => ?_⟩
        exact S.no_final D n8 hu (mx t h1 h) z z' (D.lead' t) hl ha hF
      · have S := (kp t h h2.le).1
        have nf : ∀ {a Ξ}, a ∈ palette w.1.col → ¬ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Ξ := fun ha hF =>
          mv t h h2 (S.lift D Cr L.apart z tt (D.lead' t) hl ha hF)
        refine ⟨?_, a, Ξ, hI.resolve_right fun hF => nf ha hF⟩
        rcases S.good O (by omega) Cr (mv t h h2) (D.lead' t) hl hS with ⟨k, -⟩ | ⟨⟨a, ha, Z', hF⟩, -⟩
        · exact k
        · exact absurd hF (nf ha)) rows
  -- at the `Lift` only `f` is off `H`
  have low : (plc r α c v f).2 ≤ H - 1 := by rw [rows f hf0]; exact K.below hf0 cf
  have far : ¬ |(plc r α c v f).2 - H| ≤ 1 / 4 := fun h => by linarith [(abs_le.1 h).1]
  have hv : offs b' (plc r α c v l').1 = 0 := by rw [L.home', offs_base D.b0']
  rcases Pc with ⟨⟨k, -⟩, -⟩ | ⟨⟨k, -⟩, -⟩ | ⟨⟨k, -⟩, -⟩ | ⟨-, h1, h2, h3⟩
  · exact far k
  · exact far k
  · exact far k
  obtain ⟨y, y1', y2', R⟩ := SevenLastHomeOutSkewed.aloft_or_dropped (g := g₁) (f := f) A ⟨⟨hv.ge, h3 hv.ge⟩, h1, h2⟩ (O.mono q4) n8 K hf cf (fun k => absurd k (by rw [hv]; exact lt_irrefl _)) hB hN hJ (epochs_earlier vT E₄)
  exact SevenLastHomeOutDropped.dropped_ends R O hB hN hJ (epochs_earlier y2' E₅)

/-- The epochs of `falls_over`. -/
def nearEpochs (J N S : ℕ) : ℕ := (1 + (J + (N + 2 + 1) + 1)) + startEpochs J N S

/-- **A leader that goes down on its column beside followers that are all `Near`: over in time.**  Nothing is asked of the old target of the follower of a colour of its own, so `Falls` alone ends the start; there is no false start left. -/
theorem falls_over (S : Falls r α c b b' l l' H s) (hx : (plc r α c s l).1 = (tgt r α c s l).1) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nearEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  unfold nearEpochs at hE
  obtain ⟨T₁, E, E'⟩ := epochs_add _ hE
  obtain ⟨τ, t1, t2, F, -, -, Fr⟩ := SevenLastHomeOutSkewed.falls_first S (O.mono (epochs_le E')) n8 hB hN hJ hx E
  exact near_ends O n8 hB hN hJ F (Fr τ t1 le_rfl).foll (epochs_earlier t2 E')

/-- **A false start at which some follower is not `Near`**, a condition on one state: its old target is more than `1/4` off `H`; or it is off `H`, and the other followers have two colours, or all followers have one colour. -/
def FarStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  FalseStart r α c b b' l l' H t ∧ ∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ H ∧ (1 / 4 < |(tgt r α c t f).2 - H| ∨ Two r α c f ∨ ¬ Hues r α c)

/-- **A false start is over in time, or it is a `FarStart`**, any history. -/
theorem far_of_false (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : FalseStart r α c b b' l l' H s) (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    FarStart r α c b b' l l' H s := by
  refine ⟨F, ?_⟩
  by_contra no
  push Not at no
  refine near_ends O n8 hB hN hJ F (fun j hj => ?_) hE
  have pj : (plc r α c s j).2 = H := F.2.1 j (O.duo.inner s hj)
  by_cases h : (tgt r α c s j).2 = H
  · exact ⟨by rw [pj, h, sub_self, abs_zero]; norm_num, fun _ => ⟨pj, h⟩⟩
  · obtain ⟨h1, h2, h3⟩ := no j hj h
    exact ⟨⟨by rw [pj, sub_self, abs_zero]; norm_num, h1⟩, fun k => (k.elim (absurd · h2) fun k => k h3).elim⟩

end chain

/-! ## 3. `Arrived` and `Inside` without a false start -/

section arrived

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo Hues Falls rests_one)
open SevenLastHomeOutBack (Homeward gone_ends goneEpochs dropEpochs loneEpochs kinds_home edge_of_line)
open SevenLastHomeOutCalled (AllAt Arrived)
open SevenLastHomeOutArrived (Band band_of band_ends snd_level breaks_at Rising Inside one_ends oneEpochs)
open SevenLastHomeOutSomeFalse (startEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s T N J : ℕ} {H B : ℝ}

/-- The epochs of `hue_over`. -/
def hueEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 1 + (nearEpochs J N S + loneEpochs n κ ρ B J N S)

/-- **`SevenLastHomeOutArrived.hue_ends` without the false start**: two colours or more, all followers rest on `H`, `l'` rests at its end, `l` is on its base column and its target is not inside: over in time, or `Rising`. -/
theorem hue_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (home' : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (home : (plc r α c s l).1 = b)
    (o : 0 ≤ offs b (tgt r α c s l).1) (ne : 0 < offs b (tgt r α c s l).1 → (plc r α c s l).2 ≠ H)
    (hE : r.EpochsBetween (hueEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Rising r α c b b' l l' H τ := by
  have D := O.duo
  have hb' : (plc r α c s l').1 = b' := by rw [home'.1]
  unfold hueEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  by_contra no2
  push Not at no2
  obtain ⟨g, hg, tg⟩ := rests_one D n8 (r := r)
  have EN : ∀ {τ}, τ ≤ u → r.EpochsBetween (nearEpochs J N (SevenStartEnds.size δ w.1)) τ T := fun h => epochs_fewer (epochs_earlier h hE) (Nat.le_add_right _ _)
  have EG : ∀ {τ}, τ ≤ u → r.EpochsBetween (goneEpochs J N) τ T := fun h => epochs_fewer (EN h) (by unfold nearEpochs startEpochs dropEpochs; omega)
  have EL : ∀ {τ}, τ ≤ u → r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T := fun h =>
    epochs_fewer (epochs_earlier h hE) (Nat.le_add_left _ _)
  have line' := SevenMixed.Line.base b' H
  -- what holds until `l'` looks
  let I : ℕ → Prop := fun τ => Band r α c H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ (0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1) ∧
    (offs b (plc r α c τ l).1 = 0 → 0 < offs b (tgt r α c τ l).1 → (plc r α c τ l).2 ≠ H)
  have hw' : ∀ {τ}, I τ → Homeward r α c b' l' H τ := fun h => by unfold Homeward; rw [h.2.1.1, h.2.1.2]; exact ⟨line', le_rfl⟩
  -- no homecoming
  have calm : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → ¬ ∃ H, HomeX (plc r α c τ) H := by
    rintro τ h1 h2 h ⟨H', hH⟩
    have gH := (h.1.near g hg).2 tg
    obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans gH.1
    have P := hH.2.1 b l (D.lead τ)
    have P' := hH.2.1 b' l' (D.lead' τ)
    rcases kinds_home O.symm (by omega) hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · exact band_ends h.1 O n8 hu hB hN hJ home hb' (fun i hi => hH.1 i (D.inner τ hi)) P P' k (hw' h) (EL h2)
    · exact gone_ends O.symm hB.symm hN hJ (edge_of_line P k1) k2 hg gH (EG h2)
    · obtain ⟨β, p, hp, hne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (by rw [k])
      · exact hne (by rw [h.2.1.1])
  -- both leaders at rest at their ends
  have both : ∀ {τ}, τ ≤ u → I τ → (∀ f, Fo r α c f → (plc r α c τ f).2 = H) → plc r α c τ l = (b, H) → tgt r α c τ l = (b, H) → False := fun {τ} h2 h pf k1 k2 =>
    band_ends h.1 O n8 hu hB hN hJ home hb' pf (by rw [k1]; exact SevenMixed.Line.base b H) (by rw [h.2.1.1]; exact line')
      (by unfold Homeward; rw [k1, k2]; exact ⟨SevenMixed.Line.base b H, le_rfl⟩) (hw' h) (EL h2)
  -- no good look of a leader
  have blind' : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun {τ} h1 h2 h hl hS => by
    obtain ⟨pf, k1, k2⟩ := snd_level h.1 D n8 hu h.2.2.1.1 (by rw [h.2.1.1]; exact (offs_base D.b0').ge) (by rw [h.2.1.1]) (D.lead' τ) hS
    rcases h.2.2.1.2.eq_or_lt with z | z
    · have zb : (tgt r α c τ l).1 = b := offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm)
      rcases lt_trichotomy (tgt r α c τ l).2 H with y | y | y
      · exact near_ends O n8 hB hN hJ ⟨⟨hl, hS⟩, fun f hf => pf f (D.inner 0 hf), k1, k2, zb, y⟩ h.1.near (epochs_fewer (EN h2) (by unfold nearEpochs; omega))
      · exact both h2 h pf k1 (Prod.ext zb y)
      · refine no2 τ h1 (by omega) ⟨⟨hl, hS⟩, hu, fun f hf => ⟨pf f hf, ?_⟩, ⟨k1, k2⟩, zb, y⟩
        by_cases hz : (tgt r α c τ f).2 = H
        · exact .inl hz
        · exact .inr (h.1.lone D n8 hu hf hz)
    · exact h.2.2.2 (by rw [k1]; exact offs_base D.b0) z (by rw [k1])
  have blind : ∀ {τ}, s ≤ τ → τ ≤ u → I τ → r.Looks τ l → ¬ Snd w.1.col (plc r α c τ) l := fun {τ} h1 h2 h hl hS => by
    obtain ⟨pf, k1, -⟩ := snd_level h.1 D n8 hu h.2.2.1.1 (by rw [h.2.1.1]; exact (offs_base D.b0').ge) (by rw [h.2.1.1]) (D.lead τ) hS
    exact both h2 h pf k1 ((D.look hl).1.trans k1)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have lows : ∀ {τ W}, I τ → (∃ g, Inner w.1.n (plc r α c τ g).1 ∧ (plc r α c τ g).2 = W) → H - 1 / 4 ≤ W := by
    rintro τ W h ⟨q, hq, rfl⟩
    linarith [(abs_le.1 (h.1.near q (D.inner 0 hq)).1.1).1]
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → I τ → ¬ r.Looks τ l' := fun {τ} h1 h2 h hl => by
    obtain ⟨W, hW, hWg, o₁, h₁, β, b0, b1, hA, q1, q2, q3⟩ := breaks_at O (by omega) hl (calm h1 h2.le h) (blind' h1 h2.le h hl)
    have W1 := lows h hW
    have W2 : W ≤ H := (hWg g (D.inner τ hg)).trans_eq ((h.1.near g hg).2 tg).1
    obtain ⟨-, e1, -⟩ := D.look hl
    have p0 : offs b' (plc r α c τ l').1 = 0 := by rw [h.2.1.1]; exact offs_base D.b0'
    have p1 : (plc r α c τ l').2 = H := by rw [h.2.1.1]
    rw [p0, p1] at hA
    rw [p0] at q1
    rw [p1] at q2
    have down : offs b' (tgt r α c (τ + 1) l').1 = 0 ∧ (tgt r α c (τ + 1) l').2 < H := by
      rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨⟨-, k1⟩, -⟩ | ⟨-, k3, k4, k5⟩
      · norm_num at k1
      · norm_num at k1
      · linarith
      · linarith
      · have z0 : offs b' (tgt r α c (τ + 1) l').1 = 0 := by rw [q1, k4]; ring
        refine ⟨z0, ?_⟩
        have βp : 0 < β := by
          rcases b0.eq_or_lt with h0 | h0
          · exfalso
            rcases q3 with q3 | q3
            · rw [← h0] at q3; norm_num at q3
            · have eq : tgt r α c (τ + 1) l' = plc r α c τ l' := Prod.ext (offs_inj D.b0' (z0.trans p0.symm)) (by rw [q2, ← h0, p1]; ring)
              rw [eq] at q3
              have : Service.sqDist (plc r α c τ l') (plc r α c τ l') = 0 := by unfold Service.sqDist; ring
              rw [this] at q3
              exact absurd (pow_pos D.step_pos 2) (not_lt.2 q3)
          · exact h0
        rw [q2, k5]
        nlinarith
    have o' : 0 ≤ offs b (plc r α c (τ + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (τ + 1) l).1 := by
      rcases D.one τ l with ⟨β, c0, c1, e2, e3⟩ | ⟨hl', -, -, -⟩
      · rw [e2, e3]
        refine ⟨?_, h.2.2.1.2⟩
        show 0 ≤ offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]
        nlinarith [mul_nonneg c0 h.2.2.1.2, mul_nonneg (sub_nonneg.2 c1) h.2.2.1.1]
      · rw [e1]
        exact ⟨h.2.2.1.1, (le_min (by norm_num) h.2.2.1.1).trans (D.symm.bad_mono hl' ⟨calm h1 h2.le h, blind h1 h2.le h hl'⟩).1⟩
    have Fa : Falls r α c b' b l' l H (τ + 1) := by
      refine ⟨(h.1.next O (by omega) n8 hu h.2.2.1.1 p0.ge).near, by rw [e1]; exact p0.ge, by rw [e1, p0, p1]; norm_num, ⟨down.1.ge, ?_⟩, o', .inl hu⟩
      rw [down.1]; norm_num; exact down.2
    exact falls_over Fa (by rw [e1]; exact offs_inj D.b0' (p0.trans down.1.symm)) O.symm n8 hB.symm hN hJ (EN (by omega))
  have run : ∀ τ, s ≤ τ → τ ≤ u → I τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨band_of F, home', ⟨by rw [home]; exact (offs_base D.b0).ge, o⟩, fun _ => ne⟩
    | succ τ hτ ih =>
      intro a
      have h := ih (by omega)
      have p0 : offs b' (plc r α c τ l').1 = 0 := by rw [h.2.1.1]; exact offs_base D.b0'
      refine ⟨h.1.next O (by omega) n8 hu h.2.2.1.1 p0.ge, ?_, ?_⟩
      · rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, h.2.1.1, h.2.1.2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (quiet hτ (by omega) h)
      · obtain ⟨-, -, ⟨o1, o2⟩, o3⟩ := id h
        rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · have m : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by
            rw [e1]; exact offs_mix D.b0 _ _ _
          have a1 := mul_nonneg b0 o2
          have a2 := mul_nonneg (sub_nonneg.2 b1) o1
          rw [e2]
          refine ⟨⟨by rw [m]; linarith, o2⟩, fun k1 k2 => ?_⟩
          rw [m] at k1
          have β0 : β = 0 := (mul_eq_zero.1 (by linarith : β * offs b (tgt r α c τ l).1 = 0)).resolve_right k2.ne'
          rw [β0] at k1
          rw [e1, β0, SevenRowGroups.part_zero]
          exact o3 (by linarith) k2
        · have hH := calm hτ (by omega) h
          have hS := blind hτ (by omega) h hl
          rw [e1]
          refine ⟨⟨o1, (le_min (by norm_num) o1).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1⟩, fun k1 k2 => ?_⟩
          obtain ⟨W, hW, hWg, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O.symm (by omega) hl hH hS
          have W1 := lows h hW
          have W2 : W ≤ H := (hWg g (D.inner τ hg)).trans_eq ((h.1.near g hg).2 tg).1
          rw [k1] at hA q1
          rcases hA with ⟨⟨k3, -⟩, -⟩ | ⟨k3, -⟩ | ⟨k3, -⟩ | ⟨⟨-, k3⟩, -⟩ | ⟨-, k3, k4, k5⟩
          · norm_num at k3
          · norm_num at k3
          · intro k; linarith
          · intro k; linarith
          · rw [q1, k4] at k2; simp at k2
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  exact quiet v1 (by omega) (run v v1 (by omega)) vl

/-- The epochs of `arrived_over`. -/
def arrivedEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := oneEpochs J N + hueEpochs n κ ρ B J N S

/-- **From `Arrived`: over in time, or `Rising`, or `l` is strictly inside.**  `SevenLastHomeOutArrived.arrived_ends` leaves a false start too. -/
theorem arrived_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Arrived r α c b b' l l' H s)
    (hE : r.EpochsBetween (arrivedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ τ, s ≤ τ ∧ τ ≤ T ∧ Rising r α c b b' l l' H τ) ∨ Inside r α c b b' l l' H s := by
  have D := O.duo
  unfold arrivedEpochs at hE
  by_cases hi : offs b (plc r α c s l).1 < 0 ∨ offs b (tgt r α c s l).1 < 0
  · exact .inr ⟨h.foll, h.home, h.not_out, hi⟩
  left
  have hw := h.why.resolve_left hi
  push Not at hi
  by_cases hu : Hues r α c
  · refine hue_over O n8 hu hB hN hJ h.foll h.home hw.1 hi.2 (fun k => ?_) (epochs_fewer hE (Nat.le_add_left _ _))
    rcases hw.2 with ⟨k1, -⟩ | ⟨-, k1, -⟩
    · exact k1.ne'
    · rw [k1, offs_base D.b0] at k; exact absurd k (lt_irrefl _)
  · have z : offs b' b' = 0 := offs_base D.b0'
    exact (one_ends ⟨h.foll, hi, by rw [h.home.1, h.home.2]; exact ⟨z.ge, z.ge⟩⟩ O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim

end arrived

section inside

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo Hues Falls)
open SevenLastHomeOutBack (gone_ends goneEpochs dropEpochs)
open SevenLastHomeOutCalled (AllAt)
open SevenLastHomeOutArrived (Inside Rising)
open SevenLastHomeOutInside (half_ex Sunk Crossing keepEpochs blindEpochs all_next service_view falls_low inside_one goes_down sees_inside)
open SevenLastHomeOutSomeFalse (startEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s T N J : ℕ} {H B : ℝ}

/-- The epochs of `sunk_over`. -/
def sunkEpochs (J N S : ℕ) : ℕ := 1 + (blindEpochs J N + nearEpochs J N S)

/-- **`l'` is `Sunk` and `l` is not outside**, all followers at rest on `H`, two colours or more: over in time, or `Crossing`. -/
theorem sunk_over (F : AllAt r α c H s) (S : Sunk r α c b' l' H s) (o : offs b (plc r α c s l).1 ≤ 0) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Crossing r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no2
  push Not at no2
  unfold sunkEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have a1 := epochs_le hE₁
  have a2 := epochs_le hE₂
  -- `l` is not outside, place and target not both out
  have out : ∀ τ, s ≤ τ → τ ≤ T₁ → AllAt r α c H τ → Sunk r α c b' l' H τ → 0 ≤ offs b (plc r α c τ l).1 → 0 ≤ offs b (tgt r α c τ l).1 → False := by
    intro τ h1 h2 F S o1 o2
    obtain ⟨⟨u1, u2⟩, u3⟩ := S.under D
    have Fa : Falls r α c b' b l' l H τ := ⟨fun j hj => ⟨(F j hj).by, fun _ => F j hj⟩, u1, u2, u3, ⟨o1, o2⟩, .inl hu⟩
    have E' := epochs_earlier h2 hE₂
    rcases S with ⟨h3, h4, -⟩ | ⟨h3, -⟩
    · exact falls_over Fa (by rw [h3, h4]) O.symm n8 hB.symm hN hJ E'
    · exact falls_low Fa h3 O.symm n8 hB.symm hN hJ (epochs_fewer E' (by unfold nearEpochs startEpochs dropEpochs; omega))
  have low : ∀ {τ}, Sunk r α c b' l' H τ → offs b' (plc r α c τ l').1 = 0 → (plc r α c τ l').2 ≤ H := fun S h => by
    have := (S.under D).1.2; rw [h] at this; norm_num at this; exact this
  have blind : ∀ τ, s ≤ τ → τ ≤ T → AllAt r α c H τ → Sunk r α c b' l' H τ → r.Looks τ l → ¬ Snd w.1.col (plc r α c τ) l := fun τ h1 h2 F S hl hS => by
    obtain ⟨k1, k2, k3⟩ := service_view F D hu (S.under D).1.1 (low S) (D.lead τ) hS
    exact no2 τ h1 h2 ⟨hu, F, by rw [k2]; exact ⟨rfl, le_rfl⟩, k1, .inl ⟨k2, k3, l, .inl rfl, hl, hS⟩⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → AllAt r α c H τ ∧ Sunk r α c b' l' H τ ∧ offs b (plc r α c τ l).1 ≤ 0 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, S, o⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨F, S, o⟩ := ih (by omega)
      have F' : AllAt r α c H (τ + 1) := by
        refine all_next F D fun i hi hl => ?_
        rcases (S.under D).1.1.eq_or_lt with z | z
        · by_contra ne
          exact no2 τ hτ (by omega) ⟨hu, F, ⟨offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm), low S z.symm⟩, o, .inr (.inl ⟨i, D.inner τ hi, hl, ne⟩)⟩
        · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hi) (D.look hl).2.2 (D.lead' τ) z
      have S' := S.next F D n8 hu o
      refine ⟨F', S', ?_⟩
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
      · by_contra k
        have k := (not_le.1 k).le
        refine out (τ + 1) (by omega) h F' S' k ?_
        rw [e2]
        have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
        by_contra k2
        have k2 := not_le.1 k2
        rcases b0.eq_or_lt with rfl | b0
        · rw [q1] at k
          have o0 : offs b (plc r α c τ l).1 = 0 := by linarith
          have : offs b (plc r α c (τ + 1) l).1 = 0 := by rw [q1, o0]; ring
          linarith [not_le.1 ‹_›]
        · nlinarith [mul_neg_of_pos_of_neg b0 k2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) o]
      · rw [e1]; exact o
  obtain ⟨v, v1, v2, vl, v3, v4⟩ := SevenLooseCut.next_look D E l
  have hin : ∀ τ, v ≤ τ → τ ≤ T₁ → offs b (plc r α c τ l).1 < 0 := by
    have key : ∀ τ, v ≤ τ → τ ≤ T₁ → 0 ≤ offs b (plc r α c τ l).1 → 0 ≤ offs b (tgt r α c τ l).1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [v3, v4]; exact id
      | succ τ hτ ih =>
        intro h2 h3
        obtain ⟨F, S, o⟩ := run τ (by omega) (by omega)
        rcases D.one τ l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
        · rw [e2]
          by_contra h4
          have h4 := not_le.1 h4
          have h5 : offs b (plc r α c τ l).1 < 0 := not_le.1 fun h => absurd (ih (by omega) h) (not_le.2 h4)
          have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + γ * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by
            rw [e1]; exact offs_mix D.b0 _ _ _
          have := SevenLastBadInside.mix_lt c0 c1 h5 h4
          linarith
        · rw [e1] at h3
          exact (le_min (by norm_num) h3).trans (D.symm.bad_mono hlk ⟨S.calm F D n8 o, blind τ (by omega) (by omega) F S hlk⟩).1
    intro τ h1 h2
    obtain ⟨F, S, -⟩ := run τ (by omega) h2
    exact not_le.1 fun h => out τ (by omega) h2 F S h (key τ h1 h2 h)
  obtain ⟨x, x1, x2, x3, x4⟩ := sees_inside (O.mono (t := T₁) a2).symm hB.symm hN hJ vl hin (epochs_earlier (by omega) hE₁)
  obtain ⟨F, S, -⟩ := run x (by omega) x2.le
  exact blind x (by omega) (by omega) F S x3 x4

/-- The epochs of `inside_over`. -/
def insideEpochs (J N S : ℕ) : ℕ := keepEpochs J N + (1 + sunkEpochs J N S)

/-- **`Inside` with any colours: over in time, or `Rising`, or `Crossing`.**  `SevenLastHomeOutInside.inside_ends` leaves a false start too. -/
theorem inside_over (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (insideEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Crossing r α c b b' l l' H τ) := by
  have D := O.duo
  unfold insideEpochs at hE
  by_cases hu : Hues r α c
  swap
  · exact (inside_one h O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim
  by_contra no
  push Not at no
  have no2 := no
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 (epochs_fewer hE (Nat.le_add_left _ _))
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have ES : ∀ {τ}, τ ≤ u → r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T := fun h => epochs_earlier h hE
  have EG : ∀ {τ}, τ ≤ u → r.EpochsBetween (goneEpochs J N) τ T := fun h => epochs_fewer (ES h) (by unfold sunkEpochs nearEpochs startEpochs dropEpochs; omega)
  obtain ⟨g, -, hg, -⟩ := half_ex D n8 l
  -- what holds until `l'` looks
  let I : ℕ → Prop := fun τ => AllAt r α c H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ (offs b (plc r α c τ l).1 ≤ 0 ∨ 0 < offs b (plc r α c τ l).1 ∧ 0 < offs b (tgt r α c τ l).1)
  have z' : ∀ {τ}, I τ → offs b' (plc r α c τ l').1 = 0 := fun h => by rw [h.2.1.1]; exact offs_base D.b0'
  have calm : ∀ {τ}, τ ≤ u → I τ → ¬ ∃ H, HomeX (plc r α c τ) H := by
    rintro τ h2 ⟨F, ⟨k1, k2⟩, o⟩ ⟨H', hH⟩
    obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans (F g hg).1
    have P := hH.2.1 b l (D.lead τ)
    have off : offs b (plc r α c τ l).1 ≠ 0 := fun z => by
      obtain ⟨β, p, hp, ne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne (offs_inj D.b0 (z.trans (offs_base D.b0).symm))
      · exact ne (by rw [k1])
    rcases o with o | ⟨o1, o2⟩
    · exact off (le_antisymm o P.1.1)
    rcases SevenLastHomeOutBack.kinds_home O.symm (by omega) hH with k | ⟨-, k⟩ | ⟨k, -⟩
    · refine O.opn τ (by omega) (SevenLastHomeOutLess.homing D hH (fun j hj => (F j (D.inner 0 hj)).2) k ?_)
      rw [k1, k2]; exact ⟨SevenMixed.Line.base b' H', le_rfl⟩
    · exact gone_ends O.symm hB.symm hN hJ (SevenLastHomeOutBack.edge_of_line P o1) k hg (F g hg) (EG h2)
    · exact off (by rw [k]; exact offs_base D.b0)
  have view : ∀ {τ p}, s ≤ τ → τ ≤ u → I τ → (p = l ∨ p = l') → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p := fun {τ p} h1 h2 h hp hl hS => by
    have hp' : ∃ β, Leads (plc r α c τ) β p := by
      rcases hp with rfl | rfl
      exacts [⟨b, D.lead τ⟩, ⟨b', D.lead' τ⟩]
    obtain ⟨β, hp'⟩ := hp'
    obtain ⟨k1, k2, k3⟩ := service_view h.1 D hu (z' h).ge (fun _ => by rw [h.2.1.1]) hp' hS
    exact (no2 τ h1 (by omega)).2 ⟨hu, h.1, by rw [k2]; exact ⟨rfl, le_rfl⟩, k1, .inl ⟨k2, k3, p, hp, hl, hS⟩⟩
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → I τ → AllAt r α c H (τ + 1) → ¬ r.Looks τ l' := fun {τ} h1 h2 h F' hl => by
    obtain ⟨d1, d2⟩ := goes_down h.1 O (by omega) h.2.1.1 hl (calm h2.le h) (view h1 h2.le h (.inr rfl) hl)
    have e1 := (D.look hl).2.1
    have S' : Sunk r α c b' l' H (τ + 1) := .inl ⟨by rw [e1]; exact h.2.1.1, d1, d2⟩
    rcases h.2.2 with o | ⟨o1, o2⟩
    · obtain ⟨x, x1, x2, x3⟩ := sunk_over F' S' (by rw [e1]; exact o) O n8 hu hB hN hJ (ES (by omega))
      exact (no2 x (by omega) x2).2 x3
    · obtain ⟨⟨u1, u2⟩, u3⟩ := S'.under D
      have ot : 0 ≤ offs b (tgt r α c (τ + 1) l).1 := by
        rcases D.one τ l with ⟨β, -, -, -, e3⟩ | ⟨hl', -, -, -⟩
        · rw [e3]; exact o2.le
        · exact (le_min (by norm_num) o1.le).trans (D.symm.bad_mono hl' ⟨calm h2.le h, view h1 h2.le h (.inl rfl) hl'⟩).1
      have Fa : Falls r α c b' b l' l H (τ + 1) := ⟨fun j hj => ⟨(F' j hj).by, fun _ => F' j hj⟩, u1, u2, u3, ⟨by rw [e1]; exact o1.le, ot⟩, .inl hu⟩
      exact falls_over Fa (by rw [e1, h.2.1.1, d1]) O.symm n8 hB.symm hN hJ (epochs_fewer (ES (by omega)) (by unfold sunkEpochs; omega))
  have run : ∀ τ, s ≤ τ → τ ≤ u → I τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h.foll, h.home, .inl h.not_out⟩
    | succ τ hτ ih =>
      intro a
      have h := ih (by omega)
      have F' : AllAt r α c H (τ + 1) := by
        refine all_next h.1 D fun i hi hl => ?_
        rcases h.2.2 with o | ⟨o1, -⟩
        · by_contra ne
          exact (no2 τ hτ (by omega)).2 ⟨hu, h.1, by rw [h.2.1.1]; exact ⟨rfl, le_rfl⟩, o, .inr (.inl ⟨i, D.inner τ hi, hl, ne⟩)⟩
        · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hi) (D.look hl).2.2 (D.lead τ) o1
      have R' : plc r α c (τ + 1) l' = (b', H) ∧ tgt r α c (τ + 1) l' = (b', H) := by
        rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, h.2.1.1, h.2.1.2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (quiet hτ (by omega) h F')
      refine ⟨F', R', ?_⟩
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
        rcases h.2.2 with o | ⟨o1, o2⟩
        · by_cases k : offs b (plc r α c (τ + 1) l).1 ≤ 0
          · exact .inl k
          · have k := not_le.1 k
            refine .inr ⟨k, ?_⟩
            rw [e2]
            by_contra k2
            have k2 := not_lt.1 k2
            nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 k2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) o]
        · refine .inr ⟨?_, by rw [e2]; exact o2⟩
          have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 o1) (neg_lt_zero.2 o2)
          rw [q1]; linarith
      · rw [e1]
        refine h.2.2.imp id fun ⟨o1, o2⟩ => ⟨o1, ?_⟩
        exact (lt_min (by norm_num) o1).trans_le (D.symm.bad_mono hl ⟨calm (by omega) h, view hτ (by omega) h (.inl rfl) hl⟩).1
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  have hv := run v v1 (by omega)
  exact quiet v1 (by omega) hv (run (v + 1) (by omega) (by omega)).1 vl

end inside

/-! ## 4. Any homecoming without a false start -/

section foll

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Past goneEpochs dropEpochs)
open SevenLastHomeOutCalled (AllAt Arrived)
open SevenLastHomeOutFoll (Out rests_after out_way out_of_home comes Back Meets AtEnd way_on trio_ends HalfHolds)
open SevenLastHomeOutSomeFalse (startEpochs comeEpochs still_over arrives_over)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {s t u₁ u₂ τ T T₁ N J : ℕ} {H B : ℝ}

/-- **`Ended` without the false start**: `Arrived` at some height and time, for one of the two leaders. -/
def Homed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ H τ, s ≤ τ ∧ τ ≤ T ∧ (Arrived r α c b b' l l' H τ ∨ Arrived r α c b' b l' l H τ)

theorem Homed.symm (h : Homed r α c b b' l l' s T) : Homed r α c b' b l' l s T := by
  obtain ⟨H, τ, h1, h2, h3⟩ := h
  exact ⟨H, τ, h1, h2, h3.symm⟩

theorem Homed.mono (h : Homed r α c b b' l l' t T₁) (h0 : s ≤ t) (h' : T₁ ≤ T) : Homed r α c b b' l l' s T := by
  obtain ⟨H, τ, h1, h2, h3⟩ := h
  exact ⟨H, τ, h0.trans h1, h2.trans h', h3⟩

theorem homed_of (h : ∃ τ, t ≤ τ ∧ τ ≤ T ∧ (Arrived r α c b b' l l' H τ ∨ Arrived r α c b' b l' l H τ)) (h0 : s ≤ t) : Homed r α c b b' l l' s T := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact ⟨H, τ, h0.trans h1, h2, h3⟩

/-- The epochs of `away_over`. -/
def awayEpochs (J N S : ℕ) : ℕ := (J + (N + 2 + 1) + 1) + comeEpochs J N S

/-- **All followers rest, at any heights, and `l'` is outside with its target**: over in time, or `Homed`. -/
theorem away_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = (plc r α c s f).2) (p : 0 < offs b' (plc r α c s l').1)
    (z : 0 < offs b' (tgt r α c s l').1) (hE : r.EpochsBetween (awayEpochs J N (SevenStartEnds.size δ w.1)) s T) : Homed r α c b b' l l' s T := by
  have D := O.duo
  unfold awayEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1T := epochs_le hE₂
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → (∀ x, s ≤ x → x < τ → ¬ ∃ H, HomeX (plc r α c x) H) → 0 < offs b' (plc r α c τ l').1 ∧ 0 < offs b' (tgt r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨p, z⟩
    | succ τ hτ ih =>
      intro h hx
      obtain ⟨i1, i2⟩ := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, i2⟩
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 i1) (neg_lt_zero.2 i2)
        linarith
      · rw [e1]
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hx τ hτ (by omega), Out.blind (.inr i1) D l'⟩).1⟩
  by_cases hh : ∃ σ, s ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hh := ⟨_, rfl⟩
    obtain ⟨s1, s2, H, hH⟩ : s ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H := hσ ▸ Nat.find_spec hh
    have before : ∀ x, s ≤ x → x < σ → ¬ ∃ H, HomeX (plc r α c x) H := fun x a1 a2 h => Nat.find_min hh (hσ ▸ a2) ⟨a1, by omega, h⟩
    have still : ∀ f, Fo r α c f → (tgt r α c σ f).2 = H := fun f hf => by
      have h := (SevenLastHomeOutFoll.onWay O hf σ s1 (by omega) fun x a1 a2 => .inr (run x a1 (by omega) fun y b1 b2 => before y b1 (by omega)).1).rest (rest f hf)
      exact h.2.trans (h.1.symm.trans (hH.1 f (D.inner σ hf)))
    exact homed_of (still_over O n8 hB hN hJ hH still (epochs_earlier s2 hE₂)) s1
  · push Not at hh
    have all := fun τ (a1 : s ≤ τ) (a2 : τ ≤ T₁) => run τ a1 a2 fun x a3 a4 ⟨H, h⟩ => hh x a3 (by omega) H h
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    exact (SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c s g).2) (v := s) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg
      (fun τ a1 a2 ⟨H, h⟩ => hh τ a1 a2 H h) (fun τ a1 a2 _ => Out.blind (.inr (all τ a1 a2).1) D l')
      (fun τ a1 a2 => (SevenLastHomeOutFoll.onWay O hg τ a1 (by omega) fun x a3 a4 => .inr (all x a3 (by omega)).1).rest (rest g hg)) hE₁).elim

/-- **A leader is outside all through two epochs**: over in time, or `Homed`. -/
theorem two_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (E₁ : r.Epoch s u₁) (E₂ : r.Epoch u₁ u₂) (hx : ∀ x, s ≤ x → x < u₂ → Out r α c b b' l l' x)
    (hE : r.EpochsBetween (awayEpochs J N (SevenStartEnds.size δ w.1)) u₂ T) : Homed r α c b b' l l' s T := by
  have D := O.duo
  have uT := epochs_le hE
  have s1 := E₁.1
  have s2 := E₂.1
  have rest : ∀ τ, u₁ ≤ τ → τ ≤ u₂ → ∀ f, Fo r α c f → (tgt r α c τ f).2 = (plc r α c τ f).2 := fun τ a1 a2 f hf => by
    have h := (SevenLastHomeOutFoll.onWay O hf (s := u₁) τ a1 (by omega) fun x a3 a4 => hx x (by omega) (by omega)).rest (rests_after O E₁ (by omega) (fun x a3 a4 => hx x a3 (by omega)) hf)
    exact h.2.trans h.1.symm
  by_cases hh : ∃ σ, u₁ ≤ σ ∧ σ < u₂ ∧ ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨σ, a1, a2, H, hH⟩ := hh
    exact homed_of (still_over O n8 hB hN hJ hH (fun f hf => (rest σ a1 a2.le f hf).trans (hH.1 f (D.inner σ hf)))
      (epochs_earlier a2.le (epochs_fewer hE (by unfold awayEpochs; omega)))) (by omega)
  push Not at hh
  have ok : ∀ x, u₁ ≤ x → x < u₂ → Out r α c b b' l l' x ∧ ¬ ∃ H, HomeX (plc r α c x) H := fun x a1 a2 => ⟨hx x (by omega) a2, fun ⟨H, h⟩ => hh x a1 a2 H h⟩
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E₂ l
  obtain ⟨v', v1', v2', vl', -, -⟩ := SevenLooseCut.next_look D E₂ l'
  -- just after the later one of the two looks
  obtain ⟨m, m1, m2, m3, m4⟩ : ∃ m, v + 1 ≤ m ∧ v' + 1 ≤ m ∧ m ≤ u₂ ∧ Out r α c b b' l l' m := by
    rcases le_total v v' with h | h
    · exact ⟨v' + 1, by omega, le_rfl, by omega, by unfold Out; rw [(D.look vl').2.1]; exact hx v' (by omega) v2'⟩
    · exact ⟨v + 1, le_rfl, by omega, by omega, by unfold Out; rw [(D.look vl).2.1]; exact hx v (by omega) v2⟩
  have hE' := epochs_earlier m3 hE
  rcases m4 with h | h
  · exact (away_over O.symm n8 hB.symm hN hJ (rest m (by omega) m3) h
      (out_way D.symm vl (fun x a1 a2 => ⟨(ok x (by omega) a2).1.symm, (ok x (by omega) a2).2⟩) m m1 m3 h) hE').symm.mono (by omega) le_rfl
  · exact (away_over O n8 hB hN hJ (rest m (by omega) m3) h (out_way D vl' (fun x a1 a2 => ok x (by omega) a2) m m2 m3 h) hE').mono (by omega) le_rfl

/-- The epochs of `homed_or_back`. -/
def backEpochs (J N S : ℕ) : ℕ := 2 + awayEpochs J N S

/-- **Any homecoming, any old targets of the followers and of the leaders**: over in time, or `Homed`, or `Back` at some `τ`. -/
theorem homed_or_back (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (hE : r.EpochsBetween (backEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    Homed r α c b b' l l' s T ∨ ∃ τ, Back r α c b b' l l' s τ ∧ r.EpochsBetween (awayEpochs J N (SevenStartEnds.size δ w.1)) τ T := by
  have D := O.duo
  unfold backEpochs at hE
  obtain ⟨u, hE₂, hE⟩ := epochs_add 2 hE
  have uT := epochs_le hE
  by_cases hx : ∃ τ, s ≤ τ ∧ τ ≤ u ∧ ¬ Out r α c b b' l l' τ
  swap
  · push Not at hx
    obtain ⟨u₁, E₁, u₂, E₂, hu⟩ := hE₂
    have hu : u₂ ≤ u := hu
    exact .inl (two_over O n8 hB hN hJ E₁ E₂ (fun x a1 a2 => hx x a1 (by omega)) (epochs_earlier hu hE))
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2, s3⟩ : s ≤ τ ∧ τ ≤ u ∧ ¬ Out r α c b b' l l' τ := hτ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < τ → Out r α c b b' l l' x := fun x a1 a2 => by
    by_contra h
    exact Nat.find_min hx (hτ ▸ a2) ⟨a1, by omega, h⟩
  have hE' := epochs_earlier s2 hE
  by_cases h2 : r.EpochsBetween 2 s τ
  · obtain ⟨u₁, E₁, u₂, E₂, hu⟩ := h2
    have hu : u₂ ≤ τ := hu
    exact .inl (two_over O n8 hB hN hJ E₁ E₂ (fun x a1 a2 => before x a1 (by omega)) (epochs_earlier hu hE'))
  have sτ : s ≠ τ := by rintro rfl; exact s3 (out_of_home D hH)
  obtain ⟨m, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
  have n1 : offs b (plc r α c (m + 1) l).1 ≤ 0 := not_lt.1 fun h => s3 (.inl h)
  have n2 : offs b' (plc r α c (m + 1) l').1 ≤ 0 := not_lt.1 fun h => s3 (.inr h)
  refine .inr ⟨m + 1, ⟨⟨by omega, h2⟩, before, ⟨n1, n2⟩, fun f hf => SevenLastHomeOutFoll.onWay O hf (m + 1) s1 (by omega) before, ?_⟩, hE'⟩
  rcases before m (by omega) (by omega) with h | h
  · obtain ⟨H', k1, k2⟩ := comes O.symm hH (by omega) (by omega) (fun x a1 a2 => (before x a1 a2).symm) h n1
    exact ⟨H', .inr k1, k2⟩
  · obtain ⟨H', k1, k2⟩ := comes O hH (by omega) (by omega) before h n2
    exact ⟨H', .inl k1, k2⟩

/-- **`Back` beside a follower that rests on `H`**: over in time, or `Homed`, or `Meets`. -/
theorem homed_or_meets (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (S : Back r α c b b' l l' s τ) (hg : Fo r α c g) (gH : (tgt r α c s g).2 = H)
    (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) τ T) : Homed r α c b b' l l' s T ∨ Meets r α c b b' l l' H s τ := by
  have D := O.duo
  have τT := epochs_le hE
  have sτ := S.soon.1.le
  have pl : ∀ f, Fo r α c f → (plc r α c s f).2 = H := fun f hf => hH.1 f (D.inner s hf)
  have W := way_on O.symm hH hg gH τ sτ τT fun x a1 a2 => (S.before x a1 a2).symm
  have W' := way_on O hH hg gH τ sτ τT S.before
  have hE' : r.EpochsBetween (1 + goneEpochs J N) τ T := epochs_fewer hE (by unfold startEpochs dropEpochs; omega)
  obtain ⟨H', h1, h2⟩ := S.home
  obtain rfl : H = H' := (pl g hg).symm.trans (h2 g hg (gH.trans (pl g hg).symm))
  by_cases F : AllAt r α c H τ
  · left
    rcases h1 with h1 | h1
    · exact ⟨H, τ, sτ, τT, .inl (arrives_over O n8 hB hN hJ F h1 S.not_out.1 W hE)⟩
    · exact ⟨H, τ, sτ, τT, .inr (arrives_over O.symm n8 hB.symm hN hJ F h1 S.not_out.2 W' hE)⟩
  right
  unfold AllAt at F
  push Not at F
  obtain ⟨f, hf, F⟩ := F
  refine ⟨S, ⟨f, hf, fun h => F ?_, F⟩, ?_⟩
  · have := (S.foll f hf).rest (h.trans (pl f hf).symm)
    rwa [pl f hf] at this
  · exact h1.imp (fun h => ⟨h, W, fun p z ⟨g, k, q, C, h⟩ => trio_ends O.symm hB.symm hN hJ C h p z hE'⟩)
      fun h => ⟨h, W', fun p z ⟨g, k, q, C, h⟩ => trio_ends O hB hN hJ C h p z hE'⟩

end foll

section join

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo FalseStart)
open SevenLastHomeOutBack (Past goneEpochs dropEpochs kinds_home)
open SevenLastHomeOutCalled (AllAt Arrived OldFoll)
open SevenLastHomeOutFoll (Back Meets HalfHolds trio_ends)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutMeets (MeetsLeft)
open SevenLastHomeOutSomeFalse (startEpochs comeEpochs rest_over StaleStart OutCome HomeCome)
open SevenLastHomeOutFollJoin (RisesTo InsideTo ArrivedTo RestTo EndedTo FollTo CalledTo OutJoin HomeJoin)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t T T₁ N J τ : ℕ} {H B X : ℝ}

/-- **What is left of `OldFoll` at `s`** after `backEpochs`: `SevenLastHomeOutFoll.FollLeft` with `Homed` in place of `Ended`. -/
structure FollHomed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Homed r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ Meets r α c b b' l l' H s τ) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **`OldFoll`, all three cases: over in time, or `FollHomed`.** -/
theorem oldFoll_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OldFoll r α c b b' l l' H s) (hE : r.EpochsBetween (backEpochs J N (SevenStartEnds.size δ w.1)) s T) : FollHomed r α c b b' l l' H s T := by
  have D := O.duo
  have hH := h.1.home
  have big : startEpochs J N (SevenStartEnds.size δ w.1) ≤ awayEpochs J N (SevenStartEnds.size δ w.1) := by unfold awayEpochs comeEpochs; omega
  have hE₁ : r.EpochsBetween (1 + goneEpochs J N) s T := epochs_fewer hE (by unfold backEpochs awayEpochs comeEpochs startEpochs dropEpochs; omega)
  refine ⟨h, fun z hh => ?_, ?_⟩
  · obtain ⟨g, k, q, C, hh⟩ := hh
    exact trio_ends O.symm hB.symm hN hJ C hh (.of_line (hH.2.1 b l (D.lead s))) z hE₁
  rcases homed_or_back O n8 hB hN hJ hH hE with h | ⟨τ, S, hE'⟩
  · exact .inl h
  have τT := epochs_le hE'
  by_cases hg : ∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H
  · obtain ⟨g, hg, gH⟩ := hg
    exact (homed_or_meets O n8 hB hN hJ hH S hg gH (epochs_fewer hE' big)).imp id fun h => ⟨τ, τT, .inl ⟨⟨g, hg, gH⟩, h⟩⟩
  · push Not at hg
    exact .inr ⟨τ, τT, .inr ⟨hg, S⟩⟩

/-! ## 5. The joint residual without a false start -/

/-- **`Inside` at `τ`, and after it** `RisesTo` or `Crossing`, up to `T`. -/
def InsideNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Inside r α c b b' l l' H τ ∧ ∃ x, τ ≤ x ∧ x ≤ T ∧ (RisesTo r α c b b' l l' H x T ∨ SevenLastHomeOutInside.Crossing r α c b b' l l' H x)

/-- **`Arrived` at `τ`, and after it** `RisesTo` at some time, or `InsideNext` at `τ`, up to `T`. -/
def ArrivedNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Arrived r α c b b' l l' H τ ∧ ((∃ x, τ ≤ x ∧ x ≤ T ∧ RisesTo r α c b b' l l' H x T) ∨ InsideNext r α c b b' l l' H τ T)

/-- **What is left after a homecoming on `H` at `s` with all followers at rest**, `l'` outside: `ArrivedNext` for `l'`. -/
def RestNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop := ∃ τ, s ≤ τ ∧ τ ≤ T ∧ ArrivedNext r α c b b' l l' H τ T

/-- **`Homed`, and what follows it**: `ArrivedNext` at some height for one of the two leaders. -/
def EndedNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ H τ, s ≤ τ ∧ τ ≤ T ∧ (ArrivedNext r α c b b' l l' H τ T ∨ ArrivedNext r α c b' b l' l H τ T)

/-- The epochs of `insideNext_of`. -/
def tailEpochs (J N S : ℕ) : ℕ := insideEpochs J N S + SevenLastHomeOutRising.risingEpochs J N

/-- The epochs of `arrivedNext_of`. -/
def settleEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := arrivedEpochs n κ ρ B J N S + tailEpochs J N S

/-- `Inside`: over in time, or `InsideNext`. -/
theorem insideNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Inside r α c b b' l l' H s)
    (hE : r.EpochsBetween (tailEpochs J N (SevenStartEnds.size δ w.1)) s T) : InsideNext r α c b b' l l' H s T := by
  unfold tailEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  refine ⟨h, ?_⟩
  rcases inside_over h (O.mono (t := T₁) h1) n8 hB hN hJ hE₁ with ⟨x, x1, x2, x3 | x3⟩
  · exact ⟨x, x1, x2.trans h1, .inl (SevenLastHomeOutFollJoin.risesTo_of O n8 hB hN hJ x3 (epochs_earlier x2 hE₂))⟩
  · exact ⟨x, x1, x2.trans h1, .inr x3⟩

/-- **`Arrived`: over in time, or `ArrivedNext`.** -/
theorem arrivedNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Arrived r α c b b' l l' H s)
    (hE : r.EpochsBetween (settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ArrivedNext r α c b b' l l' H s T := by
  unfold settleEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  refine ⟨h, ?_⟩
  rcases arrived_over (O.mono (t := T₁) h1) n8 hB hN hJ h hE₁ with ⟨x, x1, x2, x3⟩ | h2
  · exact .inl ⟨x, x1, x2.trans h1, SevenLastHomeOutFollJoin.risesTo_of O n8 hB hN hJ x3 (epochs_fewer (epochs_earlier x2 hE₂) (by unfold tailEpochs; exact Nat.le_add_left _ _))⟩
  · exact .inr (insideNext_of O n8 hB hN hJ h2 (epochs_earlier (epochs_le hE₁) hE₂))

/-- **`Homed` up to `T₁`, and `settleEpochs` more**: over in time, or `EndedNext`. -/
theorem endedNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Homed r α c b b' l l' s T₁)
    (hE : r.EpochsBetween (settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : EndedNext r α c b b' l l' s T := by
  have h0 := epochs_le hE
  obtain ⟨H, x, x1, x2, x3 | x3⟩ := h
  · exact ⟨H, x, x1, x2.trans h0, .inl (arrivedNext_of O n8 hB hN hJ x3 (epochs_earlier x2 hE))⟩
  · exact ⟨H, x, x1, x2.trans h0, .inr (arrivedNext_of O.symm n8 hB.symm hN hJ x3 (epochs_earlier x2 hE))⟩

/-- **Any homecoming on `H` with all followers at rest and `l'` outside**, any old target of `l`: over in time, or `RestNext`. -/
theorem restNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H) (out : 0 < offs b' (plc r α c s l').1)
    (hE : r.EpochsBetween (comeEpochs J N (SevenStartEnds.size δ w.1) + settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    RestNext r α c b b' l l' H s T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  obtain ⟨x, x1, x2, x3⟩ := rest_over (O.mono (t := T₁) h1) n8 hB hN hJ hH rest out hE₁
  exact ⟨x, x1, x2.trans h1, arrivedNext_of O n8 hB hN hJ x3 (epochs_earlier x2 hE₂)⟩

/-- **What is left of `OldFoll` at `s`**, up to `T`: `SevenLastHomeOutFollJoin.FollTo` with `EndedNext` in place of `EndedTo`. -/
structure FollNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : EndedNext r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsLeft r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **The joint residual of `Called` at `s`**, up to `T`, without a false start: an old target of a follower and `FollNext`; or all followers rest on `H`, and `RestNext`. -/
structure CalledNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  called : SevenLastHomeOutBack.Called r α c b b' l l' H s
  why : FollNext r α c b b' l l' H s T ∨ (AllAt r α c H s ∧ RestNext r α c b b' l l' H s T)

/-- **The common epochs of all cases of `Called`.** -/
def nextEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := backEpochs J N S + (SevenLastHomeOutMeets.meetEpochs n κ ρ B J N S + settleEpochs n κ ρ B J N S)

/-- **From `Called`: over in time, or `CalledNext`**, any old targets; even `n ≥ 8`, any colours. -/
theorem calledNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.Called r α c b b' l l' H s)
    (hE : r.EpochsBetween (nextEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : CalledNext r α c b b' l l' H s T := by
  unfold nextEpochs at hE
  refine ⟨h, ?_⟩
  rcases h.why with k | ⟨k, -⟩
  · obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
    have h1 := epochs_le hE₂
    have F := oldFoll_over (O.mono (t := T₁) h1) n8 hB hN hJ ⟨h, k⟩ hE₁
    refine .inl ⟨F.old, F.aim, ?_⟩
    rcases F.why with E | ⟨τ, τ1, x⟩
    · exact .inl (endedNext_of O n8 hB hN hJ E (epochs_fewer hE₂ (Nat.le_add_left _ _)))
    · exact .inr ⟨τ, τ1.trans h1, x.imp (fun x => ⟨x.1, SevenLastHomeOutMeets.meets_left O n8 hB hN hJ h.home x.2 (epochs_earlier τ1 (epochs_fewer hE₂ (Nat.le_add_right _ _)))⟩) id⟩
  · refine .inr ⟨fun j hj => ⟨h.home.1 j (O.duo.inner s hj), k j hj⟩, restNext_of O n8 hB hN hJ h.home k h.out (epochs_fewer hE ?_)⟩
    have big : comeEpochs J N (SevenStartEnds.size δ w.1) ≤ backEpochs J N (SevenStartEnds.size δ w.1) := by
      unfold backEpochs awayEpochs; omega
    exact Nat.add_le_add big (Nat.le_add_left _ _)

/-- **`Called` for either leader**: over in time, or `CalledNext` for one of the two leaders. -/
theorem over_or_calledNext (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : SevenLastHomeOutBack.Called r α c b b' l l' H s ∨ SevenLastHomeOutBack.Called r α c b' b l' l H s)
    (hE : r.EpochsBetween (nextEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ v ≤ T, Over r α c v) ∨ CalledNext r α c b b' l l' H s T ∨ CalledNext r α c b' b l' l H s T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact .inr (h.imp (fun h => calledNext_of O n8 hB hN hJ h hE) fun h => calledNext_of O.symm n8 hB.symm hN hJ h hE)

/-- **What is left of `OutCalled`**: `SevenLastHomeOutFollJoin.OutJoin` with `CalledNext` in place of `CalledTo`, and without its case `Falsely`. -/
structure OutNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    (∃ H, CalledNext r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → ∃ v i, t ≤ v ∧ v < σ ∧ SevenLastHomeOutNone.Misread r α c i v)) ∧
      (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ

/-- `OutCalled` up to `T₁`, and `nextEpochs` more: over in time, or `OutNext`. -/
theorem outNext_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (nextEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    OutNext r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, calm, h6⟩ | h5
  · exact ⟨⟨H, calledNext_of O n8 hB hN hJ h5 (epochs_earlier h3 hE),
      fun none => SevenLastHomeOutNone.misread_of_none O n8 hB hN K st first hE' home home' R h.old.old.old (by omega) (h3.trans hT) h5.home calm none⟩, calm, h6⟩
  · exact (SevenLastHomeOutDropped.falsely_ends O n8 hB hN hJ h5 (epochs_fewer (epochs_earlier h3 hE) (by
      unfold nextEpochs backEpochs awayEpochs comeEpochs startEpochs; omega))).elim

/-- The epochs of `over_or_homeNext` and `over_or_outNext`. -/
def homeNextEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + nextEpochs n κ ρ B J N S) + SevenLooseReturn.outEpochs N

/-- **`OutLeft` at the first last step: over in time or `OutNext`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outNext (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (homeNextEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutNext r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeNextEpochs at hE
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ (epochs_fewer hE (Nat.le_add_right _ _))
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outNext_of O n8 hB hN hJ K st first home home' R h hE₂ hE')

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutNext`, or `InLess` as it is. -/
def HomeNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutNext r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeNext` for one of the leaders. -/
theorem over_or_homeNext (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeNextEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeNext r α c b b' l l' t T ∨ HomeNext r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeNextEpochs at hE
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ (epochs_fewer hE (Nat.le_add_right _ _))
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outNext_of O n8 hB hN hJ K st first home home' R h hE₂ hE') id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outNext_of O.symm n8 hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first home' home R h hE₂ hE') id⟩)

/-! ## 6. The new residual is part of both old ones -/

theorem InsideNext.insideTo (h : InsideNext r α c b b' l l' H τ T) : InsideTo r α c b b' l l' H τ T := ⟨h.1, .inr h.2⟩

theorem ArrivedNext.arrivedTo (h : ArrivedNext r α c b b' l l' H τ T) : ArrivedTo r α c b b' l l' H τ T := ⟨h.1, .inr (h.2.imp id InsideNext.insideTo)⟩

theorem RestNext.restTo (h : RestNext r α c b b' l l' H s T) : RestTo r α c b b' l l' H s T := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact .inr ⟨τ, h1, h2, h3.arrivedTo⟩

theorem EndedNext.endedTo (h : EndedNext r α c b b' l l' s T) : EndedTo r α c b b' l l' s T := by
  obtain ⟨H, τ, h1, h2, h3⟩ := h
  exact ⟨H, .inr ⟨τ, h1, h2, h3.imp ArrivedNext.arrivedTo ArrivedNext.arrivedTo⟩⟩

theorem FollNext.follTo (h : FollNext r α c b b' l l' H s T) : FollTo r α c b b' l l' H s T := ⟨h.old, h.aim, h.why.imp EndedNext.endedTo id⟩

/-- `CalledNext` is part of `CalledTo`, the residual of #7967. -/
theorem CalledNext.calledTo (h : CalledNext r α c b b' l l' H s T) : CalledTo r α c b b' l l' H s T := ⟨h.called, h.why.imp FollNext.follTo (And.imp id RestNext.restTo)⟩

/-- `CalledNext` is part of `OldFoll` or `LeadHome`, the residual of `SevenLastHomeOutSomeFalse.called_over`. -/
theorem CalledNext.come (h : CalledNext r α c b b' l l' H s T) : OldFoll r α c b b' l l' H s ∨ SevenLastHomeOutSomeFalse.LeadHome r α c b b' l l' H s T :=
  h.why.imp (fun k => k.old) fun ⟨k, τ, h1, h2, h3⟩ => ⟨h.called, k, τ, h1, h2, h3.1⟩

/-- **`OutNext` is contained in `OutJoin`**, the residual of `SevenLastHomeOutFollJoin`. -/
theorem OutNext.outJoin (h : OutNext r α c b b' l l' X t T) : OutJoin r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, ⟨H, k, m⟩, h4⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, .inl ⟨⟨H, k.calledTo, m⟩, h4⟩⟩

/-- **`OutNext` is contained in `OutCome`**, the residual of `SevenLastHomeOutSomeFalse`. -/
theorem OutNext.outCome (h : OutNext r α c b b' l l' X t T) : OutCome r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, ⟨H, k, -⟩, h4⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, ⟨H, k.come⟩, h4⟩

/-- `HomeNext` is contained in `HomeJoin`. -/
theorem HomeNext.homeJoin (h : HomeNext r α c b b' l l' t T) : HomeJoin r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutNext.outJoin id⟩

/-- `HomeNext` is contained in `HomeCome`. -/
theorem HomeNext.homeCome (h : HomeNext r α c b b' l l' t T) : HomeCome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutNext.outCome id⟩

/-! ## 7. `StaleStart` with any history -/

/-- **A `FarStart` of one of the two leaders at some time from `s` to `T`.** -/
def FarStale (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop := ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (FarStart r α c b b' l l' H τ ∨ FarStart r α c b' b l' l H τ)

/-- `FarStale` is contained in `StaleStart`. -/
theorem FarStale.staleStart (h : FarStale r α c b b' l l' H s T) : StaleStart r α c b b' l l' H s T := by
  obtain ⟨τ, h1, h2, ⟨F, f, hf, hz, -⟩ | ⟨F, f, hf, hz, -⟩⟩ := h
  · exact ⟨τ, h1, h2, .inl F, f, hf, hz⟩
  · exact ⟨τ, h1, h2, .inr F, f, hf, hz⟩

/-- **`StaleStart` up to `T₁`, and `startEpochs` more**: over in time, or `FarStale`. -/
theorem farStale_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StaleStart r α c b b' l l' H s T₁) (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : FarStale r α c b b' l l' H s T₁ := by
  obtain ⟨τ, h1, h2, h3, -⟩ := h
  exact ⟨τ, h1, h2, h3.imp (fun F => far_of_false O n8 hB hN hJ F (epochs_earlier h2 hE)) fun F => far_of_false O.symm n8 hB.symm hN hJ F (epochs_earlier h2 hE)⟩

end join

end SevenLastHomeOutStaleStart

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
