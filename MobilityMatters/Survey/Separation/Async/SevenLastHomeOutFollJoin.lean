module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutInside
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRising
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeets
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutNone

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: one reduction from `Called`

Hub task 7967, after 7852 (`SevenLastHomeOutArrived.lean`), 7853 (`SevenLastHomeOutFoll.lean`), 7860 (`SevenLastHomeOutInside.lean`), 7861 (`SevenLastHomeOutRising.lean`), 7862 (`SevenLastHomeOutMeets.lean`) and 7863 (`SevenLastHomeOutNone.lean`).
Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right
or wrong, and no survey row is booked.  **A join of accepted reductions**: no state that they leave is closed here.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off its
base column on the side away from the followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  In **`Called`**, at a time `s`, `l'` is outside and looks at a homecoming on `H`, and some robot has an
old target: either some follower has its target off `H` (`OldFoll`), or all followers rest on `H` and `l` has one.  The accepted files treat the two cases apart, and each leaves its own residual.

## Results

1. **`calledTo_of`**: from `Called` at `s` the start is over within `joinEpochs` epochs, or **`CalledTo`** holds, one residual for both cases:
   * *all followers rest on `H`* (`RestTo`): a false start (`SomeFalse`), or `Arrived` at some `τ` and what follows it (`ArrivedTo`);
   * *a follower has an old target* (`FollTo`): a false start or `ArrivedTo`, for either leader and at some height (`EndedTo`); or `MeetsLeft` at some `τ`, if a follower rests on `H` at `s`; or `Back` at some `τ`, if none does.
2. **What follows `Arrived`** at `τ` (`ArrivedTo`): a false start; or `Rising` at some `x ≥ τ`, and then `Stalled` or `Spoiled` at some `u ≥ x` (`RisesTo`); or `Inside` at `τ` itself, and then a false start, or `RisesTo` or `Crossing` at some `x ≥ τ`
   (`InsideTo`).
3. **Both orders of the leaders** (`over_or_calledTo`): the same bound and the same residual, whichever of the two leaders is the one that is `Called`.
4. **Every branch is part of the residual that it had before, at the same times** (`CalledTo.arrived`, `CalledTo.cross`, `CalledTo.rests`, `CalledTo.meets`, `CalledTo.old`, and the maps for the parts).
5. **Case B** (`over_or_outJoin`, `over_or_homeJoin`): over in time, or `OutJoin`, which has `CalledTo` where `OutCalled` has `Called`.  There, if no follower rests on `H` at `σ`, a follower misread its colour (`Misread`) between the first last step `t`
   and `σ`; and in `Falsely` the followers of the half of `l` have one colour.  `OutJoin` is contained in `OutMeets`, `OutNone`, `OutCross`, `OutRests`, `OutLast`, `OutFoll` and `OutCalled`.

## Why

* `SevenLastHomeOutArrived.rest_or_inside` is `rest_ends` followed by `arrived_ends`, and its conclusion does not say when `Arrived` was.  Here the two steps are taken one by one, so that this time is kept; its conclusion is `RestTo.left`.
* `Ended`, what `oldFoll_cases` leaves if the leaders stay away for two epochs, is a false start or `Arrived`, always with all followers at rest.  So it goes through the same steps as the first case, for `Arrived` of the other leader with the two leaders
  exchanged.
* `meets_of` is used only as it is in `oldFoll_cases`: beside one follower that rests on `H`.  It is not asked that all do.
* `misread_of_none` needs the first last step before `Called`, so it is used in case B only.  `Called` alone says nothing of this step, and there `Back` is left as it is.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Low* is `hB : Low` (at the start no leader is more than
`B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Eight* is `n8 : 8 ≤ n`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both
leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  `hE` gives the number of epochs in the last column.  In an open run "over in time" is a contradiction, so it does not appear in the conclusion.

| Statement | Hypotheses | Status |
|---|---|---|
| **`calledTo_of`** | Open, Eight, Low, `h : Called` at `s`, `hE` | PROVED: `CalledTo`; `joinEpochs` |
| **`over_or_calledTo`** | Duo, Eight, Bounds, `h` (`Called` at `s` for one of the two leaders), `hE` | PROVED: over in time, or `CalledTo` for one of the two leaders; `joinEpochs` |
| **`over_or_homeJoin`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeJoin` for one of the two leaders; `homeJoinEpochs` |
| **`over_or_outJoin`** | Duo, Eight, Bounds, Rooted, Home, Read, `h : OutLeft`, `hE` | PROVED: over in time, or `OutJoin`; `homeJoinEpochs` |
| `outJoin_of` | Open, Eight, Low, Rooted, Home, Read, `h : OutCalled` up to `T₁`, `hE` from `T₁` on (`joinEpochs`), `hE'` from `t` on (`outEpochs N`) | PROVED: `OutJoin` |
| `restTo_of` | Open, Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `RestTo`; `homeEpochs J N + settleEpochs` |
| `endedTo_of` | Open, Eight, Low, `h : Ended` up to `T₁`, `hE` from `T₁` on | PROVED: `EndedTo`; `settleEpochs` |
| `arrivedTo_of` | Open, Eight, Low, `h : Arrived`, `hE` | PROVED: `ArrivedTo`; `settleEpochs` |
| `insideTo_of`; `risesTo_of` | Open, Eight, Low, `h : Inside`; `h : Rising`; `hE` | PROVED: `InsideTo`; `RisesTo`; `tailEpochs`; `risingEpochs` |
| `CalledTo.arrived`; `.cross`; `.rests` | `h : CalledTo` | PROVED: `OldFoll`, or all followers at rest and the `Left` of 7852; the `Left` of 7860; the `Rests` of 7861 |
| `CalledTo.meets`; `.old` | `h : CalledTo` | PROVED: `FollMeets` or `OldLead`; `OldFoll` or `OldLead` |
| `FollTo.follMeets`; `EndedTo.ended`; `RestTo.oldLead`; `RestTo.left`; `RestTo.cross`; `RestTo.rests` | `h`; for `RestTo.oldLead` also `Called` and `AllAt` | PROVED: `FollMeets`; `Ended`; `OldLead`; the `Left` of 7852; the `Left` of 7860; the `Rests` of 7861 |
| `EndedTo.symm`, `RestTo.ended` | `h` | PROVED |
| `OutJoin.outMeets`, `.outFoll`, `.outNone`, `.outLast`, `.outCross`, `.outRests`, `.outCalled` | `h : OutJoin` | PROVED: the older residuals of case B |
| `RisesTo`, `InsideTo`, `ArrivedTo`, `RestTo`, `EndedTo`, `FollTo`, `CalledTo`, `OutJoin`, `HomeJoin`, `tailEpochs`, `settleEpochs`, `joinEpochs`, `homeJoinEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**  Nothing is proved from any of these states on, and no run with one of them is given.

* **A false start** (`SomeFalse`) of either leader, and **`Falsely`**.
* **`Crossing`**, **`Stalled`** and **`Spoiled`**, all with two colours or more, after `Arrived` of either leader.
* **`MeetsLeft`**, beside a follower that rests on `H`.  Later accepted files reduce it further, with a different chain; they are not used here.
* **`Back`**, with no follower at rest on `H`: from `Called` alone as it is, in case B with a `Misread` before.
* That `CalledTo` is strictly smaller than the older residuals is not proved, only that it is contained in each.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeJoin` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeOutFollJoin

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
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Past Falsely)
open SevenLastHomeOutCalled (AllAt SomeFalse Arrived OldFoll OldLead)
open SevenLastHomeOutFoll (Ended Back HalfHolds)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutMeets (MeetsLeft FollMeets)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n}
  {s t T T₁ N J τ : ℕ} {H B X : ℝ}

/-! ## 1. What follows `Arrived` -/

/-- **`Rising` at `τ`, and after it `Stalled` or `Spoiled`**, up to `T`. -/
def RisesTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Rising r α c b b' l l' H τ ∧ ∃ u, τ ≤ u ∧ u ≤ T ∧ (SevenLastHomeOutRising.Stalled r α c b b' l l' H u ∨ SevenLastHomeOutRising.Spoiled r α c b b' l l' H u)

/-- **`Inside` at `τ`, and after it** a false start, or `RisesTo`, or `Crossing`, up to `T`. -/
def InsideTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Inside r α c b b' l l' H τ ∧ (SomeFalse r α c b b' l l' H τ T ∨ ∃ x, τ ≤ x ∧ x ≤ T ∧ (RisesTo r α c b b' l l' H x T ∨ SevenLastHomeOutInside.Crossing r α c b b' l l' H x))

/-- **`Arrived` at `τ`, and after it** a false start, or `RisesTo` at some time, or `InsideTo` at `τ`, up to `T`. -/
def ArrivedTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Arrived r α c b b' l l' H τ ∧ (SomeFalse r α c b b' l l' H τ T ∨ (∃ x, τ ≤ x ∧ x ≤ T ∧ RisesTo r α c b b' l l' H x T) ∨ InsideTo r α c b b' l l' H τ T)

/-- **What is left after a homecoming on `H` at `s` with all followers at rest**, `l'` outside: a false start, or `ArrivedTo` for `l'`. -/
def RestTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ ArrivedTo r α c b b' l l' H τ T

/-- **`Ended`, and what follows it**: at some height a false start, or `ArrivedTo` for one of the two leaders. -/
def EndedTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ H, SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (ArrivedTo r α c b b' l l' H τ T ∨ ArrivedTo r α c b' b l' l H τ T)

/-- The epochs of `insideTo_of`. -/
def tailEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutInside.insideEpochs n κ ρ B J N S + SevenLastHomeOutRising.risingEpochs J N

/-- The epochs of `arrivedTo_of`. -/
def settleEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.arrivedEpochs n κ ρ B J N S + tailEpochs n κ ρ B J N S

/-- `Rising`: over in time, or `RisesTo`. -/
theorem risesTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s) (hE : r.EpochsBetween (SevenLastHomeOutRising.risingEpochs J N) s T) :
    RisesTo r α c b b' l l' H s T := ⟨h, SevenLastHomeOutRising.rising_ends O n8 hB hN hJ h hE⟩

/-- `Inside`: over in time, or `InsideTo`. -/
theorem insideTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Inside r α c b b' l l' H s)
    (hE : r.EpochsBetween (tailEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : InsideTo r α c b b' l l' H s T := by
  unfold tailEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  refine ⟨h, ?_⟩
  rcases SevenLastHomeOutInside.inside_ends h (O.mono (t := T₁) h1) n8 hB hN hJ hE₁ with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3 | x3⟩
  · exact .inl ⟨x, x1, x2.trans h1, x3⟩
  · exact .inr ⟨x, x1, x2.trans h1, .inl (risesTo_of O n8 hB hN hJ x3 (epochs_earlier x2 hE₂))⟩
  · exact .inr ⟨x, x1, x2.trans h1, .inr x3⟩

/-- **`Arrived`: over in time, or `ArrivedTo`.** -/
theorem arrivedTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Arrived r α c b b' l l' H s)
    (hE : r.EpochsBetween (settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ArrivedTo r α c b b' l l' H s T := by
  unfold settleEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  refine ⟨h, ?_⟩
  rcases SevenLastHomeOutArrived.arrived_ends (O.mono (t := T₁) h1) n8 hB hN hJ h hE₁ with (⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩) | h2
  · exact .inl ⟨x, x1, x2.trans h1, x3⟩
  · exact .inr (.inl ⟨x, x1, x2.trans h1, risesTo_of O n8 hB hN hJ x3 (epochs_fewer (epochs_earlier x2 hE₂) (by unfold tailEpochs; exact Nat.le_add_left _ _))⟩)
  · exact .inr (.inr (insideTo_of O n8 hB hN hJ h2 (epochs_earlier (epochs_le hE₁) hE₂)))

/-- **`Ended` up to `T₁`, and `settleEpochs` more**: over in time, or `EndedTo`. -/
theorem endedTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Ended r α c b b' l l' s T₁)
    (hE : r.EpochsBetween (settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : EndedTo r α c b b' l l' s T := by
  have h0 := epochs_le hE
  obtain ⟨H, ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3 | x3⟩⟩ := h
  · exact ⟨H, .inl ⟨x, x1, x2.trans h0, x3⟩⟩
  · exact ⟨H, .inr ⟨x, x1, x2.trans h0, .inl (arrivedTo_of O n8 hB hN hJ x3 (epochs_earlier x2 hE))⟩⟩
  · exact ⟨H, .inr ⟨x, x1, x2.trans h0, .inr (arrivedTo_of O.symm n8 hB.symm hN hJ x3 (epochs_earlier x2 hE))⟩⟩

/-- **`rest_or_inside` with the whole history**: any homecoming on `H` with all followers at rest and `l'` outside, any old target of `l`. -/
theorem restTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H) (out : 0 < offs b' (plc r α c s l').1)
    (hE : r.EpochsBetween (SevenLastHomeOutCalled.homeEpochs J N + settleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    RestTo r α c b b' l l' H s T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₂
  rcases SevenLastHomeOutCalled.rest_ends (O.mono (t := T₁) h1) n8 hB hN hJ hH rest out hE₁ with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩
  · exact .inl ⟨x, x1, x2.trans h1, x3⟩
  · exact .inr ⟨x, x1, x2.trans h1, arrivedTo_of O n8 hB hN hJ x3 (epochs_earlier x2 hE₂)⟩

/-! ## 2. The older residuals of these parts -/

/-- `RestTo` is part of what `SevenLastHomeOutArrived.rest_or_inside` leaves: `Rising` and `Inside` are at the times that are named in `RestTo`. -/
theorem RestTo.left (h : RestTo r α c b b' l l' H s T) : SevenLastHomeOutArrived.Left r α c b b' l l' H s T := by
  rcases h with h | ⟨τ, h1, h2, -, ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩ | h3⟩
  · exact .inl h
  · exact .inl ⟨x, h1.trans x1, x2, x3⟩
  · exact .inr ⟨x, h1.trans x1, x2, .inl x3.1⟩
  · exact .inr ⟨τ, h1, h2, .inr h3.1⟩

/-- `RestTo` is part of what `SevenLastHomeOutInside.rest_or_crossing` leaves. -/
theorem RestTo.cross (h : RestTo r α c b b' l l' H s T) : SevenLastHomeOutInside.Left r α c b b' l l' H s T := by
  rcases h with h | ⟨τ, h1, -, -, ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩ | ⟨-, ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3 | x3⟩⟩⟩
  · exact .inl h
  · exact .inl ⟨x, h1.trans x1, x2, x3⟩
  · exact .inr ⟨x, h1.trans x1, x2, .inl x3.1⟩
  · exact .inl ⟨x, h1.trans x1, x2, x3⟩
  · exact .inr ⟨x, h1.trans x1, x2, .inl x3.1⟩
  · exact .inr ⟨x, h1.trans x1, x2, .inr x3⟩

/-- `RestTo` is part of what `SevenLastHomeOutRising.rests_of_left` leaves. -/
theorem RestTo.rests (h : RestTo r α c b b' l l' H s T) : SevenLastHomeOutRising.Rests r α c b b' l l' H s T := by
  rcases h with h | ⟨τ, h1, h2, -, ⟨x, x1, x2, x3⟩ | ⟨x, x1, -, -, u, u1, u2, u3⟩ | h3⟩
  · exact .inl h
  · exact .inl ⟨x, h1.trans x1, x2, x3⟩
  · exact .inr ⟨u, (h1.trans x1).trans u1, u2, .inr u3⟩
  · exact .inr ⟨τ, h1, h2, .inl h3.1⟩

/-- `RestTo` is part of `OldLead`, with `Arrived` at the same time. -/
theorem RestTo.oldLead (h : RestTo r α c b b' l l' H s T) (C : SevenLastHomeOutBack.Called r α c b b' l l' H s) (F : AllAt r α c H s) : OldLead r α c b b' l l' H s T :=
  ⟨C, F, Or.imp id (fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.1⟩) h⟩

/-- `RestTo` is one part of `EndedTo`. -/
theorem RestTo.ended (h : RestTo r α c b b' l l' H s T) : EndedTo r α c b b' l l' s T :=
  ⟨H, Or.imp id (fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, .inl h3⟩) h⟩

/-- `EndedTo` is part of `Ended`, with `Arrived` at the same time and for the same leader. -/
theorem EndedTo.ended (h : EndedTo r α c b b' l l' s T) : Ended r α c b b' l l' s T := by
  obtain ⟨H, h | ⟨τ, h1, h2, h3⟩⟩ := h
  · exact ⟨H, .inl h⟩
  · exact ⟨H, .inr ⟨τ, h1, h2, h3.imp And.left And.left⟩⟩

theorem EndedTo.symm (h : EndedTo r α c b b' l l' s T) : EndedTo r α c b' b l' l s T := by
  obtain ⟨H, ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩⟩ := h
  · exact ⟨H, .inl ⟨τ, h1, h2, h3.symm⟩⟩
  · exact ⟨H, .inr ⟨τ, h1, h2, h3.symm⟩⟩

/-! ## 3. The joint residual at `Called` -/

/-- **What is left of `OldFoll` at `s`**, up to `T`: `OldFoll`; if `l` has its target outside, no three followers of its half hold `H`; and

* `EndedTo`: a false start, or `Arrived` for one of the leaders and what follows it; or
* some follower rests on `H` at `s`, and `MeetsLeft` at some `τ`; or
* no follower rests on `H` at `s`, and `Back` at some `τ`. -/
structure FollTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : EndedTo r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsLeft r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- `FollTo` is part of `FollMeets`, with `MeetsLeft` and `Back` at the same times. -/
theorem FollTo.follMeets (h : FollTo r α c b b' l l' H s T) : FollMeets r α c b b' l l' H s T := ⟨h.old, h.aim, h.why.imp EndedTo.ended id⟩

/-- **The joint residual of `Called` at `s`**, up to `T`: an old target of a follower and `FollTo`; or all followers rest on `H`, and `RestTo`. -/
structure CalledTo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  called : SevenLastHomeOutBack.Called r α c b b' l l' H s
  why : FollTo r α c b b' l l' H s T ∨ (AllAt r α c H s ∧ RestTo r α c b b' l l' H s T)

/-- It is part of `FollMeets` or `OldLead`, the residual of `SevenLastHomeOutMeets`. -/
theorem CalledTo.meets (h : CalledTo r α c b b' l l' H s T) : FollMeets r α c b b' l l' H s T ∨ OldLead r α c b b' l l' H s T :=
  h.why.imp FollTo.follMeets fun k => k.2.oldLead h.called k.1

/-- It is part of `OldFoll` or `OldLead`, the residual of `SevenLastHomeOutCalled`. -/
theorem CalledTo.old (h : CalledTo r α c b b' l l' H s T) : OldFoll r α c b b' l l' H s ∨ OldLead r α c b b' l l' H s T :=
  h.meets.imp (fun k => k.old) id

/-- It is part of the residual of `SevenLastHomeOutArrived`. -/
theorem CalledTo.arrived (h : CalledTo r α c b b' l l' H s T) :
    OldFoll r α c b b' l l' H s ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H s ∧ AllAt r α c H s ∧ SevenLastHomeOutArrived.Left r α c b b' l l' H s T) :=
  h.why.imp (fun k => k.old) fun k => ⟨h.called, k.1, k.2.left⟩

/-- It is part of the residual of `SevenLastHomeOutInside`. -/
theorem CalledTo.cross (h : CalledTo r α c b b' l l' H s T) :
    OldFoll r α c b b' l l' H s ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H s ∧ AllAt r α c H s ∧ SevenLastHomeOutInside.Left r α c b b' l l' H s T) :=
  h.why.imp (fun k => k.old) fun k => ⟨h.called, k.1, k.2.cross⟩

/-- It is part of the residual of `SevenLastHomeOutRising`. -/
theorem CalledTo.rests (h : CalledTo r α c b b' l l' H s T) :
    OldFoll r α c b b' l l' H s ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H s ∧ AllAt r α c H s ∧ SevenLastHomeOutRising.Rests r α c b b' l l' H s T) :=
  h.why.imp (fun k => k.old) fun k => ⟨h.called, k.1, k.2.rests⟩

/-- **The common epochs of all cases of `Called`.** -/
def joinEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutFoll.backEpochs J N + (SevenLastHomeOutMeets.meetEpochs n κ ρ B J N S + settleEpochs n κ ρ B J N S)

/-- **From `Called`: over in time, or `CalledTo`**, whether a follower or only `l` has an old target; any even `n ≥ 8`, any colours. -/
theorem calledTo_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.Called r α c b b' l l' H s)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : CalledTo r α c b b' l l' H s T := by
  unfold joinEpochs at hE
  refine ⟨h, ?_⟩
  rcases h.why with k | ⟨k, -⟩
  · obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
    have h1 := epochs_le hE₂
    have F := SevenLastHomeOutFoll.oldFoll_cases (O.mono (t := T₁) h1) n8 hB hN hJ ⟨h, k⟩ hE₁
    refine .inl ⟨F.old, F.aim, ?_⟩
    rcases F.why with E | ⟨τ, τ1, x⟩
    · exact .inl (endedTo_of O n8 hB hN hJ E (epochs_fewer hE₂ (Nat.le_add_left _ _)))
    · exact .inr ⟨τ, τ1.trans h1, x.imp (fun x => ⟨x.1, SevenLastHomeOutMeets.meets_left O n8 hB hN hJ h.home x.2 (epochs_earlier τ1 (epochs_fewer hE₂ (Nat.le_add_right _ _)))⟩) id⟩
  · refine .inr ⟨fun j hj => ⟨h.home.1 j (O.duo.inner s hj), k j hj⟩, restTo_of O n8 hB hN hJ h.home k h.out (epochs_fewer hE ?_)⟩
    have big : SevenLastHomeOutCalled.homeEpochs J N ≤ SevenLastHomeOutFoll.backEpochs J N := by
      unfold SevenLastHomeOutFoll.backEpochs SevenLastHomeOutFoll.awayEpochs; omega
    exact Nat.add_le_add big (Nat.le_add_left _ _)

/-- **`Called` for either leader**: over in time, or `CalledTo` for one of the two leaders, with the same number of epochs. -/
theorem over_or_calledTo (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : SevenLastHomeOutBack.Called r α c b b' l l' H s ∨ SevenLastHomeOutBack.Called r α c b' b l' l H s)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ v ≤ T, Over r α c v) ∨ CalledTo r α c b b' l l' H s T ∨ CalledTo r α c b' b l' l H s T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact .inr (h.imp (fun h => calledTo_of O n8 hB hN hJ h hE) fun h => calledTo_of O.symm n8 hB.symm hN hJ h hE)

/-! ## 4. The residual of case B with both leaders home -/

/-- **What is left of `OutCalled`**: as `OutCalled`, with `CalledTo` in place of `Called`; if no follower has its target on `H` at `σ`, a follower got a target by a `Misread` from `t` on, before `σ`; and in `Falsely` all followers of the half of `l`
have one colour. -/
structure OutJoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, CalledTo r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → ∃ v i, t ≤ v ∧ v < σ ∧ SevenLastHomeOutNone.Misread r α c i v)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ SevenLastHomeOutMeets.TwoIn r α c b)

/-- `OutJoin` is contained in `OutMeets`. -/
theorem OutJoin.outMeets (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutMeets.OutMeets r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k, _⟩, h4⟩ => ⟨⟨H, k.meets⟩, h4⟩) id⟩

/-- `OutJoin` is contained in `OutFoll`. -/
theorem OutJoin.outFoll (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutFoll.OutFoll r α c b b' l l' X t T := h.outMeets.outFoll

/-- `OutJoin` is contained in `OutNone`. -/
theorem OutJoin.outNone (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutNone.OutNone r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k, m⟩, h4⟩ => ⟨⟨H, k.meets.imp (fun a => ⟨a.follLeft, m⟩) id⟩, h4⟩) And.left⟩

/-- `OutJoin` is contained in `OutLast`. -/
theorem OutJoin.outLast (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k, _⟩, h4⟩ => ⟨⟨H, k.arrived⟩, h4⟩) And.left⟩

/-- `OutJoin` is contained in `OutCross`. -/
theorem OutJoin.outCross (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutInside.OutCross r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k, _⟩, h4⟩ => ⟨⟨H, k.cross⟩, h4⟩) And.left⟩

/-- `OutJoin` is contained in `OutRests`. -/
theorem OutJoin.outRests (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutRising.OutRests r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k, _⟩, h4⟩ => ⟨⟨H, k.rests⟩, h4⟩) And.left⟩

/-- `OutJoin` is contained in `OutCalled`, where all these files start. -/
theorem OutJoin.outCalled (h : OutJoin r α c b b' l l' X t T) : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T := h.outLast.outCalled

/-- `OutCalled` up to `T₁`, and `joinEpochs` more: over in time, or `OutJoin`. -/
theorem outJoin_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    OutJoin r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, calm, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, calledTo_of O n8 hB hN hJ h5 (epochs_earlier h3 hE),
      fun none => SevenLastHomeOutNone.misread_of_none O n8 hB hN K st first hE' home home' R h.old.old.old (by omega) (h3.trans hT) h5.home calm none⟩, calm, h6⟩
  · refine .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, fun two => SevenLastHomeOutMeets.drop_split O n8 hB hN hJ two h5 (epochs_fewer (epochs_earlier h3 hE) ?_)⟩
    unfold joinEpochs SevenLastHomeOutFoll.backEpochs SevenLastHomeOutFoll.awayEpochs SevenLastHomeOutCalled.homeEpochs SevenLastHomeOutBack.dropEpochs
    omega

/-- The epochs of `over_or_homeJoin` and `over_or_outJoin`. -/
def homeJoinEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + joinEpochs n κ ρ B J N S) + SevenLooseReturn.outEpochs N

/-- **`OutLeft` at the first last step: over in time or `OutJoin`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outJoin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (homeJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutJoin r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeJoinEpochs at hE
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ (epochs_fewer hE (Nat.le_add_right _ _))
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outJoin_of O n8 hB hN hJ K st first home home' R h hE₂ hE')

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutJoin`, or `InLess` as it is. -/
def HomeJoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutJoin r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeJoin` for one of the leaders. -/
theorem over_or_homeJoin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeJoin r α c b b' l l' t T ∨ HomeJoin r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeJoinEpochs at hE
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ (epochs_fewer hE (Nat.le_add_right _ _))
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outJoin_of O n8 hB hN hJ K st first home home' R h hE₂ hE') id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outJoin_of O.symm n8 hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first home' home R h hE₂ hE') id⟩)

end time

end SevenLastHomeOutFollJoin

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
