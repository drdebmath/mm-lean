module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadEight
public import MobilityMatters.Survey.Separation.Async.SevenLastBareResidual

@[expose] public section

/-!
# Even teams, two colours: `BareAstray` cut on both sides

Hub task 7987, after 7954 (`SevenLastLeadEight.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **`BareAstray` is not closed**: it is cut to the smaller `BareClose`.

`SevenLastLeadLoose.BareAstray` is a state at the first last step `t` after a rest at `s₀`: both leaders are exactly on their base columns, and the target of a leader `l'` is off its column; under a level `X` that is read at `t`, `OutFar` holds (the
target is outside) or `InLess` (it is strictly inside).

**Where the parts are.**  The definitions `BareApart`, `BareOut`, `BareIn`, `BareHome`, `BareClose` and the results 1 to 3 are in `SevenLastBareResidual.lean` (moved there unchanged in task 8010, same names, same namespace), with their
status table; here are the containments in the residuals of the earlier files and result 4.

## Results

1. **`OutFar`, a new condition on the state at `t`** (`over_of_bareApart`, `over_or_bareOut`).  `BareApart` for two followers `f`, `g` of different colours: `f` is in the half of `l'`, it is the closest one of the colour of no leader, and its target has
   its own height; `g` has place and target at least `3/4` below `f`; or `g` is in the half of `l'` too, and has them at least `3/4` above `f`.  With such a pair the start is over in time.  What is left is `BareOut`: `OutCalled` of
   `SevenLastHomeOutBack.lean`, and no such pair at `t`.
2. **In terms of rows** (`BareOut.above`): in `BareOut`, if no target of a follower is above its place, and a free follower of the half of `l'` rests on its row, then each follower whose colour has a higher rank is more than `1/4` above its row.
3. **`InLess`** (`over_or_bareIn`, `over_of_bareInLess`): over in time for every even `n ≥ 10`; for `n = 8` over in time, or a follower that is called takes a foreign colour for its own (`BareIn`).  This is a join of the accepted chain with two colours put in.
4. **`start_or_bareClose`**, every even `n ≥ 8`: over in time, or `BareClose`, which is contained in `BareAstray` (`BareClose.bare`).

## Why result 1 holds

* By `SevenLastHomeOutBack.over_or_called` the start is over in time, or a homecoming comes, a state with all followers at one height.  So it is enough that `f` and `g` never meet.
* While there is no homecoming, the leader `l'`, with its target outside, does not get inside: from outside it has no good view.  A signal is given strictly inside, so nobody in the half of `l'` obeys one.  A signal of `l` only sends a follower down
  (`bare_look`).
* `g` looks and reads a final phase: `f`, of another colour, is not the closest one of the colour of a leader, so it is seen exactly on its row.  `g` is `3/4` or more from this row, so it takes a colour with another row, at distance `1` or more on the same
  side, and its target is still `3/4` or more from `f` (`BareApart.away`).
* `f` looks and reads a final phase: if it takes its own colour it is exactly on its row and stays.  Else it takes the colour of `g`, as there are two, and `f` and `g` are both within `1/4` of one row, which they are not (`BareApart.keeps`).

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Two* is `card` (exactly two colours).  *Bounds* are `hF` (frame), `hH : Low`, `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first`
(no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Side* is `o` (`l'` is not inside at `t`).  *Out* is `o'` or `out'` (the target of `l'` is outside at `t`).
*Pair* is `A : BareApart` at `t`.  `hE` is the number of epochs named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `BareHome.small` | `h : BareHome` | PROVED: containment in `HomeSmall` |
| `over_or_bareHome` | *Duo*, *Eight*, *Bounds*, *Two*, *Rooted*, `hE`, *Home*, `h : HomeSmall` | PROVED, over time; `bareCloseEpochs` |
| **`BareClose.bare`** | `h : BareClose` | PROVED: containment in `BareAstray` |
| **`over_or_bareClose`** | *Duo*, *Eight*, *Bounds*, *Two*, `h : BareAstray` up to `T₁`, `hE` from `T₁` to `T` | PROVED, over time; `bareCloseEpochs`; `BareClose` is OPEN |
| `rest_or_bareClose`, **`start_or_bareClose`** | *Duo*, *Eight*, *Bounds*, *Two*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `hE` | PROVED, over time; `bareStartEpochs`; `BareClose` is OPEN |
| `bareCloseEpochs`, `bareStartEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found.

**Not covered here.**

* **`BareOut`**, every even `n ≥ 8`: `OutCalled` with no pair `BareApart` at `t`.  Among others: each free follower of the half of `l'` still has an old target at another height; or it has the higher rank, and the followers of the other colour are in the half
  of `l` or have low old targets; or the followers of the higher rank are more than `1/4` above their rows; or all followers have one colour.  The accepted files that go on from `OutCalled` are joined in `SevenLastBareCloseJoin.lean`, not here.
* **`BareIn`**, `n = 8`: a misread colour with `Kept`, `Crest` and `Stray`.  The accepted files that go on from `Stray` (`SevenLastHomeInStray.lean` and later ones) are joined in `SevenLastBareCloseJoin.lean`, not here.
* If the targets of both leaders are off their base columns, `BareClose` is stated for one of them only, as `BareAstray` is.
* Whether a run reaches a state with `OutFar` and `BareApart`, or one of `BareClose`, is not known; only the containment is proved.
* **Three or more colours**: `BareApart.keeps` needs two, and so do all theorems that use it.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastBareAstray

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeJoin (OutLeft Foreign OnRow)
open SevenLastHomeRest (Crest)
open SevenLastHomeOutRest (OutFar)
open SevenLastHomeOutBack (OutCalled lateEpochs)
open SevenLastHomeInRest (InLess Kept)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInCrestEight (InCrestEight Stray)
open SevenLastJoined (Stop Astray)
open SevenLastLeadLoose (BareAstray)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j : Fin w.1.n} {s t σ T T₁ N J : ℕ} {H X : ℝ}

/-! ## 1. The residuals of `SevenLastBareResidual.lean` in those of the earlier files -/

/-- It is part of `HomeSmall`. -/
theorem BareHome.small (h : BareHome r α c b b' l l' t T) : SevenLastBareJoin.HomeSmall r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp BareOut.far BareIn.old⟩

/-- **It is contained in `BareAstray`.** -/
theorem BareClose.bare (h : BareClose r α c b b' l l' s T) : BareAstray r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, A, h⟩ := h
  exact ⟨s₀, t, tT, S, A, h.imp BareHome.small BareHome.small⟩

/-! ## 2. The reductions -/

/-- The epochs of `over_or_bareHome`. -/
def bareCloseEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := lateEpochs n κ ρ B J N S + crestEpochs J N S

/-- One leader. -/
theorem over_or_bareHome (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (bareCloseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : SevenLastBareJoin.HomeSmall r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ BareHome r α c b b' l l' t T := by
  unfold bareCloseEpochs at hE
  obtain ⟨X, R, h | h⟩ := h
  · exact (over_or_bareOut D n8 hF hH hN hJ card K st first (epochs_fewer hE (Nat.le_add_right _ _)) home home' R h).imp id fun h => ⟨X, R, .inl h⟩
  · exact (over_or_bareIn D n8 hF hH hN hJ card K st first (epochs_fewer hE (Nat.le_add_left _ _)) home home' R h).imp id fun h => ⟨X, R, .inr h⟩

/-- **`BareAstray` leads in time to the end of the start, or it is `BareClose`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareAstray r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareClose r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, A, h⟩ := h
  have E := epochs_earlier tT hE
  have tT' := epochs_le E
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  have st := S.root.trans S.late
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · exact (over_or_bareHome D n8 hF hH hN hJ card K st S.first E home home' h).imp id fun h => ⟨s₀, t, tT', S, A, .inl h⟩
  · exact (over_or_bareHome D.symm n8 hF hH.symm hN hJ card (SevenLastHomeInside.rooted_symm K) st S.first E home' home h).imp id fun h => ⟨s₀, t, tT', S, A, .inr h⟩

/-- The epochs of `start_or_bareClose`. -/
def bareStartEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastLeadLoose.eightEpochs n κ ρ B J N S + bareCloseEpochs n κ ρ B J N S

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareClose`. -/
theorem rest_or_bareClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (bareStartEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ v ≤ T, Over r α c v) ∨ BareClose r α c b b' l l' s T := by
  unfold bareStartEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastLeadEight.over_or_bareAstray D n8 hF hH hN hJ card K hE₁ with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact over_or_bareClose D n8 hF hH hN hJ card h hE₂

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (bareStartEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ v ≤ T, Over r α c v) ∨ BareClose r α c b b' l l' 0 T :=
  rest_or_bareClose D n8 hF hH hN hJ card (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) hE

end SevenLastBareAstray
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
