module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfAway
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsView

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: the final views of `l'` at its end are settled, and a service view there comes with a wrong old target

Hub task 8115, after 8099 (`SevenLastHomeOutMeetsView.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  Item (2), what `l'` does in a final view, is **closed for one look**, also with `l` strictly inside; item (3), how `l'` leaves its end, is **closed**: no condition on the colours is left.
Item (1), the view of a service, is cut to a condition on one state, and an admitted run reaches this state; that the start is over in time after it is **not** shown.  Items (4) and (5) are not touched.

`l'` rests at its end `(b', H)` (`AtEnd`), and its half holds `H` (`HalfHolds`): three of its followers are by `H`, one or two of them at rest there.  `Apart`: the leaders have one colour, and no follower has it.

## Results

1. **`nearMeetsServed_final`, item (2)**: `l'` looks from its end and sees a final phase, and `l` is not outside.  Then the new target of `l'` is its place; or the leaders are `Apart`, and it is on the base column of `l'`, not below `H`.  With `l` strictly inside every follower is exactly on its row in
   such a view (`nearMeetsServed_inside`).
2. **`nearMeetsServed_at`, item (1)**: `l'` has a good view from its end that is not one of a final phase, in an open run.  Then the state is **`NearMeetsServedAt`**: the places are those of a service on `H`, in order, and some *other* robot has a **wrong old target**: a follower that is not on a rightly
   called way down to its row (`RightCall`, 7923), or `l`, whose way is not one of the service (`RightLead`).  If there is none, the state is clean, so the start is over at once (`nearMeetsServed_over`).
3. **`nearMeetsServed_reached`**: an admitted run from eight idle robots in a frame reaches `NearMeetsServedAt` with `l'` at its end and its half on `H`, before the start is over.  So the state cannot be excluded for open runs in general; it is not shown that it follows a first last step and a homecoming.
4. **`nearMeetsServed_rests`, item (3)**: for any colours, `l'` rests at its end and its half holds `H` until **`NearMeetsServedLeaves`**: a look at `NearMeetsServedAt`; or the leaders are `Apart`, and `l'` goes straight up after a final view, or gets a target `Below` its line after a bad view.
5. **The residual** (`nearMeetsServed_over_or_out`, and `nearMeetsServed_over_or_home` for case B with both leaders home): over in time, or `NearMeetsServedOut`: as `NearMeetsViewOut`, with 4 for every time up to `T₁`.  It is contained in `NearMeetsViewOut`, and `NearMeetsServedHome` in
   `NearMeetsViewHome`; the numbers of epochs are those of 8099.

## Why

* **Final views.**  The half shows one colour, and `H` is exactly its row (8099).  If a follower has the colour of `l`, then `l'` goes to the row of a follower that gives it a complete last signal, stays on its row, or goes to `Ξ` if it is on no row.  The last does not occur, as `H` is a row.  A follower that
  calls `l'` has the colour that `l'` takes for its own, and in a final phase `l'` is not below the row of this colour: so the target is not above `H`.  A target below `H` makes the leaders `Apart` (`low_apart`, 7890).  If no follower has the colour of `l`, the rule sends `l'` towards `(b', Ξ)`, and
  `H ≤ Ξ`.
* **Service views.**  All places are those of a service, and `l'` rests.  If the target of every other robot fits the service too, this is what a clean state is.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Eight* is `8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low and `hJ` (a lower bound for `J`); *Frame* is `hF : IsFrame` at the start.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*End* is `h : AtEnd` (`l'` at `u`), *Half* is `S : HalfHolds` (the half of `l'` at `u`), *Look* is `hu : Looks` (`l'` at `u`), *Good* is `hS : Snd` (the view of `l'` at `u`), *NoFinal* is `no` (this view is not one of a final phase, whatever own colour is taken).
*Final* is `hI : InFinal` (the view of `l'` at `u` under `X`, with `a` for its own colour).  *Epochs* is `hE₁` (`nearMeetsLeftAll` epochs from `t` to `T₁`) and `hE₂` (`nearMeetsLeftLooks` more, from `T₁` to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsServed_over_or_home`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Epochs | PROVED: over up to `T`, or `NearMeetsServedHome` up to `T₁` for one of the two leaders |
| **`nearMeetsServed_over_or_out`** | Duo, Eight, Frame, Bounds, Rooted, Epochs, Home, Read, `h : OutLeft` | PROVED: over up to `T`, or `NearMeetsServedOut` up to `T₁` |
| `nearMeetsServed_out_of`, `nearMeetsServed_home_of` | Open, Eight, Bounds, `h` (`NearMeetsViewOut`, `NearMeetsViewHome` up to `T₁`), `hE` (`nearMeetsLeftLooks` from `T₁` to `T`) | PROVED: `NearMeetsServedOut`, `NearMeetsServedHome` up to `T₁` |
| `NearMeetsServedOut.view` (a field); `NearMeetsServedHome.nearMeetsViewHome` | the residual `h` | PROVED: the one of 8099 |
| **`nearMeetsServed_rests`** | Open, Eight, Bounds, `h : AtEnd` (`l'`) and `S : HalfHolds` at `s`, `hE` (`goneEpochs + lowEpochs` from `T₁` to `T`) | PROVED: the same at every `x` from `s` to `T₁`, or `NearMeetsServedLeaves` before `x` |
| `NearMeetsServedLeaves.viewLeaves` | `h : NearMeetsServedLeaves`, `hl` (a follower has the colour of `l`) | PROVED: `NearMeetsViewLeaves` |
| **`nearMeetsServed_reached`** | `0 < δ`, `δ ≤ 1/50` | PROVED: an admitted run (`AwayMet`, 7923; `n = 8`, two colours, idle robots in a frame, `RestRooted` at `0`, not over up to `σ`) with `AtEnd`, `HalfHolds` and `NearMeetsServedAt` at `σ`, where `l'` looks |
| `nearMeetsServed_half` | Open, `ut : u ≤ T`, Look, End, `S : Split` (two colours on `H`), Good | PROVED: `HalfWrong` (7923), or `l` is at its end with its target `Beneath` its home line |
| `nearMeetsServed_goes` | Duo, Look, End, Good, NoFinal | PROVED: with its new target, and the other robots at rest, the service on `H` and its order are kept |
| **`nearMeetsServed_at`** | Open, `ut : u ≤ T`, End, Good, NoFinal | PROVED: `NearMeetsServedAt` |
| `nearMeetsServed_serve` | Duo, End, Good, NoFinal | PROVED: a view of a service on `H`, `NearMeetsViewServed`, and the order |
| `nearMeetsServed_over` | Duo, End, `tm : Team`, `S : Serve` and `R : Ord` (the places on `H`), `hf` (old targets of followers are `RightCall`), `hl : RightLead` | PROVED: over at `u` |
| **`nearMeetsServed_final`** | Open, Eight, Bounds, Look, End, Half, `z` (`l` is not outside), `ha` (`a` is a colour of the team), Final, `hE` (`goneEpochs + lowEpochs` from `u + 1` on) | PROVED, one look: the target is `(b', H)`, or `Apart` and on the base column, at `H` or above |
| `nearMeetsServed_inside` | Duo, Final, `z` (`l` is strictly inside) | PROVED: all followers are exactly on their rows |
| `nearMeetsServed_split` | Duo, `S : Split` | PROVED: no final view |
| `nearMeetsServed_row` | Duo, Half, Final | PROVED: `H` is the row under `X` of a follower on `H` |
| `nearMeetsServed_fo` | Duo, `tm : Team`, `hf` (seen as a follower at `u`) | PROVED: it is one at the start |
| `nearMeetsServed_absent` | one state: `h : Team`, `ho` (`n` even), `hl`, `hT : Turn` (the look of the leader `i`), `hH`, `hW` (no homecoming, no complete break), `hin` (no leader is outside), `ha`, `hI`, `hex` (a follower on its row), `hj`, `hb` (`j` is the other leader), `no` (no follower has its colour) | PROVED: the target is on the way to `(b, Ξ)` |
| `NearMeetsServedAt`, `NearMeetsServedApart`, `NearMeetsServedLeaves`, `NearMeetsServedOut`, `NearMeetsServedHome` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run for this file.  The proof of `nearMeetsServed_over` has the steps of `SevenLastHomeOutHalfAway.right_over` (7923) without the second colour, the one of `nearMeetsServed_rests` those of `nearMeetsView_rests` (8099), and
`nearMeetsServed_absent` those of `SevenSeenOver.lead_go`.  The accepted files are not changed.

**Not covered.**

* **Item (1)**: what follows `NearMeetsServedAt`: `l'` goes inside to call while another robot has a wrong old target.  It is not shown that the start is over in time, and the run of result 3 is followed only up to this look; it is not known to arise at `NearMeetsCome`, after a first last step.  Beside `Split`
  the later reductions of `HalfWrong` (7940, 7962, 7988) are not joined.
* **The leaders `Apart`** (one colour for both, no follower has it): `l'` on its way straight up after a final view, and `l'` with a target `Below` its line after a bad view.  What follows is open in both cases.
* **`l'` rests at its end for ever**: if `NearMeetsServedLeaves` never comes, it is not shown that the start is over.  A homecoming on `H` seen from the end is part of this case.
* **Item (4), `l'` below its line, going down** at `τ`, and after the look above: nothing new.
* **Item (5), `n = 8` with an old target at `t`** (`NearMeetsViewOld`) without `HalfHolds` at `σ`: nothing new; a low misreading of the nearest follower at `t` (`LowReads`) is not excluded there.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway`, `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out: `l'` leaves its end after a final view though the leaders are not `Apart`, and after a service view in which every other old target is right; neither occurs in a run that stays open for the epochs named in `nearMeetsServed_rests`.
* `NearMeetsServedAt` is a condition on the state at `u`.  `NearMeetsServedApart` names the next target of `l'` too, and `NearMeetsServedOut` as a whole is not a condition on one state.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsServedHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutMeetsServed

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj offs_end)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (seenBy final_off mem_seenBy)
open SevenSeenOver (Full lead_go lead_call home_place final_down seenBy_down gap_lower)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutBack (goneEpochs look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves)
open SevenLastHomeOutHalfway (Apart all_or_apart)
open SevenLastHomeOutHalfServed (service_away)
open SevenLastHomeOutHalfAway (RightCall RightLead HalfWrong wrong_of AwayMet awayMet_ex)
open SevenLastHomeOutNearMeets
open SevenLastHomeOutNearMeetsLeft
open SevenLastHomeOutMeetsView

/-! ## 1. A final view of a leader, wherever the other leader is -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j : Fin n} {a : Fin m} {b β Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **No follower has the colour of the other leader `j`**: a leader that sees a final phase under `Ξ` goes towards `(b, Ξ)`.  (`SevenSeenOver.lead_go` leaves the other cases of the rule open here.) -/
theorem nearMeetsServed_absent (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (hj : Leads x β j) (hb : β ≠ b) (no : ∀ f, Foll n (x f).1 → col f ≠ col j) : ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ z = partWay (x i) (b, Ξ) γ := by
  obtain ⟨Q, σ, γ, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hl.1 hw' hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hI' := final_down (x i).2 hI
  rw [seenBy_down] at hI'
  have hC := lead_call (i := i) (b := b') (x := lower (x i).2 x) h' ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [gap_lower]; exact hg⟩) ht
  have ji : j ≠ i := fun k => hb (wide_unique h.n5 hj.1 hl.1 (k ▸ hj.2) hl.2)
  rcases hC with ⟨-, rfl⟩ | ⟨hnc, -⟩
  · refine ⟨γ, b0, b1, ?_⟩
    rw [hz]
    show partWay (x i) (b', Ξ - (x i).2 + (x i).2) γ = _
    rw [sub_add_cancel]
  · refine absurd (.inr ⟨β, hj.1, hb, _, hQ.mem ji, h.lead_near hj, fun q hq hf => ?_⟩) hnc
    obtain ⟨k, -, rfl⟩ := (hQ q).1 hq
    exact no k hf

end views

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t u v T T₁ N J : ℕ} {H B X : ℝ} {a : Fin w.1.m}

/-- Who is seen as a follower at `u` is one from the start on. -/
theorem nearMeetsServed_fo (D : Duo r α c e b b' l l') (tm : Team (plc r α c u) w.1.col e) (hf : Foll w.1.n (plc r α c u f).1) : Fo r α c f := by
  rcases SevenLastLeft.foll_or_lead D 0 f with k | rfl | rfl
  · exact k
  · exact absurd hf (tm.not_foll (D.lead u))
  · exact absurd hf (tm.not_foll (D.lead' u))

/-- **The half holds `H` and its leader sees a final phase under `X`: `H` is exactly a row under `X`**, on which a follower of this half stands. -/
theorem nearMeetsServed_row (D : Duo r α c e b b' l l') (S : HalfHolds r α c b' H u) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) :
    ∃ g, Fo r α c g ∧ (plc r α c u g).2 = H ∧ H = row X (rk (palette w.1.col) (w.1.col g)) := by
  have near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c u) X f| ≤ 1 / 4 := fun f hf => SevenLastHomeOutFalse.gap_final D (D.lead' u) hI hf
  obtain ⟨g, k, q, C, F⟩ := S
  have cq : w.1.col q = w.1.col g := by_contra fun ne => by
    have M := mark_of C F ne
    exact M.2.2.1 (SevenLastHomeOutLess.one_hue (near _ M.1) (near _ M.2.1) M.2.2.2)
  obtain ⟨⟨ck, -⟩, d1, d2⟩ := C.kind.resolve_left fun h' => h'.1 cq
  exact ⟨g, C.foll.1, F.1.1, F.1.1.symm.trans (nearMeetsView_mid D C.foll.1 C.foll.2.1 C.foll.2.2 ck cq d1 d2 hI)⟩

/-- Beside a half that holds `H` with two colours its leader sees no final phase. -/
theorem nearMeetsServed_split (D : Duo r α c e b b' l l') (S : Split r α c b' H u) : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X := by
  rintro ⟨a, -, X, hI⟩
  obtain ⟨g, k, q, C, F, ne⟩ := S
  have M := mark_of C F ne
  exact M.2.2.1 (SevenLastHomeOutLess.one_hue (SevenLastHomeOutFalse.gap_final D (D.lead' u) hI M.1) (SevenLastHomeOutFalse.gap_final D (D.lead' u) hI M.2.1) M.2.2.2)

/-- **A final view with `l` strictly inside: every follower is exactly on its row.** -/
theorem nearMeetsServed_inside (D : Duo r α c e b b' l l') (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) (z : offs b (plc r α c u l).1 < 0) :
    ∀ f, Fo r α c f → (plc r α c u f).2 = rowOf w.1.col X f := by
  have off : (plc r α c u l).1 ≠ b := fun k => by rw [k, offs_base D.b0] at z; exact lt_irrefl _ z
  intro f hf
  have fl : f ≠ l' := fun k => D.inner u hf b' (D.lead' u).1 (k ▸ (D.lead' u).2)
  rcases hI.2 b (D.lead u).1 _ (Finset.mem_image_of_mem (fun j => (plc r α c u j, if j = l' then a else w.1.col j)) (Finset.mem_univ l)) (D.lead u).2 with
    ⟨-, k, -⟩ | k | ⟨k, -⟩ | ⟨k, -⟩
  · exact absurd k off
  · exact absurd (congrArg Prod.fst k) off
  · exact absurd k off
  · exact k _ (mem_seenBy fl) (D.inner u hf).foll

/-- **The final view of `l'` at its end, while its half holds `H`**, wherever `l` is, if it is not outside: the new target of `l'` is its place; or the leaders are `Apart` (no follower has their colour), and it is on the base column of `l'`, not below `H`. -/
theorem nearMeetsServed_final (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : r.Looks u l') (h : AtEnd r α c b' l' H u) (S : HalfHolds r α c b' H u) (z : offs b (plc r α c u l).1 ≤ 0)
    (ha : a ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X)
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) (u + 1) T) :
    tgt r α c (u + 1) l' = (b', H) ∨ (Apart r α c l l' ∧ (tgt r α c (u + 1) l').1 = b' ∧ H ≤ (tgt r α c (u + 1) l').2) := by
  have D := O.duo
  have uT := epochs_le hE
  have h1 : (plc r α c u l').1 = b' := by rw [h.1]
  have h2 : (plc r α c u l').2 = H := by rw [h.1]
  have z' : offs b' (plc r α c u l').1 ≤ 0 := by rw [h1, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have le : ∀ β p, Leads (plc r α c u) β p → β ≠ 0 ∧ offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨D.b0, z⟩
    · exact ⟨D.b0', z'⟩
  have hin : ∀ β p, Leads (plc r α c u) β p → ¬ Outside β (plc r α c u p).1 := fun β p hp k => by
    obtain ⟨k0, k1⟩ := le β p hp
    unfold Outside at k
    rw [ite_eq_right k0, ← offs_end k0] at k
    exact absurd k (not_lt.2 k1)
  have hH : ¬ ∃ H, HomeX (plc r α c u) H := by
    rintro ⟨Y, -, k, β, p, hp, hne⟩
    obtain ⟨k0, k1⟩ := le β p hp
    exact hne (offs_inj k0 ((le_antisymm k1 (k β p hp).1.1).trans (offs_base k0).symm))
  have hW := O.no_wait (t := u) (by omega)
  obtain ⟨g, gf, gH, gr⟩ := nearMeetsServed_row D S hI
  have hex : ∃ f, Foll w.1.n (plc r α c u f).1 ∧ gap w.1.col (plc r α c u) X f = 0 := ⟨g, (D.inner u gf).foll, by unfold gap rowOf; rw [gH, ← gr, sub_self]⟩
  have hX : H ≤ X := gr.le.trans (Service.row_card_le X _)
  have tn := (D.look hu).2.2
  by_cases A : Apart r α c l l'
  · obtain ⟨γ, γ0, -, hz⟩ := nearMeetsServed_absent tm D.even (D.lead' u) tn hH hW hin ha hI hex (D.lead u) D.ne fun f hf => A.2 f (nearMeetsServed_fo D tm hf)
    refine .inr ⟨A, ?_, ?_⟩
    · rw [hz, h.1]; show b' + γ * (b' - b') = b'; ring
    · rw [hz, h.1]; show H ≤ H + γ * (X - H)
      linarith [mul_nonneg γ0 (sub_nonneg.2 hX)]
  left
  have all := (all_or_apart D).resolve_right A
  have fp : ∀ {k}, Foll w.1.n (plc r α c u k).1 → k ≠ l' := fun hk e' => tm.not_foll (D.lead' u) (e' ▸ hk)
  have inn : ∀ {k}, Foll w.1.n (plc r α c u k).1 → Inner w.1.n (plc r α c u k).1 := fun hk _ hb hw => tm.not_foll ⟨hb, hw⟩ hk
  obtain ⟨zt, γ, γ0, -, hz, -, hcase⟩ := lead_go tm D.even (D.lead' u) tn hH hW hin ha hI hex
  have aim : zt.1 = b' ∧ zt.2 ≤ H := by
    rcases hcase with ⟨k | ⟨β, p, hp, -, hab⟩, -⟩ | ⟨-, k1, ⟨f, hf, hF, k2⟩ | ⟨-, ⟨k2, -⟩ | ⟨-, k2⟩⟩⟩
    · exact absurd h1 k
    · obtain ⟨f, f1, f2⟩ := all _ (mem_palette w.1.col p)
      exact absurd f2 (hab f (D.inner u f1).foll)
    · refine ⟨k1, ?_⟩
      -- the caller has the guessed colour
      have hfa : w.1.col f = a := by
        have g0 : gap w.1.col (plc r α c u) X f ≠ 0 := by rcases hF with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] <;> norm_num
        have ht : Towards (plc r α c u) b' f (gap w.1.col (plc r α c u) X f) := by
          rcases hF with ⟨k, k'⟩ | ⟨k, k'⟩
          · exact .inl ⟨by rw [k']; norm_num, k⟩
          · exact .inr ⟨by rw [k']; norm_num, k⟩
        obtain ⟨β₁, q, hq, hc, -, hs⟩ := final_off hI (inn hf) (fp hf) (by rw [← sub_ne_zero, SevenSeenOver.lev_gap]; exact g0)
        have hs : Towards (plc r α c u) β₁ f (gap w.1.col (plc r α c u) X f) := by
          rw [← SevenSeenOver.lev_gap]
          exact hs.imp (fun h => ⟨sub_neg.2 h.1, h.2⟩) fun h => ⟨sub_pos.2 h.1, h.2⟩
        obtain rfl := tm.towards_one hq.1 (D.lead' u).1 hf hs ht (mul_self_pos.2 g0)
        obtain rfl := tm.lead_one hq (D.lead' u)
        rw [ite_eq_left rfl] at hc
        exact hc.symm
      have hplace := home_place tm (fun f hf => fp hf) hI (D.lead' u) h1
      simp only [ite_true] at hplace
      rw [h2] at hplace
      have e1 : rowOf w.1.col X f = row X (rk (palette w.1.col) a) := by unfold rowOf; rw [hfa]
      rw [k2, e1]
      rcases hplace with ⟨k, -⟩ | k | ⟨k, -⟩ | ⟨k, -⟩
      · exact k.ge
      · rw [k]; exact Service.row_card_le X _
      · exact k
      · exact absurd (by rw [ite_eq_right (fp hf)]; exact hfa) (k f hf)
    · exact ⟨k1, by rw [k2, h2]⟩
    · exact absurd (h2.trans gr) (k2 _ (rk_pos (mem_palette w.1.col g)) (rk_le _ _))
  have y1 : (tgt r α c (u + 1) l').1 = b' := by rw [hz, h.1]; show b' + γ * (zt.1 - b') = b'; rw [aim.1]; ring
  have y2 : (tgt r α c (u + 1) l').2 ≤ H := by
    rw [hz, h.1]; show H + γ * (zt.2 - H) ≤ H
    linarith [mul_nonpos_of_nonneg_of_nonpos γ0 (sub_nonpos.2 aim.2)]
  refine Prod.ext y1 (le_antisymm y2 (not_lt.1 fun lt => A ?_))
  have lt : (tgt r α c (u + 1) l').2 < H := lt
  have o : offs b' (tgt r α c (u + 1) l').1 = 0 := by rw [y1]; exact offs_base D.b0'
  have low : Below b' H (tgt r α c (u + 1) l') := ⟨o.ge, .inl (by rw [o, min_eq_right (by norm_num)]; linarith)⟩
  have ben : Beneath b' H (plc r α c u l') := by rw [h.1]; exact beneath_end b' H D.b0'
  have ben' : Beneath b' H (plc r α c (u + 1) l') := by rw [(D.look hu).2.1]; exact ben
  obtain ⟨g, k, q, C, F⟩ := S
  have K := low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, F.next C O (by omega) ben.1⟩ ben' low hE
  exact ⟨K.1.symm, fun f hf k => K.2 f hf (k.trans K.1.symm)⟩

/-! ## 2. The view of a service -/

/-- **A service on `H` with `l'` at rest at its end, and only right old targets: the start is over**, the state is clean.  (`SevenLastHomeOutHalfAway.right_over` has this if the half of `l'` shows two colours on `H`.) -/
theorem nearMeetsServed_over (D : Duo r α c e b b' l l') (h : AtEnd r α c b' l' H u) (tm : Team (plc r α c u) w.1.col e) (S : Serve w.1.col (plc r α c u) (plc r α c u) H)
    (R : Ord w.1.col (plc r α c u) (plc r α c u) H) (hf : ∀ f, Fo r α c f → tgt r α c u f ≠ plc r α c u f → RightCall r α c H u f) (hl : RightLead r α c b l H u) : Over r α c u := by
  have cl : ∀ {f}, Fo r α c f → (tgt r α c u f).1 = (plc r α c u f).1 := fun {f} hf => by
    have k : Cells (tgt r α c u) e := fun j => ((D.stay u).2 j).2
    exact (Settle.inner_at D.n5 k (Settle.same_inner D.n5 (D.cells 0) k hf)).trans (Settle.inner_at D.n5 (D.cells u) (D.inner u hf)).symm
  have rest' : tgt r α c u l' = plc r α c u l' := h.2.trans h.1.symm
  have S' : Serve w.1.col (plc r α c u) (tgt r α c u) H := by
    refine ⟨S.two, fun f k => ⟨cl (nearMeetsServed_fo D tm k), ?_⟩, fun β p hp => ?_⟩
    · by_cases e1 : tgt r α c u f = plc r α c u f
      · by_cases row : (plc r α c u f).2 = rowOf w.1.col H f
        · exact .inl ⟨e1, .inr row⟩
        rcases (S.foll f k).2 with ⟨-, k2⟩ | ⟨k1, k2, k3, β, p, k4, k5, k6, -⟩
        · exact .inl ⟨e1, k2⟩
        · refine .inr ⟨by rw [e1]; exact k1, by rw [e1], k3, β, p, k4, k5, k6, ?_⟩
          rcases D.third k4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨g, g1, g2, s, s', s0, s1, s0', s1', x1, y1, -, i1⟩ := hl.1
            obtain ⟨rfl, rfl⟩ := ray_one tm k4.1 k k5 g1 g2 one_pos le_rfl s0 s1 (by rw [onWay_one]; exact k6.symm.trans x1)
            rcases s1'.lt_or_eq with i | rfl
            · exact absurd (i1 i) row
            · exact y1.trans x1.symm
          · exact rest'
      · exact .inr (hf f (nearMeetsServed_fo D tm k) e1)
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl.1
      · rw [rest']; exact S.lead _ _ hp
  have R' : Ord w.1.col (plc r α c u) (tgt r α c u) H := fun β p hp => by
    refine ⟨(R β p hp).1, ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl.2
    · rw [rest']; exact (R _ _ hp).1
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay u).framed, fun β p hp => tm.lead_near hp, H, .inl ⟨S', R'⟩, SevenSeenService.serve_notLow tm S'⟩)

/-- **The view of a service on `H` from the end of `l'`, with a wrong old target**; a condition on the state at `u`: the places are those of a service on `H`, in order; `l` is at its end or strictly inside; the view is not one of a final phase, whatever own colour `l'` takes;
and some follower has an old target that is no `RightCall`, or the way of `l` is no `RightLead`. -/
structure NearMeetsServedAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' : Fin w.1.n) (H : ℝ) (u : ℕ) : Prop where
  served : NearMeetsViewServed r α c b l H u
  ord : Ord w.1.col (plc r α c u) (plc r α c u) H
  only : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X
  wrong : (∃ f, Fo r α c f ∧ tgt r α c u f ≠ plc r α c u f ∧ ¬ RightCall r α c H u f) ∨ ¬ RightLead r α c b l H u

/-- A good view of `l'` at its end that is not one of a final phase is one of a service on `H`, in order. -/
theorem nearMeetsServed_serve (D : Duo r α c e b b' l l') (h : AtEnd r α c b' l' H u) (hS : Snd w.1.col (plc r α c u) l')
    (no : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) :
    (∃ a, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) H) ∧ NearMeetsViewServed r α c b l H u ∧ Ord w.1.col (plc r α c u) (plc r α c u) H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
  swap
  · exact absurd ⟨a, ha, X, hI⟩ no
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead' u) hI (D.lead' u) (by rw [h.1])).1
  rw [h.1] at top
  obtain rfl : H = X := top
  obtain ⟨S, R⟩ := SevenSeenService.serve_of tm (D.lead' u) hI
  refine ⟨⟨a, hI⟩, ⟨S, ?_⟩, R⟩
  rcases z.lt_or_eq with z | z
  · exact .inr z
  have hb : (plc r α c u l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
  exact .inl (Prod.ext hb (SevenLastHomeOutRest.serve_top tm (D.lead' u) hI (D.lead u) hb).1)

/-- **Item (1)**: a good view of `l'` at its end that is not one of a final phase, in an open run, is `NearMeetsServedAt`: otherwise the start is over at `u`. -/
theorem nearMeetsServed_at (O : Opn r α c e b b' l l' T) (ut : u ≤ T) (h : AtEnd r α c b' l' H u) (hS : Snd w.1.col (plc r α c u) l')
    (no : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) : NearMeetsServedAt r α c b l l' H u := by
  have D := O.duo
  obtain ⟨-, V, R⟩ := nearMeetsServed_serve D h hS no
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  refine ⟨V, R, no, ?_⟩
  by_contra k
  push Not at k
  exact O.opn u ut (nearMeetsServed_over D h (SevenLastMono.team_in D z z') V.1 R k.1 k.2)

/-- **Where `l'` goes from there**: its new target, with all other robots at rest, keeps the service on `H` and its order; so it is on the ray to the signal point of a follower of its half. -/
theorem nearMeetsServed_goes (D : Duo r α c e b b' l l') (hu : r.Looks u l') (h : AtEnd r α c b' l' H u) (hS : Snd w.1.col (plc r α c u) l')
    (no : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) :
    Serve w.1.col (plc r α c u) (Function.update (plc r α c u) l' (tgt r α c (u + 1) l')) H ∧ Ord w.1.col (plc r α c u) (Function.update (plc r α c u) l' (tgt r α c (u + 1) l')) H := by
  obtain ⟨⟨a, hI⟩, -⟩ := nearMeetsServed_serve D h hS no
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  exact SevenSeenService.lead_look (SevenLastMono.team_in D z z') (D.lead' u) (D.look hu).2.2 hI fun ⟨a', h1, X, h2⟩ => no ⟨a', h1, X, h2⟩

/-- **Beside a half with two colours on `H`** the state is `HalfWrong`, for which there are the later reductions; or `l` is at its end with its target `Beneath` its home line. -/
theorem nearMeetsServed_half (O : Opn r α c e b b' l l' T) (ut : u ≤ T) (hu : r.Looks u l') (h : AtEnd r α c b' l' H u) (S : Split r α c b' H u) (hS : Snd w.1.col (plc r α c u) l') :
    (plc r α c u l = (b, H) ∧ Beneath b H (tgt r α c u l)) ∨ HalfWrong r α c b b' l l' H u :=
  (service_away O ut hu h S hS).imp id (wrong_of O ut)

/-- **An admitted run that reaches `NearMeetsServedAt`**: the run of `SevenLastHomeOutHalfAway.lean` from eight idle robots in a frame, with `l'` at its end and its half on `H = 0`, before the start is over.  (Not shown: that such a state follows a first last step and a homecoming.) -/
theorem nearMeetsServed_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) :
    ∃ (r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastHomeOutStuck.origin SevenLastHomeOutStuck.origin_cells) (σ : ℕ), AwayMet r σ ∧
      AtEnd r 1 0 (-(7 / 2)) 0 0 σ ∧ HalfHolds r 1 0 (-(7 / 2)) 0 σ ∧ NearMeetsServedAt r 1 0 (7 / 2) 7 0 0 σ := by
  obtain ⟨r, σ, M⟩ := awayMet_ex hδ hδ'
  have A := M.away
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 σ := ⟨M.duo, M.frame, M.opn⟩
  obtain ⟨g, k, q, C, F, ne⟩ := id M.split
  exact ⟨r, σ, M, A.home, ⟨g, k, q, C, F⟩, nearMeetsServed_at O le_rfl A.home A.view (nearMeetsServed_split M.duo M.split)⟩

/-! ## 3. How `l'` leaves its end, without a condition on the colours -/

/-- **The leaders are `Apart`, and `l'` leaves its end at its look at `v`**: straight up after a final view, or `Below` its line after a bad one. -/
def NearMeetsServedApart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (v : ℕ) : Prop :=
  Apart r α c l l' ∧ ((Snd w.1.col (plc r α c v) l' ∧ (tgt r α c (v + 1) l').1 = b' ∧ H < (tgt r α c (v + 1) l').2) ∨ (¬ Snd w.1.col (plc r α c v) l' ∧ Below b' H (tgt r α c (v + 1) l')))

/-- **How `l'` leaves its end**: at some `v` from `s` on before `x` it looks from its end, while its half holds `H`, and the state is `NearMeetsServedAt`, or the leaders are `Apart` as above. -/
def NearMeetsServedLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s x : ℕ) : Prop :=
  ∃ v, (s ≤ v ∧ v < x) ∧ r.Looks v l' ∧ (AtEnd r α c b' l' H v ∧ HalfHolds r α c b' H v) ∧
    ((Snd w.1.col (plc r α c v) l' ∧ NearMeetsServedAt r α c b l l' H v) ∨ NearMeetsServedApart r α c b' l l' H v)

/-- **`NearMeetsServedLeaves` is contained in `NearMeetsViewLeaves`** if some follower has the colour of `l`; the old one is stated for this case only. -/
theorem NearMeetsServedLeaves.viewLeaves {x : ℕ} (h : NearMeetsServedLeaves r α c b b' l l' H s x) (hl : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) :
    NearMeetsViewLeaves r α c b b' l l' H s x := by
  obtain ⟨v, h1, h2, h3, ⟨h4, h5⟩ | ⟨h4, -⟩⟩ := h
  · exact ⟨v, h1, h2, h3, h4, h5.served.2.symm.imp id fun k => ⟨k, h5.served.1⟩⟩
  · obtain ⟨f, f1, f2⟩ := hl
    exact absurd f2 (h4.2 f f1)

/-- **`l'` rests at its end and its half holds `H`: this stays so until `NearMeetsServedLeaves`**, for any colours.  Homecomings change nothing; final views, wherever `l` is, and bad views change nothing either, if the leaders are not `Apart`. -/
theorem nearMeetsServed_rests (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : AtEnd r α c b' l' H s) (S : HalfHolds r α c b' H s)
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) T₁ T) :
    ∀ x, s ≤ x → x ≤ T₁ → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsServedLeaves r α c b b' l l' H s x := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨g, k, q, C, F⟩ := S
  have key : ∀ x, s ≤ x → x ≤ T₁ → (AtEnd r α c b' l' H x ∧ Holds r α c H g k q x) ∨ NearMeetsServedLeaves r α c b b' l l' H s x := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => exact fun _ => .inl ⟨h, F⟩
    | succ x hx ih =>
      intro hx'
      rcases ih (by omega) with ⟨i1, i2⟩ | ⟨v, ⟨v1, v2⟩, hv⟩
      swap
      · exact .inr ⟨v, ⟨v1, by omega⟩, hv⟩
      have ben : Beneath b' H (plc r α c x l') := by rw [i1.1]; exact beneath_end b' H D.b0'
      have i3 := i2.next C O (by omega) ben.1
      rcases D.one x l' with ⟨β, -, -, e1, e2⟩ | ⟨hlk, -⟩
      · refine .inl ⟨?_, i3⟩
        unfold AtEnd
        rw [e1, e2, i1.1, i1.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      have E' := epochs_earlier hx' hE
      have en : plc r α c (x + 1) l' = (b', H) := by rw [(D.look hlk).2.1]; exact i1.1
      have ben' : Beneath b' H (plc r α c (x + 1) l') := by rw [en]; exact beneath_end b' H D.b0'
      have S : HalfHolds r α c b' H x := ⟨g, k, q, C, i2⟩
      by_cases hH : ∃ H, HomeX (plc r α c x) H
      · obtain ⟨H', hh⟩ := hH
        obtain rfl : H = H' := i2.1.1.symm.trans (hh.1 g (D.inner x C.foll.1))
        obtain ⟨a2, a3⟩ := look_home D hlk hh
        rw [i1.1] at a3
        have k2 : offs b' (tgt r α c (x + 1) l').1 = 0 := le_antisymm (a3.trans (offs_base D.b0').le) a2.1.1
        exact .inl ⟨⟨en, Prod.ext (offs_inj D.b0' (k2.trans (offs_base D.b0').symm)) (by rw [a2.2, k2]; ring)⟩, i3⟩
      by_cases hS : Snd w.1.col (plc r α c x) l'
      swap
      · have low := look_end O (by omega) hlk hH hS C.foll.1 i2.1.1 i1.1
        have K := low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, i3⟩ ben' low E'
        exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, S⟩, .inr ⟨⟨K.1.symm, fun f hf k => K.2 f hf (k.trans K.1.symm)⟩, .inr ⟨hS, low⟩⟩⟩
      by_cases hF : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c x) l' a) X
      swap
      · exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, S⟩, .inl ⟨hS, nearMeetsServed_at O (by omega) i1 hS hF⟩⟩
      obtain ⟨a, ha, X, hI⟩ := hF
      rcases nearMeetsServed_final O n8 hB hN hJ hlk i1 S (SevenLastHomeOld.in_of_snd D hS).1 ha hI E' with V | ⟨A, y1, y2⟩
      · exact .inl ⟨⟨en, V⟩, i3⟩
      rcases y2.lt_or_eq with y2 | y2
      · exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, S⟩, .inr ⟨A, .inl ⟨hS, y1, y2⟩⟩⟩
      · exact .inl ⟨⟨en, Prod.ext y1 y2.symm⟩, i3⟩
  exact fun x h1 h2 => (key x h1 h2).imp (fun h => ⟨h.1, g, k, q, C, h.2⟩) id

/-! ## 4. The residual of case B -/

/-- **What is left of `NearMeetsViewOut`**: the same, and whenever `l'` rests at its end while its half holds `H`, this stays so up to `T`, or until `NearMeetsServedLeaves`. -/
structure NearMeetsServedOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  view : NearMeetsViewOut r α c b b' l l' X t T
  rests : ∀ H s x, s ≤ x → x ≤ T → AtEnd r α c b' l' H s → HalfHolds r α c b' H s → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsServedLeaves r α c b b' l l' H s x

/-- `NearMeetsViewOut` up to `T₁` in a run that is open for `nearMeetsLeftLooks` more: `NearMeetsServedOut` up to `T₁`. -/
theorem nearMeetsServed_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsViewOut r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsServedOut r α c b b' l l' X t T₁ := by
  unfold nearMeetsLeftLooks at hE
  exact ⟨h, fun _ _ x h1 h2 h3 h4 => nearMeetsServed_rests O n8 hB hN hJ h3 h4 (epochs_fewer hE (Nat.le_add_left _ _)) x h1 h2⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsServedOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsServed_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsServedOut r α c b b' l l' X t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsView_over_or_out D n8 hF hB hN hJ K st first hE₁ hE₂ home home' R h).imp id fun h => nearMeetsServed_out_of O n8 hB hN hJ h hE₂

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsServedOut`, or `InLess` as it is. -/
def NearMeetsServedHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsServedOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsServedHome` is contained in `NearMeetsViewHome`.** -/
theorem NearMeetsServedHome.nearMeetsViewHome (h : NearMeetsServedHome r α c b b' l l' t T) : NearMeetsViewHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => h.view) id⟩

/-- `NearMeetsViewHome` up to `T₁` in a run that is open for `nearMeetsLeftLooks` more: `NearMeetsServedHome` up to `T₁`. -/
theorem nearMeetsServed_home_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsViewHome r α c b b' l l' t T₁)
    (hE : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsServedHome r α c b b' l l' t T₁ := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => nearMeetsServed_out_of O n8 hB hN hJ h hE) id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsServedHome` for one of the leaders. -/
theorem nearMeetsServed_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsServedHome r α c b b' l l' t T₁ ∨ NearMeetsServedHome r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsView_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂).imp id
    (.imp (fun h => nearMeetsServed_home_of O n8 hB hN hJ h hE₂) fun h => nearMeetsServed_home_of O.symm n8 hB.symm hN hJ h hE₂)

end SevenLastHomeOutMeetsServed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
