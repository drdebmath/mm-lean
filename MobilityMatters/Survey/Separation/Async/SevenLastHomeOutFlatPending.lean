module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatDeep

@[expose] public section

/-!
# Even teams, case B with both leaders home: a level team on the home line with tame pending followers is over in time

Hub task 8069, after 8048 (`SevenLastHomeOutFlatDeep.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatPending`: no item of the brief is done in full, and there is no counterexample.  Items (1) and (2) are cut to a smaller condition on one state; item (3) is not touched.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2` and both leaders are on the home line to this height.  8048 ends the start if every follower is at its target there.  `FlatPending` was left: some follower is *pending*, that is, not at its target.

## Results

1. **Tame pending followers** (`flatTame_settled`): the start is over in time if at most `n - 7` followers are pending and each of them has its target above `Z`, or the leader of its half is not at its own target (`FlatTame`).
2. **The smaller residual** (`over_or_flatLow`): from a `Strayed` state the start is over in time or reaches a `FlatLow` state.  `FlatLow` is a condition on one state: a `Homeline` that is not `FlatTame`, with the data that `FlatPending` had dropped (both leaders `FlatPosed`, the state `Slid` after the
   fall, the colours `FlatCrew`, all targets of followers in `(Z - 1/2, Z + 1/2]`).  It is contained in `FlatPending` (`FlatLow.pending`), and what it takes out is over in time by result 1.
3. **What is left of the natural case** (`FlatLow.natural`): if only the fallen robot `f` is pending, its target is **below** `Z` and the leader of its half is at its own target.  The other two kinds, a target of `f` above `Z` and a leader of its half with an old target, are over in time.
4. `over_or_flatLowRest` and `over_or_homeFlatLowRest` put `FlatLow` into the residuals `FlatDeepRest` and `HomeFlatDeepRest` of 8048.  As there, `FlatLowRest` is not a condition on the state at `t` alone: it asks for a later state, up to `T`, that is `FlatLow`.

## Why

* **Until a pending follower moves** (within one epoch) the run is a homecoming to `Z` (`FlatCome`) or a service on `Z` in order (`FlatRound`), but for the pending followers `Q` and for the leaders with targets below the home line.
* **After its move `f` is off `Z`, by at most `1/2`, for good.**  Three other followers rest on `Z` or on their rows under `Z`.  Then nobody reads a final phase, wherever the leaders are (`flatPending_no_final`).  A service could be read only on a level at which each of these three is on its way down to
  its row with a leader at its signal point; two of them would share a leader, so they would be one robot (`flatPending_no_service`).  This needs that `f` is above `Z`, or that the leader of its half is not inside its base and so not at the signal point of `f`.
* **So nobody has a good view** (`FlatMurky`), the followers keep their targets, and a leader without good views ends the start (`dark_over`, 7857).  If a leader with a target below the home line moves first, nobody has a good view either, as in 8048.

## Status

The names of hypotheses are those of 8048.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.  *Frame*: `hF`.
*Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, from the state to `T`.  *Eight*: `n8`, `n ≥ 8`.  *Team*: `h` or `tm`.  *Crew*: `K : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, followers of both colours and in both halves besides each robot).
*Few*: `few`, `|Q| + 7 ≤ n`.  *Marks*: `hM`, the robots of `M` are followers on `Z` or on their rows under `Z`.  *Shown*: `hc`, the colours shown for followers are colours of the team; *True*: `ht`, those of all followers but `i` are right.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatTame_settled`** | Open, Eight, Crew, Low, Sizes, Epochs (`halfWrongEpochs`); `L : Homeline` at `u`; `P`, `P'`: both leaders are `FlatPosed` at `u`; `band`: every target of a follower is more than `Z - 1/2` and at most `Z + 1/2`; `A : FlatTame` at `u` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatLow`** | Duo, Two, Frame, Low, Sizes, Epochs (`flatDeepEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatLow` at some `u` from `s` to `T`, where all robots of `F` but `f` have their old targets |
| **`FlatLow.pending`** | `FlatLow` at `u`, Eight; `fF`: `f ∈ F`; `old`: the other robots of `F` have their targets of `s`; `su`, `uT`: `s ≤ u ≤ T` | PROVED: containment in `FlatPending` |
| **`FlatLow.natural`** | `FlatLow` at `u`, Duo, Eight; `only`: every follower but `f` is at its target | PROVED: the target of `f` is below `Z`, and the leader of its half is at its target |
| `FlatLow.what` | `FlatLow` at `u`, Duo | PROVED: more than `n - 7` pending followers, or one with its target below `Z` whose leader is at its target |
| `over_or_flatLowRest` | Duo, Two, Frame, Low, Sizes, Epochs (`flatDeepEpochs`); `h : HalfWrong` at `t` | PROVED: over by `T`, or `FlatLowRest` at `t` up to `T` |
| `over_or_homeFlatLowRest` | Duo, Eight, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatLowRest` for one of the leaders |
| `FlatLowRest.old`; `FlatLowStep.flatDeepStep`; `HomeFlatLowRest.homeFlatDeepRest` | the smaller residual | PROVED: containment |
| `flatPending_no_final` | Two, Shown, True, Marks; `two`: at least two marks; `ff`, `f1`: a follower `f` above `Z - 1/2`; `ai`, `fa`, `ra`, `za`: a follower `a ≠ i` of the first colour at most at `Z + 1/2`; `di`, `fd`, `rd`, `zd`: a follower `d ≠ i` of the second colour at `Z - 5/2` or above `Z - 1/2` | PROVED, one view: no final phase |
| `flatPending_no_service` | Team, Two, Shown, Marks; `three`: at least three marks; `third`: there are only two leaders; `nz`: no base column is `0`; `low`: no leader is more than `1/10` above `Z`; `ff`, `f1`: a follower `f` above `Z - 1/2`; `side`: `f` is above `Z`, or below `Z` and the leader of its half is not inside its base | PROVED, one view: no service |
| `FlatMurky.ends` | `G : FlatMurky` at `s`, Open, Crew, Low, Sizes, Epochs (`darkEpochs`) | PROVED: contradiction with Open |
| `FlatMurky.next`; `FlatMurky.foll` | `FlatMurky` at `t`, Open, `ht`, Crew; for `foll` a follower `j` | PROVED, one event: `FlatMurky`, the marks keep their places; the target of `j` is kept |
| `FlatMurky.views` | `FlatMurky` at `t`, Duo, Crew, Team, Shown, True; `z`: no leader is outside | PROVED, one view: no service and no final phase |
| `FlatMurky.no_home`; `FlatMurky.blind` | `FlatMurky` at `t`, Duo, Crew; for `blind` a leader `p` (`hp`) | PROVED, one state: no homecoming; no good view of `p` |
| `FlatReady.murky` | `FlatReady` at `t`, Duo; `hl`: nobody looks; `h`: a robot of `Q` moves, or a leader on the home line with a target below it, whose half is on `Z`, at rest but for `Q` | PROVED, one event: `FlatMurky` |
| `FlatCome.ends` | `S : FlatCome` at `u`, Open, Eight, Crew, Few, Low, Sizes, Epochs (`halfWrongEpochs`); `some`: `Q` has a robot | PROVED: contradiction with Open |
| `FlatCome.next` | `FlatCome` at `t`, Duo, Crew, Few; `hne`: some leader is off its base column | PROVED, one event: `FlatCome`, or `FlatMurky` |
| `FlatCome.round` | `FlatCome` at `t`, Duo, Eight, Crew; `h`: all leaders on their base columns | PROVED, one state: `FlatRound` |
| `FlatRound.next` | `FlatRound` at `t`, Open, `ht`, Crew, Few | PROVED, one event: `FlatRound`, or `FlatMurky` |
| `FlatCome.ready`, `FlatRound.ready` | `FlatCome` or `FlatRound` at `t`, Duo, Crew, Few | PROVED, one state: `FlatReady` |
| `flatPending_svc` | `hf`: a follower `f`; `hI`: a service is read | PROVED, one view: `f` is on the level, on the row of the colour shown, or on its way down with a leader at its signal point |
| `flatPending_up` | `hC : Service.InOrder` under `H`; `hf`: a follower | PROVED, one state: its target is not above its place, or at most `1/4` above its row |
| `flatPending_lead` | Duo; `hp`: a leader; `hH`: no homecoming; `hS`: it has no good view | PROVED, one event: it goes on, or its new target is not further inwards (up to `2/5`) and not higher |
| `flatPending_off` | `hu`: the place is on `Z`; `hz`: the target is not; `g0`: `0 ≤ γ`; `hm`: the robot has moved | PROVED: place and target are on the same side of `Z` |
| `flatPending_at`, `flatPending_nz`; `flatPending_half`; `flatPending_col`; `flatPending_other` | Duo and a leader; also Crew; Duo and a follower; Duo and `h`: not in the half of `b` | PROVED: helpers |
| `flatPending_end_line`; `FlatRound.out`, `FlatRound.aim`; `FlatLow.symm` | `β ≠ 0`; `FlatRound`, Duo, a follower (for `aim` not in `Q`); `FlatLow` | PROVED: helpers |
| `FlatMurky`, `FlatWait`, `FlatReady`, `FlatCome`, `FlatRound`, `FlatTame`, `FlatLow`, `FlatLowRest`, `FlatLowStep`, `HomeFlatLowRest` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **The rest of item (1)**: only `f` is pending, its target is below `Z`, and the leader of its half is at its own target.  Then this leader can still come exactly to the signal point of `f`, and the places are again those of a service on `Z`.  Whether the start ends then is open, and so is whether such a
  state occurs in an admitted run.  A possible endless run in which both leaders break in turn and are stopped on rays of other followers was seen by hand only; it was not checked in the model.
* **The rest of item (2)**: any pending follower with its target below `Z` whose leader is at its own target, also next to other pending followers; and **more than `n - 7` pending followers** (two or more for `n = 8`), wherever their targets are.
* **Item (3)**: a `Homeline` with all followers at rest and a leader that is not `FlatPosed`.  At the first `Homeline` after a `Strayed` state both leaders are `FlatPosed` (`over_or_flatLow`); in general it is open.
* **Whether `FlatLow` is strictly smaller than `FlatPending`** in admitted runs: no run is given, so only the containment is proved, and that the difference is over in time.
* **All that 8048 lists as open outside `FlatPending`**, taken over: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; another depth (a target above the place, less than `1/2` below it, or `3/2` or more below it); a leader of its half with its colour; the leader `l` with
  a wrong target; which of these cases and which `Strayed` states occur; whether any of it occurs after a first last step of case B (7932); three or more colours; `HalfStuck`, the other alternative of `FlatLowStep`; and what 7940, 7962, 7988, 8011, 8032 and the files before them list.  So the correctness
  of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatPending

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown rank_ge gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt hold hold_in hold_out)
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat
open SevenLastHomeOutFlatRest
open SevenLastHomeOutFlatDeep

/-! ## 1. Views with a follower off the level -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' H Z v X : ℝ} {a d f i j k l l' : Fin n}
  {c : Fin n → Fin m} {M : Finset (Fin n)}

/-- **What a service view says of a follower**, whatever colour is shown for it. -/
theorem flatPending_svc (hf : Foll n (x f).1) (hI : InService n (palette col) (Shown x c v) X) :
    (x f).2 = X + v ∨ (x f).2 = X + v - ((rk (palette col) (c f) : ℝ) + 1 / 2) ∨ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧
      x p = sig n (palette col).card β (X + v) (x f).1 (rk (palette col) (c f)) ∧ X + v - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 ∧ (x f).2 < X + v := by
  rcases hI.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨β, hβ, ho, ⟨h3, h4⟩, q, hq, hw, h5⟩
  · have h1 : (x f).2 - v = X := h1
    exact .inl (by linarith)
  · have h1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h1
    exact .inr (.inl (by linarith))
  · obtain ⟨p, rfl⟩ := Shown.ex hq
    have h3 : X - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h3
    have h4 : (x f).2 - v < X := h4
    refine .inr (.inr ⟨β, p, ⟨hβ, hw⟩, ho, Prod.ext (by have := congrArg Prod.fst h5; exact this) ?_, by linarith, by linarith⟩)
    have h6 : (x p).2 - v = X - Real.sin (ang n (palette col).card β (x f).1 (rk (palette col) (c f))) / 3 := congrArg Prod.snd h5
    show (x p).2 = X + v - Real.sin (ang n (palette col).card β (x f).1 (rk (palette col) (c f))) / 3
    linarith

/-- **No service is read while a follower `f` is off the level `Z` by at most `1/2`**, if three followers `M` are on `Z` or on their rows under `Z`, no leader is more than `1/10` above `Z`, and `f` is above `Z` or the leader of its half is not inside its base. -/
theorem flatPending_no_service (h : Team x col e) (hκ : (palette col).card = 2) (hc : ∀ j, Foll n (x j).1 → c j ∈ palette col)
    (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (nz : ∀ β p, Leads x β p → β ≠ 0) (low : ∀ β p, Leads x β p → (x p).2 ≤ Z + 1 / 10)
    (three : 3 ≤ M.card) (hM : ∀ k ∈ M, Foll n (x k).1 ∧ ((x k).2 = Z ∨ (x k).2 = rowOf col Z k)) (ff : Foll n (x f).1) (f1 : Z - 1 / 2 < (x f).2)
    (side : Z < (x f).2 ∨ ((x f).2 < Z ∧ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧ 0 ≤ offs β (x p).1)) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have top : X + v ≤ Z + 1 / 10 + 1 / 3 := by
    obtain ⟨β, hβ⟩ := Team.base_ex n
    obtain ⟨p, hp⟩ := h.lead_ex hβ
    have h1 : X - 1 / 3 ≤ (x p).2 - v := SevenLastBadInside.reach_ge (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
    linarith [low β p hp]
  have hX : Z < X + v ∨ (X + v < Z ∧ Z - 1 / 2 < X + v) := by
    have rc := two_ranks hκ (hc f ff)
    rcases side with s | ⟨s, β, p, hp, op, o⟩
    · rcases flatPending_svc ff hI with h1 | h1 | ⟨-, -, -, -, -, -, h1⟩
      · exact .inl (by linarith)
      · rcases rc with rc | rc <;> rw [rc] at h1 <;> exact .inl (by linarith)
      · exact .inl (by linarith)
    · rcases flatPending_svc ff hI with h1 | h1 | ⟨β', p', hp', op', hs, -⟩
      · exact .inr ⟨by linarith, by linarith⟩
      · rcases rc with rc | rc <;> rw [rc] at h1 <;> exact .inl (by linarith)
      · exfalso
        obtain rfl := own_unique hp'.1 hp.1 (h.onCol ff) op' op
        obtain rfl := h.lead_one hp' hp
        exact absurd (sig_inside (nz _ _ hp) hp.1 h ff op (rk_pos (hc f ff)) (rk_le _ _) hs).1 (not_lt.2 o)
  have sent : ∀ k ∈ M, ∃ β p, Leads x β p ∧ Own β (x k).1 ∧ x p = sig n (palette col).card β (X + v) (x k).1 (rk (palette col) (c k)) := fun k hk => by
    obtain ⟨fk, zk⟩ := hM k hk
    rw [row_val] at zk
    have rc := two_ranks hκ (hc k fk)
    have rk' := two_ranks hκ (mem_palette col k)
    rcases flatPending_svc fk hI with h1 | h1 | ⟨β, p, h1, h2, h3, -⟩
    · exfalso
      rcases rk' with r | r <;> rw [r] at zk <;> rcases zk with zk | zk <;> rcases hX with hX | hX <;> linarith
    · exfalso
      rcases rc with q | q <;> rw [q] at h1 <;> rcases rk' with r | r <;> rw [r] at zk <;> rcases zk with zk | zk <;> rcases hX with hX | hX <;> linarith
    · exact ⟨β, p, h1, h2, h3⟩
  have same : ∀ k ∈ M, ∀ k' ∈ M, ∀ {β p p'}, Leads x β p → Leads x β p' → Own β (x k).1 → Own β (x k').1 → x p = sig n (palette col).card β (X + v) (x k).1 (rk (palette col) (c k)) →
      x p' = sig n (palette col).card β (X + v) (x k').1 (rk (palette col) (c k')) → k = k' := fun k hk k' hk' {β p p'} hp hp' o o' h1 h2 => by
    obtain rfl := h.lead_one hp hp'
    have g := (hM k hk).1
    have g' := (hM k' hk').1
    exact h.foll_inj g g' (SevenLowWide.sig_tells hp.1 (h.onCol g) o g (rk_pos (hc k g)) (rk_le _ _) (h.onCol g') o' g' (rk_pos (hc k' g')) (rk_le _ _) (congrArg Prod.fst (h1.symm.trans h2))).1
  obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < M.card from three)
  obtain ⟨β₁, p₁, a1, a2, a3⟩ := sent k₁ h1
  obtain ⟨β₂, p₂, b1, b2, b3⟩ := sent k₂ h2
  obtain ⟨β₃, p₃, c1, c2, c3⟩ := sent k₃ h3
  rcases third _ _ a1 with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rcases third _ _ b1 with ⟨eb, -⟩ | ⟨eb, -⟩ <;> rcases third _ _ c1 with ⟨ec, -⟩ | ⟨ec, -⟩ <;> subst ea eb ec
  · exact n1 (same _ h1 _ h2 a1 b1 a2 b2 a3 b3)
  · exact n1 (same _ h1 _ h2 a1 b1 a2 b2 a3 b3)
  · exact n2 (same _ h1 _ h3 a1 c1 a2 c2 a3 c3)
  · exact n3 (same _ h2 _ h3 b1 c1 b2 c2 b3 c3)
  · exact n3 (same _ h2 _ h3 b1 c1 b2 c2 b3 c3)
  · exact n2 (same _ h1 _ h3 a1 c1 a2 c2 a3 c3)
  · exact n1 (same _ h1 _ h2 a1 b1 a2 b2 a3 b3)
  · exact n1 (same _ h1 _ h2 a1 b1 a2 b2 a3 b3)

/-- **No final phase is read while a follower `f` is above `Z - 1/2`**, wherever the leaders are: two followers `M` are on `Z` or on their rows under `Z`, and besides the robot `i` that looks one of the first colour is at most `1/2` above `Z`, and one of the
second colour is on its row or above `Z - 1/2`. -/
theorem flatPending_no_final (hκ : (palette col).card = 2) (hc : ∀ j, Foll n (x j).1 → c j ∈ palette col) (ht : ∀ j, j ≠ i → Foll n (x j).1 → c j = col j)
    (two : 1 < M.card) (hM : ∀ k ∈ M, Foll n (x k).1 ∧ ((x k).2 = Z ∨ (x k).2 = rowOf col Z k)) (ff : Foll n (x f).1) (f1 : Z - 1 / 2 < (x f).2)
    (ai : a ≠ i) (fa : Foll n (x a).1) (ra : (rk (palette col) (col a) : ℝ) = 1) (za : (x a).2 ≤ Z + 1 / 2) (di : d ≠ i) (fd : Foll n (x d).1)
    (rd : (rk (palette col) (col d) : ℝ) = 2) (zd : (x d).2 = Z - 5 / 2 ∨ Z - 1 / 2 < (x d).2) : ¬ InFinal n (palette col) (Shown x c v) X := by
  intro hF
  have near : ∀ j, Foll n (x j).1 → |(x j).2 - v - (X - ((rk (palette col) (c j) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun j hj => (hF.1 _ (Shown.mem j) hj).1
  obtain ⟨k, hk, ki⟩ := Finset.exists_mem_ne two i
  obtain ⟨fk, zk⟩ := hM k hk
  have low : Z + 3 / 4 < X + v := by
    have h1 := (abs_le.1 (near f ff)).2
    rcases two_ranks hκ (hc f ff) with r | r <;> rw [r] at h1 <;> linarith
  have h2 := abs_le.1 (near k fk)
  have h3 := abs_le.1 (near a fa)
  have h4 := abs_le.1 (near d fd)
  rw [ht k ki fk] at h2
  rw [ht a ai fa, ra] at h3
  rw [ht d di fd, rd] at h4
  rw [row_val] at zk
  rcases zk with zk | zk
  swap
  · linarith [h2.1, h2.2]
  rcases two_ranks hκ (mem_palette col k) with r | r <;> rw [r] at h2
  · rcases zd with zd | zd <;> linarith [h2.1, h2.2, h4.1, h4.2]
  · have P := pat_of_final (V := fun j => j ≠ i ∧ Foll n (x j).1) hF fun j hj => ht j hj.1 hj.2
    have := P.one k a ⟨ki, fk⟩ ⟨ai, fa⟩ fk fa (by unfold gap; rw [row_val, r]; intro h; linarith [h2.1, h2.2, h3.1, h3.2]) (by unfold gap; rw [row_val, ra]; intro h; linarith [h2.1, h2.2, h3.1, h3.2])
    rw [this, ra] at r; norm_num at r

/-- **A target in an orderly state** is not above the place, or at most `1/4` above the row. -/
theorem flatPending_up (hC : Service.InOrder col x y H) (hf : Foll n (x j).1) : (y j).2 ≤ (x j).2 ∨ (y j).2 ≤ rowOf col H j + 1 / 4 := by
  rcases hC.1 with ⟨hS, -⟩ | hF
  · rcases (hS.foll j hf).2 with ⟨h1, -⟩ | ⟨-, h2, -⟩
    · exact .inl (by rw [h1])
    · exact .inl h2
  · obtain ⟨-, -, h2⟩ := hF.foll j hf
    have h2 := (abs_le.1 h2).2
    unfold gap at h2
    exact .inr (by linarith)

end static

/-! ## 2. After a pending follower has moved, or a leader has left the home line, nobody has a good view -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z β : ℝ} {M F Q L : Finset (Fin w.1.n)}

/-- **The state in which nobody has a good view.**  Three followers `M` or more rest on `Z` or on their rows; those of `Q` are less than `1/2` below or at most `1/2` above `Z`, place and target, and each is not below `Z` or the leader of its half is not inside its base.
Either some robot of `Q` is off `Z` for good, or all of `Q` are still on `Z` and some leader has left the home line downwards while its half is on `Z`. -/
structure FlatMurky (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (Q M : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  three : 3 ≤ M.card
  mark : ∀ k ∈ M, Fo r α c k ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k)
  pend : ∀ j ∈ Q, Fo r α c j ∧ Z - 1 / 2 < (plc r α c t j).2 ∧ Z - 1 / 2 < (tgt r α c t j).2
  side : ∀ j ∈ Q, (Z ≤ (plc r α c t j).2 ∧ Z ≤ (tgt r α c t j).2) ∨ ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c 0 j).1 ∧ 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1
  band : ∀ j, Fo r α c j → (Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2) ∧ (plc r α c t j).2 ≤ Z + 1 / 2 ∧ (tgt r α c t j).2 ≤ Z + 1 / 2
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ Z + 1 / 10 ∧ (tgt r α c t p).2 ≤ Z + 1 / 10
  two : ∀ i, ∃ d, d ≠ i ∧ (d ∈ Q ∨ d ∈ M) ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2
  why : (∃ f ∈ Q, (Z < (plc r α c t f).2 ∧ Z < (tgt r α c t f).2) ∨ ((plc r α c t f).2 < Z ∧ (tgt r α c t f).2 < Z)) ∨
    ((∀ j ∈ Q, (plc r α c t j).2 = Z ∧ (tgt r α c t j).2 ≠ Z) ∧ (∀ j, Fo r α c j → (plc r α c t j).2 ≤ Z ∧ (j ∉ Q → (tgt r α c t j).2 ≤ Z)) ∧
      ∃ β p, Leads (plc r α c t) β p ∧ FlatBelow β Z (plc r α c t p) ∧ FlatBelow β Z (tgt r α c t p) ∧
        ∀ j, Fo r α c j → Own β (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ (j ∉ Q → tgt r α c t j = plc r α c t j))

/-- A leader is the leader of its base at all times. -/
theorem flatPending_at (D : Duo r α c e b b' l l') (h : Leads (plc r α c s) β p) (t : ℕ) : Leads (plc r α c t) β p := by
  rcases D.third h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.lead t
  · exact D.lead' t

theorem flatPending_nz (D : Duo r α c e b b' l l') (h : Leads (plc r α c s) β p) : β ≠ 0 := by
  rcases D.third h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact D.b0
  · exact D.b0'

theorem flatPending_half (K : FlatCrew r α c b b' F) (D : Duo r α c e b b' l l') (h : Leads (plc r α c s) β p) (i : Fin w.1.n) : ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := by
  rcases D.third h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact K.half i
  · exact K.half' i

theorem FlatMurky.views (G : FlatMurky r α c Z Q M t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (tm : Team (plc r α c t) w.1.col e)
    (z : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) {d : Fin w.1.n → Fin w.1.m} {v X : ℝ}
    (hc : ∀ j, Foll w.1.n (plc r α c t j).1 → d j ∈ palette w.1.col) (ht : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → d j = w.1.col j) :
    ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X ∧ ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X := by
  have hκ := K.card
  have mk : ∀ k ∈ M, Foll w.1.n (plc r α c t k).1 ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k) := fun k hk => ⟨(D.inner t (G.mark k hk).1).foll, (G.mark k hk).2.2⟩
  obtain ⟨a, ai, a1, a2⟩ := K.one i
  obtain ⟨q, qi, q1, q2⟩ := G.two i
  have fq : Fo r α c q := q1.elim (fun h => (G.pend q h).1) fun h => (G.mark q h).1
  rcases G.why with ⟨f, fQ, hf⟩ | ⟨w1, w2, β, p, hp, B, -, half⟩
  · obtain ⟨ff, f1, -⟩ := G.pend f fQ
    constructor
    · refine flatPending_no_service (f := f) tm hκ hc (fun β p hp => D.third hp) (fun β p hp => flatPending_nz D hp) (fun β p hp => (G.lead β p hp).1) G.three mk (D.inner t ff).foll f1 ?_
      rcases hf with hf | hf
      · exact .inl hf.1
      · refine .inr ⟨hf.1, ?_⟩
        rcases G.side f fQ with h | ⟨β, p, h1, h2, h3, -⟩
        · linarith [h.1, hf.1]
        · exact ⟨β, p, h1, by rw [D.column t ff]; exact h2, h3⟩
    · refine flatPending_no_final (f := f) hκ hc ht (by have := G.three; omega) mk (D.inner t ff).foll f1 ai (D.inner t a1).foll a2 (G.band a a1).2.1 qi (D.inner t fq).foll q2 ?_
      rcases q1 with h | h
      · exact .inr (G.pend q h).2.1
      · rcases (G.mark q h).2.2 with h | h
        · exact .inr (by linarith)
        · exact .inl (by rw [h, row_val, q2]; ring)
  · obtain ⟨k, ki, k1, k2⟩ := flatPending_half K D hp i
    have fk := (D.inner t k1).foll
    have zq : (plc r α c t q).2 = Z ∨ (plc r α c t q).2 = Z - 5 / 2 := q1.elim (fun h => .inl (w1 q h).1) fun h => (G.mark q h).2.2.imp id fun h => by rw [h, row_val, q2]; ring
    constructor
    · exact flatDeep_service tm hc hp (flatPending_nz D hp) (le_antisymm (z β p hp) B.1.1) B fk (ht k ki fk) (half k k1 k2).1
    · intro hF
      exact flatDeep_pat hκ (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => ht j hj.1 hj.2) ⟨ki, fk⟩ fk (half k k1 k2).1 ⟨ai, (D.inner t a1).foll⟩ (D.inner t a1).foll a2
        (w2 a a1).1 ⟨qi, (D.inner t fq).foll⟩ (D.inner t fq).foll q2 zq

theorem FlatMurky.no_home (G : FlatMurky r α c Z Q M t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  rcases G.why with ⟨f, fQ, hf⟩ | ⟨-, -, β, p, hp, B, -, half⟩
  · obtain ⟨ff, f1, -⟩ := G.pend f fQ
    have e1 := h1 f (D.inner t ff)
    obtain ⟨k, hk⟩ : M.Nonempty := Finset.card_pos.1 (by have := G.three; omega)
    obtain ⟨k1, -, k2⟩ := G.mark k hk
    have e2 := h1 k (D.inner t k1)
    have := rank_ge w.1.col k
    rw [row_val] at k2
    rcases k2 with k2 | k2 <;> rcases hf with hf | hf <;> linarith [hf.1]
  · obtain ⟨k, -, k1, k2⟩ := flatPending_half K D hp p
    obtain rfl : Z = X := (half k k1 k2).1.symm.trans (h1 k (D.inner t k1))
    exact flatDeep_line (h2 β p hp) B

theorem FlatMurky.blind (G : FlatMurky r α c Z Q M t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  have z : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun z => SevenMixed.out_not_snd hq z (flatPending_nz D hq) p hS
  have tm := SevenLastMono.team_in D (z b l (D.lead t)) (z b' l' (D.lead' t))
  obtain ⟨d, hd, X, hX⟩ := snd_shown hS
  have hd' : ∀ j, Foll w.1.n (plc r α c t j).1 → d j = w.1.col j := fun j hj => hd j fun e' => tm.not_foll hp (e' ▸ hj)
  obtain ⟨h1, h2⟩ := G.views D K tm z (i := p) (d := d) (v := 0) (X := X) (fun j hj => by rw [hd' j hj]; exact mem_palette _ _) fun j _ hj => hd' j hj
  exact hX.elim h1 h2

/-- **The followers keep their targets.** -/
theorem FlatMurky.foll (G : FlatMurky r α c Z Q M t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : FlatCrew r α c b b' F) (hj : Fo r α c j) :
    tgt r α c (t + 1) j = tgt r α c t j ∧ ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) γ := by
  have D := O.duo
  rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, idle, eP, hT⟩
  · exact ⟨h2, γ, g0, g1, h1⟩
  refine ⟨?_, 0, le_rfl, zero_le_one, by rw [eP, idle, mix_self]⟩
  rw [idle]
  by_cases z : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0
  · have tm := SevenLastMono.team_in D (z b l (D.lead t)) (z b' l' (D.lead' t))
    rcases gate tm (O.no_wait ht) (G.no_home D K) (D.inner t hj).foll hT with h | ⟨d, hc, hd, X, hX⟩
    · exact h
    · obtain ⟨h1, h2⟩ := G.views D K tm z (i := j) (d := d) (v := (plc r α c t j).2) (X := X) (fun j _ => hc j) hd
      exact (hX.elim h1 h2).elim
  · push Not at z
    obtain ⟨β, q, hq, z⟩ := z
    exact SevenLastMono.out_stay O ht (D.inner t hj) hT hq z

/-- **One event of a leader without a good view**: it goes on, or its new target is not inside, not further inwards and not higher. -/
theorem flatPending_lead (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hS : ¬ Snd w.1.col (plc r α c t) p) :
    (∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) p = partWay (plc r α c t p) (tgt r α c t p) γ ∧ tgt r α c (t + 1) p = tgt r α c t p) ∨
      (r.Looks t p ∧ plc r α c (t + 1) p = plc r α c t p ∧ min (2 / 5) (offs β (plc r α c t p).1) ≤ offs β (tgt r α c (t + 1) p).1 ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2) := by
  rcases D.one t p with h | ⟨hl, -, eP, -⟩
  · exact .inl h
  refine .inr ⟨hl, by rw [eP], ?_⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.symm.bad_mono hl ⟨hH, hS⟩
  · exact D.bad_mono hl ⟨hH, hS⟩

/-- A robot that starts on `Z` for a target off `Z` is off `Z` on the side of its target as soon as it has moved. -/
theorem flatPending_off {u z : ℝ × ℝ} {γ : ℝ} (hu : u.2 = Z) (hz : z.2 ≠ Z) (g0 : 0 ≤ γ) (hm : partWay u z γ ≠ u) :
    (Z < (partWay u z γ).2 ∧ Z < z.2) ∨ ((partWay u z γ).2 < Z ∧ z.2 < Z) := by
  have g : 0 < γ := g0.lt_of_ne fun h => hm (by rw [← h]; unfold partWay; ext <;> simp)
  have e1 : (partWay u z γ).2 = u.2 + γ * (z.2 - u.2) := rfl
  rw [e1, hu]
  rcases lt_or_gt_of_ne hz with h | h
  · exact .inr ⟨by nlinarith, h⟩
  · exact .inl ⟨by nlinarith, h⟩

/-- **One event keeps this state.** -/
theorem FlatMurky.next (G : FlatMurky r α c Z Q M t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : FlatCrew r α c b b' F) :
    FlatMurky r α c Z Q M (t + 1) ∧ ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  have hH := G.no_home D K
  have F1 := fun {j} hj => G.foll O ht K (j := j) hj
  have L1 := fun {β p} (hp : Leads (plc r α c t) β p) => flatPending_lead D hp hH (G.blind D K hp)
  have rest : ∀ j, Fo r α c j → tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj h => by
    obtain ⟨-, γ, -, -, h1⟩ := F1 hj
    rw [h1, h, mix_self]
  have hgt : ∀ (u z : ℝ × ℝ) (γ : ℝ), (partWay u z γ).2 = u.2 + γ * (z.2 - u.2) := fun _ _ _ => rfl
  refine ⟨⟨G.three, fun k hk => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun β p hp => ?_, G.two, ?_⟩, fun k hk => rest k (G.mark k hk).1 (G.mark k hk).2.1⟩
  · obtain ⟨k1, k2, k3⟩ := G.mark k hk
    rw [(F1 k1).1, rest k k1 k2]; exact ⟨k1, k2, k3⟩
  · obtain ⟨j1, j2, j3⟩ := G.pend j hj
    obtain ⟨h1, γ, g0, g1, h2⟩ := F1 j1
    rw [h1, h2, hgt]; exact ⟨j1, mix_gt g0 g1 j2 j3, j3⟩
  · obtain ⟨j1, -, -⟩ := G.pend j hj
    obtain ⟨h1, γ, g0, g1, h2⟩ := F1 j1
    rcases G.side j hj with ⟨a1, a2⟩ | ⟨β, p, hp, o, o1, o2⟩
    · left; rw [h1, h2, hgt]; exact ⟨mix_ge g0 g1 a1 a2, a2⟩
    · refine .inr ⟨β, p, flatPending_at D hp _, o, ?_⟩
      rcases L1 hp with ⟨γ, g0, g1, h3, h4⟩ | ⟨-, h3, h4, -⟩
      · rw [h3, h4]
        refine ⟨?_, o2⟩
        show 0 ≤ offs β ((plc r α c t p).1 + γ * ((tgt r α c t p).1 - (plc r α c t p).1))
        rw [offs_mix (flatPending_nz D hp)]; exact mix_ge g0 g1 o1 o2
      · rw [h3]; exact ⟨o1, (le_min (by norm_num) o1).trans h4⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := G.band j hj
    obtain ⟨h1, γ, g0, g1, h2⟩ := F1 hj
    rw [h1, h2, hgt]
    exact ⟨⟨mix_ge g0 g1 a1 a2, a2⟩, SevenLastInside.mix_le g0 g1 a3 a4, a4⟩
  · have hp := flatPending_at D hp t
    obtain ⟨a1, a2⟩ := G.lead β p hp
    rcases L1 hp with ⟨γ, g0, g1, h3, h4⟩ | ⟨-, h3, -, h4⟩
    · rw [h3, h4, hgt]; exact ⟨SevenLastInside.mix_le g0 g1 a1 a2, a2⟩
    · rw [h3]; exact ⟨a1, h4.trans a1⟩
  · rcases G.why with ⟨f, fQ, hf⟩ | ⟨w1, w2, β, p, hp, B1, B2, half⟩
    · left
      obtain ⟨h1, γ, g0, g1, h2⟩ := F1 (G.pend f fQ).1
      refine ⟨f, fQ, ?_⟩
      rw [h1, h2, hgt]
      rcases hf with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact .inl ⟨mix_gt g0 g1 a1 a2, a2⟩
      · refine .inr ⟨?_, a2⟩
        have := mix_gt (L := 0) g0 g1 (u := Z - (plc r α c t f).2) (v := Z - (tgt r α c t f).2) (by linarith) (by linarith)
        linarith
    by_cases mv : ∃ q ∈ Q, plc r α c (t + 1) q ≠ plc r α c t q
    · left
      obtain ⟨q, hq, m1⟩ := mv
      obtain ⟨h1, γ, g0, g1, h2⟩ := F1 (G.pend q hq).1
      refine ⟨q, hq, ?_⟩
      rw [h2] at m1
      rw [h1, h2]; exact flatPending_off (w1 q hq).1 (w1 q hq).2 g0 m1
    right
    push Not at mv
    refine ⟨fun j hj => by rw [mv j hj, (F1 (G.pend j hj).1).1]; exact w1 j hj, fun j hj => ?_, β, p, flatPending_at D hp _, ?_, ?_, fun j hj oj => ?_⟩
    · by_cases h : j ∈ Q
      · exact ⟨by rw [mv j h]; exact (w2 j hj).1, fun h' => absurd h h'⟩
      · obtain ⟨h1, γ, g0, g1, h2⟩ := F1 hj
        obtain ⟨a1, a2⟩ := w2 j hj
        rw [h1, h2, hgt]
        exact ⟨SevenLastInside.mix_le g0 g1 a1 (a2 h), a2⟩
    · rcases L1 hp with ⟨γ, g0, g1, h3, -⟩ | ⟨-, h3, -⟩
      · rw [h3]; exact flatDeep_mix (flatPending_nz D hp) B1 B2 g0 g1
      · rw [h3]; exact B1
    · rcases L1 hp with ⟨γ, g0, g1, -, h4⟩ | ⟨hl, -⟩
      · rw [h4]; exact B2
      · have hS := G.blind D K hp
        obtain ⟨k, -, k1, k2⟩ := flatPending_half K D hp p
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact flatDeep_fall O.symm ht hl hH hS k1 (half k k1 k2).1 B1
        · exact flatDeep_fall O ht hl hH hS k1 (half k k1 k2).1 B1
    · obtain ⟨a1, a2⟩ := half j hj oj
      by_cases h : j ∈ Q
      · exact ⟨by rw [mv j h]; exact a1, fun h' => absurd h h'⟩
      · have := rest j hj (a2 h)
        rw [(F1 hj).1, this]; exact ⟨a1, a2⟩

/-- **From then on the start is over in time.** -/
theorem FlatMurky.ends (G : FlatMurky r α c Z Q M s) (O : Opn r α c e b b' l l' T) (K : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨k, hk⟩ : M.Nonempty := Finset.card_pos.1 (by have := G.three; omega)
  have key : ∀ τ, s ≤ τ → τ ≤ T → FlatMurky r α c Z Q M τ ∧ plc r α c τ k = plc r α c s k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨G, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨G', h1⟩ := ih (by omega)
      obtain ⟨G'', h2⟩ := G'.next O (by omega) K
      exact ⟨G'', (h2 k hk).trans h1⟩
  have dk : Dark r α c l' (Z - 3) (plc r α c s k).2 k s T :=
    ⟨fun τ h1 h2 => (key τ h1 h2).1.no_home D K, fun τ h1 h2 => (key τ h1 h2).1.blind D K (D.lead' τ), fun τ h1 h2 i hi => ((key τ h1 h2).1.band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => by obtain ⟨G', h3⟩ := key τ h1 h2; exact ⟨by rw [h3], by rw [(G'.mark k hk).2.1, h3]⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ (G.mark k hk).1 dk (by
    rw [K.card]
    obtain ⟨h5, h7⟩ := G.lead b' l' (D.lead' s)
    have h6 := hB.1
    push_cast
    constructor <;> linarith) hE
  exact O.opn u' hu h3

/-! ## 3. Before it: a homecoming, or a service on `Z`, with followers that wait on `Z` -/

/-- **The pending followers `Q` are still on `Z`**, each with a target off `Z`, less than `1/2` below or at most `1/2` above it. -/
def FlatWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (Q : Finset (Fin w.1.n)) (t : ℕ) : Prop :=
  ∀ j ∈ Q, Fo r α c j ∧ (plc r α c t j).2 = Z ∧ (tgt r α c t j).2 ≠ Z ∧ Z - 1 / 2 < (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ Z + 1 / 2

/-- **What a homecoming and a service have in common** while `Q` waits. -/
structure FlatReady (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (Q M : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  three : 3 ≤ M.card
  mark : ∀ k ∈ M, Fo r α c k ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k)
  wait : FlatWait r α c Z Q t
  side : ∀ j ∈ Q, Z < (tgt r α c t j).2 ∨ ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c 0 j).1 ∧ SevenMixed.Line β Z (plc r α c t p) ∧ FlatBelow β Z (tgt r α c t p)
  band : ∀ j, Fo r α c j → (Z - 3 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ Z) ∧ (j ∉ Q → Z - 3 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ Z)
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ Z + 1 / 10 ∧ (tgt r α c t p).2 ≤ Z + 1 / 10
  two : ∀ i, ∃ d, d ≠ i ∧ (d ∈ Q ∨ d ∈ M) ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2

/-- **The first move of a pending follower, or of a leader with a target below the home line whose half is on `Z`**, leads to `FlatMurky`. -/
theorem FlatReady.murky (R : FlatReady r α c Z Q M t) (D : Duo r α c e b b' l l') (hl : ¬ ∃ i, r.Looks t i)
    (h : (∃ q ∈ Q, plc r α c (t + 1) q ≠ plc r α c t q) ∨ ∃ β p, Leads (plc r α c t) β p ∧ SevenMixed.Line β Z (plc r α c t p) ∧ FlatBelow β Z (tgt r α c t p) ∧ plc r α c (t + 1) p ≠ plc r α c t p ∧
      ∀ j, Fo r α c j → Own β (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ (j ∉ Q → tgt r α c t j = plc r α c t j)) : FlatMurky r α c Z Q M (t + 1) := by
  obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
  have hgt : ∀ (u z : ℝ × ℝ) (γ : ℝ), (partWay u z γ).2 = u.2 + γ * (z.2 - u.2) := fun _ _ _ => rfl
  have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
  refine ⟨R.three, fun k hk => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun β p hp => ?_, R.two, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := R.mark k hk
    rw [h2 k, rest k k2]; exact ⟨k1, k2, k3⟩
  · obtain ⟨j1, j2, -, j3, -⟩ := R.wait j hj
    rw [h2 j, h1 j, hgt]; exact ⟨j1, mix_gt (hγ j).1 (hγ j).2 (by linarith) j3, j3⟩
  · obtain ⟨j1, j2, -⟩ := R.wait j hj
    rcases R.side j hj with a | ⟨β, p, hp, o, a, B⟩
    · left; rw [h2 j, h1 j, hgt]; exact ⟨mix_ge (hγ j).1 (hγ j).2 j2.ge a.le, a.le⟩
    · refine .inr ⟨β, p, flatPending_at D hp _, o, ?_⟩
      rw [h2 p, h1 p]
      refine ⟨?_, B.1.1⟩
      show 0 ≤ offs β ((plc r α c t p).1 + γ p * ((tgt r α c t p).1 - (plc r α c t p).1))
      rw [offs_mix (flatPending_nz D hp)]; exact mix_ge (hγ p).1 (hγ p).2 a.1.1 B.1.1
  · obtain ⟨⟨a1, a2⟩, a3⟩ := R.band j hj
    have a4 : Z - 3 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ Z + 1 / 2 := by
      by_cases h : j ∈ Q
      · obtain ⟨-, -, -, j3, j4⟩ := R.wait j h
        exact ⟨by linarith, j4⟩
      · exact ⟨(a3 h).1, by linarith [(a3 h).2]⟩
    rw [h2 j, h1 j, hgt]
    exact ⟨⟨mix_ge (hγ j).1 (hγ j).2 a1 a4.1, a4.1⟩, SevenLastInside.mix_le (hγ j).1 (hγ j).2 (by linarith) a4.2, a4.2⟩
  · obtain ⟨a1, a2⟩ := R.lead β p (flatPending_at D hp t)
    rw [h2 p, h1 p, hgt]; exact ⟨SevenLastInside.mix_le (hγ p).1 (hγ p).2 a1 a2, a2⟩
  · by_cases mv : ∃ q ∈ Q, plc r α c (t + 1) q ≠ plc r α c t q
    · left
      obtain ⟨q, hq, m1⟩ := mv
      obtain ⟨-, q1, q2, -⟩ := R.wait q hq
      refine ⟨q, hq, ?_⟩
      rw [h1 q] at m1
      rw [h2 q, h1 q]; exact flatPending_off q1 q2 (hγ q).1 m1
    right
    obtain ⟨β, p, hp, a1, a2, a3, half⟩ := h.resolve_left mv
    push Not at mv
    refine ⟨fun j hj => ?_, fun j hj => ?_, β, p, flatPending_at D hp _, ?_, by rw [h2 p]; exact a2, fun j hj oj => ?_⟩
    · obtain ⟨-, q1, q2, -⟩ := R.wait j hj
      rw [mv j hj, h2 j]; exact ⟨q1, q2⟩
    · obtain ⟨⟨-, a2⟩, a3⟩ := R.band j hj
      by_cases h : j ∈ Q
      · exact ⟨by rw [mv j h]; exact a2, fun h' => absurd h h'⟩
      · rw [h2 j, h1 j, hgt]
        exact ⟨SevenLastInside.mix_le (hγ j).1 (hγ j).2 a2 (a3 h).2, fun _ => (a3 h).2⟩
    · rcases flatDeep_leave (flatPending_nz D hp) a1 a2 (hγ p).1 (hγ p).2 with m | m
      · exact absurd ((h1 p).trans m) a3
      · rwa [h1 p]
    · obtain ⟨a1, a2⟩ := half j hj oj
      by_cases h : j ∈ Q
      · exact ⟨by rw [mv j h]; exact a1, fun h' => absurd h h'⟩
      · rw [h2 j, rest j (a2 h)]; exact ⟨a1, a2⟩

/-- **A homecoming to `Z` while `Q` waits**: every leader is on the home line and goes home, or it has a target below the line. -/
structure FlatCome (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (Q : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c t j).2 = Z ∧ (j ∉ Q → tgt r α c t j = plc r α c t j)
  wait : FlatWait r α c Z Q t
  side : ∀ j ∈ Q, Z < (tgt r α c t j).2 ∨ ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c 0 j).1 ∧ FlatBelow β Z (tgt r α c t p)
  lead : ∀ β p, Leads (plc r α c t) β p → SevenMixed.Line β Z (plc r α c t p) ∧
    ((SevenMixed.Line β Z (tgt r α c t p) ∧ offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1) ∨ FlatBelow β Z (tgt r α c t p))

theorem FlatCome.ready (S : FlatCome r α c Z Q t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (few : Q.card + 7 ≤ w.1.n) : ∃ M, FlatReady r α c Z Q M t := by
  refine ⟨Finset.univ.filter fun j => Fo r α c j ∧ j ∉ Q, ?_, fun k hk => ?_, S.wait, fun j hj => ?_, fun j hj => ?_, fun β p hp => ?_, fun i => ?_⟩
  · have h1 : (Finset.univ : Finset (Fin w.1.n)) \ ({l, l'} ∪ Q) ⊆ Finset.univ.filter fun j => Fo r α c j ∧ j ∉ Q := fun j hj => by
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      have := flatDeep_kinds D j
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, by tauto, by tauto⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.le_card_sdiff ({l, l'} ∪ Q) (Finset.univ : Finset (Fin w.1.n))
    have h4 := Finset.card_union_le ({l, l'} : Finset (Fin w.1.n)) Q
    have h5 : ({l, l'} : Finset (Fin w.1.n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  · obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hk
    exact ⟨k1, (S.foll k k1).2 k2, .inl (S.foll k k1).1⟩
  · exact (S.side j hj).imp id fun ⟨β, p, hp, o, B⟩ => ⟨β, p, hp, o, (S.lead β p hp).1, B⟩
  · obtain ⟨a1, a2⟩ := S.foll j hj
    refine ⟨⟨by linarith, a1.le⟩, fun h => ?_⟩
    rw [a2 h]; exact ⟨by linarith, a1.le⟩
  · obtain ⟨a1, a2⟩ := S.lead β p hp
    have up : ∀ {z : ℝ × ℝ}, SevenMixed.Line β Z z → z.2 ≤ Z + 1 / 10 := fun L => by linarith [L.1.2, L.2]
    exact ⟨up a1, a2.elim (fun h => up h.1) fun h => h.2⟩
  · obtain ⟨d, d1, d2, d3⟩ := K.two i
    refine ⟨d, d1, ?_, d3⟩
    by_cases h : d ∈ Q
    · exact .inl h
    · exact .inr (Finset.mem_filter.2 ⟨Finset.mem_univ d, d2, h⟩)

/-- **A service on `Z` in order, but for the pending followers `Q` and the leaders of `L`**: these are at their ends with targets below the home line, and their halves are on `Z`. -/
structure FlatRound (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Z : ℝ) (Q L : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (hold (Q ∪ L) (plc r α c t) (tgt r α c t)) Z
  wait : FlatWait r α c Z Q t
  side : ∀ j ∈ Q, Z < (tgt r α c t j).2 ∨ ∃ β p, p ∈ L ∧ Leads (plc r α c t) β p ∧ Own β (plc r α c 0 j).1
  only : ∀ p ∈ L, ∃ β, Leads (plc r α c t) β p
  lead : ∀ β p, Leads (plc r α c t) β p → p ∈ L → (plc r α c t p = (β, Z) ∧ FlatBelow β Z (tgt r α c t p)) ∧
    ∀ j, Fo r α c j → Own β (plc r α c 0 j).1 → (plc r α c t j).2 = Z ∧ (j ∉ Q → tgt r α c t j = plc r α c t j)

theorem flatPending_end_line (hβ : β ≠ 0) : SevenMixed.Line β Z (β, Z) := by
  have o := offs_base hβ
  exact ⟨by simp only [o]; norm_num, by simp only [o]; ring⟩

theorem FlatRound.out (S : FlatRound r α c e Z Q L t) (D : Duo r α c e b b' l l') (hj : Fo r α c j) : j ∉ L := fun h => by
  obtain ⟨β, h1, h2⟩ := S.only j h
  exact D.inner t hj β h1 h2

theorem FlatRound.aim (S : FlatRound r α c e Z Q L t) (D : Duo r α c e b b' l l') (hj : Fo r α c j) (h : j ∉ Q) : hold (Q ∪ L) (plc r α c t) (tgt r α c t) j = tgt r α c t j :=
  hold_out fun h' => (Finset.mem_union.1 h').elim h (S.out D hj)

theorem FlatRound.ready (S : FlatRound r α c e Z Q L t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (few : Q.card + 7 ≤ w.1.n) : ∃ M, FlatReady r α c Z Q M t := by
  have mem : ∀ k, k ∉ Q → Inner w.1.n (plc r α c t k).1 → hold (Q ∪ L) (plc r α c t) (tgt r α c t) k = plc r α c t k → ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k) →
      k ∈ Finset.univ.filter fun k => Fo r α c k ∧ k ∉ Q ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k) := fun k h1 h2 h3 h4 => by
    have fk : Fo r α c k := D.inner 0 h2
    rw [S.aim D fk h1] at h3
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, fk, h1, h3, h4⟩
  refine ⟨Finset.univ.filter fun k => Fo r α c k ∧ k ∉ Q ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k), ?_, fun k hk => ?_, S.wait, fun j hj => ?_,
    fun j hj => ?_, fun β p hp => ?_, fun i => ?_⟩
  · obtain ⟨M₁, m1, h1⟩ := marks_two S.tm D.even S.order (D.lead t) (D.lead' t) D.ne Q (by omega)
    obtain ⟨k, hk⟩ : M₁.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨M₂, m2, h2⟩ := marks_two S.tm D.even S.order (D.lead t) (D.lead' t) D.ne (insert k Q) (by have := Finset.card_insert_le k Q; omega)
    have h3 : insert k M₂ ⊆ Finset.univ.filter fun k => Fo r α c k ∧ k ∉ Q ∧ tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = Z ∨ (plc r α c t k).2 = rowOf w.1.col Z k) := fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨a1, a2, a3, a4⟩ := h1 j hk
        exact mem j a1 a2 a3 a4
      · obtain ⟨a1, a2, a3, a4⟩ := h2 j hj
        exact mem j (fun h => a1 (Finset.mem_insert_of_mem h)) a2 a3 a4
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem fun h => (h2 k h).1 (Finset.mem_insert_self _ _)] at h4
    omega
  · obtain ⟨-, k1, -, k2, k3⟩ := Finset.mem_filter.1 hk
    exact ⟨k1, k2, k3⟩
  · refine (S.side j hj).imp id fun ⟨β, p, pL, hp, o⟩ => ⟨β, p, hp, o, ?_, (S.lead β p hp pL).1.2⟩
    rw [(S.lead β p hp pL).1.1]; exact flatPending_end_line (flatPending_nz D hp)
  · have a1 := floor_of_order S.order (D.inner t hj).foll
    have a2 := flatDeep_top S.order (D.inner t hj).foll
    rw [row_val] at a1
    have a3 : (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ 2 := by rcases two_ranks K.card (mem_palette w.1.col j) with h | h <;> linarith
    refine ⟨⟨by linarith [a1.1], a2.1⟩, fun h => ?_⟩
    rw [S.aim D hj h] at a1 a2
    exact ⟨by linarith [a1.2], a2.2⟩
  · have kp := kept_of_order S.tm S.order hp (flatPending_nz D hp)
    have k1 := kp.start.1
    have k2 := (kept_end kp).1
    refine ⟨by linarith, ?_⟩
    by_cases pL : p ∈ L
    · exact (S.lead β p hp pL).1.2.2
    · have pQ : p ∉ Q := fun h => D.inner t (S.wait p h).1 β hp.1 hp.2
      rw [hold_out fun h => (Finset.mem_union.1 h).elim pQ pL] at k2
      linarith
  · obtain ⟨M₁, m1, h1⟩ := marks_two S.tm D.even S.order (D.lead t) (D.lead' t) D.ne F K.few
    obtain ⟨d, hd, di⟩ := Finset.exists_mem_ne (show 1 < M₁.card from m1) i
    obtain ⟨a1, a2, a3, a4⟩ := h1 d hd
    refine ⟨d, di, ?_, K.out d a1 (D.inner 0 a2)⟩
    by_cases h : d ∈ Q
    · exact .inl h
    · exact .inr (mem d h a2 a3 a4)

/-- **When both leaders are at their ends the homecoming is a service on `Z`.** -/
theorem FlatCome.round (S : FlatCome r α c Z Q t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (K : FlatCrew r α c b b' F) (h : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) :
    ∃ L, FlatRound r α c e Z Q L t := by
  have E : ∀ β p, Leads (plc r α c t) β p → plc r α c t p = (β, Z) := fun β p hp => flatDeep_end (flatPending_nz D hp) (S.lead β p hp).1 (h β p hp)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [h _ _ (D.lead t), offs_base D.b0]) (by rw [h _ _ (D.lead' t), offs_base D.b0'])
  have od : Service.InOrder w.1.col (plc r α c t) (plc r α c t) Z := by
    refine flatDeep_start tm D.even n8 (fun j hj => (S.foll j (D.inner 0 (inner_of tm hj))).1) E ?_
    obtain ⟨a, -, a1, a2⟩ := K.one l
    obtain ⟨d, -, d1, d2⟩ := K.two l
    exact ⟨a, d, (D.inner t a1).foll, (D.inner t d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩
  have memL : ∀ {p}, p ∈ (Finset.univ.filter fun p => ∃ β, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p)) ↔ ∃ β, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p) := by simp
  refine ⟨Finset.univ.filter fun p => ∃ β, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p), tm, ?_, S.wait, fun j hj => ?_, fun p hp => (memL.1 hp).imp fun _ h => h.1, fun β p hp pL => ?_⟩
  · rwa [show hold (Q ∪ Finset.univ.filter fun p => ∃ β, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p)) (plc r α c t) (tgt r α c t) = plc r α c t from ?_]
    funext j
    by_cases hj : j ∈ Q ∪ Finset.univ.filter fun p => ∃ β, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p)
    · exact hold_in hj
    rw [hold_out hj]
    rw [Finset.mem_union, not_or, memL] at hj
    have lead : ∀ {β}, Leads (plc r α c t) β j → tgt r α c t j = plc r α c t j := fun {β} hp => by
      have hb := flatPending_nz D hp
      obtain ⟨-, ⟨h1, h2⟩ | h1⟩ := S.lead β j hp
      · rw [E β j hp] at h2 ⊢
        exact flatDeep_end hb h1 (offs_inj hb ((le_antisymm (h2.trans (offs_base hb).le) h1.1.1).trans (offs_base hb).symm))
      · exact absurd ⟨β, hp, h1⟩ hj.2
    rcases flatDeep_kinds D j with h3 | rfl | rfl
    · exact (S.foll j h3).2 hj.1
    · exact lead (D.lead t)
    · exact lead (D.lead' t)
  · exact (S.side j hj).imp id fun ⟨β, p, hp, o, B⟩ => ⟨β, p, memL.2 ⟨β, hp, B⟩, hp, o⟩
  · obtain ⟨β', hp', B⟩ := memL.1 pL
    obtain rfl := tm.lead_base hp hp'
    exact ⟨⟨E _ p hp, B⟩, fun j hj _ => S.foll j hj⟩

/-- **One event of the service**: it goes on, or a robot of `Q` or `L` has moved. -/
theorem FlatRound.next (S : FlatRound r α c e Z Q L t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : FlatCrew r α c b b' F) (few : Q.card + 7 ≤ w.1.n) :
    FlatRound r α c e Z Q L (t + 1) ∨ ∃ M, FlatMurky r α c Z Q M (t + 1) := by
  have D := O.duo
  have line : ∀ {β p}, Leads (plc r α c t) β p → p ∈ L → SevenMixed.Line β Z (plc r α c t p) := fun hp pL => by
    rw [(S.lead _ _ hp pL).1.1]; exact flatPending_end_line (flatPending_nz D hp)
  by_cases hl : ∃ i, r.Looks t i
  · left
    obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have nQ : ∀ {q}, q ∈ Q → q ≠ i := fun hq h => (S.wait _ hq).2.2.1 (by rw [h, idle, ← h]; exact (S.wait _ hq).2.1)
    have nL : ∀ {q}, q ∈ L → q ≠ i := fun {q} hq h => by
      obtain ⟨β, hp⟩ := S.only q hq
      have B := (S.lead β q hp hq).1.2
      rw [h, idle, ← h] at B
      exact flatDeep_line (line hp hq) B
    have hi' : i ∉ Q ∪ L := fun h => (Finset.mem_union.1 h).elim (fun h => nQ h rfl) fun h => nL h rfl
    refine ⟨by rw [eP]; exact S.tm, ?_, fun j hj => by rw [eP, tgt_keep D hi (nQ hj)]; exact S.wait j hj, fun j hj => by rw [eP, tgt_keep D hi (nQ hj)]; exact S.side j hj, by rw [eP]; exact S.only, fun β p hp pL => ?_⟩
    · have h1 := order_look S.tm S.order (i := i) (by rw [hold_out hi']; exact idle) hT
      have h2 : hold (Q ∪ L) (plc r α c t) (tgt r α c (t + 1)) = Function.update (hold (Q ∪ L) (plc r α c t) (tgt r α c t)) i (tgt r α c (t + 1) i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, hold_out hi']
        · rw [Function.update_of_ne hj]
          by_cases hf : j ∈ Q ∪ L
          · rw [hold_in hf, hold_in hf]
          · rw [hold_out hf, hold_out hf, tgt_keep D hi hj]
      rw [eP, h2]
      exact h1
    · rw [eP] at hp
      obtain ⟨a1, H1⟩ := S.lead β p hp pL
      rw [eP, tgt_keep D hi (nL pL)]
      refine ⟨a1, fun j hj oj => ⟨(H1 j hj oj).1, fun h => ?_⟩⟩
      by_cases ji : j = i
      · subst ji
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact flatDeep_half O.symm ht K.card K.symm S.tm S.order a1.1 (fun j hj oj => (H1 j hj oj).1) hj oj hi
        · exact flatDeep_half O ht K.card K S.tm S.order a1.1 (fun j hj oj => (H1 j hj oj).1) hj oj hi
      · rw [tgt_keep D hi ji]; exact (H1 j hj oj).2 h
  · obtain ⟨M, R⟩ := S.ready D K few
    by_cases mq : ∃ q ∈ Q, plc r α c (t + 1) q ≠ plc r α c t q
    · exact .inr ⟨M, R.murky D hl (.inl mq)⟩
    by_cases ml : ∃ p ∈ L, plc r α c (t + 1) p ≠ plc r α c t p
    · obtain ⟨p, pL, m⟩ := ml
      obtain ⟨β, hp⟩ := S.only p pL
      obtain ⟨⟨-, a2⟩, H1⟩ := S.lead β p hp pL
      exact .inr ⟨M, R.murky D hl (.inr ⟨β, p, hp, line hp pL, a2, m, H1⟩)⟩
    left
    push Not at mq ml
    obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have rest : ∀ j, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun j hj => by rw [h1 j, hj, mix_self]
    have fix : ∀ q ∈ Q ∪ L, plc r α c (t + 1) q = plc r α c t q := fun q hq => (Finset.mem_union.1 hq).elim (mq q) (ml q)
    obtain ⟨tm, od⟩ := Service.inOrder_stop S.tm S.order hγ
    have ex : (fun j => partWay (plc r α c t j) (hold (Q ∪ L) (plc r α c t) (tgt r α c t) j) (γ j)) = plc r α c (t + 1) := by
      funext j
      by_cases hj : j ∈ Q ∪ L
      · rw [hold_in hj, mix_self, fix j hj]
      · rw [hold_out hj, h1 j]
    have ey : hold (Q ∪ L) (plc r α c (t + 1)) (tgt r α c (t + 1)) = hold (Q ∪ L) (plc r α c t) (tgt r α c t) := by
      funext j
      by_cases hj : j ∈ Q ∪ L
      · rw [hold_in hj, hold_in hj, fix j hj]
      · rw [hold_out hj, hold_out hj, h2 j]
    rw [ex] at tm od
    refine ⟨tm, by rw [ey]; exact od, fun j hj => by rw [mq j hj, h2 j]; exact S.wait j hj, fun j hj => ?_, fun p pL => (S.only p pL).imp fun _ h => flatPending_at D h _, fun β p hp pL => ?_⟩
    · rw [h2 j]
      exact (S.side j hj).imp id fun ⟨β, p, pL, hp, o⟩ => ⟨β, p, pL, flatPending_at D hp _, o⟩
    · obtain ⟨a1, H1⟩ := S.lead β p (flatPending_at D hp t) pL
      rw [ml p pL, h2 p]
      refine ⟨a1, fun j hj oj => ?_⟩
      obtain ⟨b1, b2⟩ := H1 j hj oj
      by_cases h : j ∈ Q
      · exact ⟨by rw [mq j h]; exact b1, fun h' => absurd h h'⟩
      · rw [h2 j, rest j (b2 h)]; exact ⟨b1, b2⟩

/-- **One event of the homecoming** while some leader is not at its end: it goes on, or a robot of `Q` or a leader with a target below the line has moved. -/
theorem FlatCome.next (S : FlatCome r α c Z Q t) (D : Duo r α c e b b' l l') (K : FlatCrew r α c b b' F) (few : Q.card + 7 ≤ w.1.n) (hne : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    FlatCome r α c Z Q (t + 1) ∨ ∃ M, FlatMurky r α c Z Q M (t + 1) := by
  have hH : HomeX (plc r α c t) Z := ⟨fun j hj => (S.foll j (D.inner 0 hj)).1, fun β p hp => (S.lead β p hp).1, hne⟩
  by_cases hl : ∃ i, r.Looks t i
  · left
    obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have nQ : ∀ {q}, q ∈ Q → q ≠ i := fun hq h => (S.wait _ hq).2.2.1 (by rw [h, idle, ← h]; exact (S.wait _ hq).2.1)
    have nB : ∀ {β p}, Leads (plc r α c t) β p → FlatBelow β Z (tgt r α c t p) → p ≠ i := fun hp B h => by
      rw [h, idle, ← h] at B
      exact flatDeep_line (S.lead _ _ hp).1 B
    refine ⟨fun j hj => ?_, fun j hj => by rw [eP, tgt_keep D hi (nQ hj)]; exact S.wait j hj, fun j hj => ?_, fun β p hp => ?_⟩
    · rw [eP]
      refine ⟨(S.foll j hj).1, fun h => ?_⟩
      by_cases ji : j = i
      · subst ji; exact flatDeep_stay (D.inner t hj) hT hH
      · rw [tgt_keep D hi ji]; exact (S.foll j hj).2 h
    · rw [eP, tgt_keep D hi (nQ hj)]
      exact (S.side j hj).imp id fun ⟨β, p, hp, o, B⟩ => ⟨β, p, hp, o, by rw [tgt_keep D hi (nB hp B)]; exact B⟩
    · rw [eP] at hp ⊢
      refine ⟨(S.lead β p hp).1, ?_⟩
      by_cases h : p = i
      swap
      · rw [tgt_keep D hi h]; exact (S.lead β p hp).2
      subst h
      left
      have hb := flatPending_nz D hp
      obtain ⟨X, hX, σ, s0, s1, hz⟩ := SevenLastMono.home_look D.n5 hp hH hT
      obtain ⟨a, -, a1, -⟩ := K.one p
      obtain rfl : X = Z := (hX.1 a (D.inner t a1)).symm.trans (S.foll a a1).1
      obtain ⟨⟨u1, u2⟩, u3⟩ := (S.lead β p hp).1
      have o : offs β (tgt r α c (t + 1) p).1 = offs β (plc r α c t p).1 + σ * (offs β β - offs β (plc r α c t p).1) := by rw [hz]; exact offs_mix hb _ _ _
      have hh : (tgt r α c (t + 1) p).2 = (plc r α c t p).2 + σ * (X - (plc r α c t p).2) := by rw [hz]; rfl
      rw [offs_base hb] at o
      exact ⟨⟨⟨by rw [o]; nlinarith, by rw [o]; nlinarith⟩, by rw [hh, o, u3]; ring⟩, by rw [o]; nlinarith⟩
  · obtain ⟨M, R⟩ := S.ready D K few
    by_cases mq : ∃ q ∈ Q, plc r α c (t + 1) q ≠ plc r α c t q
    · exact .inr ⟨M, R.murky D hl (.inl mq)⟩
    by_cases ml : ∃ β p, Leads (plc r α c t) β p ∧ FlatBelow β Z (tgt r α c t p) ∧ plc r α c (t + 1) p ≠ plc r α c t p
    · obtain ⟨β, p, hp, B, m⟩ := ml
      exact .inr ⟨M, R.murky D hl (.inr ⟨β, p, hp, (S.lead β p hp).1, B, m, fun j hj _ => S.foll j hj⟩)⟩
    left
    push Not at mq ml
    obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    refine ⟨fun j hj => ?_, fun j hj => by rw [mq j hj, h2 j]; exact S.wait j hj, fun j hj => ?_, fun β p hp => ?_⟩
    · obtain ⟨a1, a2⟩ := S.foll j hj
      by_cases h : j ∈ Q
      · exact ⟨by rw [mq j h]; exact a1, fun h' => absurd h h'⟩
      · rw [h2 j, h1 j, a2 h, mix_self]; exact ⟨a1, fun _ => rfl⟩
    · rw [h2 j]
      exact (S.side j hj).imp id fun ⟨β, p, hp, o, B⟩ => ⟨β, p, flatPending_at D hp _, o, by rw [h2 p]; exact B⟩
    · have hp := flatPending_at D hp t
      have hb := flatPending_nz D hp
      obtain ⟨a0, ⟨a1, a2⟩ | a1⟩ := S.lead β p hp
      · obtain ⟨⟨u1, u2⟩, u3⟩ := a0
        obtain ⟨⟨z1, z2⟩, z3⟩ := a1
        have o : offs β (plc r α c (t + 1) p).1 = offs β (plc r α c t p).1 + γ p * (offs β (tgt r α c t p).1 - offs β (plc r α c t p).1) := by rw [h1 p]; exact offs_mix hb _ _ _
        have hh : (plc r α c (t + 1) p).2 = (plc r α c t p).2 + γ p * ((tgt r α c t p).2 - (plc r α c t p).2) := by rw [h1 p]; rfl
        have g := hγ p
        rw [h2 p]
        exact ⟨⟨⟨by rw [o]; exact mix_ge g.1 g.2 u1 z1, by rw [o]; exact SevenLastInside.mix_le g.1 g.2 u2 z2⟩, by rw [hh, o, u3, z3]; ring⟩, .inl ⟨⟨⟨z1, z2⟩, z3⟩, by rw [o]; exact mix_ge g.1 g.2 a2 le_rfl⟩⟩
      · rw [ml β p hp a1, h2 p]; exact ⟨a0, .inr a1⟩

/-- **From such a homecoming with a pending follower the start is over in time.** -/
theorem FlatCome.ends (S : FlatCome r α c Z Q u) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : FlatCrew r α c b b' F) (few : Q.card + 7 ≤ w.1.n) (some : Q.Nonempty) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) : False := by
  have D := O.duo
  unfold halfWrongEpochs at hE
  obtain ⟨T₂, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ T₂ := h1
  have h2 := epochs_le E₂
  obtain ⟨f, fQ⟩ := some
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E f
  have idle : tgt r α c v f = plc r α c v f := v5.trans v4.symm
  have key : ∀ τ, u ≤ τ → τ < s₁ → FlatCome r α c Z Q τ ∨ ∃ L, FlatRound r α c e Z Q L τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ hτ ih =>
      intro h
      have gone : (∃ M, FlatMurky r α c Z Q M (τ + 1)) → False := fun ⟨M, G⟩ => G.ends O K hB hN hJ (epochs_earlier (by omega) E₂)
      have serve : ∀ {L}, FlatRound r α c e Z Q L τ → ∃ L, FlatRound r α c e Z Q L (τ + 1) := fun {L} S' => ⟨L, (S'.next O (by omega) K few).resolve_right gone⟩
      rcases ih (by omega) with S' | ⟨L, S'⟩
      · by_cases hne : ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β
        · obtain ⟨L, S''⟩ := S'.round D n8 K hne
          exact .inr (serve S'')
        · push Not at hne
          obtain ⟨β, p, h3, h4⟩ := hne
          exact .inl ((S'.next D K few ⟨β, p, h3, h4⟩).resolve_right gone)
      · exact .inr (serve S')
  have W : FlatWait r α c Z Q v := (key v v1 v2).elim (fun S' => S'.wait) fun ⟨L, S'⟩ => S'.wait
  obtain ⟨-, a1, a2, -⟩ := W f fQ
  exact a2 (by rw [idle]; exact a1)

/-! ## 4. A home line with tame pending followers -/

/-- **The pending followers are tame**, a condition on one state: at most `n - 7` followers are not at their targets, and if one has its target below `Z`, the leader of its half is not at its target. -/
def FlatTame (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (u : ℕ) : Prop :=
  (Finset.univ.filter fun j => Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j).card + 7 ≤ w.1.n ∧
    ∀ j, Fo r α c j → (tgt r α c u j).2 < Z → ∃ β p, Leads (plc r α c u) β p ∧ Own β (plc r α c 0 j).1 ∧ tgt r α c u p ≠ plc r α c u p

/-- A follower and its target are in one column. -/
theorem flatPending_col (D : Duo r α c e b b' l l') (hg : Fo r α c g) : (tgt r α c u g).1 = (plc r α c u g).1 := by
  have hc : Settle.Cells (tgt r α c u) e := fun j => ((D.stay u).2 j).2
  rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells u) hc (D.inner u hg)), Settle.inner_at D.n5 (D.cells u) (D.inner u hg)]

/-- **A `Homeline` with tame pending followers**, both leaders `FlatPosed`: over in time. -/
theorem flatTame_settled (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (P : FlatPosed b (H - 5 / 2) (plc r α c u l) (tgt r α c u l)) (P' : FlatPosed b' (H - 5 / 2) (plc r α c u l') (tgt r α c u l'))
    (band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ H - 5 / 2 + 1 / 2) (A : FlatTame r α c (H - 5 / 2) u) : False := by
  have D := O.duo
  by_cases rest : ∀ j, Fo r α c j → tgt r α c u j = plc r α c u j
  · exact flatDeep_settled O n8 K.card K hB hN hJ hE L rest P P'
  push Not at rest
  obtain ⟨f, f1, f2⟩ := rest
  obtain ⟨h1, h2, h3⟩ := L
  have memQ : ∀ {j}, j ∈ (Finset.univ.filter fun j => Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j) ↔ Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j := by simp
  have low : ∀ {β : ℝ} {x : ℝ × ℝ}, SevenMixed.Line β (H - 5 / 2) x → ¬ H - 5 / 2 + 1 / 10 < x.2 := fun L h => by linarith [L.1.2, L.2]
  have aim : ∀ β p, Leads (plc r α c u) β p → SevenMixed.Line β (H - 5 / 2) (plc r α c u p) ∧ (tgt r α c u p = plc r α c u p ∨ FlatBelow β (H - 5 / 2) (tgt r α c u p)) := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h2, flatDeep_aim D.b0 h2 (P.resolve_left fun h => low h2 h.1)⟩
    · exact ⟨h3, flatDeep_aim D.b0' h3 (P'.resolve_left fun h => low h3 h.1)⟩
  have off : ∀ j, Fo r α c j → tgt r α c u j ≠ plc r α c u j → (tgt r α c u j).2 ≠ H - 5 / 2 := fun j hj ne h =>
    ne (Prod.ext (flatPending_col D hj) (h.trans (h1 j (D.inner u hj)).symm))
  refine FlatCome.ends (Z := H - 5 / 2) (Q := Finset.univ.filter fun j => Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j) ⟨fun j hj => ⟨h1 j (D.inner u hj), fun h => ?_⟩, fun j hj => ?_, fun j hj => ?_, fun β p hp => ?_⟩
    O n8 K A.1 ⟨f, memQ.2 ⟨f1, f2⟩⟩ hB hN hJ hE
  · by_contra h'
    exact h (memQ.2 ⟨hj, h'⟩)
  · obtain ⟨j1, j2⟩ := memQ.1 hj
    exact ⟨j1, h1 j (D.inner u j1), off j j1 j2, band j j1⟩
  · obtain ⟨j1, j2⟩ := memQ.1 hj
    rcases lt_or_gt_of_ne (off j j1 j2) with h | h
    · obtain ⟨β, p, hp, o, ne⟩ := A.2 j j1 h
      exact .inr ⟨β, p, hp, o, (aim β p hp).2.resolve_left ne⟩
    · exact .inl h
  · obtain ⟨a1, a2⟩ := aim β p hp
    exact ⟨a1, a2.imp (fun h => by rw [h]; exact ⟨a1, le_rfl⟩) id⟩

/-! ## 5. A smaller residual -/

/-- **What is left of `FlatPending`, a condition on the state at `u`**: all followers are level and both leaders are on the home line; the data of the proof of 8048 are kept (the colours, both leaders `FlatPosed`, the state after the fall, all targets of followers less than
`1/2` below or at most `1/2` above the level); and the pending followers are **not** tame. -/
structure FlatLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop where
  crew : FlatCrew r α c b b' F
  flat : SevenLastHomeOutHalfWrongEight.Flat r α c F H u
  line : Homeline (plc r α c u) b b' l l' H
  posed : FlatPosed b (H - 5 / 2) (plc r α c u l) (tgt r α c u l)
  posed' : FlatPosed b' (H - 5 / 2) (plc r α c u l') (tgt r α c u l')
  slid : ∃ M, Slid w.1.col e (plc r α c u) (tgt r α c u) b b' l l' f F M H ∨ Slid w.1.col e (plc r α c u) (tgt r α c u) b' b l' l f F M H
  band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ H - 5 / 2 + 1 / 2
  wild : ¬ FlatTame r α c (H - 5 / 2) u

theorem FlatLow.symm (h : FlatLow r α c e b b' l l' F H f u) : FlatLow r α c e b' b l' l F H f u :=
  ⟨h.crew.symm, h.flat, h.line.symm, h.posed', h.posed, h.slid.imp fun _ => Or.symm, h.band, h.wild⟩

/-- What is not in the half of `b` is in the half of `b'`. -/
theorem flatPending_other (D : Duo r α c e b b' l l') {v : ℝ} (h : ¬ Own b v) : Own b' v := by
  have h2 := (base_even D.even).1 (D.lead 0).1
  have h3 := (base_even D.even).1 (D.lead' 0).1
  have h4 := D.ne
  have h5 : b' = -b := by rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first | exact absurd (h2.trans h3.symm) h4 | (rw [h2, h3]; try ring)
  unfold Own at h ⊢
  rw [h5]; linarith [not_le.1 h]

/-- **What is not tame**: more than `n - 7` followers are pending, or one has its target below the level while the leader of its half is at its own target. -/
theorem FlatLow.what (h : FlatLow r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') : w.1.n < (Finset.univ.filter fun j => Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j).card + 7 ∨
    ∃ j, Fo r α c j ∧ (tgt r α c u j).2 < H - 5 / 2 ∧ ((Own b (plc r α c 0 j).1 ∧ tgt r α c u l = plc r α c u l) ∨ (Own b' (plc r α c 0 j).1 ∧ tgt r α c u l' = plc r α c u l')) := by
  have h1 := h.wild
  unfold FlatTame at h1
  rw [not_and_or, not_le] at h1
  refine h1.imp id fun h1 => ?_
  push Not at h1
  obtain ⟨j, j1, j2, j3⟩ := h1
  refine ⟨j, j1, j2, ?_⟩
  by_cases o : Own b (plc r α c 0 j).1
  · exact .inl ⟨o, j3 b l (D.lead u) o⟩
  · have o' := flatPending_other D o
    exact .inr ⟨o', j3 b' l' (D.lead' u) o'⟩

/-- **`FlatLow` is contained in `FlatPending`.** -/
theorem FlatLow.pending (h : FlatLow r α c e b b' l l' F H f u) (n8 : 8 ≤ w.1.n) (fF : f ∈ F) (old : ∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) (su : s ≤ u) (uT : u ≤ T) :
    FlatPending r α c b b' l l' F H s T := by
  refine ⟨u, su, uT, ⟨h.flat, h.line⟩, ?_, f, fF, old⟩
  by_contra hno
  push Not at hno
  refine h.wild ⟨?_, fun j hj h1 => ?_⟩
  · rw [Finset.filter_eq_empty_iff.2 fun j _ h1 => h1.2 (hno j h1.1), Finset.card_empty]; omega
  · rw [hno j hj, h.flat.1 j hj] at h1
    exact absurd h1 (lt_irrefl _)

/-- **A `Strayed` state at a `HalfAway`**, two colours, whatever the depths of the old targets are: over in time, or `FlatLow` at some later state, at which all robots of `F` but the fallen one `f` still have their old targets. -/
theorem over_or_flatLow (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatDeepEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatLow r α c e b b' l l' F H f u := by
  unfold flatDeepEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  have early : (∃ u ≤ T₁, Over r α c u) → ∃ u ≤ T, Over r α c u := fun ⟨u, h1, h2⟩ => ⟨u, h1.trans l2, h2⟩
  by_cases hK : Kin r α c F
  · exact .inl (early (over_of_sole D hκ hF hB hN hJ A L (.inl hK) hE₁))
  by_cases hS : Sole r α c l l' F
  · exact .inl (early (over_of_sole D hκ hF hB hN hJ A L (.inr hS) hE₁))
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hP⟩ := hno
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, hF, fun u h => hO u (h.trans l2)⟩
  obtain ⟨⟨a₁, a1, a₂, a2, a3, ra₁, ra₂⟩, out, rl, rl'⟩ := flat_colours D hκ hK hS
  have n8 : 8 ≤ w.1.n := by
    have h1 : 1 < F.card := Finset.one_lt_card.2 ⟨a₁, a1, a₂, a2, a3⟩
    have := L.few
    omega
  have one : ∀ g ∈ F, (rk (palette w.1.col) (w.1.col g) : ℝ) = 1 := fun g hg => (flatRest_first D hκ L hK hS (L.lone g hg).ff).1 hg
  have K : FlatCrew r α c b b' F := by
    have halves : ∀ {β}, Base w.1.n β → ∀ i, ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := fun hb i => by
      obtain ⟨j, -, -, ji, -, ⟨jf, jo⟩, -⟩ := SevenLastBadInside.others_of L.tm D.even n8 hb i
      have hj := D.inner 0 (inner_of L.tm jf)
      exact ⟨j, ji, hj, by rwa [D.column s hj] at jo⟩
    refine ⟨hκ, L.few, out, fun i => ?_, fun i => ?_, halves (D.lead 0).1, halves (D.lead' 0).1⟩
    · by_cases h : a₁ = i
      · exact ⟨a₂, fun h' => a3 (h.trans h'.symm), (L.lone _ a2).ff, ra₂⟩
      · exact ⟨a₁, h, (L.lone _ a1).ff, ra₁⟩
    · obtain ⟨M, m2, hM⟩ := marks_two L.tm D.even L.order (D.lead s) (D.lead' s) D.ne F L.few
      obtain ⟨d, h1, h⟩ := Finset.exists_mem_ne (show 1 < M.card from m2) i
      exact ⟨d, h, D.inner 0 (hM d h1).2.1, out d (hM d h1).1 (D.inner 0 (hM d h1).2.1)⟩
  have hE' := hE₁
  unfold halfWrongEpochs at hE'
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE'
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨t, t1, t2, L', same, f, M, S⟩ := flat_enter (fun τ => ∀ g ∈ F, tgt r α c τ g = tgt r α c s g) L D E (fun _ _ => rfl) fun τ _ L' h g hg => (flatRest_hold L' D hg).trans (h g hg)
  have hE₃ : r.EpochsBetween (darkEpochs J N) (t + 1) T₁ := epochs_earlier (by omega) E₂
  have aim : ∀ g ∈ F, tgt r α c (t + 1) g = tgt r α c s g := fun g hg => (flatRest_hold L' D hg).trans (same g hg)
  -- one half
  have half : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Opn r α c e b₁ b₂ l₁ l₂ T → Opn r α c e b₁ b₂ l₁ l₂ T₁ → Low r α c B l₁ l₂ → FlatCrew r α c b₁ b₂ F →
      (rk (palette w.1.col) (w.1.col l₁) : ℝ) = 2 → (rk (palette w.1.col) (w.1.col l₂) : ℝ) = 2 →
      (¬ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatLow r α c e b₁ b₂ l₁ l₂ F H f u) →
      Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f F M H → False := by
    intro b₁ b₂ l₁ l₂ O₂ O₃ hB' K' r₁ r₂ hP' S'
    have D' := O₂.duo
    have fF := S'.fF
    have rf := one f fF
    -- nobody looks at `t`
    have quiet : ¬ ∃ i, r.Looks t i := by
      rintro ⟨i, hi⟩
      have h3 := S'.place
      rw [(D.look hi).2.1, (L'.lone f fF).row] at h3
      exact lt_irrefl _ h3
    obtain ⟨γ, hγ, m1, m2⟩ := move_all D quiet
    have posed : ∀ {β p}, Leads (plc r α c t) β p → β ≠ 0 → (rk (palette w.1.col) (w.1.col p) : ℝ) = 2 → FlatPosed β (H - 5 / 2) (plc r α c (t + 1) p) (tgt r α c (t + 1) p) := fun {β p} hp hβ rp => by
      obtain ⟨d, -, d1, d2⟩ := K.two p
      have h3 := flatDeep_posed L'.tm L'.order hp ⟨d, (D.inner t d1).foll, flat_hue (d2.trans rp.symm)⟩
      rw [hold_out fun hm => D.inner t (L'.lone _ hm).ff _ hp.1 hp.2] at h3
      rw [m1 p, m2 p]
      exact h3.mix hβ (hγ p).1 (hγ p).2
    -- the targets of the followers outside `F`
    have up₀ : ∀ g, g ∉ F → Fo r α c g → (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 ∨ (tgt r α c (t + 1) g).2 ≤ rowOf w.1.col H g + 1 / 4 := fun g gF hg => by
      have h3 := flatPending_up L'.order (D.inner t hg).foll
      rw [hold_out gF] at h3
      rw [m1 g, m2 g]
      exact h3.imp (fun h => by show (tgt r α c t g).2 ≤ (plc r α c t g).2 + γ g * ((tgt r α c t g).2 - (plc r α c t g).2); exact mix_ge (hγ g).1 (hγ g).2 h le_rfl) id
    have no : ∀ τ, t + 1 ≤ τ → τ ≤ T₁ → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b₁ b₂ l₁ l₂ f F M H →
        ((FlatPosed b₁ (H - 5 / 2) (plc r α c τ l₁) (tgt r α c τ l₁) ∧ FlatPosed b₂ (H - 5 / 2) (plc r α c τ l₂) (tgt r α c τ l₂)) ∧ (∀ g ∈ F, g ≠ f → tgt r α c τ g = tgt r α c s g) ∧
          ∀ g, g ∉ F → Fo r α c g → (tgt r α c τ g).2 ≤ (plc r α c τ g).2 ∨ (tgt r α c τ g).2 ≤ rowOf w.1.col H g + 1 / 4) →
        ¬ Homeline (plc r α c τ) b₁ b₂ l₁ l₂ H := fun τ h3 h4 S'' I hh => by
      have band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c τ j).2 ∧ (tgt r α c τ j).2 ≤ H - 5 / 2 + 1 / 2 := fun j hj => by
        have hin := D.inner τ hj
        by_cases jF : j ∈ F
        · have h5 := (S''.deep j hin).2
          rw [row_val, one j jF] at h5
          refine ⟨by linarith, ?_⟩
          by_cases jf : j = f
          · have h6 := S''.aim
            rw [row_val, rf] at h6
            rw [jf]; linarith
          · have h6 := (L.lone j jF).aim.2
            rw [row_val, one j jF] at h6
            rw [I.2.1 j jF jf]; linarith
        · have h5 := (S''.floor j jF hin).2
          have h6 := I.2.2 j jF hj
          rw [row_val, out j jF hj] at h5 h6
          rw [hh.1 j hin] at h6
          exact ⟨by linarith, by rcases h6 with h6 | h6 <;> linarith⟩
      by_cases tame : FlatTame r α c (H - 5 / 2) τ
      · exact flatTame_settled O₂ n8 K' hB' hN hJ (epochs_earlier h4 hE₂) hh I.1.1 I.1.2 band tame
      · exact hP' ⟨τ, f, by omega, h4.trans l2, fF, I.2.1, K', ⟨fun j hj => hh.1 j (D.inner τ hj), ⟨f, fF, rf⟩, out⟩, hh, I.1.1, I.1.2, ⟨M, .inl S''⟩, band, tame⟩
    refine flat_ends (fun τ => (FlatPosed b₁ (H - 5 / 2) (plc r α c τ l₁) (tgt r α c τ l₁) ∧ FlatPosed b₂ (H - 5 / 2) (plc r α c τ l₂) (tgt r α c τ l₂)) ∧ (∀ g ∈ F, g ≠ f → tgt r α c τ g = tgt r α c s g) ∧
        ∀ g, g ∉ F → Fo r α c g → (tgt r α c τ g).2 ≤ (plc r α c τ g).2 ∨ (tgt r α c τ g).2 ≤ rowOf w.1.col H g + 1 / 4)
      S' O₃ hκ hB' hN hJ hE₃ ⟨⟨posed (D'.lead t) D'.b0 r₁, posed (D'.lead' t) D'.b0' r₂⟩, fun g hg _ => aim g hg, up₀⟩ no fun τ h3 h4 S'' I => ?_
    have hN' := no τ h3 h4 S'' I
    refine ⟨flatDeep_step S'' O₃ h4 hκ hN' rf r₂ I.1.1 I.1.2, fun g hg ne => (flatRest_frozen S'' O₃ h4 hκ hN' (L.lone g hg).ff ne).trans (I.2.1 g hg ne), fun g gF hg => ?_⟩
    rw [flatRest_frozen S'' O₃ h4 hκ hN' hg fun h => gF (h ▸ fF)]
    refine (I.2.2 g gF hg).imp (fun h => ?_) id
    obtain ⟨γ, g0, g1, h5⟩ := flatRest_height D τ g
    rw [h5]; exact mix_ge g0 g1 h le_rfl
  rcases S with S | S
  · exact half O O₁ hB K rl rl' hP S
  · exact half O.symm O₁.symm hB.symm K.symm rl' rl (fun ⟨u, f, h1, h2, h3, h4, h5⟩ => hP ⟨u, f, h1, h2, h3, h4, h5.symm⟩) S

/-- **What is left of the natural case**, all old targets of `F` at the level `H - 5/2` and nobody but `f` pending: the target of `f` is below the level, and the leader of its half is at its own target. -/
theorem FlatLow.natural (h : FlatLow r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (only : ∀ j, Fo r α c j → j ≠ f → tgt r α c u j = plc r α c u j) :
    (tgt r α c u f).2 < H - 5 / 2 ∧ ((Own b (plc r α c 0 f).1 ∧ tgt r α c u l = plc r α c u l) ∨ (Own b' (plc r α c 0 f).1 ∧ tgt r α c u l' = plc r α c u l')) := by
  rcases h.what D with h1 | ⟨j, j1, j2, j3⟩
  · have h2 : (Finset.univ.filter fun j => Fo r α c j ∧ tgt r α c u j ≠ plc r α c u j) ⊆ {f} := fun j hj => by
      obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_singleton.2 (by_contra fun ne => a2 (only j a1 ne))
    have h3 := Finset.card_le_card h2
    rw [Finset.card_singleton] at h3
    omega
  · have e1 : j = f := by_contra fun ne => by
      rw [only j j1 ne, h.flat.1 j j1] at j2
      exact lt_irrefl _ j2
    subst e1; exact ⟨j2, j3⟩

/-- **What is left of `FlatDeepRest`**: every `Strayed` state at `t` leads to a `FlatLow` state up to `T`. -/
structure FlatLowRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  old : FlatDeepRest r α c e b b' l l' H t T
  left : ∀ F, Strayed r α c e b b' l l' F H t → ∃ u f, t ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c t g) ∧ FlatLow r α c e b b' l l' F H f u

/-- **What `FlatLowRest` takes out of `FlatDeepRest` is over in time**, two colours. -/
theorem over_or_flatLowRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (flatDeepEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatLowRest r α c e b b' l l' H t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨(over_or_flatDeepRest D hκ hF hB hN hJ h hE).resolve_left hO, fun F L => (over_or_flatLow D hκ hF hB hN hJ h.away L hE).resolve_left hO⟩

/-- `FlatDeepStep` with `FlatLowRest` in place of `FlatDeepRest`. -/
def FlatLowStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T T' : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatLowRest r α c e b b' l l' H σ T' ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatLowStep.flatDeepStep (h : FlatLowStep r α c e b b' l l' s T T') : FlatDeepStep r α c e b b' l l' s T T' := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatLowStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatLowRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T T' : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatLowStep r α c e b b' l l' s T T' ∧ FlatLowStep r α c e b' b l' l s T T'

/-- **`HomeFlatLowRest` is contained in `HomeFlatDeepRest`.** -/
theorem HomeFlatLowRest.homeFlatDeepRest (h : HomeFlatLowRest r α c e b b' l l' t T₁ T T') : HomeFlatDeepRest r α c e b b' l l' t T₁ T T' :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatDeepStep, (h.rest s hs).2.flatDeepStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatLowRest` for one of the leaders.  The hypotheses are those of `SevenLastHomeOutFlatDeep.over_or_homeFlatDeepRest`. -/
theorem over_or_homeFlatLowRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (flatDeepEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatLowRest r α c e b b' l l' t T₁ T T' ∨ HomeFlatLowRest r α c e b' b l' l t T₁ T T' := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatDeepStep r α c e b b' l l' s T T' → FlatLowStep r α c e b b' l l' s T T' := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatLowRest D hκ hF hB hN hJ h.old.old.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatDeepRest D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃).resolve_left hO with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatPending

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
