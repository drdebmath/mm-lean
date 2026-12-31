module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsHome

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: `NearMeetsHomeMixed` does not occur, and the good view of `l'` at its end

Hub task 8099, after 8080 (`SevenLastHomeOutMeetsHome.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  Item (3) of the task, `n = 10`, is **closed**: `NearMeetsHomeMixed` is impossible.  Item (4), `n = 8`, is cut to a condition on the state at `t`.  Item (1), the good
view of `l'` at its end, is classified, and it is shown how `l'` leaves its end, but it is **not** shown to be over in time.  Item (2), `l'` below its line, is open and nothing new is proved about it.

The first last step is at `t`: both leaders are exactly on their base columns, a height is read, and `l'` has its target outside, on its height (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ` (`NearMeetsCome`).  `HalfHolds`: three followers of
one half are by `H`, one or two of them at rest there, in a pattern of colours and places that stays as long as their leader is not inside.

## Results

1. **`nearMeetsView_own`**: `f` keeps its height from `t` to `σ`, `k` rests at `t`, and a third follower `h` obeys a last signal at `v`.  Then `k` reads its **true** colour in every last signal that it obeys after `v`.
2. **`nearMeetsView_three`**, any even `n`: if any three followers of the half of `l'` rest at `t`, this half holds `H` at `σ`.
3. **Item (3)**: so for `n ≥ 10` it holds `H` at `σ` (`nearMeetsView_ten`), and `NearMeetsHomeMixed` does not occur (`nearMeetsView_no_mixed`).
4. **Item (4)**, `nearMeetsView_eight`: for `n = 8` it holds `H` at `σ`, or `NearMeetsViewOld`: one of its followers has an old target at `t`, at another height than its place.
5. **Item (1)**, `nearMeetsView_good`: `l'` rests at its end `(b', H)`, its half holds `H`, and it looks and has a good view.  Then the view is
   * `NearMeetsViewServed`: one of a service on `H`, and `l` is at its end or strictly inside; or
   * `NearMeetsViewFinal`: one of a final phase under some `X`; the half has no two colours on `H`, and `H` is **exactly** the row under `X` of the colour that it shows; all followers are within `1/4` of their rows.  If `l` is on its base column, the new target of `l'` is on its own; and it
     is the place of `l'` if followers have the colours of both leaders.
6. **Item (1)**, `nearMeetsView_rests`: if followers have the colours of both leaders, `l'` rests at its end and its half holds `H` until **`NearMeetsViewLeaves`**: `l'` has a good view with `l` strictly inside, or one of a service on `H` with `l` at its end.  Homecomings, bad views and
   final views with `l` on its base column change nothing.
7. **The residual** (`nearMeetsView_over_or_out`, and `nearMeetsView_over_or_home` for case B with both leaders home): over in time, or `NearMeetsViewOut`: as `NearMeetsHomeOut`, with 3 to 6.  It is contained in `NearMeetsHomeOut`, and `NearMeetsViewHome` in `NearMeetsHomeHome`, up to
   the same time `T₁`; the start is asked to be open for `nearMeetsLeftLooks` epochs more, up to `T`.

## Why

* **The true colour.**  In the view of `h` at `v` the follower `k` fits its true colour, and `f` its own.  Let `k` obey a last signal at `u > v`.  Before `u` it rests since `t`, so it is at the height that `h` saw; or it is on the way of an earlier call.  If this one was after `v`, it was read
  truly, by induction.  If it was before `v`, then `k` fits at `v` the colour that it read there and its true one, and `f` fits one colour in both views, so the two are one colour (`same_hue`).  The same lemma at `u` gives that `k` reads its true colour there.
* **Three at rest.**  One of the three, `f`, is never called (8080).  If the other two are, the one with the later last call reads its true colour by the above and the colour of `f` by 8080; the earlier one is seen on its way by the later one, so it has this colour too.  Both are closest to a leader
  of their colour, so to different bases, and `f` is between them.
* **The good view.**  In a service `l'` on its base column is at the height of the service.  In a final view two colours are not both within `1/4` of `H`, so the three followers of `HalfHolds` have one colour, and the middle one is closest to neither base: it is exactly on its row.
* **`l'` stays.**  It does not rise in a final view if both colours occur, and a target below its line gives leaders that are `Apart` (`low_apart`, 7890): then no follower has their colour.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low and `hJ` (a lower bound for `J`); *Frame* is `hF : IsFrame` at the start.  *Eight*, *Ten* are `8 ≤ n`, `10 ≤ n`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Come* is `C : NearMeetsCome`, *Until* is `hT : σ ≤ T`; Come contains that `l'` is home at `t`.  *Rest* is `h : NearMeetsLookRest` at `t` (all of the half of `l'` but one rest).  *Stays* is `NearMeetsHomeStays` (on `H` from `t` to `σ`, and at rest there at `σ`), *Called* is `NearMeetsHomeCalled`.
*Epochs* is `hE₁` (`nearMeetsLeftAll` epochs from `t` to `T₁`) and `hE₂` (`nearMeetsLeftLooks` more, from `T₁` to `T`).  A *member* is a follower of the half of `l'`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsView_over_or_home`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Epochs | PROVED: over up to `T`, or `NearMeetsViewHome` up to `T₁` for one of the two leaders |
| **`nearMeetsView_over_or_out`** | Duo, Eight, Frame, Bounds, Rooted, Epochs, Home, Read, `h : OutLeft` | PROVED: over up to `T`, or `NearMeetsViewOut` up to `T₁` |
| `nearMeetsView_out_of` | Open, Eight, Bounds, Home, `h : NearMeetsHomeOut` up to `T₁`, `hE` (`nearMeetsLeftLooks` from `T₁` on) | PROVED: `NearMeetsViewOut` up to `T₁` |
| `nearMeetsView_foll` | Come, Open, Eight, Bounds, `home`, `hσ` (`σ ≤ T₁`), `F : NearMeetsHomeFoll` up to `T₁`, `hE` as before | PROVED: `NearMeetsViewFoll` up to `T₁` |
| `NearMeetsViewOut.nearMeetsHomeOut`; `NearMeetsViewHome.nearMeetsHomeHome` | the residual `h` | PROVED: the one of 8080 |
| **`nearMeetsView_rests`** | Open, Eight, Bounds, `h : AtEnd` (`l'`) and `S : HalfHolds` at `s`, `hl`, `hl'` (followers have the colours of `l` and `l'`), `hE` (`goneEpochs + lowEpochs` from `T₁` to `T`) | PROVED: the same at every `x` from `s` to `T₁`, or `NearMeetsViewLeaves` before `x` |
| **`nearMeetsView_good`** | Open, Eight, Bounds, `hu : Looks`, `h : AtEnd`, `S : HalfHolds`, `hS : Snd` (all for `l'` at `u`), `hE` (`goneEpochs + lowEpochs` from `u + 1` on) | PROVED: `NearMeetsViewServed` or `NearMeetsViewFinal` |
| `nearMeetsView_mid` | Duo, `hg`, `hk`, `hf` (three followers), `ck`, `cf` (one colour), `d1`, `d2` (`g` is between the others), `hI : InFinal` (the view of `l'`) | PROVED: `g` is exactly on its row, one state |
| **`nearMeetsView_eight`** | Come, Open, Until, Eight | PROVED: `HalfHolds` at `σ`, or `NearMeetsViewOld` at `t` |
| **`nearMeetsView_no_mixed`** | Come, Open, Until, Ten, `home`, Rest | PROVED: not `NearMeetsHomeMixed` at `σ` |
| **`nearMeetsView_ten`** | Come, Open, Until, Ten, `home`, Rest | PROVED: `HalfHolds` at `σ` |
| **`nearMeetsView_three`** | Come, Open, Until, `hf`, `hh`, `hk`, `fh`, `fk`, `hk'` (three different members), `rf'`, `rh`, `rk'` (they rest at `t`) | PROVED: `HalfHolds` at `σ` |
| `nearMeetsView_with` | as before, with `F` (Stays, for `f`) in place of `rf'` | PROVED: `HalfHolds` at `σ` |
| `nearMeetsView_one` | as `nearMeetsView_with`, and `S₁`, `S₂` (Called, for `h` and `k`) | PROVED: `HalfHolds` at `σ` |
| **`nearMeetsView_own`** | Duo, `hf`, `hk`, `fk`, `fh`, `hk'` (`f` and `k` are followers, the three are different), `stay` (`f` is on `H` from `t` to `σ`), `rest` (`k` rests at `t`), `only` (`k` gets new heights by last signals only), `tv` (`t ≤ v`), `V : Took` (`h` obeys a last signal at `v`) | PROVED, over time |
| `NearMeetsViewOld`, `NearMeetsViewServed`, `NearMeetsViewFinal`, `NearMeetsViewLook`, `NearMeetsViewLeaves`, `NearMeetsViewFoll`, `NearMeetsViewOut`, `NearMeetsViewHome` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run.  The two theorems on the residual have the steps of the ones of 8080.  The accepted files are not changed.

**Not covered.**

* **Item (1), the good view of `l'` at its end, and a homecoming on `H` there**: not shown to be over in time, and no admitted run is given.  Open are:
  * *`NearMeetsViewServed`*, a service on `H`: what follows when `l'` goes inside to call, or `l` is inside, while followers have old targets.
  * *`NearMeetsViewFinal`*: with `l` strictly inside nothing is said about the new target; with `l` on its base column and a leader whose colour no follower has, only that the target is on the base column of `l'` (it may be above `H`).
  * *`l'` rests at its end for ever*: by result 6 this is what is left if `NearMeetsViewLeaves` never comes and both colours occur; it is not shown that the start is over then.  A homecoming on `H` seen from the end is part of this case.
* **Item (2), `l'` below its line, going down**: after that look, or on its way straight down at `τ` (three colours or more, the leaders `Apart`).  Nothing new here.
* **Item (3)** is closed as far as the state at `σ` goes: `n = 10` has now what 8080 has for `n ≥ 12`, so it is left with items (1) and (2).
* **Item (4), `n = 8`**: `NearMeetsViewOld` at `t` without `HalfHolds` at `σ`; neither excluded nor reached by a run that is given here.  A low misreading of the nearest follower at `t` (`LowReads`) is not excluded; it matters only if `NearMeetsViewOld` holds too.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway`, `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** (the half of `l` with one colour) are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out, `NearMeetsHomeMixed` for `n = 10` and a half of `l'` that does not hold `H` though three of its followers rest at `t`, does not occur in an open run.
  Whether `NearMeetsViewOut` occurs at a first last step is not known.
* `NearMeetsViewOld` is a condition on the state at `t`, `NearMeetsViewServed` one on the state at `u`; `NearMeetsViewFinal` names the next target of `l'` too, and `NearMeetsViewOut` as a whole is not a condition on one state.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsViewHome` is stated for one only.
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

namespace SevenLastHomeOutMeetsView

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (seenBy)
open SevenLastHomeOutLess (Fo one_hue)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (Only Took Since Room rest_or_since kept_or_took room_own room_other sided_ex same_hue)
open SevenLastHomeOutBack (Falsely goneEpochs look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds Ended AtEnd FollLeft)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutNearMeets
open SevenLastHomeOutNearMeetsLeft
open SevenLastHomeOutMeetsLook
open SevenLastHomeOutMeetsTen
open SevenLastHomeOutMeetsHome

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g h k : Fin w.1.n}
  {s t u v σ T T₁ N J : ℕ} {H B X : ℝ} {a : Fin w.1.m}

/-! ## 1. After another follower has looked, a follower reads its own colour -/

/-- **Who was seen on its row reads its own colour later.**  `f` keeps the height `H` from `t` to `σ`; `k` rests at `t` and gets new heights by last signals only; at `v` a third follower `h` obeys a last signal.  Then `k` takes its true colour in every last signal that it
obeys after `v`. -/
theorem nearMeetsView_own (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hk : Fo r α c k) (fk : f ≠ k) (fh : f ≠ h) (hk' : h ≠ k) (stay : ∀ u, t ≤ u → u ≤ σ → (plc r α c u f).2 = H)
    (rest : (tgt r α c t k).2 = (plc r α c t k).2) (only : Only r α c k t σ) (tv : t ≤ v) (V : Took r α c h v a X) :
    ∀ u, v < u → u < σ → ∀ a' X', Took r α c k u a' X' → a' = w.1.col k := by
  obtain ⟨p, q, Sf⟩ := sided_ex D f
  obtain ⟨p', q', Sk⟩ := sided_ex D k
  have m : ∀ i, w.1.col i ∈ palette w.1.col := mem_palette w.1.col
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro vu uσ a' X' W
    have f1 := room_other D V.views hf fh Sf
    have f2 := room_other D W.views hf fk Sf
    have k1 := room_other D V.views hk hk'.symm Sk
    have k2 := room_own D W.views hk Sk
    rw [stay v tv (by omega)] at f1
    rw [stay u (by omega) uσ.le] at f2
    rcases rest_or_since D rest (fun x x1 x2 => only x x1 (x2.trans uσ)) u (by omega) le_rfl with ⟨h1, -⟩ | ⟨v₀, a₀, X₀, tv₀, S, -⟩
    · rw [h1 v tv vu.le] at k1
      rw [h1 u (by omega) le_rfl] at k2
      exact (same_hue (m k) W.views.mem (Sf.pair Sk) f1 f2 k1 k2).symm
    · have f0 := room_other D S.took.views hf fk Sf
      rw [stay v₀ tv₀ (by have := S.lt; omega)] at f0
      have a0 : a₀ = w.1.col k := by
        rcases Nat.lt_trichotomy v₀ v with h1 | h1 | h1
        · exact same_hue S.took.views.mem (m k) (Sf.pair Sk) f0 f1 (S.room D hk Sk h1.le vu.le) k1
        · subst h1
          exact absurd (SevenNoSink.looks_same V.look S.took.look) hk'
        · exact ih v₀ S.lt h1 (S.lt.trans uσ) a₀ X₀ S.took
      subst a0
      exact (same_hue (m k) W.views.mem (Sf.pair Sk) f0 f2 (S.room D hk Sk S.lt.le le_rfl) k2).symm

/-! ## 2. Three followers of the half of `l'` that rest at `t` hold `H` at `σ` -/

/-- **One follower `f` stays on `H`, and two others that rest at `t` are called**: the half holds `H` at `σ`.  (`nearMeetsHome_one` leaves `NearMeetsHomeMixed`.) -/
theorem nearMeetsView_one (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (hh : Fo r α c h ∧ Own b' (plc r α c 0 h).1)
    (hk : Fo r α c k ∧ Own b' (plc r α c 0 k).1) (fh : f ≠ h) (fk : f ≠ k) (hk' : h ≠ k) (F : NearMeetsHomeStays r α c H t σ f) (rh : (tgt r α c t h).2 = (plc r α c t h).2)
    (rk' : (tgt r α c t k).2 = (plc r α c t k).2) {v₁ v₂ : ℕ} {a₁ a₂ : Fin w.1.m} {X₁ X₂ : ℝ} (S₁ : NearMeetsHomeCalled r α c t σ h v₁ a₁ X₁) (S₂ : NearMeetsHomeCalled r α c t σ k v₂ a₂ X₂) :
    HalfHolds r α c b' H σ := by
  have D := O.duo
  wlog lt : v₁ < v₂ generalizing h k v₁ v₂ a₁ a₂ X₁ X₂ with sym
  · have ne : v₁ ≠ v₂ := fun h' => by subst h'; exact hk' (SevenNoSink.looks_same S₁.since.took.look S₂.since.took.look)
    exact sym hk hh fk fh hk'.symm rk' rh S₂ S₁ (by omega)
  have H1 := C.back.1 h (D.inner σ hh.1)
  have H2 := C.back.1 k (D.inner σ hk.1)
  -- the later one read its own colour
  have own := nearMeetsView_own D hf.1 hk.1 fk fh hk' F.2 rk' (fun v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hk.1 (.inl hk.2) hl) S₁.late S₁.since.took v₂ lt S₂.since.lt a₂ X₂ S₂.since.took
  obtain ⟨e1, x1⟩ := nearMeetsHome_read D hf.1 hf.2 hh.1 hh.2 fh S₁.since (F.2 v₁ S₁.late S₁.since.lt.le) H1
  obtain ⟨e2, x2⟩ := nearMeetsHome_read D hf.1 hf.2 hk.1 hk.2 fk S₂.since (F.2 v₂ S₂.late S₂.since.lt.le) H2
  have b1 := nearMeetsHome_by D hf.1 hf.2 hh.1 hh.2 fh F S₁ H1
  have b2 := nearMeetsHome_by D hf.1 hf.2 hk.1 hk.2 fk F S₂ H2
  have ck : w.1.col k = w.1.col f := own.symm.trans e2
  -- and so did the earlier one, as the later one saw it on its way
  have ch : w.1.col h = w.1.col f := by
    have eX : X₁ = X₂ := by rw [e1] at x1; rw [e2] at x2; unfold row at x1 x2; linarith
    have R1 := S₁.since.room D hh.1 (.inl ⟨hh.2, rfl, rfl⟩) lt.le S₂.since.lt.le
    have R2 := room_other D S₂.since.took.views hh.1 hk' (.inl ⟨hh.2, rfl, rfl⟩)
    rw [e1, eX] at R1
    exact (nearMeetsHome_hue (mem_palette w.1.col f) (mem_palette w.1.col h) (abs_le.2 R1.1) (abs_le.2 R2.1)).symm
  have T1 := S₁.since.took
  have T2 := S₂.since.took
  rw [e1, ← ch] at T1
  rw [own] at T2
  have hc := ch.trans ck.symm
  rcases T1.close D hh.1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> rcases T2.close D hk.1 with ⟨-, c2⟩ | ⟨-, c2⟩
  · exact absurd ((nearMeetsHome_close D hk.1 hh.1 hk'.symm hc.symm).2 c1) ((nearMeetsHome_close D hh.1 hk.1 hk' hc).2 c2).asymm
  · exact nearMeetsHome_mid hk hf hh ck ch ((nearMeetsHome_close D hf.1 hk.1 fk ck.symm).1 c2) ((nearMeetsHome_close D hf.1 hh.1 fh ch.symm).2 c1) F.1 b2 b1
  · exact nearMeetsHome_mid hh hf hk ch ck ((nearMeetsHome_close D hf.1 hh.1 fh ch.symm).1 c1) ((nearMeetsHome_close D hf.1 hk.1 fk ck.symm).2 c2) F.1 b1 b2
  · exact absurd ((nearMeetsHome_close D hk.1 hh.1 hk'.symm hc.symm).1 c1) ((nearMeetsHome_close D hh.1 hk.1 hk' hc).1 c2).asymm

/-- One follower stays on `H`, two others rest at `t`: the half holds `H` at `σ`. -/
theorem nearMeetsView_with (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (hh : Fo r α c h ∧ Own b' (plc r α c 0 h).1)
    (hk : Fo r α c k ∧ Own b' (plc r α c 0 k).1) (fh : f ≠ h) (fk : f ≠ k) (hk' : h ≠ k) (F : NearMeetsHomeStays r α c H t σ f) (rh : (tgt r α c t h).2 = (plc r α c t h).2)
    (rk' : (tgt r α c t k).2 = (plc r α c t k).2) : HalfHolds r α c b' H σ := by
  rcases nearMeetsHome_kind C O hT hh.1 hh.2 rh with S | ⟨_, _, _, S⟩
  · exact nearMeetsHome_two C O hT hf hh hk fh fk hk' F S rk'
  rcases nearMeetsHome_kind C O hT hk.1 hk.2 rk' with S' | ⟨_, _, _, S'⟩
  · exact nearMeetsHome_two C O hT hf hk hh fk fh hk'.symm F S' rh
  · exact nearMeetsView_one C O hT hf hh hk fh fk hk' F rh rk' S S'

/-- **Any three followers of the half of `l'` that rest at `t`: this half holds `H` at the homecoming**, for any even `n`. -/
theorem nearMeetsView_three (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hf : Fo r α c f ∧ Own b' (plc r α c 0 f).1) (hh : Fo r α c h ∧ Own b' (plc r α c 0 h).1)
    (hk : Fo r α c k ∧ Own b' (plc r α c 0 k).1) (fh : f ≠ h) (fk : f ≠ k) (hk' : h ≠ k) (rf' : (tgt r α c t f).2 = (plc r α c t f).2) (rh : (tgt r α c t h).2 = (plc r α c t h).2)
    (rk' : (tgt r α c t k).2 = (plc r α c t k).2) : HalfHolds r α c b' H σ := by
  have inj : Function.Injective ![f, h, k] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fh, fk, hk', fh.symm, fk.symm, hk'.symm]
  obtain ⟨j, F⟩ := nearMeetsHome_few C O hT ![f, h, k] inj (fun j => by fin_cases j <;> assumption) (fun j => by fin_cases j <;> assumption)
  fin_cases j
  · exact nearMeetsView_with C O hT hf hh hk fh fk hk' F rh rk'
  · exact nearMeetsView_with C O hT hh hf hk fh.symm hk' fk F rf' rk'
  · exact nearMeetsView_with C O hT hk hf hh fk.symm hk'.symm fh F rf' rh

/-- **Ten robots or more: the half of `l'` holds `H` at the homecoming**, if all of it but one rest at `t`. -/
theorem nearMeetsView_ten (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    HalfHolds r α c b' H σ := by
  obtain ⟨A, hA, hr⟩ := nearMeetsHome_rest C O.duo home h (m := 3) (by omega)
  obtain ⟨f, g, k, fg, fk, gk, rfl⟩ := Finset.card_eq_three.1 hA
  have h1 := hr f (by simp)
  have h2 := hr g (by simp)
  have h3 := hr k (by simp)
  exact nearMeetsView_three C O hT h1.1 h2.1 h3.1 fg fk gk h1.2 h2.2 h3.2

/-- **`NearMeetsHomeMixed` does not occur**: with ten robots or more, and all of the half of `l'` but one at rest at `t`, there is no such state at the homecoming. -/
theorem nearMeetsView_no_mixed (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    ¬ NearMeetsHomeMixed r α c b b' l l' H σ :=
  fun M => M.1 (nearMeetsView_ten C O hT n10 home h)

/-- **A follower of the half of `b'` has an old target at `t`**, at another height than its place; a condition on the state at `t`. -/
def NearMeetsViewOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (t : ℕ) : Prop :=
  ∃ ν, (Fo r α c ν ∧ Own b' (plc r α c 0 ν).1) ∧ (tgt r α c t ν).2 ≠ (plc r α c t ν).2

/-- **Eight robots or more: the half of `l'` holds `H` at the homecoming, or one of its followers has an old target at the first last step.**  (New for `n = 8`.) -/
theorem nearMeetsView_eight (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) : HalfHolds r α c b' H σ ∨ NearMeetsViewOld r α c b' t := by
  by_cases old : NearMeetsViewOld r α c b' t
  · exact .inr old
  obtain ⟨g, k, q, W⟩ := trio_ex O.duo n8
  have rest : ∀ i, Fo r α c i ∧ Own b' (plc r α c 0 i).1 → (tgt r α c t i).2 = (plc r α c t i).2 := fun i hi => by_contra fun h => old ⟨i, hi, h⟩
  have h1 := And.intro W.foll.1 W.own.1
  have h2 := And.intro W.foll.2.1 W.own.2.1
  have h3 := And.intro W.foll.2.2 W.own.2.2
  exact .inl (nearMeetsView_three C O hT h1 h2 h3 W.ne.1 W.ne.2.1.symm W.ne.2.2.symm (rest _ h1) (rest _ h2) (rest _ h3))

/-! ## 3. The good view of `l'` at its end -/

/-- **The good view is one of a service on `H`**: every follower is on `H`, on its row under `H`, or on its way down to it; and `l` is at its end `(b, H)`, or strictly inside. -/
def NearMeetsViewServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (u : ℕ) : Prop :=
  Serve w.1.col (plc r α c u) (plc r α c u) H ∧ (plc r α c u l = (b, H) ∨ offs b (plc r α c u l).1 < 0)

/-- **The good view is one of a final phase** under some `X`, and `H` is **exactly** the row of the one colour that the half of `l'` shows on `H`; every follower is within `1/4` of its row under `X`.  The half does not hold `H` with two colours.  If `l` is on its base column, the new
target of `l'` is on its own, and it is the place of `l'` if followers have the colours of both leaders. -/
structure NearMeetsViewFinal (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (u : ℕ) : Prop where
  view : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X ∧
    (∃ g, (Fo r α c g ∧ Own b' (plc r α c 0 g).1) ∧ At r α c H u g ∧ H = row X (rk (palette w.1.col) (w.1.col g))) ∧ ∀ f, Fo r α c f → |gap w.1.col (plc r α c u) X f| ≤ 1 / 4
  one : ¬ Split r α c b' H u
  stay : (plc r α c u l).1 = b → (tgt r α c (u + 1) l').1 = b' ∧
    ((∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) → (∃ f, Fo r α c f ∧ w.1.col f = w.1.col l') → tgt r α c (u + 1) l' = (b', H))

/-- **The middle one of three followers of one colour and one half is exactly on its row** in a final view of a leader. -/
theorem nearMeetsView_mid (D : Duo r α c e b b' l l') (hg : Fo r α c g) (hk : Fo r α c k) (hf : Fo r α c f) (ck : w.1.col k = w.1.col g) (cf : w.1.col f = w.1.col g)
    (d1 : |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'|) (d2 : |(plc r α c 0 g).1 - b'| < |(plc r α c 0 f).1 - b'|)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X) : (plc r α c u g).2 = row X (rk (palette w.1.col) (w.1.col g)) := by
  have nl : ∀ {i}, Fo r α c i → i ≠ l' := fun hi h' => D.inner u hi b' (D.lead' u).1 (h' ▸ (D.lead' u).2)
  by_contra hne
  have hne' : SevenSeenInside.lev w.1.col (plc r α c u) g ≠ X := fun h' => hne (by unfold SevenSeenInside.lev at h'; unfold row; linarith)
  obtain ⟨β, q, hq, -, cl, -⟩ := SevenSeenInside.final_off hI (D.inner u hg) (nl hg) hne'
  have col : ∀ {i}, Fo r α c i → (plc r α c u i).1 = (plc r α c 0 i).1 := fun hi => D.column u hi
  rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have h1 := cl f (nl hf) (D.inner u hf) cf
    rw [col hg, col hf] at h1
    exact absurd (farther D hg hf d2) (not_lt.2 h1)
  · have h1 := cl k (nl hk) (D.inner u hk) ck
    rw [col hg, col hk] at h1
    exact absurd d1 (not_lt.2 h1)

/-- **The good view of `l'` at its end, while its half holds `H`**: it is one of a service on `H`, or one of a final phase in which `H` is exactly a row.  `hE` is only used for the last field of `NearMeetsViewFinal`. -/
theorem nearMeetsView_good (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : r.Looks u l') (h : AtEnd r α c b' l' H u) (S : HalfHolds r α c b' H u) (hS : Snd w.1.col (plc r α c u) l')
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) (u + 1) T) :
    NearMeetsViewServed r α c b l H u ∨ NearMeetsViewFinal r α c b b' l l' H u := by
  have D := O.duo
  have uT := epochs_le hE
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
  · left
    have top := (SevenLastHomeOutRest.serve_top tm (D.lead' u) hI (D.lead' u) (by rw [h.1])).1
    rw [h.1] at top
    obtain rfl : H = X := top
    refine ⟨(SevenSeenService.serve_of tm (D.lead' u) hI).1, ?_⟩
    rcases z.lt_or_eq with z | z
    · exact .inr z
    have hb : (plc r α c u l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
    exact .inl (Prod.ext hb (SevenLastHomeOutRest.serve_top tm (D.lead' u) hI (D.lead u) hb).1)
  right
  have near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c u) X f| ≤ 1 / 4 := fun f hf => SevenLastHomeOutFalse.gap_final D (D.lead' u) hI hf
  have one : ¬ Split r α c b' H u := by
    rintro ⟨g, k, q, C, F, ne⟩
    have M := mark_of C F ne
    exact M.2.2.1 (one_hue (near _ M.1) (near _ M.2.1) M.2.2.2)
  obtain ⟨g, k, q, C, F⟩ := id S
  have cq : w.1.col q = w.1.col g := by_contra fun ne => one ⟨g, k, q, C, F, ne⟩
  obtain ⟨⟨ck, -⟩, d1, d2⟩ := C.kind.resolve_left fun h' => h'.1 cq
  have hg := nearMeetsView_mid D C.foll.1 C.foll.2.1 C.foll.2.2 ck cq d1 d2 hI
  have g0 : gap w.1.col (plc r α c u) X g = 0 := by rw [SevenLastFalls.gap_eq, hg]; unfold row; ring
  refine ⟨⟨a, ha, X, hI, ⟨g, ⟨C.foll.1, C.own.1⟩, F.1, F.1.1.symm.trans hg⟩, near⟩, one, fun home => ?_⟩
  have homes : ∀ β p, Leads (plc r α c u) β p → (plc r α c u p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact home
    · rw [h.1]
  obtain ⟨y1, y2⟩ := SevenHaltSix.final_look tm D.even (D.lead' u) homes (D.look hu).2.2 (O.no_wait (by omega)) ha hI ⟨g, (D.inner u C.foll.1).foll, g0⟩
  refine ⟨y1, fun ⟨f₁, f1, c1⟩ ⟨f₂, f2, c2⟩ => Prod.ext y1 ?_⟩
  have y2 := y2 fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨f₁, (D.inner u f1).foll, c1⟩
    · exact ⟨f₂, (D.inner u f2).foll, c2⟩
  rw [h.1] at y2
  refine le_antisymm y2 (not_lt.1 fun lt => ?_)
  have lt : (tgt r α c (u + 1) l').2 < H := lt
  have o : offs b' (tgt r α c (u + 1) l').1 = 0 := by rw [y1]; exact offs_base D.b0'
  have low : Below b' H (tgt r α c (u + 1) l') := ⟨o.ge, .inl (by rw [o, min_eq_right (by norm_num)]; linarith)⟩
  have ben : Beneath b' H (plc r α c u l') := by rw [h.1]; exact beneath_end b' H D.b0'
  have ben' : Beneath b' H (plc r α c (u + 1) l') := by rw [(D.look hu).2.1]; exact ben
  exact (low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, F.next C O (by omega) ben.1⟩ ben' low hE).2 f₂ f2 c2

/-- **The look of `l'` at its end**: as `NearMeetsLeftLook`; and a good view is one of a service on `H`, or `NearMeetsViewFinal`. -/
structure NearMeetsViewLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s u : ℕ) : Prop where
  left : NearMeetsLeftLook r α c b' l l' H s u
  good : Snd w.1.col (plc r α c u) l' → NearMeetsViewServed r α c b l H u ∨ NearMeetsViewFinal r α c b b' l l' H u

/-- **How `l'` leaves its end**: at some `v` from `s` on before `x` it looks from its end, while its half holds `H`, and has a good view, with `l` strictly inside or with a service on `H` and `l` at its end. -/
def NearMeetsViewLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s x : ℕ) : Prop :=
  ∃ v, (s ≤ v ∧ v < x) ∧ r.Looks v l' ∧ (AtEnd r α c b' l' H v ∧ HalfHolds r α c b' H v) ∧ Snd w.1.col (plc r α c v) l' ∧
    (offs b (plc r α c v l).1 < 0 ∨ (plc r α c v l = (b, H) ∧ Serve w.1.col (plc r α c v) (plc r α c v) H))

/-- **`l'` rests at its end and its half holds `H`; followers have the colours of both leaders.**  Then this stays so, until `l'` has a good view with `l` strictly inside, or one of a service on `H` with `l` at its end.  Homecomings, bad views and views of the final phase
with `l` on its base column change nothing. -/
theorem nearMeetsView_rests (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : AtEnd r α c b' l' H s) (S : HalfHolds r α c b' H s) (hl : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l)
    (hl' : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l')
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) T₁ T) :
    ∀ x, s ≤ x → x ≤ T₁ → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsViewLeaves r α c b b' l l' H s x := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨g, k, q, C, F⟩ := S
  have key : ∀ x, s ≤ x → x ≤ T₁ → (AtEnd r α c b' l' H x ∧ Holds r α c H g k q x) ∨ NearMeetsViewLeaves r α c b b' l l' H s x := by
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
      obtain ⟨f₁, f1, c1⟩ := hl'
      have not_low : ¬ Below b' H (tgt r α c (x + 1) l') := fun low =>
        (low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, i3⟩ ben' low E').2 f₁ f1 c1
      by_cases hH : ∃ H, HomeX (plc r α c x) H
      · obtain ⟨H', hh⟩ := hH
        obtain rfl : H = H' := i2.1.1.symm.trans (hh.1 g (D.inner x C.foll.1))
        obtain ⟨a2, a3⟩ := look_home D hlk hh
        rw [i1.1] at a3
        have k2 : offs b' (tgt r α c (x + 1) l').1 = 0 := le_antisymm (a3.trans (offs_base D.b0').le) a2.1.1
        exact .inl ⟨⟨en, Prod.ext (offs_inj D.b0' (k2.trans (offs_base D.b0').symm)) (by rw [a2.2, k2]; ring)⟩, i3⟩
      by_cases hS : Snd w.1.col (plc r α c x) l'
      swap
      · exact absurd (look_end O (by omega) hlk hH hS C.foll.1 i2.1.1 i1.1) not_low
      rcases nearMeetsView_good O n8 hB hN hJ hlk i1 ⟨g, k, q, C, i2⟩ hS E' with ⟨V, V' | V'⟩ | V
      · exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, g, k, q, C, i2⟩, hS, .inr ⟨V', V⟩⟩
      · exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, g, k, q, C, i2⟩, hS, .inl V'⟩
      rcases (SevenLastHomeOld.in_of_snd D hS).1.lt_or_eq with z | z
      · exact .inr ⟨x, ⟨hx, by omega⟩, hlk, ⟨i1, g, k, q, C, i2⟩, hS, .inl z⟩
      · exact .inl ⟨⟨en, (V.stay (offs_inj D.b0 (z.trans (offs_base D.b0).symm))).2 hl ⟨f₁, f1, c1⟩⟩, i3⟩
  exact fun x h1 h2 => (key x h1 h2).imp (fun h => ⟨h.1, g, k, q, C, h.2⟩) id

/-! ## 4. The residual of case B -/

/-- **What is left of `OldFoll` at the homecoming at `σ`**: as `NearMeetsHomeFoll`; for `n ≥ 10` the half of `l'` holds `H` at `σ`; for `n = 8` it does, or one of its followers has an old target at `t`; and if it holds `H` and `l'` is at its
end at `τ`, the next look of `l'` is `NearMeetsViewLook`, and `l'` rests there until `NearMeetsViewLeaves` if followers have the colours of both leaders. -/
structure NearMeetsViewFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  left : NearMeetsHomeFoll r α c b b' l l' H t σ T
  ten : 10 ≤ w.1.n → HalfHolds r α c b' H σ
  eight : HalfHolds r α c b' H σ ∨ NearMeetsViewOld r α c b' t
  why : Ended r α c b b' l l' σ T ∨ ∃ τ ≤ T, NearMeetsLeftState r α c b b' l l' H σ τ T ∧
    (HalfHolds r α c b' H σ → NearMeetsEnd r α c b b' l l' H τ ∧ (AtEnd r α c b' l' H τ → (∃ u ≤ T, NearMeetsViewLook r α c b b' l l' H τ u) ∧
      ((∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) → (∃ f, Fo r α c f ∧ w.1.col f = w.1.col l') → ∀ x, τ ≤ x → x ≤ T → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsViewLeaves r α c b b' l l' H τ x)))

/-- `NearMeetsHomeFoll` up to `T₁`, and `nearMeetsLeftLooks` more: `NearMeetsViewFoll` up to `T₁`. -/
theorem nearMeetsView_foll (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (hσ : σ ≤ T₁)
    (F : NearMeetsHomeFoll r α c b b' l l' H t σ T₁) (hE : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    NearMeetsViewFoll r α c b b' l l' H t σ T₁ := by
  have D := O.duo
  have sT := hσ.trans (epochs_le hE)
  refine ⟨F, fun n10 => nearMeetsView_ten C O sT n10 home (F.left.ten n10).1, nearMeetsView_eight C O sT n8, F.why.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, fun S => ?_⟩⟩
  refine ⟨(h3 S).1, fun h => ?_⟩
  obtain ⟨u, uT, L⟩ := (h3 S).2 h
  unfold nearMeetsLeftLooks at hE
  obtain ⟨x, ⟨x', E, hx⟩, hE'⟩ := epochs_add 1 hE
  have hx : x' ≤ x := hx
  obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l'
  exact ⟨⟨u, uT, L, fun hS => nearMeetsView_good O n8 hB hN hJ L.look L.home L.hold hS (epochs_earlier (by omega) hE')⟩,
    fun hl hl' => nearMeetsView_rests O n8 hB hN hJ h (h3 S).1.hold hl hl' (epochs_fewer hE (Nat.le_add_left _ _))⟩

/-- **What is left of `NearMeetsHomeOut`**: with `NearMeetsViewFoll` for the old targets of followers; `OldLead` and `Falsely` as they are. -/
structure NearMeetsViewOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsViewFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsViewOut` is contained in `NearMeetsHomeOut`.** -/
theorem NearMeetsViewOut.nearMeetsHomeOut (h : NearMeetsViewOut r α c b b' l l' X t T) : NearMeetsHomeOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.left) id⟩, h4⟩) id⟩

/-- `NearMeetsHomeOut` up to `T₁`, and `nearMeetsLeftLooks` more: over in time, or `NearMeetsViewOut` up to `T₁`. -/
theorem nearMeetsView_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : NearMeetsHomeOut r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsViewOut r α c b b' l l' X t T₁ := by
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun h => ?_) id⟩, calm, h6⟩) id⟩
  exact nearMeetsView_foll ⟨by omega, home', L.out, calm, h.left.left.old.1.home⟩ O n8 hB hN hJ home h3 h hE

/-- **`OutLeft` at the first last step: over in time or `NearMeetsViewOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsView_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsViewOut r α c b b' l l' X t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases nearMeetsHome_over_or_out D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (nearMeetsView_out_of O n8 hB hN hJ home home' h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsViewOut`, or `InLess` as it is. -/
def NearMeetsViewHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsViewOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsViewHome` is contained in `NearMeetsHomeHome`.** -/
theorem NearMeetsViewHome.nearMeetsHomeHome (h : NearMeetsViewHome r α c b b' l l' t T) : NearMeetsHomeHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsViewOut.nearMeetsHomeOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsViewHome` for one of the leaders. -/
theorem nearMeetsView_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsViewHome r α c b b' l l' t T₁ ∨ NearMeetsViewHome r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases nearMeetsHome_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => nearMeetsView_out_of O n8 hB hN hJ home home' h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => nearMeetsView_out_of O.symm n8 hB.symm hN hJ home' home h hE₂) id⟩)

end SevenLastHomeOutMeetsView

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
