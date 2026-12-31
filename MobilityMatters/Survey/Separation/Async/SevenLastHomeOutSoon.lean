module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSwing

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `SoonOld` without an old target of a leader beside a rift of its half

Hub task 7904, after 7889 (`SevenLastHomeOutSwing.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: one kind of old target in `SoonOld` is closed, and what is left is a condition on one state.  `SoonOld` itself is not closed.

The words of `SevenLastHomeOutSwing.lean` are used: *home line*, *ends*, `Beneath`, `Below`, *old target*, *good view* (`Snd`), `Firm`, `Split` (a half holds `H` with two colours), `HalfHolds` (with any colours).  A **rift** of a half (`Rift`): two of its followers rest,
one on `H` and one on its own row under `H`.

## Which old targets can be pending at `σ`

At `σ` both leaders are exactly at their ends, and every follower is on `H` or on its own row under `H`.

* *A leader*: its target is `Below` its home line, and its half is not `Split` (7889).  New: its half has no rift, and if it holds `H`, the target is straight below (`AimLeft`).  So the followers of this half that rest are all on `H`, or all on their rows (`no_rift`).
* *A follower*: it is on the way that it had at `s`, or it is within `1/4` of `H`, place and target (7876).  Nothing new is proved about it.

## Results

1. **`rift_ends`**: a leader is `Beneath` its home line, its target is `Below` it, and its half has a rift.  Then the start is over in time.  Nothing is asked of the other leader, of the other half or of the other followers; they may have any old targets.
2. **`rift_look`**: beside a rift of its half a leader at its end has only good views, else the start is over in time.
3. **`firm_stuck`**: both leaders `Beneath` their home lines, place and target, and `Firm` at `s`.  Then the start is over in time, or `SoonOld` and **`StuckOld`** hold at some `σ`.  `StuckOld` is a condition on the state at `σ` and on who looks then; it does not refer to `s`.
   `StuckOld.soonOld`: it gives `SoonOld` with `s = σ`.
4. **`soon_open`**: at a state with `SoonOld` and an old target of a leader the start is not over.  So what 1 takes out are not states that are over already.  Whether a run reaches such a state beside a rift is not shown.
5. **`over_or_homeStuck`**: case B with both leaders home, with `HomeStuck` as residual, which is contained in `HomeSoon`.

## Why

Let `g` rest on `H` and `k` on its own row under `H`, both in the half of `l'`, and `l'` not inside.  They get no signal from `l'`.  In a final phase of level `X` all others are within `1/4` of their rows.  *`g` stays*: `k` gives `|X - H| ≤ 1/4`, and the place of `g` gives
`X ≥ H + 5/4`.  *`k` stays*: the offsets of `g` and `k` differ by an odd multiple of `1/2`, so both are exactly `1/4`; but then only one colour is off its rows (`look_oneOff`), and the offsets differ by more than `1`.  So the rift lasts.  Beside it there is no homecoming, and a good view needs
`l'` exactly at its end.  `l'` leaves its end within one epoch, stays `Below` its line, and `SevenLastHomeAlone.blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader
is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base
columns at `t`).  *Under both* is `p`, `z`, `p'`, `z'` (places and targets of both leaders are `Beneath` at `s`).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeStuck`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeStuck` for one of the two leaders; `fullEpochs` |
| **`rift_ends`** | Open, Low, `S : Rift` for the half of `l'`, `hp : Beneath` (its place), `hz : Below` (its target), `hE` | PROVED: contradiction; `goneEpochs` |
| **`rift_look`** | Open, Low, `S : Rift`, `hp` (`l'` is at its end), `hl : Looks` at `t`, `hE` from `t + 1` on | PROVED: a good view; `goneEpochs` |
| **`firm_stuck`** | Open, Eight, Low, `F : Firm` at `s`, Under both, `hE` | PROVED: `SoonOld` and `StuckOld`; `stuckEpochs` |
| `stuck_of` | Open, Low, `h : SoonOld`, `hE` from `σ` on | PROVED: `StuckOld`; `1 + goneEpochs` |
| `StuckOld.soonOld` | `h : StuckOld` at `σ`, Duo | PROVED: `SoonOld` from `σ` to `σ` |
| `aim_left` | Open, Low, `hp : Beneath` (place of `l'`), `h` (its target is its end, or `Below` and the half is not `Split`), `hE` | PROVED: `AimLeft`; `1 + goneEpochs` |
| `no_rift` | `h : ¬ Rift`, `rows` (each follower is on `H` or on its own row under `H`) | PROVED: the resting followers of the half are all on `H`, or all on their rows |
| `old_open`; `soon_open` | Duo, `M : Mark`, `en`, `en'` (both leaders at their ends), `hz : Below` (target of `l'`); Duo, `h : SoonOld`, `hz` | PROVED: the start is not over |
| `look_oneOff`; `half_off` | `Team`, `hi : Foll`, `hT : Turn`, `home` (all leaders on their base columns); Open, `ht : t ≤ T`, `h0` (`l'` is not inside), `hi`, `ho` (a follower of its half), `hl : Looks` | PROVED: it stays, or it reads `OneOff` |
| `RiftAt.next` | `h : RiftAt`, Open, `ht`, `h0` | PROVED: the same rift after one event |
| `RiftAt.top_still`; `RiftAt.low_still`; `RiftAt.no_home` | `h : RiftAt`, Duo | PROVED: `g` reads nothing; `k` reads nothing; no homecoming |
| `RiftAt.level`; `RiftAt.blind` | `h : RiftAt`, Duo, `hp : Leads`, `hS : Snd`, `P : Beneath`; `h`, Duo, `hz : Below` (place of `l'`), `hp` | PROVED: `l'` is at its end; no good view |
| `RiftAt.ne`, `rank_one_le`; `at_next` | `h : RiftAt`; none; Duo, `h : At`, `hs` (it stays if it looks) | PROVED |
| `endStuck_of`; `meetsStuck_of` | Open, Eight, Low, `h : EndLeft` at `τ`, `hE`; Open, Eight, Low, `hH : HomeX` at `s`, `h : Meets`, `hE` from `τ` on | PROVED: `EndStuck`; `MeetsStuck`; `shutStuckEpochs`; `tieEpochs` |
| `follStuck_of`; `outStuck_of` | Open, Eight, Low, `h : FollSoon`, or `h : OutSoon`, up to `T₁`, `hE` from `T₁` on | PROVED: `FollStuck`; `OutStuck`; `tieEpochs` |
| `HomeStuck.homeSoon`; `OutStuck.outSoon`; `FollStuck.follSoon`; `MeetsStuck.meetsSoon`; `EndStuck.endSoon` | `h`, the smaller residual | PROVED: the residual of 7889 |
| `OneOff`, `RiftAt`, `Rift`, `AimLeft`, `StuckOld`, `EndStuck`, `MeetsStuck`, `FollStuck`, `OutStuck`, `HomeStuck`, `stuckEpochs`, `shutStuckEpochs`, `tieEpochs`, `fullEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  `look_oneOff` follows the proof of `SevenLastFalls.look_read`, `half_off` that of `SevenLastHomeOutCalled.look_half`, `rift_ends` that of `SevenLastHomeOutMeets.low_ends`, and
`RiftAt.level` that of `Mark.level`: these do not give the statements needed here.  In `HomeStuck` the residual keeps `SoonOld` beside `StuckOld`, so that it is contained in `HomeSoon`.

**Not covered here.**

* **`StuckOld`**: a service on `H` is read while some robot has an old target.  Nothing is proved from there on; neither a run that reaches it is given, nor a proof that there is none.  What can be pending:
  * a follower, with any old target, in either half; both leaders at rest or not;
  * a leader whose half holds `H` with one colour, its target straight below (then `Sunk` applies: a `Dip` comes);
  * a leader with its target `Below` whose half has all its resting followers on their rows;
  * a leader with its target `Below` whose half has all its resting followers on `H` and does not hold `H`, since others of this half are pending.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  Leaders that are `Apart` in a `Level` state.
* **`HalfServed`**, with `l` anywhere: taken over as it is.
* **`Meets` with too few followers at rest on `H`**, both leaders at rest at their ends or not:
  * two colours or more among the followers, and neither `Split` for the half of `l'` nor `Firm` holds.  This includes halves that hold `H` with one colour each, the same one, and the case that only one or two followers rest on `H`;
  * one colour, and there is no `Pair`.
* **`Meets` with the other leader `l` inside, with its place or its target, or above `H` on its base column, or with a target above `H`**: if the half of `l'` is `Split`, only `HalfServed` is reached; if it is not, nothing is proved, but for one colour with a `Pair` and `l` not
  inside (`pair_ends`).
* **`Meets` with `l` going down on its base column** or outside: if its half does not hold `H` and has no rift, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`, nothing is proved; if its half holds `H` with one colour, only `Dip` is reached, but for a
  `Level` state whose leaders are not `Apart`.
* **`Back`** with no follower at rest on `H`; **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* Whether `MeetsStuck` occurs at a first last step: neither a run with it is given, nor a proof that there is none.  That the new residuals are strictly smaller, that is, that a run reaches a state that was taken out, is not proved.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean`.  If the targets of both leaders are off their base columns, `HomeStuck` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutSoon

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLooseReturn (LastRise)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Past Falsely goneEpochs look_out)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (keptEpochs)
open SevenLastHomeOutServed
open SevenLastHomeOutSwing

/-! ## 1. One view of a follower: only one colour is off its rows -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **What a follower `i` that moves has read** while the leaders are on their base columns: every other follower is within `1/4` of its row under `X`, and so is `i` with the colour `a`; and if `i` is off its row, every other follower that is off its row has the colour `a`. -/
def OneOff (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (a : Fin m) (X : ℝ) : Prop :=
  a ∈ palette col ∧ (∀ f, f ≠ i → Foll n (x f).1 → |gap col x X f| ≤ 1 / 4) ∧ |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧
    ∀ f, f ≠ i → Foll n (x f).1 → gap col x X f ≠ 0 → (x i).2 - row X (rk (palette col) a) ≠ 0 → col f = a

/-- One look of a follower while the leaders are on their base columns: it stays, or it has read `OneOff`. -/
theorem look_oneOff (h : Team x col e) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, OneOff col x i a X := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, -⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨⟨⟨-, hP, -⟩, hL⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ insert (((x i).1, (0 : ℝ)), a) Q := fun hf => Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ insert (((x i).1, (0 : ℝ)), a) Q := Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  refine .inr ⟨a, X + (x i).2, ha, fun f hfi hf => ?_, ?_, fun f hfi hf h1 h2 => ?_⟩
  · rw [← offs f]; exact (hP _ (mem hfi) hf).1
  · rw [← offi]; exact (hP _ own hi).1
  · exact hL _ (mem hfi) _ own hf hi (by rw [offs f]; exact h1) (by rw [offi]; exact h2)

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k i x y p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X β : ℝ}

/-- **A look of a follower of the half of `l'`**, while `l'` is not inside: it stays, or it has read `OneOff`. -/
theorem half_off (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1) (hi : Fo r α c i) (ho : Own b' (plc r α c 0 i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a X, OneOff w.1.col (plc r α c t) i a X := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -⟩
  · exact .inl h
  · exact look_oneOff tm hi'.foll hT h
  · exfalso
    have hβ : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) hoβ (by rw [D.column t hi]; exact ho)
    subst hβ
    rcases D.third hp with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact D.ne h.symm
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')

/-! ## 2. A rift in the half of a leader -/

/-- **A rift**: two followers of the half of the base `b'` rest, `g` on `H` and `k` on its own row under `H`. -/
structure RiftAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (g k : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c g ∧ Fo r α c k
  own : Own b' (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 k).1
  top : At r α c H t g
  low : At r α c (rowOf w.1.col H k) t k

/-- The half of the base `b'` has a rift. -/
def Rift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (t : ℕ) : Prop := ∃ g k, RiftAt r α c b' H g k t

theorem rank_one_le (k : Fin w.1.n) : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)

theorem RiftAt.ne (h : RiftAt r α c b' H g k t) : g ≠ k := by
  rintro rfl
  have h1 := h.top.1.symm.trans h.low.1
  have := rank_one_le (w := w) g
  unfold rowOf row at h1; linarith

/-- With a rift the followers are not on one height. -/
theorem RiftAt.no_home (h : RiftAt r α c b' H g k t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨Z, hZ⟩
  have h1 := h.top.1.symm.trans (hZ.1 g (D.inner t h.foll.1))
  have h2 := h.low.1.symm.trans (hZ.1 k (D.inner t h.foll.2))
  have := rank_one_le (w := w) k
  unfold rowOf row at h2; linarith

/-- The follower on `H` reads no height. -/
theorem RiftAt.top_still (h : RiftAt r α c b' H g k t) (D : Duo r α c e b b' l l') {a : Fin w.1.m} : ¬ OneOff w.1.col (plc r α c t) g a X := by
  rintro ⟨ha, V, o, -⟩
  obtain ⟨v1, v2⟩ := abs_le.1 (V k h.ne.symm (D.inner t h.foll.2).foll)
  obtain ⟨o1, o2⟩ := abs_le.1 o
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
  unfold gap at v1 v2
  rw [h.low.1] at v1 v2
  rw [h.top.1] at o1 o2
  unfold rowOf row at v1 v2
  unfold row at o1 o2
  linarith

/-- The follower on its row reads no height: the two offsets differ by a half, so both are exactly `1/4`, and two colours are off their rows. -/
theorem RiftAt.low_still (h : RiftAt r α c b' H g k t) (D : Duo r α c e b b' l l') {a : Fin w.1.m} : ¬ OneOff w.1.col (plc r α c t) k a X := by
  rintro ⟨-, V, o, one⟩
  have fg := (D.inner t h.foll.1).foll
  have v := V g h.ne fg
  have one := one g h.ne fg
  have k1 := rank_one_le (w := w) k
  unfold gap at v one
  rw [h.top.1] at v one
  rw [h.low.1] at o one
  unfold rowOf row at v o one
  obtain ⟨v1, v2⟩ := abs_le.1 v
  obtain ⟨o1, o2⟩ := abs_le.1 o
  rcases Nat.lt_or_ge (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col k) + 1) with q | q
  · have q' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col k) + 1 := by exact_mod_cast q
    have := one (fun h => by linarith) (fun h => by linarith)
    rw [← this] at o1 o2; linarith
  · have q' : (rk (palette w.1.col) (w.1.col g) : ℝ) + rk (palette w.1.col) (w.1.col k) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast q
    have := one (fun h => by linarith) (fun h => by linarith)
    rw [← this] at o1 o2; linarith

/-- Who rests and stays when it looks still rests at the same height. -/
theorem at_next (D : Duo r α c e b b' l l') {Z : ℝ} (h : At r α c Z t i) (hs : r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) : At r α c Z (t + 1) i := by
  obtain ⟨h1, h2⟩ := h
  rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · unfold At
    rw [e1, e2]
    exact ⟨by show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) = Z; rw [h1, h2]; ring, h2⟩
  · unfold At
    rw [hs hl, e1]; exact ⟨h1, h1⟩

/-- **A rift lasts** as long as the leader of this half is not inside, whatever the other robots do. -/
theorem RiftAt.next (h : RiftAt r α c b' H g k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1) : RiftAt r α c b' H g k (t + 1) :=
  ⟨h.foll, h.own, at_next O.duo h.top fun hl => (half_off O ht h0 h.foll.1 h.own.1 hl).resolve_right fun ⟨_, _, V⟩ => h.top_still O.duo V,
    at_next O.duo h.low fun hl => (half_off O ht h0 h.foll.2 h.own.2 hl).resolve_right fun ⟨_, _, V⟩ => h.low_still O.duo V⟩

/-- **A good view of any leader beside a rift** in the half of `l'`, with `l'` `Beneath` its home line: `l'` is exactly at its end. -/
theorem RiftAt.level (h : RiftAt r α c b' H g k t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (P : Beneath b' H (plc r α c t l')) :
    plc r α c t l' = (b', H) := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' P.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have g1 := rank_one_le (w := w) g
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  swap
  · exfalso
    have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj β hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    obtain ⟨a1, a2⟩ := abs_le.1 (near h.foll.1)
    obtain ⟨a3, a4⟩ := abs_le.1 (near h.foll.2)
    unfold gap at a1 a2 a3 a4
    rw [h.top.1] at a1 a2
    rw [h.low.1] at a3 a4
    unfold rowOf row at a1 a2 a3 a4
    linarith
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have hrow : rowOf w.1.col Z g ≤ Z := by unfold rowOf row; linarith
  have gH := h.top.1
  have le : H ≤ Z := by rcases (Sv.foll g (D.inner t h.foll.1).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  obtain rfl : Z = H := le_antisymm (top ▸ beneath_le P o) le
  exact Prod.ext home' top

/-- `Below` its home line beside a rift of its half, no leader has a good view. -/
theorem RiftAt.blind (h : RiftAt r α c b' H g k t) (D : Duo r α c e b b' l l') (hz : Below b' H (plc r α c t l')) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  have h1 := h.level D hp hS hz.beneath
  rw [h1] at hz
  exact end_not_below D.b0' hz

/-- **An old target of a leader beside a rift of its half ends the start.**  The target is `Below` the home line, the place not above it and not inside.  Nothing is asked of the other leader, of the other half, or of the other followers. -/
theorem rift_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Rift r α c b' H s) (hp : Beneath b' H (plc r α c s l')) (hz : Below b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, F⟩ := S
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have hg := F.foll.1
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l')) ∧ RiftAt r α c b' H g k τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next O (by omega) i1.1⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2.beneath b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i3.no_home D) (i3.blind D i2 (D.lead' τ)) hg i3.top.1 i1.1 i1.2 with k | ⟨k1, k2, k3⟩
        · exact .of_past k
        · rcases i1.1.eq_or_lt with z | z
          · have := i2.lt z.symm
            refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
            rw [k1, ← z, min_eq_right (by norm_num)]; linarith
          · rw [k3 z]; exact i2
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Below b' H (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run τ (by omega) (by omega)).1.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ hg (fun τ a1 a2 => (run τ (by omega) a2).2.no_home D)
    (fun τ a1 a2 _ => (run τ (by omega) a2).2.blind D (low τ a1 a2) (D.lead' τ)) (fun τ a1 a2 => (run τ (by omega) a2).2.top) (epochs_earlier (by omega) hE)

/-- **Beside a rift of its half a leader at its end has only good views**: one bad look, and the start is over in time. -/
theorem rift_look (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Rift r α c b' H t) (hp : plc r α c t l' = (b', H)) (hl : r.Looks t l')
    (hE : r.EpochsBetween (goneEpochs J N) (t + 1) T) : Snd w.1.col (plc r α c t) l' := by
  have D := O.duo
  have hT := epochs_le hE
  by_contra hS
  obtain ⟨g, k, F⟩ := S
  have P : Beneath b' H (plc r α c t l') := by rw [hp]; exact beneath_end b' H D.b0'
  refine rift_ends O hB hN hJ ⟨g, k, F.next O (by omega) P.1⟩ (by rw [(D.look hl).2.1]; exact P) (look_end O (by omega) hl (F.no_home D) hS F.foll.1 F.top.1 hp) hE

/-! ## 3. The start is not over yet at such a state -/

/-- **An old target of a leader `Below` its home line, both leaders at their ends, beside a `Mark`: the start is not over.**  So the states that `rift_ends` takes out of the residual are not over at `t`; they are over later. -/
theorem old_open (D : Duo r α c e b b' l l') (M : Mark r α c t x y) (en : plc r α c t l = (b, H)) (en' : plc r α c t l' = (b', H)) (hz : Below b' H (tgt r α c t l')) : ¬ Over r α c t := by
  have o0 : offs b (plc r α c t l).1 = 0 := by rw [en]; exact offs_base D.b0
  have o0' : offs b' (plc r α c t l').1 = 0 := by rw [en']; exact offs_base D.b0'
  rintro (h | h | ⟨Z, h, -⟩)
  · have h2 := h.2 (fun i => if i = l' then 1 else 0) fun i => by
      by_cases h : i = l'
      · simp only [h, ite_true]; norm_num
      · simp only [h, ite_false]; norm_num
    obtain ⟨-, -, Z, h3, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    have tm := SevenLastMono.team_in D o0.le o0'.le
    have lt' : Leads (tgt r α c t) b' l' := Settle.same_lead D.n5 (D.cells t) (fun j => ((D.stay t).2 j).2) (D.lead' t)
    have out : offs b' (tgt r α c t l').1 ≤ 0 := by
      have h4 := (h2.1 b' (D.lead' t).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l'))
        (by simp only [ite_true, one_mul, add_sub_cancel]; exact lt'.2)).2
      simp only [ite_true, one_mul, add_sub_cancel] at h4
      by_contra h5
      refine h4 ?_
      unfold Outside; rw [ite_eq_right D.b0']
      have h5 := not_le.1 h5
      unfold offs at h5; rw [ite_eq_right D.b0'] at h5; exact h5
    have hb : (tgt r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm out hz.1).trans (offs_base D.b0').symm)
    rcases h3 with ⟨S, -⟩ | F
    · obtain ⟨f, hf, ho, a, a', a0, a1, a0', a1', ex, ey, -⟩ := S.lead b' l' (D.lead' t)
      have ex : plc r α c t l' = _ := ex
      have ey : tgt r α c t l' = _ := ey
      have e1 := Service.onWay_col tm (D.lead' t).1 hf ho a0 a1 (by rw [← ex, en'])
      have e2 := Service.onWay_col tm (D.lead' t).1 hf ho a0' a1' (by rw [← ey, hb])
      rw [e1] at ex
      rw [e2] at ey
      rw [ey, ← ex, en'] at hz
      exact end_not_below D.b0' hz
    · exact M.2.2.1 (one_hue (F.foll x (D.inner t M.1).foll).2.1 (F.foll y (D.inner t M.2.1).foll).2.1 M.2.2.2)
  · have h1 : offs b' (plc r α c t l').1 = 2 / 5 := (h b' l' (D.lead' t)).1.1
    rw [o0'] at h1; norm_num at h1
  · obtain ⟨Z, hZ⟩ := SevenMixed.home_x.1 ⟨Z, h⟩
    obtain ⟨β, p, hp, hne⟩ := hZ.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (congrArg Prod.fst en)
    · exact hne (congrArg Prod.fst en')

/-! ## 4. The residual at one time -/

/-- **What is left of the target of a leader** `l'` that is at its end: the target is this end; or it is `Below` the home line, and the half of `l'` does not hold `H` with two colours and has no rift; and if it holds `H`, the target is straight below. -/
def AimLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  tgt r α c t l' = (b', H) ∨
    ((Below b' H (tgt r α c t l') ∧ ¬ Split r α c b' H t) ∧ ¬ Rift r α c b' H t ∧ (HalfHolds r α c b' H t → (tgt r α c t l').1 = b'))

/-- **`AimLeft` from `SoonOld`'s condition on a leader**, with `1 + goneEpochs` left. -/
theorem aim_left (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : Beneath b' H (plc r α c t l')) (h : tgt r α c t l' = (b', H) ∨ (Below b' H (tgt r α c t l') ∧ ¬ Split r α c b' H t))
    (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : AimLeft r α c b' l' H t := by
  have D := O.duo
  refine h.imp id fun h => ⟨h, fun S => rift_ends O hB hN hJ S hp h.1 (epochs_fewer hE (Nat.le_add_left _ _)), fun S => ?_⟩
  rcases h.1.1.eq_or_lt with z | z
  · exact offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm)
  · exact (past_half O hB hN hJ S hp (past_of_below h.1 z) hE).elim

/-- **Without a rift the followers of the half that rest are all on `H`, or all on their rows.** -/
theorem no_rift (h : ¬ Rift r α c b' H t) (rows : ∀ f, Fo r α c f → (plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f) :
    (∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f → At r α c H t f) ∨
      ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f → At r α c (rowOf w.1.col H f) t f := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨k, k1, k2, k3, k4⟩, g, g1, g2, g3, g4⟩ := hc
  have hk := (rows k k1).resolve_left fun h => k4 ⟨h, by rw [k3]; exact h⟩
  have hg := (rows g g1).resolve_right fun h => g4 ⟨h, by rw [g3]; exact h⟩
  exact h ⟨g, k, ⟨g1, k1⟩, ⟨g2, k2⟩, ⟨hg, by rw [g3]; exact hg⟩, ⟨hk, by rw [k3]; exact hk⟩⟩

/-- **The residual, a condition on the state at `t` alone** (and that a leader looks): both leaders are exactly at their ends, `Firm` holds, a leader has a good view, every follower is on `H` or on its own row under `H`; some robot has an old target; and for each leader
`AimLeft`. -/
structure StuckOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  firm : Firm r α c b b' H t
  home : plc r α c t l = (b, H) ∧ plc r α c t l' = (b', H)
  view : ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p
  rows : ∀ f, Fo r α c f → (plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f
  old : ∃ i, tgt r α c t i ≠ plc r α c t i
  lead : AimLeft r α c b l H t
  lead' : AimLeft r α c b' l' H t

/-- **`StuckOld` at `σ` is `SoonOld` with `s = σ`.** -/
theorem StuckOld.soonOld (h : StuckOld r α c b b' l l' H σ) (D : Duo r α c e b b' l l') : SoonOld r α c b b' l l' H σ σ := by
  have aim : ∀ {β : ℝ} {p}, β ≠ 0 → AimLeft r α c β p H σ → Beneath β H (tgt r α c σ p) := fun h0 h => by
    rcases h with h | h
    · rw [h]; exact beneath_end _ H h0
    · exact h.1.1.beneath
  refine ⟨⟨⟨le_rfl, h.firm, ⟨by rw [h.home.1]; exact beneath_end b H D.b0, by rw [h.home.2]; exact beneath_end b' H D.b0'⟩, ⟨aim D.b0 h.lead, aim D.b0' h.lead'⟩, fun f _ => .inl (way_zero r α c σ f)⟩,
    h.home, h.view, h.rows, h.old⟩, fun hE => ?_, fun τ a1 a2 => absurd a2 (not_lt.2 a1), h.lead.imp id And.left, h.lead'.imp id And.left⟩
  obtain ⟨u, E, h5⟩ := hE
  obtain ⟨v, v1, v2, -⟩ := look_first D E l
  have := epochs_le h5
  omega

/-- **`SoonOld` at `σ`, with `1 + goneEpochs` left: over in time, or `StuckOld` at `σ`.** -/
theorem stuck_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SoonOld r α c b b' l l' H s σ) (hE : r.EpochsBetween (1 + goneEpochs J N) σ T) : StuckOld r α c b b' l l' H σ :=
  ⟨h.good.under.firm, h.good.home, h.good.view, h.good.rows, h.good.old, aim_left O.symm hB.symm hN hJ h.good.under.place.1 h.lead hE, aim_left O hB hN hJ h.good.under.place.2 h.lead' hE⟩

/-- **The state that is taken out is not over yet**: `SoonOld`, and the target of `l'` is `Below` its home line (beside a rift or not). -/
theorem soon_open (D : Duo r α c e b b' l l') (h : SoonOld r α c b b' l l' H s σ) (hz : Below b' H (tgt r α c σ l')) : ¬ Over r α c σ := by
  have hF := h.good.under.firm
  have M : ∃ x y, Mark r α c σ x y := by
    rcases hF with (⟨g, k, q, C, F, ne⟩ | ⟨g, k, q, C, F, ne⟩) | ⟨g, k, q, g', k', q', ⟨C, F⟩, ⟨C', F'⟩, ne⟩ | A
    · exact ⟨q, g, mark_of C F ne⟩
    · exact ⟨q, g, mark_of C F ne⟩
    · exact ⟨g, g', C.foll.1, C'.foll.1, ne, by rw [F.1.1, F'.1.1]; norm_num⟩
    · obtain ⟨x, y, -, -, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := A l
      exact ⟨x, y, x1, y1, ne, by rw [x2.1, y2.1]; norm_num⟩
  obtain ⟨x, y, M⟩ := M
  exact old_open D M h.good.home.1 h.good.home.2 hz

/-- The epochs of `firm_stuck`. -/
def stuckEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := soonEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **Both leaders `Beneath` their home lines, and `Firm`**: over in time, or a state that is `SoonOld` and `StuckOld`. -/
theorem firm_stuck (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Firm r α c b b' H s)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (stuckEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ σ ≤ T, SoonOld r α c b b' l l' H s σ ∧ StuckOld r α c b b' l l' H σ := by
  unfold stuckEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have TT := epochs_le hE₂
  obtain ⟨σ, h1, h2⟩ := firm_soon (O.mono TT) n8 hB hN hJ F p z p' z' hE₁
  exact ⟨σ, h1.trans TT, h2, stuck_of O hB hN hJ h2 (epochs_earlier h1 hE₂)⟩

/-! ## 5. What is left of `EndSoon`, and of case B with both leaders home -/

/-- **`EndSoon`, with `StuckOld` beside `SoonOld`**, and no rift at `τ` in the half of a leader `l` with its target `Below` its home line. -/
structure EndStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  left : EndLeft r α c b b' l l' H τ T
  sunk : Sunk r α c b b' l l' H τ T
  rift : Beneath b H (plc r α c τ l) → Below b H (tgt r α c τ l) → ¬ Rift r α c b H τ
  both : Beneath b H (plc r α c τ l) → Beneath b H (tgt r α c τ l) → Firm r α c b b' H τ →
    ∃ σ ≤ T, (SoonOld r α c b b' l l' H τ σ ∧ StuckOld r α c b b' l l' H σ) ∧ Sunk r α c b b' l l' H σ T ∧ Sunk r α c b' b l' l H σ T

/-- **`EndStuck` is contained in `EndSoon`.** -/
theorem EndStuck.endSoon (h : EndStuck r α c b b' l l' H τ T) : EndSoon r α c b b' l l' H τ T :=
  ⟨h.left, h.sunk, fun p z F => (h.both p z F).imp fun _ k => ⟨k.1, k.2.1.1, k.2.2⟩⟩

/-- The epochs of `endStuck_of`. -/
def shutStuckEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := stuckEpochs n κ ρ B J N S + (goneEpochs J N + keptEpochs J N S)

/-- `EndLeft` at `τ`, and `shutStuckEpochs` from `τ` on: over in time, or `EndStuck`. -/
theorem endStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : EndLeft r α c b b' l l' H τ T)
    (hE : r.EpochsBetween (shutStuckEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : EndStuck r α c b b' l l' H τ T := by
  have D := O.duo
  unfold shutStuckEpochs at hE
  have hE₀ : r.EpochsBetween (goneEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) τ T := epochs_fewer hE (Nat.le_add_left _ _)
  refine ⟨h, sunk_of O n8 hB hN hJ hE₀, fun p z S => rift_ends O.symm hB.symm hN hJ S p z (epochs_fewer hE₀ (Nat.le_add_right _ _)), fun p z F => ?_⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have TT := epochs_le hE₂
  have P' : Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by rw [h.home.1, h.home.2]; exact ⟨beneath_end b' H D.b0', beneath_end b' H D.b0'⟩
  obtain ⟨σ, h1, h2⟩ := firm_stuck (O.mono TT) n8 hB hN hJ F p z P'.1 P'.2 hE₁
  have hE₃ := epochs_earlier h1 hE₂
  exact ⟨σ, h1.trans TT, h2, sunk_of O n8 hB hN hJ hE₃, sunk_of O.symm n8 hB.symm hN hJ hE₃⟩

/-- **What is left of `MeetsSoon`.** -/
structure MeetsStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s τ T : ℕ) : Prop where
  meets : Meets r α c b b' l l' H s τ
  ends : EndStuck r α c b b' l l' H τ T ∨ EndStuck r α c b' b l' l H τ T

/-- **`MeetsStuck` is contained in `MeetsSoon`.** -/
theorem MeetsStuck.meetsSoon (h : MeetsStuck r α c b b' l l' H s τ T) : MeetsSoon r α c b b' l l' H s τ T := ⟨h.meets, h.ends.imp EndStuck.endSoon EndStuck.endSoon⟩

/-- The epochs of `meetsStuck_of`. -/
def tieEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := meetEpochs n κ ρ B J N S + shutStuckEpochs n κ ρ B J N S

/-- **`Meets`: over in time, or `MeetsStuck`.** -/
theorem meetsStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (h : Meets r α c b b' l l' H s τ)
    (hE : r.EpochsBetween (tieEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : MeetsStuck r α c b b' l l' H s τ T := by
  unfold tieEpochs at hE
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨h, (meets_left O n8 hB hN hJ hH h (epochs_fewer hE (Nat.le_add_right _ _))).ends.imp (fun k => endStuck_of O n8 hB hN hJ k hE₂) fun k => endStuck_of O.symm n8 hB.symm hN hJ k hE₂⟩

/-- **What is left of `FollSoon`**: the same, with `MeetsStuck`. -/
structure FollStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Ended r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsStuck r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **`FollStuck` is contained in `FollSoon`.** -/
theorem FollStuck.follSoon (h : FollStuck r α c b b' l l' H s T) : FollSoon r α c b b' l l' H s T :=
  ⟨h.old, h.aim, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, h2.imp (fun h => ⟨h.1, h.2.meetsSoon⟩) id⟩⟩

/-- `FollSoon` up to `T₁`, and `tieEpochs` more: over in time, or `FollStuck`. -/
theorem follStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : FollSoon r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (tieEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : FollStuck r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  refine ⟨h.old, h.aim, h.why.imp (fun h => h.mono le_rfl h1) fun ⟨τ, a1, a2⟩ => ⟨τ, a1.trans h1, a2.imp (fun a => ⟨a.1, ?_⟩) id⟩⟩
  exact meetsStuck_of O n8 hB hN hJ h.old.1.home a.2.meets (epochs_earlier a1 hE)

/-- **What is left of `OutSoon`**: the same, with `FollStuck`. -/
structure OutStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, FollStuck r α c b b' l l' H σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`OutStuck` is contained in `OutSoon`.** -/
theorem OutStuck.outSoon (h : OutStuck r α c b b' l l' X t T) : OutSoon r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.follSoon) id⟩, h4⟩) id⟩

/-- `OutSoon` up to `T₁`, and `tieEpochs` more: over in time, or `OutStuck`. -/
theorem outStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutSoon r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (tieEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutStuck r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, h10⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => follStuck_of O n8 hB hN hJ h hE) fun h => oldLead_mono h hT⟩, h6⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, h10⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutStuck`, or `InLess` as it is. -/
def HomeStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutStuck r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeStuck` is contained in `HomeSoon`.** -/
theorem HomeStuck.homeSoon (h : HomeStuck r α c b b' l l' t T) : HomeSoon r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutStuck.outSoon id⟩

/-- The epochs of `over_or_homeStuck`. -/
def fullEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := wholeEpochs n κ ρ B J N S + tieEpochs n κ ρ B J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeStuck` for one of the leaders. -/
theorem over_or_homeStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeStuck r α c b b' l l' t T ∨ HomeStuck r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold fullEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeSoon D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outStuck_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outStuck_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutSoon
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
