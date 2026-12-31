module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeJoin
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeAlone

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns: the state `HomeLeft`, made smaller

Hub task 7813, after 7810 (`SevenLastHomeJoin.lean`) and 7809 (`SevenLastHomeAlone.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `HomeRest`, which is not shown to end, nor
shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them, `l'`, is off its base column.  `X` is the height that the robot reads which looks at `t`
(`Reads`).  A follower is *free* (`Free`) if it is the closest one of the colour of no leader.  It is *sturdy* (`Sturdy`) if its place and its target are within `1/4` of its row under `X`.

## Results

1. **A new criterion on the state at `t`** (`over_of_leaves`), the target of `l'` outside, even `n ≥ 5`, any colours: two free followers on their rows or less than `1/4` below, with such targets; two followers of different colours near their
   rows, with such targets; `l'` at home at `X - 3/4` or lower.  Nothing is asked of the other followers, however far they or their targets are from their rows.  The target of `l` is not inside, or it is anywhere and beside each robot
   two such followers still have different colours (`Ample`, `n ≥ 6`).
2. **Item (1)** (`over_or_homeRest`), even `n ≥ 8`, any colours: over in time, or `HomeRest` at `t` for one of the two leaders.  `HomeRest` is part of `HomeLeft` (`HomeRest.left`).
3. **Item (2), the band** `X - 5/6 < l' ≤ X - 3/4` with the target of `l'` outside: over in time (`over_of_band`) if the reason in `OutLeft` is not `Blocked`, and the target of `l` is not strictly inside
   or not all sturdy followers but one have one colour (not `Lean`).  **`HighAim`** with the target of `l'` outside: over in time (`over_of_outLeft`), unless `Sparse`, or `Lean` with the target of `l` strictly inside.
   `HighAim` with the target of `l'` inside stays open.

**What closes which part of `HomeLeft`.**

| Part of `HomeLeft` | Closed by | What stays |
|---|---|---|
| `OutLeft`, the band | `over_of_leaves` | `Lean` with the target of `l` strictly inside (not shown to occur) |
| `OutLeft`, no follower has the colour of `l` | `over_of_leaves` | only as one of the next rows |
| `OutLeft`, the half of `l` has one colour | `over_of_leaves` | all sturdy followers have one colour |
| `OutLeft`, a foreign colour is read, or far old targets | `over_of_leaves` | `Sparse`: at most one free follower on its row with its target less than `1/4` below, or all sturdy followers have one colour |
| `OutLeft`, `HighAim` | `over_of_leaves` with `still` | `Sparse`, or `Lean` with the target of `l` strictly inside |
| `InLeft`, no follower has the colour of `l` | `over_of_lane` | `l'` is more than `1/2` above some row (`TooHigh`) |
| `InLeft`, the half of `l'` rests at its height, in another colour | `over_of_lane` | `TooHigh` |
| `InLeft`, a foreign colour, far old targets, the half of `l` in one colour, `HighAim`, `l'` at `X - 1/4` or higher | nothing here | all of it; for the last three with `Crest` or `Flat` |

The other accepted criteria add nothing to this, *by hand, not in Lean*:
* `over_of_least` and `over_of_rest` ask, under the same `X`, for near places of all followers, no target more than `1/4` below, at most `n - 7` followers with deeper targets than `d < 1/4`, two colours in the half of `l`, and the target of `l` not
  strictly inside.  So `Sparse`, `Foreign` and `FarAims` fail; and their condition on the way of `l'` excludes `TooHigh`.
* `over_of_aside` is used already in `OutLeft.few`, through `over_of_set`, for the followers on their rows.

## Why

* **While both leaders are home** (`Room`) a follower near its row that looks sees `g` or `g'` exactly on its row, so it reads a height between `X - d` and `X` and takes its own colour; it stays near its row (`Room.foll`).
* **A good view of `l`** is then one of a final phase (`Room.view`): in a service `l'`, which is exactly at home, would be at the reading, so the reading would be `X - 3/4` or lower, and two followers of different colours would be at one height.  So
  `l` stays on its base column (`Room.look`).
* **While `l` is off its base column** a follower moves only if it obeys a signal of `l`.  In a service `l'` would again be at the reading.  In a final phase the follower is on its row, and the signal is the one for this row (`still`).
* **So for one epoch at most the followers near their rows stay there, until `l'` leaves.**  From then on no view is good and no follower gets a new target.  Two followers of different colours near their rows are never at one height, so there is
  no homecoming, and `l'` is blind for ever: `SevenLastHomeAlone.blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame`,
`hH : Low` (at the start no leader is more than `H` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders
exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place; `SevenLastHomeJoin.at_step` gives it under Rooted).  *Short* is `hE` with `leaveEpochs J N = J + N + 6`
epochs from `t` to `T`, *Strip* the same with `stripEpochs`, *Long* with `restEpochs` (`homeEpochs + leaveEpochs`).  *Pair* is `hu`, `hu'`, `hc`, `h`, `h'`: two followers of different colours in the window (`Win`).

`Leaves` at `t`, in full: `d < 1/4` (`small`); `g ≠ g'` (`gg`), free, places and targets at most `d` below their rows and not above (`pair`); the followers of `G` have places and targets at most `1/4 + d` below and `1/4` above their rows (`win`); two of
`G` have different colours (`hue`); `l` and its target not inside, or `6 ≤ n` and `Ample` (`side`); the target of `l'` outside, and `l'` outside too, or exactly on its base column at `X - 3/4` or lower (`way`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRest`** (item 1) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeRest` |
| **`over_of_leaves`** | Duo, Bounds, `Leaves` at `t`, Short | PROVED, over time |
| **`over_of_band`** (item 2) | Duo, Bounds, Home, Read, Sink, `h : OutLeft`, `6 ≤ n`, `free` (not `Blocked`), `aim` (the target of `l` not inside, or not `Lean`), Short | PROVED, over time |
| `over_of_outLeft` | Duo, Bounds, Home, Sink, `h : OutLeft`, `6 ≤ n`, `rich` (not `Sparse`), `aim` as before, Short | PROVED, over time |
| `over_of_inside` | Duo, `8 ≤ n`, Bounds, Home, Read, Sink, `own`, `far` (not `Foreign`, not `FarAims`), `mix` (two colours in the half of `l`), `aim` (the target of `l` not inside), `inw` (that of `l'` inside), `down` (and lower than `l'`), `low` (not `TooHigh`), Strip | PROVED, over time |
| `over_or_outRest` | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, `h : OutLeft` | PROVED: over in time, or `OutRest` |
| `over_or_inRest` | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, Read, `h : InLeft` | PROVED: over in time, or `InRest` |
| `HomeRest.left` | `h : HomeRest` | PROVED |
| `Sparse.one` | `h : Sparse`, Duo, Home, Read, Sink, `own`, `far` (not `Foreign`, not `FarAims`): then all followers have one colour | PROVED, one state |
| `Leaves.next` | `S : Leaves`, Open | PROVED, one event |
| `Leaves.foll` | `S : Leaves`, Open, `hi` (a follower), `h1`, `h2` (place and target in the window) | PROVED, one event |
| `Leaves.calm`, `Leaves.room` | `S : Leaves`; for `room` also Duo, `z` (`l` on its base column), `z'` (`l'` not outside) | PROVED, one state |
| `still` | `Team`, `6 ≤ n`, `n` even, `lead`, `lead'`, `ne`, `two` (the leaders are `l`, `l'`, on two bases), `away` (`l` off its base column), `home'`, `low` (`l'` at `X - 3/4` or lower), `d < 1/4`, `hH`, `hW` (no `HomeX`, no `WaitX`), `hi`, `hT` (a follower and its look), `hg` (a follower beside it at most `d` below its row and not above), `hv` (two others of different colours in the window) | PROVED, one look |
| `Room.foll` | `C : Room`, `hi` (a follower), `hw` (in the window), `hT` (its look) | PROVED, one look |
| `Room.look` | `C : Room`, `hlow` (`l'` at `X - 3/4` or lower), Pair, `hT` (the look of `l`), `hW` (no `WaitX`), `hS` (a good view) | PROVED, one look |
| `Room.view` | `C : Room`, `hlow`, Pair, `hS` | PROVED, one view |
| `Room.homes`, `Room.no` | `C : Room`, `hp` (a leader); for `no` also `hf` (a free follower) | PROVED, one state |
| `no_home` | `d < 1/4`, Pair | PROVED, one state |
| `one_circle` | `hσ`, `hσ'`, `hN`, `hN'`, `s0`, `h1`, `h2` | PROVED: numbers |
| `Win`, `Room`, `Ample`, `Leaves`, `leaveEpochs`, `Sturdy`, `Sparse`, `Lean`, `OutRest`, `Crest`, `Flat`, `TooHigh`, `InRest`, `HomeRest`, `restEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **What follows `HomeRest`**, and which of its cases occur at a first last step.  In full they are:
  * *the target of `l'` outside* (`OutRest`, with all fields of `OutLeft`): `Sparse`; or the target of `l` strictly inside and `Lean`;
  * *the target of `l'` strictly inside* (`InRest`, with all fields of `InLeft`): a foreign colour is read (`Foreign`); far old targets (`FarAims`); or `Crest` or `Flat`, and one of: the half of `l` has one colour; `HighAim` for `l`; `TooHigh`, and then `Flat` only
    with a colour that `l'` does not have.
* **All followers of one colour**, with the target of `l'` outside: `Sparse` holds then, and nothing is shown.
* The cases are not shown to be disjoint, and no run or state with `Leaves`, or with `HomeRest`, is given.  If the targets of both leaders are off their base columns, `HomeRest` is stated for one of them only.
* **`Foreign` in full**: with the target of `l'` inside, the last component of `near_of_reads` (all other followers are near their rows) is not used.
* **A leader off its base column at `t`**, but for `over_of_leaves`, which asks for the state only; and case C (both targets on the base columns).
* **`n = 6`** in `over_or_homeRest` (`over_of_leaves` holds there), odd teams, case A2.1.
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

namespace SevenLastHomeRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base fol_iff)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (Mixed Floor Gone height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims Blocked HighAim OutLeft InLeft HomeLeft homeEpochs)

/-! ## 1. One view, both leaders on their base columns -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Z d : ℝ} {l l' i f f' g g' u u' : Fin n} {z : ℝ × ℝ} {c : Fin m}

/-- **In the window**: a follower at most `1/4 + d` below its row under `X` and at most `1/4` above it. -/
def Win (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (X d : ℝ) (i : Fin n) : Prop := -(1 / 4) - d ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4

/-- **The places**: both leaders exactly on their base columns; two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above.  Nothing is said about the other followers. -/
structure Room (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X d : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  home : (x l).1 = b
  home' : (x l').1 = b'
  small : d < 1 / 4
  gg : g ≠ g'
  free : ∀ i, i = g ∨ i = g' → Free x col b b' l l' i ∧ -d ≤ gap col x X i ∧ gap col x X i ≤ 0

/-- **No homecoming**, if two followers of different colours are in the window: their heights differ. -/
theorem no_home (hd : d < 1 / 4) (hu : Inner n (x u).1) (hu' : Inner n (x u').1) (hc : col u ≠ col u') (h : Win col x X d u) (h' : Win col x X d u') : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => by
  have h1 := hH.1 u hu
  have h2 := hH.1 u' hu'
  have r1 := height col x X u
  have r2 := height col x X u'
  obtain ⟨a1, a2⟩ := h
  obtain ⟨a3, a4⟩ := h'
  exact hc (rk_close (mem_palette col u) (mem_palette col u') (abs_lt.2 ⟨by linarith, by linarith⟩))

namespace Room

theorem homes (C : Room x col e b b' l l' g g' X d) (β : ℝ) (p : Fin n) (hp : Leads x β p) : (x p).1 = β := by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.home, C.home']

theorem no (C : Room x col e b b' l l' g g' X d) (hf : Free x col b b' l l' f) {p : Fin n} (hp : Leads x β p) : ¬ SevenLastHomeWide.Nearest x col β p f := by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hf.2.1, hf.2.2]

/-- **A *Look* of a follower in the window keeps it there**, whatever the other followers do; a free one keeps its height.  The reading is between `X - d` and `X`, as `g` or `g'` is seen exactly on its row. -/
theorem foll (C : Room x col e b b' l l' g g' X d) (hi : Inner n (x i).1) (hw : Win col x X d i) (hT : Turn col x i ρ z) :
    (-(1 / 4) - d ≤ gap col x X i + (z.2 - (x i).2) ∧ gap col x X i + (z.2 - (x i).2) ≤ 1 / 4) ∧ (Free x col b b' l l' i → z.2 = (x i).2) := by
  have sm := C.small
  obtain ⟨w1, w2⟩ := hw
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT C.homes with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, hcall⟩
  · rw [h, sub_self, add_zero]; exact ⟨⟨w1, w2⟩, fun _ => rfl⟩
  obtain ⟨g₀, gi, mg, g1, g2⟩ : ∃ j, j ≠ i ∧ Free x col b b' l l' j ∧ -d ≤ gap col x X j ∧ gap col x X j ≤ 0 := by
    by_cases h : g = i
    · exact ⟨g', fun h' => C.gg (h.trans h'.symm), C.free g' (.inr rfl)⟩
    · exact ⟨g, h, C.free g (.inl rfl)⟩
  have r0 := height col x X i
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have sh := SevenLastHomeFew.gap_shift (col := col) (x := x) (X := X) (Z := Z) g₀
  obtain ⟨v1, v2⟩ := V.others g₀ gi mg.1.foll
  obtain ⟨v3, v4⟩ := abs_le.1 v1
  have ea : a = col i := rk_close V.mem (mem_palette col i) (by
    unfold row at o1 o2
    exact abs_lt.2 ⟨by linarith, by linarith⟩)
  have e0 : gap col x Z g₀ = 0 := by
    by_contra h
    obtain ⟨β', p, hp, hc, -, H, H'⟩ := v2 h
    refine C.no mg hp ⟨hc.symm, fun k hk hkc => ?_⟩
    by_cases hki : k = i
    · rw [hki]; exact H' (by rw [ea, ← hki, hkc, hc])
    · exact H k hki hk.foll (hkc.trans hc)
  have er : row Z (rk (palette col) a) - (x i).2 = gap col x X g₀ - gap col x X i := by
    rw [ea]; unfold row; linarith
  constructor
  · have key : gap col x X i + (z.2 - (x i).2) = gap col x X i + β * ((gap col x X g₀ + s) - gap col x X i) := by
      rw [ez, show row Z (rk (palette col) a) + s - (x i).2 = (row Z (rk (palette col) a) - (x i).2) + s by ring, er]; ring
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    rw [key]
    exact hull w1 w2 (by linarith) (by linarith) b0 b1
  · intro hf
    have near : ∀ {β' p}, Leads x β' p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β'| ≤ |(x k).1 - β'|) → False := fun {β' p} hp hc H =>
      C.no hf hp ⟨(hc.trans ea).symm, fun k hk hkc => by
        by_cases hki : k = i
        · rw [hki]
        · exact H k hki hk.foll (hkc.trans hc)⟩
    have s0 : s = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, H⟩ := hcall h
      exact near hp hc H
    have o0 : (x i).2 - row Z (rk (palette col) a) = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, -, H⟩ := V.own.2 h
      exact near hp hc H
    rw [ez, s0, add_zero, show row Z (rk (palette col) a) - (x i).2 = 0 by linarith, mul_zero, add_zero]

/-- **A good view of `l` is one of a final phase**, if `l'` is at `X - 3/4` or lower and two followers of different colours are in the window: in a service `l'` would be at the reading, and both of them too. -/
theorem view (C : Room x col e b b' l l' g g' X d) (hlow : (x l').2 ≤ X - 3 / 4) (hu : Inner n (x u).1) (hu' : Inner n (x u').1) (hc : col u ≠ col u') (h : Win col x X d u)
    (h' : Win col x X d u') (hS : Snd col x l) : ∃ c ∈ palette col, ∃ Z, InFinal n (palette col) (seenBy col x l c) Z := by
  have sm := C.small
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  swap
  · exact ⟨c, hcK, Ξ, hF⟩
  exfalso
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm C.lead hI
  have top : (x l').2 = Ξ := by
    obtain ⟨f, hf, ho, s, -, -, -, -, -, ex, -⟩ := S.lead b' l' C.lead'
    have hsig : (signalFor col x b' Ξ f).1 ≠ b' := SevenMixed.sig_off C.lead'.1 (C.tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
    have hx := C.home'
    rw [ex] at hx
    have h6 : b' + s * ((signalFor col x b' Ξ f).1 - b') = b' := hx
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Ξ f).1 - b') = 0)).resolve_right (sub_ne_zero.2 hsig)
    rw [ex, hs]; unfold onWay; simp
  have at_top : ∀ f, Inner n (x f).1 → Win col x X d f → (x f).2 = Ξ := fun f hf hw => by
    rcases (S.foll f hf.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, ho, h1, -⟩
    · exact h1
    · have h1 : gap col x Ξ f = 0 := sub_eq_zero.2 h1
      rw [SevenLastHomeFew.gap_shift (X := X)] at h1
      linarith [hw.1]
    · exact absurd ((congrArg Prod.fst h1).symm.trans (C.homes ρ q hq)) (SevenMixed.sig_off hq.1 (C.tm.onCol hf.foll) ho hf.foll (rk_pos (mem_palette col f)) (rk_le _ _))
  have h1 := at_top u hu h
  have h2 := at_top u' hu' h'
  have r1 := height col x X u
  have r2 := height col x X u'
  obtain ⟨a1, a2⟩ := h
  obtain ⟨a3, a4⟩ := h'
  exact hc (rk_close (mem_palette col u) (mem_palette col u') (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- **Then a *Look* of `l` with a good view leaves it on its base column.** -/
theorem look (C : Room x col e b b' l l' g g' X d) (hlow : (x l').2 ≤ X - 3 / 4) (hu : Inner n (x u).1) (hu' : Inner n (x u').1) (hc : col u ≠ col u') (h : Win col x X d u)
    (h' : Win col x X d u') (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hcK, Z, hF⟩ := C.view hlow hu hu' hc h h' hS
  -- a free follower off its row calls `l`, so `g` or `g'` is on its row
  have call : ∀ f, Free x col b b' l l' f → gap col x Z f ≠ 0 → c = col f ∧ ∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - b| ≤ |(x k).1 - b| := fun f hf h0 => by
    have hl := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
    obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hF hf.1 (ne_of C.tm hf.1.foll C.lead) fun h' => h0 (by linarith)
    by_cases hqp : q = l
    · subst hqp
      rw [ite_eq_left rfl] at hcq
      obtain rfl := C.tm.lead_base hq C.lead
      exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll C.lead) hk hc⟩
    · rw [ite_eq_right hqp] at hcq
      exact absurd ⟨hcq.symm, fun k hk hc => hcl k (ne_of C.tm hk.foll C.lead) hk (hc.trans hcq)⟩ (C.no hf hq)
  have hl : ∃ f, Foll n (x f).1 ∧ gap col x Z f = 0 := by
    have hg := (C.free g (.inl rfl)).1
    have hg' := (C.free g' (.inr rfl)).1
    by_contra hn
    push Not at hn
    obtain ⟨c1, k1⟩ := call g hg (hn g hg.1.foll)
    obtain ⟨c2, k2⟩ := call g' hg' (hn g' hg'.1.foll)
    exact C.gg (C.tm.foll_inj hg.1.foll hg'.1.foll (dist_one C.even C.lead.1 (C.tm.onCol hg.1.foll) (C.tm.onCol hg'.1.foll) (le_antisymm (k1 g' hg'.1 (c2.symm.trans c1)) (k2 g hg.1 (c1.symm.trans c2)))))
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT (no_home C.small hu hu' hc h h') hW C.inn hcK hF hl
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

end Room

/-- Two points at distance `1/3` from one centre, the first one on the ray to the second: they are one point. -/
theorem one_circle {σ σ' A A' D D' s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hN : A ^ 2 + D ^ 2 = 1 / 9) (hN' : A' ^ 2 + D' ^ 2 = 1 / 9) (s0 : 0 ≤ s) (h1 : σ * A = s * (σ' * A'))
    (h2 : D = s * D') : s = 1 := by
  have q1 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have q2 : σ' ^ 2 = 1 := by rcases hσ' with rfl | rfl <;> norm_num
  have h3 : A ^ 2 = s ^ 2 * A' ^ 2 := by
    calc A ^ 2 = (σ * A) ^ 2 := by rw [mul_pow, q1, one_mul]
      _ = s ^ 2 * A' ^ 2 := by rw [h1, mul_pow, mul_pow, q2, one_mul]
  have h4 : s ^ 2 = 1 := by rw [h3, h2] at hN; linear_combination 9 * hN - 9 * s ^ 2 * hN'
  have h5 : (s - 1) * (s + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h <;> linarith

/-- **While `l` is strictly inside, or anywhere off its base column, a *Look* of a follower keeps its height**, if `l'` is exactly on its base column, at `X - 3/4` or lower; a free follower `g₀` beside `i` is at most `d` below its row
under `X` and not above; and two followers of different colours beside `i` are in the window.  A follower that moves obeys a signal of `l`.  In a service `l'` would be at the reading, and with it every follower in the window; in a final
phase the follower is on its row already, and the signal is the one for this row. -/
theorem still (tm : Team x col e) (n6 : 6 ≤ n) (even : ¬ Odd n) (lead : Leads x b l) (lead' : Leads x b' l') (ne : b ≠ b') (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (away : (x l).1 ≠ b) (home' : (x l').1 = b') (low : (x l').2 ≤ X - 3 / 4) (hd : d < 1 / 4) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hi : Inner n (x i).1) (hT : Turn col x i ρ z)
    (hg : ∃ g₀, g₀ ≠ i ∧ Inner n (x g₀).1 ∧ -d ≤ gap col x X g₀ ∧ gap col x X g₀ ≤ 0)
    (hv : ∃ v v', v ≠ i ∧ v' ≠ i ∧ (Inner n (x v).1 ∧ Win col x X d v) ∧ (Inner n (x v').1 ∧ Win col x X d v') ∧ col v ≠ col v') : z.2 = (x i).2 := by
  by_contra hz
  obtain ⟨v, v', vi, vi', ⟨mv, wv⟩, ⟨mv', wv'⟩, hc⟩ := hv
  -- two followers of different colours in the window are not at one height
  have apart : ∀ Y, (x v).2 = Y → (x v').2 = Y → False := fun Y h1 h2 => by
    have r1 := height col x X v
    have r2 := height col x X v'
    obtain ⟨a1, a2⟩ := wv
    obtain ⟨a3, a4⟩ := wv'
    exact hc (rk_close (mem_palette col v) (mem_palette col v') (abs_lt.2 ⟨by linarith, by linarith⟩))
  obtain ⟨β, q, Ξ, k, R, r1, r2⟩ := SevenLateSignals.gate_both tm n6 even hW hH hi.foll hT (fun h => hz (by rw [h])) ⟨b, l, lead, away⟩
  obtain ⟨rfl, rfl⟩ : β = b ∧ q = l := (two β q R.lead).resolve_right fun ⟨h1, h2⟩ => by
    subst h1 h2
    exact SevenMixed.sig_off lead'.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans home')
  have sigb : ∀ {f Y}, Foll n (x f).1 → Own b' (x f).1 → (signalFor col x b' Y f).1 ≠ b' := fun {f Y} hf ho =>
    SevenMixed.sig_off lead'.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
  rcases R.leads b' l' lead' ne.symm with ⟨f, hf, ho, s, -, -, ex⟩ | ⟨-, rows⟩
  · -- `l'` is on a ray from its base column, so it is at the reading
    have hs : s = 0 := by
      have h6 : (x l').1 = b' + s * ((signalFor col x b' Ξ f).1 - b') := congrArg Prod.fst ex
      exact (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Ξ f).1 - b') = 0)).resolve_right (sub_ne_zero.2 (sigb hf ho))
    have top : (x l').2 = Ξ := by rw [ex, hs]; unfold onWay; simp
    have at_top : ∀ j, j ≠ i → Inner n (x j).1 → Win col x X d j → (x j).2 = Ξ := fun j ji hj hw => by
      rcases R.other j hj.foll ji with (h | h) | ⟨-, -, γ, p, hp, ho', hne, h⟩
      · exact h
      · have h1 : gap col x Ξ j = 0 := sub_eq_zero.2 h
        rw [SevenLastHomeFew.gap_shift (X := X)] at h1
        linarith [hw.1]
      · rcases two γ p hp with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact absurd h1 hne
        · subst h1 h2
          exact absurd ((congrArg Prod.fst h).symm.trans home') (sigb hj.foll ho')
    exact apart Ξ (at_top v vi mv wv) (at_top v' vi' mv' wv')
  -- all others are on their rows, and the reading is between `X - d` and `X`
  obtain ⟨g₀, gi, mg, g1, g2⟩ := hg
  have eg := rows g₀ mg.foll gi
  have e0 : gap col x Ξ g₀ = 0 := sub_eq_zero.2 eg
  rw [SevenLastHomeFew.gap_shift (X := X)] at e0
  obtain ⟨σ, A, D, hσ, -, hD, hN, -, F⟩ := sig_form lead.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2
  have p1 : (x q).1 = β + σ * A := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.fst this
  have p2 : (x q).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
  have own : ∀ Y, ((x q).1, (x q).2 - (Ξ - Y)) = sig n (palette col).card β Y (x i).1 k := fun Y => by
    rw [F Y]; exact Prod.ext p1 (by simp only [p2]; ring)
  -- a signal that `l` shows is one for `i`, of the rank `k`
  have decode : ∀ {j k' Y}, Foll n (x j).1 → Own β (x j).1 → 1 ≤ k' → k' ≤ (palette col).card → ((x q).1, (x q).2 - (Ξ - Y)) = sig n (palette col).card β Y (x j).1 k' → j = i ∧ k' = k :=
    fun {j k' Y} hj ho k1 k2 h => by
      obtain ⟨-, h1, h2⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := ((x j).1, 0)) (T' := ((x i).1, 0)) lead.1 (tm.onCol hj) (tm.onCol hi.foll)
        ⟨h, k1, k2, ho, hj, by simp⟩ ⟨own Y, R.k1, R.k2, R.own, hi.foll, by simp⟩
      exact ⟨tm.foll_inj hj hi.foll h1, h2⟩
  rcases SevenLastBadInside.gate tm hW hH hi.foll hT with h | ⟨κ, hP, hκ, Y, hI | hF⟩
  · exact hz (by rw [h])
  · -- a service: `l'` is at its reading, so no follower beside `i` is on its row under it
    have top : (x l').2 - (x i).2 = Y := by
      rcases hI.2.2 b' lead'.1 _ (SevenLastBadInside.Shown.mem l') lead'.2 with h | ⟨p, hp, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h
      · obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hp
        have h1 := SevenMixed.sig_off (Ξ := Y) lead'.1 (tm.onCol hf) ho hf (rk_pos (hP j)) (rk_le (palette col) (κ j))
        have e1 : (x l').1 - b' = s * ((sig n (palette col).card b' Y (x j).1 (rk (palette col) (κ j))).1 - b') := e1
        have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((sig n (palette col).card b' Y (x j).1 (rk (palette col) (κ j))).1 - b') = 0)).resolve_right (sub_ne_zero.2 h1)
        rw [hs, zero_mul] at e2
        have e2 : (x l').2 - (x i).2 - Y = 0 := e2
        linarith
    have at_top : ∀ j, j ≠ i → Inner n (x j).1 → (x j).2 = (x l').2 := fun j ji hj => by
      rcases hI.2.1 _ (SevenLastBadInside.Shown.mem j) hj.foll with (h | h) | h
      · have h : (x j).2 - (x i).2 = Y := h
        linarith
      · exfalso
        have h : (x j).2 - (x i).2 = row Y (rk (palette col) (κ j)) := h
        have h' := rows j hj.foll ji
        rw [hκ j ji hj.foll] at h
        unfold rowOf at h'
        unfold row at h h'
        linarith
      · exfalso
        rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases even lead.1 lead'.1 ne) (x j).1 with ho | ho
        · have h1 := SevenLastHomeWide.desc_at tm lead hj.foll ho h
          -- the point is on circles of one radius for both readings, so they agree
          obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form lead.1 (tm.onCol hj.foll) ho hj.foll (rk_pos (hP j)) (rk_le (palette col) (κ j))
          rw [F' Y] at h1
          have a1 : (x q).1 = β + σ' * A' := congrArg Prod.fst h1
          have a2 : (x q).2 - (x i).2 = Y - D' := congrArg Prod.snd h1
          have a3 : A ^ 2 = A' ^ 2 := by
            have : σ * A = σ' * A' := by linarith
            rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> nlinarith
          have a4 : (D - D') * (D + D') = 0 := by linear_combination hN - hN' - a3
          rcases mul_eq_zero.1 a4 with a5 | a5 <;> linarith
        · have h1 := SevenLastHomeWide.desc_at tm lead' hj.foll ho h
          exact SevenMixed.sig_off lead'.1 (tm.onCol hj.foll) ho hj.foll (rk_pos (hP j)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans home')
    exact apart _ (at_top v vi mv) (at_top v' vi' mv')
  · -- a final phase: `i` is on its row, and the signal is the one for it
    rcases hF.2 β lead.1 _ (SevenLastBadInside.Shown.mem q) lead.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
    · exact away h
    · exact away (congrArg Prod.fst h)
    · exact away h
    swap
    · exact away h
    have h1 : (x i).2 - (x i).2 = row Y (rk (palette col) (κ i)) := hr _ (SevenLastBadInside.Shown.mem i) hi.foll
    have h2 : (x g₀).2 - (x i).2 = row Y (rk (palette col) (κ g₀)) := hr _ (SevenLastBadInside.Shown.mem g₀) mg.foll
    rw [hκ g₀ gi mg.foll] at h2
    have eY : Ξ - Y = (x i).2 := by unfold rowOf at eg; unfold row at eg h2; linarith
    rcases h with h | ⟨p, hp, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
    · exact away (congrArg Prod.fst h)
    obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hp
    obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form lead.1 (tm.onCol hf) ho hf (rk_pos (hP j)) (rk_le (palette col) (κ j))
    have e1 : (x q).1 - β = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (κ j))).1 - β) := e1
    have e2 : (x q).2 - (x i).2 - Y = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (κ j))).2 - Y) := e2
    rw [F' Y] at e1 e2
    simp only at e1 e2
    have a1 : σ * A = s * (σ' * A') := by linarith
    have a2 : D = s * D' := by linarith
    have hs : s = 1 := one_circle hσ hσ' hN hN' s0 a1 a2
    obtain ⟨rfl, hk⟩ := decode (Y := Y) hf ho (rk_pos (hP j)) (rk_le _ _) (by
      rw [F' Y, eY]; exact Prod.ext (by simp only; rw [hs] at e1; linarith) (by simp only; rw [hs] at e2; linarith))
    apply hz
    rw [← hk] at r1
    unfold row at r1 h1
    linarith

end static

/-! ## 2. The target of `l'` outside: it leaves within one epoch, and is blind for ever -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i : Fin w.1.n} {G : Fin w.1.n → Prop} {s t T N J : ℕ} {H X d : ℝ}

/-- **Beside each robot `i` two followers of `G` have different colours.** -/
def Ample (col : Fin w.1.n → Fin w.1.m) (G : Fin w.1.n → Prop) : Prop := ∀ i, ∃ v v', v ≠ i ∧ v' ≠ i ∧ G v ∧ G v' ∧ col v ≠ col v'

/-- **What is asked of the state at `t`**, places and targets.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above (`pair`); a set `G` of followers in the window (`win`), two of them of different
colours (`hue`); `l` not inside, nor its target, or `G` is `Ample` (`side`); the target of `l'` outside, and `l'` outside too, or exactly on its base column at `X - 3/4` or lower (`way`).  Nothing is asked of the other followers. -/
structure Leaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (G : Fin w.1.n → Prop) (X d : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  hue : ∃ u u', G u ∧ G u' ∧ w.1.col u ≠ w.1.col u'
  pair : ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ (-d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  win : ∀ i, G i → Inner w.1.n (plc r α c t i).1 ∧ Win w.1.col (plc r α c t) X d i ∧ Win w.1.col (tgt r α c t) X d i
  side : (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∨ (6 ≤ w.1.n ∧ Ample w.1.col G)
  way : 0 < offs b' (tgt r α c t l').1 ∧ (0 < offs b' (plc r α c t l').1 ∨ ((plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ X - 3 / 4))

namespace Leaves

theorem calm (S : Leaves r α c b b' l l' g g' G X d t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  obtain ⟨u, u', hu, hu', hc⟩ := S.hue
  obtain ⟨h1, h2, -⟩ := S.win u hu
  obtain ⟨h3, h4, -⟩ := S.win u' hu'
  exact no_home S.small h1 h3 hc h2 h4

/-- While `l` is on its base column and `l'` not outside the places are those of `Room`, and `l'` is low. -/
theorem room (S : Leaves r α c b b' l l' g g' G X d t) (D : Duo r α c e b b' l l') (z : (plc r α c t l).1 = b) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Room (plc r α c t) w.1.col e b b' l l' g g' X d ∧ (plc r α c t l').2 ≤ X - 3 / 4 := by
  obtain ⟨h1, h2⟩ := S.way.2.resolve_left (not_lt.2 z')
  have z0 : offs b (plc r α c t l).1 ≤ 0 := by rw [z, offs_base D.b0]
  refine ⟨⟨SevenLastMono.team_in D z0 z', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, z, h1, S.small, S.gg,
    fun i hi => ⟨(S.pair i hi).1, (S.pair i hi).2.1⟩⟩, h2⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z0, not_out D.b0' z']

/-- **One event for a follower in the window.** -/
theorem foll (S : Leaves r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) (h1 : Win w.1.col (plc r α c t) X d i)
    (h2 : Win w.1.col (tgt r α c t) X d i) :
    (Win w.1.col (plc r α c (t + 1)) X d i ∧ Win w.1.col (tgt r α c (t + 1)) X d i) ∧ (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
  have D := O.duo
  unfold Win at h1 h2 ⊢
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [e2]
    rw [e3, e4]
    exact ⟨⟨hull h1.1 h1.2 h2.1 h2.2 b0 b1, h2⟩, fun _ => by rw [e2], β, b0, b1, rfl⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [e1]
    have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) := by unfold gap; ring
    rw [e3, e4, e0]
    have stay : tgt r α c (t + 1) i = plc r α c t i → (((-(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 1 / 4) ∧
        -(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4) ∧
        (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2)) := fun h => by
      rw [h, sub_self, add_zero]; exact ⟨⟨h1, h1⟩, fun _ => rfl⟩
    have key : ((-(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 1 / 4) ∧
        -(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4) ∧
        (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := by
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead t) z)
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z')
      by_cases hl : (plc r α c t l).1 = b
      · obtain ⟨h3, h4⟩ := (S.room D hl z').1.foll hi h1 hT
        exact ⟨⟨h1, h3⟩, h4⟩
      -- `l` is strictly inside
      obtain ⟨n6, hG⟩ := S.side.resolve_left fun h => hl (offs_inj D.b0 ((le_antisymm z h.1).trans (offs_base D.b0).symm))
      obtain ⟨v, v', vi, vi', hv, hv', hc⟩ := hG i
      obtain ⟨k1, k2⟩ := S.way.2.resolve_left (not_lt.2 z')
      have pick : ∃ g₀, g₀ ≠ i ∧ Inner w.1.n (plc r α c t g₀).1 ∧ -d ≤ gap w.1.col (plc r α c t) X g₀ ∧ gap w.1.col (plc r α c t) X g₀ ≤ 0 := by
        by_cases h : g = i
        · exact ⟨g', fun h' => S.gg (h.trans h'.symm), (S.pair g' (.inr rfl)).1.1, (S.pair g' (.inr rfl)).2.1⟩
        · exact ⟨g, h, (S.pair g (.inl rfl)).1.1, (S.pair g (.inl rfl)).2.1⟩
      have hz := still (SevenLastMono.team_in D z z') n6 D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) hl k1 k2 S.small S.calm (O.no_wait ht) hi hT pick
        ⟨v, v', vi, vi', ⟨(S.win v hv).1, (S.win v hv).2.1⟩, ⟨(S.win v' hv').1, (S.win v' hv').2.1⟩, hc⟩
      rw [hz, sub_self, add_zero]; exact ⟨⟨h1, h1⟩, fun _ => rfl⟩
    exact ⟨key.1, key.2, 0, le_rfl, zero_le_one, by ring⟩

/-- **The state lasts**, while the start is open. -/
theorem next (S : Leaves r α c b b' l l' g g' G X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Leaves r α c b b' l l' g g' G X d (t + 1) := by
  have D := O.duo
  have hH := S.calm
  have sm := S.small
  refine ⟨S.small, S.gg, S.hue, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨hf, ⟨a1, a2⟩, a3, a4⟩ := S.pair i hi
    obtain ⟨-, h2, β, b0, b1, h3⟩ := S.foll O ht hf.1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [h2 hf]
    rw [h3, h4]
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, hull a1 a2 a3 a4 b0 b1, a3, a4⟩
  · obtain ⟨h1, h2, h3⟩ := S.win i hi
    exact ⟨D.inner (t + 1) h1, (S.foll O ht h1 h2 h3).1⟩
  · refine S.side.imp (fun ⟨s1, s2⟩ => ?_) id
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, s2⟩
      show 0 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]
      nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1]
    · rw [e1]
      refine ⟨s1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        obtain ⟨C, low⟩ := S.room D (offs_inj D.b0 ((le_antisymm z s1).trans (offs_base D.b0).symm)) z'
        obtain ⟨u, u', hu, hu', hc⟩ := S.hue
        obtain ⟨h1, h2, -⟩ := S.win u hu
        obtain ⟨h3, h4, -⟩ := S.win u' hu'
        rw [C.look low h1 h3 hc h2 h4 hT (O.no_wait ht) hS, offs_base D.b0]
      · exact (le_min (by norm_num) s1).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1
  · obtain ⟨o1, o2⟩ := S.way
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨o1, ?_⟩
      rcases b0.eq_or_lt with rfl | b0
      · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' from SevenRowGroups.part_zero]; exact o2
      · left
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have h0 : 0 ≤ offs b' (plc r α c t l').1 := by
          rcases o2 with h | ⟨h, -⟩
          · exact h.le
          · rw [h, offs_base D.b0']
        nlinarith [mul_pos b0 o1, mul_nonneg (sub_nonneg.2 b1) h0]
    · have h1 : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact o1
      have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) h1 D.b0' l'
      rw [e1]
      exact ⟨(lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨hH, hS⟩).1, .inl h1⟩

end Leaves

/-- Epochs from `Leaves` to `Over`: one in which `l'` leaves, one in which `g` comes to rest, and those of a blind leader. -/
def leaveEpochs (J N : ℕ) : ℕ := 1 + (1 + (J + (N + 2 + 1) + 1))

/-- **The start is over in time from `Leaves`**, a statement on the state at `t` only, whatever the scheduler does after `t`; even `n ≥ 5`, any colours, however far the other followers and their targets are from their rows. -/
theorem over_of_leaves (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Leaves r α c b b' l l' g g' G X d t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  obtain ⟨t₂, ⟨t₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  have h2 : t₂' ≤ t₂ := h2
  have h3 := epochs_le hE
  have h4 : t₁ ≤ t₂' := E₂.1
  have all : ∀ τ, t ≤ τ → τ ≤ T → Leaves r α c b b' l l' g g' G X d τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega)
  -- `l'` leaves within one epoch, and never comes back
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l'
  have out : ∀ τ, v ≤ τ → τ ≤ T → 0 < offs b' (plc r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.way.1
    | succ τ hτ ih =>
      intro h
      have h0 := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h0) (neg_lt_zero.2 (all τ (by omega) (by omega)).way.1)
        linarith
      · rw [e1]; exact h0
  -- then no follower gets a new target, and `g` rests after one more epoch
  have mg := (S.pair g (.inl rfl)).1.1
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ g
  have rest : ∀ τ, q ≤ τ → τ ≤ T → plc r α c τ g = plc r α c q g ∧ tgt r α c τ g = plc r α c q g := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, q4.trans q3.symm⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ g with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · refine ⟨?_, e2.trans i2⟩
        rw [e1, i1, i2]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
      · have := SevenLastInsideOld.out_still O (by omega) (D.inner τ mg) hT (D.lead' τ) (out τ (by omega) (by omega))
        exact ⟨by rw [e1]; exact i1, this.trans i1⟩
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := q) O hH hN hJ (D.inner 0 mg) (fun τ a1 a2 => (all τ (by omega) a2).calm)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out τ (by omega) a2) D.b0' l') (fun τ a1 a2 => by rw [(rest τ a1 a2).1, (rest τ a1 a2).2]; exact ⟨rfl, rfl⟩)
    (epochs_earlier (by omega) hE)

/-! ## 3. The smaller residual -/

/-- A follower whose place and target are within `1/4` of its row under `X`. -/
def Sturdy (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c t i).1 ∧ |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4

/-- **Few near targets**: at most one free follower on its row has its target less than `1/4` below it; or all sturdy followers have one colour. -/
def Sparse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∀ g g', OnRow r α c b b' l l' X t g → OnRow r α c b b' l l' X t g' → -(1 / 4) < gap w.1.col (tgt r α c t) X g → -(1 / 4) < gap w.1.col (tgt r α c t) X g' → g = g') ∨
    ∀ u u', Sturdy r α c X t u → Sturdy r α c X t u' → w.1.col u = w.1.col u'

/-- **All sturdy followers but one have one colour.** -/
def Lean (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop := ∃ i, ∀ v v', v ≠ i → v' ≠ i → Sturdy r α c X t v → Sturdy r α c X t v' → w.1.col v = w.1.col v'

/-- **What is left with the target of `l'` outside**: `OutLeft`, and few near targets, or the target of `l` strictly inside while all sturdy followers but one have one colour. -/
structure OutRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : OutLeft r α c b b' l l' X t
  why : Sparse r α c b b' l l' X t ∨ (offs b (tgt r α c t l).1 < 0 ∧ Lean r α c X t)

/-- `l'` is at `X - 1/4` or higher, and exactly one follower of its half is above its row under the height of `l'`. -/
def Crest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  X - 1 / 4 ≤ (plc r α c t l').2 ∧ ∃ j ∈ halfOf (plc r α c t) b', 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0

/-- The whole half of `l'` rests at the height of `l'` and has the colour `a`. -/
def Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (a : Fin w.1.m) (t : ℕ) : Prop :=
  ∀ g ∈ halfOf (plc r α c t) b', w.1.col g = a ∧ (plc r α c t g).2 = (plc r α c t l').2 ∧ (tgt r α c t g).2 = (plc r α c t l').2

/-- **`l'` is too high for the strip**: more than `1/2` above the row of some follower; and above its own row, if both leader colours occur among the followers. -/
def TooHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∃ i, Inner w.1.n (plc r α c t i).1 ∧ rowOf w.1.col X i + 1 / 2 < (plc r α c t l').2) ∧
    ((∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l') → (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) → rowOf w.1.col X l' < (plc r α c t l').2)

/-- **What is left with the target of `l'` strictly inside**: `InLeft`; and a foreign colour is read, or there are far old targets; or `Crest` or `Flat`, with the half of `l` of one colour, or `HighAim` for `l`, or `TooHigh` and then
`Flat` not with the colour of `l'`. -/
structure InRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InLeft r α c b b' l l' X t
  why : Foreign r α c X t ∨ FarAims r α c X t ∨ ((Crest r α c b' l' X t ∨ ∃ a, Flat r α c b' l' a t) ∧
    (¬ Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨ (TooHigh r α c l l' X t ∧ (Crest r α c b' l' X t ∨ ∃ a, a ≠ w.1.col l' ∧ Flat r α c b' l' a t))))

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InRest r α c b b' l l' X t)

/-- It is part of `HomeLeft`. -/
theorem HomeRest.left (h : HomeRest r α c b b' l l' t) : HomeLeft r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h.old⟩, ⟨X, R, .inr h.old⟩]

/-- **Without a foreign colour and far old targets `Sparse` says that all followers have one colour.** -/
theorem Sparse.one (h : Sparse r α c b b' l l' X t) (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t)
    (far : ¬ FarAims r α c X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    ∀ f f', Inner w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c t f').1 → w.1.col f = w.1.col f' := by
  have near := SevenLastHomeJoin.near_all D home home' R own far sink
  rcases h with h | h
  · obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := SevenLastHomeJoin.two_on D home home' R far
    exact absurd (h g g' hg hg' (h1.trans_le h2) h1) gg
  · exact fun f f' hf hf' => h f f' ⟨hf, near f hf⟩ ⟨hf', near f' hf'⟩

/-- **The target of `l'` outside, near targets of a few followers**: over in time from `OutLeft`, if `Sparse` fails and the target of `l` is not strictly inside, or `Lean` fails too.  `sink` is what `at_step` gives. -/
theorem over_of_outLeft (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (h : OutLeft r α c b b' l l' X t) (n6 : 6 ≤ w.1.n) (rich : ¬ Sparse r α c b b' l l' X t)
    (aim : 0 ≤ offs b (tgt r α c t l).1 ∨ ¬ Lean r α c X t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  obtain ⟨h1, h2⟩ := not_or.1 rich
  push Not at h1 h2
  obtain ⟨g, g', hg, hg', a1, a2, gg⟩ := h1
  obtain ⟨u, u', hu, hu', hc⟩ := h2
  have le0 : ∀ {i}, OnRow r α c b b' l l' X t i → gap w.1.col (tgt r α c t) X i ≤ 0 := fun {i} hi => by
    have h3 := sink i hi.1.1
    have h4 := hi.2
    unfold gap at h4 ⊢; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = max (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g') := ⟨_, rfl⟩
  have d1 : -gap w.1.col (tgt r α c t) X g ≤ d := hd ▸ le_max_left _ _
  have d2 : -gap w.1.col (tgt r α c t) X g' ≤ d := hd ▸ le_max_right _ _
  have d0 : 0 ≤ d := by linarith [le0 hg]
  have wide : ∀ {y : Fin w.1.n → ℝ × ℝ} {i}, |gap w.1.col y X i| ≤ 1 / 4 → Win w.1.col y X d i := fun h => ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  refine over_of_leaves (g := g) (g' := g') (G := Sturdy r α c X t) (X := X) (d := d) D hF hH hN hJ ⟨?_, gg, ⟨u, u', hu, hu', hc⟩, fun i hi => ?_, fun i hi => ⟨hi.1, wide hi.2.1, wide hi.2.2⟩,
    aim.imp (fun h => ⟨by rw [home, offs_base D.b0], h⟩) fun h => ⟨n6, fun i => ?_⟩, h.out, .inr ⟨home', h.low⟩⟩ hE
  · rw [hd]; exact max_lt (by linarith) (by linarith)
  · rcases hi with rfl | rfl
    · exact ⟨hg.1, by rw [hg.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg⟩
    · exact ⟨hg'.1, by rw [hg'.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg'⟩
  · unfold Lean at h
    push Not at h
    obtain ⟨v, v', h1, h2, h3, h4, h5⟩ := h i
    exact ⟨v, v', h1, h2, h3, h4, h5⟩

/-- **Item (2), the band**: over in time from `OutLeft` when its reason is not `Blocked`, so for `l'` between `X - 5/6` and `X - 3/4`; the target of `l`
is not strictly inside, or not all sturdy followers but one have one colour (`aim`).  States with `HighAim` are `Blocked`: for them see `over_of_outLeft`. -/
theorem over_of_band (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (h : OutLeft r α c b b' l l' X t) (n6 : 6 ≤ w.1.n) (free : ¬ Blocked r α c b l X t)
    (aim : 0 ≤ offs b (tgt r α c t l).1 ∨ ¬ Lean r α c X t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  simp only [Blocked, not_or, not_not] at free
  obtain ⟨own, far, ⟨u, u', hu, hu', hc⟩, -⟩ := free
  exact over_of_outLeft D hF hH hN hJ home home' sink h n6 (fun hs => hc (hs.one D home home' R own far sink u u' hu.1 hu'.1)) aim hE

/-- **The target of `l'` strictly inside, `l'` low enough**: over in time by the strip for any colours (`over_of_lane`), with followers of the colour of `l` or without. -/
theorem over_of_inside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t)
    (mix : Mixed (plc r α c t) w.1.col b) (aim : 0 ≤ offs b (tgt r α c t l).1) (inw : offs b' (tgt r α c t l').1 < 0) (down : (tgt r α c t l').2 < (plc r α c t l').2) (low : ¬ TooHigh r α c l l' X t)
    (hE : r.EpochsBetween (SevenLastHomeStrip.stripEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  have near := SevenLastHomeJoin.near_all D home home' R own far sink
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := SevenLastHomeJoin.two_on D home home' R far
  have le0 : ∀ {i}, OnRow r α c b b' l l' X t i → gap w.1.col (tgt r α c t) X i ≤ 0 := fun {i} hi => by
    have h3 := sink i hi.1.1
    have h4 := hi.2
    unfold gap at h4 ⊢; linarith
  have lane : ∀ F M, Floor (plc r α c t) w.1.col X F l' l → (∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2) →
      (∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)) → ∃ v ≤ T, Over r α c v := fun F M h3 h4 h5 => by
    refine SevenLastHomeAlone.over_of_lane D n8 hF hH hN hJ (g := g) (g' := g') (X := X) (d := -gap w.1.col (tgt r α c t) X g')
      ⟨by linarith, near, gg, fun i hi => ?_, mix, h3, h4, home, home', aim, inw.le, h5⟩ hE
    rcases hi with rfl | rfl
    · exact ⟨hg.1, hg.2, by linarith, le0 hg⟩
    · exact ⟨hg'.1, hg'.2, by linarith, le0 hg'⟩
  rcases not_and_or.1 low with h | h
  · -- not more than `1/2` above any row: every point of the way inside is lost
    push Not at h
    refine lane _ (plc r α c t l').2 (.inl rfl) h fun β b0 b1 => .inr (.inr ⟨?_, ?_⟩)
    · show offs b' (_ + β * (_ - _)) < 0
      rw [offs_mix D.b0', home', offs_base D.b0']
      nlinarith [mul_neg_of_pos_of_neg b0 inw]
    · show _ + β * (_ - _) ≤ _
      nlinarith [mul_pos b0 (sub_pos.2 down)]
  · -- not above its own row, both leader colours among the followers
    push Not at h
    obtain ⟨k1, k2, h⟩ := h
    refine lane (rowOf w.1.col X l') (row X (palette w.1.col).card) (.inr ⟨rfl, k1, k2⟩) (fun i _ => ?_) fun β b0 b1 => .inr (.inl ?_)
    · have : row X (palette w.1.col).card ≤ rowOf w.1.col X i := SevenLastHomeWide.row_le _
      linarith
    · show _ + β * (_ - _) < _
      nlinarith [mul_pos b0 (sub_pos.2 down)]

/-- The epochs of `over_or_homeRest`. -/
def restEpochs (J N S : ℕ) : ℕ := homeEpochs J N S + leaveEpochs J N

/-- `OutLeft` at the first last step: over in time or `OutRest`. -/
theorem over_or_outRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : OutLeft r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ OutRest r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold restEpochs leaveEpochs; omega))
  refine .inr ⟨h, ?_⟩
  by_contra hw
  obtain ⟨h1, h2⟩ := not_or.1 hw
  exact hO (over_of_outLeft D hF hH hN hJ home home' sink h (by omega) h1 ((lt_or_ge (offs b (tgt r α c t l).1) 0).symm.imp id fun h3 h4 => h2 ⟨h3, h4⟩) (epochs_fewer hE (by unfold restEpochs; omega)))

/-- `InLeft` at the first last step: over in time or `InRest`. -/
theorem over_or_inRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InLeft r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InRest r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold restEpochs homeEpochs; omega)
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold restEpochs leaveEpochs; omega))
  refine .inr ⟨h, or_iff_not_imp_left.2 fun own => or_iff_not_imp_left.2 fun far => ?_⟩
  have near := SevenLastHomeJoin.near_all D home home' R own far sink
  have near' : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun j hj => (near j hj).1
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {f}, f ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t f).1 := fun hf => inner_of tm (mem_half.1 hf).1
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 (D.lead' t).1))
  have shape : Crest r α c b' l' X t ∨ Flat r α c b' l' (w.1.col g) t := by
    rcases SevenLastHomeJoin.half_or_high O n8 hH hN K st first E1 home home' h.inw near' with k | k
    · exact .inr fun f hf => ⟨SevenLastHomeJoin.one_hue (near' f (inn hf)) (near' g (inn hg)) ((k f hf).1.trans (k g hg).1.symm), k f hf⟩
    · exact .inl k
  refine ⟨shape.imp id fun k => ⟨_, k⟩, or_iff_not_imp_left.2 fun mix => or_iff_not_imp_left.2 fun hA => ?_⟩
  have mix := not_not.1 mix
  have aim : 0 ≤ offs b (tgt r α c t l).1 := not_lt.1 fun k => hA ⟨k, SevenLastHomeJoin.high_of_aim O n8 hH hN K st first E1 home home' mix k near'⟩
  refine ⟨by_contra fun low => hO (over_of_inside D n8 hF hH hN hJ home home' R sink own far mix aim h.inw h.down low (epochs_fewer hE (by unfold restEpochs homeEpochs; omega))), ?_⟩
  by_cases hue : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l
  · -- no follower has the colour of a leader
    refine shape.imp id fun k => ⟨_, ?_, k⟩
    exact SevenLastHomeAlone.alone_of D hue l' (SevenRestsShared.not_fol D.n5 (D.cells t) (D.lead' t)) g ((fol_iff D.n5 (D.cells t)).2 (inn hg))
  · rcases h.why with (k | k | k | k) | k | k | k
    exacts [absurd k own, absurd k far, absurd mix k, absurd k hue, absurd k hA, .inl k, .inr k]

/-- **Item (1): case B with both leaders home, a smaller residual.**  Even `n ≥ 8`, any colours: at the first last step `t` after a rest both leaders are exactly on their base columns and the target of one of them is not.  Then the start is
over in time, or `HomeRest` holds at `t`, for one of the two leaders. -/
theorem over_or_homeRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeRest r α c b b' l l' t ∨ HomeRest r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeJoin.over_or_homeLeft D n8 hF hH hN hJ K st first St home home' off (epochs_fewer hE (by unfold restEpochs; omega)) with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (over_or_outRest D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact (over_or_inRest D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact (over_or_outRest D.symm n8 hF hH.symm hN hJ K' st first hE home' home h).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact (over_or_inRest D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
