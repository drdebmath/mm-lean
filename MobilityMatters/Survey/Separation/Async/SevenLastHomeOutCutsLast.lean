module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsEnd
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPlunge

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residuals `CutsEnd` and "no `Plunge`" are joined, and `CutsEnd` is cut to `CutsLast`

Hub task 7933, after 7915 (`SevenLastHomeOutCutsEnd.lean`) and 7916 (`SevenLastHomeOutPlunge.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (0) of the task is done, item (3) is cut, items (1) and (2) are open.  `CutsLast` is not shown to
end, nor shown to be impossible, also with exactly two colours.

## Results

1. **`cutsLast_ends`** (a part of item (3), any colours): `l'` is exactly at its end `(b', H)` with an old target outside, not above `H`; in its half one follower rests on `H` and one follower rests on its own row under `H`: over in time.  **Nothing is asked of the
   other followers**, nor of `l`: any of them may have an old target that does not fit.
2. **`CutsLast`**, a condition on one state: `CutsEnd` (a field, so the containment holds by definition), and `split`: if `l'` is exactly at its end with its target outside, there are no two such followers.  `cutsLast_of`: `CutsEnd` is over in time, or it is
   `CutsLast` at the same time.
3. **`cutsLast_rising`, `cutsLast_rising_two`** (item (0)): from `Rising`, over in time, or a `Reunion` or `CutsLast`, and no `Plunge`; with exactly two colours only `CutsLast`.
4. **The residual** (`cutsLast_over_or_home`, item (0)): `CutsLast` in place of `Cuts`, and no `Plunge`.  It is contained in both old ones: `CutsLastHome.bare` (in `HomeBare`) and `CutsLastHome.ends` (in `HomeEnds`).

**What is smaller.**  The states taken out are those of `CutsEnd` with `l'` at its end, its target outside, and two such followers in its half.  No run that reaches one of them is given.

## Why

* **The two followers `f` (on `H`) and `k` (on its row) are frozen until `l'` leaves.**  `l'` at its end is no signal, so its half is not called.  While a leader is outside, and in a homecoming, followers stay.  There is left a look with both leaders on their base
  columns, at a final phase of a height `X`, in which the robot takes some colour `a` for its own (`cutsLast_view`).
* **`f` reads no final phase**: `k` is on its row under `H`, so `|H - X| ≤ 1/4`; and `f`, on `H`, is within `1/4` of a row under `X`, but each row is `3/2` or more below `X`.
* **`k` reads no final phase**: its height above the row of `a` and that of `f` above its row differ by a whole number and a half.  Each is at most `1/4`, so neither is `0`.  Only one colour can be off its row, so `a` is the colour of `f`; and then the difference is
  `3/2` or more.
* **When `l'` leaves**, it is outside and not above `H`, with its target, and `f` rests on `H`: `out_ends` of `SevenLastHomeOutCuts.lean`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsLast_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsLastHome` for one of the two leaders; `cutsLastHomeEpochs` |
| `CutsLastHome.bare`, `CutsLastOut.bare`, `CutsLastLeaves.bare` | `h`, the new residual | PROVED: contained in `HomeBare`, `OutBare`, `BareLeaves` |
| `CutsLastHome.ends`, `CutsLastOut.ends`, `CutsLastLeaves.ends` | `h`, the new residual | PROVED: contained in `HomeEnds`, `OutEnds`, `EndLeaves` |
| `cutsLastOut_of` | `h : OutBare` up to `T₁`, Open, Low, Epochs from `T₁` | PROVED: `CutsLastOut`; `1 + goneEpochs` |
| `cutsLastLeaves_of` | `h : BareLeaves` up to `T₁`, Open, Low, Epochs from `T₁` | PROVED: `CutsLastLeaves`; `1 + goneEpochs` |
| **`cutsLast_rising_two`** | Open, Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsLast` at some `u`; `cutsLastRisingEpochs` |
| **`cutsLast_rising`** | Open, Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsLast` at some `u`; `cutsLastRisingEpochs` |
| **`cutsLast_of`** | `h : CutsEnd` at `t`, Open, Low, Epochs | PROVED: `CutsLast` at `t`; `1 + goneEpochs` |
| **`cutsLast_ends`** | `S : CutsLastParted` at `s`, Open, `hf`, `hk` (`f` and `k` are followers of the half of `l'`), `P0` (the old target of `l'` is outside and not above `H`), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `CutsLastParted.next` | `S : CutsLastParted`, Open, `ht`, `hf`, `hk`, `P0` | PROVED, one event |
| `cutsLast_rest` | Duo, `h` (`i` rests at the height `y`), `stay` (a look of `i` leaves it there) | PROVED, one event |
| `CutsLastParted.look` | `S : CutsLastParted`, Open, `ht`, `hf`, `hk`, `hi` (`i` is `f` or `k`), `hl` (`i` looks) | PROVED, one look |
| `cutsLast_frozen` | `h : Team`, `hf`, `hk` (followers), `fH`, `kH` (their heights: `H`, and the row under `H`), `hi` (`i` is `f` or `k`), `hT` (a look of `i`), `home` (both leaders on their base columns) | PROVED, one look |
| `cutsLast_view` | `h : Team`, `hi` (`i` is a follower), `hT`, `home` as above | PROVED, one look |
| `CutsLastParted`, `CutsLastSplit`, `CutsLast`, `CutsLastLeaves`, `CutsLastOut`, `CutsLastHome`, `cutsLastRisingEpochs`, `cutsLastHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsLast_view` repeats the first part of `SevenLastFalls.look_read`, and keeps the clause that only one colour is off its row, which `SevenLastFalls.Views` does not have.  Section 4 is section 4 of `SevenLastHomeOutPlunge.lean` with the
new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsLast`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  So items (1) (exactly two colours), (2) (`l'` strictly inside) and the rest of (3) are open.  In `CutsLast` there are
  left: `l'` strictly inside, whatever its target; `l'` at its end with an old target inside, or straight down (while its half does not hold `H`); `l'` at its end with an old target outside, an old target of a follower that does not fit, and in the half of `l'` no
  follower that rests on `H` or no follower that rests on its row; `l'` at rest at its end, and an old target of a follower that does not fit.  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H`; nothing new
  is proved for this half.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsLastOut` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsLastHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutCutsLast

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutCuts
open SevenLastHomeOutCutsEnd (CutsEnd cutsEnd_of course_level row_under EndLeaves OutEnds HomeEnds)
open SevenLastHomeOutPlunge (rising_bare risingBareEpochs BareLeaves OutBare HomeBare homeBareEpochs over_or_homeBare)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ H : ℝ} {i f k : Fin n} {z : ℝ × ℝ}

/-- **What a follower `i` that moves has read** while the leaders are on their base columns: it takes `a` for its own colour, and all followers are within `1/4` of their rows under a height `X`; and only one colour is off its row. -/
theorem cutsLast_view (h : Team x col e) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, a ∈ palette col ∧ |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧
      ∀ f, f ≠ i → Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 ∧ (gap col x X f ≠ 0 → (x i).2 - row X (rk (palette col) a) ≠ 0 → col f = a) := by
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
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  refine .inr ⟨a, X + (x i).2, ha, ?_, fun f hfi hf => ⟨?_, fun h1 h2 => ?_⟩⟩
  · have h1 := (hP _ own hi).1
    rwa [offi] at h1
  · have h1 := (hP _ (mem hfi) hf).1
    rwa [offs f] at h1
  · exact hLone _ (mem hfi) _ own hf hi (by rw [offs f]; exact h1) (by rw [offi]; exact h2)

/-- **A follower `f` on `H` and a follower `k` on its row under `H` stay**, if they look while both leaders are on their base columns: neither can read a final phase. -/
theorem cutsLast_frozen (h : Team x col e) (hf : Foll n (x f).1) (hk : Foll n (x k).1) (fH : (x f).2 = H) (kH : (x k).2 = rowOf col H k) (hi : i = f ∨ i = k) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) : z = x i := by
  have pk : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  have fk : f ≠ k := by
    rintro rfl
    rw [fH] at kH
    unfold rowOf row at kH
    linarith
  rcases hi with rfl | rfl
  · -- `f` looks
    rcases cutsLast_view h hf hT home with hz | ⟨a, X, ha, h1, h2⟩
    · exact hz
    exfalso
    have pa : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ha
    have h3 := (h2 k (Ne.symm fk) hk).1
    unfold gap at h3
    rw [kH] at h3
    rw [fH] at h1
    unfold rowOf row at h3
    unfold row at h1
    linarith [(abs_le.1 h1).2, (abs_le.1 h3).1]
  · -- `k` looks
    rcases cutsLast_view h hk hT home with hz | ⟨a, X, ha, h1, h2⟩
    · exact hz
    exfalso
    obtain ⟨h3, h4⟩ := h2 f fk hf
    have g1 : gap col x X f = H - X + rk (palette col) (col f) + 1 / 2 := by unfold gap; rw [fH]; unfold rowOf row; ring
    have g2 : (x i).2 - row X (rk (palette col) a) = H - X + rk (palette col) a - rk (palette col) (col i) := by rw [kH]; unfold rowOf row; ring
    rw [g1] at h3 h4
    rw [g2] at h1 h4
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h3
    -- the two heights differ by a whole number and a half
    have half : (rk (palette col) a : ℝ) ≤ rk (palette col) (col i) + rk (palette col) (col f) ∨ (rk (palette col) (col i) : ℝ) + rk (palette col) (col f) + 1 ≤ rk (palette col) a := by
      rcases Nat.lt_or_ge (rk (palette col) (col i) + rk (palette col) (col f)) (rk (palette col) a) with q | q
      · exact .inr (by exact_mod_cast q)
      · exact .inl (by exact_mod_cast q)
    by_cases z1 : H - X + rk (palette col) (col f) + 1 / 2 = 0
    · rcases half with q | q <;> linarith
    by_cases z2 : H - X + rk (palette col) a - rk (palette col) (col i) = 0
    · rcases half with q | q <;> linarith
    have ca := h4 z1 z2
    rw [← ca] at p1 p2
    linarith

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k i : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X y : ℝ} {P : ℝ × ℝ}

/-! ## 2. `l'` at its end, one follower of its half on `H`, one on its row -/

/-- **The state that lasts until `l'` leaves**: `l'` is at `(b', H)` with the target `P`; `f` rests on `H`, and `k` rests on its row under `H`. -/
structure CutsLastParted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' f k : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', H)
  aim : tgt r α c t l' = P
  high : (plc r α c t f).2 = H ∧ (tgt r α c t f).2 = H
  low : (plc r α c t k).2 = rowOf w.1.col H k ∧ (tgt r α c t k).2 = rowOf w.1.col H k

/-- **A look of `f` or `k` in this state** leaves the robot where it is. -/
theorem CutsLastParted.look (S : CutsLastParted r α c b' H l' f k P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : InHalf r α c b' f) (hk : InHalf r α c b' k) (hi : i = f ∨ i = k)
    (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have mi : InHalf r α c b' i := by rcases hi with h | h <;> rw [h] <;> assumption
  have hi' := D.inner t mi.1
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [S.place]; exact offs_base D.b0'
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact SevenLastHomeOutRising.home_stay hi' hT hH.choose_spec
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z
  have tm := SevenLastMono.team_in D z z'.le
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k', k1, k2, hs, -⟩
  · exact h
  · exact cutsLast_frozen tm (D.inner t hf.1).foll (D.inner t hk.1).foll S.high.1 S.low.1 hi hT h
  · -- a call: `l'` at its end is no signal
    exfalso
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨e1, -⟩ | ⟨e1, e2⟩
    · rw [e1] at own
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) own (by rw [D.column t mi.1]; exact mi.2))
    · rw [e1, e2, z'] at sg
      exact lt_irrefl _ sg

/-- A robot that rests at the height `y`, and stays if it looks, rests there after one event. -/
theorem cutsLast_rest (D : Duo r α c e b b' l l') (h : (plc r α c t i).2 = y ∧ (tgt r α c t i).2 = y) (stay : r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) :
    (plc r α c (t + 1) i).2 = y ∧ (tgt r α c (t + 1) i).2 = y := by
  obtain ⟨h1, h2⟩ := h
  rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2, e1]
    exact ⟨by show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) = y; rw [h1, h2]; ring, h2⟩
  · rw [e1, stay hl]
    exact ⟨h1, h1⟩

/-- **One event**: the state lasts, or `l'` is outside and not above `H`, with its old target, and `f` still rests on `H`. -/
theorem CutsLastParted.next (S : CutsLastParted r α c b' H l' f k P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : InHalf r α c b' f) (hk : InHalf r α c b' k) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) :
    CutsLastParted r α c b' H l' f k P (t + 1) ∨ ((0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ H) ∧ tgt r α c (t + 1) l' = P ∧
      (plc r α c (t + 1) f).2 = H ∧ (tgt r α c (t + 1) f).2 = H) := by
  have D := O.duo
  have h1 := cutsLast_rest D S.high (S.look O ht hf hk (.inl rfl))
  have h2 := cutsLast_rest D S.low (S.look O ht hf hk (.inr rfl))
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
  · have aim : tgt r α c (t + 1) l' = P := e2.trans S.aim
    rw [S.aim, S.place] at e1
    rcases b0.eq_or_lt with h0 | h0
    · refine .inl ⟨?_, aim, h1, h2⟩
      rw [e1, ← h0]
      exact Prod.ext (by show b' + 0 * (P.1 - b') = b'; ring) (by show H + 0 * (P.2 - H) = H; ring)
    · refine .inr ⟨⟨?_, ?_⟩, aim, h1⟩
      · rw [e1]
        show 0 < offs b' (b' + β * (P.1 - b'))
        rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]
        exact mul_pos h0 P0.1
      · rw [e1]
        show H + β * (P.2 - H) ≤ H
        nlinarith [mul_nonneg b0 (sub_nonneg.2 P0.2)]
  · exfalso
    rw [S.aim, S.place] at e0
    have := P0.1
    rw [e0, offs_base D.b0'] at this
    exact lt_irrefl _ this

/-- **`l'` exactly at its end with an old target outside; in its half one follower rests on `H` and one on its row**: over in time.  Nothing is asked of the other followers, nor of `l`. -/
theorem cutsLast_ends (S : CutsLastParted r α c b' H l' f k P s) (O : Opn r α c e b b' l l' T) (hf : InHalf r α c b' f) (hk : InHalf r α c b' k) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → CutsLastParted r α c b' H l' f k P t ∨ ∃ τ, τ ≤ t ∧ ((0 < offs b' (plc r α c τ l').1 ∧ (plc r α c τ l').2 ≤ H) ∧ tgt r α c τ l' = P ∧
      (plc r α c τ f).2 = H ∧ (tgt r α c τ f).2 = H) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with h1 | ⟨τ, h1, h2⟩
      · exact (h1.next O (by omega) hf hk P0).imp id fun h => ⟨t + 1, le_rfl, h⟩
      · exact .inr ⟨τ, by omega, h2⟩
  rcases all x x1 (by omega) with h | ⟨τ, h1, h2, h3, h4⟩
  · have := h.place
    rw [x3, S.aim] at this
    have h0 := P0.1
    rw [this, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact out_ends O hB hN hJ h2 (by rw [h3]; exact P0) hf.1 h4 (epochs_earlier (by omega : τ ≤ u) hE)

/-! ## 3. The cut of `CutsEnd` -/

/-- **In the half of `l'` one follower rests on `H`, and one rests on its own row under `H`**, a condition on one state. -/
def CutsLastSplit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (t : ℕ) : Prop :=
  ∃ f k, (InHalf r α c b' f ∧ InHalf r α c b' k) ∧ ((plc r α c t f).2 = H ∧ (tgt r α c t f).2 = H) ∧ (plc r α c t k).2 = rowOf w.1.col H k ∧ (tgt r α c t k).2 = rowOf w.1.col H k

/-- **The residual of `CutsEnd`, a condition on one state**: `CutsEnd`; and if `l'` is exactly at its end with its target outside, its half is not split between `H` and the rows by two followers that rest. -/
structure CutsLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  ends : CutsEnd r α c b b' l l' H t
  split : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ¬ CutsLastSplit r α c b' H t

/-- **`CutsEnd` is over in time, or it is `CutsLast`** at the same time. -/
theorem cutsLast_of (h : CutsEnd r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : CutsLast r α c b b' l l' H t :=
  ⟨h, fun p o ⟨_, _, ⟨hf, hk⟩, h1, h2⟩ => cutsLast_ends ⟨p, rfl, h1, h2⟩ O hf hk ⟨o, (course_level h.cuts.course O.duo p o).le⟩ hB hN hJ hE⟩

/-- The epochs of `cutsLast_rising`. -/
@[irreducible] def cutsLastRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := risingBareEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsLast`.**  There is no `Plunge`. -/
theorem cutsLast_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsLastRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsLast r α c b b' l l' H u) := by
  unfold cutsLastRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := rising_bare (O.mono h0) n8 hB hN hJ h hE₁
  have E := epochs_earlier h2 hE₂
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsLast_of (cutsEnd_of h3 O h.hues hB hN hJ E) O hB hN hJ E⟩

/-- **With exactly two colours only `CutsLast` is left.** -/
theorem cutsLast_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsLastRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsLast r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsLast_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 4. The residual of case B with both leaders home -/

/-- **`BareLeaves` with `CutsLast` in place of `Cuts`.** -/
def CutsLastLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsLast r α c b b' l l' H τ)))

/-- `CutsLastLeaves` is contained in `BareLeaves`. -/
theorem CutsLastLeaves.bare (h : CutsLastLeaves r α c b b' l l' H s T) : BareLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.ends.cuts⟩⟩

/-- `CutsLastLeaves` is contained in `EndLeaves`. -/
theorem CutsLastLeaves.ends (h : CutsLastLeaves r α c b b' l l' H s T) : EndLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => .inr k.ends⟩⟩

/-- `BareLeaves` up to `T₁`, and `1 + goneEpochs` more: `CutsLastLeaves`. -/
theorem cutsLastLeaves_of (h : BareLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) : CutsLastLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · have E := epochs_earlier a2 hE
    exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsLast_of (cutsEnd_of k O hu hB hN hJ E) O hB hN hJ E⟩⟩

/-- **`OutBare` with `CutsLastLeaves` in place of `BareLeaves`.** -/
structure CutsLastOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsLastLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsLastOut` is contained in `OutBare`. -/
theorem CutsLastOut.bare (h : CutsLastOut r α c b b' l l' X t T) : OutBare r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.bare⟩⟩, k'⟩) id⟩

/-- `CutsLastOut` is contained in `OutEnds`. -/
theorem CutsLastOut.ends (h : CutsLastOut r α c b b' l l' X t T) : OutEnds r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.ends⟩⟩, k'⟩) id⟩

/-- `OutBare` up to `T₁`, and `1 + goneEpochs` more: `CutsLastOut`. -/
theorem cutsLastOut_of (h : OutBare r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) : CutsLastOut r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsLastLeaves_of a3 O hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsLastOut`, or `InLess` as it is. -/
def CutsLastHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsLastOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsLastHome` is contained in `HomeBare`**, the residual of task 7916. -/
theorem CutsLastHome.bare (h : CutsLastHome r α c b b' l l' t T) : HomeBare r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsLastOut.bare id⟩

/-- **`CutsLastHome` is contained in `HomeEnds`**, the residual of task 7915. -/
theorem CutsLastHome.ends (h : CutsLastHome r α c b b' l l' t T) : HomeEnds r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsLastOut.ends id⟩

/-- The epochs of `cutsLast_over_or_home`. -/
def cutsLastHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := homeBareEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsLastHome` for one of the leaders.  This is `over_or_homeBare` with `CutsLast` in place of `Cuts`. -/
theorem cutsLast_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsLastHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsLastHome r α c b b' l l' t T ∨ CutsLastHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsLastHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeBare D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsLastOut_of h O hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsLastOut_of h O.symm hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsLast
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
