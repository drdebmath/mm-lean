module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallOwnPend

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `CallOwnPendLeft`, two followers of the half of `l'` on their rows or on `H`

Hub task 8167, after 8154 (`SevenLastHomeOutCallOwnPend.lean`) and 8131 (`SevenLastHomeOutCallOwnRow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: parts of the items (1)(a), (1)(b), (1)(c) and (2) of the task are settled, the answer there is "over in time"; the count `n = 8` of (1)(d) is proved, what follows (1)(d) is not;
no item is closed in full, and items (3) and (4) are not touched.

The words of 8154 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target, else it *rests*.
The *row* of a robot under a level `Y` is `rank + 1/2` below `Y`, where `rank` is the rank of its colour, from `1` to the number of colours; the *lowest row* under `Y` is `colours + 1/2` below `Y`.
A *caller* (`CallStraightCaller` of 8116) is a follower that is the closest one of the colour of a leader to this leader.  This depends only on the columns and the colours, which are fixed in a run.

## Results

1. **`CallOwnOnePair.ends`: over within `J + N + 5` epochs** if `l'` is on its base column, at any height, and there are a level `Y` and two followers `g`, `k` of the half of `l'` with: `g` is no caller and rests on its row under `Y`; `k` is within `1/4` of its row under `Y`, place and target; and
   * the target of `l'` is outside, and `g` and `k` have two colours; or
   * the target of `l'` is not inside, and it is below the lowest row under `Y`.

   **Every other robot may be pending, with any target**: `l`, all followers of its half, and the other followers of the half of `l'`.  Any colours; the leaders may be `Apart`; `StuckOld` is not needed.
2. **`callOwnOneLeft_of`: a smaller residual.**  `CallOwnOneLeft` is `CallOwnPendLeft` of 8154 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `CallOwnOneShut.ends`.  It is a condition on one state (and the fixed columns and colours).  **`over_or_homeCallOwnOne`** is the reduction of case B to it.
3. **`CallOwnOneLeft.rows` (items (1)(a), (1)(b) and (2)): the half of `l'` at rest on its rows under `H`, but for one robot `p`.**  Here `p` is not of this half, or `n ≥ 9`; nothing is asked of `p` or of the half of `l`.  What is left with `l'` pending: its target is on the lowest row under `H` or higher; and if it is outside, this half without `p` has one colour.
4. **`CallOwnOneLeft.top` (item (1)(c), all followers of the half of `l'` at rest on `H`)**: what is left with `l'` pending: this half has one colour, and this is **not the last colour**; the target of `l'` is straight below its end, at most `colours - rank` below `H`.  So with two colours the half has the first one, and the target is at most `1` below `H`.
   `CallOwnOneLeft.tops` is the bound for two followers of one colour at rest on `H`, one of them no caller; the others of the half may be pending.
5. **`callOwnOne_single`, `callOwnOne_eight`: the count `n = 8`** of item (1)(d), so far by hand: if the half of `l'` has no fourth follower, then `n = 8`.

## Why

* **The half of `l'` gets no signal**, since `l'` is never inside.  So `g` and `k` move only when they read a final phase, under some level `X`.
* **`g` stays** (`CallOwnOnePair.look`).  It sees `k` within `1/4` of its row under `X`, so `X` is at most `1/2` off `Y`, and `g` takes its true colour for its own.  Off its row under `X`, or sent beside it, it would be a caller.
* **`k` stays near its row.**  It sees `g`, which is exact under `Y`.  If `X` were not `Y`, then `g` would be off its row under `X`, so it would be a caller.  So `X = Y`.
* **After `l'` has gone it has no good view** (`CallOwnOnePair.blind`).  Outside this is clear.  On its base column at a height `m` below the lowest row under `Y`: a service has the level `m`; `g` is above `m`, so it is on its row under `m`, and then `m = Y`.  In a final phase under `X` the leader `l'` is not below the lowest row under `X`
  (`callOwnOne_lowest`), so `X < Y`; then `g` is above its row under `X` and calls the other leader `l`, so it is a caller.
* **It is never a homecoming** (`CallOwnOnePair.no_home`): `g` and `k` are at two heights, or `l'` is below `g`.  A bad look keeps `l'` where it is or takes it further out or down, so all this lasts, and `blind_over` of `SevenLastHomeAlone.lean` ends the start.
* **Followers on `H`**: those of the colour `a` are on their row under `Y = H + rank a + 1/2`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Pair* is `S : CallOwnOnePair` at `t`; *Gone* is `G : CallOwnOneGone` at `t`; *Side* is `z` (`l'` is not inside at `t`); *Left* is `h : CallOwnOneLeft` at `t`; *Old target* is `hz` (the target of `l'` is not its end); *Top* is `top` (all followers of the half of `l'` rest on `H`).
`hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callOwnOne_caller` | Duo, `hf` (`f` is a follower), `hp : Leads` (`p` is a leader), `cp` (`p` has the colour of `f`), `cl` (`f` is the closest one of this colour) | PROVED: `f` is a caller |
| `CallOwnOnePair.look` | Pair, Open, Now, Side, `hi` (`i` is `g` or `k`), `hl` (it looks) | PROVED: its new target is within `1/4` of its row under `Y`, and on it for `g` |
| **`CallOwnOnePair.next`** | Pair, Open, Now, Side | PROVED: Pair at `t + 1` |
| `callOwnOne_floor`, `callOwnOne_floor_le` | none | PROVED: the lowest row is not above any row, nor above the level |
| `CallOwnOneGone.side` | Gone | PROVED: Side |
| `CallOwnOnePair.no_home` | Pair, Duo, Gone | PROVED: no homecoming |
| `callOwnOne_lowest` | Duo, `tm : Team`, `home'` (`l'` is on its base column), `hI : InFinal` (what `l'` sees, under `X`) | PROVED: `l'` is not below the lowest row under `X` |
| **`CallOwnOnePair.blind`** | Pair, Duo, Gone | PROVED: `l'` has no good view |
| `CallOwnOnePair.gone` | Pair, Duo, Gone | PROVED: Gone at `t + 1` |
| `CallOwnOnePair.gone_ends` | Pair and Gone at `s`, Open, Low, `hE` (`J + (N + 2 + 1) + 1`) | PROVED: contradiction |
| **`CallOwnOnePair.ends`** | Pair at `s`, `en` (`l'` is on its base column), `aim : CallOwnOneAim` (its target), Open, Low, `hE` (`1 + (J + (N + 2 + 1) + 1)`) | PROVED: contradiction |
| `callOwnOne_fourth` | Duo, `n9 : 9 ≤ n` | PROVED: the half of `l'` has a follower besides any three robots |
| **`callOwnOne_eight`** | Duo, Eight, `last` (every follower of this half is one of three robots) | PROVED: `n = 8` |
| **`callOwnOne_single`** | `h : CallOwnPendLeft` at `t`, Open, Eight, Old target, `only` (no follower but `p` is pending), `hq`, `hg`, `qp`, `gp` (`q`, `g` are of the half of `l'` and not `p`), `qH` (`q` is on `H`), `gR` (`g` is on its row) | PROVED: `n = 8`, `p` is of this half, and `p` is on `H` or aims `1` or more above its row |
| `callOwnOne_calm` | Duo, Eight, `hp` (`p` is not of the half of `l'`, or `n ≥ 9`) | PROVED: a follower of this half is no caller and is not `p` |
| **`CallOwnOneShut.ends`** | `S : CallOwnOneShut` at `t`, `en`, Open, Low, `hE` (as for `CallOwnOnePair.ends`) | PROVED: contradiction |
| `CallOwnOneLeft.symm` | Left | PROVED: the same with the two leaders exchanged |
| **`callOwnOneLeft_of`** | Open, Eight, Low, `h : StuckOld` at `t`, `hE` (`callOwnOneEpochs`) | PROVED: Left at `t` |
| `CallOwnOneLeft.pair` | Left, Old target, Pair | PROVED: the target of `l'` is on the lowest row under `Y` or higher; if it is outside, `g` and `k` have one colour |
| **`CallOwnOneLeft.rows`** | Left, Open, Eight, Old target, `hp` (`p` is not of the half of `l'`, or `n ≥ 9`), `rows` (the followers of this half other than `p` rest on their rows under `H`) | PROVED: result 3 |
| `CallOwnOneLeft.tops` | Left, Old target, `hg`, `hk`, `kg` (`g`, `k` are two followers of the half of `l'`), `ng` (`g` is no caller), `gH`, `kH` (they rest on `H`), `hue` (they have one colour) | PROVED: the target of `l'` is at most `colours - rank` below `H` |
| `callOwnOne_same` | `h : StuckOld` at `t`, Open, Eight, Old target, Top, `hf`, `hk` (`f`, `k` are of the half of `l'`) | PROVED: `f` and `k` have one colour |
| **`CallOwnOneLeft.top`** | Left, Open, Eight, Old target, Top | PROVED: result 4 |
| **`over_or_homeCallOwnOne`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callOwnOneEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallOwnOne` up to `T₁` for one of the two leaders |
| `CallOwnOnePair`, `callOwnOneFloor`, `CallOwnOneAim`, `CallOwnOneGone`, `CallOwnOneShut`, `callOwnOneEpochs`, `CallOwnOneLeft`, `HomeCallOwnOne` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **Item (1), `CallReady` with a pending follower, the target of `l'` straight below its end**, open if neither a `CallOwnPendTrio` (8154) nor a `CallOwnOnePair` with the target below its lowest row exists.  With exactly one pending follower `p` these are:
  * (a) `p` in the half of `l`, the half of `l'` on its rows, and the target of `l'` **from the lowest row under `H` (included) up to `H`**; or this half on `H` with one colour that is not the last one, and the target at most `colours - rank` below `H`;
  * (b) `p` in the half of `l'`, the others of this half on their rows: `p` on `H` with a target at `H - 1` or lower, or `p` on its row; and the target of `l'` from the lowest row under `H` up to `H`; or `n = 8` and both others are callers, with any target of `l'`;
  * (c) `p` in the half of `l'`, the others of this half on `H`: open but for two others of one colour, one of them no caller, with the target of `l'` more than `colours - rank` below `H`;
  * (d) `n = 8`, the half of `l'` is `p`, one follower on `H` and one on its row, and `p` is on `H` or aims `1` or more above its row: only the count is proved here, and what follows is open.
* **Item (2), the same with the target of `l'` outside**: open if the half of `l'` rests on its rows (without `p`, if `p` is of this half) with **one colour**; and in the cases (b) with `n = 8` and both others callers, (c) and (d), as far as 8098 (`CallBelowLeft.outside`) and 8154 leave them.
* **More than one pending follower**: the states without such a trio or pair are open.
* **Item (3), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallOwnOneLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (4)**: no admitted run is shown to reach `CallOwnOneLeft` or `CallOwnPendLeft`, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8079; so it is not shown that `HomeCallOwnOne` is strictly smaller than `HomeCallOwnPend`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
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


namespace SevenLastHomeOutCallOwnOne

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (At Trio Holds By trio_ex ends_of)
open SevenLastHomeOutHalfway (InHalf)
open SevenLastHomeOutSkewed (foll_ne lead_ne)
open SevenLastHomeOutHalf (rowOf_sub)
open SevenLastHomeOutMeets (Below Split)
open SevenLastHomeOutSwing (own_not look_first)
open SevenLastHomeOutSoon (StuckOld fullEpochs)
open SevenLastHomeOutAjar (third_in snd_no_home mix_out climbMoves)
open SevenLastHomeOutCallOpen (callOpen_ge callOpen_gt callOpen_lt)
open SevenLastHomeOutCallStraight
open SevenLastHomeOutCallOwnPend

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ} {a : Fin w.1.m} {z : ℝ × ℝ}

/-! ## 1. Two followers of the half of `l'` -/

/-- **Two followers `g`, `k` of the half of `l'` beside the level `Y`**: `g` is no caller and rests on its row under `Y`; `k` is within `1/4` of its row under `Y`, place and target.  Nothing is asked of the other robots. -/
structure CallOwnOnePair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (Y : ℝ) (g k : Fin w.1.n) (t : ℕ) : Prop where
  half : InHalf r α c b' g ∧ InHalf r α c b' k
  ne : k ≠ g
  calm : ¬ CallStraightCaller r α c b b' l l' g
  rest : At r α c (rowOf w.1.col Y g) t g
  near : CallStraightNear r α c Y t k

/-- Who is called by a leader as the closest one of its colour is a caller. -/
theorem callOwnOne_caller (D : Duo r α c e b b' l l') (hf : Fo r α c f) {β : ℝ} (hp : Leads (plc r α c t) β p) (cp : w.1.col p = w.1.col f)
    (cl : ∀ j, Fo r α c j → w.1.col j = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t j).1 - β|) : CallStraightCaller r α c b b' l l' f := by
  refine ⟨β, w.1.col p, (D.third hp).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), cp.symm, fun j _ hj cj => ?_⟩
  have := cl j hj cj
  rwa [D.column t hf, D.column t hj] at this

/-- **A look of `g` or `k` while `l'` is not inside**: `g` stays on its row, and `k` stays within `1/4` of its row. -/
theorem CallOwnOnePair.look (S : CallOwnOnePair r α c b b' l l' Y g k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (z : 0 ≤ offs b' (plc r α c t l').1) (hi : i = g ∨ i = k) (hl : r.Looks t i) :
    |gap w.1.col (tgt r α c (t + 1)) Y i| ≤ 1 / 4 ∧ (i = g → (tgt r α c (t + 1) i).2 = rowOf w.1.col Y i) := by
  have D := O.duo
  have hh : InHalf r α c b' i := by rcases hi with rfl | rfl; exacts [S.half.1, S.half.2]
  have hi' := D.inner t hh.1
  have hT := (D.look hl).2.2
  have g0 : gap w.1.col (plc r α c t) Y g = 0 := sub_eq_zero.2 S.rest.1
  have stay : tgt r α c (t + 1) i = plc r α c t i → |gap w.1.col (tgt r α c (t + 1)) Y i| ≤ 1 / 4 ∧ (i = g → (tgt r α c (t + 1) i).2 = rowOf w.1.col Y i) := fun h => by
    have eq : gap w.1.col (tgt r α c (t + 1)) Y i = gap w.1.col (plc r α c t) Y i := by unfold gap; rw [h]
    refine ⟨?_, fun hg => ?_⟩
    · rw [eq]
      rcases hi with rfl | rfl
      · rw [g0, abs_zero]; norm_num
      · exact S.near.1
    · subst hg; rw [h]; exact S.rest.1
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z1 | z1
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z1)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z2 | z2
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z2)
  have tm := SevenLastMono.team_in D z1 z2
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z2 z).trans (offs_base D.b0').symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z1 z2) hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, m, m1, m2, hs, -⟩
  · exact stay h
  swap
  · exfalso
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [D.column t hh.1] at own
      exact own_not D hh.1 own hh.2
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll m1 m2 ((congrArg Prod.fst hs).symm.trans home')
  rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, X, V, γ, s, c0, c1, hz, hs, ne⟩
  · exact stay h
  have own := abs_le.1 V.own.1
  have s4 := abs_le.1 hs
  rcases hi with rfl | rfl
  · -- `g` looks, beside `k`
    have k1 := abs_le.1 (V.others k S.ne (D.inner t S.half.2.1).foll).1
    have k2 := abs_le.1 S.near.1
    have k3 := rowOf_sub (w := w) X Y k
    have k4 := rowOf_sub (w := w) X Y i
    have gr := S.rest.1
    unfold gap at k1 k2
    obtain rfl : a = w.1.col i := by
      refine callStraight_hue (X := X) V.mem (mem_palette _ i) ?_
      show |row X (rk (palette w.1.col) a) - rowOf w.1.col X i| < 1
      exact abs_lt.2 ⟨by linarith [own.1, own.2, k1.1, k1.2, k2.1, k2.2], by linarith [own.1, own.2, k1.1, k1.2, k2.1, k2.2]⟩
    have call : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = w.1.col i →
        (∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → w.1.col j = w.1.col i → |(plc r α c t i).1 - β| ≤ |(plc r α c t j).1 - β|) → False := fun {β p} hp cp cl =>
      S.calm (callOwnOne_caller D hh.1 hp cp fun j hj cj => by
        by_cases ji : j = i
        · rw [ji]
        · exact cl j ji (D.inner t hj).foll cj)
    have e1 : (plc r α c t i).2 - row X (rk (palette w.1.col) (w.1.col i)) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, cp, -, cl⟩ := V.own.2 h
      exact call hp cp cl
    have e2 : s = 0 := by
      by_contra h
      obtain ⟨β, p, hp, cp, cl⟩ := ne h
      exact call hp cp cl
    have e3 : (tgt r α c (t + 1) i).2 = rowOf w.1.col Y i := by
      rw [hz, e2, ← gr, show row X (rk (palette w.1.col) (w.1.col i)) + 0 - (plc r α c t i).2 = 0 by linarith, mul_zero, add_zero]
    exact ⟨by unfold gap; rw [e3, sub_self, abs_zero]; norm_num, fun _ => e3⟩
  · -- `k` looks, beside `g`
    obtain ⟨v1, v2⟩ := V.others g S.ne.symm (D.inner t S.half.1.1).foll
    have g1 := abs_le.1 v1
    have k2 := abs_le.1 S.near.1
    have k3 := rowOf_sub (w := w) X Y i
    have k4 := rowOf_sub (w := w) X Y g
    have gr := S.rest.1
    unfold gap at g1 k2
    obtain rfl : a = w.1.col i := by
      refine callStraight_hue (X := X) V.mem (mem_palette _ i) ?_
      show |row X (rk (palette w.1.col) a) - rowOf w.1.col X i| < 1
      exact abs_lt.2 ⟨by linarith [own.1, own.2, g1.1, g1.2, k2.1, k2.2], by linarith [own.1, own.2, g1.1, g1.2, k2.1, k2.2]⟩
    obtain rfl : X = Y := by
      by_contra ne'
      have h : gap w.1.col (plc r α c t) X g ≠ 0 := fun h => ne' (by unfold gap at h; linarith)
      obtain ⟨β, p, hp, cp, -, cl, clo⟩ := v2 h
      refine S.calm (callOwnOne_caller D S.half.1.1 hp cp fun j hj cj => ?_)
      by_cases ji : j = i
      · subst ji; exact clo cj
      · exact cl j ji (D.inner t hj).foll cj
    refine ⟨?_, fun h => absurd h S.ne⟩
    have eq : row X (rk (palette w.1.col) (w.1.col i)) = rowOf w.1.col X i := rfl
    rw [eq] at hz
    unfold gap
    rw [hz]
    exact abs_le.2 ⟨by nlinarith [k2.1, k2.2, s4.1, s4.2], by nlinarith [k2.1, k2.2, s4.1, s4.2]⟩

/-- **One event keeps the two**, while `l'` is not inside, whatever the other robots do. -/
theorem CallOwnOnePair.next (S : CallOwnOnePair r α c b b' l l' Y g k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (z : 0 ≤ offs b' (plc r α c t l').1) :
    CallOwnOnePair r α c b b' l l' Y g k (t + 1) := by
  have D := O.duo
  refine ⟨S.half, S.ne, S.calm, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := S.rest
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have o : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      exact ⟨by rw [o, h1, h2]; ring, by rw [e2]; exact h2⟩
    · exact ⟨by rw [e1]; exact h1, (S.look O ht z (.inl rfl) hl).2 rfl⟩
  · obtain ⟨h1, h2⟩ := S.near
    rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have o : (plc r α c (t + 1) k).2 = (plc r α c t k).2 + β * ((tgt r α c t k).2 - (plc r α c t k).2) := by rw [e1]; rfl
      refine ⟨?_, by unfold gap at h2 ⊢; rw [e2]; exact h2⟩
      have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      unfold gap at a1 a2 ⊢
      rw [o]
      exact abs_le.2 ⟨by nlinarith [a1.1, a1.2, a2.1, a2.2], by nlinarith [a1.1, a1.2, a2.1, a2.2]⟩
    · exact ⟨by unfold gap at h1 ⊢; rw [e1]; exact h1, (S.look O ht z (.inr rfl) hl).1⟩

/-! ## 2. After `l'` has left -/

/-- The lowest row under `X`. -/
abbrev callOwnOneFloor (w : SepWorld) (X : ℝ) : ℝ := row X (palette w.1.col).card

theorem callOwnOne_floor (X : ℝ) (a : Fin w.1.m) : callOwnOneFloor w X ≤ row X (rk (palette w.1.col) a) := by
  have : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  unfold callOwnOneFloor row; linarith

theorem callOwnOne_floor_le (X : ℝ) : callOwnOneFloor w X ≤ X := by
  have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  unfold callOwnOneFloor row; linarith

/-- **Where `l'` aims**: outside, and `g`, `k` have two colours; or not inside and below the lowest row under `Y`. -/
def CallOwnOneAim (w : SepWorld) (b' Y : ℝ) (g k : Fin w.1.n) (z : ℝ × ℝ) : Prop := (0 < offs b' z.1 ∧ w.1.col k ≠ w.1.col g) ∨ (0 ≤ offs b' z.1 ∧ z.2 < callOwnOneFloor w Y)

/-- **`l'` has left**: the same for its place and its target. -/
def CallOwnOneGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Y : ℝ) (l' g k : Fin w.1.n) (t : ℕ) : Prop :=
  ((0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ w.1.col k ≠ w.1.col g) ∨
    ((0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∧ (plc r α c t l').2 < callOwnOneFloor w Y ∧ (tgt r α c t l').2 < callOwnOneFloor w Y)

theorem CallOwnOneGone.side (h : CallOwnOneGone r α c b' Y l' g k t) : 0 ≤ offs b' (plc r α c t l').1 := h.elim (fun h => h.1.1.le) fun h => h.1.1

/-- **No homecoming.** -/
theorem CallOwnOnePair.no_home (S : CallOwnOnePair r α c b b' l l' Y g k t) (D : Duo r α c e b b' l l') (G : CallOwnOneGone r α c b' Y l' g k t) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  have hg := (h1 g (D.inner t S.half.1.1)).symm.trans S.rest.1
  rcases G with ⟨-, ne⟩ | ⟨-, lo, -⟩
  · have hk := h1 k (D.inner t S.half.2.1)
    have n := S.near.1
    unfold gap at n
    rw [hk, hg] at n
    refine ne (callStraight_hue (X := Y) (mem_palette _ k) (mem_palette _ g) ?_)
    show |rowOf w.1.col Y k - rowOf w.1.col Y g| < 1
    rw [abs_sub_comm]
    linarith
  · obtain ⟨⟨o, -⟩, e1⟩ := h2 b' l' (D.lead' t)
    have : callOwnOneFloor w Y ≤ rowOf w.1.col Y g := callOwnOne_floor Y _
    linarith

/-- **In a final phase that `l'` sees from its base column it is not below the lowest row.** -/
theorem callOwnOne_lowest (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home' : (plc r α c t l').1 = b')
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X) : callOwnOneFloor w X ≤ (plc r α c t l').2 := by
  have L := hI.2 b' (D.lead' t).1 (plc r α c t l', a) (Finset.mem_image.2 ⟨l', Finset.mem_univ _, by simp⟩) (D.lead' t).2
  have top : (plc r α c t l') = (b', X) → callOwnOneFloor w X ≤ (plc r α c t l').2 := fun h => by rw [h]; exact callOwnOne_floor_le X
  rcases L with ⟨-, -, h⟩ | h | ⟨-, h1, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
  · have h : (plc r α c t l').2 = row X (rk (palette w.1.col) a) := h
    rw [h]; exact callOwnOne_floor X a
  · exact top h
  · exact (callOwnOne_floor X a).trans h1
  · rcases h with h | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · exact top h
    obtain ⟨j, rfl, hj⟩ : ∃ j, q = (plc r α c t j, w.1.col j) ∧ Fo r α c j := by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hj : Fo r α c j := D.inner 0 (inner_of tm hf)
      exact ⟨j, by rw [ite_eq_right (foll_ne D hj).2], hj⟩
    have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' X (plc r α c t j, w.1.col j)).1 - b') := e1
    have e2 : (plc r α c t l').2 - X = s * ((sigOf w.1.n (palette w.1.col) b' X (plc r α c t j, w.1.col j)).2 - X) := e2
    rw [home', sub_self] at e1
    rcases mul_eq_zero.1 e1.symm with h | h
    · rw [h, zero_mul] at e2
      linarith [callOwnOne_floor_le (w := w) X]
    · exact absurd (sub_eq_zero.1 h) (SevenMixed.sig_off (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col j)) (rk_le _ _))
  · exact h

/-- **Then `l'` has no good view.** -/
theorem CallOwnOnePair.blind (S : CallOwnOnePair r α c b b' l l' Y g k t) (D : Duo r α c e b b' l l') (G : CallOwnOneGone r α c b' Y l' g k t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  rcases G with G | ⟨G, m, -⟩
  · exact absurd G.1.1 (not_lt.2 z')
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' G.1).trans (offs_base D.b0').symm)
  have hg := S.half.1
  have gi := D.inner t hg.1
  have gr := S.rest.1
  have fl : callOwnOneFloor w Y ≤ rowOf w.1.col Y g := callOwnOne_floor Y _
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  · obtain ⟨top, -⟩ := SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) home'
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
    rcases (Sv.foll g gi.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, γ, p, hp, op, hs, -⟩
    · linarith
    · have := rowOf_sub (w := w) X Y g
      linarith [callOwnOne_floor_le (w := w) Y]
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [D.column t hg.1] at op
        exact own_not D hg.1 op hg.2
      · exact SevenMixed.sig_off hp.1 (tm.onCol gi.foll) op gi.foll (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst hs).symm.trans home')
  · have low := callOwnOne_lowest D tm home' hI
    have XY : X < Y := by unfold callOwnOneFloor row at low m; linarith
    have up : 0 < SevenSeenInside.lev w.1.col (plc r α c t) g - X := by
      rw [SevenSeenOver.lev_gap]; unfold gap
      linarith [rowOf_sub (w := w) X Y g]
    have gl := (foll_ne D hg.1).2
    obtain ⟨β, q, hq, cq, cl, dir⟩ := SevenSeenInside.final_off hI gi gl (sub_ne_zero.1 up.ne')
    rcases dir with ⟨h, -⟩ | ⟨-, no⟩
    · linarith
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (lead_ne D)] at cq
      exact S.calm (callOwnOne_caller D hg.1 hq cq fun j hj cj => cl j (foll_ne D hj).2 (D.inner t hj) cj)
    · exact no (by rw [D.column t hg.1]; exact hg.2)

/-- **One event keeps `l'` where it has gone.** -/
theorem CallOwnOnePair.gone (S : CallOwnOnePair r α c b b' l l' Y g k t) (D : Duo r α c e b b' l l') (G : CallOwnOneGone r α c b' Y l' g k t) : CallOwnOneGone r α c b' Y l' g k (t + 1) := by
  unfold CallOwnOneGone
  rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have o2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rw [e2, o, o2]
    exact G.imp (fun h => ⟨⟨callOpen_gt h.1.1 h.1.2 c0 c1, h.1.2⟩, h.2⟩) fun h => ⟨⟨callOpen_ge h.1.1 h.1.2 c0 c1, h.1.2⟩, callOpen_lt h.2.1 h.2.2 c0 c1, h.2.2⟩
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.no_home D G, S.blind D G⟩
    rw [e1]
    exact G.imp (fun h => ⟨⟨h.1.1, (lt_min (by norm_num) h.1.1).trans_le m1⟩, h.2⟩) fun h => ⟨⟨h.1.1, (le_min (by norm_num) h.1.1).trans m1⟩, h.2.1, m2.trans_lt h.2.1⟩

/-- **From such a state the start is over in time**: `l'` is blind for ever, beside `g`, which rests. -/
theorem CallOwnOnePair.gone_ends (S : CallOwnOnePair r α c b b' l l' Y g k s) (G : CallOwnOneGone r α c b' Y l' g k s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallOwnOnePair r α c b b' l l' Y g k τ ∧ CallOwnOneGone r α c b' Y l' g k τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, G⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      exact ⟨i1.next O (by omega) i2.side, i1.gone D i2⟩
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col Y g) O hB hN hJ S.half.1.1 (fun τ a1 a2 => (run τ a1 a2).1.no_home D (run τ a1 a2).2)
    (fun τ a1 a2 _ => (run τ a1 a2).1.blind D (run τ a1 a2).2) (fun τ a1 a2 => (run τ a1 a2).1.rest) hE

/-- **`l'` on its base column, at any height, with such a target, and two followers of its half as above: over in time**, whatever the other robots do. -/
theorem CallOwnOnePair.ends (S : CallOwnOnePair r α c b b' l l' Y g k s) (en : (plc r α c s l').1 = b') (aim : CallOwnOneAim w b' Y g k (tgt r α c s l')) (O : Opn r α c e b b' l l' T)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4, path⟩ := look_first D E l'
  have z0 : 0 ≤ offs b' (plc r α c s l').1 := by rw [en, offs_base D.b0']
  have z1 : 0 ≤ offs b' (tgt r α c s l').1 := aim.elim (fun h => h.1.le) fun h => h.1
  have run : ∀ τ, s ≤ τ → τ ≤ v → CallOwnOnePair r α c b b' l l' Y g k τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      obtain ⟨β, b0, b1, e1⟩ := path τ hτ (by omega)
      exact (ih (by omega)).next O (by omega) (by rw [e1]; exact mix_out D.b0' z0 z1 b0 b1)
  refine (run v v1 le_rfl).gone_ends ?_ O hB hN hJ (epochs_earlier (by omega) hE)
  unfold CallOwnOneGone
  rw [v3, v4]
  exact aim.imp (fun h => ⟨⟨h.1, h.1⟩, h.2⟩) fun h => ⟨⟨h.1, h.1⟩, h.2, h.2⟩

/-! ## 3. The columns: a half with at most three followers -/

/-- **`n ≥ 9`: each half has a fourth follower.** -/
theorem callOwnOne_fourth (D : Duo r α c e b b' l l') (n9 : 9 ≤ w.1.n) (i j k : Fin w.1.n) : ∃ f, InHalf r α c b' f ∧ f ≠ i ∧ f ≠ j ∧ f ≠ k := by
  have n10 : 10 ≤ w.1.n := by
    rcases Nat.lt_or_ge w.1.n 10 with h | h
    · exact absurd (by rw [show w.1.n = 9 by omega]; decide) D.even
    · exact h
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr : (10 : ℝ) ≤ w.1.n := by exact_mod_cast n10
  have pick : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ f, InHalf r α c b' f ∧ |(plc r α c 0 f).1 - b'| = d := by
    intro d d1 d3
    have d1' : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have d3' : (d : ℝ) ≤ 4 := by exact_mod_cast d3
    have main : ∀ i : ℕ, ∀ hi : i < w.1.n, ((i : ℝ) - half w.1.n = b' + d ∧ b' = -half w.1.n ∨ (i : ℝ) - half w.1.n = b' - d ∧ b' = half w.1.n) →
        ∃ f, InHalf r α c b' f ∧ |(plc r α c 0 f).1 - b'| = d := by
      intro i hi h
      have he : ((e (e.symm ⟨i, hi⟩) : ℕ) : ℝ) = i := by rw [Equiv.apply_symm_apply]
      have hf : Fo r α c (e.symm ⟨i, hi⟩) := by
        refine (Settle.inner_iff D.n5 (D.cells 0)).2 ?_
        rw [he, base_even D.even]
        rintro (h1 | h1) <;> rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
      have hx := Settle.inner_at D.n5 (D.cells 0) hf
      rw [he] at hx
      refine ⟨_, ⟨hf, ?_⟩, ?_⟩
      · unfold Own
        rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2]; nlinarith
        · rw [h2]; nlinarith
      · rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, add_sub_cancel_left, abs_of_nonneg (by linarith)]
        · rw [h2, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
    rcases ends_of D with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact main d (by omega) (.inl ⟨by rw [h2]; ring, h2⟩)
    · refine main (w.1.n - 1 - d) (by omega) (.inr ⟨?_, h2⟩)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), h2, hh]; push_cast; ring
  by_contra no
  push Not at no
  have key : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (d : ℝ) = |(plc r α c 0 i).1 - b'| ∨ (d : ℝ) = |(plc r α c 0 j).1 - b'| ∨ (d : ℝ) = |(plc r α c 0 k).1 - b'| := fun d d1 d4 => by
    obtain ⟨f, hf, e1⟩ := pick d d1 d4
    by_cases f1 : f = i
    · exact .inl (by rw [← e1, f1])
    by_cases f2 : f = j
    · exact .inr (.inl (by rw [← e1, f2]))
    exact .inr (.inr (by rw [← e1, no f hf f1 f2]))
  have k1 := key 1 le_rfl (by omega)
  have k2 := key 2 (by omega) (by omega)
  have k3 := key 3 (by omega) (by omega)
  have k4 := key 4 (by omega) le_rfl
  push_cast at k1 k2 k3 k4
  generalize |(plc r α c 0 i).1 - b'| = x at k1 k2 k3 k4
  generalize |(plc r α c 0 j).1 - b'| = y at k1 k2 k3 k4
  generalize |(plc r α c 0 k).1 - b'| = z at k1 k2 k3 k4
  rcases k1 with h1 | h1 | h1 <;> rcases k2 with h2 | h2 | h2 <;> rcases k3 with h3 | h3 | h3 <;> rcases k4 with h4 | h4 | h4 <;> linarith

/-- **The count**: a half without a fourth follower gives `n = 8`. -/
theorem callOwnOne_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (last : ∀ f, InHalf r α c b' f → f = i ∨ f = j ∨ f = k) : w.1.n = 8 := by
  by_contra h
  obtain ⟨f, hf, f1, f2, f3⟩ := callOwnOne_fourth D (by omega) i j k
  rcases last f hf with h | h | h
  exacts [f1 h, f2 h, f3 h]

/-- **Item (1)(d), the count**: `CallOwnPendLeft.single` of 8154 with `n = 8` proved. -/
theorem callOwnOne_single (h : CallOwnPendLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (only : ∀ f, Fo r α c f → f ≠ p → tgt r α c t f = plc r α c t f)
    (hq : InHalf r α c b' q) (hg : InHalf r α c b' g) (qp : q ≠ p) (gp : g ≠ p) (qH : (plc r α c t q).2 = H) (gR : (plc r α c t g).2 = rowOf w.1.col H g) :
    w.1.n = 8 ∧ InHalf r α c b' p ∧ ((plc r α c t p).2 = H ∨ rowOf w.1.col H p + 1 ≤ (tgt r α c t p).2) := by
  obtain ⟨h1, h2, h3⟩ := h.single O n8 hz only hq hg qp gp qH gR
  exact ⟨callOwnOne_eight O.duo n8 h2, h1, h3⟩

/-- **A follower of the half of `l'` that is no caller and is not `p`**, if `p` is not of this half or `n ≥ 9`. -/
theorem callOwnOne_calm (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hp : ¬ InHalf r α c b' p ∨ 9 ≤ w.1.n) : ∃ g, InHalf r α c b' g ∧ g ≠ p ∧ ¬ CallStraightCaller r α c b b' l l' g := by
  rcases hp with hp | n9
  · obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
    exact ⟨g, hg, fun h => hp (h ▸ hg), ng⟩
  · obtain ⟨q, q', h⟩ := callStraight_two D l (w.1.col l) (w.1.col l')
    obtain ⟨g, hg, g1, g2, g3⟩ := callOwnOne_fourth D n9 p q q'
    exact ⟨g, hg, g1, fun k => (h g hg.1 (foll_ne D hg.1).1 k).elim g2 g3⟩

/-! ## 4. The states that are taken out, and the residual -/

/-- **What is taken out of `CallOwnPendLeft`, for a leader `l'`**: two followers of its half as in `CallOwnOnePair` under some level `Y`, and its target as in `CallOwnOneAim`.  Every other robot may be pending, with any target. -/
def CallOwnOneShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Y g k, CallOwnOnePair r α c b b' l l' Y g k t ∧ CallOwnOneAim w b' Y g k (tgt r α c t l')

/-- **From these states the start is over in time.** -/
theorem CallOwnOneShut.ends (S : CallOwnOneShut r α c b b' l l' t) (en : (plc r α c t l').1 = b') (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : False := by
  obtain ⟨Y, g, k, h, aim⟩ := S
  exact h.ends en aim O hB hN hJ hE

/-- The epochs that suffice. -/
def callOwnOneEpochs (J N S m : ℕ) : ℕ := callOwnPendEpochs J N S m + (1 + (J + (N + 2 + 1) + 1))

/-- **What is left of `CallOwnPendLeft`**: neither leader is `CallOwnOneShut`. -/
structure CallOwnOneLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallOwnPendLeft r α c b b' l l' H t
  not_right : ¬ CallOwnOneShut r α c b b' l l' t
  not_left : ¬ CallOwnOneShut r α c b' b l' l t

theorem CallOwnOneLeft.symm (h : CallOwnOneLeft r α c b b' l l' H t) : CallOwnOneLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallOwnOneLeft`.** -/
theorem callOwnOneLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callOwnOneEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallOwnOneLeft r α c b b' l l' H t := by
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨callOwnPendLeft_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _)), fun S => S.ends (by rw [h.home.2]) O hB hN hJ hE', fun S => S.ends (by rw [h.home.1]) O.symm hB.symm hN hJ hE'⟩

/-- **What is left for two followers as in `CallOwnOnePair`**, `l'` pending: its target is on the lowest row under `Y` or higher, and if it is outside, the two have one colour. -/
theorem CallOwnOneLeft.pair (h : CallOwnOneLeft r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (S : CallOwnOnePair r α c b b' l l' Y g k t) :
    callOwnOneFloor w Y ≤ (tgt r α c t l').2 ∧ (0 < offs b' (tgt r α c t l').1 → w.1.col k = w.1.col g) :=
  ⟨not_lt.1 fun lo => h.not_right ⟨Y, g, k, S, .inr ⟨(h.left.aim hz).1, lo⟩⟩, fun o => by_contra fun ne => h.not_right ⟨Y, g, k, S, .inl ⟨o, ne⟩⟩⟩

/-- **The half of `l'` at rest on its rows, but for one robot `p`**, which may be anywhere (item (1)(a) and (2): `p` of the half of `l`; item (1)(b): `p` of the half of `l'`, and then `n ≥ 9`).
What is left: the target of `l'` is on the lowest row under `H` or higher; and if it is outside, the half without `p` has one colour. -/
theorem CallOwnOneLeft.rows (h : CallOwnOneLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (hp : ¬ InHalf r α c b' p ∨ 9 ≤ w.1.n)
    (rows : ∀ f, InHalf r α c b' f → f ≠ p → At r α c (rowOf w.1.col H f) t f) :
    callOwnOneFloor w H ≤ (tgt r α c t l').2 ∧ (0 < offs b' (tgt r α c t l').1 → ∃ a, ∀ f, InHalf r α c b' f → f ≠ p → w.1.col f = a) := by
  obtain ⟨g, hg, gp, ng⟩ := callOwnOne_calm O.duo n8 hp
  have mk : ∀ k, InHalf r α c b' k → k ≠ p → k ≠ g → CallOwnOnePair r α c b b' l l' H g k t := fun k hk kp kg =>
    ⟨⟨hg, hk⟩, kg, ng, rows g hg gp, by unfold gap; rw [(rows k hk kp).1, sub_self, abs_zero]; norm_num, by unfold gap; rw [(rows k hk kp).2, sub_self, abs_zero]; norm_num⟩
  obtain ⟨k, hk, kp, kg⟩ := third_in O.duo.symm n8 p g
  refine ⟨(h.pair hz (mk k hk kp kg)).1, fun o => ⟨w.1.col g, fun f hf fp => ?_⟩⟩
  by_cases fg : f = g
  · rw [fg]
  · exact (h.pair hz (mk f hf fp fg)).2 o

/-- **Two followers of one colour at rest on `H`**, `g` no caller: the target of `l'` is at most `colours - rank` below `H`. -/
theorem CallOwnOneLeft.tops (h : CallOwnOneLeft r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (hg : InHalf r α c b' g) (hk : InHalf r α c b' k) (kg : k ≠ g)
    (ng : ¬ CallStraightCaller r α c b b' l l' g) (gH : At r α c H t g) (kH : At r α c H t k) (hue : w.1.col k = w.1.col g) :
    H - ((palette w.1.col).card - rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c t l').2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = H + rk (palette w.1.col) (w.1.col g) + 1 / 2 := ⟨_, rfl⟩
  have e1 : rowOf w.1.col Y g = H := by unfold rowOf row; rw [hY]; ring
  have e2 : rowOf w.1.col Y k = H := by rw [← e1]; unfold rowOf; rw [hue]
  have S : CallOwnOnePair r α c b b' l l' Y g k t :=
    ⟨⟨hg, hk⟩, kg, ng, by rw [e1]; exact gH, by unfold gap; rw [e2, kH.1, sub_self, abs_zero]; norm_num, by unfold gap; rw [e2, kH.2, sub_self, abs_zero]; norm_num⟩
  have := (h.pair hz S).1
  unfold callOwnOneFloor row at this
  rw [hY] at this
  linarith

/-- In a `StuckOld` with `l'` pending the half of `l'`, if it is all at rest on `H`, has one colour. -/
theorem callOwnOne_same (h : StuckOld r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (top : ∀ f, InHalf r α c b' f → At r α c H t f)
    (hf : InHalf r α c b' f) (hk : InHalf r α c b' k) : w.1.col f = w.1.col k := by
  have ns : ¬ Split r α c b' H t := (h.lead'.resolve_left hz).1.2
  have by' : ∀ {j}, InHalf r α c b' j → By r α c H t j := fun hj => ⟨by rw [(top _ hj).1, sub_self, abs_zero]; norm_num, by rw [(top _ hj).2, sub_self, abs_zero]; norm_num⟩
  have mk : ∀ {x y q}, InHalf r α c b' x → InHalf r α c b' y → InHalf r α c b' q → x ≠ y → w.1.col q ≠ w.1.col x → w.1.col q ≠ w.1.col y → False := fun {x y q} hx hy hq xy qx qy =>
    ns ⟨x, y, q, ⟨⟨hx.1, hy.1, hq.1⟩, ⟨hx.2, hy.2, hq.2⟩, ⟨xy, fun e => qx (by rw [e]), fun e => qy (by rw [e])⟩, .inl ⟨qx, qy⟩⟩, ⟨top x hx, by' hy, by' hq, fun _ => top y hy⟩, qx⟩
  by_contra ne
  obtain ⟨q, hq, qf, qk⟩ := third_in O.duo.symm n8 f k
  by_cases c1 : w.1.col q = w.1.col f
  · exact mk hq hf hk qf (fun e => ne (c1.symm.trans e.symm)) (fun e => ne e.symm)
  · by_cases c2 : w.1.col q = w.1.col k
    · exact mk hq hk hf qk (fun e => c1 e.symm) ne
    · exact mk hf hk hq (fun e => ne (by rw [e])) c1 c2

/-- **The half of `l'` all at rest on `H`** (item (1)(c) with the pending follower in the half of `l`, and any number of pending followers there).
What is left: this half has one colour, and it is not the last one; the target of `l'` is straight below its end, at most `colours - rank` below `H`. -/
theorem CallOwnOneLeft.top (h : CallOwnOneLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (top : ∀ f, InHalf r α c b' f → At r α c H t f) :
    ∃ a, (∀ f, InHalf r α c b' f → w.1.col f = a) ∧ rk (palette w.1.col) a < (palette w.1.col).card ∧ (tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < H ∧
      H - ((palette w.1.col).card - rk (palette w.1.col) a) ≤ (tgt r α c t l').2 := by
  have D := O.duo
  have same : ∀ {f k}, InHalf r α c b' f → InHalf r α c b' k → w.1.col f = w.1.col k := fun hf hk => callOwnOne_same h.left.stuck O n8 hz top hf hk
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  obtain ⟨k, hk, kg, -⟩ := third_in D.symm n8 g g
  have lo := h.tops hz hg hk kg ng (top g hg) (top k hk) (same hk hg)
  have by' : ∀ {j}, InHalf r α c b' j → By r α c H t j := fun hj => ⟨by rw [(top _ hj).1, sub_self, abs_zero]; norm_num, by rw [(top _ hj).2, sub_self, abs_zero]; norm_num⟩
  have line : (tgt r α c t l').1 = b' := by
    obtain ⟨x, y, q, C⟩ := trio_ex D n8
    have hx : InHalf r α c b' x := ⟨C.foll.1, C.own.1⟩
    have hy : InHalf r α c b' y := ⟨C.foll.2.1, C.own.2.1⟩
    have hq : InHalf r α c b' q := ⟨C.foll.2.2, C.own.2.2⟩
    exact (h.left.stuck.lead'.resolve_left hz).2.2 ⟨x, y, q, C, top x hx, by' hy, by' hq, fun _ => top y hy⟩
  have lt := (h.left.aim hz).lt (by rw [line]; exact offs_base D.b0')
  refine ⟨w.1.col g, fun f hf => same hf hg, ?_, line, lt, lo⟩
  have : (rk (palette w.1.col) (w.1.col g) : ℝ) < (palette w.1.col).card := by linarith
  exact_mod_cast this

/-- **The residual for case B**: `HomeCallOwnPend` of 8154, and every `StuckOld` up to `T₁` is `CallOwnOneLeft`. -/
structure HomeCallOwnOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallOwnPend r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallOwnOneLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallOwnOne`** for one of the two leaders. -/
theorem over_or_homeCallOwnOne (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callOwnOneEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallOwnOne r α c b b' l l' t T₁ ∨ HomeCallOwnOne r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallOwnPend D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callOwnOneLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callOwnOneLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallOwnOne

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
