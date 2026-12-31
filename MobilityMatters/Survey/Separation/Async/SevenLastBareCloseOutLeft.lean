module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOut
public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseIn

@[expose] public section

/-!
# Even teams: `BareCloseOutLeft` with twins

Hub task 8068, after 8047 (`SevenLastBareCloseOut.lean`) and 8031 (`SevenLastBareCloseIn.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of item (1), `n ≥ 16`, one case is left, which is not shown to end, and no run that is never over is given; item (2),
`n = 8..14` without twins, and item (3), the statement from a start, are open.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, the target of `l'` is outside, and `X` is a level that is read at `t`.  *Twins* at `h` are two free followers of the half of `l'`, of one colour, that rest at `h`.
For two colours and `n ≥ 16` there are twins on their row under `X` (`bareCloseOut_sixteen`).

## Results

1. **A follower of the half of `l'` under the twins** (`over_of_bareCloseOutLeftUnder`).  If such a follower `k` has place and target under `h`, and `l'` is not at the height `h`, the start is over in time, **unless `l'` has the colour of the twins and `l` a smaller
   colour**.  Any number of colours, every even `n ≥ 8`.
2. **There is such a follower** (`bareCloseOutLeft_places`).  In `BareCloseOutLeft` with twins on their row under `X`, `l'` is more than `1/2` and at most `3/4` above them, and a follower of its half is exactly `1/4` under them.  Any number of colours, every even `n ≥ 8`.
3. **So `BareCloseOutLeft` is over in time or it is `BareCloseOutLeftRest`** (`over_or_bareCloseOutLeftRest`), a condition on one state: `BareCloseOutLeft`, and for all twins on their row `l'` has their colour, `l` a smaller one, and the places are those of 2.
4. **Two colours, `n ≥ 16`** (`BareCloseOutLeftRest.sixteen`).  What is left has `l` of the first colour, `l'` of the second, twins of the second colour at `X - 5/2`, `l'` above `X - 2` and at most at `X - 7/4`, and a follower of its half at `X - 11/4`.
5. **`BareClose` is over in time or `BareCloseOutLeftClose`** (`over_or_bareCloseOutLeftClose`), two colours, even `n ≥ 8`: `BareCloseOutLeftRest` for one of the leaders.  `BareCloseJoinIn` is gone, by `SevenLastBareCloseIn.bareCloseIn_not`.

**What is smaller.**  `BareCloseOutLeftRest` is contained in `BareCloseOutLeft` (`BareCloseOutLeftRest.old`), and `BareCloseOutLeftClose` in `BareCloseOut` (`BareCloseOutLeftClose.old`); what they take out is over in time, by 3 and 5.  It is not shown that a run reaches a
state that is taken out.  Without twins on their row nothing is taken out of `BareCloseOutLeft`.

## Why

* **The seat of `l'`** (`bareCloseOutLeft_seat`).  The robot that looks sees a service or a final phase.  There a leader on its base column is at `X`, on a row, or called by a full last signal, or all followers are on their rows.  `OutLeft.deep` gives a follower more than `3/4`
  under `l'`, and by `BareCloseOutStuck` it is at most `1/4` under the twins.  So it is on no row, and `l'` is neither on a row nor at `X`: a follower calls `l'`.  A caller of a lower row would give `BareCloseOutStuck`, and one of the other half would have the nearer twin
  before it.  So it is in the half of `l'`, exactly `1/4` under the twins.
* **It stays under them** (`BareCloseOutLeftUnder.keeps`).  While a leader is outside no follower gets a new target.  With both leaders home `k` reads the level of the twins.  If it takes their colour for its own, it is off its row, so it is the closest one for a leader of
  this colour, which is `l'`; as `l'` is not at the height `h`, it waits for `k`, and `k` aims at `h - 1/4`.  The program makes one exception: a leader of a *smaller* colour off its row.  This can only be `l`, and it is the case that is left.  If `k` takes another colour, its aim is
  at most at `h - 3/4`.  So there is no homecoming, and `SevenLastHomeOutBack.over_or_called` ends the start.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is
`R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place).  *Past* is `P : Past` (from the last rest to `t`).  *Team* is `h` or `tm : Team`, and *Even* `ho` (one state).  *Side* is `o` (`l'` is not inside at `t`), *Out* is `o'` or `out'`
(the target of `l'` is outside at `t`).  *Twins* is `W : BareCloseOutTwins` at `t`.  *Under* is `U : BareCloseOutLeftUnder` at `t`.  *Hues* is `hc` (not: `l'` has the colour of the twins and `l` a smaller one).  `hE` is a number of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`bareCloseOutLeft_look`** | *Team*, *Even*, `hi` (`i` is a follower), `hT : Turn` (it looks), `home` (all leaders on their base columns) | PROVED, one look, any colours |
| **`bareCloseOutLeft_gate`** | *Team*, *Even*, *Eight*, `home`, `hg` (`g` is a follower), `hc`, `hcf` (the colours that are shown), `hG` (a service or a final phase is shown), `V : Views` of `g`, `hp` (`p` leads at `β`) | PROVED, one view, any colours |
| `bareCloseOutLeft_final` | *Team*, `hi` (`i` is a leader), `hF : InFinal` for its view, `hp` (`p` leads at `β`) | PROVED, one view, any colours |
| `bareCloseOutLeft_nat` | `h1`, `h2` | PROVED, numbers |
| **`bareCloseOutLeft_seat`** | *Open*, *Eight*, *Now*, *Home*, *Read* | PROVED, one state, any colours |
| `BareCloseOutLeftUnder.no_home` | *Under* | PROVED, one state |
| **`BareCloseOutLeftUnder.keeps`** | *Under*, *Open*, *Eight*, *Now*, *Side*, *Hues*, `hl` (`k` looks) | PROVED, one look, any colours |
| `BareCloseOutLeftUnder.next` | *Under*, *Open*, *Eight*, *Now*, *Side*, *Out*, *Hues* | PROVED, one event, any colours |
| `BareCloseOutLeftUnder.lasts` | *Under*, *Open*, *Eight*, *Side*, *Out*, *Hues*; for each `σ` from `t` to `T` | PROVED, over time, any colours |
| **`over_of_bareCloseOutLeftUnder`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, *Out*, *Under*, *Hues*, `hE` | PROVED: over in time; `SevenLastHomeOutBack.outEpochs` |
| `BareCloseOutLeftRest.old` | `h : BareCloseOutLeftRest` | PROVED: `BareCloseOutLeft` |
| **`bareCloseOutLeft_places`** | *Open*, *Eight*, *Now*, *Home*, *Read*, *Sink*, `L : BareCloseOutLeft`, *Twins*, `hX` (they are on their row under `X`) | PROVED, one state, any colours |
| **`over_or_bareCloseOutLeftRest`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, *Read*, *Sink*, `L : BareCloseOutLeft`, `hE` | PROVED: over in time or `BareCloseOutLeftRest`; `SevenLastHomeOutBack.outEpochs`; `BareCloseOutLeftRest` is OPEN |
| **`BareCloseOutLeftRest.sixteen`** | `L : BareCloseOutLeftRest`, *Past*, *Open*, `n16 : 16 ≤ n`, *Low*, `hE`, *Two*, *Home*, *Read* | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| `BareCloseOutLeftClose.old` | `h : BareCloseOutLeftClose` | PROVED: `BareCloseOut` |
| **`over_or_bareCloseOutLeftClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED: over in time or `BareCloseOutLeftClose`; `bareCloseOutEpochs`; `BareCloseOutLeftClose` is OPEN |
| `BareCloseOutLeftSeat`, `BareCloseOutLeftUnder`, `BareCloseOutLeftHeld`, `BareCloseOutLeftRest`, `BareCloseOutLeftClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **The case that is left for `n ≥ 16`**, two colours: `l` of the first colour, `l'` of the second, with the places of result 4.  There the follower `1/4` under the twins may go back to their row while `l` is off the row of its own colour.  It is not shown to end, nor to be
  impossible, and no run with it is given.
* **`n` from 8 to 14 without twins on their row**: nothing is taken out of `BareCloseOutLeft`.  This is item (2).
* **The statement from a start**, item (3): `SevenLastBareAstray.start_or_bareClose` leads to `BareClose`, and `over_or_bareCloseOutLeftClose` goes on from there, but the two are not joined here, since importing that file too makes the closure larger than 250.
* **Three or more colours**: results 1, 2 and 3 hold for them, but that there are twins, and result 5, are for two colours.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a homecoming in the case that is left.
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

namespace SevenLastBareCloseOutLeft

open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half)
open SevenLastFalls (Views)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn sig_off)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeJoin (OnRow)
open SevenLastHomeInRest (Past)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareClose)
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenSeenInside (seenBy mem_seenBy)
open SevenLastBadInside (Shown svc_foll)
open SevenLastManyLeader (hue lift both_on closest_one)
open SevenLastBareCloseOut

/-! ## 1. One look of a follower, with the reason for its aim -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β X X₀ y ρ : ℝ} {g i j k p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **One look of a follower while the leaders are on their base columns**, as `SevenLastCaseOne.look_exact`, with the reason for the aim: it stays; or it aims `1/4` under the row; or it aims at the row or above it, and then no leader of the colour
that it takes, off the height of this row, waits for it in its own half, or a leader of a smaller colour is off its own row. -/
theorem bareCloseOutLeft_look (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      (s = -(1 / 4) ∨ (|s| ≤ 1 / 4 ∧ ((¬ ∃ β p, Leads x β p ∧ Own β (x i).1 ∧ col p = a ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) ∨
        ∃ β p, Leads x β p ∧ col p < a ∧ (x p).2 ≠ row X (rk (palette col) (col p))))) := by

  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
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
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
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
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β p, Leads x β p → col p = a → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) → Needs n (palette col) W X (x i).1 a β := by
    intro β p hp hpc hne cl
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q hq hqf hqc => ?_, _, mem hpi, home _ _ hp, hpc, fun h1 => hne ?_⟩
    · rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨k, hk, rfl⟩ := (hQ q).1 hq
        exact cl k hk hqf hqc
    · have h1 : (x p).2 - (x i).2 = row X (rk (palette col) a) := h1
      have : row (X + (x i).2) (rk (palette col) a) = row X (rk (palette col) a) + (x i).2 := by unfold row; ring
      linarith
  have lower_off : LowerOff n (palette col) W X a → ∃ β p, Leads x β p ∧ col p < a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) (col p)) := by
    rintro ⟨β, hβ, q, hq, hn, hlt, hne⟩
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd hlt (lt_irrefl _)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
      refine ⟨β, p, ⟨hβ, wide_of_near hn⟩, hlt, fun h1 => hne ?_⟩
      show (x p).2 - (x i).2 = row X (rk (palette col) (col p))
      rw [h1]; unfold row; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨no, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨no, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl rfl⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr ⟨by rw [abs_of_pos (by norm_num)], .inl fun ⟨γ, p, hp, how, hpc, hne, cl⟩ => no ⟨γ, needs γ p hp hpc hne cl, how⟩⟩⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr ⟨by norm_num, ?_⟩⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inr (lower_off hL)
    · exact .inl fun ⟨γ, p, hp, _, hpc, hne, cl⟩ => no ⟨⟨γ, needs γ p hp hpc hne cl⟩, hL⟩

/-! ## 2. What the view at the last step says about a leader that is neither on a row nor at `X` -/

/-- **The seat of a leader at height `y`** in the view of `i`, in which `j` has the colour `κ j`: `y` is `X` or the height of a row; or all followers are on their rows; or some follower `k`, the closest of its colour, gives a full last signal to the
base `β`, and its row is not above `y`. -/
def BareCloseOutLeftSeat (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (i : Fin n) (β y X : ℝ) : Prop :=
  ∃ κ : Fin n → Fin m, (∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) ∧ (∀ j, Foll n (x j).1 → κ j ∈ palette col) ∧
    (y = X ∨ (∃ d : ℕ, y = row X d) ∨ (∀ j, Foll n (x j).1 → (x j).2 = row X (rk (palette col) (κ j))) ∨
      ∃ k, Foll n (x k).1 ∧ (Own β (x k).1 → (x k).2 = row X (rk (palette col) (κ k)) - 1 / 4) ∧ (¬ Own β (x k).1 → (x k).2 = row X (rk (palette col) (κ k)) + 1 / 4) ∧
        (∀ j, Foll n (x j).1 → |(x j).1 - β| < |(x k).1 - β| → κ j ≠ κ k) ∧ row X (rk (palette col) (κ k)) ≤ y)

/-- **The seat, if a follower `g` with an open gate looks**, any number of colours, leaders on their base columns, even `n ≥ 8`.  As `SevenLastTrueLeft.gate_exact`, which needs two colours. -/
theorem bareCloseOutLeft_gate (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (home : ∀ β p, Leads x β p → (x p).1 = β) (hg : Foll n (x g).1) (hc : ∀ j, c j ∈ palette col)
    (hcf : ∀ q, q ≠ g → Foll n (x q).1 → c q = col q) (hG : InService n (palette col) (Shown x c (x g).2) X₀ ∨ InFinal n (palette col) (Shown x c (x g).2) X₀) (V : Views col x g a X)
    (hp : Leads x β p) : BareCloseOutLeftSeat x col g β (x p).2 X := by
  have hs : ∀ {j}, j ≠ g → hue col g a j = col j := fun h => ite_eq_right h
  have hsg : hue col g a g = a := ite_eq_left rfl
  have hmem : ∀ j, hue col g a j ∈ palette col := fun j => by
    by_cases h : j = g
    · rw [h, hsg]; exact V.mem
    · rw [hs h]; exact mem_palette _ _
  refine ⟨hue col g a, fun j h _ => hs h, fun j _ => hmem j, ?_⟩
  have far : ∀ {γ q k}, Leads x γ q → Foll n (x k).1 → Own γ (x k).1 → ∀ {Z}, (x q).1 ≠ (sig n (palette col).card γ Z (x k).1 (rk (palette col) (c k))).1 := fun {γ q k} hq hk hko {Z} h =>
    sig_off hq.1 (tm.onCol hk) hko hk (rk_pos (hc _)) (rk_le (palette col) _) (h.symm.trans (home _ _ hq))
  have reach : Reach n (palette col) (Shown x c (x g).2) β X₀ ((x p).1, (x p).2 - (x g).2) → (x p).2 = X₀ + (x g).2 := fun h => by
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have e1 : (x p).1 - β = s * ((sig n (palette col).card β X₀ (x j).1 (rk (palette col) (c j))).1 - β) := e1
      have e2 : (x p).2 - (x g).2 - X₀ = s * ((sigOf n (palette col) β X₀ (((x j).1, (x j).2 - (x g).2), c j)).2 - X₀) := e2
      have s0 : s = 0 := by
        rw [home β p hp, sub_self] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_right fun h => far hp hqf hqo (Z := X₀) (by rw [home β p hp]; linarith)
      rw [s0, zero_mul] at e2; linarith
  let R : Fin n → ℝ → Prop := fun j β => ∃ p, Leads x β p ∧ col p = col j ∧ ∀ k, k ≠ g → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|
  let A : Fin n → Prop := fun j => gap col x X j ≠ 0
  have hR : ∀ j, j ≠ g → Foll n (x j).1 → A j → ∃ β, Base n β ∧ R j β := fun j jg hj h => by
    obtain ⟨β, p, hp, hpc, -, hk, -⟩ := (V.others j jg hj).2 h
    exact ⟨β, hp.1, p, hp, hpc, hk⟩
  have inj : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A i → A j → R i β → R j β → i = j := fun i j β hβ hi hj ig jg _ _ ⟨p, hp, hpc, h1⟩ ⟨p', hp', hpc', h2⟩ => by
    obtain rfl := tm.lead_one hp hp'
    exact closest_one tm ho hβ hi hj (h1 j jg hj (hpc'.symm.trans hpc)) (h2 i ig hi (hpc.symm.trans hpc'))
  have gapE : ∀ j, gap col x X j = (x j).2 - (X - (rk (palette col) (col j) + 1 / 2)) := fun j => rfl
  rcases hG with hI | hF
  · -- a service: some follower beside `g` is on its row under `X`, and on its row or on the level of the service
    obtain ⟨j₀, jg, hj, h0, -⟩ := both_on tm ho n8 g hR hR inj inj
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    rw [gapE] at h0
    have hy := reach (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
    rcases svc_foll (hcf j₀ jg hj) hj hI with h | h | ⟨γ, q, hq, hqo, h, -⟩
    · refine .inr (.inl ⟨rk (palette col) (col j₀), ?_⟩)
      unfold row; linarith
    · left
      unfold rowOf row at h; linarith
    · exact absurd (by rw [hcf j₀ jg hj]; exact congrArg Prod.fst h) (far hq hj hqo (Z := X₀ + (x g).2))
  · -- the final phase: the level is `X`, and `g` is shown with the colour `a`
    have offE : ∀ j, off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - (X₀ + (x g).2 - (rk (palette col) (c j) + 1 / 2)) := fun j => by
      unfold off row; simp only; ring
    let R' : Fin n → ℝ → Prop := fun j β => ∀ k, Foll n (x k).1 → c k = c j → |(x j).1 - β| ≤ |(x k).1 - β|
    let A' : Fin n → Prop := fun j => off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) ≠ 0
    have hR' : ∀ j, j ≠ g → Foll n (x j).1 → A' j → ∃ β, Base n β ∧ R' j β := fun j _ hj h => by
      obtain ⟨β, -, -, -, -, hC⟩ := ((hF.1 _ (Shown.mem j) hj).2 h).2.1
      exact ⟨β, hC.1, fun k hk hkc => hC.2.1 _ (Shown.mem k) hk hkc⟩
    have inj' : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A' i → A' j → R' i β → R' j β → i = j := fun i j β hβ hi hj _ _ hi' hj' h1 h2 => by
      have h3 : c j = c i := ((hF.1 _ (Shown.mem i) hi).2 hi').1 _ (Shown.mem j) hj hj'
      exact closest_one tm ho hβ hi hj (h1 j hj h3) (h2 i hi h3.symm)
    obtain ⟨j₀, jg, hj, h0, h0'⟩ := both_on tm ho n8 g hR hR' inj inj'
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    have h0' : off (palette col) X₀ (((x j₀).1, (x j₀).2 - (x g).2), c j₀) = 0 := not_not.1 h0'
    rw [gapE] at h0
    rw [offE, hcf j₀ jg hj] at h0'
    have eX : X₀ + (x g).2 = X := by linarith
    have cg : c g = a := by
      have h1 := (hF.1 _ (Shown.mem g) hg).1
      rw [offE, eX] at h1
      obtain ⟨h1, h2⟩ := abs_le.1 h1
      obtain ⟨h3, h4⟩ := abs_le.1 V.own.1
      unfold row at h3 h4
      exact SevenLastFalls.rk_close (hc g) V.mem (abs_lt.2 ⟨by linarith, by linarith⟩)
    have ch : ∀ {j}, Foll n (x j).1 → c j = hue col g a j := fun {j} hj => by
      by_cases h : j = g
      · rw [h, hsg, cg]
      · rw [hs h, hcf j h hj]
    have liftE : ∀ {j}, Foll n (x j).1 → off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - row X (rk (palette col) (hue col g a j)) := fun {j} hj => by
      rw [offE, eX, ch hj]; rfl
    rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h | h | ⟨-, hy, -, q, hq, hqf, hqc, hC, hq4⟩ | ⟨h, -⟩
    · refine .inr (.inl ⟨rk (palette col) (c p), ?_⟩)
      have h4 : (x p).2 - (x g).2 = X₀ - (rk (palette col) (c p) + 1 / 2) := h.2.2
      unfold row; linarith
    · left
      have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · right; right; right
      obtain ⟨k, rfl⟩ := Shown.ex hq
      have h4 := hC.2.2
      rw [liftE hqf] at h4 hq4
      have hqc : c k = c p := hqc
      refine ⟨k, hqf, fun ho => ?_, fun ho => ?_, fun j hj hlt h5 => ?_, ?_⟩
      · rcases h4 with ⟨h4, -⟩ | ⟨-, h5⟩
        · rw [abs_of_neg h4] at hq4; linarith
        · exact absurd ho h5
      · rcases h4 with ⟨-, h5⟩ | ⟨h4, -⟩
        · exact absurd h5 ho
        · rw [abs_of_pos h4] at hq4; linarith
      · exact absurd (hC.2.1 _ (Shown.mem j) hj (by show c j = c k; rw [ch hj, ch hqf, h5])) (not_le.2 hlt)
      · have hy : row X₀ (rk (palette col) (c p)) ≤ (x p).2 - (x g).2 := hy
        rw [← ch hqf, hqc]
        unfold row at hy ⊢; linarith
    · right; right; left
      intro j hj
      have h1 := h _ (Shown.mem j) hj
      have h2 := liftE hj
      unfold Right at h1
      unfold off at h2
      rw [h1, sub_self] at h2
      linarith

/-- **The seat, if a leader `i` looks** and sees a final phase under `X`, any number of colours. -/
theorem bareCloseOutLeft_final (tm : Team x col e) (hi : Leads x b i) (hF : InFinal n (palette col) (seenBy col x i a) X) (hp : Leads x β p) : BareCloseOutLeftSeat x col i β (x p).2 X := by
  have ni : ∀ {j}, Foll n (x j).1 → j ≠ i := fun hj h => tm.not_foll hi (h ▸ hj)
  have fol : ∀ {q}, q ∈ seenBy col x i a → Foll n q.1.1 → ∃ j, q = (x j, col j) := fun {q} hq hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases h : j = i
    · exact absurd h (ni (j := j) hf)
    · exact ⟨j, by simp only [ite_eq_right h]⟩
  refine ⟨col, fun _ _ _ => rfl, fun _ _ => mem_palette _ _, ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, (x p, d) ∈ seenBy col x i a := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  rcases hF.2 β hp.1 _ hd hp.2 with h | h | ⟨-, hy, -, q, hq, hqf, hqc, hC, hq4⟩ | ⟨h, -⟩
  · exact .inr (.inl ⟨_, h.2.2⟩)
  · exact .inl (congrArg Prod.snd h)
  · right; right; right
    obtain ⟨k, rfl⟩ := fol hq hqf
    have h4 := hC.2.2
    have hqc : col k = d := hqc
    unfold off at h4 hq4
    simp only at h4 hq4
    refine ⟨k, hqf, fun ho => ?_, fun ho => ?_, fun j hj hlt h5 => ?_, ?_⟩
    · rcases h4 with ⟨h4, -⟩ | ⟨-, h5⟩
      · rw [abs_of_neg h4] at hq4; linarith
      · exact absurd ho h5
    · rcases h4 with ⟨-, h5⟩ | ⟨h4, -⟩
      · exact absurd h5 ho
      · rw [abs_of_pos h4] at hq4; linarith
    · exact absurd (hC.2.1 _ (mem_seenBy (ni hj)) hj h5) (not_le.2 hlt)
    · rw [hqc]; exact hy
  · exact .inr (.inr (.inl fun j hj => h _ (mem_seenBy (ni hj)) hj))

/-- No natural number lies strictly between two neighbours. -/
theorem bareCloseOutLeft_nat {d d' : ℕ} (h1 : (d : ℝ) < d') (h2 : (d' : ℝ) < d + 1) : False := by
  have h1 : d < d' := by exact_mod_cast h1
  have h2 : d' < d + 1 := by exact_mod_cast h2
  omega

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ N J : ℕ} {H X h : ℝ}

/-- **The seat of `l'` at a last step**, any number of colours: the robot `i` of the view looks at `t`. -/
theorem bareCloseOutLeft_seat (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    ∃ i, r.Looks t i ∧ BareCloseOutLeftSeat (plc r α c t) w.1.col i b' (plc r α c t l').2 X := by
  have D := O.duo
  have hm := SevenLastHomeStrip.homes D home home'
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  rcases R with ⟨i, a, ⟨hi, hl, ne⟩, V⟩ | ⟨β, p, a, hp, hl, -, hF⟩
  · have nh : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨_, _, _, β, p, hp, hne⟩ => hne (hm β p hp)
    rcases SevenLastBadInside.gate tm (O.no_wait ht) nh hi.foll (D.look hl).2.2 with h | ⟨κ, h1, h2, X₀, h3⟩
    · exact absurd h ne
    · exact ⟨i, hl, bareCloseOutLeft_gate tm D.even n8 hm hi.foll h1 h2 h3 V (D.lead' t)⟩
  · exact ⟨p, hl, bareCloseOutLeft_final tm hp hF (D.lead' t)⟩

/-! ## 3. A follower of the half of `l'` under the twins -/

/-- **Twins at `h`, and a follower `k` of the half of `l'` with place and target under `h`**, while `l'` has left its base column or is not at the height `h`.  A condition on one state. -/
structure BareCloseOutLeftUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g k : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  twins : BareCloseOutTwins r α c b b' l l' f g h t
  mem : Inner w.1.n (plc r α c t k).1
  own : Own b' (plc r α c t k).1
  low : (plc r α c t k).2 < h
  aim : (tgt r α c t k).2 < h
  lead : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≠ h

theorem BareCloseOutLeftUnder.no_home (U : BareCloseOutLeftUnder r α c b b' l l' f g k h t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have h1 := hH.1 f U.twins.free.1
  have h2 := hH.1 k U.mem
  have h3 := U.low
  rw [U.twins.rest.1] at h1
  linarith

/-- **When `k` looks, its new target is under `h` too**, unless `l'` has the colour of the twins and `l` a smaller one: if `k` takes the colour of the twins, `l'` waits for it, and it aims at `h - 1/4`.  Any number of colours. -/
theorem BareCloseOutLeftUnder.keeps (U : BareCloseOutLeftUnder r α c b b' l l' f g k h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hc : ¬ (w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f)) (hl : r.Looks t k) : (tgt r α c (t + 1) k).2 < h := by
  have D := O.duo
  have W := U.twins
  have low := U.low
  obtain ⟨-, -, hT⟩ := D.look hl
  have stay : tgt r α c (t + 1) k = plc r α c t k → (tgt r α c (t + 1) k).2 < h := fun h => by rw [h]; exact low
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht U.mem hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht U.mem hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  have hy := U.lead.resolve_left (not_lt.2 z')
  rcases SevenSeenService.foll_look tm (O.no_wait ht) U.no_home U.mem.foll hT with h | home | ⟨β, p, hp, hown, Ξ, q, k1, k2, hs, -⟩
  · exact stay h
  swap
  · exfalso
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol U.mem.foll) hown U.own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    exact sig_off hp.1 (tm.onCol U.mem.foll) hown U.mem.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')
  rcases bareCloseOutLeft_look tm D.even U.mem.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact stay h
  have apart : ∀ {q}, (plc r α c t q).2 = h → q ≠ k := fun hq h1 => by rw [h1] at hq; linarith
  have eh := W.seen D n8 tm V (apart W.rest.1) (apart W.rest'.1)
  rw [hz]
  by_cases ha : a = w.1.col f
  · subst ha
    have er : row X (rk (palette w.1.col) (w.1.col f)) = h := by unfold row; exact eh.symm
    have neg : (plc r α c t k).2 - row X (rk (palette w.1.col) (w.1.col f)) < 0 := by rw [er]; linarith
    obtain ⟨γ, p, hp, hpc, hto, cl⟩ := V.own.2 neg.ne
    rcases hto with ⟨-, how⟩ | ⟨h1, -⟩
    swap
    · exact absurd h1 neg.not_gt
    obtain rfl : γ = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol U.mem.foll) how U.own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    rw [er] at hs ⊢
    rcases hs with rfl | ⟨-, no | ⟨γ', q, hq, hlt, -⟩⟩
    · exact bareCloseOut_mix b0 b1 low (by linarith)
    · exact absurd ⟨γ, p, hp, how, hpc, hy, cl⟩ no
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨hlt, hpc⟩ hc
      · exact absurd hpc hlt.ne
  · have gp := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ha
    obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
    have s1 : s ≤ 1 / 4 := by
      rcases hs with rfl | ⟨hs, -⟩
      · norm_num
      · exact (abs_le.1 hs).2
    unfold row at h1 h2 ⊢
    have gp : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by
      rcases le_abs.1 gp with gp | gp <;> linarith
    exact bareCloseOut_mix b0 b1 low (by linarith)

/-- One event. -/
theorem BareCloseOutLeftUnder.next (U : BareCloseOutLeftUnder r α c b b' l l' f g k h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1)
    (hc : ¬ (w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f)) : BareCloseOutLeftUnder r α c b b' l l' f g k h (t + 1) := by
  have D := O.duo
  have hk : (plc r α c (t + 1) k).2 < h ∧ (tgt r α c (t + 1) k).2 < h := by
    rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨bareCloseOut_mix b0 b1 U.low U.aim, U.aim⟩
    · rw [e1]; exact ⟨U.low, U.keeps O n8 ht o hc hl⟩
  refine ⟨U.twins.next O ht o, D.inner (t + 1) U.mem, by rw [D.column (t + 1) U.mem]; exact U.own, hk.1, hk.2, ?_⟩
  rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rcases b0.eq_or_lt with rfl | b0
    · have : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1]; unfold partWay; simp
      rw [this]; exact U.lead
    · left
      rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_pos b0 o', mul_nonneg (sub_nonneg.2 b1) o]
  · rw [e1]; exact U.lead

theorem BareCloseOutLeftUnder.lasts (U : BareCloseOutLeftUnder r α c b b' l l' f g k h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1)
    (hc : ¬ (w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f)) :
    ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutLeftUnder r α c b b' l l' f g k h σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨U, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    obtain ⟨h2, h3, h4⟩ := ih (by omega)
    exact ⟨h2.next O n8 (by omega) h3 h4 hc, bareCloseOut_lead O h3 h4 fun _ => h2.no_home⟩

/-- **The target of `l'` outside, both leaders home, and a follower of the half of `l'` under the twins: over in time**, unless `l'` has the colour of the twins and `l` a smaller one.  Any number of colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutLeftUnder (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (U : BareCloseOutLeftUnder r α c b b' l l' f g k h t)
    (hc : ¬ (w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f))
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (U.lasts O n8 (by rw [home', offs_base D.b0']) out' hc σ s1 s2).1.no_home ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 4. The residual -/

/-- **What is left with twins `f`, `g` at `h`**, a condition on one state: `l'` has their colour and `l` a smaller one; `l'` is more than `1/2` and at most `3/4` above them; and a follower `k` of the half of `l'` is exactly `1/4` under them, with its
target there or lower, and it has their colour or it looks now. -/
structure BareCloseOutLeftHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' f : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  first : w.1.col l < w.1.col f
  second : w.1.col l' = w.1.col f
  high : h + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ h + 3 / 4
  seat : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ (plc r α c t k).2 = h - 1 / 4 ∧ (tgt r α c t k).2 ≤ h - 1 / 4 ∧ (w.1.col k = w.1.col f ∨ r.Looks t k)

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutLeft`, and all twins on their row under `X` are `BareCloseOutLeftHeld`. -/
def BareCloseOutLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutLeft r α c b b' l l' X t ∧
    ∀ f g h, BareCloseOutTwins r α c b b' l l' f g h t → h = row X (rk (palette w.1.col) (w.1.col f)) → BareCloseOutLeftHeld r α c b' l l' f h t

/-- It is contained in `BareCloseOutLeft`. -/
theorem BareCloseOutLeftRest.old (h : BareCloseOutLeftRest r α c b b' l l' X t) : BareCloseOutLeft r α c b b' l l' X t := h.1

/-- **The places with twins on their row**, any number of colours: `l'` is more than `1/2` and at most `3/4` above them, and a follower of its half is exactly `1/4` under them.  `sink`: no target of a follower is above its place. -/
theorem bareCloseOutLeft_places (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X)
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (L : BareCloseOutLeft r α c b b' l l' X t) (W : BareCloseOutTwins r α c b b' l l' f g h t)
    (hX : h = row X (rk (palette w.1.col) (w.1.col f))) : (h + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ h + 3 / 4) ∧
      ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ (plc r α c t k).2 = h - 1 / 4 ∧ (tgt r α c t k).2 ≤ h - 1 / 4 ∧ (w.1.col k = w.1.col f ∨ r.Looks t k) := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  have onf : OnRow r α c b b' l l' X t f := ⟨W.free, by unfold gap rowOf; rw [W.rest.1, hX, sub_self]⟩
  have ong : OnRow r α c b b' l l' X t g := ⟨W.free', by unfold gap rowOf; rw [W.rest'.1, hX, W.hue, sub_self]⟩
  have up : (plc r α c t l').2 ≤ h + 3 / 4 := by rw [← W.rest.1]; exact bareCloseOut_low L.1.1.old.old onf ong W.ne W.hue
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → h - 1 / 4 ≤ (plc r α c t j).2 := fun j hj => by
    by_contra h1
    have h1 := not_le.1 h1
    exact L.2 ⟨f, g, h, j, W, hj, .inl ⟨h1, (sink j hj).trans_lt h1⟩⟩
  obtain ⟨g₀, i0, d0⟩ := L.1.1.old.old.deep
  have n0 := near g₀ i0
  have hi : h + 1 / 2 < (plc r α c t l').2 := by linarith
  refine ⟨⟨hi, up⟩, ?_⟩
  have rp : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  unfold row at hX
  obtain ⟨i, hl, κ, h1, h2, h3⟩ := bareCloseOutLeft_seat O n8 ht home home' R
  rcases h3 with h3 | ⟨d, h3⟩ | h3 | ⟨k, hk, k1, k2, k3, k4⟩
  · linarith
  · unfold row at h3
    exact (bareCloseOutLeft_nat (d := d) (d' := rk (palette w.1.col) (w.1.col f)) (by linarith) (by linarith)).elim
  · have := h3 g₀ i0.foll
    unfold row at this
    exact (bareCloseOutLeft_nat (d := rk (palette w.1.col) (w.1.col f)) (d' := rk (palette w.1.col) (κ g₀)) (by linarith) (by linarith)).elim
  · have ik := inner_of tm hk
    have nk := near k ik
    unfold row at k1 k2 k4
    by_cases hd : κ k = w.1.col f
    · by_cases ow : Own b' (plc r α c t k).1
      · have pk : (plc r α c t k).2 = h - 1 / 4 := by rw [k1 ow, hd, hX]
        refine ⟨k, ik, ow, pk, by rw [← pk]; exact sink k ik, ?_⟩
        by_cases hki : k = i
        · exact .inr (hki ▸ hl)
        · exact .inl ((h1 k hki hk).symm.trans hd)
      · exfalso
        have nr : ∀ {q}, Inner w.1.n (plc r α c t q).1 → Own b' (plc r α c t q).1 → w.1.col q = w.1.col f → q ≠ i → False := fun {q} hq oq cq qi =>
          k3 q hq.foll (bareCloseJoin_near D.even (D.lead' t).1 (tm.onCol hq.foll) oq ow) (by rw [h1 q qi hq.foll, cq, hd])
        by_cases hfi : f = i
        · exact nr W.free'.1 W.own' W.hue.symm fun h => W.ne (hfi.trans h.symm)
        · exact nr W.free.1 W.own rfl hfi
    · exfalso
      have gp := SevenLastBareAstray.bare_rank_gap (h2 k hk) (mem_palette w.1.col f) hd
      have p1 : (plc r α c t k).2 ≤ X - ((rk (palette w.1.col) (κ k) : ℝ) + 1 / 2) + 1 / 4 := by
        by_cases ow : Own b' (plc r α c t k).1
        · rw [k1 ow]; linarith
        · rw [k2 ow]
      rcases le_abs.1 gp with gp | gp <;> linarith

/-- **`BareCloseOutLeft` leads in time to the end of the start, or it is `BareCloseOutLeftRest`**, any number of colours, even `n ≥ 8`: what the new residual takes out is over in time. -/
theorem over_or_bareCloseOutLeftRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (L : BareCloseOutLeft r α c b b' l l' X t) (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutLeftRest r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨L, fun f g h W hX => ?_⟩
  obtain ⟨hy, k, hk, ow, pk, tk, ck⟩ := bareCloseOutLeft_places O n8 (epochs_le hE) home home' R sink L W hX
  have hc : w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f := by
    by_contra hc
    exact hO (over_of_bareCloseOutLeftUnder D n8 hF hH hN hJ home home' L.1.1.old.old.out ⟨W, hk, ow, by linarith, by linarith, .inr (by linarith [hy.1] : h < _).ne'⟩ hc hE)
  exact ⟨hc.1, hc.2, hy, k, hk, ow, pk, tk, ck⟩

/-- **With sixteen robots or more**, two colours, in the residual at the first last step: `l` has the first colour and `l'` the second; twins of the second colour rest at `X - 5/2`; `l'` is above `X - 2` and not above `X - 7/4`; and a follower of
the half of `l'` is exactly at `X - 11/4`, with its target there or lower. -/
theorem BareCloseOutLeftRest.sixteen (L : BareCloseOutLeftRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n16 : 16 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    (rk (palette w.1.col) (w.1.col l) = 1 ∧ rk (palette w.1.col) (w.1.col l') = 2) ∧ (X - 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ X - 7 / 4) ∧
      (∃ f g, BareCloseOutTwins r α c b b' l l' f g (X - 5 / 2) t ∧ rk (palette w.1.col) (w.1.col f) = 2) ∧
      ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ (plc r α c t k).2 = X - 11 / 4 ∧ (tgt r α c t k).2 ≤ X - 11 / 4 ∧ (rk (palette w.1.col) (w.1.col k) = 2 ∨ r.Looks t k) := by
  obtain ⟨f, g, h, W, hh, -⟩ := bareCloseOut_sixteen P O n16 hH hN hE card home home' R L.1.1
  have near : |h - row X (rk (palette w.1.col) (w.1.col f))| ≤ 1 / 4 := by
    have hf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 → |h - row X (rk (palette w.1.col) (w.1.col f))| ≤ 1 / 4 := fun h1 => by
      unfold gap rowOf at h1; rwa [W.rest.1] at h1
    have hg : |gap w.1.col (plc r α c t) X g| ≤ 1 / 4 → |h - row X (rk (palette w.1.col) (w.1.col f))| ≤ 1 / 4 := fun h1 => by
      unfold gap rowOf at h1; rwa [W.rest'.1, ← W.hue] at h1
    rcases SevenLastHomeStrip.near_of_reads O.duo home home' R with h1 | ⟨i, -, -, -, -, -, h1⟩
    · exact hf (h1 f W.free.1)
    · by_cases hfi : f = i
      · exact hg (h1 g (fun h => W.ne (hfi.trans h.symm)) W.free'.1)
      · exact hf (h1 f hfi W.free.1)
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  obtain ⟨n1, n2⟩ := abs_le.1 near
  have hX : h = row X (rk (palette w.1.col) (w.1.col f)) := by
    unfold row at n1 n2 ⊢
    rcases rank f with hr | hr <;> rw [hr] at n1 n2 ⊢ <;> rcases hh with hh | hh <;> push_cast at n1 n2 ⊢ <;> linarith
  obtain ⟨c1, c2, hy, k, hk, ow, pk, tk, ck⟩ := L.2 f g h W hX
  have lt := rk_lt (mem_palette w.1.col f) c1
  have rf : rk (palette w.1.col) (w.1.col f) = 2 := by rcases rank f with h1 | h1 <;> rcases rank l with h2 | h2 <;> omega
  have rl : rk (palette w.1.col) (w.1.col l) = 1 := by rcases rank l with h2 | h2 <;> omega
  obtain rfl : h = X - 5 / 2 := by rw [hX, rf]; unfold row; push_cast; ring
  exact ⟨⟨rl, by rw [c2, rf]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨f, g, W, rf⟩, k, hk, ow, by rw [pk]; ring, by linarith, ck.imp (fun h => by rw [h, rf]) id⟩

/-! ## 5. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutLeftRest` for one of the leaders at the first last step `t`.  `BareCloseJoinIn`, which `BareCloseOut` still names, is gone. -/
def BareCloseOutLeftClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutLeftRest r α c b b' l l' X t ∨ BareCloseOutLeftRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOut`. -/
theorem BareCloseOutLeftClose.old (h : BareCloseOutLeftClose r α c b b' l l' s T₁) : BareCloseOut r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => .inl h.1) fun h => .inl h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutLeftClose`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseOut`. -/
theorem over_or_bareCloseOutLeftClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutLeftClose r α c b b' l l' s T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := (over_or_bareCloseOut D n8 hF hH hN hJ card h hE).resolve_left hO
  unfold bareCloseOutEpochs at hE
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  have st := S.root.trans S.late
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T :=
    epochs_fewer (epochs_earlier tT hE) (by unfold SevenLastBareCloseJoin.bareCloseJoinEpochs SevenLastHomeInLess.crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  obtain ⟨u, P⟩ := Past.of O hH hN K st S.first E1
  have sink := (P.loose t P.le le_rfl).sink
  refine .inr ⟨s₀, t, tT, S, A, X, R, ?_⟩
  rcases h with (h | h) | (h | h)
  · exact .inl ((over_or_bareCloseOutLeftRest D n8 hF hH hN hJ home home' R sink h E).resolve_left hO)
  · exact (SevenLastBareCloseIn.bareCloseIn_not O n8 hH hN card K st S.first E1 home home' h.2).elim
  · exact .inr ((over_or_bareCloseOutLeftRest D.symm n8 hF hH.symm hN hJ home' home R sink h E).resolve_left hO)
  · exact (SevenLastBareCloseIn.bareCloseIn_not O.symm n8 hH.symm hN card (SevenLastHomeInside.rooted_symm K) st S.first E1 home' home h.2).elim

end SevenLastBareCloseOutLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
