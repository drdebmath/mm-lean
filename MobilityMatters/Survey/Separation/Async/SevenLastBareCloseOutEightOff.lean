module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOutEight

@[expose] public section

/-!
# Even teams: `BareCloseOutEightRest`, followers off their rows and old targets

Hub task 8136, after 8121 (`SevenLastBareCloseOutEight.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of item (1), `n = 8`, case (a), how far off its row a follower can be is answered; that the start is then over is proved only for the states that
`BareCloseOutEightOffFirst` takes out.  `n = 8` is not closed (item 2), no run is given and none is excluded (item 3), and of item (4) case (c) is reduced to case (d) (`BareCloseOutEightSecond`), for `n ≥ 14`, two colours, and only if the robot that looks takes its own colour.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns `b` (of `l`) and `b'` (of `l'`), the target of `l'` is outside, and `X` is a level that is read at `t`.  The row of a colour is `X - 3/2` for the first and `X - 5/2` for
the second one.  A follower is *free* if it is not the closest one, to the base of a leader, of the colour of this leader.  *The robot that looks takes its own colour* is `BareCloseOutEightOffTrue`: robots do not know their colour, they conclude it from the view.

## Results

1. **How far off** (`bareCloseOutEightOff_bound`), two colours: each follower is within `1/4` of its row; or it is the robot that looks, it takes the other colour, and it is from `3/4` to `5/4` off.
2. **If the robot that looks takes its own colour** (`BareCloseOutEightOffTrue.off`, `.on`, `.pair`), any colours: free followers are exactly on their rows.  In case (a) of 8121, `f`, `g` of one colour in the half of `l'`, `g` nearer to `b'`: `f` is off its row only as the
   closest one to `b` with the colour of `l`, and then at most `1/4` above it; `g` only as the closest one to `b'` with the colour of `l'`, and then at most `1/4` under it.
3. **A new kind of state that is over in time** (`over_of_bareCloseOutEightOffFirst`), any number of colours, even `n ≥ 8`: `f` is free, of the first colour, in the half of `l'` and rests at `h`; `k` has its colour, with place and target under `h`, as far as they like;
   both are more than `1/4` under it, or `k` is in the half of `l'` and `l'` is off its base column or not at the height `h`.
4. **So `BareCloseOutEightRest` is over in time or it is `BareCloseOutEightOffRest`** (`over_or_bareCloseOutEightOffRest`), a condition on one state; and `BareClose` is over in time or `BareCloseOutEightOffClose` (`over_or_bareCloseOutEightOffClose`, two colours).
5. **What is left, if the robot that looks takes its own colour**, at the first last step, even `n ≥ 8`:
   * each free follower of the first colour in the half of `l'` has an old target under its place (`BareCloseOutEightOffRest.early`), any colours;
   * beside a free follower of the second colour that rests in this half, each other one there has its target more than `1/4` under its row, and if it has the second colour it is then the closest one of all to `b'`; or the two are a pair of the second colour with
     `BareCloseOutLeftHeld`, or with `l'` above `X - 7/4` (`BareCloseOutEightOffRest.late`), two colours;
   * one of the two happens: a free follower of this half has an old target, or a free one of the second colour rests as said (`BareCloseOutEightOffRest.free_eight`), two colours.
6. **If moreover the whole half of `l'` rests** (`BareCloseOutEightOffRest.all`), two colours: `l'` and its half have the second colour; and `BareCloseOutLeftHeld`, or `n = 8`, `l` has the second colour, its half only the first, and `l'` is above `X - 7/4`.
7. **Case (c)** (`BareCloseOutEightOffRest.near`), if the robot that looks takes its own colour, two colours: `g` is the closest follower of all to `b'`.  **For `n ≥ 14`** (`BareCloseOutEightOffRest.fourteen`) only case (d) of 8121 is left, `BareCloseOutEightSecond`.

**What is smaller.**  `BareCloseOutEightOffRest` is contained in `BareCloseOutEightRest` (`BareCloseOutEightOffRest.old`) and `BareCloseOutEightOffClose` in `BareCloseOutEightClose` (`BareCloseOutEightOffClose.old`); what they take out is over in time, by 3 and 4.  It is not
shown that a run reaches a state that is taken out, nor is a state given that lies in the difference.  The open statement is `BareCloseOutEightOffRest`; results 5 to 7 are necessary conditions for it, with the hypotheses of the table, not new residuals.

## Why 3 holds

* **`f` keeps `h`** (`BareCloseOutEightOffFirst.keeps`).  If `f` took a colour of rank `2` or more, its level would be at least `h + 9/4`, and `k`, of the first colour, would be at `h + 1/2` or higher; but it is under `h`.  So `f` takes its own colour, and as it is free it
  is exactly on its row.
* **`k` stays under `h`.**  If it takes its own colour, it sees `f` exactly on its row.  So it is not more than `1/4` under it; then it is the closest one of the colour of `l'`, which waits, and it aims at `h - 1/4`: no leader has a colour before the first, for which it
  would have to wait.  If it takes another colour, it aims more than `1/4` under `h`.  In the half of `l` it may obey a signal of `l`, but these do not lift it.
* **No homecoming**, as `f` and `k` are never at one height.  So `SevenLastHomeOutBack.over_or_called` ends the start.
* The pairs of 8121 need the target of `k` within `1/4` of `h`, and `BareApart` needs another colour; so neither has this state in general.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is
`R : Reads r α c t X`.  *Own* is `S : BareCloseOutEightOffTrue r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place).  *Past* is `P : Past` (from the last rest to `t`).  *Team* is `tm : Team` at `t`.  *Side* is `o` (`l'` is not inside at `t`), *Out* is
`o'` or `out'` (the target of `l'` is outside at `t`).  *Rest* is `L : BareCloseOutEightOffRest`.  *First* is `S : BareCloseOutEightOffFirst`.  *Late* is `hE`, the epochs `SevenLooseReturn.outEpochs N` from `t` to `T`.  *Free* is `F` (`f` is free).  *Epochs* is `hE` with a number
named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `BareCloseOutEightOffTrue.reads` | *Own* | PROVED: it is `Reads` |
| **`bareCloseOutEightOff_bound`** | *Two*, *Read*, `hj` (`j` is a follower) | PROVED, one state |
| **`BareCloseOutEightOffTrue.off`** | *Own*, `hj` (`j` is a follower) | PROVED, one state, any colours |
| `BareCloseOutEightOffTrue.on` | *Own*, *Duo*, *Free* | PROVED, one state, any colours |
| **`BareCloseOutEightOffTrue.pair`** | *Own*, *Duo*, *Team*, `hf`, `hg` (`f`, `g` in the half of `l'`), `hc` (one colour), `nr` (`g` is nearer to `b'`) | PROVED, one state, any colours |
| `BareCloseOutEightOffFirst.no_home`, `.ne` | *First* | PROVED, one state |
| `BareCloseOutEightOffFirst.rank` | *First*, `ha`, `ne` (`a` is another colour of the team) | PROVED, numbers |
| `BareCloseOutEightOffFirst.exact` | *First*, *Duo*, `V : Views` of `j` with the colour of `f`, `jf : f ≠ j` | PROVED, one view |
| `BareCloseOutEightOffFirst.sinks` | *First*, `V : Views` of `k` with the colour `a`, `ne` (`a` is not the colour of `f`), `hu : u ≤ 1/4` | PROVED, one view |
| **`BareCloseOutEightOffFirst.keeps`** | *First*, *Open*, *Now*, *Side*, `hl` (`f` looks) | PROVED, one look, any colours |
| `BareCloseOutEightOffFirst.far_look` | *First*, *Open*, *Now*, *Side*, `hl` (`k` looks), `far` (`k` is more than `1/4` under `h`) | PROVED, one look, any colours |
| **`BareCloseOutEightOffFirst.near_look`** | *First*, *Open*, *Now*, *Side*, `hl` (`k` looks), `own` (`k` is in the half of `l'`), `lead` (`l'` is off its base column or not at `h`) | PROVED, one look, any colours |
| `BareCloseOutEightOffFirst.next` | *First*, *Open*, *Now*, *Side*, *Out* | PROVED, one event, any colours |
| `BareCloseOutEightOffFirst.lasts` | *First*, *Open*, *Side*, *Out*; for each `σ` from `t` to `T` | PROVED, over time, any colours |
| **`over_of_bareCloseOutEightOffFirst`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, *Out*, *First*, *Epochs* | PROVED: over in time, any colours; `SevenLastHomeOutBack.outEpochs` |
| `BareCloseOutEightOffRest.old` | `h : BareCloseOutEightOffRest` | PROVED: `BareCloseOutEightRest` |
| **`over_or_bareCloseOutEightOffRest`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, `L : BareCloseOutEightRest`, *Epochs* | PROVED: over in time or `BareCloseOutEightOffRest`, any colours; `SevenLastHomeOutBack.outEpochs`; `BareCloseOutEightOffRest` is OPEN |
| `BareCloseOutEightOffRest.first` | *Rest*, *Sink*, *Free*, `own` (`f` is in the half of `l'`), `r1` (the first colour), `rest` (`f` rests), `hk`, `ow` (`k` is a follower of this half) | PROVED, one state, any colours |
| `bareCloseOutEightOff_one` | *Duo*, *Team*, `hb` (`β` is a base), `hA` (`A` has only followers) | PROVED, a count |
| `bareCloseOutEightOff_free` | `hA` (`A` has only followers) | PROVED, a count |
| **`BareCloseOutEightOffRest.all`** | *Rest*, *Open*, *Eight*, *Now*, *Two*, *Home*, *Own*, *Sink*, `rest` (the half of `l'` rests) | PROVED, the state at `t` |
| `BareCloseOutEightOffRest.eight` | *Rest*, *Open*, *Eight*, *Now*, *Two*, *Home*, *Own*, *Sink* | PROVED, the state at `t`: an old target in the half of `l'`, or `BareCloseOutEightOffAll` |
| `bareCloseOutEightOff_aim` | *Past*, *Open*, *Eight*, *Low*, *Late*, `hf`, `hg`, `nr` (as above), `top` (`f` has the last colour), `lf`, `lg` (both at most `ε` under their rows) | PROVED, the state at `t`, any colours |
| **`BareCloseOutEightOffRest.near`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, *Late*, *Two*, *Own*, *Free*, `own`, `rest` (`f` rests in the half of `l'`), `hg`, `hk` (`g`, `k` in this half), `hc` (`f`, `g` of one colour), `yg` (`g` on its row), `ag` (its target more than `1/4` under it) | PROVED, the state at `t` |
| **`BareCloseOutEightOffRest.early`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, *Late*, *Home*, *Own*, *Free*, `hf` (`f` in the half of `l'`), `r1` (the first colour) | PROVED, the state at `t`, any colours |
| **`BareCloseOutEightOffRest.late`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, *Late*, *Two*, *Home*, *Own*, *Free*, `hf`, `hj` (`f`, `j` in the half of `l'`), `r2` (`f` has the second colour), `rest` (`f` rests), `jf : j ≠ f` | PROVED, the state at `t` |
| **`BareCloseOutEightOffRest.free_eight`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, *Late*, *Two*, *Home*, *Own* | PROVED, the state at `t` |
| **`BareCloseOutEightOffRest.fourteen`** | the same, with `n14 : 14 ≤ n` for *Eight* | PROVED, the state at `t` |
| `BareCloseOutEightOffClose.old` | `h : BareCloseOutEightOffClose` | PROVED: `BareCloseOutEightClose` |
| **`over_or_bareCloseOutEightOffClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, *Epochs* from `T₁` to `T` | PROVED: over in time or `BareCloseOutEightOffClose`; `bareCloseOutEpochs`; `BareCloseOutEightOffClose` is OPEN |
| `BareCloseOutEightOffTrue`, `BareCloseOutEightOffFirst`, `BareCloseOutEightOffRest`, `BareCloseOutEightOffAll`, `BareCloseOutEightOffClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`n = 8` is not closed**, neither case (a) nor in full, and no other `n` is.  Left are, in the residual:
  * **the robot that looks takes a foreign colour**: only `bareCloseOutEightOff_bound`, `BareCloseOutEightOffRest.first` and what 8121 says are known; `.pair`, `.all`, `.eight`, `.near`, `.early`, `.late`, `.free_eight` and `.fourteen` all ask for *Own*;
  * **old targets in the half of `l'`**: a free follower there that has not come to its target, or a free one of the second colour that rests beside followers with targets more than `1/4` under their rows;
  * **pairs of the second colour**, with `BareCloseOutLeftHeld`, or with `l'` above `X - 7/4`; if the whole half of `l'` rests, this is `BareCloseOutEightOffAll`.
* **Whether an admitted run reaches the residual** (item 3), or `BareCloseOutEightStuck`, or `BareCloseOutEightOffFirst`; or that none does.
* **Item (4), `n ≥ 14`**: case (c) if the robot that looks takes a foreign colour, and case (d) in full.
* **`n ≥ 16`, `l` or its target at most `3/4` above the twins**, and the closest follower to `b` with the second colour in the half of `l'` and no twin: as in 8104, but for the states that are taken out.
* **`f` of a later colour in result 3**: `f` could then take an earlier colour, if the others are far down.
* **The statement from a start** is not composed here.
* **Three or more colours**: results 1, 6, 7, the last two points of 5 and the statement on `BareClose` in 4 are for two colours.
* **Starts** that are not `RestRooted`, or with a leader outside.
* **The number of epochs** is not sharp.
* **`n = 4` and `n = 6`, odd teams, what comes after `Over`, and the headline row.**

## Source

[Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, Theorem 2 and its program, pp. 186-189: the bases p. 187; the rows, the signals and the last signals p. 188.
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

namespace SevenLastBareCloseOutEightOff

open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half)
open SevenLastFalls (Views)
open SevenOver (HomeX)
open SevenMixed (Duo sig_off)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeWide (Nearest)
open SevenLastHomeJoin (OnRow)
open SevenLastHomeInRest (Past)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareApart BareClose)
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenLastManyLeader (closest_one)
open SevenSeenInside (seenBy)
open SevenLastBareCloseOut
open SevenLastBareCloseOutLeft
open SevenLastBareCloseOutSixteenLeft
open SevenLastBareCloseOutEight

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ N J : ℕ} {H X h ε : ℝ}

/-! ## 1. How far off its row a follower can be -/

/-- **The robot that looks at `t` takes its own colour**: `Reads`, with the true colour of the follower or of the leader that looks. -/
def BareCloseOutEightOffTrue (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (X : ℝ) : Prop :=
  (∃ i, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i (w.1.col i) X) ∨
    ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col p)) X

theorem BareCloseOutEightOffTrue.reads (h : BareCloseOutEightOffTrue r α c t X) : Reads r α c t X :=
  h.imp (fun ⟨i, h1, h2⟩ => ⟨i, _, h1, h2⟩) fun ⟨β, p, h1, h2, h3⟩ => ⟨β, p, _, h1, h2, mem_palette _ _, h3⟩

/-- **How far off its row a follower can be**, two colours: at most `1/4`; or it is the robot that looks at `t`, it takes the other colour, and it is between `3/4` and `5/4` off. -/
theorem bareCloseOutEightOff_bound (card : (palette w.1.col).card = 2) (R : Reads r α c t X) (hj : Inner w.1.n (plc r α c t j).1) :
    |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 ∨ (r.Looks t j ∧ (∃ a, a ≠ w.1.col j ∧ Views w.1.col (plc r α c t) j a X) ∧ 3 / 4 ≤ |gap w.1.col (plc r α c t) X j| ∧ |gap w.1.col (plc r α c t) X j| ≤ 5 / 4) := by
  rcases R with ⟨i, a, hi, V⟩ | ⟨β, p, a, hp, -, -, hF⟩
  · by_cases ji : j = i
    · subst ji
      by_cases ha : a = w.1.col j
      · subst ha; exact .inl V.own.1
      · refine .inr ⟨hi.2.1, ⟨a, ha, V⟩, ?_⟩
        have h1 := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col j) ha
        have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
        have a2 : (rk (palette w.1.col) a : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) a).trans card.le
        have c1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
        have c2 : (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) (w.1.col j)).trans card.le
        obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
        unfold row at o1 o2
        unfold gap rowOf row
        rcases le_abs.1 h1 with h1 | h1
        · exact ⟨le_abs.2 (.inr (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
        · exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact .inl (V.others j ji hj.foll).1
  · left
    have h1 := SevenSeenInside.final_near hF hj fun h' => hj β hp.1 (h' ▸ hp.2)
    rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - X = gap w.1.col (plc r α c t) X j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1

/-- **If the robot that looks takes its own colour, every follower is within `1/4` of its row, and off it only as the closest one of the colour of a leader**: under the row in the half of this leader, above it in the other half.  Any number of colours. -/
theorem BareCloseOutEightOffTrue.off (S : BareCloseOutEightOffTrue r α c t X) (hj : Inner w.1.n (plc r α c t j).1) :
    |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 ∧ (gap w.1.col (plc r α c t) X j ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ Nearest (plc r α c t) w.1.col β p j ∧ Towards (plc r α c t) β j (gap w.1.col (plc r α c t) X j)) := by
  rcases S with ⟨i, -, V⟩ | ⟨β, p, hp, -, hF⟩
  · by_cases ji : j = i
    · subst ji
      refine ⟨V.own.1, fun h0 => ?_⟩
      obtain ⟨β, p, hp, hc, hto, cl⟩ := V.own.2 h0
      refine ⟨β, p, hp, ⟨hc.symm, fun k hk kc => ?_⟩, hto⟩
      by_cases kj : k = j
      · rw [kj]
      · exact cl k kj hk.foll (kc.trans hc)
    · obtain ⟨h1, h2⟩ := V.others j ji hj.foll
      refine ⟨h1, fun h0 => ?_⟩
      obtain ⟨β, p, hp, hc, hto, cl, me⟩ := h2 h0
      refine ⟨β, p, hp, ⟨hc.symm, fun k hk kc => ?_⟩, hto⟩
      by_cases ki : k = i
      · subst ki; exact me (kc.trans hc)
      · exact cl k ki hk.foll (kc.trans hc)
  · have jp : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ p := fun hk h' => hk β hp.1 (h' ▸ hp.2)
    have eq : SevenSeenInside.lev w.1.col (plc r α c t) j - X = gap w.1.col (plc r α c t) X j := by unfold SevenSeenInside.lev gap rowOf row; ring
    refine ⟨eq ▸ SevenSeenInside.final_near hF hj (jp hj), fun h0 => ?_⟩
    obtain ⟨γ, q, hq, hc, cl, hto⟩ := SevenSeenInside.final_off hF hj (jp hj) fun h => h0 (by rw [← eq, h, sub_self])
    have hc : w.1.col q = w.1.col j := by
      by_cases qp : q = p
      · rw [ite_eq_left qp] at hc; rw [qp]; exact hc
      · rwa [ite_eq_right qp] at hc
    refine ⟨γ, q, hq, ⟨hc.symm, fun k hk kc => cl k (jp hk) hk (kc.trans hc)⟩, ?_⟩
    rcases hto with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by linarith, h2⟩
    · exact .inr ⟨by linarith, h2⟩

/-- Then a free follower is exactly on its row. -/
theorem BareCloseOutEightOffTrue.on (S : BareCloseOutEightOffTrue r α c t X) (D : Duo r α c e b b' l l') (F : Free (plc r α c t) w.1.col b b' l l' f) : gap w.1.col (plc r α c t) X f = 0 := by
  by_contra h0
  obtain ⟨β, p, hp, hn, -⟩ := (S.off F.1).2 h0
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [F.2.1 hn, F.2.2 hn]

/-- **Case (a) if the robot that looks takes its own colour**: of two followers `f`, `g` of one colour in the half of `l'`, `g` nearer to its base, `f` is off its row only as the closest one to `b` with the colour of `l`, and then at most `1/4` above it;
and `g` only as the closest one to `b'` with the colour of `l'`, and then at most `1/4` under it.  Any number of colours. -/
theorem BareCloseOutEightOffTrue.pair (S : BareCloseOutEightOffTrue r α c t X) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b')
    (hc : w.1.col f = w.1.col g) (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|) :
    (gap w.1.col (plc r α c t) X f ≠ 0 → Nearest (plc r α c t) w.1.col b l f ∧ 0 < gap w.1.col (plc r α c t) X f ∧ gap w.1.col (plc r α c t) X f ≤ 1 / 4) ∧
      (gap w.1.col (plc r α c t) X g ≠ 0 → Nearest (plc r α c t) w.1.col b' l' g ∧ -(1 / 4) ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g < 0) := by
  obtain ⟨hf, of⟩ := mem_half.1 hf
  obtain ⟨hg, og⟩ := mem_half.1 hg
  have fi := inner_of tm hf
  have gi := inner_of tm hg
  obtain ⟨f1, f2⟩ := S.off fi
  obtain ⟨g1, g2⟩ := S.off gi
  constructor
  · intro h0
    obtain ⟨β, p, hp, hn, hto⟩ := f2 h0
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hn, ?_, (abs_le.1 f1).2⟩
      rcases hto with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf) h of) D.ne
      · exact h
    · exact absurd (hn.2 g gi (hc.symm.trans hn.1)) (not_le.2 nr)
  · intro h0
    obtain ⟨β, p, hp, hn, hto⟩ := g2 h0
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hn.2 f fi (hc.trans hn.1)) (not_le.2 (bareCloseOutEight_flip D.even (D.lead t).1 (D.lead' t).1 D.ne (tm.onCol hf) (tm.onCol hg) nr))
    · refine ⟨hn, (abs_le.1 g1).1, ?_⟩
      rcases hto with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd og h

/-! ## 2. A free follower of the first colour, and one of its colour under it -/

/-- **A free follower `f` of the first colour that rests at `h`, and a follower `k` of its colour under it**, a condition on one state.  `f` is in the half of `l'`; place and target of `k` are under `h`; and both are more than `1/4` under it, or `k` is in the
half of `l'` too and `l'` has left its base column or is not at the height `h`.  Nothing is asked of the row of `k`, nor of the other followers. -/
structure BareCloseOutEightOffFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f k : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  free : Free (plc r α c t) w.1.col b b' l l' f
  own : Own b' (plc r α c t f).1
  first : rk (palette w.1.col) (w.1.col f) = 1
  rest : (plc r α c t f).2 = h ∧ (tgt r α c t f).2 = h
  mem : Inner w.1.n (plc r α c t k).1
  hue : w.1.col k = w.1.col f
  low : (plc r α c t k).2 < h
  aim : (tgt r α c t k).2 < h
  side : ((plc r α c t k).2 < h - 1 / 4 ∧ (tgt r α c t k).2 < h - 1 / 4) ∨ (Own b' (plc r α c t k).1 ∧ (0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≠ h))

theorem BareCloseOutEightOffFirst.no_home (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  exact S.low.ne ((hH.1 k S.mem).trans ((hH.1 f S.free.1).symm.trans S.rest.1))

theorem BareCloseOutEightOffFirst.ne (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) : f ≠ k := fun h1 => by
  have h2 := S.low
  rw [← h1, S.rest.1] at h2; exact lt_irrefl _ h2

/-- A colour that is not the first one has rank `2` or more. -/
theorem BareCloseOutEightOffFirst.rank (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) {a : Fin w.1.m} (ha : a ∈ palette w.1.col) (ne : a ≠ w.1.col f) : (2 : ℝ) ≤ rk (palette w.1.col) a := by
  have h1 := SevenLastBareAstray.bare_rank_gap ha (mem_palette w.1.col f) ne
  have h2 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
  rw [S.first] at h1
  push_cast at h1
  rcases le_abs.1 h1 with h1 | h1 <;> linarith

/-- **A robot that takes the colour of `f` for its own sees `f` exactly on its row.** -/
theorem BareCloseOutEightOffFirst.exact (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c t) j (w.1.col f) X) (jf : f ≠ j) :
    row X (rk (palette w.1.col) (w.1.col f)) = h := by
  have h1 : gap w.1.col (plc r α c t) X f = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -, cl, me⟩ := (V.others f jf S.free.1.foll).2 h0
    obtain ⟨q, q1, q2, q3⟩ := bareCloseOutEight_closer D S.free hp hc.symm
    by_cases hq : q = j
    · subst hq; exact absurd (me rfl) (not_le.2 q3)
    · exact absurd (cl q hq q1.foll (q2.trans hc)) (not_le.2 q3)
  exact (sub_eq_zero.1 h1).symm.trans S.rest.1

/-- **A robot that takes another colour aims more than `1/4` under `h`**, if it is there itself, and at any rate under `h`: it sees `f` within `1/4` of the first row. -/
theorem BareCloseOutEightOffFirst.sinks (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) k a X) (ne : a ≠ w.1.col f) {u : ℝ} (hu : u ≤ 1 / 4) :
    row X (rk (palette w.1.col) a) + u < h - 1 / 4 := by
  have h1 := S.rank V.mem ne
  have h2 := (abs_le.1 (V.others f S.ne S.free.1.foll).1).1
  unfold gap rowOf row at h2
  rw [S.rest.1, S.first] at h2
  push_cast at h2
  unfold row
  linarith

/-- **`f` keeps its height when it looks**: with another colour it would see `k` more than `1/4` above the row of its colour. -/
theorem BareCloseOutEightOffFirst.keeps (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = h := by
  have D := O.duo
  rcases bareCloseOut_look O ht o S.free.1 hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, hs'⟩ | ⟨h1, -⟩
  · rw [h1]; exact S.rest.1
  swap
  · exact absurd S.own h1
  have ha : a = w.1.col f := by
    by_contra ne
    have h1 := S.rank V.mem ne
    have h2 := (abs_le.1 V.own.1).2
    have h3 := (abs_le.1 (V.others k S.ne.symm S.mem.foll).1).1
    have h4 := S.low
    unfold gap rowOf row at h3
    unfold row at h2
    rw [S.hue, S.first] at h3
    rw [S.rest.1] at h2
    push_cast at h3
    linarith
  subst ha
  have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col f ∧ ∀ k, k ≠ f → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
    rintro ⟨β, p, hp, hc, cl⟩
    obtain ⟨q, q1, q2, q3⟩ := bareCloseOutEight_closer D S.free hp hc.symm
    exact absurd (cl q (fun h => by rw [h] at q3; exact lt_irrefl _ q3) q1.foll (q2.trans hc)) (not_le.2 q3)
  have h1 : (plc r α c t f).2 - row X (rk (palette w.1.col) (w.1.col f)) = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -, cl⟩ := V.own.2 h0
    exact no ⟨β, p, hp, hc, cl⟩
  have h2 : s = 0 := by
    by_contra h0
    exact no (hs' h0)
  rw [hz, h2, add_zero, show row X (rk (palette w.1.col) (w.1.col f)) - (plc r α c t f).2 = 0 by linarith, mul_zero, add_zero]
  exact S.rest.1

/-- **If `k` is more than `1/4` under `h`, its new target is too**, in either half. -/
theorem BareCloseOutEightOffFirst.far_look (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t k)
    (far : (plc r α c t k).2 < h - 1 / 4) : (tgt r α c (t + 1) k).2 < h - 1 / 4 := by
  rcases bareCloseOut_look O ht o S.mem hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨-, h1⟩
  · rw [h1]; exact far
  · have ne : a ≠ w.1.col f := fun ha => by
      subst ha
      have h1 := (abs_le.1 V.own.1).1
      rw [S.exact O.duo V S.ne] at h1
      linarith
    rw [hz]
    exact bareCloseOut_mix b0 b1 far (S.sinks V ne (abs_le.1 hs).2)
  · exact h1.trans_lt far

/-- **If `k` is in the half of `l'` and looks, its new target is under `h`**: if it takes its own colour, it is the closest one for `l'`, which waits for it, and it aims at `h - 1/4`; no leader has a colour before the first. -/
theorem BareCloseOutEightOffFirst.near_look (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t k)
    (own : Own b' (plc r α c t k).1) (lead : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≠ h) : (tgt r α c (t + 1) k).2 < h := by
  have D := O.duo
  have low := S.low
  have hk := S.mem
  obtain ⟨-, -, hT⟩ := D.look hl
  have stay : tgt r α c (t + 1) k = plc r α c t k → (tgt r α c (t + 1) k).2 < h := fun h => by rw [h]; exact low
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hk hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hk hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  have hy := lead.resolve_left (not_lt.2 z')
  rcases SevenSeenService.foll_look tm (O.no_wait ht) S.no_home hk.foll hT with h | home | ⟨β, p, hp, hown, Ξ, q, k1, k2, hs, -⟩
  · exact stay h
  swap
  · exfalso
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hk.foll) hown own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    exact sig_off hp.1 (tm.onCol hk.foll) hown hk.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')
  rcases bareCloseOutLeft_look tm D.even hk.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact stay h
  by_cases ha : a = w.1.col f
  · subst ha
    have er := S.exact D V S.ne
    have neg : (plc r α c t k).2 - row X (rk (palette w.1.col) (w.1.col f)) < 0 := by rw [er]; linarith
    obtain ⟨γ, p, hp, hpc, hto, cl⟩ := V.own.2 neg.ne
    rcases hto with ⟨-, how⟩ | ⟨h1, -⟩
    swap
    · exact absurd h1 neg.not_gt
    obtain rfl : γ = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hk.foll) how own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    rw [hz]
    rw [er] at hs ⊢
    rcases hs with rfl | ⟨-, no | ⟨γ', q, hq, hlt, -⟩⟩
    · exact bareCloseOut_mix b0 b1 low (by linarith)
    · exact absurd ⟨γ, p, hp, how, hpc, hy, cl⟩ no
    · have h1 := rk_lt (mem_palette w.1.col f) hlt
      have h2 := rk_pos (mem_palette w.1.col q)
      have h3 := S.first
      omega
  · have hs : s ≤ 1 / 4 := by
      rcases hs with rfl | ⟨hs, -⟩
      · norm_num
      · exact (abs_le.1 hs).2
    rw [hz]
    exact bareCloseOut_mix b0 b1 low (by linarith [S.sinks V ha hs])

/-- **One event while `l'` is on its way out**, any number of colours. -/
theorem BareCloseOutEightOffFirst.next (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1)
    (o' : 0 < offs b' (tgt r α c t l').1) : BareCloseOutEightOffFirst r α c b b' l l' f k h (t + 1) := by
  have D := O.duo
  have fr : Free (plc r α c (t + 1)) w.1.col b b' l l' f :=
    ⟨D.inner (t + 1) S.free.1, fun h => S.free.2.1 ((SevenLastHomeWide.same D t (t + 1)).nearest S.free.1 h), fun h => S.free.2.2 ((SevenLastHomeWide.same D t (t + 1)).nearest S.free.1 h)⟩
  have rest : (plc r α c (t + 1) f).2 = h ∧ (tgt r α c (t + 1) f).2 = h := by
    rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      exact ⟨by show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [S.rest.1, S.rest.2]; ring, S.rest.2⟩
    · rw [e1]; exact ⟨S.rest.1, S.keeps O ht o hl⟩
  have own : Own b' (plc r α c (t + 1) f).1 := by rw [D.column (t + 1) S.free.1]; exact S.own
  rcases S.side with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := bareCloseOutEight_step D (· < h - 1 / 4) (fun a b => bareCloseOut_mix a b) h1 h2 fun hl => S.far_look O ht o hl h1
    exact ⟨fr, own, S.first, rest, D.inner (t + 1) S.mem, S.hue, by linarith [h3.1], by linarith [h3.2], .inl h3⟩
  · have h3 := bareCloseOutEight_step D (· < h) (fun a b => bareCloseOut_mix a b) S.low S.aim fun hl => S.near_look O ht o hl h1 h2
    refine ⟨fr, own, S.first, rest, D.inner (t + 1) S.mem, S.hue, h3.1, h3.2, .inr ⟨by rw [D.column (t + 1) S.mem]; exact h1, ?_⟩⟩
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rcases b0.eq_or_lt with rfl | b0
      · have : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1]; unfold partWay; simp
        rw [this]; exact h2
      · left
        rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        nlinarith [mul_pos b0 o', mul_nonneg (sub_nonneg.2 b1) o]
    · rw [e1]; exact h2

/-- **It lasts as long as the run is open**, any number of colours. -/
theorem BareCloseOutEightOffFirst.lasts (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t) (O : Opn r α c e b b' l l' T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutEightOffFirst r α c b b' l l' f k h σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨S, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    have ht : σ ≤ T := by omega
    obtain ⟨S, h3, h4⟩ := ih ht
    exact ⟨S.next O ht h3 h4, bareCloseOut_lead O h3 h4 fun _ => S.no_home⟩

/-- **The target of `l'` outside, both leaders home, and `BareCloseOutEightOffFirst`: over in time**, any number of colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutEightOffFirst (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (S : BareCloseOutEightOffFirst r α c b b' l l' f k h t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (S.lasts O (by rw [home', offs_base D.b0']) out' σ s1 s2).1.no_home ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 3. The residual -/

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutEightRest`, and no two followers are `BareCloseOutEightOffFirst`. -/
def BareCloseOutEightOffRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutEightRest r α c b b' l l' X t ∧ ¬ ∃ f k h, BareCloseOutEightOffFirst r α c b b' l l' f k h t

/-- It is contained in `BareCloseOutEightRest`. -/
theorem BareCloseOutEightOffRest.old (h : BareCloseOutEightOffRest r α c b b' l l' X t) : BareCloseOutEightRest r α c b b' l l' X t := h.1

/-- **`BareCloseOutEightRest` leads in time to the end of the start, or it is `BareCloseOutEightOffRest`**, any number of colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOutEightOffRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (L : BareCloseOutEightRest r α c b b' l l' X t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightOffRest r α c b b' l l' X t := by
  by_cases S : ∃ f k h, BareCloseOutEightOffFirst r α c b b' l l' f k h t
  · obtain ⟨f, k, h, S⟩ := S
    exact .inl (over_of_bareCloseOutEightOffFirst D n8 hF hH hN hJ home home' L.left.1.1.old.old.out S hE)
  · exact .inr ⟨L, S⟩

/-- **Beside a free follower `f` of the first colour in the half of `l'` that rests**, in the residual: no follower of this half is under it with its colour, and none is `3/4` or more under it with another one.  Any number of colours. -/
theorem BareCloseOutEightOffRest.first (L : BareCloseOutEightOffRest r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (F : Free (plc r α c t) w.1.col b b' l l' f) (own : Own b' (plc r α c t f).1) (r1 : rk (palette w.1.col) (w.1.col f) = 1) (rest : (tgt r α c t f).2 = (plc r α c t f).2)
    (hk : Inner w.1.n (plc r α c t k).1) (ow : Own b' (plc r α c t k).1) :
    (w.1.col k = w.1.col f → (plc r α c t f).2 ≤ (plc r α c t k).2) ∧ (w.1.col k ≠ w.1.col f → (plc r α c t f).2 - 3 / 4 < (plc r α c t k).2) := by
  have apart : ∀ {j}, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ w.1.col f → (plc r α c t f).2 - 3 / 4 < (plc r α c t j).2 := fun {j} hj ne => by
    by_contra h1
    have h1 := not_lt.1 h1
    exact L.old.left.1.2 ⟨f, j, F, own, rest, hj, ne, .inl ⟨h1, (sink j hj).trans h1⟩⟩
  refine ⟨fun hc => ?_, apart hk⟩
  by_contra h1
  have h1 := not_le.1 h1
  by_cases hy : (plc r α c t l').2 = (plc r α c t f).2
  · obtain ⟨g₀, i0, d0⟩ := L.old.left.1.1.old.old.deep
    rw [hy] at d0
    by_cases hg : w.1.col g₀ = w.1.col f
    · have h2 : (plc r α c t g₀).2 < (plc r α c t f).2 - 1 / 4 := by linarith
      have h3 := (sink g₀ i0).trans_lt h2
      exact L.2 ⟨f, g₀, _, F, own, r1, ⟨rfl, rest⟩, i0, hg, by linarith, by linarith, .inl ⟨h2, h3⟩⟩
    · linarith [apart i0 hg]
  · exact L.2 ⟨f, k, _, F, own, r1, ⟨rfl, rest⟩, hk, hc, h1, (sink k hk).trans_lt h1, .inr ⟨ow, .inr hy⟩⟩

/-! ## 4. The half of `l'` in the residual -/

/-- At most one follower is the closest one of the colour of a given leader. -/
theorem bareCloseOutEightOff_one (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {β : ℝ} {p : Fin w.1.n} (hb : Base w.1.n β) (A : Finset (Fin w.1.n)) (hA : ∀ j ∈ A, Inner w.1.n (plc r α c t j).1) :
    (A.filter fun j => Nearest (plc r α c t) w.1.col β p j).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
  exact closest_one tm D.even hb (hA i h1).foll (hA j h3).foll (h2.2 j (hA j h3) h4.1) (h4.2 i (hA i h1) h2.1)

/-- **All but at most two followers of a set are free**: the others are the closest ones of the colours of the leaders. -/
theorem bareCloseOutEightOff_free (A : Finset (Fin w.1.n)) (hA : ∀ j ∈ A, Inner w.1.n (plc r α c t j).1) (b b' : ℝ) (l l' : Fin w.1.n) :
    A.card ≤ (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j).card + (A.filter fun j => Nearest (plc r α c t) w.1.col b l j).card + (A.filter fun j => Nearest (plc r α c t) w.1.col b' l' j).card := by
  have cov : A ⊆ (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j) ∪ (A.filter fun j => Nearest (plc r α c t) w.1.col b l j) ∪ A.filter fun j => Nearest (plc r α c t) w.1.col b' l' j := fun j hj => by
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : Nearest (plc r α c t) w.1.col b l j
    · exact .inl (.inr ⟨hj, h1⟩)
    by_cases h2 : Nearest (plc r α c t) w.1.col b' l' j
    · exact .inr ⟨hj, h2⟩
    · exact .inl (.inl ⟨hj, hA j hj, h1, h2⟩)
  have h1 := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j) (A.filter fun j => Nearest (plc r α c t) w.1.col b l j)
  omega

/-- **What is left if the half of `l'` rests**, a condition on one state: `l'` and its half have the second colour; and `BareCloseOutLeftHeld` holds for some follower of this half at `X - 5/2`; or `n = 8`, `l` has the second colour too, the half of `l`
has only the first one, and `l'` is above `X - 7/4`. -/
def BareCloseOutEightOffAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∀ j ∈ halfOf (plc r α c t) b', rk (palette w.1.col) (w.1.col j) = 2) ∧ rk (palette w.1.col) (w.1.col l') = 2 ∧
    ((∃ f ∈ halfOf (plc r α c t) b', BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t) ∨
      (w.1.n = 8 ∧ rk (palette w.1.col) (w.1.col l) = 2 ∧ (∀ j ∈ halfOf (plc r α c t) b, rk (palette w.1.col) (w.1.col j) = 1) ∧ X - 7 / 4 < (plc r α c t l').2))

/-- **The half of `l'` at rest**, two colours, even `n ≥ 8`, and the robot that looks takes its own colour: in the residual `BareCloseOutEightOffAll`. -/
theorem BareCloseOutEightOffRest.all (L : BareCloseOutEightOffRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (rest : ∀ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 = (plc r α c t j).2) : BareCloseOutEightOffAll r α c b b' l l' X t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  obtain ⟨A, hA⟩ : ∃ A, A = halfOf (plc r α c t) b' := ⟨_, rfl⟩
  have inn : ∀ j ∈ A, Inner w.1.n (plc r α c t j).1 := fun j hj => inner_of tm (mem_half.1 (hA ▸ hj)).1
  have ow : ∀ j ∈ A, Own b' (plc r α c t j).1 := fun j hj => (mem_half.1 (hA ▸ hj)).2
  have rs : ∀ j ∈ A, (tgt r α c t j).2 = (plc r α c t j).2 := fun j hj => rest j (hA ▸ hj)
  have three : 3 ≤ A.card := by rw [hA]; exact bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  have hue : ∀ {j k}, rk (palette w.1.col) (w.1.col j) = rk (palette w.1.col) (w.1.col k) → w.1.col j = w.1.col k := fun {j k} h =>
    SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [h]; simp)
  have at1 : ∀ {j}, Inner w.1.n (plc r α c t j).1 → rk (palette w.1.col) (w.1.col j) = 1 → X - 7 / 4 ≤ (plc r α c t j).2 := fun {j} hj h1 => by
    have := (abs_le.1 (S.off hj).1).1
    unfold gap rowOf row at this
    rw [h1] at this; push_cast at this; linarith
  have at2 : ∀ {j}, Inner w.1.n (plc r α c t j).1 → rk (palette w.1.col) (w.1.col j) = 2 → |(plc r α c t j).2 - (X - 5 / 2)| ≤ 1 / 4 := fun {j} hj h1 => by
    have := (S.off hj).1
    unfold gap rowOf row at this
    rw [h1] at this; push_cast at this
    rwa [show X - 5 / 2 = X - (2 + 1 / 2) by ring]
  have b1 := bareCloseOutEightOff_one (p := l) D tm (D.lead t).1 A inn
  have b2 := bareCloseOutEightOff_one (p := l') D tm (D.lead' t).1 A inn
  have cnt := bareCloseOutEightOff_free A inn b b' l l'
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j).card)
  obtain ⟨zA, F⟩ := Finset.mem_filter.1 hz
  have ez : (plc r α c t z).2 = row X (rk (palette w.1.col) (w.1.col z)) := sub_eq_zero.1 (S.on D F)
  obtain ⟨g, gA, gz⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) z
  -- a resting follower of the colour of `z` in this half makes a pair with it
  have pair : w.1.col g = w.1.col z → BareCloseOutEightPair r α c b b' l l' z g (row X (rk (palette w.1.col) (w.1.col z))) t := fun hc => by
    have h1 := (S.off (inn g gA)).1
    unfold gap rowOf at h1
    rw [hc] at h1
    exact ⟨gz.symm, F, inn g gA, ow z zA, ow g gA, hc.symm, ⟨ez, (rs z zA).trans ez⟩, h1, by rw [rs g gA]; exact h1⟩
  rcases rank z with rz | rz
  · exfalso
    have hc : w.1.col g = w.1.col z := by
      by_contra ne
      have h1 := (L.first sink F (ow z zA) rz (rs z zA) (inn g gA) (ow g gA)).2 ne
      have h2 := (abs_le.1 (at2 (inn g gA) ((rank g).resolve_left fun h => ne (hue (h.trans rz.symm))))).2
      rw [ez, rz] at h1
      unfold row at h1; push_cast at h1; linarith
    have := L.old.second O n8 ht home home' S.reads sink (pair hc) rfl
    omega
  have eh : row X (rk (palette w.1.col) (w.1.col z)) = X - 5 / 2 := by rw [rz]; unfold row; push_cast; ring
  have two : ∀ j ∈ A, rk (palette w.1.col) (w.1.col j) = 2 := fun j hj => (rank j).resolve_left fun h1 => by
    have h2 := at1 (inn j hj) h1
    rw [eh] at ez
    refine L.old.left.1.2 ⟨z, j, F, ow z zA, rs z zA, inn j hj, fun h => by rw [h, rz] at h1; omega, .inr ⟨ow j hj, by rw [ez]; linarith, by rw [ez, rs j hj]; linarith⟩⟩
  have W := pair (hue ((two g gA).trans rz.symm))
  have B := L.old.held O n8 ht home home' S.reads sink W rfl
  rw [eh] at B
  rcases le_or_gt (plc r α c t l').2 (X - 5 / 2 + 3 / 4) with up | up
  · refine ⟨fun j hj => two j (hA ▸ hj), by rw [(B up).second]; exact rz, .inl ⟨z, hA ▸ zA, B up⟩⟩
  -- `l'` is high: at most one free follower in the half
  have few : (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
    by_contra ij
    refine L.old.left.1.1.old.old.few ⟨i, j, ij, ?_⟩
    have key : ∀ q ∈ A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j, OnRow r α c b b' l l' X t q ∧ rowOf w.1.col X q + 3 / 4 < (plc r α c t l').2 := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      refine ⟨⟨h2, S.on D h2⟩, ?_⟩
      unfold rowOf row; rw [two q h1]; push_cast; linarith
    rintro q (rfl | rfl)
    · exact ⟨(key _ hi).1, .inr (key _ hi).2⟩
    · exact ⟨(key _ hj).1, .inr (key _ hj).2⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter fun j => Nearest (plc r α c t) w.1.col b l j).card)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter fun j => Nearest (plc r α c t) w.1.col b' l' j).card)
  obtain ⟨xA, xn⟩ := Finset.mem_filter.1 hx
  obtain ⟨yA, yn⟩ := Finset.mem_filter.1 hy
  refine ⟨fun j hj => two j (hA ▸ hj), by rw [← yn.1]; exact two y yA, .inr ⟨?_, by rw [← xn.1]; exact two x xA, fun j hj => ?_, by linarith⟩⟩
  · by_contra n0
    have ev := D.even
    have n10 : 10 ≤ w.1.n := by
      obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 ev
      omega
    have : 4 ≤ A.card := by rw [hA]; exact bareCloseOut_half tm D.even (by omega) (D.lead' t).1
    omega
  · obtain ⟨h1, h2⟩ := mem_half.1 hj
    refine (rank j).resolve_right fun h3 => ?_
    have h4 := xn.2 j (inner_of tm h1) ((hue (h3.trans (two x xA).symm)).trans xn.1)
    have h5 : ¬ Own b (plc r α c t x).1 := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (inn x xA).foll) h (ow x xA))
    exact absurd h4 (not_le.2 (bareCloseJoin_near D.even (D.lead t).1 (tm.onCol h1) h2 h5))

/-- **Every even `n ≥ 8`, two colours, the robot that looks takes its own colour**: in the residual some follower of the half of `l'` has an old target under its place, or `BareCloseOutEightOffAll`. -/
theorem BareCloseOutEightOffRest.eight (L : BareCloseOutEightOffRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    (∃ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 < (plc r α c t j).2) ∨ BareCloseOutEightOffAll r α c b b' l l' X t := by
  by_cases h : ∃ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 < (plc r α c t j).2
  · exact .inl h
  push Not at h
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  exact .inr (L.all O n8 ht card home home' S sink fun j hj => le_antisymm (sink j (inner_of tm (mem_half.1 hj).1)) (h j hj))

/-! ## 5. Old targets far under a row -/

/-- **A follower of the last colour behind another one of its half has no target far under its row**: if both places are at most `ε` under their rows, so is the target.  `SevenLastBareCloseJoin.bareCloseJoin_aim` is the case `ε = 0`. -/
theorem bareCloseOutEightOff_aim (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|)
    (top : (palette w.1.col).card ≤ rk (palette w.1.col) (w.1.col f)) (lf : rowOf w.1.col X f - ε ≤ (plc r α c t f).2) (lg : rowOf w.1.col X g - ε ≤ (plc r α c t g).2) : rowOf w.1.col X f - ε ≤ (tgt r α c t f).2 := by
  have h1 : ∀ j, rowOf w.1.col (X - ε) j = rowOf w.1.col X j - ε := fun j => by unfold rowOf row; ring
  rw [← h1] at lf lg ⊢
  exact SevenLastBareCloseJoin.bareCloseJoin_aim P O n8 hH hN hE hf hg nr top lf lg

/-- **Case (c), the robot that looks takes its own colour**, two colours, in the residual at the first last step: if `f` is free and rests in the half of `l'`, and `g` of its colour in this half is exactly on its row with its target more than `1/4` under it,
then `g` is the closest follower of all to the base of `l'`. -/
theorem BareCloseOutEightOffRest.near (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2) (S : BareCloseOutEightOffTrue r α c t X)
    (F : Free (plc r α c t) w.1.col b b' l l' f) (own : Own b' (plc r α c t f).1) (rest : (tgt r α c t f).2 = (plc r α c t f).2) (hg : g ∈ halfOf (plc r α c t) b') (hc : w.1.col f = w.1.col g)
    (yg : gap w.1.col (plc r α c t) X g = 0) (ag : gap w.1.col (tgt r α c t) X g < -(1 / 4)) (hk : k ∈ halfOf (plc r α c t) b') : |(plc r α c t g).1 - b'| ≤ |(plc r α c t k).1 - b'| := by
  by_contra nr
  have nr := not_le.1 nr
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have sink := (P.loose t P.le le_rfl).sink
  have ki := inner_of tm (mem_half.1 hk).1
  have ok := (abs_le.1 (S.off ki).1)
  have eg : (plc r α c t g).2 = rowOf w.1.col X g := sub_eq_zero.1 yg
  have ef : (plc r α c t f).2 = rowOf w.1.col X f := sub_eq_zero.1 (S.on D F)
  have lo := L.old.left.1.1.old.old.low
  have ag : (tgt r α c t g).2 < rowOf w.1.col X g - 1 / 4 := by unfold gap at ag; linarith
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  rcases rank g with rg | rg
  · have rf : rk (palette w.1.col) (w.1.col f) = 1 := by rw [hc]; exact rg
    obtain ⟨h1, h2⟩ := L.first sink F own rf rest ki (mem_half.1 hk).2
    have h3 : (plc r α c t f).2 ≤ (plc r α c t k).2 := by
      by_cases kc : w.1.col k = w.1.col f
      · exact h1 kc
      · exfalso
        have rk2 : rk (palette w.1.col) (w.1.col k) = 2 := (rank k).resolve_left fun h => kc (SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [h, rf]; simp))
        have h4 := h2 kc
        have h5 := ok.2
        rw [ef] at h4
        unfold gap at h5
        unfold rowOf row at h4 h5
        rw [rf] at h4
        rw [rk2] at h5
        push_cast at h4 h5
        linarith
    have h4 := bareCloseOut_rests P O n8 hH hN hE hg hk nr (by
      rw [ef] at h3
      unfold rowOf row at h3
      rw [rf] at h3
      push_cast at h3
      linarith)
    rw [h4, eg] at ag
    linarith
  · have h1 := bareCloseOutEightOff_aim (X := X) (ε := 1 / 4) P O n8 hH hN hE hg hk nr (by rw [rg, card]) (by rw [eg]; linarith) (by have := ok.1; unfold gap at this; linarith)
    linarith

/-- **No free follower of the first colour in the half of `l'` rests**, any colours, the robot that looks takes its own colour, in the residual at the first last step: each has an old target under its place. -/
theorem BareCloseOutEightOffRest.early (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) (F : Free (plc r α c t) w.1.col b b' l l' f) (hf : f ∈ halfOf (plc r α c t) b')
    (r1 : rk (palette w.1.col) (w.1.col f) = 1) : (tgt r α c t f).2 < (plc r α c t f).2 := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have sink := (P.loose t P.le le_rfl).sink
  refine lt_of_le_of_ne (sink f F.1) fun rest => ?_
  have own := (mem_half.1 hf).2
  have lo := L.old.left.1.1.old.old.low
  have ef : (plc r α c t f).2 = row X (rk (palette w.1.col) (w.1.col f)) := sub_eq_zero.1 (S.on D F)
  have eh : (plc r α c t f).2 = X - 3 / 2 := by rw [ef, r1]; unfold row; push_cast; ring
  -- the whole half has the first colour, and nobody is under `f`
  have hue : ∀ j ∈ halfOf (plc r α c t) b', w.1.col j = w.1.col f := fun j hj => by
    by_contra ne
    have ji := inner_of tm (mem_half.1 hj).1
    have h1 := (L.first sink F own r1 rest ji (mem_half.1 hj).2).2 ne
    have h2 := (abs_le.1 (S.off ji).1).2
    have h3 := SevenLastBareAstray.bare_rank_gap (mem_palette w.1.col j) (mem_palette w.1.col f) ne
    have h4 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    rw [r1] at h3
    push_cast at h3
    unfold gap rowOf row at h2
    rw [eh] at h1
    rcases le_abs.1 h3 with h3 | h3 <;> linarith
  have up : ∀ j ∈ halfOf (plc r α c t) b', (plc r α c t f).2 ≤ (plc r α c t j).2 := fun j hj =>
    (L.first sink F own r1 rest (inner_of tm (mem_half.1 hj).1) (mem_half.1 hj).2).1 (hue j hj)
  have three : 3 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  obtain ⟨ν, νA, hν⟩ := Finset.exists_min_image (halfOf (plc r α c t) b') (fun j => |(plc r α c t j).1 - b'|) ⟨f, hf⟩
  -- a third follower `q` is behind the nearest one, so it rests
  obtain ⟨q, hq, qf, qν⟩ : ∃ q ∈ halfOf (plc r α c t) b', q ≠ f ∧ q ≠ ν := by
    have h1 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := f)
    have h2 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) b').erase f) (a := ν)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c t) b').erase f).erase ν).card)
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hq
    exact ⟨q, (Finset.mem_erase.1 h4).2, (Finset.mem_erase.1 h4).1, h3⟩
  have qi := inner_of tm (mem_half.1 hq).1
  have nr : |(plc r α c t ν).1 - b'| < |(plc r α c t q).1 - b'| := lt_of_le_of_ne (hν q hq) fun h =>
    qν ((SevenLooseCut.fan_of tm D.even (by omega) (D.lead' t).1 D.b0').key q hq ν νA h.symm)
  have rq := bareCloseOut_rests P O n8 hH hN hE hq νA nr (by linarith [up ν νA])
  have h1 := (S.off qi).1
  unfold gap rowOf at h1
  rw [hue q hq] at h1
  have := L.old.second O n8 (epochs_le hE) home home' S.reads sink (f := f) (g := q) ⟨qf.symm, F, qi, own, (mem_half.1 hq).2, (hue q hq).symm, ⟨ef, rest.trans ef⟩, h1, by rw [rq]; exact h1⟩ rfl
  omega

/-- **Beside a free follower `f` of the second colour in the half of `l'` that rests**, two colours, the robot that looks takes its own colour, in the residual at the first last step.  Each other follower `j` of this half has the first colour, with its target
more than `1/4` under its row; or the second one, and then it is the closest follower of all to the base of `l'`, with its target more than `1/4` under its row, or a pair with `f`, for which `BareCloseOutLeftHeld` holds or `l'` is above `X - 7/4`. -/
theorem BareCloseOutEightOffRest.late (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) (F : Free (plc r α c t) w.1.col b b' l l' f) (hf : f ∈ halfOf (plc r α c t) b')
    (r2 : rk (palette w.1.col) (w.1.col f) = 2) (rest : (tgt r α c t f).2 = (plc r α c t f).2) (hj : j ∈ halfOf (plc r α c t) b') (jf : j ≠ f) :
    (rk (palette w.1.col) (w.1.col j) = 1 ∧ (tgt r α c t j).2 < X - 7 / 4) ∨ (rk (palette w.1.col) (w.1.col j) = 2 ∧
      (((∀ k ∈ halfOf (plc r α c t) b', |(plc r α c t j).1 - b'| ≤ |(plc r α c t k).1 - b'|) ∧ (tgt r α c t j).2 < X - 11 / 4) ∨
        (BareCloseOutEightPair r α c b b' l l' f j (X - 5 / 2) t ∧ (BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t ∨ X - 7 / 4 < (plc r α c t l').2)))) := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have sink := (P.loose t P.le le_rfl).sink
  have own := (mem_half.1 hf).2
  have ji := inner_of tm (mem_half.1 hj).1
  have ef : (plc r α c t f).2 = row X (rk (palette w.1.col) (w.1.col f)) := sub_eq_zero.1 (S.on D F)
  have eh : row X (rk (palette w.1.col) (w.1.col f)) = X - 5 / 2 := by rw [r2]; unfold row; push_cast; ring
  have yj := S.off ji
  have rank : rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  rcases rank with rj | rj
  · refine .inl ⟨rj, ?_⟩
    by_contra h1
    have h1 := not_lt.1 h1
    refine L.old.left.1.2 ⟨f, j, F, own, rest, ji, fun h => by rw [h, r2] at rj; omega, .inr ⟨(mem_half.1 hj).2, ?_, ?_⟩⟩
    · rw [ef, eh]; linarith [sink j ji]
    · rw [ef, eh]; linarith
  refine .inr ⟨rj, ?_⟩
  have hc : w.1.col j = w.1.col f := SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [rj, r2]; simp)
  have rowj : rowOf w.1.col X j = X - 5 / 2 := by unfold rowOf; rw [hc, eh]
  have h1 := abs_le.1 yj.1
  unfold gap at h1
  rw [rowj] at h1
  rcases lt_or_ge (tgt r α c t j).2 (X - 11 / 4) with h2 | h2
  · refine .inl ⟨fun k hk => ?_, h2⟩
    by_contra nr
    have ok := (abs_le.1 (S.off (inner_of tm (mem_half.1 hk).1)).1).1
    unfold gap at ok
    have := bareCloseOutEightOff_aim (X := X) (ε := 1 / 4) P O n8 hH hN hE hj hk (not_le.1 nr) (by rw [rj, card]) (by rw [rowj]; linarith [h1.1]) (by linarith)
    rw [rowj] at this
    linarith
  · right
    have W : BareCloseOutEightPair r α c b b' l l' f j (row X (rk (palette w.1.col) (w.1.col f))) t := by
      refine ⟨jf.symm, F, ji, own, (mem_half.1 hj).2, hc.symm, ⟨ef, rest.trans ef⟩, ?_, ?_⟩ <;> rw [eh]
      · exact abs_le.2 h1
      · exact abs_le.2 ⟨by linarith, by linarith [sink j ji, h1.2]⟩
    have B := L.old.held O n8 (epochs_le hE) home home' S.reads sink W rfl
    rw [eh] at W B
    rcases le_or_gt (plc r α c t l').2 (X - 5 / 2 + 3 / 4) with h | h
    · exact ⟨W, .inl (B h)⟩
    · exact ⟨W, .inr (by linarith)⟩

/-- **Every even `n ≥ 8`, two colours, the robot that looks takes its own colour**, in the residual at the first last step: some free follower of the half of `l'` has an old target under its place; or some free one of the second colour rests in this half,
and all others there are as in `BareCloseOutEightOffRest.late`. -/
theorem BareCloseOutEightOffRest.free_eight (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) :
    (∃ f ∈ halfOf (plc r α c t) b', Free (plc r α c t) w.1.col b b' l l' f ∧ (tgt r α c t f).2 < (plc r α c t f).2) ∨
      ∃ f ∈ halfOf (plc r α c t) b', Free (plc r α c t) w.1.col b b' l l' f ∧ rk (palette w.1.col) (w.1.col f) = 2 ∧ (tgt r α c t f).2 = (plc r α c t f).2 ∧ ∀ j ∈ halfOf (plc r α c t) b', j ≠ f →
        (rk (palette w.1.col) (w.1.col j) = 1 ∧ (tgt r α c t j).2 < X - 7 / 4) ∨ (rk (palette w.1.col) (w.1.col j) = 2 ∧
          (((∀ k ∈ halfOf (plc r α c t) b', |(plc r α c t j).1 - b'| ≤ |(plc r α c t k).1 - b'|) ∧ (tgt r α c t j).2 < X - 11 / 4) ∨
            (BareCloseOutEightPair r α c b b' l l' f j (X - 5 / 2) t ∧ (BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t ∨ X - 7 / 4 < (plc r α c t l').2)))) := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have inn : ∀ j ∈ halfOf (plc r α c t) b', Inner w.1.n (plc r α c t j).1 := fun j hj => inner_of tm (mem_half.1 hj).1
  have three : 3 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  have b1 := bareCloseOutEightOff_one (p := l) D tm (D.lead t).1 _ inn
  have b2 := bareCloseOutEightOff_one (p := l') D tm (D.lead' t).1 _ inn
  have cnt := bareCloseOutEightOff_free _ inn b b' l l'
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < ((halfOf (plc r α c t) b').filter fun j => Free (plc r α c t) w.1.col b b' l l' j).card)
  obtain ⟨hf, F⟩ := Finset.mem_filter.1 hf
  by_cases pend : (tgt r α c t f).2 < (plc r α c t f).2
  · exact .inl ⟨f, hf, F, pend⟩
  have r2 : rk (palette w.1.col) (w.1.col f) = 2 := by
    have h1 := rk_pos (mem_palette w.1.col f)
    have h2 := rk_le (palette w.1.col) (w.1.col f)
    by_contra h3
    exact pend (L.early P O n8 hH hN hE home home' S F hf (by omega))
  have rest := le_antisymm ((P.loose t P.le le_rfl).sink f F.1) (not_lt.1 pend)
  exact .inr ⟨f, hf, F, r2, rest, fun j hj jf => L.late P O n8 hH hN hE card home home' S F hf r2 rest hj jf⟩

/-- **With fourteen robots or more**, two colours, the robot that looks takes its own colour, in the residual at the first last step: only `BareCloseOutEightSecond` is left, for two free followers on their row. -/
theorem BareCloseOutEightOffRest.fourteen (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n14 : 14 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (S : BareCloseOutEightOffTrue r α c t X) :
    ∃ f g, OnRow r α c b b' l l' X t f ∧ OnRow r α c b b' l l' X t g ∧ BareCloseOutEightSecond r α c b b' l l' f g X t := by
  have D := O.duo
  have n8 : 8 ≤ w.1.n := by omega
  have tm := P.team D P.le le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = halfOf (plc r α c t) b' := ⟨_, rfl⟩
  have inn : ∀ j ∈ A, Inner w.1.n (plc r α c t j).1 := fun j hj => inner_of tm (mem_half.1 (hA ▸ hj)).1
  have six : 6 ≤ A.card := by rw [hA]; exact bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  have b1 := bareCloseOutEightOff_one (p := l) D tm (D.lead t).1 A inn
  have b2 := bareCloseOutEightOff_one (p := l') D tm (D.lead' t).1 A inn
  have cnt := bareCloseOutEightOff_free A inn b b' l l'
  obtain ⟨ν, νA, hν⟩ := Finset.exists_min_image A (fun j => |(plc r α c t j).1 - b'|) (Finset.card_pos.1 (by omega))
  obtain ⟨B, hB⟩ : ∃ B, B = (A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j).erase ν := ⟨_, rfl⟩
  have h3 : 3 ≤ B.card := by
    have := Finset.pred_card_le_card_erase (s := A.filter fun j => Free (plc r α c t) w.1.col b b' l l' j) (a := ν)
    rw [hB]; omega
  have mB : ∀ {j}, j ∈ B → j ≠ ν ∧ j ∈ A ∧ Free (plc r α c t) w.1.col b b' l l' j := fun h => by
    rw [hB] at h
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
    exact ⟨h1, Finset.mem_filter.1 h2⟩
  obtain ⟨f, hf, g, hg, hc, nr⟩ := bareCloseOutEight_pick D n8 tm card (A := B) (fun j hj => hA ▸ (mB hj).2.1) h3
  obtain ⟨-, fA, F⟩ := mB hf
  obtain ⟨gν, gA, G⟩ := mB hg
  rw [hA] at fA gA νA
  obtain ⟨h1, h2⟩ := L.old.two P O n8 hH hN hE card home home' S.reads fA gA hc nr (S.on D F) (S.on D G)
  refine ⟨f, g, ⟨F, S.on D F⟩, ⟨G, S.on D G⟩, (h2.resolve_left F.2.1).resolve_left fun h => gν ?_⟩
  have h4 := L.near P O n8 hH hN hE card S F (mem_half.1 fA).2 h1 gA hc (S.on D G) h νA
  exact closest_one tm D.even (D.lead' t).1 G.1.foll (inner_of tm (mem_half.1 νA).1).foll h4 (hν g (hA ▸ gA))

/-! ## 6. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutEightOffRest` for one of the leaders at the first last step `t`. -/
def BareCloseOutEightOffClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutEightOffRest r α c b b' l l' X t ∨ BareCloseOutEightOffRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOutEightClose`. -/
theorem BareCloseOutEightOffClose.old (h : BareCloseOutEightOffClose r α c b b' l l' s T₁) : BareCloseOutEightClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => h.1) fun h => h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutEightOffClose`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseOutEightClose`. -/
theorem over_or_bareCloseOutEightOffClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightOffClose r α c b b' l l' s T₁ := by
  rcases over_or_bareCloseOutEightClose D n8 hF hH hN hJ card h hE with hO | ⟨s₀, t, tT, S, A, X, R, h⟩
  · exact .inl hO
  unfold bareCloseOutEpochs at hE
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · exact (over_or_bareCloseOutEightOffRest D n8 hF hH hN hJ home home' h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inl h⟩
  · exact (over_or_bareCloseOutEightOffRest D.symm n8 hF hH.symm hN hJ home' home h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inr h⟩

end SevenLastBareCloseOutEightOff
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
