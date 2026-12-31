module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOutSixteenLeft

@[expose] public section

/-!
# Even teams: `BareCloseOutLeft` without twins

Hub task 8121, after 8104 (`SevenLastBareCloseOutSixteenLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1), `n = 8..14` without twins, gets a smaller residual and a list of what is left; it is not closed, also not for `n = 8`, and no run that is never over is
given.  Items (2), whether a run reaches the case, and (3), `l` or its target at most `3/4` above the twins, are open.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns `b` (of `l`) and `b'` (of `l'`), the target of `l'` is outside, and `X` is a level that is read at `t`.  *Twins* are two free followers of the half of `l'`, of one
colour, that rest at one height.  With few robots there need not be any: the closest follower with the colour of a leader is not free.

## Results

1. **A pair** (`BareCloseOutEightPair`) is weaker than twins: `f` is free, in the half of `l'`, and rests at `h`; `g` is another follower of this half with its colour, with place and target within `1/4` of `h`.  `g` need not be free and need not rest.  A pair stays a pair as
   long as `l'` is not inside (`BareCloseOutEightPair.next`), any number of colours.
2. **A pair and a follower of one of four kinds: the start is over in time** (`over_of_bareCloseOutEightStuck`), two colours, every even `n ≥ 8`, from the state at `t` only.  The kinds (`BareCloseOutEightKind`) are those of 8047, 8087 and 8068: on one side of `h`; above `h`
   with `l'` seated; under `h` and behind; and in the half of `l'` under `h`, unless `l'` has the colour of the pair and `l` a smaller one.  The last one may be `g` itself.
3. **So `BareCloseOutLeft` is over in time or it is `BareCloseOutEightRest`** (`over_or_bareCloseOutEightRest`), a condition on one state, two colours, every even `n ≥ 8`.
4. **A pair on its row in the residual** does not have the first colour (`BareCloseOutEightRest.second`); and if `l'` is at most `3/4` above it, the places are those that are left with twins (`BareCloseOutEightRest.held`).  Any number of colours.
5. **What is left for every even `n ≥ 8`** (`BareCloseOutEightRest.eight`), two colours.  The half of `l'` has two followers `f`, `g` of one colour, `g` nearer to `b'`, and one of these holds: (a) `f` or `g` is not exactly on its row; or both are, `f` rests, and (b) `f` is the
   closest follower to `b` with the colour of `l`, or (c) the target of `g` is more than `1/4` under the row, or (d) `BareCloseOutEightSecond`: they are a pair of the second colour at `X - 5/2`, `l'` has this colour, and `BareCloseOutLeftHeld` holds or `l'` is above `X - 7/4`.
6. **For `n ≥ 14`** (`BareCloseOutEightRest.fourteen`) there are such `f`, `g`, both free, with (c) or (d).
7. **`BareClose` is over in time or `BareCloseOutEightClose`** (`over_or_bareCloseOutEightClose`), two colours, even `n ≥ 8`.

**What is smaller.**  `BareCloseOutEightRest` is contained in `BareCloseOutSixteenLeftRest` (`BareCloseOutEightRest.old`), so in `BareCloseOutLeft` (`BareCloseOutEightRest.left`), and `BareCloseOutEightClose` in `BareCloseOutSixteenLeftClose`
(`BareCloseOutEightClose.old`); what they take out is over in time, by 3 and 7.  It is not shown that a run reaches a state that is taken out.

## Why

* **`f` keeps `h`** (`BareCloseOutEightPair.keeps`).  When `f` looks, `g` is shown within `1/4` of the row of its colour.  So `f` is at most `3/4` from this row, takes this colour for its own, and as it is free it is exactly on its row.
* **Who takes the colour of the pair sees `f` exactly on its row** (`BareCloseOutEightPair.exact`).  A follower that is shown off its row is the closest one of the colour of a leader, and closer than the looking robot too if that one takes the same colour; `f` is not.
  So `g` stays within `1/4` of `h`.
* **A robot that takes another colour** sees `f` within `1/4` of its row (`BareCloseOutEightPair.close`), and that is enough, as rows are `1` apart (`BareCloseOutEightPair.aims`, `BareCloseOutEightPair.sinks`).  So twins are not needed for the four kinds.
* **No homecoming.**  A homecoming has all followers at one height, so at `h`.  So `SevenLastHomeOutBack.over_or_called` ends the start.
* **The first colour.**  `l'` is at `X - 3/4` or lower, so at most `3/4` above a pair of this colour on its row.  Then a follower at `h - 1/4` calls `l'`, and by the fourth kind `l` has a smaller colour than the first.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is
`R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place).  *Past* is `P : Past` (from the last rest to `t`).  *Team* is `tm : Team` at `t`.  *Side* is `o` (`l'` is not inside at `t`), *Out* is `o'` or `out'` (the target of `l'` is outside at
`t`).  *Pair* is `W : BareCloseOutEightPair` at `t`.  *View* is `V : Views` of `j` with the colour `a` and the level `X`, `jf` says `f ≠ j`.  *Aim* is `b0`, `b1`, `hz`, `hs` (the aim `z` of `j` in this view).  *Inner* is `hj` or `hk` (a follower).  *Rest* is
`L : BareCloseOutEightRest`.  *Row* is `hX` (the pair is on its row under `X`).  `hE` is a number of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `bareCloseOutEight_twins` | `W : BareCloseOutTwins` | PROVED: twins are a pair |
| `bareCloseOutEight_mix` | `s0`, `s1`, `h1`, `h2` | PROVED, numbers |
| `bareCloseOutEight_closer` | *Duo*, `F : Free` for `f`, `hp` (`p` leads at `β`), `hc` (`f` has its colour) | PROVED, one state |
| `BareCloseOutEightPair.close` | *Pair*, *View* | PROVED, one view, any colours |
| **`BareCloseOutEightPair.exact`** | *Pair*, *Duo*, *View* with the colour of `f` | PROVED, one view, any colours |
| **`BareCloseOutEightPair.keeps`** | *Pair*, *Open*, *Now*, *Side*, `hl` (`f` looks) | PROVED, one look, any colours |
| **`BareCloseOutEightPair.stays`** | *Pair*, *Open*, *Now*, *Side*, `hl` (`g` looks) | PROVED, one look, any colours |
| **`BareCloseOutEightPair.next`** | *Pair*, *Open*, *Now*, *Side* | PROVED, one event, any colours |
| `BareCloseOutEightKind.off` | `K : BareCloseOutEightKind` | PROVED, one state |
| `BareCloseOutEightStuck.no_home` | `S : BareCloseOutEightStuck` | PROVED, one state |
| `BareCloseOutEightPair.aims` | *Pair*, *Duo*, *View* (without `jf`), *Aim* | PROVED, one view, any colours |
| `BareCloseOutEightPair.sinks` | *Pair*, *View* (without `jf`), *Aim*, `ne` (`a` is not the colour of `f`), `low` (`j` is under `h`) | PROVED, one view, any colours |
| `bareCloseOutEight_step` | *Duo*, `mix` (`P` holds between two heights with `P`), `h1`, `h2` (place and target of `j` have `P`), `look` (its new target has `P` if it looks) | PROVED, one event |
| `BareCloseOutEightPair.side` | *Pair*, `S : BareCloseOutSide`, *Open*, *Now*, *Side*, *Inner* | PROVED, one event, any colours |
| `bareCloseOutEight_look` | *Open*, *Two*, *Now*, *Side*, *Pair*, `S : BareCloseOutSixteenSeat`, *Inner*, `jh` (`j` is not at `h`), `hl` (`j` looks) | PROVED, one look; it repeats `bareCloseOutSixteen_look`, which asks for twins |
| `BareCloseOutEightPair.high` | *Pair*, `S : BareCloseOutSixteenHigh`, *Open*, *Two*, *Now*, *Side*, *Out*, *Inner* | PROVED, one event |
| `BareCloseOutEightPair.behind` | *Pair*, `S : BareCloseOutSixteenBehind`, *Open*, *Now*, *Side*, *Inner* | PROVED, one event, any colours |
| **`BareCloseOutEightPair.under_look`** | *Pair*, `U : BareCloseOutEightUnder`, *Open*, *Now*, *Side*, *Inner*, `hl` (`k` looks) | PROVED, one look, any colours |
| `BareCloseOutEightPair.under` | *Pair*, `U : BareCloseOutEightUnder`, *Open*, *Now*, *Side*, *Out*, *Inner* | PROVED, one event, any colours |
| `BareCloseOutEightStuck.lasts` | `S : BareCloseOutEightStuck`, *Open*, *Two*, *Side*, *Out*; for each `σ` from `t` to `T` | PROVED, over time |
| **`over_of_bareCloseOutEightStuck`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, *Out*, `S : BareCloseOutEightStuck`, `hE` | PROVED: over in time; `SevenLastHomeOutBack.outEpochs` |
| `BareCloseOutEightRest.old`, `BareCloseOutEightRest.left` | `h : BareCloseOutEightRest` | PROVED: `BareCloseOutSixteenLeftRest`, `BareCloseOutLeft` |
| **`over_or_bareCloseOutEightRest`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, *Read*, *Sink*, `L : BareCloseOutLeft`, `hE` | PROVED: over in time or `BareCloseOutEightRest`; `SevenLastHomeOutBack.outEpochs`; `BareCloseOutEightRest` is OPEN |
| **`BareCloseOutEightRest.others`** | *Rest*, *Sink*, *Pair* | PROVED, one state, any colours |
| **`BareCloseOutEightRest.held`** | *Rest*, *Open*, *Eight*, *Now*, *Home*, *Read*, *Sink*, *Pair*, *Row*, `up` (`l'` is at most `3/4` above the pair) | PROVED, one state, any colours |
| **`BareCloseOutEightRest.second`** | *Rest*, *Open*, *Eight*, *Now*, *Home*, *Read*, *Sink*, *Pair*, *Row* | PROVED, one state, any colours |
| `bareCloseOutEight_flip` | `ho` (`n` even), `hb`, `hb'`, `ne` (two bases), `hu`, `hv` (two columns), `h` | PROVED, columns |
| `BareCloseOutEightRest.colour` | *Rest*, *Duo*, *Team*, `F : Free` for `f`, `gi` (`g` is a follower), `hc` (one colour), `nr` (`g` is nearer to `b'`), `yf`, `yg` (both on the row), `up` (`l'` is more than `3/4` above it) | PROVED, one state, any colours |
| **`BareCloseOutEightRest.two`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, `hE`, *Two*, *Home*, *Read*, `hf`, `hg` (`f`, `g` in the half of `l'`), `hc`, `nr`, `yf`, `yg` | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| `bareCloseOutEight_pick` | *Duo*, *Eight*, *Team*, *Two*, `hA` (`A` is in the half of `l'`), `h3` (it has three robots) | PROVED, a count |
| **`BareCloseOutEightRest.eight`** | *Rest*, *Past*, *Open*, *Eight*, *Low*, `hE`, *Two*, *Home*, *Read* | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| **`BareCloseOutEightRest.fourteen`** | the same, with `n14 : 14 ≤ n` for *Eight* | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| `BareCloseOutEightClose.old` | `h : BareCloseOutEightClose` | PROVED: `BareCloseOutSixteenLeftClose` |
| **`over_or_bareCloseOutEightClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED: over in time or `BareCloseOutEightClose`; `bareCloseOutEpochs`; `BareCloseOutEightClose` is OPEN |
| `BareCloseOutEightPair`, `BareCloseOutEightUnder`, `BareCloseOutEightKind`, `BareCloseOutEightStuck`, `BareCloseOutEightRest`, `BareCloseOutEightSecond`, `BareCloseOutEightClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **Item (1), `n` from 8 to 14, is not closed, also not for `n = 8`.**  Left are the cases (a) to (d) of result 5.  In (a) and (c) the two followers need not be a pair, so nothing here keeps `f` at its height.  In (b) `f` is not free.  In (d), `l'` at most `3/4` above, `l` has the
  first colour and a follower `1/4` under the pair may go back to the row, as for twins and `n ≥ 16`.  In (d), `l'` more than `3/4` above, only `BareCloseOutEightRest.others` is known.  None of them is shown to end, nor to be impossible, and no run with one is given.
* **Whether an admitted run reaches the residual**, item (2), or `BareCloseOutSixteenLeftRest`, or a state that is taken out here.
* **`n ≥ 16`, `l` or its target at most `3/4` above the twins**, item (3), and the closest follower to `b` with the second colour in the half of `l'` and no twin: as in 8104, but for the states that `BareCloseOutEightStuck` takes out.
* **A follower of the half of `l` as `g`**: it might obey a signal of `l`.
* **The statement from a start** is not composed here.
* **Three or more colours**: results 2, 3, 5, 6 and 7 are for two colours.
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

namespace SevenLastBareCloseOutEight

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
open SevenLastBareAstray (BareClose)
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenLastBareCloseOut
open SevenLastBareCloseOutLeft
open SevenLastBareCloseOutSixteen
open SevenLastBareCloseOutSixteenLeft

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ N J : ℕ} {H X h : ℝ}

/-! ## 1. A pair: one free follower that rests, and one of its colour near it -/

/-- **A pair at the height `h`**, a condition on places and targets at one time: `f` is a free follower of the half of `l'` that rests at `h`; `g` is another follower of this half with the same colour, and its place and its target are within `1/4` of `h`.
`g` need not be free, and it need not rest. -/
structure BareCloseOutEightPair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  ne : f ≠ g
  free : Free (plc r α c t) w.1.col b b' l l' f
  mem : Inner w.1.n (plc r α c t g).1
  own : Own b' (plc r α c t f).1
  own' : Own b' (plc r α c t g).1
  hue : w.1.col f = w.1.col g
  rest : (plc r α c t f).2 = h ∧ (tgt r α c t f).2 = h
  near : |(plc r α c t g).2 - h| ≤ 1 / 4 ∧ |(tgt r α c t g).2 - h| ≤ 1 / 4

/-- Twins are a pair. -/
theorem bareCloseOutEight_twins (W : BareCloseOutTwins r α c b b' l l' f g h t) : BareCloseOutEightPair r α c b b' l l' f g h t :=
  ⟨W.ne, W.free, W.free'.1, W.own, W.own', W.hue, W.rest, by rw [W.rest'.1, W.rest'.2]; norm_num⟩

/-- A point between two heights within `1/4` of `h` is within `1/4` of `h`. -/
theorem bareCloseOutEight_mix {y q s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h1 : |y - h| ≤ 1 / 4) (h2 : |q - h| ≤ 1 / 4) : |y + s * (q - y) - h| ≤ 1 / 4 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨c1, c2⟩ := abs_le.1 h2
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_nonneg s0 (by linarith : 0 ≤ q - h + 1 / 4), mul_nonneg (sub_nonneg.2 s1) (by linarith : 0 ≤ y - h + 1 / 4)]
  · nlinarith [mul_nonneg s0 (by linarith : 0 ≤ h + 1 / 4 - q), mul_nonneg (sub_nonneg.2 s1) (by linarith : 0 ≤ h + 1 / 4 - y)]

/-- A free follower is not the closest one of the colour of a leader. -/
theorem bareCloseOutEight_closer (D : Duo r α c e b b' l l') (F : Free (plc r α c t) w.1.col b b' l l' f) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hc : w.1.col f = w.1.col p) :
    ∃ q, Inner w.1.n (plc r α c t q).1 ∧ w.1.col q = w.1.col p ∧ |(plc r α c t q).1 - β| < |(plc r α c t f).1 - β| := by
  by_contra h2
  push Not at h2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [F.2.1 ⟨hc, h2⟩, F.2.2 ⟨hc, h2⟩]

/-- In a view of another robot the free follower of a pair is within `1/4` of its row. -/
theorem BareCloseOutEightPair.close (W : BareCloseOutEightPair r α c b b' l l' f g h t) {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) j a X) (jf : f ≠ j) :
    |h - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := by
  have h1 := (V.others f jf W.free.1.foll).1
  unfold gap rowOf row at h1
  rwa [W.rest.1] at h1

/-- **A robot that takes the colour of the pair for its own sees `f` exactly on its row**: a follower off its row would be the closest one of the colour of a leader, also closer than the looking robot. -/
theorem BareCloseOutEightPair.exact (W : BareCloseOutEightPair r α c b b' l l' f g h t) (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c t) j (w.1.col f) X) (jf : f ≠ j) :
    h = X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := by
  have h1 : gap w.1.col (plc r α c t) X f = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -, cl, me⟩ := (V.others f jf W.free.1.foll).2 h0
    obtain ⟨q, q1, q2, q3⟩ := bareCloseOutEight_closer D W.free hp hc.symm
    by_cases hq : q = j
    · subst hq; exact absurd (me rfl) (not_le.2 q3)
    · exact absurd (cl q hq q1.foll (q2.trans hc)) (not_le.2 q3)
  unfold gap rowOf row at h1
  rw [W.rest.1] at h1
  linarith

/-- **`f` keeps its height when it looks**, any number of colours. -/
theorem BareCloseOutEightPair.keeps (W : BareCloseOutEightPair r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = h := by
  have D := O.duo
  rcases bareCloseOut_look O ht o W.free.1 hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, hs'⟩ | ⟨h1, -⟩
  · rw [h1]; exact W.rest.1
  swap
  · exact absurd W.own h1
  have ha : a = w.1.col f := by
    obtain ⟨u1, u2⟩ := abs_le.1 V.own.1
    obtain ⟨v1, v2⟩ := abs_le.1 (V.others g W.ne.symm W.mem.foll).1
    obtain ⟨n1, n2⟩ := abs_le.1 W.near.1
    unfold gap rowOf row at v1 v2
    unfold row at u1 u2
    rw [← W.hue] at v1 v2
    rw [W.rest.1] at u1 u2
    exact SevenLastFalls.rk_close V.mem (mem_palette _ _) (abs_lt.2 ⟨by linarith, by linarith⟩)
  subst ha
  have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col f ∧ ∀ k, k ≠ f → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
    rintro ⟨β, p, hp, hc, cl⟩
    obtain ⟨q, q1, q2, q3⟩ := bareCloseOutEight_closer D W.free hp hc.symm
    exact absurd (cl q (fun h => by rw [h] at q3; exact lt_irrefl _ q3) q1.foll (q2.trans hc)) (not_le.2 q3)
  have h1 : (plc r α c t f).2 - row X (rk (palette w.1.col) (w.1.col f)) = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -, cl⟩ := V.own.2 h0
    exact no ⟨β, p, hp, hc, cl⟩
  have h2 : s = 0 := by
    by_contra h0
    exact no (hs' h0)
  rw [hz, h2, add_zero, show row X (rk (palette w.1.col) (w.1.col f)) - (plc r α c t f).2 = 0 by linarith, mul_zero, add_zero]
  exact W.rest.1

/-- **`g` stays within `1/4` when it looks**, any number of colours: it takes its own colour, so it sees `f` exactly on its row. -/
theorem BareCloseOutEightPair.stays (W : BareCloseOutEightPair r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t g) :
    |(tgt r α c (t + 1) g).2 - h| ≤ 1 / 4 := by
  have D := O.duo
  rcases bareCloseOut_look O ht o W.mem hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨h1, -⟩
  · rw [h1]; exact W.near.1
  swap
  · exact absurd W.own' h1
  have ha : a = w.1.col f := by
    obtain ⟨u1, u2⟩ := abs_le.1 V.own.1
    obtain ⟨v1, v2⟩ := abs_le.1 (W.close V W.ne)
    obtain ⟨n1, n2⟩ := abs_le.1 W.near.1
    unfold row at u1 u2
    exact SevenLastFalls.rk_close V.mem (mem_palette _ _) (abs_lt.2 ⟨by linarith, by linarith⟩)
  subst ha
  have eh := W.exact D V W.ne
  rw [hz]
  refine bareCloseOutEight_mix b0 b1 W.near.1 ?_
  unfold row
  rwa [← eh, add_sub_cancel_left]

/-- **One event while `l'` is not inside: a pair stays a pair**, at the same height, any number of colours. -/
theorem BareCloseOutEightPair.next (W : BareCloseOutEightPair r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) :
    BareCloseOutEightPair r α c b b' l l' f g h (t + 1) := by
  have D := O.duo
  have fr : Free (plc r α c (t + 1)) w.1.col b b' l l' f :=
    ⟨D.inner (t + 1) W.free.1, fun h => W.free.2.1 ((SevenLastHomeWide.same D t (t + 1)).nearest W.free.1 h), fun h => W.free.2.2 ((SevenLastHomeWide.same D t (t + 1)).nearest W.free.1 h)⟩
  refine ⟨W.ne, fr, D.inner (t + 1) W.mem, by rw [D.column (t + 1) W.free.1]; exact W.own, by rw [D.column (t + 1) W.mem]; exact W.own', W.hue, ?_, ?_⟩
  · rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      exact ⟨by show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [W.rest.1, W.rest.2]; ring, W.rest.2⟩
    · rw [e1]; exact ⟨W.rest.1, W.keeps O ht o hl⟩
  · rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨bareCloseOutEight_mix b0 b1 W.near.1 W.near.2, W.near.2⟩
    · rw [e1]; exact ⟨W.near.1, W.stays O ht o hl⟩

/-! ## 2. Four kinds of followers that never come to the height of the pair -/

/-- **A follower of the half of `l'` under `h`**: place and target are under `h`; `l'` has left its base column or is not at the height `h`; and it is not so that `l'` has the colour of `f` and `l` a smaller one.  It may be `g`. -/
structure BareCloseOutEightUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' f k : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  own : Own b' (plc r α c t k).1
  low : (plc r α c t k).2 < h
  aim : (tgt r α c t k).2 < h
  lead : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≠ h
  hues : ¬ (w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f)

/-- **The follower `j` is of one of the four kinds**: on one side of `h` (`BareCloseOutSide`), above it with `l'` seated (`BareCloseOutSixteenHigh`), under it and behind (`BareCloseOutSixteenBehind`), or `BareCloseOutEightUnder`. -/
def BareCloseOutEightKind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' f j : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  BareCloseOutSide r α c b' j h t ∨ BareCloseOutSixteenHigh r α c b' l' j h t ∨ BareCloseOutSixteenBehind r α c b' l f j h t ∨ BareCloseOutEightUnder r α c b' l l' f j h t

/-- **A pair, and a follower of one of the four kinds.**  A condition on one state. -/
def BareCloseOutEightStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f g h j, BareCloseOutEightPair r α c b b' l l' f g h t ∧ Inner w.1.n (plc r α c t j).1 ∧ BareCloseOutEightKind r α c b' l l' f j h t

theorem BareCloseOutEightKind.off (K : BareCloseOutEightKind r α c b' l l' f j h t) : (plc r α c t j).2 ≠ h := fun h1 => by
  rcases K with (⟨h2, -⟩ | ⟨-, h2, -⟩) | K | K | K
  · linarith
  · linarith
  · linarith [K.up]
  · linarith [K.low]
  · linarith [K.low]

theorem BareCloseOutEightStuck.no_home (S : BareCloseOutEightStuck r α c b b' l l' t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, g, h, j, W, hj, K⟩ := S
  exact K.off ((hH.1 j hj).trans ((hH.1 f W.free.1).symm.trans W.rest.1))

/-- **What a follower `j` more than `1/4` away from `h` aims at**: more than `1/4` away, on the same side. -/
theorem BareCloseOutEightPair.aims (W : BareCloseOutEightPair r α c b b' l l' f g h t) (D : Duo r α c e b b' l l') {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) j a X) {β s z : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2)) (hs : |s| ≤ 1 / 4) :
    ((plc r α c t j).2 < h - 1 / 4 → z < h - 1 / 4) ∧ (h + 1 / 4 < (plc r α c t j).2 → h + 1 / 4 < z) := by
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have key : ∀ (jf : f ≠ j), ((plc r α c t j).2 < h - 1 / 4 ∨ h + 1 / 4 < (plc r α c t j).2) → (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) ∨ (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := fun jf hy => by
    have ne : a ≠ w.1.col f := fun ha => by
      subst ha
      have eh := W.exact D V jf
      unfold row at h1 h2
      rcases hy with hy | hy <;> linarith
    have q := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ne
    rcases le_abs.1 q with q | q
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  unfold row at h1 h2 hz
  constructor
  · intro hy
    have jf : f ≠ j := fun h3 => by rw [← h3, W.rest.1] at hy; linarith
    obtain ⟨v1, v2⟩ := abs_le.1 (W.close V jf)
    rw [hz]
    rcases key jf (.inl hy) with q | q
    · linarith
    · exact bareCloseOut_mix b0 b1 hy (by linarith)
  · intro hy
    have jf : f ≠ j := fun h3 => by rw [← h3, W.rest.1] at hy; linarith
    obtain ⟨v1, v2⟩ := abs_le.1 (W.close V jf)
    rw [hz]
    rcases key jf (.inr hy) with q | q
    · have := bareCloseOut_mix (q := -(X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s)) (μ := -(h + 1 / 4)) b0 b1 (neg_lt_neg hy) (by linarith)
      linarith
    · linarith

/-- **What a follower `j` under `h` aims at, if it does not take the colour of the pair**: under `h`. -/
theorem BareCloseOutEightPair.sinks (W : BareCloseOutEightPair r α c b b' l l' f g h t) {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) j a X) {β s z : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2)) (hs : s ≤ 1 / 4) (ne : a ≠ w.1.col f) (low : (plc r α c t j).2 < h) : z < h := by
  have jf : f ≠ j := fun h3 => by rw [← h3, W.rest.1] at low; exact lt_irrefl _ low
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  obtain ⟨v1, v2⟩ := abs_le.1 (W.close V jf)
  have q := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ne
  unfold row at h1 h2 hz
  have q : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by
    rcases le_abs.1 q with q | q <;> linarith
  rw [hz]
  exact bareCloseOut_mix b0 b1 low (by linarith)

/-- One event of a follower `j`: it goes on to its old target, or it looks. -/
theorem bareCloseOutEight_step (D : Duo r α c e b b' l l') (P : ℝ → Prop) (mix : ∀ {y q s : ℝ}, 0 ≤ s → s ≤ 1 → P y → P q → P (y + s * (q - y))) (h1 : P (plc r α c t j).2) (h2 : P (tgt r α c t j).2)
    (look : r.Looks t j → P (tgt r α c (t + 1) j).2) : P (plc r α c (t + 1) j).2 ∧ P (tgt r α c (t + 1) j).2 := by
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨mix b0 b1 h1 h2, h2⟩
  · rw [e1]; exact ⟨h1, look hl⟩

/-- **One event: a follower on one side of the pair stays there**, any number of colours. -/
theorem BareCloseOutEightPair.side (W : BareCloseOutEightPair r α c b b' l l' f g h t) (S : BareCloseOutSide r α c b' j h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSide r α c b' j h (t + 1) := by
  have D := O.duo
  unfold BareCloseOutSide
  rw [D.column (t + 1) hj]
  rcases S with ⟨h1, h2⟩ | ⟨ho, h1, h2⟩
  · refine .inl (bareCloseOutEight_step D (· < h - 1 / 4) (fun a b => bareCloseOut_mix a b) h1 h2 fun hl => ?_)
    rcases bareCloseOut_look O ht o hj hl with h3 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨-, h3⟩
    · rw [h3]; exact h1
    · exact (W.aims D V b0 b1 hz hs).1 h1
    · exact h3.trans_lt h1
  · refine .inr ⟨ho, bareCloseOutEight_step D (h + 1 / 4 < ·) (fun a b u v => by linarith [bareCloseOut_mix a b (neg_lt_neg u) (neg_lt_neg v)]) h1 h2 fun hl => ?_⟩
    rcases bareCloseOut_look O ht o hj hl with h3 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨h3, -⟩
    · rw [h3]; exact h1
    · exact (W.aims D V b0 b1 hz hs).2 h1
    · exact absurd ho h3

/-- **One look of a follower that is not at the height of `f`**, two colours, while `l'` is not inside but seated: it stays, or it reads a final phase.  The statement of `bareCloseOutSixteen_look`, which asks for twins, from one follower `f`. -/
theorem bareCloseOutEight_look (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (W : BareCloseOutEightPair r α c b b' l l' f g h t)
    (S : BareCloseOutSixteenSeat r α c b' l' h t) (hj : Inner w.1.n (plc r α c t j).1) (jh : (plc r α c t j).2 ≠ h) (hl : r.Looks t j) :
    tgt r α c (t + 1) j = plc r α c t j ∨
      ∃ a X, Views w.1.col (plc r α c t) j a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧ |s| ≤ 1 / 4 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  obtain ⟨y1, y2⟩ := S.resolve_left (not_lt.2 z')
  have fj : f ≠ j := fun h1 => jh (by rw [← h1]; exact W.rest.1)
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    exact jh ((hH.1 j hj).trans ((hH.1 f W.free.1).symm.trans W.rest.1))
  rcases SevenLastBadInside.gate tm (O.no_wait ht) nh hj.foll hT with h1 | ⟨κ, c1, c2, X₀, hG⟩
  · exact .inl h1
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp =>
    bareCloseOutSixteen_no_signal tm card hj.foll c1 c2 hG (D.lead' t) hb' fj W.free.1.foll W.own W.rest.1 jh y1 y2 hp
  rcases bareCloseOutLeft_look tm D.even hj.foll hT home with h1 | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl h1
  · refine .inr ⟨a, X, V, β, s, b0, b1, hz, ?_⟩
    rcases hs with rfl | ⟨hs, -⟩
    · norm_num [abs_of_pos]
    · exact hs

/-- **One event: a follower above the pair stays above it**, of either half, two colours, `l'` seated. -/
theorem BareCloseOutEightPair.high (W : BareCloseOutEightPair r α c b b' l l' f g h t) (S : BareCloseOutSixteenHigh r α c b' l' j h t) (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSixteenHigh r α c b' l' j h (t + 1) := by
  have D := O.duo
  have h3 := S.up
  have h1 := bareCloseOutEight_step D (h + 1 / 4 < ·) (fun a b u v => by linarith [bareCloseOut_mix a b (neg_lt_neg u) (neg_lt_neg v)]) S.up S.aim fun hl => by
    rcases bareCloseOutEight_look O card ht o W S.seat hj (by linarith : h < _).ne' hl with h1 | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
    · rw [h1]; exact h3
    · exact (W.aims D V b0 b1 hz hs).2 h3
  exact ⟨h1.1, h1.2, S.seat.next D o o'⟩

/-- **One event: a follower under the pair that is behind stays under it**, any number of colours. -/
theorem BareCloseOutEightPair.behind (W : BareCloseOutEightPair r α c b b' l l' f g h t) (S : BareCloseOutSixteenBehind r α c b' l f j h t) (O : Opn r α c e b b' l l' T)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSixteenBehind r α c b' l f j h (t + 1) := by
  have D := O.duo
  have h3 := S.low
  obtain ⟨m, hm, mc, mn⟩ := S.near
  have h1 := bareCloseOutEight_step D (· < h) (fun a b => bareCloseOut_mix a b) S.low S.aim fun hl => by
    rcases bareCloseOut_look O ht o hj hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨-, h1⟩
    · rw [h1]; exact h3
    swap
    · exact h1.trans_lt h3
    refine W.sinks V b0 b1 hz (abs_le.1 hs).2 (fun ha => ?_) h3
    subst ha
    have eh := W.exact D V fun h4 => by rw [← h4, W.rest.1] at h3; exact lt_irrefl _ h3
    have neg : (plc r α c t j).2 - row X (rk (palette w.1.col) (w.1.col f)) ≠ 0 := by unfold row; rw [← eh]; exact (sub_neg.2 h3).ne
    obtain ⟨γ, p, hp, hpc, -, cl⟩ := V.own.2 neg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.hue hpc
    · exact absurd (cl m (fun h => by rw [h] at mn; exact lt_irrefl _ mn) hm.foll mc) (not_le.2 mn)
  exact ⟨h1.1, h1.2, S.hue, m, D.inner (t + 1) hm, mc, by rw [D.column (t + 1) hm, D.column (t + 1) hj]; exact mn⟩

/-- **When `k` of the half of `l'` looks from under `h`, its new target is under `h`**, any number of colours: if it takes the colour of the pair, it is the closest one for `l'`, which waits for it, and it aims at `h - 1/4`. -/
theorem BareCloseOutEightPair.under_look (W : BareCloseOutEightPair r α c b b' l l' f g h t) (U : BareCloseOutEightUnder r α c b' l l' f k h t) (O : Opn r α c e b b' l l' T)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hk : Inner w.1.n (plc r α c t k).1) (hl : r.Looks t k) : (tgt r α c (t + 1) k).2 < h := by
  have D := O.duo
  have low := U.low
  obtain ⟨-, -, hT⟩ := D.look hl
  have stay : tgt r α c (t + 1) k = plc r α c t k → (tgt r α c (t + 1) k).2 < h := fun h => by rw [h]; exact low
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hk hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hk hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  have hy := U.lead.resolve_left (not_lt.2 z')
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    exact low.ne ((hH.1 k hk).trans ((hH.1 f W.free.1).symm.trans W.rest.1))
  rcases SevenSeenService.foll_look tm (O.no_wait ht) nh hk.foll hT with h | home | ⟨β, p, hp, hown, Ξ, q, k1, k2, hs, -⟩
  · exact stay h
  swap
  · exfalso
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hk.foll) hown U.own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    exact sig_off hp.1 (tm.onCol hk.foll) hown hk.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')
  rcases bareCloseOutLeft_look tm D.even hk.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact stay h
  by_cases ha : a = w.1.col f
  · subst ha
    have eh := W.exact D V fun h4 => by rw [← h4, W.rest.1] at low; exact lt_irrefl _ low
    have er : row X (rk (palette w.1.col) (w.1.col f)) = h := by unfold row; exact eh.symm
    have neg : (plc r α c t k).2 - row X (rk (palette w.1.col) (w.1.col f)) < 0 := by rw [er]; linarith
    obtain ⟨γ, p, hp, hpc, hto, cl⟩ := V.own.2 neg.ne
    rcases hto with ⟨-, how⟩ | ⟨h1, -⟩
    swap
    · exact absurd h1 neg.not_gt
    obtain rfl : γ = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hk.foll) how U.own
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    rw [hz]
    rw [er] at hs ⊢
    rcases hs with rfl | ⟨-, no | ⟨γ', q, hq, hlt, -⟩⟩
    · exact bareCloseOut_mix b0 b1 low (by linarith)
    · exact absurd ⟨γ, p, hp, how, hpc, hy, cl⟩ no
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨hlt, hpc⟩ U.hues
      · exact absurd hpc hlt.ne
  · refine W.sinks V b0 b1 hz ?_ ha low
    rcases hs with rfl | ⟨hs, -⟩
    · norm_num
    · exact (abs_le.1 hs).2

/-- One event for a follower of the half of `l'` under `h`. -/
theorem BareCloseOutEightPair.under (W : BareCloseOutEightPair r α c b b' l l' f g h t) (U : BareCloseOutEightUnder r α c b' l l' f k h t) (O : Opn r α c e b b' l l' T)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) (hk : Inner w.1.n (plc r α c t k).1) : BareCloseOutEightUnder r α c b' l l' f k h (t + 1) := by
  have D := O.duo
  have h1 := bareCloseOutEight_step D (· < h) (fun a b => bareCloseOut_mix a b) U.low U.aim fun hl => W.under_look U O ht o hk hl
  refine ⟨by rw [D.column (t + 1) hk]; exact U.own, h1.1, h1.2, ?_, U.hues⟩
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

/-- **A pair with a follower of one of the four kinds lasts as long as the run is open**, two colours. -/
theorem BareCloseOutEightStuck.lasts (S : BareCloseOutEightStuck r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1)
    (o' : 0 < offs b' (tgt r α c t l').1) : ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutEightStuck r α c b b' l l' σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨S, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    have ht : σ ≤ T := by omega
    obtain ⟨S, h3, h4⟩ := ih ht
    refine ⟨?_, bareCloseOut_lead O h3 h4 fun _ => S.no_home⟩
    obtain ⟨f, g, h, j, W, hj, K⟩ := S
    refine ⟨f, g, h, j, W.next O ht h3, O.duo.inner (σ + 1) hj, ?_⟩
    rcases K with K | K | K | K
    · exact .inl (W.side K O ht h3 hj)
    · exact .inr (.inl (W.high K O card ht h3 h4 hj))
    · exact .inr (.inr (.inl (W.behind K O ht h3 hj)))
    · exact .inr (.inr (.inr (W.under K O ht h3 h4 hj)))

/-- **The target of `l'` outside, both leaders home, and `BareCloseOutEightStuck`: over in time**, two colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutEightStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (S : BareCloseOutEightStuck r α c b b' l l' t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (S.lasts O card (by rw [home', offs_base D.b0']) out' σ s1 s2).1.no_home ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 3. The residual -/

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutSixteenLeftRest`, and not `BareCloseOutEightStuck`. -/
def BareCloseOutEightRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutSixteenLeftRest r α c b b' l l' X t ∧ ¬ BareCloseOutEightStuck r α c b b' l l' t

/-- It is contained in `BareCloseOutSixteenLeftRest`. -/
theorem BareCloseOutEightRest.old (h : BareCloseOutEightRest r α c b b' l l' X t) : BareCloseOutSixteenLeftRest r α c b b' l l' X t := h.1

/-- It is contained in `BareCloseOutLeft`. -/
theorem BareCloseOutEightRest.left (h : BareCloseOutEightRest r α c b b' l l' X t) : BareCloseOutLeft r α c b b' l l' X t := h.1.1.1.1

/-- **`BareCloseOutLeft` leads in time to the end of the start, or it is `BareCloseOutEightRest`**, two colours, every even `n ≥ 8`, with or without twins. -/
theorem over_or_bareCloseOutEightRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (L : BareCloseOutLeft r α c b b' l l' X t) (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightRest r α c b b' l l' X t := by
  by_cases S : BareCloseOutEightStuck r α c b b' l l' t
  · exact .inl (over_of_bareCloseOutEightStuck D n8 hF hH hN hJ card home home' L.1.1.old.old.out S hE)
  rcases over_or_bareCloseOutLeftRest D n8 hF hH hN hJ home home' R sink L hE with h | L
  · exact .inl h
  rcases over_or_bareCloseOutSixteenRest D n8 hF hH hN hJ card home home' L hE with h | L
  · exact .inl h
  exact (over_or_bareCloseOutSixteenLeftRest D n8 hF hH hN hJ card home home' L hE).imp id fun L => ⟨L, S⟩

/-- **The other robots beside a pair in the residual**, wherever the pair is.  No follower is more than `1/4` under it; `l'` is more than `1/2` above it; if `l'` is less than `1` above it, no follower has its target more than `1/4` above it;
if a follower of the half of `l'` is under it, `l'` has its colour and `l` a smaller one; and a follower under it is nearer to the base of `l'` than every other one of its colour, or `l` has this colour. -/
theorem BareCloseOutEightRest.others (L : BareCloseOutEightRest r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (W : BareCloseOutEightPair r α c b b' l l' f g h t) :
    h + 1 / 2 < (plc r α c t l').2 ∧ ∀ j, Inner w.1.n (plc r α c t j).1 → h - 1 / 4 ≤ (plc r α c t j).2 ∧ ((plc r α c t l').2 < h + 1 → (tgt r α c t j).2 ≤ h + 1 / 4) ∧
      ((plc r α c t j).2 < h → (Own b' (plc r α c t j).1 → w.1.col l < w.1.col f ∧ w.1.col l' = w.1.col f) ∧
        (w.1.col l = w.1.col f ∨ ∀ q, Inner w.1.n (plc r α c t q).1 → w.1.col q = w.1.col f → |(plc r α c t j).1 - b'| ≤ |(plc r α c t q).1 - b'|)) := by
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → h - 1 / 4 ≤ (plc r α c t j).2 := fun j hj => by
    by_contra h1
    have h1 := not_le.1 h1
    exact L.2 ⟨f, g, h, j, W, hj, .inl (.inl ⟨h1, (sink j hj).trans_lt h1⟩)⟩
  obtain ⟨g₀, i0, d0⟩ := L.left.1.1.old.old.deep
  have up : h + 1 / 2 < (plc r α c t l').2 := by linarith [near g₀ i0]
  refine ⟨up, fun j hj => ⟨near j hj, fun h1 => ?_, fun h1 => ⟨fun ow => ?_, ?_⟩⟩⟩
  · by_contra h2
    have h2 := not_le.1 h2
    exact L.2 ⟨f, g, h, j, W, hj, .inr (.inl ⟨h2.trans_le (sink j hj), h2, .inr ⟨up, h1⟩⟩)⟩
  · by_contra h2
    exact L.2 ⟨f, g, h, j, W, hj, .inr (.inr (.inr ⟨ow, h1, (sink j hj).trans_lt h1, .inr (by linarith : h < _).ne', h2⟩))⟩
  · by_contra h2
    obtain ⟨h2, h3⟩ := not_or.1 h2
    push Not at h3
    exact L.2 ⟨f, g, h, j, W, hj, .inr (.inr (.inl ⟨h1, (sink j hj).trans_lt h1, h2, h3⟩))⟩

/-- **A pair on its row in the residual, with `l'` at most `3/4` above it**: `BareCloseOutLeftHeld`, as with twins.  So `l'` has its colour, `l` a smaller one, and a follower of the half of `l'` is exactly `1/4` under it.  Any number of colours. -/
theorem BareCloseOutEightRest.held (L : BareCloseOutEightRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (W : BareCloseOutEightPair r α c b b' l l' f g h t)
    (hX : h = row X (rk (palette w.1.col) (w.1.col f))) (up : (plc r α c t l').2 ≤ h + 3 / 4) : BareCloseOutLeftHeld r α c b' l l' f h t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  obtain ⟨hi, oth⟩ := L.others sink W
  obtain ⟨g₀, i0, d0⟩ := L.left.1.1.old.old.deep
  have n0 := (oth g₀ i0).1
  have rp : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have lo := L.left.1.1.old.old.low
  unfold row at hX
  suffices S : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ (plc r α c t k).2 = h - 1 / 4 ∧ (tgt r α c t k).2 ≤ h - 1 / 4 ∧ (w.1.col k = w.1.col f ∨ r.Looks t k) by
    obtain ⟨k, hk, ow, pk, S⟩ := S
    have hc := ((oth k hk).2.2 (by linarith)).1 ow
    exact ⟨hc.1, hc.2, ⟨hi, up⟩, k, hk, ow, pk, S⟩
  obtain ⟨i, hl, κ, h1, h2, h3⟩ := bareCloseOutLeft_seat O n8 ht home home' R
  rcases h3 with h3 | ⟨d, h3⟩ | h3 | ⟨k, hk, k1, k2, k3, k4⟩
  · linarith
  · unfold row at h3
    exact (bareCloseOutLeft_nat (d := d) (d' := rk (palette w.1.col) (w.1.col f)) (by linarith) (by linarith)).elim
  · have := h3 g₀ i0.foll
    unfold row at this
    exact (bareCloseOutLeft_nat (d := rk (palette w.1.col) (w.1.col f)) (d' := rk (palette w.1.col) (κ g₀)) (by linarith) (by linarith)).elim
  · have ik := inner_of tm hk
    have nk := (oth k ik).1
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
        · exact nr W.mem W.own' W.hue.symm fun h => W.ne (hfi.trans h.symm)
        · exact nr W.free.1 W.own rfl hfi
    · exfalso
      have gp := SevenLastBareAstray.bare_rank_gap (h2 k hk) (mem_palette w.1.col f) hd
      have p1 : (plc r α c t k).2 ≤ X - ((rk (palette w.1.col) (κ k) : ℝ) + 1 / 2) + 1 / 4 := by
        by_cases ow : Own b' (plc r α c t k).1
        · rw [k1 ow]; linarith
        · rw [k2 ow]
      rcases le_abs.1 gp with gp | gp <;> linarith

/-- **In the residual no pair of the first colour is on its row**, any number of colours: `l` would have a smaller colour than the first. -/
theorem BareCloseOutEightRest.second (L : BareCloseOutEightRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (W : BareCloseOutEightPair r α c b b' l l' f g h t)
    (hX : h = row X (rk (palette w.1.col) (w.1.col f))) : 2 ≤ rk (palette w.1.col) (w.1.col f) := by
  by_contra h1
  have r1 : rk (palette w.1.col) (w.1.col f) = 1 := by have := rk_pos (mem_palette w.1.col f); omega
  have lo := L.left.1.1.old.old.low
  have hh := hX
  unfold row at hh
  rw [r1] at hh
  push_cast at hh
  have B := L.held O n8 ht home home' R sink W hX (by linarith)
  have h2 := rk_lt (mem_palette w.1.col f) B.first
  have h3 := rk_pos (mem_palette w.1.col l)
  omega

/-- All columns are between the two bases: of two robots the one that is farther from one base is nearer to the other. -/
theorem bareCloseOutEight_flip {n : ℕ} {β β' u v : ℝ} (ho : ¬ Odd n) (hb : Base n β) (hb' : Base n β') (ne : β ≠ β') (hu : OnCol n u) (hv : OnCol n v) (h : |v - β'| < |u - β'|) : |u - β| < |v - β| := by
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs hu)
  obtain ⟨v1, v2⟩ := abs_le.1 (onCol_abs hv)
  rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb' with rfl | rfl
  · exact absurd rfl ne
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · exact absurd rfl ne

/-- **The colour of `l'` if it is more than `3/4` above two followers `f`, `g` of one colour that are exactly on their row**, `f` free and `g` nearer to the base of `l'`: it is their colour, for else `g` is free too, against `OutLeft.few`.  Any number of colours. -/
theorem BareCloseOutEightRest.colour (L : BareCloseOutEightRest r α c b b' l l' X t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (F : Free (plc r α c t) w.1.col b b' l l' f) (gi : Inner w.1.n (plc r α c t g).1)
    (hc : w.1.col f = w.1.col g) (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|) (yf : gap w.1.col (plc r α c t) X f = 0) (yg : gap w.1.col (plc r α c t) X g = 0)
    (up : row X (rk (palette w.1.col) (w.1.col f)) + 3 / 4 < (plc r α c t l').2) : w.1.col l' = w.1.col f := by
  by_contra no
  have fr : Free (plc r α c t) w.1.col b b' l l' g := by
    refine ⟨gi, fun h => ?_, fun h => no (h.1.symm.trans hc.symm)⟩
    obtain ⟨q, q1, q2, q3⟩ := bareCloseOutEight_closer D F (D.lead t) (hc.trans h.1)
    have h1 := bareCloseOutEight_flip D.even (D.lead t).1 (D.lead' t).1 D.ne (tm.onCol F.1.foll) (tm.onCol gi.foll) nr
    linarith [h.2 q q1 q2]
  refine L.left.1.1.old.old.few ⟨f, g, fun h => by rw [h] at nr; exact lt_irrefl _ nr, ?_⟩
  rintro j (rfl | rfl)
  · exact ⟨⟨F, yf⟩, .inr up⟩
  · exact ⟨⟨fr, yg⟩, .inr (by unfold rowOf; rw [← hc]; exact up)⟩

/-- **A pair of the second colour at `X - 5/2`, what is left of it**: `l'` has its colour; and `BareCloseOutLeftHeld`, or `l'` is more than `3/4` above it.  A condition on one state. -/
def BareCloseOutEightSecond (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  rk (palette w.1.col) (w.1.col f) = 2 ∧ BareCloseOutEightPair r α c b b' l l' f g (X - 5 / 2) t ∧ w.1.col l' = w.1.col f ∧ (BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t ∨ X - 7 / 4 < (plc r α c t l').2)

/-- **Two followers `f`, `g` of the half of `l'`, of one colour and both exactly on their row**, `g` nearer to the base of `l'`, two colours, in the residual at the first last step.  Then `f` rests; and `f` is the closest follower to the base of `l`
with the colour of `l`; or the target of `g` is more than `1/4` under the row; or they are `BareCloseOutEightSecond`, a pair of the second colour, which `l'` has too. -/
theorem BareCloseOutEightRest.two (L : BareCloseOutEightRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (hc : w.1.col f = w.1.col g)
    (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|) (yf : gap w.1.col (plc r α c t) X f = 0) (yg : gap w.1.col (plc r α c t) X g = 0) :
    (tgt r α c t f).2 = (plc r α c t f).2 ∧ (Nearest (plc r α c t) w.1.col b l f ∨ gap w.1.col (tgt r α c t) X g < -(1 / 4) ∨
      BareCloseOutEightSecond r α c b b' l l' f g X t) := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have tT := epochs_le hE
  have sink := (P.loose t P.le le_rfl).sink
  have fi := inner_of tm (mem_half.1 hf).1
  have gi := inner_of tm (mem_half.1 hg).1
  have lo := L.left.1.1.old.old.low
  have rank : rk (palette w.1.col) (w.1.col f) = 1 ∨ rk (palette w.1.col) (w.1.col f) = 2 := by
    have h1 := rk_pos (mem_palette w.1.col f)
    have h2 := rk_le (palette w.1.col) (w.1.col f)
    omega
  have ef : (plc r α c t f).2 = row X (rk (palette w.1.col) (w.1.col f)) := sub_eq_zero.1 yf
  have eg : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col f)) := by rw [hc]; exact sub_eq_zero.1 yg
  have rest : (tgt r α c t f).2 = (plc r α c t f).2 := by
    rcases rank with h1 | h1
    · refine bareCloseOut_rests P O n8 hH hN hE hf hg nr ?_
      rw [eg, h1]; unfold row; push_cast; linarith
    · have h2 := SevenLastBareCloseJoin.bareCloseJoin_aim (X := X) P O n8 hH hN hE hf hg nr (by rw [h1, card]) (sub_eq_zero.1 yf).ge (sub_eq_zero.1 yg).ge
      exact le_antisymm (sink f fi) (by rw [ef]; exact h2)
  refine ⟨rest, ?_⟩
  by_cases nb : Nearest (plc r α c t) w.1.col b l f
  · exact .inl nb
  by_cases ag : gap w.1.col (tgt r α c t) X g < -(1 / 4)
  · exact .inr (.inl ag)
  right; right
  have fg : f ≠ g := fun h => by rw [h] at nr; exact lt_irrefl _ nr
  have W : BareCloseOutEightPair r α c b b' l l' f g (row X (rk (palette w.1.col) (w.1.col f))) t := by
    refine ⟨fg, ⟨fi, nb, fun h => ?_⟩, gi, (mem_half.1 hf).2, (mem_half.1 hg).2, hc, ⟨ef, rest.trans ef⟩, by rw [eg, sub_self, abs_zero]; norm_num, ?_⟩
    · exact absurd (h.2 g gi (hc.symm.trans h.1)) (not_le.2 nr)
    · have h1 := sink g gi
      have h2 := not_lt.1 ag
      unfold gap rowOf at h2
      rw [← hc] at h2
      rw [eg] at h1
      exact abs_le.2 ⟨h2, by linarith⟩
  have r2 : rk (palette w.1.col) (w.1.col f) = 2 := by
    have := L.second O n8 tT home home' R sink W rfl
    omega
  have eX : row X (rk (palette w.1.col) (w.1.col f)) = X - 5 / 2 := by rw [r2]; unfold row; push_cast; ring
  have B := L.held O n8 tT home home' R sink W rfl
  have C := L.colour D tm W.free gi hc nr yf yg
  rw [eX] at W B C
  rcases le_or_gt (plc r α c t l').2 (X - 5 / 2 + 3 / 4) with h | h
  · exact ⟨r2, W, (B h).second, .inl (B h)⟩
  · exact ⟨r2, W, C h, .inr (by linarith)⟩

/-- Among three followers of the half of `l'` two have one colour, if there are two colours. -/
theorem bareCloseOutEight_pick (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (card : (palette w.1.col).card = 2) {A : Finset (Fin w.1.n)} (hA : A ⊆ halfOf (plc r α c t) b') (h3 : 3 ≤ A.card) :
    ∃ f ∈ A, ∃ g ∈ A, w.1.col f = w.1.col g ∧ |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'| := by
  obtain ⟨f, hf, g, hg, fg, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := A) (t := palette w.1.col) (by omega) (f := w.1.col) fun j _ => mem_palette w.1.col j
  rcases lt_trichotomy |(plc r α c t g).1 - b'| |(plc r α c t f).1 - b'| with h | h | h
  · exact ⟨f, hf, g, hg, hc, h⟩
  · exact absurd ((SevenLooseCut.fan_of tm D.even (by omega) (D.lead' t).1 D.b0').key f (hA hf) g (hA hg) h.symm) fg
  · exact ⟨g, hg, f, hf, hc.symm, h⟩

/-- **Every even `n ≥ 8`, two colours, the residual at the first last step**: the half of `l'` has two followers `f`, `g` of one colour, `g` nearer to the base of `l'`, and one of them is off its row under `X`; or the three cases of
`BareCloseOutEightRest.two`. -/
theorem BareCloseOutEightRest.eight (L : BareCloseOutEightRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    ∃ f ∈ halfOf (plc r α c t) b', ∃ g ∈ halfOf (plc r α c t) b', w.1.col f = w.1.col g ∧ |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'| ∧
      ((gap w.1.col (plc r α c t) X f ≠ 0 ∨ gap w.1.col (plc r α c t) X g ≠ 0) ∨
        ((tgt r α c t f).2 = (plc r α c t f).2 ∧ (Nearest (plc r α c t) w.1.col b l f ∨ gap w.1.col (tgt r α c t) X g < -(1 / 4) ∨
          BareCloseOutEightSecond r α c b b' l l' f g X t))) := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  obtain ⟨f, hf, g, hg, hc, nr⟩ := bareCloseOutEight_pick D n8 tm card subset_rfl (bareCloseOut_half tm D.even (k := 3) (by omega) (D.lead' t).1)
  refine ⟨f, hf, g, hg, hc, nr, ?_⟩
  by_cases yf : gap w.1.col (plc r α c t) X f = 0
  · by_cases yg : gap w.1.col (plc r α c t) X g = 0
    · exact .inr (L.two P O n8 hH hN hE card home home' R hf hg hc nr yf yg)
    · exact .inl (.inr yg)
  · exact .inl (.inl yf)

/-- **With fourteen robots or more**, two colours, in the residual at the first last step: the half of `l'` has two free followers `f`, `g` of one colour, both exactly on their row under `X`, `g` nearer to the base of `l'`.  `f` rests; and the target of `g`
is more than `1/4` under the row, or they are `BareCloseOutEightSecond`, a pair of the second colour, which `l'` has too. -/
theorem BareCloseOutEightRest.fourteen (L : BareCloseOutEightRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n14 : 14 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    ∃ f g, OnRow r α c b b' l l' X t f ∧ OnRow r α c b b' l l' X t g ∧ Own b' (plc r α c t f).1 ∧ Own b' (plc r α c t g).1 ∧ w.1.col f = w.1.col g ∧ |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'| ∧
      (tgt r α c t f).2 = (plc r α c t f).2 ∧ (gap w.1.col (tgt r α c t) X g < -(1 / 4) ∨
        BareCloseOutEightSecond r α c b b' l l' f g X t) := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.filter (OnRow r α c b b' l l' X t) := ⟨_, rfl⟩
  have c0 : w.1.n ≤ A.card + 5 := by rw [hA]; exact SevenLastHomeJoin.many_on D home home' R
  have on : ∀ {j}, j ∈ A → OnRow r α c b b' l l' X t j := fun h => by rw [hA] at h; exact (Finset.mem_filter.1 h).2
  have three : 3 ≤ (A ∩ halfOf (plc r α c t) b').card := by
    obtain ⟨m, hm⟩ : ∃ m, w.1.n = 2 * m := (Nat.not_odd_iff_even.1 D.even).imp fun m h => by omega
    have h1 : m - 1 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
    have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun j h2 h3 =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 h2).2 (mem_half.1 h3).2)
    have ll : l ≠ l' := fun h => D.ne (by rw [← home, ← home', h])
    have sub : halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b' ⊆ Finset.univ \ {l, l'} := fun j hj => by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have fj : Foll w.1.n (plc r α c t j).1 := (Finset.mem_union.1 hj).elim (fun h => (mem_half.1 h).1) fun h => (mem_half.1 h).1
      rcases Finset.mem_insert.1 h with h | h
      · exact SevenLooseHalt.ne_of tm fj (D.lead t) h
      · exact SevenLooseHalt.ne_of tm fj (D.lead' t) (Finset.mem_singleton.1 h)
    have h2 := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair ll] at h2
    have cov : A ⊆ (A ∩ halfOf (plc r α c t) b') ∪ halfOf (plc r α c t) b := fun j hj => by
      rcases SevenLastCaseOne.half_own D (plc r α c t j).1 with h | h
      · exact Finset.mem_union_right _ (mem_half.2 ⟨(on hj).1.1.foll, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hj, mem_half.2 ⟨(on hj).1.1.foll, h⟩⟩)
    have h3 := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨f, hf, g, hg, hc, nr⟩ := bareCloseOutEight_pick D (by omega) tm card Finset.inter_subset_right three
  obtain ⟨f1, f2⟩ := Finset.mem_inter.1 hf
  obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hg
  obtain ⟨h1, h2⟩ := L.two P O (by omega) hH hN hE card home home' R f2 g2 hc nr (on f1).2 (on g1).2
  exact ⟨f, g, on f1, on g1, (mem_half.1 f2).2, (mem_half.1 g2).2, hc, nr, h1, h2.resolve_left (on f1).1.2.1⟩

/-! ## 4. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutEightRest` for one of the leaders at the first last step `t`. -/
def BareCloseOutEightClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutEightRest r α c b b' l l' X t ∨ BareCloseOutEightRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOutSixteenLeftClose`. -/
theorem BareCloseOutEightClose.old (h : BareCloseOutEightClose r α c b b' l l' s T₁) : BareCloseOutSixteenLeftClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => h.1) fun h => h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutEightClose`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseOutSixteenLeftClose`. -/
theorem over_or_bareCloseOutEightClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightClose r α c b b' l l' s T₁ := by
  rcases over_or_bareCloseOutSixteenLeftClose D n8 hF hH hN hJ card h hE with hO | ⟨s₀, t, tT, S, A, X, R, h⟩
  · exact .inl hO
  unfold bareCloseOutEpochs at hE
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · by_cases Q : BareCloseOutEightStuck r α c b b' l l' t
    · exact .inl (over_of_bareCloseOutEightStuck D n8 hF hH hN hJ card home home' h.1.1.1.1.1.old.old.out Q E)
    · exact .inr ⟨s₀, t, tT, S, A, X, R, .inl ⟨h, Q⟩⟩
  · by_cases Q : BareCloseOutEightStuck r α c b' b l' l t
    · exact .inl (over_of_bareCloseOutEightStuck D.symm n8 hF hH.symm hN hJ card home' home h.1.1.1.1.1.old.old.out Q E)
    · exact .inr ⟨s₀, t, tT, S, A, X, R, .inr ⟨h, Q⟩⟩

end SevenLastBareCloseOutEight
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
