module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInCrestEight
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutBack

@[expose] public section

/-!
# Even teams, two colours: the residuals `BareOut` and `BareIn`

Split off from `SevenLastBareAstray.lean` (hub task 7987) in hub task 8010, with no change of a name, a statement or a proof, so that later files can use the residuals without the large import closure of that file.  Our own seventh revision
(`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row
is booked.

At the first last step `t` after a rest both leaders are exactly on their base columns, and the target of a leader `l'` is off its column.

1. `OutFar` (the target is outside): over in time if two followers are `BareApart` (`over_of_bareApart`); else `BareOut` is left (`over_or_bareOut`).
2. `InLess` (the target is strictly inside): over in time for even `n ≥ 10` (`over_of_bareInLess`); for `n = 8` `BareIn` is left (`over_or_bareIn`).
3. `BareClose` is the state at `t` with one of these two residuals for one of the leaders.  How a run gets there, and why result 1 holds, is said in `SevenLastBareAstray.lean`.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Two* is `card` (exactly two colours).  *Bounds* are `hF` (frame), `hH : Low`, `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first`
(no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Side* is `o` (`l'` is not inside at `t`).  *Out* is `o'` or `out'` (the target of `l'` is outside at `t`).
*Pair* is `A : BareApart` at `t`.  `hE` is the number of epochs named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `BareApart.no_home` | *Pair* | PROVED, one state |
| `bare_look` | *Open*, `nh` (no homecoming at `t`), *Side*, `hj` (`j` is a follower), `hl` (it looks) | PROVED, one look |
| `bare_rank_gap` | `ha`, `ha'` (two colours of the palette), `h` (they differ) | PROVED |
| `bare_other_hue` | *Two*, `ha` (`a` in the palette), `h`, `h'` (`f` has neither the colour of `g` nor `a`) | PROVED |
| `BareApart.seen` | *Pair*, *Duo*, `V` (a view of `g`) | PROVED, one view |
| `BareApart.keeps` | *Pair*, *Open*, *Two*, *Side*, `hl` (`f` looks) | PROVED, one look |
| `BareApart.away` | *Pair*, *Open*, *Side*, `hl` (`g` looks); any colours | PROVED, one look |
| `BareApart.next`; `BareApart.lasts` | *Pair*, *Open* (`lasts`: no `ht`), *Two*, *Side*, *Out* | PROVED, one event; for all times up to `T` |
| **`over_of_bareApart`** | *Duo*, *Eight*, *Bounds*, *Two*, *Home*, *Out*, *Pair*, `hE`; not *Rooted*, no last step at `t` | PROVED, over time; `SevenLastHomeOutBack.outEpochs` |
| `BareOut.far` | `h : BareOut` | PROVED: containment in `OutFar` |
| **`BareOut.above`** | `h : BareOut`, `sink` (no target of a follower above its place), `hf : OnRow` for `f`, `own` (`f` in the half of `l'`), `rest` (its target at its height), `hg` (`g` a follower), `lt` (the rank of `g` is higher) | PROVED, one state |
| **`over_or_bareOut`** | *Duo*, *Eight*, *Bounds*, *Two*, *Rooted*, `hE`, *Home*, *Read*, `h : OutFar` | PROVED, over time; `lateEpochs`; `BareOut` is OPEN |
| `over_or_bareIn` | *Duo*, *Eight*, *Bounds*, *Two*, *Rooted*, `hE`, *Home*, *Read*, `h : InLess` | PROVED, over time, from accepted steps; `crestEpochs`; `BareIn` is OPEN |
| **`over_of_bareInLess`** | the same with `n10 : 10 ≤ n` for *Eight* | PROVED, over time; `crestEpochs` |
| `BareHome.out` | `h : BareHome`, `n10 : 10 ≤ n` | PROVED: only `BareOut` is left |
| `BareApart`, `BareOut`, `BareIn`, `BareHome`, `BareClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`BareOut`**, every even `n ≥ 8`, and **`BareIn`**, `n = 8`, are OPEN; `SevenLastBareCloseJoin.lean` makes both smaller.  Whether a run reaches them is not known.
* If the targets of both leaders are off their base columns, `BareClose` is stated for one of them only.
* **Three or more colours**: `BareApart.keeps` needs two, and so do all theorems that use it.
* The way from a start to `BareClose` (`SevenLastBareAstray.lean`); a start that is not `RestRooted`; a start with a leader outside.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.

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

namespace SevenLastBareAstray

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeJoin (OutLeft Foreign OnRow)
open SevenLastHomeRest (Crest)
open SevenLastHomeOutRest (OutFar)
open SevenLastHomeOutBack (OutCalled lateEpochs)
open SevenLastHomeInRest (InLess Kept)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInCrestEight (InCrestEight Stray)
open SevenLastJoined (Stop Astray)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j : Fin w.1.n} {s t σ T T₁ N J : ℕ} {H X : ℝ}

/-! ## 1. Two followers that never meet -/

/-- **Two followers of different colours that stay apart**: `f` is free (the closest one of the colour of no leader), in the half of `l'`, and has its target at its own height; `g` has place and target `3/4` or more
below `f`, or it is in the half of `l'` too and has them `3/4` or more above `f`.  A condition on places and targets at one time. -/
structure BareApart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) (f g : Fin w.1.n) : Prop where
  free : Free (plc r α c t) w.1.col b b' l l' f
  own : Own b' (plc r α c t f).1
  rest : (tgt r α c t f).2 = (plc r α c t f).2
  mem : Inner w.1.n (plc r α c t g).1
  hue : w.1.col g ≠ w.1.col f
  far : ((plc r α c t g).2 ≤ (plc r α c t f).2 - 3 / 4 ∧ (tgt r α c t g).2 ≤ (plc r α c t f).2 - 3 / 4) ∨
    (Own b' (plc r α c t g).1 ∧ (plc r α c t f).2 + 3 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t f).2 + 3 / 4 ≤ (tgt r α c t g).2)

/-- Two followers at different heights: no homecoming. -/
theorem BareApart.no_home (A : BareApart r α c b b' l l' t f g) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have h1 := hH.1 f A.free.1
  have h2 := hH.1 g A.mem
  rcases A.far with ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith

/-- **One look of a follower while `l'` is not inside and there is no homecoming**: it stays; or it reads a final phase, with both leaders on their base columns; or it obeys a signal of `l`, so it is not in the half of `l'` and does not go up. -/
theorem bare_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (nh : ¬ ∃ H, HomeX (plc r α c t) H) (o : 0 ≤ offs b' (plc r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) (hl : r.Looks t j) :
    tgt r α c (t + 1) j = plc r α c t j ∨
      (∃ a X, Views w.1.col (plc r α c t) j a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧ |s| ≤ 1 / 4 ∧
        (s ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∀ k, k ≠ j → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β|)) ∨
      (¬ Own b' (plc r α c t j).1 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) nh hj.foll hT with h | home | ⟨β, p, hp, hown, Ξ, k, k1, k2, hs, -, -, -, h2⟩
  · exact .inl h
  · exact (SevenLastFalls.look_read tm D.even hj.foll hT home).imp id .inl
  · refine .inr (.inr ⟨fun ho => ?_, h2⟩)
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hj.foll) hown ho
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    exact SevenMixed.sig_off hp.1 (tm.onCol hj.foll) hown hj.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')

/-- Two different colours have ranks at distance `1` or more. -/
theorem bare_rank_gap {a a' : Fin w.1.m} (ha : a ∈ palette w.1.col) (ha' : a' ∈ palette w.1.col) (h : a ≠ a') : (1 : ℝ) ≤ |(rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) a'| := by
  by_contra h1
  exact h (SevenLastFalls.rk_close ha ha' (not_le.1 h1))

/-- With two colours a colour other than the one of `f` is the one of `g`. -/
theorem bare_other_hue (card : (palette w.1.col).card = 2) {a : Fin w.1.m} (ha : a ∈ palette w.1.col) (h : w.1.col g ≠ w.1.col f) (h' : a ≠ w.1.col f) : a = w.1.col g := by
  by_contra h1
  have := Finset.two_lt_card.2 ⟨a, ha, w.1.col g, mem_palette _ _, w.1.col f, mem_palette _ _, h1, h', h⟩
  omega

/-- A free follower is seen exactly on its row by a follower of another colour, whatever that one takes for its own colour. -/
theorem BareApart.seen (A : BareApart r α c b b' l l' t f g) (D : Duo r α c e b b' l l') {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) g a X) : gap w.1.col (plc r α c t) X f = 0 := by
  have fg : f ≠ g := fun h => A.hue (by rw [h])
  by_contra h0
  obtain ⟨β, p, hp, hc, -, cl, -⟩ := (V.others f fg A.free.1.foll).2 h0
  have near : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col p → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := fun k hk hkc =>
    cl k (fun h => A.hue (by rw [← h, hkc, hc])) hk.foll (hkc.trans hc)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [A.free.2.1 ⟨hc.symm, near⟩, A.free.2.2 ⟨hc.symm, near⟩]

/-- **The free follower keeps its height when it looks**, two colours. -/
theorem BareApart.keeps (A : BareApart r α c b b' l l' t f g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := by
  have D := O.duo
  rcases bare_look O ht A.no_home o A.free.1 hl with h | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩ | ⟨h, -⟩
  · rw [h]
  · by_cases ha : a = w.1.col f
    · subst ha
      have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col f ∧ ∀ k, k ≠ f → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
        rintro ⟨β, p, hp, hc, cl⟩
        have near : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col p → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := fun k hk hkc => by
          by_cases hkf : k = f
          · rw [hkf]
          · exact cl k hkf hk.foll (hkc.trans hc)
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [A.free.2.1 ⟨hc.symm, near⟩, A.free.2.2 ⟨hc.symm, near⟩]
      have h1 : (plc r α c t f).2 - row X (rk (palette w.1.col) (w.1.col f)) = 0 := by
        by_contra h0
        obtain ⟨β, p, hp, hc, -, cl⟩ := V.own.2 h0
        exact no ⟨β, p, hp, hc, cl⟩
      have h2 : s = 0 := by
        by_contra h0
        exact no (hs' h0)
      rw [hz, h2, add_zero, show row X (rk (palette w.1.col) (w.1.col f)) - (plc r α c t f).2 = 0 by linarith, mul_zero, add_zero]
    · exfalso
      obtain rfl := bare_other_hue card V.mem A.hue ha
      have h1 := abs_le.1 V.own.1
      have h2 : |(plc r α c t g).2 - row X (rk (palette w.1.col) (w.1.col g))| ≤ 1 / 4 := (V.others g (fun h => A.hue (by rw [h])) A.mem.foll).1
      have h2 := abs_le.1 h2
      rcases A.far with ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · exact absurd A.own h

/-- **The other follower stays `3/4` away when it looks**, any colours. -/
theorem BareApart.away (A : BareApart r α c b b' l l' t f g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t g) :
    ((plc r α c t g).2 ≤ (plc r α c t f).2 - 3 / 4 ∧ (tgt r α c (t + 1) g).2 ≤ (plc r α c t f).2 - 3 / 4) ∨
      (Own b' (plc r α c t g).1 ∧ (plc r α c t f).2 + 3 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t f).2 + 3 / 4 ≤ (tgt r α c (t + 1) g).2) := by
  have D := O.duo
  rcases bare_look O ht A.no_home o A.mem hl with h | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨h, h'⟩
  · rw [h]
    exact A.far.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.2.1, h.2.1⟩
  · have hf : (plc r α c t f).2 = X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := sub_eq_zero.1 (A.seen D V)
    have h1 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
    have hz : (tgt r α c (t + 1) g).2 = (plc r α c t g).2 + β * (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s - (plc r α c t g).2) := hz
    obtain ⟨h1, h2⟩ := abs_le.1 h1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    have ne : a ≠ w.1.col f := fun h => by
      rw [h] at h1 h2
      rcases A.far with ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith
    have k := bare_rank_gap V.mem (mem_palette w.1.col f) ne
    have c1 := sub_nonneg.2 b1
    rcases A.far with ⟨h, -⟩ | ⟨ho, h, -⟩
    · have k : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by
        rcases le_abs.1 k with k | k <;> linarith
      refine .inl ⟨h, ?_⟩
      rw [hz]
      have k1 : X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s ≤ (plc r α c t f).2 - 3 / 4 := by linarith
      nlinarith [mul_nonneg b0 (sub_nonneg.2 k1), mul_nonneg c1 (sub_nonneg.2 h)]
    · have k : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by
        rcases le_abs.1 k with k | k <;> linarith
      refine .inr ⟨ho, h, ?_⟩
      rw [hz]
      have k1 : (plc r α c t f).2 + 3 / 4 ≤ X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s := by linarith
      nlinarith [mul_nonneg b0 (sub_nonneg.2 k1), mul_nonneg c1 (sub_nonneg.2 h)]
  · rcases A.far with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact .inl ⟨h1, h'.trans h1⟩
    · exact absurd h1 h

/-- **One event**: `BareApart` lasts, and `l'` stays on its way out, two colours. -/
theorem BareApart.next (A : BareApart r α c b b' l l' t f g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    BareApart r α c b b' l l' (t + 1) f g ∧ 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  -- the free follower
  have F : (plc r α c (t + 1) f).2 = (plc r α c t f).2 ∧ (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := by
    rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      exact ⟨by show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [A.rest]; ring, A.rest⟩
    · rw [e1]; exact ⟨rfl, A.keeps O ht card o hl⟩
  have cf := D.column (t + 1) A.free.1
  have cg := D.column (t + 1) A.mem
  have hf := D.inner (t + 1) A.free.1
  refine ⟨⟨⟨hf, fun h => A.free.2.1 ((SevenLastHomeWide.same D t (t + 1)).nearest A.free.1 h), fun h => A.free.2.2 ((SevenLastHomeWide.same D t (t + 1)).nearest A.free.1 h)⟩,
    by rw [cf]; exact A.own, F.2.trans F.1.symm, D.inner (t + 1) A.mem, A.hue, ?_⟩, ?_⟩
  · rw [F.1, cg]
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      have c1 := sub_nonneg.2 b1
      rw [e2, e3]
      rcases A.far with ⟨h1, h2⟩ | ⟨ho, h1, h2⟩
      · exact .inl ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg c1 (sub_nonneg.2 h1)], h2⟩
      · exact .inr ⟨ho, by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg c1 (sub_nonneg.2 h1)], h2⟩
    · rw [e1]; exact A.away O ht o hl
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, o'⟩
      show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 o'.le, mul_nonneg (sub_nonneg.2 b1) o]
    · rw [e1]
      rw [e0] at o'
      exact ⟨o, (lt_min (by norm_num) o').trans_le (D.bad_mono hl ⟨A.no_home, SevenMixed.out_not_snd (D.lead' t) o' D.b0' l'⟩).1⟩

/-- **`BareApart` lasts as long as the run is open**, so there is no homecoming any more; two colours, `l'` not inside, its target outside. -/
theorem BareApart.lasts (A : BareApart r α c b b' l l' t f g) (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    ∀ σ, t ≤ σ → σ ≤ T → BareApart r α c b b' l l' σ f g ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨A, o, o'⟩
  | succ σ hσ ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    exact h1.next O (by omega) card h2 h3

/-- **The target of `l'` outside, both leaders home, and two followers `BareApart`: over in time**, two colours, even `n ≥ 8`, from the state at `t` only (`t` need not be a last step). -/
theorem over_of_bareApart (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (A : BareApart r α c b b' l l' t f g)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (A.lasts O card (by rw [home', offs_base D.b0']) out' σ s1 s2).1.no_home ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 2. The smaller residuals -/

/-- **What is left with the target of `l'` outside, two colours**: `OutCalled`, and no two followers are `BareApart` at `t`. -/
def BareOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  OutCalled r α c b b' l l' X t T ∧ ¬ ∃ f g, BareApart r α c b b' l l' t f g

/-- It is part of `OutFar`. -/
theorem BareOut.far (h : BareOut r α c b b' l l' X t T) : OutFar r α c b b' l l' X t := h.1.old.old

/-- **What `BareOut` says of the rows**: if no target of a follower is above its place, and a free follower `f` of the half of `l'` rests exactly on its row under `X`, then each follower whose colour has a higher rank is
more than `1/4` above its own row under `X`. -/
theorem BareOut.above (h : BareOut r α c b b' l l' X t T) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (hf : OnRow r α c b b' l l' X t f)
    (own : Own b' (plc r α c t f).1) (rest : (tgt r α c t f).2 = (plc r α c t f).2) (hg : Inner w.1.n (plc r α c t g).1) (lt : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col g)) :
    1 / 4 < gap w.1.col (plc r α c t) X g := by
  by_contra h1
  have h1 : (plc r α c t g).2 - (X - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2)) ≤ 1 / 4 := not_lt.1 h1
  have h2 : (plc r α c t f).2 - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = 0 := hf.2
  have h3 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast lt
  have h4 : (plc r α c t g).2 ≤ (plc r α c t f).2 - 3 / 4 := by linarith
  exact h.2 ⟨f, g, hf.1, own, rest, hg, fun h => by rw [h] at lt; exact lt_irrefl _ lt, .inl ⟨h4, (sink g hg).trans h4⟩⟩

/-- **`OutFar` at the first last step: over in time or `BareOut`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareOut (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutFar r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ BareOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine (SevenLastHomeOutBack.over_or_outCalled D n8 hF hH hN hJ K st first hE home home' R h.old).imp id fun k => ⟨k, ?_⟩
  rintro ⟨f, g, A⟩
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, -, h4⟩ := k.back
  refine (A.lasts O card (by rw [home', offs_base D.b0']) h.old.out σ (by omega) h3).1.no_home ?_
  rcases h4 with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
  exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-- **What is left with the target of `l'` strictly inside, two colours**: eight robots, and a follower that is called takes a foreign colour for its own, with `Kept`, `Crest` and `Stray` of the accepted files. -/
structure BareIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InLess r α c b b' l l' X t
  eight : w.1.n = 8
  foreign : Foreign r α c X t
  kept : Kept r α c b b' l l' X t
  crest : Crest r α c b' l' X t
  stray : Stray r α c b b' l l' X t

/-- **`InLess` at the first last step: over in time or `BareIn`**, two colours, even `n ≥ 8`.  The accepted steps of the chain, one after the other. -/
theorem over_or_bareIn (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InLess r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ BareIn r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInLess.over_or_inCrest D n8 hF hH hN hJ K st first hE home home' R h with h1 | h1
  · exact .inl h1
  rcases SevenLastHomeInCrest.over_or_inFlat D n8 hF hH hN K st first E1 home home' R h1 with h2 | h2
  · exact .inl h2
  rcases SevenLastHomeInFlat.over_or_inFew D n8 hF hH hN hJ K st first hE home home' R h2 with h3 | h3
  · exact .inl h3
  rcases SevenLastHomeInFew.over_or_inRare D n8 hF hH hN hJ K st first hE home home' R h3 with h4 | h4
  · exact .inl h4
  rcases SevenLastHomeInRare.over_or_inTop D n8 hF hH hN hJ K st first hE home home' R h4 with h5 | h5
  · exact .inl h5
  rcases SevenLastHomeInTop.over_or_inPerch D n8 hF hH hN K st first E1 home home' R h5 with h6 | h6
  · exact .inl h6
  rcases SevenLastHomeInKept.over_or_inKept D n8 hF hH hN hJ K st first hE home home' h6 with h7 | h7
  · exact .inl h7
  rcases SevenLastHomeInForeign.over_or_inEight D n8 hF hH hN K st first E1 home home' h7 with h8 | h8
  · exact .inl h8
  refine (SevenLastHomeInCrestEight.over_or_inCrestEight D n8 hF hH hN hJ K st first hE home home' R h8).imp id fun h9 => ?_
  rcases h9.why with ⟨hf, hC, hS⟩ | ⟨-, h3, -⟩
  · rcases h8.why with ⟨-, hk, -⟩ | ⟨own, -⟩
    · exact ⟨h, h8.eight, hf, hk, hC, hS⟩
    · exact absurd hf own
  · omega

/-- **`InLess` is over in time for every even `n ≥ 10`**, two colours: this half of `BareAstray` is closed there. -/
theorem over_of_bareInLess (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InLess r α c b b' l l' X t) : ∃ v ≤ T, Over r α c v :=
  (over_or_bareIn D (by omega) hF hH hN hJ card K st first hE home home' R h).resolve_right fun h => by
    have := h.eight
    omega

/-- The residual at the last step `t` for the leader `l'` whose target is off its base column. -/
def BareHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (BareOut r α c b b' l l' X t T ∨ BareIn r α c b b' l l' X t)

/-- For `n ≥ 10` only `BareOut` is left in it. -/
theorem BareHome.out (h : BareHome r α c b b' l l' t T) (n10 : 10 ≤ w.1.n) : ∃ X, Reads r α c t X ∧ BareOut r α c b b' l l' X t T := by
  obtain ⟨X, R, h | h⟩ := h
  · exact ⟨X, R, h⟩
  · have := h.eight
    omega

/-- **The residual of this file**: `BareAstray` with `BareHome` in place of `HomeSmall`. -/
def BareClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ (BareHome r α c b b' l l' t T ∨ BareHome r α c b' b l' l t T)

end SevenLastBareAstray
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
