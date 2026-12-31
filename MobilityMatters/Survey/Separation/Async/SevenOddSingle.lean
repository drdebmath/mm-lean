module

public import MobilityMatters.Survey.Separation.Async.SevenOddMate

/-!
# Seventh revision, odd teams, two colours: one pending follower, a single follower of the leader's colour

`SevenOddMate` ends a run after one wrong call for two colours, with two cases left open: exactly one follower has the colour of the leader, or `n = 5` and its two
followers of the leader's colour are equally far out.  This file proves the **first case**, for every odd `n ≥ 5`.  The second one stays open.

**Result** (`held_single`): two colours, one follower `a` has a target more than `1/4` below its right row, all others rest, the leader does not have the colour of `a`,
and exactly one follower `h` has the colour of the leader.  Then within fourteen epochs the start is over or all robots rest, near the old row.  There is no alternative in the
conclusion.  `held_pair` puts this together with `SevenOddMate.held_two`: for two colours the exception is left **only** for `n = 5` with two followers of the leader's colour
equally far from the middle column.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is
our seventh revision (`RevisedSeven`), not the program of the paper.  The invariant, the numbers of epochs and the case distinction are ours and are not in the paper.

## Which conditions on the team fail, and what replaces them

`a` has rank `1`, the leader and `h` have rank `2`.  All other followers have rank `1`.  Of `SevenOddMate.Crew`

* `Crew0` holds (`crew_of`): two ranks, some follower of rank `2`, and for all `i`, `a` a third follower that is fixed (`e1`);
* `h2` **fails**: it asks for two followers of rank `2`;
* `e2` **fails for `n = 5`**: it asks for one more fixed follower when a second one is called, and `h` is not fixed.

`SevenOddMate` uses `h2` and `e2` in one place only: every view beside the middle column has the level `v` of the last service (`SevenOddMate.Lev`).  Here `Lev` comes from an
invariant `Ext` (`Ext.lev`), which every event keeps (`Ext.move`, `Ext.foll_look`, `Ext.lead_look`):

* all fixed followers rest on their rows, or `h` rests on its row; **and**
* `a` has left its right row downwards, or the leader has one of the places and targets listed in `Tp`: on a ray of `v`; far from the middle; at the height `v` or below the row
  of `h`; or between.  In between and on the middle column `h` is on its row or has the last signal, and does not move; in between and beside this column the leader goes outwards,
  and `h` rests or its place is below its row (then it may still move).

The reason in words: a view of another level `Ξ` needs all followers but one to be right under `Ξ`.  As long as `a` is on its right row this fixes `v`.  If `a` is lower, then
`h` or a fixed follower is still on its row under `v`.

At the start of this phase one more fact is needed: a leader that rests on the middle column is not on its way down (`Up`, `up_first`).  It holds at the first time at
which the leader is `Served`, not at every such time.

The epochs are those of `SevenOddMate`: six until the leader is served (`SevenOddPending.short`), eight after it (`SevenOddMate.st_short`).

## Status

| statement | status | hypotheses |
|---|---|---|
| `Ext.lev`: all views beside the middle column have the level `v` | PROVED | `Ext`, `SevenOddMate.St0`, `Crew0`, `Fix` (odd `n ≥ 5`, two colours or more, a frame, `l` leads), `One` (`h` is the only follower of rank `2`) |
| `Ext.move`, `Ext.foll_look`, `Ext.lead_look`: one event keeps `Ext` | PROVED | the same; for a move: the target of `a` below its right row; for a *Look*: no complete break |
| `up_first`, `ext_of`: `Ext` holds at the first time with `Served` | PROVED | `Going`, `PeAt` and `Up` at `s`, no earlier time with `PeAt` and `ServedAt`; for `ext_of` also `Crew0` and `One` |
| `pending_single` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target more than `1/4` below its right row, exactly two colours, rank of `a` is `1`, rank of `l` is `2`, `One`, fourteen epochs from `s` |
| `held_single` | PROVED | those of `SevenOddServed.held` (`0 < δ`, admitted run, odd `n ≥ 5`, a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, lowest row `≤` target of `a`, target more than `1/4` below its right row, fourteen epochs from `t₁`), exactly two colours, the leader does not have the colour of `a`, **and** no two different followers have the colour of the leader |
| `held_pair` | PROVED | those of `SevenOddServed.held`, exactly two colours; **an alternative of the conclusion**: `n = 5`, the leader does not have the colour of `a`, two different followers of its colour are equally far out, and at some time `Served` with `a` exactly on its right row |
| `n = 5`, the two followers of the leader's colour equally far out | OPEN | |
| target of `a` at most `1/4` below its right row | not here; PROVED in `SevenOddShort` (`last`, `single`), with more epochs | |
| rule W: after an `Entry`, no state with the leader at home, all followers on their rows, and both followers of one colour with old targets more than `1/4` below | OPEN; searched, see below | |
| three colours or more, the leader of the last rank | OPEN, no attempt here | |
| `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  In `held_single` and `held_pair` the conclusion counts from the time `s` of the frame, and "near the row" is said for a height
`ρ'` with `ρ - 1/4 ≤ ρ' ≤ ρ`.  Nothing here says that a run reaches the hypotheses.

## The case that is left, and the search (evidence, not a proof)

In the open case the argument fails, because a **second wrong call** can come.  Colours of the columns `-2, ..., 2`: `2, 1, 2, 1, 2`.  Let `a` stop exactly `1/4` below its row, while
the two outer followers obey a last signal and also go down by `1/4`.  Now all followers but the other one of rank `1`, `p`, are right under `v - 1/4`.  The leader, on its way down the
middle column, stops at the height `v - 1/4 - sin 36° / 3`, goes outwards, and at the abscissa `cos 36° / 3` it calls `p` for the rank `2`.

C++ port of the rules, long double with the tolerance `1e-11`, **not exact arithmetic**.  Every walk begins at an entry state of a run from idle robots (level row, the leader
between `2/5` and `1/2` on its way to the middle), many walks are continued from stored states of earlier walks; the choices are random and strongly biased, the least move `δ` is not
enforced, and fairness neither.  Last runs, 50 CPU-seconds each; a start is a walk, also a continued one:

| `n`, colours, seed | starts | wrong call | service while it is pending | second wrong call while one is pending |
|---|---|---|---|---|
| 5, 2, 3 | 1100691 | 824024 | 359615 | 35 |
| 5, 2, 4 | 1303770 | 771032 | 387093 | 0 |
| 7, 2, 5 | 477962 | 325583 | 208683 | 0 |

In all 35 cases both called followers have one colour, and the old move has the way `0.6571` left: `3/4` less the dip
`(sin 36° - sin 18°) / 3`, about `0.0929`, at which the followers stopped after rule W; its target is as far below its right row.  The two printed ones are the case above.  No state with **two** targets more than `1/4` below the rows and the leader at home was
seen.  With targets **exactly** `1/4` below (two last signals) such states are common, so the open statement on rule W must exclude them.  A search with few hits says little about
what cannot happen.

Import closure: 124 library modules.
-/
@[expose] public section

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

namespace SevenOddSingle

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out foll_iff sig_facts own_mid offs_mid mix_abs Srv)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Fix rad lead_see way_ray)
open SevenOddPending (Pe Served)
open SevenOddServed (mv_lt)
open SevenOddExact (Go Hm)
open SevenOddMate (Fd Crew0 Lev St St0 mid_good last_place)

/-! ## Two good views of the leader -/

section looks

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {h l q : Fin n} {z : ℝ × ℝ} {v t : ℝ}

/-- **`h` is the only follower of the last rank `2`.** -/
structure One (col : Fin n → Fin m) (l h : Fin n) : Prop where
  hl : h ≠ l
  rh : rr col h = 2
  one : ∀ j, j ≠ l → rr col j = 2 → j = h

/-- **A complete last signal of the only follower of the leader's colour is a good view**, wherever the leader is on the middle column between its row and the level. -/
theorem snd_called (C : Fix col x y e l) (O : One col l h) (hrl : rr col l = 2) (h0 : (x l).1 = 0) (hx : v - 5 / 2 ≤ (x l).2 ∧ (x l).2 ≤ v)
    (hr : ∀ j, j ≠ l → j ≠ h → (x j).2 = v - rr col j - 1 / 2) (hh : (x h).2 = v - 11 / 4) : Snd col x l := by
  have hk : ((rk (palette col) (col l) : ℕ) : ℝ) = 2 := by
    have : rk (palette col) (col l) = 2 := hrl
    rw [this]; norm_num
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have ec : col h = col l := SevenSpanMid.rr_col (O.rh.trans hrl.symm)
  refine SevenOddPattern.snd_of C.ho C.hn C.tw C.hc C.hl (M := v - 1 / 2) (a := col l)
    ⟨mem_palette col l, fun j hj => ?_, fun j hj hne => ?_, h0, by rw [hk]; linarith [hx.1], by linarith [hx.2], .inr (.inr ⟨h, O.hl, ec, by rw [hk, hh]; ring⟩)⟩
  · by_cases hjh : j = h
    · rw [hjh, hh, hkh]; constructor <;> linarith
    · rw [hr j hj hjh]; constructor <;> linarith
  · obtain rfl : j = h := by
      by_contra hjh
      exact hne (by rw [hr j hj hjh]; ring)
    refine ⟨ec, fun g hg hgc => ?_⟩
    have : rr col g = 2 := by rw [← O.rh]; unfold rr; rw [hgc]
    rw [O.one g hg this]

/-- **On a ray of the signals, with all followers on their rows, the view is good.** -/
theorem snd_ray (C : Fix col x y e l) (hr : ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) (hq : q ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 v (signalFor col x 0 v q) t) : Snd col x l := by
  have hb0 : Base n 0 := C.hl.1
  obtain ⟨-, -, -, -, c5⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 = v + t * ((signalFor col x 0 v q).2 - v) := by rw [ht]; rfl
  have hlt : |(x l).1| < 1 / 3 := by
    rw [e1, abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg (signalFor col x 0 v q).1]
  have near : Near (x l).1 0 := by unfold Near; rw [sub_zero]; exact hlt
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then col l else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  have back : ∀ q ∈ Finset.univ.image (fun j => (x j, if j = l then col l else col j)), Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (x j, col j) := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact absurd near (hf 0 hb0)
    · exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  have one : ∀ q ∈ Finset.univ.image (fun j => (x j, if j = l then col l else col j)), ∀ b, Base n b → Wide q.1.1 b → b = 0 ∧ q = (x l, col l) := by
    intro q hq b hb hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact ⟨(base_odd C.ho).1 hb, by rw [ite_eq_left rfl]⟩
    · exact absurd hw (C.inn hj b hb)
  have right : ∀ {j}, j ≠ l → Right (palette col) v (x j, col j) := fun {j} hj => by
    show (x j).2 = rowOf col v j
    rw [row_eq]; exact hr j hj
  refine ⟨col l, mem_palette col l, fun b hb q hq hw => ?_, v, .inr ⟨fun q hq hf => ?_, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := one q hq b hb hw
    exact ⟨near, by unfold Outside; rw [ite_eq_left rfl]; exact not_le.2 hlt⟩
  · obtain ⟨j, hj, rfl⟩ := back q hq hf
    have h0 : off (palette col) v (x j, col j) = 0 := sub_eq_zero.2 (right hj)
    rw [h0, abs_zero]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨rfl, rfl⟩ := one q hq b hb hw
    refine .inr (.inr (.inr ⟨fun q hq hf => ?_, .inl (.inr ⟨_, hin ‹q ≠ l›, C.fol ‹q ≠ l›, own_mid _, ⟨t, t0, t1, ?_, ?_⟩, fun q' hq' hf' _ _ => ?_⟩)⟩))
    · obtain ⟨j, hj, rfl⟩ := back q hq hf; exact right hj
    · show (x l).1 - 0 = t * ((signalFor col x 0 v _).1 - 0)
      rw [e1]; ring
    · show (x l).2 - v = t * ((signalFor col x 0 v _).2 - v)
      rw [e2]; ring
    · obtain ⟨j, hj, rfl⟩ := back q' hq' hf'; exact right hj

/-- **In a good view beside the middle column with all followers on their rows the leader goes home.** -/
theorem ray_home (C : Fix col x y e l) (hr : ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) (h0 : (x l).1 ≠ 0) (hS' : Snd col x l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hH : ∀ H, ¬ SevenOver.HomeX x H) (hL : Look col x l z) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, v) β := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hG : ∀ j, j ≠ l → Gd col x v j := fun j hj => .inr (by rw [row_eq]; exact hr j hj)
  have still : t = ((x l).1, 0) → ∃ β', 0 ≤ β' ∧ β' ≤ 1 ∧ partWay (x l) (t.1, t.2 + (x l).2) β = partWay (x l) (0, v) β' := fun ht =>
    ⟨0, le_rfl, zero_le_one, by rw [ht, SevenSpan.way_self]; unfold partWay; simp⟩
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨hno, -⟩
  swap
  · exfalso
    obtain ⟨c, hcK, hS⟩ := hS'
    refine hno ⟨c, hcK, ?_⟩
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS
  have hO : ¬ Outside 0 (x l).1 := (hS.1 0 hl.1 _ (Finset.mem_insert_self _ _) hl.2).2
  have hgood : ∃ Ξ₀, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ₀ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ₀ q :=
    ⟨v - (x l).2, .inr fun q hq _ => by
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact SevenSpanMid.of_gd (hG j hj)⟩
  rcases SevenSpanMid.sound_step C.ho C.hn C.hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, -⟩
  · exact still ht
  · have hPt := SevenSpanMid.pat_of C.ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => C.fol hj) hP
    have hv := (SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc hl hPt hG).1
    rcases ht with ⟨-, ht⟩ | ⟨hn, -⟩
    · refine ⟨β, b0, b1, ?_⟩
      rw [ht]
      have : Ξ + (x l).2 = v := by linarith
      simp only [this]
    · exact absurd (.inl h0) hn
  · exfalso
    obtain ⟨h1, j, j1, j2⟩ := SevenSpanMid.serves C.ho C.hn C.hc hl hQ hSv
    obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
    rw [SevenOddHeld.gd_two (hG p hp) (hG p' hp') (h1 p hp) (h1 p' hp') hne] at j2
    exact j2 (by rw [row_eq]; exact hr j j1)

end looks

/-! ## The invariant -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b b' h p : Fin n} {u : Fin n → ℝ} {z : ℝ × ℝ}
  {v Ξ M ρ : ℝ} {k : ℕ}

/-- The leader is on a ray of the signals of `v` and stays on it. -/
def Ray (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧ y l = onWay 0 v (signalFor col x 0 v q) t'

/-- **Where the leader is as long as `a` is exactly on its right row**: on a ray of `v`; at the height `v`; far out; low; near the level beside the middle column,
and then `h` is below its row or rests; on the middle column near the level, not on the way down, while `h` rests on its row; or anywhere on the middle column while
`h` rests exactly `1/4` below its row. -/
def Tp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (h : Fin n) : Prop :=
  Ray col x y l v ∨ (2 / 5 ≤ |(x l).1| ∧ 2 / 5 ≤ |(y l).1|) ∨ ((x l).2 = v ∧ (y l).2 = v) ∨ ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨
    ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2) ∧ ((x h).2 < v - 5 / 2 ∨ y h = x h)) ∨
    ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2) ∧ (v - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ (y l).2) ∧ (x h).2 = v - 5 / 2 ∧ y h = x h) ∨
    ((x l).1 = 0 ∧ (y l).1 = 0 ∧ (x h).2 = v - 11 / 4 ∧ y h = x h)

/-- **What replaces the second follower of the leader's colour.**  All fixed followers rest on their rows, or `h` rests on its row; and `a` has left its right row,
or the leader is as in `Tp`. -/
structure Ext (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a h : Fin n) : Prop where
  rest : (∀ p, Fd col u l a p → y p = x p ∧ (x p).2 = v - 3 / 2) ∨ ((x h).2 = v - 5 / 2 ∧ y h = x h)
  lead : (x a).2 < v - 3 / 2 ∨ Tp col x y l v h

theorem One.fd (O : One col l h) (K : Crew0 col u l a) (hp : Fd col u l a p) : ((rr col p : ℕ) : ℝ) = 1 ∧ p ≠ h := by
  obtain ⟨h1, -, h3⟩ := hp
  have key : rr col p = 1 := by
    rcases K.num p with ⟨h', -⟩ | ⟨h', -⟩
    · exact h'
    · rcases h3 with h3 | ⟨i, i1, i2, i3⟩
      · exact h3
      · rw [O.one p h1 h', O.one i i1 i2] at i3; exact absurd i3 (lt_irrefl _)
  exact ⟨by rw [key]; norm_num, fun h' => by rw [h', O.rh] at key; omega⟩

/-- The team of one variant: `a` and all others but `l` and `h` have the first rank. -/
theorem One.other (O : One col l h) (K : Crew0 col u l a) (hj : j ≠ l) (hja : j ≠ a) (hjh : j ≠ h) : Fd col u l a j :=
  ⟨hj, hja, .inl ((K.num j).elim (fun h => h.1) fun h' => absurd (O.one j hj h'.1) hjh)⟩

theorem Ray.top {z : Fin n → ℝ × ℝ} (R : Ray col x y l v) (C : Fix col x z e l) : v - 1 / 3 ≤ (x l).2 ∧ ((x l).1 = 0 → (x l).2 = v ∧ ((y l).1 = 0 → (y l).2 = v)) := by
  obtain ⟨q, hq, t, t', t0, t1, -, -, h1, h2⟩ := R
  obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have key : ∀ {p : ℝ × ℝ} {s : ℝ}, p = onWay 0 v (signalFor col x 0 v q) s → p.1 = 0 → p.2 = v := fun {p s} hp h0 => by
    have e1 : p.1 = s * (signalFor col x 0 v q).1 := by rw [hp]; unfold onWay; simp only; ring
    rw [h0] at e1
    rw [hp, (mul_eq_zero.1 e1.symm).resolve_right c4]; unfold onWay; simp
  exact ⟨(C.ray hq t0 t1 h1).2.1, fun h0 => ⟨key h1 h0, key h2⟩⟩

/-- `Tp` is about the targets of `l` and `h` only. -/
theorem Tp.congr (T : Tp col x y l v h) (h1 : y' l = y l) (h2 : y' h = y h) : Tp col x y' l v h := by
  unfold Tp Ray at T ⊢; rw [h1, h2]; exact T

namespace Ext

variable (E : Ext col x y u l v a h) (I : St0 col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l) (O : One col l h)
include E I K C O

/-- **The level of every view beside the middle column is `v`.** -/
theorem lev : Lev col x u l v b := by
  intro i Ξ h0 hi r1 r2 hlt hG _
  have ha : ((rr col a : ℕ) : ℝ) = 1 := by rw [K.ra]; norm_num
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have hah : a ≠ h := fun h' => by have := K.ra; rw [h', O.rh] at this; omega
  have hxh := I.fx h O.hl
  rw [hkh] at hxh
  have hxa := I.fx a K.al
  rw [ha] at hxa
  by_cases hih : i = h
  · subst hih
    obtain ⟨p, hp, hpb⟩ := K.e1 b
    have hpx := (I.dn p hp hpb).2
    obtain ⟨hp1, hpi⟩ := O.fd K hp
    have hgp := hG p hp.1 hpi
    have hga := hG a K.al hah
    simp only [Gd, row_eq] at hgp hga
    rw [hp1] at hpx hgp
    rw [ha] at hga
    rcases hgp with hgp | hgp
    swap
    · linarith
    exfalso
    have hxa' : (x a).2 = v - 3 / 2 := by rcases hga with hga | hga <;> linarith
    rcases E.lead with f | R | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨-, -, ⟨f, -⟩, -⟩ | ⟨f, -⟩ | ⟨f, -⟩
    · linarith
    · linarith [(R.top C).1]
    · linarith
    · linarith
    · linarith
    · linarith
    · exact h0 f
    · exact h0 f
  · have hgh := hG h O.hl (Ne.symm hih)
    simp only [Gd, row_eq] at hgh
    rw [hkh] at hgh
    rcases hgh with hgh | hgh
    · exfalso
      rcases I.hh (.inl h0) (.inl (by linarith)) with ⟨f, -⟩ | ⟨-, f, -⟩ | ⟨f, -, -⟩ <;> linarith
    · rcases E.rest with hR | ⟨hR, -⟩
      · obtain ⟨p, hp, hpi⟩ := K.e1 i
        have hpx := (hR p hp).2
        have hgp := hG p hp.1 hpi
        simp only [Gd, row_eq] at hgp
        rw [(O.fd K hp).1] at hgp
        rcases hgp with hgp | hgp <;> linarith
      · linarith

omit E I C in
/-- All followers but `h` are on their rows, if `a` and the fixed ones are. -/
theorem rows (hR : ∀ p, Fd col u l a p → y p = x p ∧ (x p).2 = v - 3 / 2) (hxa : (x a).2 = v - 3 / 2) (hj : j ≠ l) (hjh : j ≠ h) :
    (x j).2 = v - rr col j - 1 / 2 := by
  by_cases hja : j = a
  · rw [hja, hxa, K.ra]; push_cast; ring
  · have hF := O.other K (u := u) hj hja hjh
    rw [(hR j hF).2, (O.fd K hF).1]; ring

/-- **A move keeps the invariant.** -/
theorem move (hya : (y a).2 < v - 3 / 2) (H : Mv x y x') (C' : Fix col x' y e l) : Ext col x' y u l v a h := by
  have hha : h ≠ a := fun h' => by have := K.ra; rw [← h', O.rh] at this; omega
  refine ⟨E.rest.imp (fun hR p hp => by rw [H.fix (hR p hp).1]; exact hR p hp) (fun hR => by rw [H.fix hR.2]; exact hR), ?_⟩
  rcases E.lead with hw | T
  · exact .inl (mv_lt H hw hya)
  right
  obtain ⟨I', -⟩ : St0 col x' y u l v a b ∧ True := ⟨I.move C K H C', trivial⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have ray : Hm col x' y l v → Ray col x' y l v := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => ⟨q, hq, t, t', t0.trans t1, t2, t0, t1.trans t2, p1, p2⟩
  rcases T with ⟨q, hq, t, t', t0, t1, t0', t1', h1, h2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f0, o, ⟨f1, f2⟩, g⟩ | ⟨f0, g0, ⟨f1, f2⟩, g1, g2⟩ | ⟨f0, g0, g1, g2⟩
  · have sg : signalFor col x' 0 v q = signalFor col x 0 v q := by unfold signalFor; rw [C.same C' hq]
    refine .inl ⟨q, hq, t + β * (t' - t), t', ?_, ?_, t0', t1', by rw [sg, hβ, h1, h2, way_ray], by rw [sg]; exact h2⟩
    · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
  · have hs : 0 < (x l).1 * (y l).1 := by
      rcases I.ld with ⟨-, (⟨-, o⟩ | ⟨g, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩⟩ | ⟨-, -, -, o, -⟩
      · exact o.side
      · rw [g, abs_zero] at f1; norm_num at f1
      · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
      · exact o.side
    refine .inr (.inl ⟨?_, f2⟩)
    rw [e1, (mix_abs hs b0 b1).1]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 f2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 f1)]
  · exact .inr (.inr (.inl ⟨by rw [e2, f1, f2]; ring, f2⟩))
  · exact .inr (.inr (.inr (.inl ⟨H.le f1 f2, f2⟩)))
  · have hm := o.move b0 b1
    rw [← hβ] at hm
    refine .inr (.inr (.inr (.inr (.inl ⟨fun h' => ?_, hm.mono fun j hj => hj.elim, ⟨H.ge f1 f2, f2⟩, ?_⟩))))
    · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
    · rcases g with g | g
      · left
        refine mv_lt H g (not_le.1 fun h' => ?_)
        linarith [((I.rs0 h O.hl (g.trans_le h')).resolve_right fun k => hha k.1).1]
      · right; rw [H.fix g]; exact g
  · have hx : (x' l).2 ≤ (y l).2 := H.le f2 le_rfl
    have hx' : v - 1 / 3 ≤ (x' l).2 := H.ge f1 (f1.trans f2)
    by_cases h0 : (x' l).1 = 0
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨h0, g0.imp_right fun g0 => by rw [e2, g0]; ring, ⟨hx', hx⟩, by rw [H.fix g2]; exact g1, by rw [H.fix g2]; exact g2⟩)))))
    · rcases I'.ld with ⟨-, (⟨-, o⟩ | ⟨g, -⟩) | G⟩ | ⟨-, -, -, o, -⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨h0, o, ⟨hx', f1.trans f2⟩, .inr (by rw [H.fix g2]; exact g2)⟩))))
      · exact absurd g h0
      · exact .inl (ray G)
      · exact .inr (.inr (.inr (.inr (.inl ⟨h0, o, ⟨hx', f1.trans f2⟩, .inr (by rw [H.fix g2]; exact g2)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by rw [e1, f0, g0]; ring, g0, by rw [H.fix g2]; exact g1, by rw [H.fix g2]; exact g2⟩)))))

/-- **A follower looks.** -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    Ext col x y' u l v a h := by
  have L := E.lev I K C O
  have hyl : y' l = y l := hy l hi.symm
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have hxh := I.fx h O.hl
  rw [hkh] at hxh
  have same : y' i = x i → Ext col x y' u l v a h := fun hz => by
    have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact E
  by_cases hz : y' i = x i
  · exact same hz
  by_cases h0 : (x l).1 = 0
  · obtain ⟨⟨b', I'⟩, -⟩ := I.foll_look K C L hW hi hyi hy hL
    refine ⟨.inl fun p hp => ?_, E.lead.imp_right fun T => ?_⟩
    · have := I'.dn p hp (by rw [I'.mid h0]; exact hp.2.1)
      rw [(O.fd K hp).1] at this
      exact ⟨this.1, by linarith [this.2]⟩
    by_cases hih : i = h
    swap
    · exact T.congr hyl (hy h (Ne.symm hih))
    subst hih
    have fy := I'.fy i hi
    rw [hkh] at fy
    have hha : i ≠ a := fun h' => by have := K.ra; rw [← h', O.rh] at this; omega
    have hz2 : (y' i).2 ≠ (x i).2 := fun h' => by
      rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, hs⟩
      · exact hz h
      · exact hz (Prod.ext hs.side h')
    unfold Tp Ray at T ⊢
    rw [hyl]
    rcases T with T | T | T | T | ⟨T, -⟩ | ⟨-, -, ⟨g1, g2⟩, g3, -⟩ | ⟨-, -, g3, -⟩
    · exact .inl T
    · exact .inr (.inl T)
    · exact .inr (.inr (.inl T))
    · exact .inr (.inr (.inr (.inl T)))
    · exact absurd h0 T
    · obtain ⟨M, k, -, -, -, hP, -, hdn⟩ := last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
      obtain rfl := I.pin K C h0 hi hP
      have hx : (x l).2 = v := by
        rcases hdn (lt_of_le_of_ne (by linarith) hz2) with h | ⟨k₀, a1, -, -, a4⟩
        · linarith
        · have : (1 : ℝ) ≤ k₀ := by exact_mod_cast a1
          linarith
      exact .inr (.inr (.inl ⟨hx, le_antisymm I.yl.2 (by linarith)⟩))
    · have := (I'.rs0 i hi (lt_of_le_of_ne (by linarith) (Ne.symm hz2))).resolve_right fun k => hha k.1
      rw [hyl] at this
      exact .inr (.inr (.inr (.inl this)))
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h' | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
    · exact absurd h' hz
    obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
    obtain rfl := L h0 hi c3.le c2 c5.le hG (.inr ⟨k, k1, by rw [← K.k2]; exact k2, by rw [k3, I.ab i hi, K.k2]; rfl⟩)
    have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    have hk : k ≤ 2 := by rw [← K.k2]; exact k2
    have hkr : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hk
    unfold row at z2
    by_cases hih : i = h
    · subst hih; exfalso; linarith
    have hyh := hy h (Ne.symm hih)
    refine ⟨?_, E.lead.imp_right fun T => T.congr hyl hyh⟩
    rcases E.rest with hR | hR
    swap
    · right; rw [hyh]; exact hR
    by_cases hF : Fd col u l a i
    swap
    · exact .inl fun p hp => by rw [hy p fun h => hF (h ▸ hp)]; exact hR p hp
    right
    rw [hyh]
    have hgh := hG h O.hl (Ne.symm hih)
    have hga := hG a K.al (Ne.symm hF.2.1)
    simp only [Gd, row_eq] at hgh hga
    rw [hkh] at hgh; rw [K.ra] at hga; push_cast at hga
    have hxa := (I.fx a K.al).2
    rw [K.ra] at hxa; push_cast at hxa
    have xh : (x h).2 = Ξ - 5 / 2 := by rcases hgh with h | h <;> linarith
    refine ⟨xh, ?_⟩
    have hxi := (hR i hF).2
    have hk2 : k = 2 := by
      by_contra h
      have : k = 1 := by omega
      rw [this] at z2; push_cast at z2; linarith
    rcases E.lead with f | ⟨q, hq, t, t', t0, t1, -, -, p1, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨-, -, -, g⟩ | ⟨f, -⟩ | ⟨f, -⟩
    · exfalso; rcases hga with h | h <;> linarith
    · exfalso
      have hr := (C.ray hq t0 t1 p1).1
      have ht : t = 1 := by rw [c1] at hr; nlinarith
      have p1 : x l = signalFor col x 0 Ξ q := by rw [p1, ht]; unfold onWay; ext <;> simp
      obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 p1 k3
      rw [h5] at h6
      have h7 : rr col i = 2 := h6.trans hk2
      exact hih (O.one i hi h7)
    · linarith
    · linarith
    · linarith
    · exact g.resolve_left fun g => by linarith
    · exact absurd f h0
    · exact absurd f h0

/-- **The leader looks beside the middle column**: it goes home on its ray, or the view is not good. -/
theorem off_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) :
    Ray col x y' l v ∨ Brk col x l (y' l) ∧ ¬ Snd col x l := by
  have L := E.lev I K C O
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  by_cases hS : Snd col x l
  · obtain ⟨-, hE, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 hS
    obtain ⟨β, b0, b1, h⟩ := ray_home C hE h0 hS hW (I.no_home K C) hL
    have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
    have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
    exact .inl ⟨q, hq, t, _, t0, t1, by nlinarith, by nlinarith, ht, h⟩
  · refine .inr ⟨?_, hS⟩
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
    · exfalso
      refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
      obtain ⟨rfl, rfl⟩ := C.ld hb
      rw [offs_mid]
      exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
    · exact K'
    · exact absurd h hS

/-- **The leader looks.** -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Ext col x y' u l v a h := by
  have L := E.lev I K C O
  have hyh := hy h O.hl
  have hha : h ≠ a := fun h' => by have := K.ra; rw [← h', O.rh] at this; omega
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have hxh := I.fx h O.hl
  rw [hkh] at hxh
  have hxa := (I.fx a K.al).2
  rw [K.ra] at hxa; push_cast at hxa
  refine ⟨E.rest.imp (fun hR p hp => by rw [hy p hp.1]; exact hR p hp) (fun hR => by rw [hyh]; exact hR), ?_⟩
  by_cases hw : (x a).2 < v - 3 / 2
  · exact .inl hw
  right
  have T := E.lead.resolve_left hw
  have hxa : (x a).2 = v - 3 / 2 := by linarith
  have I' := (I.lead_look K C L hW hy hT).1
  by_cases h0 : (x l).1 = 0
  · have hba := I.mid h0
    have hR : ∀ p, Fd col u l a p → y p = x p ∧ (x p).2 = v - 3 / 2 := fun p hp => by
      have := I.dn p hp (by rw [hba]; exact hp.2.1)
      rw [(O.fd K hp).1] at this
      exact ⟨this.1, by linarith [this.2]⟩
    have hro : ∀ j, j ≠ l → j ≠ h → (x j).2 = v - rr col j - 1 / 2 := fun j j1 j2 => rows (u := u) (y := y) K O hR hxa j1 j2
    have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    by_cases low : (x l).2 ≤ v - 5 / 2
    · exact .inr (.inr (.inr (.inl ⟨low, (I'.up h0).elim (fun h => h.trans low) fun h => by linarith⟩)))
    rw [not_le] at low
    have cs : (x l).2 = v ∨ (v - 1 / 3 ≤ (x l).2 ∧ (x h).2 = v - 5 / 2 ∧ y h = x h) ∨ ((x h).2 = v - 11 / 4 ∧ y h = x h) := by
      rcases T with R | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨-, -, ⟨f, -⟩, g⟩ | ⟨-, -, g⟩
      · exact .inl ((R.top C).2 h0).1
      · exact absurd f (not_le.2 hlt)
      · exact .inl f
      · linarith
      · exact absurd h0 f
      · exact .inr (.inl ⟨f, g⟩)
      · exact .inr (.inr g)
    have cal : (y' l).1 = 0 → (x h).2 = v - 11 / 4 → Tp col x y' l v h := fun z1 z2 => by
      refine .inr (.inr (.inr (.inr (.inr (.inr ⟨h0, z1, z2, ?_⟩)))))
      rw [hyh]
      have h1 := (I.fy h O.hl).1
      rcases h1.lt_or_eq with h3 | h3
      · linarith [((I.rs0 h O.hl (by linarith)).resolve_right fun k => hha k.1).1]
      · exact Prod.ext (C.yx O.hl) (by linarith)
    have up : ((y' l).1 = 0 ∨ (y' l).2 = (x l).2) → (x l).2 ≤ (y' l).2 → (x h).2 ≠ v - 11 / 4 → Tp col x y' l v h := fun z1 z2 z3 => by
      rcases cs with c | ⟨c1, c2, c3⟩ | ⟨c, -⟩
      · exact .inr (.inr (.inl ⟨c, le_antisymm I'.yl.2 (by linarith)⟩))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h0, z1, ⟨c1, z2⟩, c2, by rw [hyh]; exact c3⟩)))))
      · exact absurd c z3
    by_cases hS : Snd col x l
    · have hL : Look col x l (y' l) := by
        obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
        exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
      have key : (y' l).1 = 0 ∧ ((x l).2 ≤ (y' l).2 ∨ (x h).2 = v - 11 / 4) := by
        rcases mid_good C h0 hS hL with h1 | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, β, T, b0, b1, hz, hT'⟩
        · rw [h1]; exact ⟨h0, .inl le_rfl⟩
        · exfalso
          obtain ⟨rfl, h⟩ := I.lev_mid K C h0 hG
          exact j2 (by rw [row_eq]; exact h j j1)
        · obtain rfl := I.pin K C h0 K.al (hP.mono fun j hj => hj.1)
          have X2 := I.xl.2
          refine ⟨z1, ?_⟩
          rcases hT' with ⟨h1, -⟩ | h1 | ⟨j, j1, j2, -⟩
          · left; rw [hz, h1]; nlinarith
          · left; rw [hz, h1]; linarith
          · right
            by_cases hjh : j = h
            · rw [hjh, hkh] at j2; linarith
            · linarith [hro j j1 hjh]
      by_cases hc : (x h).2 = v - 11 / 4
      · exact cal key.1 hc
      · exact up (.inl key.1) (key.2.resolve_right hc) hc
    · have hc : (x h).2 ≠ v - 11 / 4 := fun hc => hS (snd_called C O K.rl h0 ⟨low.le, I.xl.2⟩ hro hc)
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h1, -⟩ | K' | ⟨h1, -⟩
      · exact absurd h0 h1
      · refine up (K'.mid h0) (not_lt.1 fun h1 => ?_) hc
        have := K'.dn hlt h1 h O.hl
        rcases cs with c | ⟨c, -⟩ | ⟨c, -⟩
        · linarith
        · linarith
        · exact hc c
      · exact absurd h1 hS
  · rcases E.off_look I K C O hW h0 hT with R | ⟨K', hS⟩
    · exact .inl R
    have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
    by_cases far : 2 / 5 ≤ |(x l).1|
    · exact .inr (.inl ⟨far, hO.far far⟩)
    have hge : v - 1 / 3 ≤ (x l).2 → (x l).2 ≤ (y' l).2 := fun h1 => not_lt.1 fun h3 => by
      linarith [K'.dn (not_le.1 far) h3 h O.hl]
    have near : v - 1 / 3 ≤ (x l).2 → ((x h).2 < v - 5 / 2 ∨ y h = x h) → Tp col x y' l v h := fun f g =>
      .inr (.inr (.inr (.inr (.inl ⟨h0, hO, ⟨f, f.trans (hge f)⟩, by rw [hyh]; exact g⟩))))
    rcases T with R | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨-, -, ⟨f, -⟩, g⟩ | ⟨f, -⟩ | ⟨f, -⟩
    · refine near (R.top C).1 ?_
      by_contra hno
      push Not at hno
      obtain ⟨g1, g2⟩ := hno
      have hR := E.rest.resolve_right fun h => g2 h.2
      obtain ⟨q, hq, t, -, t0, t1, -, -, p1, -⟩ := R
      refine hS (snd_ray C (fun j hj => ?_) hq t0 t1 p1)
      by_cases hjh : j = h
      · rw [hjh, hkh]; linarith
      · exact rows (u := u) (y := y) K O hR hxa hj hjh
    · exact absurd f far
    · exact .inr (.inr (.inl ⟨f, le_antisymm I'.yl.2 (by linarith [hge (by linarith)])⟩))
    · exact .inr (.inr (.inr (.inl ⟨f, K'.le.trans f⟩)))
    · exact near f g
    · exact absurd f h0
    · exact absurd f h0

end Ext

/-! ## Until the leader is served: it is not on the way down -/

/-- **A leader on the middle column that stays there does not go down** as long as another follower than `a` rests on its row. -/
def Up (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (x l).1 = 0 → ((y l).1 = 0 ∨ (y l).2 = (x l).2) → (∃ j, (j ≠ l ∧ j ≠ a) ∧ SevenOddHeld.Dn col x y v j) → (x l).2 ≤ (y l).2

variable {θ : ℝ}

theorem Up.move (U : Up col x y l v a) (I : Pe col x y l v a θ) (C : Fix col x y e l) (C' : Fix col x' y e l) (H : Mv x y x') : Up col x' y l v a := by
  intro h0 h1 ⟨j, ⟨j1, j2⟩, d1, d2⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  rcases I.ld with ⟨-, o⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2, -⟩ | ⟨g0, g1 | g1⟩
  · exfalso
    have hm := (o.move b0 b1).side
    rw [← hβ, h0, zero_mul] at hm
    exact lt_irrefl _ hm
  · have sg : signalFor col x' 0 v q = signalFor col x 0 v q := by unfold signalFor; rw [C.same C' hq]
    have R : Ray col x' y l v := ⟨q, hq, t + β * (t' - t), t', by nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0],
      by nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)], t0', t1',
      by rw [sg, hβ, p1, p2, way_ray], by rw [sg]; exact p2⟩
    obtain ⟨r1, r2⟩ := (R.top C').2 h0
    rcases h1 with h1 | h1
    · rw [r1, r2 h1]
    · exact h1.ge
  · have hx := H.fix (I.gd C g0 j1 j2).1
    exact H.le (U g0 (.inl g1) ⟨j, ⟨j1, j2⟩, (I.gd C g0 j1 j2).1, by rw [← hx]; exact d2⟩) le_rfl
  · exact H.le g1.ge le_rfl

theorem Up.foll_look (U : Up col x y l v a) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) : Up col x y' l v a := by
  intro h0 h1 ⟨j, hj, d1, d2⟩
  rw [hy l hi.symm] at h1 ⊢
  refine U h0 h1 ⟨j, hj, ?_, d2⟩
  by_cases h : j = i
  · rw [h]; exact hyi
  · rw [← hy j h]; exact d1

theorem Up.lead_look (I : Pe col x y l v a θ) (C : Fix col x y e l) (hS : ¬ Served col x y l v a) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x l ρ (y' l)) : Up col x y' l v a := by
  intro h0 h1 ⟨j, ⟨j1, j2⟩, _, d2⟩
  have hg : ∀ j, j ≠ l → j ≠ a → Gd col x v j := fun j h1 h3 => (I.gd C h0 h1 h3).2
  have ha := (I.ba.fo a I.al).2.2
  have hf := I.high C hS h0
  have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K' | ⟨-, h | ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩⟩
  · exact absurd h0 h
  · refine not_lt.1 fun h => ?_
    have h3 := K'.dn hlt h j j1
    have h4 := (I.dp ⟨j, ⟨j1, j2⟩, .inl ⟨(I.gd C h0 j1 j2).1, d2⟩⟩ hlt).1
    rw [row_eq] at d2
    linarith [rr_one col j]
  · rw [h]
  · exact (SevenOddPending.no_pattern C (I.kin C) I.al hg ha hf hP).elim
  · rcases h with ⟨-, hΞ, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · have R : Ray col x y' l Ξ := ⟨q, hq, 0, β, le_rfl, zero_le_one, b0, b1, by unfold onWay; exact Prod.ext (by simp [h0]) (by simp [hΞ]), h⟩
      rcases h1 with h1 | h1
      · rw [hΞ, ((R.top C).2 h0).2 h1]
      · exact h1.ge
    · exact absurd h0 h
    · obtain rfl := SevenOddPending.same_level C.hn (I.kin C) I.al hg ha hf hG
      have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h]; rfl
      rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 I.ba.xl.2)]

/-- **From `Served` to the invariant.** -/
theorem ext_of (K : Crew0 col u l a) (O : One col l h) (I : Pe col x y l v a θ) (hS : Served col x y l v a) (U : Up col x y l v a) :
    Ext col x y u l v a h := by
  obtain ⟨h0, hD, hle⟩ := hS
  have hah : h ≠ a := fun h' => by have := K.ra; rw [← h', O.rh] at this; omega
  obtain ⟨g1, g2⟩ := hD h O.hl hah
  rw [row_eq, O.rh] at g2; push_cast at g2
  have up := fun k => U h0 k ⟨h, ⟨O.hl, hah⟩, hD h O.hl hah⟩
  refine ⟨.inl fun p hp => ?_, .inr ?_⟩
  · obtain ⟨d1, d2⟩ := hD p hp.1 hp.2.1
    rw [row_eq, (O.fd K hp).1] at d2
    exact ⟨d1, by linarith⟩
  · rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2, -⟩ | ⟨-, k⟩
    · exact absurd h0 h
    · exact .inl ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2⟩
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨h0, k, ⟨?_, up k⟩, by linarith, g1⟩)))))
      exact (I.dp ⟨h, ⟨O.hl, hah⟩, .inl (hD h O.hl hah)⟩ (by rw [h0, abs_zero]; norm_num)).1

/-- The weaker conditions on the team hold. -/
theorem crew_of (C : Fix col x y e l) (O : One col l h) (k2 : (palette col).card = 2) (al : a ≠ l) (ra : rr col a = 1) (rl : rr col l = 2) :
    Crew0 col u l a := by
  refine ⟨k2, al, ra, rl, ⟨h, O.hl, O.rh⟩, fun i => ?_⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := SevenOddPending.fifth C.hn l a h i
  have h1 : 1 ≤ rr col p := rk_pos (mem_palette col p)
  have h3 : rr col p ≤ 2 := by rw [← k2]; exact rk_le _ _
  have h4 : rr col p ≠ 2 := fun h' => p3 (O.one p p1 h')
  exact ⟨p, ⟨p1, p2, .inl (by omega)⟩, p4⟩

end states

/-! ## Runs -/

section runs

open SevenOddHeld (event Going)
open SevenOddEnter (Soon Held)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe held_level pe_step gone_run)
open SevenOddMate (StAt st_step st_short st_of st_goes)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v θ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {u : Fin w.1.n → ℝ}
  {l i j a b h : Fin w.1.n} {s T t t₁ : ℕ}

/-- **The first time at which the leader is served, it is not on the way down.** -/
theorem up_first (G : Going r α c v e l (fun j => j ≠ l) s T) (I : PeAt r α c v θ l a s) (U : Up w.1.col (plc r α c s) (tgt r α c s) l v a)
    (h1 : s ≤ t) (h3 : t ≤ T) (hS : ServedAt r α c v l a t) (hmin : ∀ q, s ≤ q → q < t → ¬ (PeAt r α c v θ l a q ∧ ServedAt r α c v l a q)) :
    Up w.1.col (plc r α c t) (tgt r α c t) l v a := by
  have key : ∀ q, s ≤ q → q ≤ t → PeAt r α c v θ l a q ∧ Up w.1.col (plc r α c q) (tgt r α c q) l v a := fun q q1 => by
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => ⟨I, U⟩
    | succ q q1 ih =>
      intro q2
      obtain ⟨J, V⟩ := ih (by omega)
      have hS' : ¬ ServedAt r α c v l a q := fun h => hmin q q1 (by omega) ⟨J, h⟩
      have C := G.fix q1
      have C' := G.fix (t := q + 1) (by omega)
      have J' : PeAt r α c v θ l a (q + 1) := by
        rcases pe_step G q1 (by omega) J hS' with h | h
        · exact h.1
        · obtain ⟨g, b, d, E⟩ := gone_run G (by omega) h q2 h3
          exact absurd hS.1 E.o0
      refine ⟨J', ?_⟩
      have hW := (G.goes q q1 (by omega) J.ba).2
      rcases event G.pos G.adm G.n5 G.two (G.stay q q1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
      · rw [g1] at C' ⊢
        exact V.move J C C' g3
      · rw [g3]
        by_cases hi : i = l
        · subst hi; exact Up.lead_look J C hS' hW hT
        · exact V.foll_look hi g1 g4
  exact (key t h1 le_rfl).2

/-- **The state `St` and the invariant go on together.** -/
theorem ext_run (G : Going r α c v e l (fun j => j ≠ l) t T) (K : Crew0 w.1.col u l a) (O : One w.1.col l h)
    (hW : ∀ q b, t ≤ q → q ≤ T → St w.1.col (plc r α c q) (tgt r α c q) u l v a b → ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h)
    (I : StAt r α c v u l a t) (E : Ext w.1.col (plc r α c t) (tgt r α c t) u l v a h) {q : ℕ} (q1 : t ≤ q) :
    q ≤ T → StAt r α c v u l a q ∧ Ext w.1.col (plc r α c q) (tgt r α c q) u l v a h := by
  induction q, q1 using Nat.le_induction with
  | base => exact fun _ => ⟨I, E⟩
  | succ q q1 ih =>
    intro q2
    obtain ⟨S, F⟩ := ih (by omega)
    have C := G.fix q1
    have C' := G.fix (t := q + 1) (by omega)
    obtain ⟨b, S₀⟩ := id S
    have hW' := hW q b q1 (by omega) S₀
    refine ⟨(st_step G K q1 hW' (fun b S => F.lev S.toSt0 K C O) S).1, ?_⟩
    rcases event G.pos G.adm G.n5 G.two (G.stay q q1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
    · rw [g1] at C' ⊢
      exact F.move S₀.toSt0 K C O (by linarith [S₀.ya]) g3 C'
    · rw [g3]
      by_cases hi : i = l
      · subst hi; exact F.lead_look S₀.toSt0 K C O hW' g4 hT
      · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
        exact F.foll_look S₀.toSt0 K C O hW' hi g1 g4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

/-- **One wrong call is pending, two colours, `h` is the only follower of the leader's colour, which has the last rank, no exception**, odd `n ≥ 5`: within
fourteen epochs the start is over or all robots rest, near the old row. -/
theorem pending_single (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧
      (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4)
    (hκ : (palette w.1.col).card = 2) (ra : rr w.1.col a = 1) (rl : rr w.1.col l = 2) (O : One w.1.col l h)
    (hE : r.EpochsBetween 14 s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨u, e1, e2⟩ := epochs_add 6 (b := 8) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 1 / 4) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest (by norm_num) hw hno
  have hS : ∃ t, s ≤ t ∧ t ≤ u ∧ PeAt r α c v (1 / 4) l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s u :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, ⟨t1, t2, J, hS⟩, hmin⟩ : ∃ t, (s ≤ t ∧ t ≤ u ∧ PeAt r α c v (1 / 4) l a t ∧ ServedAt r α c v l a t) ∧
      ∀ q, q < t → ¬ (s ≤ q ∧ q ≤ u ∧ PeAt r α c v (1 / 4) l a q ∧ ServedAt r α c v l a q) :=
    ⟨Nat.find hS, Nat.find_spec hS, fun q => Nat.find_min hS⟩
  have U := up_first G I (fun _ _ _ => by rw [hrest l hal.symm]) t1 (by omega) hS fun q q1 q2 h => hmin q q2 ⟨q1, by omega, h⟩
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  have K : Crew0 w.1.col (fun j => (plc r α c s j).1) l a := crew_of (G.fix le_rfl) O hκ hal ra rl
  have S : StAt r α c v (fun j => (plc r α c s j).1) l a t := ⟨a, st_of (G.fix t1) K (fun j hj => (G.fix le_rfl).same (G.fix t1) hj) J hS⟩
  have F := fun q (q1 : t ≤ q) => ext_run G' K O (fun q b q1 q2 S => (st_goes G' K hρ t1 hno q1 q2 S).2) S (ext_of K O J hS U) q1
  exact st_short G' K (fun q q1 q2 ⟨b, S⟩ => ⟨(st_goes G' K hρ t1 hno q1 q2 S).1, (st_goes G' K hρ t1 hno q1 q2 S).2,
    fun b S => (F q q1 q2).2.lev S.toSt0 K (G'.fix q1) O⟩) S (epochs_earlier t2 e2)

/-! ## From a state `Held` -/

/-- **From a state `Held` with exactly one pending follower**, two colours, any odd `n ≥ 5`: no exception if the leader has not the colour of `a` and exactly one
follower has the colour of the leader. -/
theorem held_single (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4)
    (hone : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g) (hE : r.EpochsBetween 14 t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest (by linarith [hw.2]) (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
  · exact ⟨ρ, by linarith, le_rfl, h⟩
  have k1 : 1 ≤ rr w.1.col a := rk_pos (mem_palette w.1.col a)
  have hlt : rr w.1.col a < 2 := by
    have h1 := hw.1
    have h3 := hw.2
    rw [row_eq] at h3
    unfold row at h1
    rw [hκ] at h1
    push_cast at h1
    have : ((rr w.1.col a : ℕ) : ℝ) < 2 := by linarith
    exact_mod_cast this
  have ra : rr w.1.col a = 1 := by omega
  have rl : rr w.1.col l = 2 := by
    have h1 : 1 ≤ rr w.1.col l := rk_pos (mem_palette w.1.col l)
    have h3 : rr w.1.col l ≤ 2 := by rw [← hκ]; exact rk_le _ _
    have : rr w.1.col l ≠ 1 := fun h => hla (SevenSpanMid.rr_col (h.trans ra.symm))
    omega
  obtain ⟨f, f1, f2⟩ := w.2.2.2 l
  have O : One w.1.col l f := ⟨f1, by rw [← rl]; unfold rr; rw [f2], fun j hj hj2 => hone j f hj f1 (SevenSpanMid.rr_col (hj2.trans rl.symm)) f2⟩
  obtain ⟨q, u1, u2, h⟩ := pending_single (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst) hl hSr
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hal hrest ⟨hw.1, hle, hw.2⟩ hκ ra rl O hE
  exact ⟨_, le_max_right _ _, max_le h1 (by linarith), q, by omega, u2, h⟩

/-- **Two colours, any odd `n ≥ 5`: one case is left** of the exception of `SevenOddServed.held`: `n = 5`, the leader does not have the colour of `a`, and two
followers of its colour are equally far out. -/
theorem held_pair (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      (w.1.n = 5 ∧ w.1.col l ≠ w.1.col a ∧
        (∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l ∧ |(plc r α c t₁ f).1| = |(plc r α c t₁ g).1|) ∧
        ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧
          (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4) := by
  rcases SevenOddMate.held_two hδ hr ho hn h2 hκ hFr H hst hSr hal hrest hw hE with h | ⟨hla, hc, h⟩
  · exact .inl h
  by_cases hone : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g
  · exact .inl (held_single hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hone hE)
  obtain ⟨h5, heq⟩ := hc.resolve_left hone
  push Not at hone
  obtain ⟨f, g, hf, hg, cf, cg, hfg⟩ := hone
  exact .inr ⟨h5, hla, ⟨f, g, hf, hg, hfg, cf, cg, heq f g hf hg cf cg⟩, h⟩

end runs

end SevenOddSingle

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
