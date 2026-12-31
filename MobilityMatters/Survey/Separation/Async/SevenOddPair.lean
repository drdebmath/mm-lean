module

public import MobilityMatters.Survey.Separation.Async.SevenOddBand

/-!
# Seventh revision, seven robots, two colours: two called robots on their way

`SevenOddBand.band_signal` has the alternative `BandTwo` in its conclusion: two called followers `f` and `g` are pending while all others are served, `f` has the rank `1` and a target below its row.  **This file proves that such a run ends, within eleven epochs, and states `band_signal`
without this alternative** (`pair_signal`).

**Results.**

* `pair_ends`: from the state `PairSt` (two called robots, the target of `f` at least `23/10` below the level) within `11` epochs the start is over or all robots rest, near the row.
* `pair_of_band`: `BandTwo` with such a target is `PairSt`.
* `pair_deep_aim`, `pair_deep_free`, `pair_not_sunk`: **the stronger form of `BandTwo`**.  In each state of `band_signal_ends` in which `BandTwo` can occur, the target of `f` is at most `B - 23/10`.  `BandTwo` alone does not say this.
* `pair_signal_ends`, `pair_signal`: `band_signal_ends` and `band_signal` without `BandTwo`, with a longer time (`522 * epochs` in place of `261 * epochs`).

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states and the numbers here are ours and are not in the paper.

## Why the run ends

`v` is the level of `BandTwo` here.  The target of `f` is between `v - 5/2` and `v - 23/10`.  So when `f` rests, it is on no level and no row, and it is in no pattern of last signals.  `g` can do anything that `BandTwo` allows: it can rest on the level, wait there with a target, be on its way, or be on its row with a target below.

`PairSt` is kept by every event but some calls (`PairSt.move`, `.lead_mid`, `.lead_off`, `.foll_mid`, `.foll_off`):

* **The level.**  Beside the middle column every good view of the leader and of a called follower is a view for `v` (`PairSt.level`), and every pattern of last signals is that of `v` (`PairCrew.pin`).  Two of the four others always rest on their rows (`PairCrew.two`).
* **Last signals** (leader on the middle column).  `f` never gets one.  The others stay on their rows or at most `1/4` below them, and those that are not at rest there have the rank of the leader and are nearest to the middle column (`PairCrew.last`).
* **Calls** (leader beside it).  `g` can be called for its right rank, and the state stays.  Any other call is for a wrong rank, so the leader is not on a ray of `v` and leaves for ever (`PairFinish`).  Then two others rest on their rows, and `SevenOddRising.rising_ends` ends the run; or only `f` has
  a target below its row and is not nearest, and the state is `SevenOddExact.Ws` (leader of the rank `1`) or `SevenOddMate.St` (rank `2`), which end within eight epochs.
* **The leader** (`PairGap`).  Near the middle column it is high unless it has gone down for a last signal.  `PairWhere` says what `g` does while the leader is near the level; without it the call that leads to `St` could find `g` on its row with a target below.

When `f` rests, no follower gets a new target.  So after one epoch `f` rests, after two epochs all followers rest, and when the leader *Looks* in the third epoch all robots rest.

## Status

The hypotheses have the names of `SevenOddBand`.  `Run`: `0 < δ`, admitted run, two colours or more, an `Entry` at `s`, `l` leads the middle column at `s`.  `Frame`: the same with a frame in place of the `Entry`.  `Team` (`UnderTeam`): `n = 7`, `palette` of size `2`, `f ≠ l`, every colour of a
follower has two followers besides `f`.  `Near f`: from `s` to `t` `f` is at most `1/10` lower than at `s`.  `Open`: the start is not `Over` from `s` to `t`.  `At`: at `t` `f` *Looks*, it is on `v` or lower, and the leader is on the signal point of `f` for the rank `k` (`1` or `2`) under `v`.
`Whole`: the new target of `f` is at most `1/10` above the row of the signal.  `Others`: every follower but `f` is on `v` with a target from `B` to `v`, or rests on its row; `f` or another follower is on `v`; if somebody rests on its row, the target of the leader is not lower than its place.
`Fix` is the hypothesis on places of `SevenOddHeld`.  `Tenth`: `v ≤ B + 1/10`.  `Outer`: if `f` is in an outermost column and `k = 1`, then `v < B + 159/2500`.  `State`: `PairSt` before the event.  `NoBreak`: the places are no complete break.

| statement | status | hypotheses |
|---|---|---|
| `pair_kin` | PROVED | `Fix`, the leader on the middle column, a follower that gets a new height, `NoBreak` |
| `PairCrew.one`, `.two`, `.low`, `.pin`, `.move`, `.last`, `.serve`; `PairSt.level`, `.settled` | PROVED | the state of the followers, or `State`; `Team`, `Fix` where the statement names them; for `.last` the last signal `PairSig`; for `.level` all followers but one good |
| `PairSt.move`, `.foll_mid`, `.foll_off`, `.lead_mid`, `.lead_off` | PROVED | `State`, `Team` (not for `.move`), `Fix`, one event; for a *Look* `NoBreak`, and the robot that looks rests |
| `PairCrew.sig` | PROVED | `PairCrew`, `Team`, `Fix`, no `WaitAt`, the leader on the middle column, `i ≠ l`, `y i = x i`, a `Look` of `i` |
| `PairSt.call`, `PairSt.serve`, `PairSt.brk`, `PairSt.on_ray` | PROVED | `State`, `Team`, `Fix`; `call`: no `WaitAt`, the leader off the middle column, `i ≠ l`, a `Look`; `serve`: the leader off the middle column, the other targets unchanged, `g`'s new target between its row for `v` and its place; `brk`: the other targets unchanged, the leader off the middle column, a `Brk`, and the two conditions on `PairRay` and on a move through `2/5`; `on_ray`: the other targets unchanged and `PairRay` |
| `pair_ctx` | PROVED | `Fix`, no `WaitAt` |
| `pair_one_event` | PROVED | `State` at `t`, `Team`, admitted run, `Fix` at `t` and `t + 1`, `NoBreak` |
| `pair_ends` | PROVED | `Frame`, `Team`, `PairSt` at `s`, `11` epochs |
| `pair_of_band` | PROVED | `BandTwo`, `Team`, `Fix`, the target of `f` at least `23/10` below the level |
| `pair_deep_aim`, `pair_deep_free`, `pair_not_sunk` | PROVED | `BandTwo` under a level not below `B`, and `BandAim`, `BandFree` or `BandSunk` at the same time; `Team` and `Fix` where the statement names them |
| `pair_signal_ends` | PROVED | `Frame`, `Team`, `BandAim` for `f` at `s`, `9 + SevenOddEqual.time n (δ / α) + a` epochs, `a` at least `11` and at least `SevenOddEqual.time n (δ / α)`; **alternative in the conclusion**: `RisingServed` |
| `pair_signal` | PROVED | `Run`, `Team`, `Near f`, `Open`, `At`, `Tenth`, `Outer`, `Whole`, `Others`, `B ≤ v`, `522 * epochs` from `t + 1`; **alternative in the conclusion**: `RisingServed` under a level not above `v` |
| `pair_signal` without `Outer`, `Whole`, `Team` or `Others` | OPEN, not attempted here | |
| the way on after `RisingServed`; `SevenOddLeft.LooseTwo` for `n = 7` | OPEN, not attempted here | |

`Whole`, `Team`, `Others` and `Outer` are **not** derived from an `Entry`, and no run is given here that refutes one of them.  That `BandTwo` occurs after an `Entry` is not shown either; it is shown that a run in which it occurs after such a signal ends.

**`SevenOddUnder.UnderBand`.**  We know no run that meets the hypotheses of `band_signal` and in which `UnderBand` fails.  None was searched for here.

Import closure: 153 files of `MobilityMatters`, this one included.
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

namespace SevenOddPair

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out sig_facts mix_abs offs_mid foll_iff)
open SevenSpanMid (rr row_eq rr_one Gd Mv Pat LastSig Ctx)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Brk Dn rad rad_eq rad_ge out_step lead_see event look_turn)
open SevenOddPrice (Free Ray gd_le way_end way_mid way_mix)
open SevenOddExact (Ws)
open SevenOddMate (Crew St)
open SevenOddRising
open SevenOddUnder
open SevenOddBand

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v M : ℝ}

/-! ## Followers of one rank -/

/-- `j` is one of the four followers besides `f` and `g`. -/
def PairO (l f g j : Fin n) : Prop := j ≠ l ∧ j ≠ f ∧ j ≠ g

/-- No follower of the rank of `j` is nearer to the middle column. -/
def PairNear (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l j : Fin n) : Prop := ∀ i, i ≠ l → rr col i = rr col j → |(x j).1| ≤ |(x i).1|

theorem pair_ranks_two (hκ : (palette col).card = 2) (j : Fin n) : (rr col j = 1 ∧ ((rr col j : ℕ) : ℝ) = 1) ∨ (rr col j = 2 ∧ ((rr col j : ℕ) : ℝ) = 2) := by
  rcases SevenOddFresh.two_or hκ j with h | h
  · exact .inl ⟨h, by rw [h]; norm_num⟩
  · exact .inr ⟨h, by rw [h]; norm_num⟩

/-- Three different followers are not equally far out. -/
theorem pair_abs (C : Fix col x y e l) (ha : a ≠ l) (hb : b ≠ l) (hc : c ≠ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : |(x a).1| = |(x b).1|) (h2 : |(x a).1| = |(x c).1|) : False := by
  have e1 := (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl ha hb h1).resolve_left hab
  have e2 := (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl ha hc h2).resolve_left hac
  exact hbc (SevenSpanOdd.same_col C.hc (C.inn hb) (C.inn hc) (by linarith))

theorem PairNear.eq (h : PairNear col x l a) (h' : PairNear col x l b) (ha : a ≠ l) (hb : b ≠ l) (hr : rr col a = rr col b) : |(x a).1| = |(x b).1| :=
  le_antisymm (h b hb hr.symm) (h' a ha hr)

/-- Three of the four other followers, besides `i`. -/
theorem pair_three (h7 : n = 7) (l f g i : Fin n) : ∃ a b c, PairO l f g a ∧ PairO l f g b ∧ PairO l f g c ∧ (a ≠ i ∧ b ≠ i ∧ c ≠ i) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, a1, a2, a3, a4, -, -⟩ := band_other h7 l f g i l l
  obtain ⟨b, b1, b2, b3, b4, b5, -⟩ := band_other h7 l f g i a a
  obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := band_other h7 l f g i a b
  exact ⟨a, b, c, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨a4, b4, c4⟩, b5.symm, c5.symm, c6.symm⟩

/-! ## The followers -/

/-- **The followers.**  `f` has been called for the rank `2` and has the rank `1`; its target is on no level, no row and in no pattern.  `g` has been called too.  The four others are on their rows or less than `1/4` below them, and those that do not
rest on their rows have the rank of the leader and are nearest to the middle column. -/
structure PairCrew (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (v : ℝ) : Prop where
  gl : g ≠ l
  gf : g ≠ f
  rf : rr col f = 1
  ff : v - 5 / 2 < (y f).2 ∧ (y f).2 ≤ v - 23 / 10 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ v
  zx : ∀ j, PairO l f g j → v - rr col j - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2
  zy : ∀ j, PairO l f g j → v - rr col j - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2
  fi : ∀ j, PairO l f g j → ¬ Dn col x y v j → rr col j = rr col l ∧ PairNear col x l j
  gx : v - 11 / 4 ≤ (x g).2 ∧ (x g).2 ≤ v
  gy : v - 11 / 4 ≤ (y g).2 ∧ (y g).2 ≤ v
  hi : (x g).2 ≤ v - rr col g - 1 / 2 → (y g).2 ≤ v - rr col g - 1 / 2
  lo : ((x g).2 < v - 5 / 2 ∨ (y g).2 < v - 5 / 2) → rr col l = 2 ∧ (rr col g = 2 → PairNear col x l g)
  ob : (∃ j, PairO l f g j ∧ ¬ Dn col x y v j) → (x f).2 ≤ v - 3 / 2 ∧ (x g).2 ≤ v - rr col g - 1 / 2

namespace PairCrew

variable (U : PairCrew col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include U T C

omit T in
/-- Of three of the four one rests on its row. -/
theorem one (ha : PairO l f g a) (hb : PairO l f g b) (hc : PairO l f g c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Dn col x y v a ∨ Dn col x y v b ∨ Dn col x y v c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2⟩ := U.fi a ha h1
  obtain ⟨b1, b2⟩ := U.fi b hb h2
  obtain ⟨c1, c2⟩ := U.fi c hc h3
  exact pair_abs C ha.1 hb.1 hc.1 hab hac hbc (a2.eq b2 ha.1 hb.1 (a1.trans b1.symm)) (a2.eq c2 ha.1 hc.1 (a1.trans c1.symm))

/-- Two of the four rest on their rows. -/
theorem two : ∃ a b, PairO l f g a ∧ PairO l f g b ∧ a ≠ b ∧ Dn col x y v a ∧ Dn col x y v b := by
  obtain ⟨a, b, c, ha, hb, hc, -, hab, hac, hbc⟩ := pair_three T.h7 l f g l
  obtain ⟨d, d1, d2, d3, d4, d5, d6⟩ := band_other T.h7 l f g a b c
  have hd : PairO l f g d := ⟨d1, d2, d3⟩
  by_cases h1 : Dn col x y v a
  · rcases U.one C hb hc hd hbc d5.symm d6.symm with h | h | h
    · exact ⟨a, b, ha, hb, hab, h1, h⟩
    · exact ⟨a, c, ha, hc, hac, h1, h⟩
    · exact ⟨a, d, ha, hd, d4.symm, h1, h⟩
  · rcases U.one C ha hb hc hab hac hbc with h | h | h
    · exact absurd h h1
    · rcases U.one C ha hc hd hac d4.symm d6.symm with h' | h' | h'
      · exact absurd h' h1
      · exact ⟨b, c, hb, hc, hbc, h, h'⟩
      · exact ⟨b, d, hb, hd, d5.symm, h, h'⟩
    · rcases U.one C ha hb hd hab d4.symm d5.symm with h' | h' | h'
      · exact absurd h' h1
      · exact ⟨c, b, hc, hb, hbc.symm, h, h'⟩
      · exact ⟨c, d, hc, hd, d6.symm, h, h'⟩

omit U in
/-- The four have both ranks. -/
theorem ranks : ∃ p q, PairO l f g p ∧ PairO l f g q ∧ rr col p = 1 ∧ rr col q = 2 := T.ranks C g

/-- One of the four stays low. -/
theorem low : ∃ q, PairO l f g q ∧ rr col q = 2 ∧ (v - 11 / 4 ≤ (x q).2 ∧ (x q).2 ≤ v - 5 / 2) ∧ (y q).2 ≤ v - 5 / 2 := by
  obtain ⟨-, q, -, hq, -, rq⟩ := ranks (g := g) T C
  have h1 := U.zx q hq
  have h2 := U.zy q hq
  rw [rq] at h1 h2; push_cast at h1 h2
  exact ⟨q, hq, rq, ⟨by linarith, by linarith⟩, by linarith⟩

omit C in
/-- Bounds of all followers. -/
theorem bd (hj : j ≠ l) : (v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v) ∧ v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v := by
  by_cases h1 : j = f
  · rw [h1]; obtain ⟨a1, a2, a3, a4⟩ := U.ff; exact ⟨⟨by linarith, a4⟩, by linarith, by linarith⟩
  by_cases h2 : j = g
  · rw [h2]; exact ⟨U.gx, U.gy⟩
  have h3 := U.zx j ⟨hj, h1, h2⟩
  have h4 := U.zy j ⟨hj, h1, h2⟩
  rcases pair_ranks_two T.hκ j with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] at h3 h4 <;> exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith [h4.1], by linarith [h4.2]⟩

omit C in
/-- **What a level says about one of the four.** -/
theorem val (hj : PairO l f g j) (h : Gd col x Ξ j) : (rr col j = 1 ∧ v - 7 / 4 ≤ Ξ ∧ Ξ ≤ v - 3 / 2 ∧ (Dn col x y v j → Ξ = v - 3 / 2)) ∨ (rr col j = 2 ∧ v - 11 / 4 ≤ Ξ ∧ Ξ ≤ v - 5 / 2) ∨
    (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v ∧ (Dn col x y v j → Ξ = v) ∧ (Ξ = v → (x j).2 = v - rr col j - 1 / 2)) := by
  have h1 := U.zx j hj
  simp only [Gd, row_eq] at h
  have hd : Dn col x y v j → (x j).2 = v - rr col j - 1 / 2 := fun h => by rw [h.2, row_eq]
  rcases h with h | h
  · rcases pair_ranks_two T.hκ j with ⟨r', r⟩ | ⟨r', r⟩ <;> rw [r] at h1 hd
    · exact .inl ⟨r', by linarith, by linarith, fun h' => by linarith [hd h']⟩
    · exact .inr (.inl ⟨r', by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by linarith, by linarith, fun h' => by linarith [hd h'], fun h' => by rw [h, h']⟩)

/-- All four good: the level is `v`. -/
theorem all_level (hG : ∀ j, PairO l f g j → Gd col x Ξ j) : Ξ = v := by
  obtain ⟨p, q, hp, hq, rp, rq⟩ := ranks (g := g) T C
  obtain ⟨a, b, ha, -, -, da, -⟩ := U.two T C
  rcases U.val T hp (hG p hp) with ⟨-, p1, p2, -⟩ | ⟨h, -⟩ | ⟨p1, p2, -⟩
  · rcases U.val T hq (hG q hq) with ⟨h, -⟩ | ⟨-, q1, q2⟩ | ⟨q1, q2, -⟩
    · omega
    · linarith
    · linarith
  · omega
  · rcases U.val T ha (hG a ha) with ⟨-, q1, q2, -⟩ | ⟨-, q1, q2⟩ | ⟨-, -, h, -⟩
    · linarith
    · linarith
    · exact h da

/-- Not all followers are at one height. -/
theorem no_flat (V : ℝ) : ¬ ∀ j, j ≠ l → (x j).2 = V := fun h => by
  obtain ⟨p, q, hp, hq, rp, rq⟩ := ranks (g := g) T C
  have h1 := U.zx p hp
  have h2 := U.zx q hq
  rw [rp, h p hp.1] at h1; rw [rq, h q hq.1] at h2; push_cast at h1 h2
  linarith [h1.1, h2.2]

theorem no_home (H : ℝ) : ¬ SevenOver.HomeX x H := fun ⟨h1, _⟩ => U.no_flat T C H fun j hj => h1 j (C.inn hj)

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨a, b, c, ha, hb, hc, ⟨ia, ib, ic⟩, hab, hac, hbc⟩ := pair_three T.h7 l f g i
  have lb : ∀ d, PairO l f g d → d ≠ i → Dn col x y v d → v - 1 / 2 ≤ M := fun d hd di h' => by
    have h1 := (h.1 d ⟨hd.1, di⟩).2
    rw [h'.2, row_eq] at h1; linarith
  have h1 : v - 1 / 2 ≤ M := by
    rcases U.one C ha hb hc hab hac hbc with h' | h' | h'
    · exact lb a ha ia h'
    · exact lb b hb ib h'
    · exact lb c hc ic h'
  have ub : ∀ d, PairO l f g d → (x d).2 = M - rr col d → M ≤ v - 1 / 2 := fun d hd h' => by linarith [(U.zx d hd).2]
  refine le_antisymm ?_ h1
  by_contra hlt
  have na : (x a).2 ≠ M - rr col a := fun h' => hlt (ub a ha h')
  have nb : (x b).2 ≠ M - rr col b := fun h' => hlt (ub b hb h')
  have nc : (x c).2 ≠ M - rr col c := fun h' => hlt (ub c hc h')
  exact pair_abs C ha.1 hb.1 hc.1 hab hac hbc (h.2 a b ⟨ha.1, ia⟩ ⟨hb.1, ib⟩ na nb) (h.2 a c ⟨ha.1, ia⟩ ⟨hc.1, ic⟩ na nc)

omit T in
/-- **A move keeps the followers.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : PairCrew col x' y l f g v := by
  have dn : ∀ j, Dn col x y v j → Dn col x' y v j := fun j hj => by unfold Dn at hj ⊢; rw [h.fix hj.1]; exact hj
  have nr : ∀ j, j ≠ l → PairNear col x l j → PairNear col x' l j := fun j hj hn i hi hr => by rw [C.same C' hj, C.same C' hi]; exact hn i hi hr
  refine ⟨U.gl, U.gf, U.rf, ⟨U.ff.1, U.ff.2.1, h.ge U.ff.2.2.1 le_rfl, h.le U.ff.2.2.2 (U.ff.2.2.1.trans U.ff.2.2.2)⟩, fun j hj => ⟨h.ge (U.zx j hj).1 (U.zy j hj).1, h.le (U.zx j hj).2 (U.zy j hj).2⟩, U.zy,
    fun j hj hd => (U.fi j hj fun h' => hd (dn j h')).imp_right (nr j hj.1), ⟨h.ge U.gx.1 U.gy.1, h.le U.gx.2 U.gy.2⟩, U.gy, fun h' => ?_, fun h' => ?_, fun ⟨j, hj, hd⟩ => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    by_cases h1 : (x g).2 ≤ v - rr col g - 1 / 2
    · exact absurd (U.hi h1) (not_le.2 hlt)
    · rw [not_le] at h1
      obtain ⟨d, d1, d2⟩ := exists_between (lt_min hlt h1)
      linarith [h.ge (j := g) (b := d) (d2.trans_le (min_le_right _ _)).le (d2.trans_le (min_le_left _ _)).le]
  · refine (U.lo ?_).imp_right fun h1 h2 => nr g U.gl (h1 h2)
    by_contra hno
    push Not at hno
    rcases h' with h' | h'
    · linarith [h.ge hno.1 hno.2]
    · linarith [hno.2]
  · obtain ⟨h1, h2⟩ := U.ob ⟨j, hj, fun h' => hd (dn j h')⟩
    exact ⟨h.le h1 (U.ff.2.2.1.trans h1), h.le h2 (U.hi h2)⟩

end PairCrew

/-! ## A last signal, with the ranks of those that are off their rows -/

/-- **A last signal that moves a follower up**: the others that are off their rows have the rank that this follower takes for its own. -/
theorem pair_kin (C : Fix col x y e l) (h0 : (x l).1 = 0) (hi : i ≠ l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) (hz : z.2 ≠ (x i).2) :
    ∃ (M : ℝ) (k : ℕ), (M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) ∧ Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧ ((x i).2 ≠ M - k → ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ M - rr col j → rr col j = k) := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => C.inn hj
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [ez] at hz
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [h]; ring)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    exact (sig_facts ho (C.onc hi) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
  have hot : ∀ {j}, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have hOne := hR.1
  have hpat := SevenSpanMid.pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => hot hj.2) (fun j hj => (inn hj.1).foll) hOne
  obtain ⟨own1, own2⟩ := hOne.1.2.1 _ hself (inn hi).foll
  have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
  have er : row Ξ (rk (palette col) c') = Ξ - 1 / 2 - (rk (palette col) c' : ℕ) := by unfold row; ring
  rw [eo] at own1 own2
  have r0 : 0 ≤ row Ξ (rk (palette col) c') := by
    by_contra hneg
    obtain ⟨b, hb, hcl, h3⟩ := own2 (by linarith [not_le.1 hneg] : -(row Ξ (rk (palette col) c')) ≠ 0)
    obtain rfl := (base_odd ho).1 hb
    have := (h3.resolve_right fun h => h.2 (SevenSpanOdd.own_mid _)).1
    rw [eo] at this
    linarith [not_le.1 hneg]
  have r1 : row Ξ (rk (palette col) c') ≤ 1 / 4 := by linarith [(abs_le.1 own1).1]
  refine ⟨Ξ + (x i).2 - 1 / 2, rk (palette col) c', ⟨by linarith, by linarith⟩, hpat, fun hne j hj hji hjx => ?_⟩
  have h1 : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') ≠ 0 := by
    rw [eo]; exact fun h => hne (by linarith)
  have h2 : off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 := by
    have : off (palette col) Ξ (lower (x i).2 x j, col j) = (x j).2 - (Ξ + (x i).2 - 1 / 2 - rr col j) := by unfold off row lower; simp only; ring
    rw [this]; exact sub_ne_zero.2 hjx
  have := hOne.2 _ (hot hji) _ hself (inn hj).foll (inn hi).foll h2 h1
  exact congrArg (rk (palette col)) this

end grid

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v M : ℝ}

/-! ## The leader -/

/-- The leader is on a ray of the signals of `v` and stays on it. -/
def PairRay (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := ∃ q t t', Ray col x l (y l) v q t t'

/-- **Heights** of a leader that breaks, inside `2/5`: horizontally, with a follower more than `3/4` below; or far below all followers. -/
def PairHeight (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ((x l).1 ≠ 0 ∨ (y l).1 ≠ 0) → (|(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5) →
    ((y l).2 = (x l).2 ∧ v - 2 < (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4 ∧ (y j).2 < (x l).2 - 3 / 4) ∨
      ((x l).2 ≤ v - 13 / 4 ∧ (y l).2 ≤ v - 13 / 4 ∧ (|(x l).1| ≤ 2 / 5 → |(y l).1| ≤ 2 / 5))

/-- **The leader.**  It is on a ray of `v`, or on its way outwards or on the middle column.  On the middle column it does not come up from the lowest row, and a follower goes up only if the leader is not above the lowest row, or the follower is not far below
the upper row. -/
structure PairLead (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  xl : v - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  ld : PairRay col x y l v ∨ (Free x l (y l) ∧ PairHeight x y l v)
  up : (x l).1 = 0 → (x l).2 ≤ v - 5 / 2 → (y l).2 ≤ v - 5 / 2
  rs : ∀ j, j ≠ l → (x j).2 < (y j).2 → ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨ v - 7 / 4 ≤ (x j).2

/-- **Where the leader is while `f` is not below its right row**, if the leader has the rank `2` and `g` the rank `1`: not above the lowest row; or a follower rests `1/4` below the lowest row, and then `g` has left its row when the leader is beside the
middle column and low, and neither `f` nor `g` is above its row; or near the level, and then, while `g` has not left its row but will, the leader is at the height `v`, or on a ray of `v`, or beside the middle column, where the four others rest or one of them has left its row. -/
def PairWhere (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (v : ℝ) : Prop :=
  ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨
    ((∃ q, PairO l f g q ∧ rr col q = 2 ∧ (x q).2 = v - 11 / 4 ∧ y q = x q) ∧ ((x f).2 ≤ v - 3 / 2 ∧ (x g).2 ≤ v - 3 / 2 ∧ ((y g).2 ≤ (x g).2 ∨ (y g).2 ≤ v - 5 / 2)) ∧
      ((x l).1 ≠ 0 ∨ (y l).1 ≠ 0 → (x g).2 < v - 3 / 2 ∨ (v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2))) ∨
    ((v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2) ∧ (v - 3 / 2 ≤ (x g).2 → (y g).2 < (x g).2 →
      ((x l).2 = v ∧ (y l).2 = v) ∨ PairRay col x y l v ∨ ((x l).1 ≠ 0 ∧ ∀ j, PairO l f g j → Dn col x y v j) ∨
        ((x l).1 ≠ 0 ∧ ∃ q, PairO l f g q ∧ rr col q = 2 ∧ (x q).2 < v - 5 / 2)))

/-- **Where the leader is, less than `2/5` from the middle column.** -/
structure PairGap (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (v : ℝ) : Prop where
  h1 : rr col l = 1 → |(x l).1| < 2 / 5 → v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2
  h2 : rr col g = 2 → v - 5 / 2 < (x g).2 → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  h3 : rr col l = 2 → rr col g = 1 → v - 3 / 2 ≤ (x f).2 → |(x l).1| < 2 / 5 → PairWhere col x y l f g v

/-- **The state**: `f` and `g` have been called, `f` for the wrong rank `2`, and no third robot has been. -/
structure PairSt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (v : ℝ) : Prop where
  U : PairCrew col x y l f g v
  L : PairLead col x y l v
  W : PairGap col x y l f g v

theorem PairRay.high (h : PairRay col x y l v) (C : Fix col x y e l) : v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2 ∧ |(x l).1| ≤ 1 / 3 ∧ |(y l).1| ≤ 1 / 3 ∧ (x l).2 ≤ v ∧ (y l).2 ≤ v := by
  obtain ⟨q, t, t', hq, t0, t1, s0, s1, hx, hy⟩ := h
  obtain ⟨-, a1, a2, a3⟩ := C.ray hq t0 t1 hx
  obtain ⟨-, b1, b2, b3⟩ := C.ray hq s0 s1 hy
  exact ⟨a1, b1, a3, b3, a2, b2⟩

/-- On a ray of `v` the leader is lower than `v`, if it is not on the middle column. -/
theorem PairRay.off (h : PairRay col x y l v) (C : Fix col x y e l) : (x l).1 = 0 ↔ (x l).2 = v := by
  obtain ⟨q, t, t', hq, t0, t1, s0, s1, hx, hy⟩ := h
  obtain ⟨-, d2, -, d4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [hx]; unfold onWay; simp only; ring
  have e2 : (x l).2 = v + t * ((signalFor col x 0 v q).2 - v) := by rw [hx]; rfl
  rw [e1, e2]
  constructor
  · intro h
    rw [(mul_eq_zero.1 h).resolve_right d4]; ring
  · intro h
    have : t * ((signalFor col x 0 v q).2 - v) = 0 := by linarith
    rw [(mul_eq_zero.1 this).resolve_right (by linarith)]; ring

/-- The leader is beside the middle column and does not go nearer to it than `2/5` from outside. -/
theorem pair_beyond (h : Free x l z) (hx : 2 / 5 ≤ |(x l).1|) : 2 / 5 ≤ |z.1| := by
  rcases h with ⟨h0, -⟩ | ⟨h, -⟩
  · rw [h0, abs_zero] at hx; norm_num at hx
  · exact h.far hx

namespace PairSt

variable (I : PairSt col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include I T C

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨g', hg', -, g2, -⟩ := I.U.low T C
  have h4 := h3 g' (C.inn hg'.1)
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - 13 / 4 := by
    rcases I.L.ld with hR | ⟨hF, hH⟩
    · have := (hR.high C).2.2.1; linarith
    rcases hH (.inl h0) (.inl h1.le) with ⟨-, p, -⟩ | ⟨p, -, q⟩
    · linarith
    · exact ⟨le_antisymm (q h1.le) (pair_beyond hF h1.ge), p⟩
  intro b' l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f' hf => ⟨by rw [h2]; exact h3 f' hf, ?_⟩⟩
  linarith [(I.U.bd T ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).2.1, key.2]

/-- **The level of a view beside the middle column is `v`**, if all followers but `i` are good and `i` is not above the level. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h0 : (x l).1 ≠ 0) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 < Ξ) (h3 : |(x l).1| < 2 / 5) (hi : (x i).2 ≤ Ξ) : Ξ = v := by
  obtain ⟨a, b, c, ha, hb, hc, ⟨ia, ib, ic⟩, hab, hac, hbc⟩ := pair_three T.h7 l f g i
  obtain ⟨p, q, hp, hq, rp, rq⟩ := PairCrew.ranks (g := g) T C
  have G : ∀ {j}, PairO l f g j → j ≠ i → Gd col x Ξ j := fun hj hji => hG _ hj.1 hji
  obtain ⟨d, hd, hdi, dd⟩ : ∃ d, PairO l f g d ∧ d ≠ i ∧ Dn col x y v d := by
    rcases I.U.one C ha hb hc hab hac hbc with h | h | h
    · exact ⟨a, ha, ia, h⟩
    · exact ⟨b, hb, ib, h⟩
    · exact ⟨c, hc, ic, h⟩
  rcases I.U.val T hd (G hd hdi) with ⟨rd, d1, d2, d3⟩ | ⟨rd, d1, d2⟩ | ⟨-, -, d1, -⟩
  · -- the upper row
    exfalso
    have hΞ := d3 dd
    have fi : f ≠ i ∧ g ≠ i := by
      have hqi : q = i := by
        by_contra h
        rcases I.U.val T hq (G hq h) with ⟨h, -⟩ | ⟨-, h, h'⟩ | ⟨h, -⟩
        · omega
        · linarith
        · linarith
      exact ⟨fun h => hq.2.1 (hqi.trans h.symm), fun h => hq.2.2 (hqi.trans h.symm)⟩
    have gf := hG f T.fl fi.1
    have gg := hG g I.U.gl fi.2
    simp only [Gd, row_eq] at gf gg
    obtain ⟨f1, -, f3, -⟩ := I.U.ff
    have gx := I.U.gx.1
    have hf : (x f).2 = v - 3 / 2 := by
      rw [I.U.rf] at gf; push_cast at gf
      rcases gf with h | h <;> linarith
    rcases SevenOddFresh.two_or T.hκ l with rl | rl
    · linarith [(I.W.h1 rl h3).1]
    rcases pair_ranks_two T.hκ g with ⟨rg, rg'⟩ | ⟨rg, rg'⟩ <;> rw [rg'] at gg
    · have hg : (x g).2 = v - 3 / 2 := by rcases gg with h | h <;> linarith
      rcases I.W.h3 rl rg hf.ge h3 with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨⟨h, -⟩, -⟩
      · linarith
      · rcases h (.inl h0) with h | ⟨h, -⟩ <;> linarith
      · linarith
    · have hg : (x g).2 = v - 3 / 2 := by rcases gg with h | h <;> linarith
      linarith [(I.W.h2 rg (by linarith) h3).1]
  · -- the lowest row
    exfalso
    have hpi : p = i := by
      by_contra h
      rcases I.U.val T hp (G hp h) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · linarith
      · omega
      · linarith
    have := (I.U.zx p hp).1
    rw [rp, hpi] at this; push_cast at this
    linarith
  · exact d1 dd

end PairSt

/-! ## One *Look* of a follower -/

/-- **A last signal in the state of the followers.** -/
structure PairSig (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l f g i : Fin n) (z : ℝ × ℝ) (v : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ 2
  nf : i ≠ f
  sd : z.1 = (x i).1
  ow : v - k - 3 / 4 ≤ (x i).2 ∧ (x i).2 ≤ v - k - 1 / 2
  nw : v - k - 3 / 4 ≤ z.2 ∧ z.2 ≤ v - k - 1 / 2
  xf : v - 7 / 4 ≤ (x f).2 ∧ (x f).2 ≤ v - 3 / 2
  xg : i ≠ g → (x g).2 ≤ v - rr col g - 1 / 2
  dn : z.2 < (x i).2 → k = rr col l ∧ (∀ j, j ≠ l → rr col j = k → |(x i).1| ≤ |(x j).1|)
  up : (x i).2 < z.2 → (k = rr col l → (x l).2 = v - k - 1 / 2) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ v - rr col j - 1 / 2 → rr col j = k

theorem PairCrew.sig (U : PairCrew col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 = 0) (hi : i ≠ l) (hyi : y i = x i)
    (hL : Look col x i z) : z = x i ∨ ∃ k, PairSig col x l f g i z v k := by
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, hs⟩
  · exact .inl h
  by_cases hz : z.2 = (x i).2
  · exact .inl (Prod.ext hs.side hz)
  right
  obtain rfl := U.pin T C hs.pat
  obtain ⟨M', k', kn, kp, kq⟩ := pair_kin C h0 hi hW hL hz
  obtain rfl := U.pin T C kp
  obtain ⟨M'', k'', -, -, ln, lp, lu, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz
  obtain rfl := U.pin T C lp
  have ow := hs.own
  have nw := hs.new
  obtain rfl : k = k' := SevenSpanMid.nat_near (by linarith [kn.2]) (by linarith [kn.1])
  obtain rfl : k = k'' := SevenSpanMid.nat_near (by linarith [ln.2]) (by linarith [ln.1])
  have k2 : k ≤ 2 := by rw [← T.hκ]; exact hs.k2
  have k2' : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  obtain ⟨f1, f2, f3, f4⟩ := U.ff
  have nf : i ≠ f := fun h => by
    rw [h] at hyi ow
    rw [← hyi] at ow
    have := hs.k1
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl <;> push_cast at ow <;> linarith
  have xf := hs.pat.1 f ⟨T.fl, nf.symm⟩
  rw [U.rf] at xf; push_cast at xf
  refine ⟨k, hs.k1, k2, nf, hs.side, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by linarith [(hs.pat.1 g ⟨U.gl, h.symm⟩).2], fun h => ?_, fun h => ?_⟩
  · obtain ⟨d1, d2, -⟩ := hs.down h
    refine ⟨d1, fun j hj hr => ?_⟩
    by_cases h' : j = i
    · rw [h']
    · exact d2 j hj h' hr
  · obtain ⟨u1, u2⟩ := lu h
    exact ⟨fun h => by linarith [u2 h], fun j j1 j2 j3 => kq (by linarith) j j1 j2 fun h => j3 (by linarith)⟩

/-- **The followers after a last signal.** -/
theorem PairCrew.last (U : PairCrew col x y l f g v) (T : UnderTeam col l f) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (S : PairSig col x l f g i (y' i) v k) :
    PairCrew col x y' l f g v := by
  have dn : ∀ j, j ≠ i → Dn col x y v j → Dn col x y' v j := fun j hj h => by unfold Dn at h ⊢; rw [hy j hj]; exact h
  have k12 : k = 1 ∨ k = 2 := by have := S.k1; have := S.k2; omega
  obtain ⟨o1, o2⟩ := S.ow
  obtain ⟨w1, w2⟩ := S.nw
  by_cases hig : i = g
  · subst hig
    have od : ∀ j, PairO l f i j → y' j = y j := fun j hj => hy j hj.2.2
    refine ⟨U.gl, U.gf, U.rf, by rw [hy f U.gf.symm]; exact U.ff, U.zx, fun j hj => by rw [od j hj]; exact U.zy j hj, fun j hj h => U.fi j hj fun h' => h (dn j hj.2.2 h'), U.gx, ?_, fun h => ?_, fun h => ?_,
      fun ⟨j, hj, h⟩ => U.ob ⟨j, hj, fun h' => h (dn j hj.2.2 h')⟩⟩
    · rcases k12 with rfl | rfl <;> push_cast at w1 w2 <;> constructor <;> linarith
    · rcases k12 with rfl | rfl <;> rcases pair_ranks_two T.hκ i with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] at h ⊢ <;> push_cast at w1 w2 o1 o2 <;> linarith
    · by_cases h1 : (x i).2 < v - 5 / 2 ∨ (y i).2 < v - 5 / 2
      · exact U.lo h1
      push Not at h1
      have h2 := h.resolve_left (not_lt.2 h1.1)
      obtain ⟨d1, d2⟩ := S.dn (by linarith [h1.1])
      have hk : k = 2 := by
        rcases k12 with rfl | rfl
        · push_cast at w1; linarith
        · rfl
      exact ⟨by omega, fun hr j hj hrj => d2 j hj (by omega)⟩
  · have hO : PairO l f g i := ⟨hi, S.nf, hig⟩
    have z1 := U.zx i hO
    have hk : k = rr col i := by
      rcases k12 with rfl | rfl <;> rcases pair_ranks_two T.hκ i with ⟨r', r⟩ | ⟨r', r⟩ <;> rw [r] at z1 <;> rw [r'] <;> push_cast at o1 o2 <;> linarith
    have hf := hy f S.nf.symm
    have hg := hy g (Ne.symm hig)
    refine ⟨U.gl, U.gf, U.rf, by rw [hf]; exact U.ff, U.zx, fun j hj => ?_, fun j hj h => ?_, U.gx, by rw [hg]; exact U.gy, by rw [hg]; exact U.hi, by rw [hg]; exact U.lo, fun _ => ⟨S.xf.2, S.xg hig⟩⟩
    · by_cases h : j = i
      · rw [h, ← hk]; exact S.nw
      · rw [hy j h]; exact U.zy j hj
    · by_cases h' : j = i
      · subst h'
        rcases lt_trichotomy (y' j).2 (x j).2 with hz | hz | hz
        · obtain ⟨d1, d2⟩ := S.dn hz
          exact ⟨hk.symm.trans d1, fun a ha hr => d2 a ha (hr.trans hk.symm)⟩
        · have : y' j = x j := Prod.ext S.sd hz
          exact U.fi j hj fun h' => h ⟨this, h'.2⟩
        · refine U.fi j hj fun h' => ?_
          rw [h'.2, row_eq, ← hk] at hz; linarith
      · exact U.fi j hj fun h'' => h (dn j h' h'')

/-- The followers when `g` has been called for its right rank. -/
theorem PairCrew.serve (U : PairCrew col x y l f g v) (T : UnderTeam col l f) (hy : ∀ j, j ≠ g → y' j = y j) (h1 : v - rr col g - 1 / 2 ≤ (y' g).2) (h2 : (y' g).2 ≤ (x g).2) : PairCrew col x y' l f g v := by
  have dn : ∀ j, j ≠ g → Dn col x y v j → Dn col x y' v j := fun j hj h => by unfold Dn at h ⊢; rw [hy j hj]; exact h
  have r2 : ((rr col g : ℕ) : ℝ) ≤ 2 := by rcases pair_ranks_two T.hκ g with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r]; norm_num
  refine ⟨U.gl, U.gf, U.rf, by rw [hy f U.gf.symm]; exact U.ff, U.zx, fun j hj => by rw [hy j hj.2.2]; exact U.zy j hj, fun j hj h => U.fi j hj fun h' => h (dn j hj.2.2 h'), U.gx, ⟨by linarith, h2.trans U.gx.2⟩, h2.trans,
    fun h => ?_, fun ⟨j, hj, h⟩ => U.ob ⟨j, hj, fun h' => h (dn j hj.2.2 h')⟩⟩
  rcases h with h | h
  · exact U.lo (.inl h)
  · linarith

/-- **The leader's state when a follower gets a new target.** -/
theorem PairLead.put (L : PairLead col x y l v) (U : PairCrew col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (h : (y' i).2 ≤ (x i).2 ∨ ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨ v - 7 / 4 ≤ (x i).2) : PairLead col x y' l v := by
  have hl := hy l hi.symm
  refine ⟨L.xl, by rw [hl]; exact L.yl, ?_, by rw [hl]; exact L.up, fun j hj hlt => ?_⟩
  · unfold PairRay
    rw [hl]
    refine L.ld.imp_right (And.imp_right fun hH hne hx => ?_)
    rw [hl] at hne hx ⊢
    refine (hH hne hx).imp_left fun ⟨p1, p2, j, j1, j2, j3⟩ => ⟨p1, p2, ?_⟩
    by_cases hj : j = i
    · subst hj
      rcases h with h | ⟨h, -⟩ | h
      · exact ⟨j, j1, j2, by linarith⟩
      · linarith
      · obtain ⟨q, hq, -, ⟨-, q2⟩, q3⟩ := U.low T C
        have hqi : q ≠ j := fun h' => by rw [h'] at q2; linarith
        exact ⟨q, hq.1, by linarith, by rw [hy q hqi]; linarith⟩
    · exact ⟨j, j1, j2, by rw [hy j hj]; exact j3⟩
  · rw [hl]
    by_cases h' : j = i
    · subst h'; exact h.resolve_left (not_le.2 hlt)
    · rw [hy j h'] at hlt; exact L.rs j hj hlt

namespace PairSt

variable (I : PairSt col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include I T C

/-- **A follower looks while the leader is on the middle column.** -/
theorem foll_mid (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 = 0) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    y' = y ∨ (PairSt col x y' l f g v ∧ v - 7 / 4 ≤ (x f).2) := by
  rcases I.U.sig T C hW h0 hi hyi hL with h | ⟨k, S⟩
  · exact .inl (funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj)
  refine .inr ⟨?_, S.xf.1⟩
  have hl := hy l hi.symm
  have U' := I.U.last T hi hyi hy S
  have k12 : k = 1 ∨ k = 2 := by have := S.k1; have := S.k2; omega
  obtain ⟨o1, o2⟩ := S.ow
  obtain ⟨w1, w2⟩ := S.nw
  -- a follower that goes up from the lowest row
  have upl : k = 2 → (x i).2 < (y' i).2 → rr col l = 2 → (x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2 := fun hk h hrl => by
    have := (S.up h).1 (by omega)
    rw [hk] at this; push_cast at this
    exact ⟨by linarith, I.L.up h0 (by linarith)⟩
  have hp : (y' i).2 ≤ (x i).2 ∨ ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨ v - 7 / 4 ≤ (x i).2 := by
    rcases le_or_gt (y' i).2 (x i).2 with h | h
    · exact .inl h
    right
    rcases k12 with hk | hk
    · right; rw [hk] at o1; push_cast at o1; linarith
    left
    refine upl hk h ?_
    rw [hk] at o2 w2; push_cast at o2 w2
    by_cases hig : i = g
    · exact (I.U.lo (.inl (by rw [← hig]; linarith))).1
    · have hO : PairO l f g i := ⟨hi, S.nf, hig⟩
      have z1 := I.U.zx i hO
      rcases pair_ranks_two T.hκ i with ⟨-, r⟩ | ⟨r', r⟩ <;> rw [r] at z1
      · linarith
      · refine (I.U.fi i hO fun h' => ?_).1.symm.trans r'
        have := h'.2
        rw [row_eq, r] at this; linarith
  refine ⟨U', I.L.put I.U T C hi hy hp, by rw [hl]; exact I.W.h1, by rw [hl]; exact I.W.h2, fun rl rg hf hx => ?_⟩
  unfold PairWhere PairRay
  rw [hl]
  rcases I.W.h3 rl rg hf hx with h | ⟨⟨q, hq, rq, q1, q2⟩, hg, h⟩ | ⟨h, h'⟩
  · exact .inl h
  · by_cases hqi : q = i
    · subst hqi
      have hk : k = 2 := by
        rcases k12 with hk | hk
        · rw [hk] at o1; push_cast at o1; linarith
        · exact hk
      rcases le_or_gt (y' q).2 (x q).2 with hz | hz
      · refine .inr (.inl ⟨⟨q, hq, rq, q1, Prod.ext S.sd (le_antisymm hz ?_)⟩, by rw [hy g hq.2.2.symm]; exact hg, h⟩)
        rw [hk] at w1; push_cast at w1; linarith
      · exact .inl (upl hk hz rl)
    · refine .inr (.inl ⟨⟨q, hq, rq, q1, by rw [hy q hqi]; exact q2⟩, ⟨hg.1, hg.2.1, ?_⟩, h⟩)
      by_cases hig : g = i
      · subst hig
        rcases le_or_gt (y' g).2 (x g).2 with hz | hz
        · exact .inl hz
        · right
          have := (S.up hz).2 q hq.1 hqi (by rw [rq]; push_cast; linarith)
          have hk : k = 2 := by omega
          rw [hk] at w2; push_cast at w2; linarith
      · rw [hy g hig]; exact hg.2.2
  · refine .inr (.inr ⟨h, fun hg1 hg2 => ?_⟩)
    have hig : g ≠ i := fun hig => by
      subst hig
      have := (S.dn hg2).1
      have hk : k = 2 := by omega
      rw [hk] at o2; push_cast at o2; linarith
    rw [hy g hig] at hg2
    rcases h' hg1 hg2 with h | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h0 h
    · exact absurd h0 h

/-- **A call beside the middle column** in the state: the level is `v`. -/
theorem call (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hL : Look col x i z) :
    z = x i ∨ ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ x l = sig n (palette col).card 0 v (x i).1 k ∧ (∀ j, j ≠ l → j ≠ i → Gd col x v j) ∧ (x i).2 ≤ v ∧ z.1 = (x i).1 ∧ v - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 := by
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl h
  by_cases hz : z.2 = (x i).2
  · exact .inl (Prod.ext z1 hz)
  obtain ⟨-, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  obtain rfl := I.level T C hG h0 c3.le c2 (by linarith) r2
  unfold row at z2
  exact .inr ⟨k, k1, by rw [← T.hκ]; exact k2, k3, hG, r2, z1, by linarith, lt_of_le_of_ne z3 hz⟩

/-- `g` is called for its right rank: the state stays. -/
theorem serve (h0 : (x l).1 ≠ 0) (hy : ∀ j, j ≠ g → y' j = y j) (h1 : v - rr col g - 1 / 2 ≤ (y' g).2) (h2 : (y' g).2 < (x g).2) : PairSt col x y' l f g v := by
  have hl := hy l I.U.gl.symm
  refine ⟨I.U.serve T hy h1 h2.le, I.L.put I.U T C I.U.gl hy (.inl h2.le), by rw [hl]; exact I.W.h1, by rw [hl]; exact I.W.h2, fun rl rg hf hx => ?_⟩
  unfold PairWhere PairRay
  rw [hl]
  rcases I.W.h3 rl rg hf hx with h | ⟨⟨q, hq, rq, q1, q2⟩, hg, h⟩ | ⟨h, h'⟩
  · exact .inl h
  · exact .inr (.inl ⟨⟨q, hq, rq, q1, by rw [hy q hq.2.2]; exact q2⟩, ⟨hg.1, hg.2.1, .inl h2.le⟩, h⟩)
  · refine .inr (.inr ⟨h, fun _ _ => .inr (.inr (.inl ⟨h0, fun j hj => ?_⟩))⟩)
    unfold Dn
    rw [hy j hj.2.2]
    by_contra hd
    have := (I.U.ob ⟨j, hj, hd⟩).2
    linarith

end PairSt

end grid

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v M : ℝ}

/-! ## A move -/

theorem PairRay.move (h : PairRay col x y l v) (C : Fix col x y e l) (C' : Fix col x' y e l) (hm : Mv x y x') : PairRay col x' y l v := by
  obtain ⟨q, t, t', h⟩ := h
  obtain ⟨β, b0, b1, hβ⟩ := hm l
  exact ⟨q, _, t', h.move C C' b0 b1 hβ⟩

/-- A move keeps the heights. -/
theorem PairHeight.move (H : PairHeight x y l v) (F : Free x l (y l)) (h : Mv x y x') : PairHeight x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have G : (x l).1 = 0 ∨ Out (x l) (y l) (fun _ : Fin n => False) x := F.imp And.left And.left
  intro hne hx
  have hne' : (x l).1 ≠ 0 ∨ (y l).1 ≠ 0 := by
    by_contra hno
    push Not at hno
    rcases hne with h | h
    · exact h (by rw [e1, hno.1, hno.2]; ring)
    · exact h hno.2
  have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
    rcases G with h0 | h1
    · left; rw [h0, abs_zero]; norm_num
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have hx := hx.resolve_right (not_le.2 n2)
    rw [e1, (mix_abs h1.side b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
  rcases H hne' hx' with ⟨p1, p2, j, j1, j2, j3⟩ | ⟨p1, p2, p3⟩
  · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
    exact .inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, j, j1, by rw [e4]; exact SevenOddServed.mv_lt h j2 j3, by rw [e4]; exact j3⟩
  · refine .inr ⟨h.le p1 p2, p2, fun h5 => ?_⟩
    by_contra h6
    rcases G with h0 | h1
    · exact h6 (p3 (by rw [h0, abs_zero]; norm_num))
    · by_cases h7 : |(x l).1| ≤ 2 / 5
      · exact h6 (p3 h7)
      · rw [not_le] at h6 h7
        rw [e1, (mix_abs h1.side b0 b1).1] at h5
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h6.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h7.le)]

theorem pair_min (h : Mv x y x') (j : Fin n) : min (x j).2 (y j).2 ≤ (x' j).2 := h.ge (min_le_left _ _) (min_le_right _ _)

theorem pair_max (h : Mv x y x') (j : Fin n) : (x' j).2 ≤ max (x j).2 (y j).2 := h.le (le_max_left _ _) (le_max_right _ _)

namespace PairSt

variable (I : PairSt col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include I T C

omit T in
/-- **A move keeps the state.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : PairSt col x' y l f g v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have L := I.L
  -- beside the middle column it stays there
  have side : (x l).1 ≠ 0 → PairRay col x y l v ∨ (x' l).1 ≠ 0 := fun h0 => L.ld.imp_right fun ⟨F, _⟩ h' => by
    have := (F.out h0).1.move b0 b1
    rw [← hβ] at this
    have := this.side
    rw [h', zero_mul] at this
    exact lt_irrefl _ this
  have near : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun hx => by
    rcases L.ld with hR | ⟨h0 | h1, -⟩
    · linarith [(hR.high C).2.2.1]
    · rw [h0.1, abs_zero]; norm_num
    · by_contra hn
      have := (h1.1.way b0 b1).2 (not_lt.1 hn)
      rw [← hβ] at this
      linarith
  refine ⟨I.U.move C h C', ⟨⟨h.ge L.xl.1 L.yl.1, h.le L.xl.2 L.yl.2⟩, L.yl, ?_, fun h0 hx => ?_, fun j hj hlt => ?_⟩, ⟨fun rl hx => ?_, fun rg hg hx => ?_, fun rl rg hf hx => ?_⟩⟩
  · exact L.ld.imp (fun hR => hR.move C C' h) fun ⟨F, H⟩ => ⟨F.move b0 b1 hβ, H.move F h⟩
  · by_cases hx0 : (x l).1 = 0
    · by_contra hy
      rw [not_le] at hy
      have h1 : v - 5 / 2 < (x l).2 := not_le.1 fun h1 => absurd (L.up hx0 h1) (not_le.2 hy)
      have := pair_min h l
      rcases min_choice (x l).2 (y l).2 with h2 | h2 <;> rw [h2] at this <;> linarith
    · rcases side hx0 with hR | h1
      · linarith [((hR.move C C' h).high C').1]
      · exact absurd h0 h1
  · have hlt' : (x j).2 < (y j).2 := not_le.1 fun h' => absurd (h.ge h' le_rfl) (not_le.2 hlt)
    exact (L.rs j hj hlt').imp (fun ⟨p, q⟩ => ⟨h.le p q, q⟩) fun p => h.ge p (p.trans hlt'.le)
  · obtain ⟨p, q⟩ := I.W.h1 rl (near hx)
    exact ⟨h.ge p q, q⟩
  · have hg' : v - 5 / 2 < (x g).2 := by
      by_contra hn
      have r : v - rr col g - 1 / 2 = v - 5 / 2 := by rw [rg]; push_cast; ring
      have h1 := I.U.hi (by rw [r]; exact not_lt.1 hn)
      rw [r] at h1
      linarith [h.le (not_lt.1 hn) h1]
    obtain ⟨p, q⟩ := I.W.h2 rg hg' (near hx)
    exact ⟨h.ge p q, q⟩
  · have hf' : v - 3 / 2 ≤ (x f).2 := by
      by_contra hn
      linarith [SevenOddServed.mv_lt h (not_le.1 hn) (by linarith [I.U.ff.2.1] : (y f).2 < v - 3 / 2)]
    have r : v - rr col g - 1 / 2 = v - 3 / 2 := by rw [rg]; push_cast; ring
    have hhi := I.U.hi
    rw [r] at hhi
    rcases I.W.h3 rl rg hf' (near hx) with ⟨p, q⟩ | ⟨⟨q, hq, rq, q1, q2⟩, ⟨g1, g2, g3⟩, hs⟩ | ⟨⟨p, q⟩, hs⟩
    · exact .inl ⟨h.le p q, q⟩
    · refine .inr (.inl ⟨⟨q, hq, rq, by rw [h.fix q2]; exact q1, by rw [h.fix q2]; exact q2⟩, ⟨h.le g1 (I.U.ff.2.2.1.trans g1), h.le g2 (hhi g2), ?_⟩, fun hne => ?_⟩)
      · exact g3.imp_left fun h' => h.ge h' le_rfl
      · have hne' : (x l).1 ≠ 0 ∨ (y l).1 ≠ 0 := by
          by_contra hno
          push Not at hno
          rcases hne with h' | h'
          · exact h' (by rw [hβ]; unfold partWay; simp [hno.1, hno.2])
          · exact h' hno.2
        rcases hs hne' with h' | ⟨h1, h2⟩
        · exact .inl (SevenOddServed.mv_lt h h' (by rcases g3 with h'' | h'' <;> linarith))
        · exact .inr ⟨h.ge h1 h2, h2⟩
    · refine .inr (.inr ⟨⟨h.ge p q, q⟩, fun hg1 hg2 => ?_⟩)
      have hg3 := h.lt hg2
      have hg4 : v - 3 / 2 ≤ (x g).2 := hg1.trans (h.le le_rfl hg3.le)
      rcases hs hg4 hg3 with ⟨h1, h2⟩ | hR | ⟨h0, h1⟩ | ⟨h0, q', hq, rq, h1⟩
      · exact .inl ⟨le_antisymm (h.le h1.le h2.le) (h.ge h1.ge h2.ge), h2⟩
      · exact .inr (.inl (hR.move C C' h))
      · rcases side h0 with hR | h0
        · exact .inr (.inl (hR.move C C' h))
        · exact .inr (.inr (.inl ⟨h0, fun j hj => by
            have hd := h1 j hj
            unfold Dn at hd ⊢; rw [h.fix hd.1]; exact hd⟩))
      · rcases side h0 with hR | h0
        · exact .inr (.inl (hR.move C C' h))
        · refine .inr (.inr (.inr ⟨h0, q', hq, rq, ?_⟩))
          have : (y q').2 ≤ (x q').2 := by
            by_contra hlt
            rcases I.L.rs q' hq.1 (not_le.1 hlt) with ⟨h', -⟩ | h' <;> linarith
          exact SevenOddServed.mv_lt h h1 (by linarith)

/-! ## One *Look* of the leader -/

omit C in
/-- The leader with a new target. -/
theorem steer (hy : ∀ j, j ≠ l → y' j = y j) (h1 : v - 35 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) (h2 : PairRay col x y' l v ∨ (Free x l (y' l) ∧ PairHeight x y' l v))
    (h3 : (y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) (h4 : PairGap col x y' l f g v) : PairSt col x y' l f g v := by
  have key : (x l).2 ≤ v - 5 / 2 → (y' l).2 ≤ v - 5 / 2 := fun h => by rcases h3 with h' | h' <;> linarith
  have dn : ∀ j, j ≠ l → (Dn col x y' v j ↔ Dn col x y v j) := fun j hj => by unfold Dn; rw [hy j hj]
  have U := I.U
  have hg := hy g U.gl
  refine ⟨⟨U.gl, U.gf, U.rf, ?_, U.zx, fun j hj => by rw [hy j hj.1]; exact U.zy j hj, fun j hj => by rw [dn j hj.1]; exact U.fi j hj, U.gx, by rw [hg]; exact U.gy, by rw [hg]; exact U.hi, by rw [hg]; exact U.lo,
    fun ⟨j, hj, h⟩ => U.ob ⟨j, hj, by rw [← dn j hj.1]; exact h⟩⟩, ⟨I.L.xl, h1, h2, fun _ => key, fun j hj hlt => ?_⟩, h4⟩
  · rw [hy f T.fl]; exact U.ff
  · rw [hy j hj] at hlt
    exact (I.L.rs j hj hlt).imp_left fun h => ⟨h.1, key h.1⟩

end PairSt

end grid

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v M : ℝ}

/-- `lead_look` and `snd_of` for a leader that need not rest. -/
theorem pair_ctx (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) : Ctx col x (fun j => ((x j).1, (x j).2 + 1)) e l := by
  have hne : ¬ (fun j => ((x j).1, (x j).2 + 1)) = x := fun h => by
    have := congrArg Prod.snd (congrFun h l)
    simp at this
  exact ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩

namespace PairSt

variable (I : PairSt col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include I T C

omit T C in
/-- The leader does not move. -/
theorem still (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (h : y' l = x l) : PairSt col x y' l f g v := by
  have : y' = y := funext fun j => by
    by_cases hj : j = l
    · rw [hj, h, hyl]
    · exact hy j hj
  rw [this]; exact I

/-- The leader goes to a place on a ray of `v`. -/
theorem on_ray (hy : ∀ j, j ≠ l → y' j = y j) (hR : PairRay col x y' l v) : PairSt col x y' l f g v := by
  obtain ⟨q, t, t', hq, t0, t1, s0, s1, hx, hz⟩ := id hR
  obtain ⟨-, a1, a2, a3⟩ := C.ray hq t0 t1 hx
  obtain ⟨-, b1, b2, b3⟩ := C.ray hq s0 s1 hz
  exact I.steer T hy ⟨by linarith, b2⟩ (.inl hR) (.inr (by linarith)) ⟨fun _ _ => ⟨by linarith, by linarith⟩, fun _ _ _ => ⟨a1, b1⟩, fun _ _ _ _ => .inr (.inr ⟨⟨by linarith, by linarith⟩, fun _ _ => .inr (.inl hR)⟩)⟩

/-- **The leader looks on the middle column.** -/
theorem lead_mid (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (h0 : (x l).1 = 0) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    PairSt col x y' l f g v := by
  have K := pair_ctx C hW
  have U := I.U
  have hg := hy g U.gl
  have hx0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  obtain ⟨X1, X2⟩ := I.L.xl
  obtain ⟨q, hq, rq, ⟨q1, q2⟩, q3⟩ := U.low T C
  by_cases hS : Snd col x l
  · rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, a, hV⟩ | hG
    · -- a pattern
      obtain rfl := U.pin T C (i := l) (hV.pat.mono fun j hj => hj.1)
      obtain ⟨-, hs⟩ := (SevenOddPattern.lead_look K h0 hρ hT).resolve_left fun h => h.1 hS
      obtain ⟨z1, z2, z3, z4⟩ := hs _ a hV
      by_cases hc : ∀ j, j ≠ l → col j = a → (x j).2 ≠ v - 1 / 2 - rk (palette col) a - 1 / 4
      · exact I.still hy hyl (z4 hc)
      push Not at hc
      obtain ⟨j, j1, rfl, j2⟩ := hc
      have j2 : (x j).2 = v - 1 / 2 - rr col j - 1 / 4 := j2
      have z2 : v - 1 / 2 - rr col j ≤ (y' l).2 := z2
      have hoff : ∀ i, i ≠ l → rr col i ≠ rr col j → (x i).2 = v - rr col i - 1 / 2 := fun i hi hr => by
        by_contra hne
        exact hr (congrArg (rk (palette col)) (hV.off i hi (by intro h; exact hne (by linarith))).1)
      have xg := (hV.near g U.gl).2
      have xf := (hV.near f T.fl).2
      rw [U.rf] at xf; push_cast at xf
      -- `j` is pending or `g`, or `f`
      have hjO : PairO l f g j → rr col j = rr col l := fun hj => (U.fi j hj fun hd => by
        have := hd.2
        rw [row_eq] at this; linarith).1
      have r2 : ((rr col j : ℕ) : ℝ) ≤ 2 := by rcases pair_ranks_two T.hκ j with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r]; norm_num
      refine I.steer T hy ⟨by linarith, z3.trans X2⟩ (.inr ⟨.inl ⟨h0, .inl z1⟩, fun h => absurd h (by push Not; exact ⟨h0, z1⟩)⟩) (.inl z3) ⟨fun rl _ => ?_, fun rg h => ?_, fun rl rg hf _ => ?_⟩
      · rcases pair_ranks_two T.hκ j with ⟨rj, r⟩ | ⟨rj, r⟩ <;> rw [r] at z2 j2
        · exact ⟨by linarith, by linarith⟩
        exfalso
        by_cases h1 : j = f
        · rw [h1, U.rf] at rj; omega
        by_cases h2 : j = g
        · have := (U.lo (.inl (by rw [← h2]; linarith))).1
          omega
        · have := hjO ⟨j1, h1, h2⟩
          omega
      · rw [rg] at xg; push_cast at xg; linarith
      · rw [rg] at xg; push_cast at xg
        rcases pair_ranks_two T.hκ j with ⟨rj, r⟩ | ⟨rj, r⟩ <;> rw [r] at z2 j2
        · refine .inr (.inr ⟨⟨by linarith, by linarith⟩, fun h _ => ?_⟩)
          exfalso
          by_cases h1 : j = f
          · rw [h1] at j2; linarith
          by_cases h2 : j = g
          · rw [h2] at j2; linarith
          · have := hjO ⟨j1, h1, h2⟩
            omega
        have hO : PairO l f g j := ⟨j1, fun h1 => by rw [h1, U.rf] at rj; omega, fun h2 => by rw [h2, rg] at rj; omega⟩
        have eg := hoff g U.gl (by omega)
        have hz := U.zy j hO
        rw [r] at hz
        rcases le_or_gt (y j).2 (x j).2 with h | h
        · refine .inr (.inl ⟨⟨j, hO, rj, by linarith, ?_⟩, ⟨by linarith, by linarith, .inl ?_⟩, fun h => absurd h (by push Not; exact ⟨h0, z1⟩)⟩)
          · rw [hy j j1]; exact Prod.ext (C.yx j1) (le_antisymm h (by linarith))
          · rw [hg]; exact (U.hi eg.le).trans eg.ge
        · rcases I.L.rs j j1 h with ⟨h', -⟩ | h'
          · exact .inl ⟨h', z3.trans h'⟩
          · linarith
    · -- a level
      have hv : (x l).2 = v := U.all_level T C fun j hj => hG j hj.1
      have hxl : x l = (0, v) := Prod.ext h0 hv
      have hray : ∀ {q β}, q ≠ l → 0 ≤ β → β ≤ 1 → y' l = onWay 0 v (signalFor col x 0 v q) β → PairSt col x y' l f g v := fun {q β} hq b0 b1 h =>
        I.on_ray T C hy ⟨q, 0, β, hq, le_rfl, zero_le_one, b0, b1, by rw [way_mid]; exact hxl, h⟩
      rw [hv] at hG
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K' | ⟨-, hD⟩
      · exact absurd h0 h
      · have z2 : (y' l).2 = (x l).2 := by
          by_contra hne
          linarith [K'.dn hx0 (lt_of_le_of_ne K'.le hne) q hq.1]
        by_cases z1 : (y' l).1 = 0
        · exact I.still hy hyl (Prod.ext (z1.trans h0.symm) z2)
        rw [hv] at z2
        exact I.steer T hy ⟨by linarith, z2.le⟩ (.inr ⟨.inl ⟨h0, .inr (z2.trans hv.symm)⟩, fun _ _ => .inl ⟨z2.trans hv.symm, by linarith, q, hq.1, by linarith, by rw [hy q hq.1]; linarith⟩⟩) (.inr (by linarith))
          ⟨fun _ _ => ⟨by linarith, by linarith⟩, fun _ _ _ => ⟨by linarith, by linarith⟩, fun _ _ _ _ => .inr (.inr ⟨⟨by linarith, by linarith⟩, fun _ _ => .inl ⟨hv, z2⟩⟩)⟩
      rcases hD with h | ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩⟩
      · exact I.still hy hyl h
      · obtain rfl := U.pin T C (i := l) (hP.mono fun j hj => hj.1)
        have hE : ∀ j, j ≠ l → (x j).2 = v - 1 / 2 - rr col j := fun j hj => by
          have h1 := (hP.1 j hj).2
          have := rr_one col j
          rcases hG j hj with h | h
          · linarith
          · rw [row_eq] at h; linarith
        obtain ⟨-, hs⟩ := (SevenOddPattern.lead_look K h0 hρ hT).resolve_left fun h => h.1 hS
        have r1 := rr_one col q
        have hV : SevenOddPattern.Vw col x l (v - 1 / 2) (col q) := ⟨mem_palette col q, hP.1, fun j hj h => absurd (hE j hj) h, h0, by rw [hv]; change _ - ((rr col q : ℕ) : ℝ) ≤ _; linarith, by rw [hv]; linarith, .inl (by rw [hv]; ring)⟩
        refine I.still hy hyl ((hs _ _ hV).2.2.2 fun j hj hc h => ?_)
        have : (x j).2 = v - 1 / 2 - rr col j - 1 / 4 := by rw [h]; unfold rr; rw [hc]
        linarith [hE j hj]
      · obtain rfl := U.all_level T C fun j hj => hG' j hj.1
        rcases h with ⟨-, -, q', hq', h⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact hray hq' b0 b1 h
        · exact absurd h0 h
        · exact I.still hy hyl (by rw [h, hxl]; unfold partWay; simp)
  · -- a break
    obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, hβ, hB⟩ := SevenOddMate.breaks_low C hS hW (U.no_home T C) hT
    have hwq := hw q hq.1
    have hj := (U.bd T j1).1
    have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
    rw [h0] at e1
    rw [hK, h0, abs_zero] at hB
    have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    -- the places near the level do not change
    have fin : (y' l).2 ≤ (x l).2 → v - 35 / 4 ≤ (y' l).2 → Free x l (y' l) → PairHeight x y' l v → ((y' l).2 = (x l).2 ∨ (x l).2 ≤ v - 7 / 4) →
        ((y' l).1 = 0 ∨ (x l).2 ≤ v - 5 / 2 ∨ (y' l).2 = (x l).2 ∧ v - 2 < (x l).2) → PairSt col x y' l f g v := fun z1 z2 hF hH h1 h2 => by
      have up : ∀ {b}, v - 7 / 4 < b → b ≤ (x l).2 → b ≤ (x l).2 ∧ b ≤ (y' l).2 := fun hb h => ⟨h, by
        rcases h1 with h1 | h1
        · rw [h1]; exact h
        · linarith⟩
      refine I.steer T hy ⟨z2, z1.trans X2⟩ (.inr ⟨hF, hH⟩) (.inl z1) ⟨fun rl h => up (by linarith) (I.W.h1 rl h).1, fun rg h h' => up (by linarith) (I.W.h2 rg h h').1, fun rl rg hf h => ?_⟩
      rcases I.W.h3 rl rg hf h with ⟨h, -⟩ | ⟨⟨p, hp, rp, p1, p2⟩, ⟨g1, g2, g3⟩, -⟩ | ⟨⟨p1, -⟩, hs⟩
      · exact .inl ⟨h, z1.trans h⟩
      · by_cases hlow : (x l).2 ≤ v - 5 / 2
        · exact .inl ⟨hlow, z1.trans hlow⟩
        refine .inr (.inl ⟨⟨p, hp, rp, p1, by rw [hy p hp.1]; exact p2⟩, ⟨g1, g2, by rw [hg]; exact g3⟩, fun hne => ?_⟩)
        rcases h2 with h2 | h2 | ⟨h2, h3⟩
        · exact absurd hne (by push Not; exact ⟨h0, h2⟩)
        · exact absurd h2 hlow
        rcases lt_or_ge (x g).2 (v - 3 / 2) with h4 | h4
        · exact .inl h4
        rcases lt_or_ge (x l).2 (v - 3 / 2) with h5 | h5
        swap
        · exact .inr ⟨h5, by rw [h2]; exact h5⟩
        -- then the view is good
        exfalso
        have rp' : ((rr col p : ℕ) : ℝ) = 2 := by rw [rp]; norm_num
        have rg' : ((rr col g : ℕ) : ℝ) = 1 := by rw [rg]; norm_num
        have rf' : ((rr col f : ℕ) : ℝ) = 1 := by rw [U.rf]; norm_num
        refine hS (SevenOddPattern.snd_of C.ho C.hn C.tw C.hc C.hl (M := v - 1 / 2) (a := col p) ⟨mem_palette col p, fun i hi => ?_, fun i hi hne => ?_, h0, ?_, by linarith, .inr (.inr ⟨p, hp.1, rfl, ?_⟩)⟩)
        · by_cases i1 : i = f
          · rw [i1, rf']; constructor <;> linarith
          by_cases i2 : i = g
          · rw [i2, rg']; constructor <;> linarith
          · have := U.zx i ⟨hi, i1, i2⟩
            constructor <;> linarith [this.1, this.2]
        · by_cases i1 : i = f
          · rw [i1, rf'] at hne; exact absurd (by linarith) hne
          by_cases i2 : i = g
          · rw [i2, rg'] at hne; exact absurd (by linarith) hne
          obtain ⟨r1, r2⟩ := U.fi i ⟨hi, i1, i2⟩ fun hd => hne (by rw [hd.2, row_eq]; ring)
          exact ⟨SevenSpanMid.rr_col (r1.trans (rl.trans rp.symm)), fun p' hp' hc => r2 p' hp' (by unfold rr; rw [hc])⟩
        · change _ - ((rr col p : ℕ) : ℝ) ≤ _
          rw [rp']; linarith [not_le.1 hlow]
        · change _ = _ - ((rr col p : ℕ) : ℝ) - _
          rw [rp', p1]; ring
      · rcases h1 with h1 | h1
        swap
        · linarith
        refine .inr (.inr ⟨⟨p1, by rw [h1]; exact p1⟩, fun h3 h4 => ?_⟩)
        rw [hg] at h4
        rcases hs h3 h4 with ⟨h5, -⟩ | hR | ⟨h5, -⟩ | ⟨h5, -⟩
        · exact .inl ⟨h5, by rw [h1]; exact h5⟩
        · have := (hR.off C).1 h0
          exact .inl ⟨this, by rw [h1]; exact this⟩
        · exact absurd h0 h5
        · exact absurd h0 h5
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨h, ⟨⟨-, h'⟩, rfl⟩ | ⟨h', rfl⟩⟩⟩
    · norm_num at h
    · -- far below
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have z1 : (y' l).1 = β * s * (2 / 5) := by rw [e1]; ring
      have za : |(y' l).1| ≤ 2 / 5 := by rw [z1, abs_mul, abs_mul, as, abs_of_nonneg b0, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
      exact fin z2.le (by rw [z2]; exact X1) (.inl ⟨h0, .inr z2⟩) (fun _ _ => .inr ⟨by linarith, by linarith, fun _ => za⟩) (.inl z2) (.inr (.inl (by linarith)))
    · -- sideways
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have hv : v - 2 < (x l).2 := by linarith
      have wit : ∃ p, p ≠ l ∧ (x p).2 < (x l).2 - 3 / 4 ∧ (y p).2 < (x l).2 - 3 / 4 := by
        by_cases hge : (y j).2 < (x l).2 - 3 / 4
        · exact ⟨j, j1, by linarith, hge⟩
        rcases I.L.rs j j1 (by linarith [not_lt.1 hge]) with ⟨h, -⟩ | h
        · linarith
        · exact ⟨q, hq.1, by linarith, by linarith⟩
      obtain ⟨p, p1, p2, p3⟩ := wit
      exact fin z2.le (by rw [z2]; exact X1) (.inl ⟨h0, .inr z2⟩) (fun _ _ => .inl ⟨z2, hv, p, p1, p2, by rw [hy p p1]; exact p3⟩) (.inl z2) (.inr (.inr ⟨z2, hv⟩))
    · -- straight down
      simp only at e1 e2
      have z1 : (y' l).1 = 0 := by rw [e1]; ring
      have hw6 : w < 6 := by linarith [not_le.1 h]
      have hwl : -(3 / 4) ≤ w := by
        by_contra hlt
        exact h' ⟨by norm_num, by linarith [not_le.1 hlt]⟩
      have z2 : (y' l).2 ≤ (x l).2 := by rw [e2]; nlinarith
      have z3 : v - 35 / 4 ≤ (y' l).2 := by rw [e2]; nlinarith
      exact fin z2 z3 (.inl ⟨h0, .inl z1⟩) (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (.inr (by linarith)) (.inl z1)

/-- **The leader breaks beside the middle column.** -/
theorem brk (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (K' : Brk col x l (y' l))
    (hE : PairRay col x y l v → ¬ ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) (hF : 2 / 5 < |(x l).1| → |(y' l).1| ≤ 2 / 5 → (y' l).2 = (x l).2 ∧ (x l).2 ≤ v - 13 / 4) :
    PairSt col x y' l f g v := by
  have U := I.U
  have hg := hy g U.gl
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
  obtain ⟨X1, X2⟩ := I.L.xl
  obtain ⟨q, hq, rq, ⟨q1, q2⟩, q3⟩ := U.low T C
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have yq := hy q hq.1
  -- the old heights
  have old : |(x l).1| ≤ 2 / 5 → (v - 2 < (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4 ∧ (y j).2 < (x l).2 - 3 / 4) ∨ (x l).2 ≤ v - 13 / 4 := fun hx => by
    rcases I.L.ld with hR | ⟨-, hH⟩
    · have := (hR.high C).1
      exact .inl ⟨by linarith, q, hq.1, by linarith, by linarith⟩
    · exact (hH (.inl h0) (.inl hx)).imp And.right And.left
  -- near the level it goes sideways
  have flat : |(x l).1| ≤ 2 / 5 → (∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) → (y' l).2 = (x l).2 := fun hx ⟨j, j1, j2⟩ => by
    rcases hx.lt_or_eq with h | h
    · by_contra hne
      linarith [K'.dn h (lt_of_le_of_ne K'.le hne) j j1]
    · rcases K'.bk (.inl hx) with h' | ⟨h', -⟩ | ⟨-, h', -⟩
      · linarith [hO.far h.ge]
      · exact h'
      · exact h'
  have up : ∀ {b}, v - 7 / 4 < b → |(x l).1| < 2 / 5 → b ≤ (x l).2 → b ≤ (x l).2 ∧ b ≤ (y' l).2 := fun hb hx h =>
    ⟨h, by rw [flat hx.le ⟨q, hq.1, by linarith⟩]; exact h⟩
  refine I.steer T hy ⟨?_, K'.le.trans X2⟩ (.inr ⟨.inr ⟨hO, K'.le⟩, fun _ hp => ?_⟩) (.inl K'.le) ⟨fun rl h => up (by linarith) h (I.W.h1 rl h).1, fun rg h h' => up (by linarith) h' (I.W.h2 rg h h').1, fun rl rg hf hx => ?_⟩
  · have := K'.ge (v - 11 / 4) (fun j hj => (U.bd T hj).1.1) (by rw [hK]; linarith)
    rw [hK] at this; linarith
  · by_cases hx : |(x l).1| ≤ 2 / 5
    · rcases old hx with ⟨p1, i, i1, i2, i3⟩ | p1
      · exact .inl ⟨flat hx ⟨i, i1, i2⟩, p1, i, i1, i2, by rw [hy i i1]; exact i3⟩
      · refine .inr ⟨p1, K'.le.trans p1, fun _ => ?_⟩
        rcases K'.bk (.inl hx) with h' | ⟨-, j, j1, j2⟩ | ⟨h', -⟩
        · exact h'.le
        · linarith [(U.bd T j1).1.1]
        · exact h'.le
    · obtain ⟨h1, h2⟩ := hF (not_le.1 hx) (hp.resolve_left hx)
      exact .inr ⟨h2, by rw [h1]; exact h2, fun h => absurd h hx⟩
  · rcases I.W.h3 rl rg hf hx with ⟨h, -⟩ | ⟨⟨p, hp, rp, p1, p2⟩, ⟨g1, g2, g3⟩, hs⟩ | ⟨⟨p1, -⟩, hs⟩
    · exact .inl ⟨h, K'.le.trans h⟩
    · exact .inr (.inl ⟨⟨p, hp, rp, p1, by rw [hy p hp.1]; exact p2⟩, ⟨g1, g2, by rw [hg]; exact g3⟩, fun _ => (hs (.inl h0)).imp_right fun h => up (by linarith) hx h.1⟩)
    · refine .inr (.inr ⟨up (by linarith) hx p1, fun h3 h4 => ?_⟩)
      rw [hg] at h4
      have done : (∀ j, PairO l f g j → Dn col x y v j) → (x l).1 ≠ 0 ∧ ∀ j, PairO l f g j → Dn col x y' v j := fun h => ⟨h0, fun j hj => by
        have := h j hj
        unfold Dn at this ⊢; rw [hy j hj.1]; exact this⟩
      rcases hs h3 h4 with ⟨h5, -⟩ | hR | ⟨-, h5⟩ | ⟨-, h5⟩
      · exact .inl ⟨h5, by rw [flat hx.le ⟨q, hq.1, by linarith⟩]; exact h5⟩
      · by_cases hall : ∀ j, PairO l f g j → Dn col x y v j
        · exact .inr (.inr (.inl (done hall)))
        push Not at hall
        obtain ⟨j, hj, hd⟩ := hall
        obtain ⟨o1, o2⟩ := U.ob ⟨j, hj, hd⟩
        rw [rg] at o2; push_cast at o2
        by_cases hlow : ∃ q, PairO l f g q ∧ rr col q = 2 ∧ (x q).2 < v - 5 / 2
        · exact .inr (.inr (.inr ⟨h0, hlow⟩))
        exfalso
        push Not at hlow
        refine hE hR fun i hi => ?_
        by_cases i1 : i = f
        · rw [i1, U.rf]; push_cast; linarith
        by_cases i2 : i = g
        · rw [i2, rg]; push_cast; linarith
        have hiO : PairO l f g i := ⟨hi, i1, i2⟩
        by_cases hd' : Dn col x y v i
        · rw [hd'.2, row_eq]
        · have ri : rr col i = 2 := (U.fi i hiO hd').1.trans rl
          have h6 := (U.zx i hiO).2
          have h7 := hlow i hiO ri
          rw [ri] at h6 ⊢; push_cast at h6 ⊢; linarith
      · exact .inr (.inr (.inl (done h5)))
      · exact .inr (.inr (.inr ⟨h0, h5⟩))

/-- **The leader looks beside the middle column.** -/
theorem lead_off (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) :
    PairSt col x y' l f g v := by
  have U := I.U
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have hsee := lead_see C.ho C.hn C.hc C.hl hW hT
  have hsee := hsee.resolve_left fun ⟨_, V, h, _⟩ => U.no_flat T C V h
  by_cases hS : Snd col x l
  · -- the level is `v`
    obtain ⟨hN, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
    obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    have hlt : (x l).2 < Ξ := by
      refine lt_of_le_of_ne r2 fun h => h0 ?_
      have hR : PairRay col x x l Ξ := ⟨q, t, t, hq, t0, t1, t0, t1, ht, ht⟩
      obtain ⟨-, d2, -, -, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
      have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [ht]; rfl
      have : t * ((signalFor col x 0 Ξ q).2 - Ξ) = 0 := by linarith
      rw [ht, (mul_eq_zero.1 this).resolve_right (by linarith), way_mid]
    have hv : Ξ = v := by
      by_cases hj : ∃ j, j ≠ l ∧ ¬ Gd col x Ξ j
      · obtain ⟨j, j1, j2⟩ := hj
        obtain ⟨-, s2, s3⟩ := ((or_assoc.2 (hall j j1)).resolve_left j2)
        refine I.level T C (i := j) (fun i i1 i2 => ?_) h0 r1 hlt (by linarith) s2.le
        rcases or_assoc.2 (hall i i1) with h | ⟨-, -, h⟩
        · exact h
        · exact absurd (C.dec i1 j1 (rk_pos (mem_palette col i)) (rk_le _ _) (rk_pos (mem_palette col j)) (rk_le _ _) h s3).1 i2
      · push Not at hj
        exact U.all_level T C fun j hj' => hj j hj'.1
    subst hv
    have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Ξ) β → PairSt col x y' l f g Ξ := fun β b0 b1 h => by
      have e0 : ((0 : ℝ), Ξ) = onWay 0 Ξ (signalFor col x 0 Ξ q) 0 := way_mid.symm
      have h : y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_mix]
      exact I.on_ray T C hy ⟨q, t, _, hq, t0, t1, by nlinarith, by nlinarith, ht, h⟩
    by_cases hE : ∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2
    · obtain ⟨β, b0, b1, h⟩ := SevenOddSingle.ray_home C hE h0 hS hW (U.no_home T C) hL
      exact home β b0 b1 h
    rcases hsee with K' | ⟨-, hD⟩
    · exact I.brk T C hy h0 K' (fun _ => hE) fun h => by linarith
    rcases hD with h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ', hG', β, b0, b1, h⟩⟩
    · exact I.still hy hyl h
    · obtain ⟨β, b0, b1, h⟩ := h h0
      obtain rfl := U.pin T C (i := l) (hP.mono fun j hj => hj.1)
      exact home β b0 b1 (by rw [h, sub_add_cancel])
    · obtain rfl := U.all_level T C fun j hj => hG' j hj.1
      rcases h with ⟨h, -⟩ | ⟨-, q', hq', s, s0, p1, h⟩ | ⟨-, h⟩
      · exact absurd h h0
      · have c1 := (C.facts (p := signalFor col x 0 Ξ' q') (Ξ := Ξ') hq' (rk_pos (mem_palette col q')) (rk_le _ _) rfl).1
        have s1 : s ≤ 1 := by
          have := SevenOddPrice.ray_rad C hq' p1
          rw [r0] at this
          nlinarith
        have h : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' q') (s + β * (1 - s)) := by
          rw [h, ← way_mix, way_end, ← p1]
        exact I.on_ray T C hy ⟨q', s, _, hq', s0.le, s1, by nlinarith, by nlinarith, p1, h⟩
      · exact home β b0 b1 h
  · have K' : Brk col x l (y' l) := hsee.resolve_right fun h => hS h.1
    refine I.brk T C hy h0 K' (fun hR hE => ?_) fun h1 h2 => ?_
    · obtain ⟨q, t, t', hq, t0, t1, -, -, ht, -⟩ := hR
      exact hS (SevenOddSingle.snd_ray C hE hq t0 t1 ht)
    · obtain ⟨β, s, w, t, -, -, ⟨-, hw⟩, ⟨e1, e2⟩, -, hB⟩ := SevenOddMate.breaks_low C hS hW (U.no_home T C) hT
      obtain ⟨q, hq, -, ⟨-, q2⟩, -⟩ := U.low T C
      have hwq := hw q hq.1
      have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
      rw [hK] at hB
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩
      · linarith
      · exact ⟨by rw [e2]; simp, by linarith⟩
      · linarith
      · simp only [sub_self, mul_zero, add_zero] at e1
        rw [e1] at h2; linarith

end PairSt

end grid

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v M : ℝ}

/-! ## A third call, or a second one for `f` or `g`, ends the state -/

/-- **How the state ends**: the leader has shown a wrong signal and rests on it or leaves it for ever, while two others rest on their rows (`SevenOddRising`); or only `f` is above its row for the target, and the state is one of `SevenOddExact` or `SevenOddMate`. -/
def PairFinish (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) (v : ℝ) : Prop :=
  (∃ i a b k, k ≠ rr col i ∧ (RisingShown col x y l v i a b k ∨ RisingOut col x y l v i a b)) ∨ Ws col x y l v f ∨
    ∃ (u : Fin n → ℝ) (b : Fin n), Crew col u l f ∧ St col x y u l v f b

namespace PairSt

variable (I : PairSt col x y l f g v) (T : UnderTeam col l f) (C : Fix col x y e l)
include I T C

/-- **A follower looks while the leader is beside the middle column**: nothing changes; or `g` is called for its right rank and the state stays; or it ends. -/
theorem foll_off (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    y' = y ∨ (PairSt col x y' l f g v ∧ v - 7 / 4 ≤ (x f).2) ∨ PairFinish col x y' l f v := by
  have U := I.U
  obtain ⟨f1, f2, f3, f4⟩ := U.ff
  rcases I.call T C hW h0 hi hL with h | ⟨k, k1, k2, hs, hG, hxi, z1, z2, z3⟩
  · exact .inl (funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj)
  right
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have k2' : k ≤ (palette col).card := by rw [T.hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2' hs
  have k12 : k = 1 ∨ k = 2 := by omega
  have kr : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have xf : i ≠ f → (x f).2 = v ∨ (x f).2 = v - 3 / 2 := fun h => (hG f T.fl h.symm).imp_right fun h => by rw [h, row_eq, U.rf]; push_cast; ring
  by_cases hk : k = rr col i
  · by_cases i1 : i = f
    · subst i1
      rw [hk, U.rf] at z2; push_cast at z2
      rw [hyi] at f2; linarith
    by_cases i2 : i = g
    · subst i2
      exact .inl ⟨I.serve T C h0 hy (by rw [← hk]; exact z2) z3, by rcases xf i1 with h | h <;> linarith⟩
    · have := (U.zx i ⟨hi, i1, i2⟩).2
      rw [hk] at z2; linarith
  right
  -- the leader is on its way outwards
  have hyl := hy l hi.symm
  obtain ⟨hF, hH⟩ := I.L.ld.resolve_left fun ⟨q, t, t', hR⟩ => hk (hR.sig C hi k1 k2' hs le_rfl).2.2.1
  obtain ⟨hO, -⟩ := hF.out h0
  have yl : (y l).2 = (x l).2 := by
    rcases hH (.inl h0) (.inl (by linarith)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · linarith
  obtain ⟨p, hp, rp, ⟨p1, p2⟩, p3⟩ := U.low T C
  have xr : ∀ j, PairO l f g j → (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => (U.zx j hj).2
  -- two others that rest on their rows are enough
  have pins : ∀ a b, PairO l f g a → PairO l f g b → a ≠ b → a ≠ i → b ≠ i → Dn col x y v a → Dn col x y v b → PairFinish col x y' l f v := fun a b ha hb hab ai bi da db => by
    have ba : RisingBase col x y' l v := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
      · rw [hK]
        by_cases hji : j = i
        · rw [hji]; exact ⟨by linarith [(U.bd T hi).1.1], by linarith⟩
        · rw [hy j hji]; exact ⟨by linarith [(U.bd T hj).1.1], by linarith [(U.bd T hj).2.1]⟩
      · by_cases hji : j = i
        · rw [hji]; exact ⟨by linarith, by linarith⟩
        · rw [hy j hji]; exact ⟨by linarith [(U.bd T hj).1.2], by linarith [(U.bd T hj).2.2]⟩
      · by_cases hji : j = i
        · rw [hji]; exact .inl z3.le
        rw [hy j hji]
        rcases hG j hj hji with h | h
        · exact .inr h.ge
        left
        rw [row_eq] at h
        by_cases j1 : j = f
        · rw [j1]; exact f3
        by_cases j2 : j = g
        · rw [j2] at h ⊢; exact (U.hi h.le).trans h.ge
        · exact ((U.zy j ⟨hj, j1, j2⟩).2).trans h.ge
      · rw [hK]; constructor <;> linarith
      · rw [hyl, hK]; constructor <;> linarith
      · rw [hyl]; exact hO.side.le
      · rw [hyl]; exact hO.far
      · rw [hyl]; exact .inr (.inl ⟨yl, p, hp.1, by linarith⟩)
    have pn : RisingPin col x y' l v i a b := by
      refine ⟨ha.1, ai, ?_, .inr ⟨da.2, hb.1, bi, hab, ?_, db.2⟩⟩
      · rw [hy a ai]; exact da.1
      · rw [hy b bi]; exact db.1
    left
    by_cases hr : y l = x l
    · exact ⟨i, a, b, k, hk, .inl ⟨ba, hi, pn, by rw [hyl]; exact hr, k1, k2', hs, by unfold row; linarith, z3.le, hxi⟩⟩
    refine ⟨i, a, b, k, hk, .inr ⟨ba, hi, pn, h0, by rw [hyl]; exact hO, c1.ge, ?_, fun _ => ⟨k, k1, k2', hs⟩, fun _ _ => ⟨c3.le, by rw [hyl, yl]; exact c3.le⟩⟩⟩
    rw [hyl, ← c1]
    have h1 := (hO.near (by linarith)).1
    have h2 : |(x l).1| ≠ |(y l).1| := fun h => hr (Prod.ext (by
      rcases abs_eq_abs.1 h with h | h
      · exact h.symm
      · have := hO.side
        rw [h] at this; nlinarith [sq_nonneg (y l).1]) yl)
    have h3 := sq_lt_sq.2 (lt_of_le_of_ne h1 h2)
    unfold rad
    rw [yl]; linarith
  by_cases i1 : i = f
  · obtain ⟨a, b, ha, hb, hab, da, db⟩ := U.two T C
    exact pins a b ha hb hab (i1 ▸ ha.2.1) (i1 ▸ hb.2.1) da db
  by_cases i2 : i = g
  · obtain ⟨a, b, ha, hb, hab, da, db⟩ := U.two T C
    exact pins a b ha hb hab (i2 ▸ ha.2.2) (i2 ▸ hb.2.2) da db
  have hiO : PairO l f g i := ⟨hi, i1, i2⟩
  have xi := xr i hiO
  obtain ⟨ri, rfl⟩ : rr col i = 1 ∧ k = 2 := by
    rcases pair_ranks_two T.hκ i with ⟨r', r⟩ | ⟨r', r⟩
    · exact ⟨r', by omega⟩
    · obtain rfl : k = 1 := by omega
      rw [r] at xi; push_cast at z2; linarith
  push_cast at z2
  rw [ri] at xi; push_cast at xi
  -- two others that are off their rows
  have main : ∀ b c, PairO l f g b → PairO l f g c → b ≠ c → ¬ Dn col x y v b → ¬ Dn col x y v c → PairFinish col x y' l f v := fun b c hb hc hbc db dc => by
    right
    obtain ⟨o1, o2⟩ := U.ob ⟨b, hb, db⟩
    have xf : (x f).2 = v - 3 / 2 := (xf i1).resolve_left fun h => by linarith
    have r1 := rr_one col g
    have xg : (x g).2 = v - rr col g - 1 / 2 := by
      rcases hG g U.gl (Ne.symm i2) with h | h
      · linarith
      · rw [h, row_eq]
    have yg := U.hi xg.le
    have hf := hy f (Ne.symm i1)
    have hg := hy g (Ne.symm i2)
    have fx : ∀ j, j ≠ l → v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
      refine ⟨(U.bd T hj).1.1, ?_⟩
      by_cases j1 : j = f
      · rw [j1, U.rf, xf]; push_cast; linarith
      by_cases j2 : j = g
      · rw [j2]; exact xg.le
      · exact xr j ⟨hj, j1, j2⟩
    have fy : ∀ j, j ≠ l → v - 11 / 4 ≤ (y' j).2 ∧ (y' j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
      by_cases j0 : j = i
      · rw [j0, ri]; push_cast; constructor <;> linarith
      rw [hy j j0]
      refine ⟨(U.bd T hj).2.1, ?_⟩
      by_cases j1 : j = f
      · rw [j1, U.rf]; push_cast; linarith
      by_cases j2 : j = g
      · rw [j2]; exact yg
      · exact (U.zy j ⟨hj, j1, j2⟩).2
    have gr : v - rr col g - 1 / 2 ≤ (y g).2 → y' g = x g ∧ (x g).2 = v - rr col g - 1 / 2 := fun h => ⟨by rw [hg]; exact Prod.ext (C.yx U.gl) (by linarith), xg⟩
    have dn : ∀ j, j ≠ i → Dn col x y v j → y' j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := fun j hj h => ⟨by rw [hy j hj]; exact h.1, by rw [h.2, row_eq]⟩
    obtain ⟨rb, -⟩ := U.fi b hb db
    obtain ⟨rc, -⟩ := U.fi c hc dc
    rcases SevenOddFresh.two_or T.hκ l with rl | rl
    · left
      refine ⟨T.fl, by rw [U.rf, T.hκ], by rw [rl, T.hκ]; norm_num, fun j hj hr => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => .inl ?_, .inl (.inl ⟨h0, by rw [hyl]; exact hO⟩)⟩
      · rw [T.hκ] at hr
        have hr' : ((palette col).card : ℝ) = rr col j := by rw [hr, T.hκ]
        rw [hr']
        by_cases j1 : j = f
        · rw [j1, U.rf] at hr; omega
        by_cases j2 : j = g
        · subst j2
          refine gr (not_lt.1 fun h => ?_)
          rw [hr] at h; push_cast at h
          have := (U.lo (.inr (by linarith))).1
          omega
        · refine dn j (fun h => by rw [h, ri] at hr; omega) ?_
          by_contra hd
          have := (U.fi j ⟨hj, j1, j2⟩ hd).1
          omega
      · intro j hj; rw [hK]; exact ⟨by linarith [(fx j hj).1], (fx j hj).2⟩
      · intro j hj; rw [hK]; exact ⟨by linarith [(fy j hj).1], (fy j hj).2⟩
      · rw [hf, hK]; linarith
      · rw [hK]; constructor <;> linarith
      · rw [hyl, hK]; constructor <;> linarith
      · rw [hyl, hK]; constructor <;> linarith
    · right
      have rest : ∀ j, j ≠ l → (y' j).2 ≤ (x j).2 := fun j hj => by
        by_cases j0 : j = i
        · rw [j0]; exact z3.le
        have h1 := (fy j hj).2
        rcases hG j hj j0 with h | h
        · have := rr_one col j; linarith
        · rw [h, row_eq]; exact h1
      refine ⟨fun j => (x j).1, i, SevenOddMate.crew_seven C T.h7.ge T.hκ T.fl U.rf rl hb.1 hc.1 hbc (rb.trans rl) (rc.trans rl),
        ⟨⟨fun _ _ => rfl, fun j ⟨hj, j1, hr⟩ j0 => ?_, fx, fy, ⟨by linarith, by linarith⟩, by rw [hyl]; exact ⟨by linarith, by linarith⟩, fun _ _ => .inl ⟨c3.le, by rw [hyl, yl]; exact c3.le⟩, fun h => absurd h h0,
          fun j hj hlt => absurd hlt (not_lt.2 (rest j hj)), .inr ⟨⟨hi, i1, .inl ri⟩, ri, h0, by rw [hyl]; exact hO, ?_⟩⟩, by rw [hf]; linarith⟩⟩
      · have far : rr col j = 2 → ¬ PairNear col x l j := fun h2 hn => by
          rcases hr with h | ⟨i', a1, a2, a3⟩
          · omega
          · linarith [hn i' a1 (a2.trans h2.symm)]
        by_cases j2 : j = g
        · subst j2
          refine gr (not_lt.1 fun h => ?_)
          rcases pair_ranks_two T.hκ j with ⟨r', r⟩ | ⟨r', r⟩ <;> rw [r] at h xg
          · rcases I.W.h3 rl r' xf.ge (by linarith) with ⟨h1, -⟩ | ⟨⟨q, hq, rq, q1, -⟩, -⟩ | ⟨-, h1⟩
            · linarith
            · rcases hG q hq.1 (fun h => by rw [h, ri] at rq; omega) with h2 | h2
              · linarith
              · rw [row_eq, rq] at h2; push_cast at h2; linarith
            · rcases h1 (by linarith) (by linarith) with ⟨h1, -⟩ | ⟨q, t, t', hR⟩ | ⟨-, h1⟩ | ⟨-, q, hq, rq, h1⟩
              · linarith
              · exact hk (hR.sig C hi k1 k2' hs le_rfl).2.2.1
              · exact db (h1 b hb)
              · rcases hG q hq.1 (fun h => by rw [h, ri] at rq; omega) with h2 | h2
                · linarith
                · rw [row_eq, rq] at h2; push_cast at h2; linarith
          · exact far r' ((U.lo (.inr (by linarith))).2 r')
        · refine dn j j0 ?_
          by_contra hd
          obtain ⟨r1, r2⟩ := U.fi j ⟨hj, j1, j2⟩ hd
          exact far (r1.trans rl) r2
      · rw [T.hκ] at hs
        rw [← hs]
        exact ⟨mul_self_pos.2 h0, le_rfl, fun _ => le_rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, ⟨ia, ib, ic⟩, hab, hac, hbc⟩ := pair_three T.h7 l f g i
  by_cases da : Dn col x y v a <;> by_cases db : Dn col x y v b <;> by_cases dc : Dn col x y v c
  · exact pins a b ha hb hab ia ib da db
  · exact pins a b ha hb hab ia ib da db
  · exact pins a c ha hc hac ia ic da dc
  · exact main b c hb hc hbc db dc
  · exact pins b c hb hc hbc ib ic db dc
  · exact main a c ha hc hac da dc
  · exact main a b ha hb hab da db
  · exact main a b ha hb hab da db

end PairSt

end grid

section runs

open SevenQuiet (looks_in)
open SevenOddEnter (Entry Soon NearRow near_of_close rests_of_units)
open SevenOddPrice (entry_fix)
open SevenOddHeld (Going)
open SevenReturns (Stay)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c B v : ℝ} {l f g i j p a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k κ s t u T : ℕ}

/-! ## The run -/

/-- The state at time `t` is `PairSt`. -/
abbrev PairStAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop := PairSt w.1.col (plc r α c t) (tgt r α c t) l f g v

/-- The state at time `t` is `PairFinish`. -/
abbrev PairFinishAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop := PairFinish w.1.col (plc r α c t) (tgt r α c t) l f v

/-- **One event**: the state ends, or it stays, and then `f` does not get a new target, and after `f` has come to rest no follower gets one. -/
theorem pair_one_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hS : Stay r α c e t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (C' : Fix w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) e l) (T : UnderTeam w.1.col l f)
    (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : PairStAt r α c v l f g t) :
    PairFinishAt r α c v l f (t + 1) ∨ (PairStAt r α c v l f g (t + 1) ∧
      ∀ j, j ≠ l → (j = f ∨ tgt r α c t f = plc r α c t f) → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) := by
  have hρ : 0 < δ / α := div_pos hδ hS.1
  rcases event hδ hr hn h2 hS with ⟨h1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
  · right
    unfold PairStAt
    rw [h1] at C' ⊢
    exact ⟨I.move C hm C', fun j _ _ h => by rw [hm.fix h]; exact h⟩
  · have hL : Look w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := by
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    unfold PairStAt PairFinishAt
    rw [h3]
    by_cases hi : i = l
    · subst hi
      refine .inr ⟨?_, fun j hj _ h => by rw [h4 j hj]; exact h⟩
      by_cases h0 : (plc r α c t i).1 = 0
      · exact I.lead_mid T C hW h4 h1 h0 hρ hT
      · exact I.lead_off T C hW h4 h1 h0 hT
    -- a follower that gets a new target in the state
    have key : tgt r α c (t + 1) = tgt r α c t ∨ (PairSt w.1.col (plc r α c t) (tgt r α c (t + 1)) l f g v ∧ v - 7 / 4 ≤ (plc r α c t f).2) →
        PairSt w.1.col (plc r α c t) (tgt r α c (t + 1)) l f g v ∧
          ∀ j, j ≠ l → (j = f ∨ tgt r α c t f = plc r α c t f) → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c t j := fun h => by
      rcases h with h | ⟨h, hx⟩
      · rw [h]; exact ⟨I, fun j _ _ h => h⟩
      · refine ⟨h, fun j _ hj hr => ?_⟩
        have hf : tgt r α c t f = plc r α c t f := by
          rcases hj with h | h
          · rw [← h]; exact hr
          · exact h
        have := I.U.ff.2.1
        rw [hf] at this; linarith
    by_cases h0 : (plc r α c t l).1 = 0
    · exact .inr (key (I.foll_mid T C hW h0 hi h1 h4 hL))
    · rcases I.foll_off T C hW h0 hi h1 h4 hL with h | h | h
      · exact .inr (key (.inl h))
      · exact .inr (key (.inr h))
      · exact .inl h

/-- **Two called robots, `f` for the wrong rank `2` with its target below its right row: within eleven epochs the start is over or all robots rest**, near the row, `n = 7`, two colours. -/
theorem pair_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (I : PairStAt r α c v l f g s) (hE : r.EpochsBetween 11 s T) : Soon r α c (v * α) s T := by
  by_contra hno
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨hα, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hα, he⟩
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 hst
  have C : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t ht =>
    ⟨ho, hn, h2, w.2.2.2, fun j => ((st t ht).2 j).1, fun j => ((st t ht).2 j).2, SevenReturns.lead_same hn hst (st t ht) hl⟩
  have hk : ((palette w.1.col).card : ℝ) = 2 := by rw [Q.hκ]; norm_num
  have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
  have goes : ∀ t, s ≤ t → t ≤ T → PairStAt r α c v l f g t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun t t1 t2 I => by
    refine SevenOddFresh.goes_of ho hα Q.hκ hv hno t1 t2 (fun i => ?_) (I.settled Q (C t t1))
    by_cases hi : i = l
    · rw [hi]; exact ⟨I.L.xl, I.L.yl⟩
    · obtain ⟨⟨h1, h3⟩, h4, h5⟩ := I.U.bd Q hi
      exact ⟨⟨by linarith, h3⟩, by linarith, h5⟩
  obtain ⟨u3, e3, e4⟩ := epochs_add 3 (b := 8) hE
  obtain ⟨u1, e1, e3⟩ := epochs_add 1 (b := 2) e3
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 1) e3
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  -- the state does not end
  have noend : ∀ t, s ≤ t → t ≤ u3 → ¬ PairFinishAt r α c v l f t := fun t t1 t2 h => by
    have hE' := epochs_earlier t2 e4
    have G : Going r α c v e l (fun j => j ≠ l) t T := by
      refine ⟨hδ, hr, hn, ho, h2, fun q hq => st q (by omega), (C t t1).hl, SevenOddPending.crew_all hn h2 w.2.2.2 l, fun q q1 q2 B => ?_⟩
      have hN : NearRow r α (v * α) q := near_of_close (c := c) hα fun i => by
        change |(plc r α c q i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c q i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
        rw [hk]
        by_cases hi : i = l
        · obtain ⟨a1, a2⟩ := B.xl
          obtain ⟨b1, b2⟩ := B.yl
          rw [hk] at a1 b1
          rw [hi, abs_le, abs_le]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · obtain ⟨a1, a2, a3⟩ := B.fo i hi
          rw [hk] at a1
          rw [abs_le, abs_le]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact ⟨fun h => hno ⟨q, by omega, q2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨q, by omega, q2, .inl (.inr (.inl (B.settled (C q (by omega)) h))), hN⟩⟩
    rcases h with ⟨i, a, b, k, hk', H⟩ | W | ⟨u, b, K, S⟩
    · rcases rising_ends hδ hr ho hn h2 (st t t1).framed (C t t1).hl H (epochs_fewer hE' (by norm_num)) with ⟨q, q1, h⟩ | ⟨h, -⟩
      · exact hno ⟨q, by omega, h⟩
      · exact hk' h
    · refine SevenOddExact.ws_short G (fun p p1 p2 W => SevenOddFresh.goes_of ho hα Q.hκ hv hno (by omega) p2 (fun i => ?_) (W.settled (C p (by omega)))) W hE'
      by_cases hi : i = l
      · have h1 := W.xl
        have h3 := W.yl
        rw [hk] at h1 h3
        rw [hi]; exact ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [h3.1], h3.2⟩
      · have h1 := W.fx i hi
        have h3 := W.fy i hi
        have := rr_one w.1.col i
        rw [hk] at h1 h3
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩
    · exact SevenOddMate.st_short G K.toCrew0 (fun q q1 q2 ⟨b, S⟩ => ⟨(SevenOddMate.st_goes G K.toCrew0 hv t1 hno q1 q2 S).1, (SevenOddMate.st_goes G K.toCrew0 hv t1 hno q1 q2 S).2, fun b S => S.lev K⟩) ⟨b, S⟩ hE'
  have run : ∀ t, s ≤ t → t ≤ u3 → PairStAt r α c v l f g t := fun t t1 t2 => by
    induction t, t1 using Nat.le_induction with
    | base => exact I
    | succ t t1 ih =>
      have I := ih (by omega)
      exact ((pair_one_event hδ hr hn h2 (st t t1) (C t t1) (C (t + 1) (by omega)) Q (goes t t1 (by omega) I).2 I).resolve_left (noend (t + 1) (by omega) t2)).1
  have step : ∀ t, s ≤ t → t + 1 ≤ u3 → ∀ j, j ≠ l → (j = f ∨ tgt r α c t f = plc r α c t f) → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j := fun t t1 t2 => by
    have I := run t t1 (by omega)
    exact ((pair_one_event hδ hr hn h2 (st t t1) (C t t1) (C (t + 1) (by omega)) Q (goes t t1 (by omega) I).2 I).resolve_left (noend (t + 1) (by omega) t2)).2
  -- `f` comes to rest and stays there
  obtain ⟨a, a1, a2, a3⟩ := looks_in e1 f
  have hf : ∀ t, a ≤ t → t ≤ u3 → tgt r α c t f = plc r α c t f := fun t t1 t2 => by
    induction t, t1 using Nat.le_induction with
    | base => exact (look_turn hδ hr hn h2 (st a a1) a3).1
    | succ t t1 ih => exact step t (by omega) t2 f Q.fl (.inl rfl) (ih (by omega))
  -- then the others do
  have hj : ∀ j, j ≠ l → ∀ t, u2 ≤ t → t ≤ u3 → tgt r α c t j = plc r α c t j := fun j hj t t1 t2 => by
    obtain ⟨b, b1, b2, b3⟩ := looks_in e2 j
    have hb : ∀ t, b ≤ t → t ≤ u3 → tgt r α c t j = plc r α c t j := fun t t1 t2 => by
      induction t, t1 using Nat.le_induction with
      | base => exact (look_turn hδ hr hn h2 (st b (by omega)) b3).1
      | succ t t1 ih => exact step t (by omega) t2 j hj (.inr (hf t (by omega) (by omega))) (ih (by omega))
    exact hb t (by omega) t2
  -- and the leader looks
  obtain ⟨b, b1, b2, b3⟩ := looks_in e3 l
  refine (goes b (by omega) (by omega) (run b (by omega) (by omega))).1 (funext fun j => ?_)
  by_cases h : j = l
  · rw [h]; exact (look_turn hδ hr hn h2 (st b (by omega)) b3).1
  · exact hj j h b b1 (by omega)

end runs

section grid

variable {n m k κ N : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g i j a b c p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v B Λ M : ℝ}

/-! ## From the state `BandTwo` -/

/-- **`BandTwo` with a deep target of `f` is the first state.** -/
theorem pair_of_band (H : BandTwo col x y l f g Λ) (T : UnderTeam col l f) (C : Fix col x y e l) (hd : (y f).2 ≤ Λ - 23 / 10) : PairSt col x y l f g Λ := by
  obtain ⟨t1, t2, t3, -⟩ := H.tf
  obtain ⟨g1, g2, g3⟩ := H.tg
  have hyl : y l = x l := H.rest l T.fl.symm H.gl.symm
  obtain ⟨q, hq, ⟨t, t0, t1', ht⟩, -, -⟩ := H.srv
  have hR : PairRay col x y l Λ := ⟨q, t, t, hq, t0, t1', t0, t1', ht, by rw [hyl]; exact ht⟩
  obtain ⟨r1, r2, -, -, r3, r4⟩ := hR.high C
  have rest : ∀ j, PairO l f g j → y j = x j := fun j hj => H.rest j hj.2.1 hj.2.2
  have dn : ∀ j, PairO l f g j → Dn col x y Λ j := fun j hj => ⟨rest j hj, H.rows j hj.1 hj.2.1 hj.2.2⟩
  have hx : ∀ j, PairO l f g j → Λ - rr col j - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Λ - rr col j - 1 / 2 := fun j hj => by
    rw [(dn j hj).2, row_eq]; constructor <;> linarith
  refine ⟨⟨H.gl, H.gf, H.rf, ⟨t1, hd, t2, t3⟩, hx, fun j hj => by rw [rest j hj]; exact hx j hj, fun j hj h => absurd (dn j hj) h, ⟨by linarith, g3⟩, ⟨by linarith, g2.trans g3⟩, g2.trans, fun h => ?_, fun ⟨j, hj, h⟩ => absurd (dn j hj) h⟩,
    ⟨⟨by linarith, r3⟩, ⟨by linarith, r4⟩, .inl hR, fun _ h => by linarith, fun j hj hlt => ?_⟩,
    ⟨fun _ _ => ⟨by linarith, by linarith⟩, fun _ _ _ => ⟨r1, r2⟩, fun _ _ _ _ => .inr (.inr ⟨⟨by linarith, by linarith⟩, fun _ _ => .inr (.inl hR)⟩)⟩⟩
  · rcases h with h | h <;> linarith
  · exfalso
    by_cases j1 : j = f
    · rw [j1] at hlt; linarith
    by_cases j2 : j = g
    · rw [j2] at hlt; linarith
    · rw [rest j ⟨hj, j1, j2⟩] at hlt; exact lt_irrefl _ hlt

/-- **The target of `f` is deep, if a call led to `BandTwo`.**  If `f` is the called one and no level has been paid for since, the leader is on the ray to the signal point of this call, so its rank is that of `f`, and the target is not below the row. -/
theorem pair_deep_aim {g' : Fin n} (A : BandAim col x y l f g c 2 B v Ξ k N) (T : UnderTeam col l f) (C : Fix col x y e l) (H : BandTwo col x y l f g' Λ) (hB : B ≤ Λ) : (y f).2 ≤ B - 23 / 10 := by
  rcases A.bd with ⟨rfl, h⟩ | ⟨-, -, -, h⟩
  swap
  · push_cast at h; linarith
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := H.srv
  have tf := H.tf.2.2.2
  rw [row_eq, H.rf] at tf
  rcases A.lt.reach T C hq (rk_pos (mem_palette col q)) (by rw [← T.hκ]; exact rk_le _ _) t0 t1 ht with ⟨rfl, h1, -, h3⟩ | ⟨N', n1, n2, h3⟩
  · have hk : k = 1 := by rw [← h1]; exact H.rf
    have := A.rk
    rw [hk] at this
    push_cast at this tf; linarith
  · have := (band_cost C T.h7 A.lt.cl A.lt.k2 A.lt.Nc A.lt.Nl n1 n2).1
    obtain ⟨rfl, h4, -⟩ := h.resolve_left (by linarith)
    push_cast at h4; linarith

theorem pair_deep_free {g' : Fin n} (F : BandFree col x y l f g 2 B v Ξ) (_ : BandTwo col x y l f g' Λ) : (y f).2 ≤ B - 23 / 10 := by
  have := F.off.2.2
  push_cast at this; linarith

/-- A sunk leader is not at a place of a service. -/
theorem pair_not_sunk {g' : Fin n} (S : BandSunk col x y l f i a b B v) (C : Fix col x y e l) (H : BandTwo col x y l f g' Λ) (hB : B ≤ Λ) : False := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := H.srv
  linarith [(C.ray hq t0 t1 ht).2.1, S.lw.1]

end grid

section runs

open SevenQuiet (looks_in)
open SevenOddEnter (Entry Soon near_of_close rests_of_units)
open SevenOddPrice (entry_fix)
open SevenOddHeld (Going)
open SevenReturns (Stay)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c B v : ℝ} {l f g i j p a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k κ s t u T : ℕ}

/-- **From a signal for `f`, in the whole band, without the alternative `BandTwo`** (seven robots, two colours): the start is over or all robots rest, or `f` is served.  The strong form of `BandTwo`, with the target of `f` not above `B - 23/10`, holds
because each state of `band_signal_ends` before it gives this bound. -/
theorem pair_signal_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (Q : UnderTeam w.1.col l f)
    (H : BandAimAt r α c κ B v l f f f s) {a : ℕ} (ha : 11 ≤ a) (ha' : SevenOddEqual.time w.1.n (δ / α) ≤ a) (hE : r.EpochsBetween (4 + (5 + SevenOddEqual.time w.1.n (δ / α)) + a) s T) :
    (∃ Y, Soon r α c Y s T) ∨ ∃ Λ t, Λ ≤ v ∧ s ≤ t ∧ t ≤ T ∧ RisingServedAt r α c Λ l f t := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hA⟩ := hno
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨e, G⟩ := rising_of hδ hr ho hn h2 hFr hl (hno (v * α))
  have hg := band_goes G (hno (v * α))
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have later : ∀ {Y t}, s ≤ t → Soon r α c Y t T → False := fun {Y t} h ⟨p, p1, h'⟩ => hno Y ⟨p, h.trans p1, h'⟩
  rcases band_signal_ends hδ hr h2 hFr hl Q H e1 with ⟨Y, p, p1, p2, h⟩ | ⟨Λ, t, h1, h3, h4, h⟩ | ⟨rfl, t, t1, t2, hD⟩
  · exact hno Y ⟨p, p1, p2.trans l2, h⟩
  · exact hA Λ t h1 h3 (h4.trans l2) h
  -- a deep `BandTwo` does not occur
  have two : ∀ q, s ≤ q → q ≤ t → BandTwoAt r α c B v l f q → ¬ (tgt r α c q f).2 ≤ B - 23 / 10 := fun q q1 q2 ⟨g, Λ, h1, _, h⟩ hd =>
    later q1 (pair_ends hδ hr h2 (G.stay q q1).framed (G.fix q q1).hl Q (pair_of_band h Q (G.fix q q1) (by linarith)) (epochs_earlier (q2.trans t2) (epochs_fewer e2 ha)))
  let X : ℕ → Prop := fun q => (∃ g p, BandAimAt r α c 2 B v l f g p q) ∨ (∃ g, BandFreeAt r α c 2 B v l f g q) ∨ ∃ i a b, BandSunkAt r α c B v l f i a b q
  have deep : ∀ q, s ≤ q → X q → BandTwoAt r α c B v l f q → (tgt r α c q f).2 ≤ B - 23 / 10 := fun q q1 hX ⟨g, Λ, h1, _, h⟩ => by
    rcases hX with ⟨_, _, _, _, _, A⟩ | ⟨_, _, F⟩ | ⟨_, _, _, S⟩
    · exact pair_deep_aim A Q (G.fix q q1) h h1
    · exact pair_deep_free F h
    · exact (pair_not_sunk S (G.fix q q1) h h1).elim
  have hX : ∀ q, s ≤ q → q ≤ t → X q := fun q q1 => by
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨f, f, H⟩
    | succ q q1 ih =>
      intro q2
      have hX := ih (by omega)
      rcases id hX with ⟨g, p, h⟩ | ⟨g, h⟩ | ⟨i, a, b, h⟩
      · rcases band_aim_step G Q hg q1 (by omega) h with (⟨Λ, hΛ, h | ⟨h1, h3, h4, h5, h6⟩⟩ | ⟨-, h⟩) | ⟨g', i, -, -, h⟩ | ⟨-, h | ⟨g', -, -, h⟩⟩
        · exact absurd h (hA Λ q hΛ q1 (by omega))
        · obtain ⟨Y, h⟩ := SevenOddFresh.called hδ hr ho hn h2 Q.hκ (G.stay q q1).framed (G.fix q q1).hl
            ⟨Λ, f, Q.fl, h1, h3, by rw [Q.hκ]; unfold row; push_cast; linarith, h5, h6⟩ (epochs_earlier (by omega : q ≤ u) (epochs_fewer e2 ha'))
          exact (later q1 h).elim
        · exact absurd (deep q q1 hX h) (two q q1 (by omega) h)
        · exact .inl ⟨g', i, h.aim⟩
        · exact .inl ⟨g, p, h⟩
        · exact .inr (.inl ⟨g', h⟩)
      · rcases band_free_step G Q hg q1 (by omega) h with ⟨i, h⟩ | ⟨-, h⟩ | ⟨-, ⟨i, a, b, h⟩ | ⟨i, -, -, h⟩⟩
        · exact .inl ⟨g, i, h.aim⟩
        · exact .inr (.inl ⟨g, h⟩)
        · exact .inr (.inr ⟨i, a, b, h⟩)
        · exact .inr (.inl ⟨g, h⟩)
      · exact .inr (.inr ⟨i, a, b, (band_sunk_step G Q hg q1 (by omega) h).1⟩)
  exact two t t1 le_rfl hD (deep t t1 (hX t t1 le_rfl) hD)

/-- **After an `Entry`, a signal for `f` in the whole band** (seven robots, two colours): **`SevenOddBand.band_signal` without its third alternative**, with twice the time.  The hypotheses are those of `band_signal`. -/
theorem pair_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (st : s ≤ t) (hN : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hL : r.Looks t f) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k) (hx : (plc r α c t f).2 ≤ v)
    (hBv : B ≤ v)
    (hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ B ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j)
    (hv : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ g ≠ f ∧ (plc r α c t g).2 = v)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2) (hb : v ≤ B + 1 / 10) (h3 : |(plc r α c t f).1| = 3 → k = 1 → v < B + 159 / 2500)
    (hw : (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5) (hT : r.EpochsBetween (522 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ v ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  by_cases h13 : k = 1 ∧ |(plc r α c t f).1| = 3
  · rcases band_signal hδ hr h2 hE hl Q st hN hO hL k1 k2 hs hx hBv hot hv hd hb h3 hw (epochs_fewer hT (Nat.mul_le_mul_right _ (by norm_num))) with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have st' : s ≤ t + 1 := by omega
  have ht := under_time hδ hE.framed.1 hn hE.size
  exact pair_signal_ends hδ hr h2 (C (t + 1) st').1.framed (C (t + 1) st').2.hl Q (band_signal_aim hδ hr h2 hE hl Q st hN hO hL k1 k2 hs hx hBv hot hv hd hb h13 hw)
    (a := 261 * epochs δ w.1) (by omega) (by omega) (epochs_fewer hT (by omega))

end runs

end SevenOddPair
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
