module

public import MobilityMatters.Survey.Separation.Async.SevenOddSink

/-!
# Seventh revision, seven robots: a leader of the last rank, with several followers off their rows

`SevenOddSink.sunk_seven` ends a run with one far old target and no other follower at rest, but only for a leader that does **not** have the last rank.  Here the leader **has the last rank**.  **This is a part of
item (1), not all of it**: two hypotheses on the colours are added, see the rows marked OPEN.

**Results.**

* `fp_soon`: a final phase with **several followers off their rows** (the set `B`; its size is not bounded, but at least two others before the last rank rest exactly on their rows, and one of the first rank stays above `v - 5/2`: `Fp`), three colours, a leader of the last rank.  Within `8 (n (n + 1) cap + 1)` epochs the start is over or all robots rest near the
  level.  `SevenOddBottom.bt_soon` allows one such follower.
* `fw_soon` (task 7603): the same from the **weaker state `Fw`**.  In place of two followers before the last rank on their rows it is enough that besides any robot two others never leave their rows (`Px`), and that a second follower before the last
  rank stays above `v - 7/2` (`Lv`).  Since task 7606 the follower `p` need not have the first rank and stay above `v - 5/2`: if besides any robot there is a follower of the last rank, it is enough that `p` is before the last rank and stays
  above `v - 7/2` (`Fw.hr`).  `fp_soon` is now a case of it (`Fp.fw`).
* `sunk_seven_rank`: `n = 7`, `Start (3/50)`, a leader of the last rank, if **only one follower has the colour of the leader**, and **`a` has the first rank with its target above `v - 5/2`, or three other followers have
  the first rank**.  Within `time 7 (δ / α)` epochs the start is over or all robots rest near `v`.

`time n ρ = 4 + 2 (n cap + 1) + 8 (n (n + 1) cap + 1)`, `ρ = δ / α`, `cap = cap ρ` as in `SevenOddShort`.

**Since task 7614 the final phase is for `κ ≥ 3` colours**: `Cm`, `Te`, `Wt`, `Wi`, `Fp`, `Px`, `Lv`, `Fw`, `Dl`, `Fv`, `Mc` and all theorems on them, up to `fv_or`, `fw_soon` and `fp_soon`.  In the text below, which was written for three colours, read `v - κ - 1/2` (the last row) for `v - 7/2`, `v - κ + 1/2` (the
row before it) for `v - 5/2`, "a rank below `κ - 1`" for "the first rank", and "the rank `κ - 1`" for "the second rank".  For `κ = 3` these are the same.  The seven-robot part (`kx_*`, `fp_of`, `sk_rank`, `sunk_seven_rank`) is for three colours as before.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the
program of the paper.  The states, the two hypotheses on the colours and the numbers of epochs are ours and are not in the paper.

## Why

*The level is known in the final phase* (`Fv.lev_or`, for `Fw`).  The followers of `B` can be anywhere from their right rows down to `1/4` below the lowest row.  All others before the last rank rest exactly on their rows, and besides
any follower that looks there is one of them (`an`).  So a view for another level needs all of these to be one or more rows off.  The follower `p` of the first rank is always higher than `v - 5/2`; this excludes the
last such level, `v - 5/2`.  If besides the robot that looks there is a follower of the last rank, this one excludes it: it stands at `v - 7/2` or lower.

*Followers of the last rank also fix the level* (`Px`, `Lv`, `Fv.an_put`).  In a pattern of last signals only a follower that is nearest to the middle among those of its rank goes down.  So a follower of the last rank with a nearer one of the
same rank never leaves its row, `v - 7/2`, in the final phase.  A view for another level needs it one or more rows off, or all followers at one height `v - 7/2`; the second case is excluded by a second follower above `v - 7/2`.

*What a call does.*  A follower that looks at a pattern of last signals sees the right one, and gets a lower target from it.  A follower that sees the leader near the level can get a wrong call only if all other
followers are on their rows; then the state is `Te`: two others rest on their rows, the leader has no good view any more and goes outwards, and only the called follower gets new, lower targets (`te_short`).  Before
that the numbers `F1`, `F2` of `SevenOddBottom`, now one for each follower, go down (`Fv.foll`); there are three stretches, as there: before, on and after the lowest row (`fv_short`).

*Why the leader is not off its place for no reason* (`Wi`).  Near the level it leaves its height only if a follower is off its row.  So at a wrong call one more follower rests exactly on its row, and `Te` has its two.

*From `Sk` to `Fp`* (`fp_of`).  `B` is the set of `a` and the followers with paid calls, without the last rank.  At most two calls are paid (`few`).  `Kx` is kept until the first time at which the final phase can begin:
the leader on the middle column keeps its height; and `a`, if it has the first rank, is not below `v - 5/2` at that time.  Else `a` reads the last rank in a pattern in which three followers are neither near the level nor
on their rows, and three calls would be paid (`kx_last`).

## Status

`Fix`, `Going`, `Dear`, `FewPaid`, `Start η`: as in the header of `SevenOddSink`.  `Run`: `0 < δ`, admitted run, a frame at `s`, `l` leads at `s`.  `Look`: no complete break, the robot is at its target, all other targets stay, and
one `Turn`.  `κ = 3`: three colours.  `one`: at most one follower has the last rank.

| statement | status | hypotheses |
|---|---|---|
| `Cm.settled`, `Cm.nr`, `Cm.move`, `Cm.brk` | PROVED | `Cm` (it contains `κ ≥ 3` and a leader of the last rank), `Fix`; `move`: `Fix` after the move; `nr`: on the middle column the leader does not go up from below `v - 1/3`; `brk`: a *Look* of the leader without a good view, the followers not all at one height |
| `Te.move`, `Te.lead`, `Te.foll` | PROVED | `Te`, `Fix`; `Fix` after the move; a *Look* (`0 < ρ` for followers) |
| `Fp.fw`, `Fw.fv` | PROVED | `Fp`; the conclusion is `Fw` / `Fw`; the conclusion is the more general `Fv` (task 7609) |
| `snd_live` | PROVED | `Fix`, `Snd` (a good view beside the middle column) with the level `Ξ` that the leader serves, no `WaitAt`, no `HomeX`, a *Look* of the leader; the conclusion is that the leader stays or all followers are good for `Ξ` |
| `Fv.an_move`, `Fv.an_put` | PROVED | `Fv`; what `Lv` needs after a move / after a new target |
| `Fv.lev_or`, `Fv.lev`, `Fv.pin`, `Fv.snd_off` | PROVED | `Fv`, `Fix`; all followers but one / all followers good for one level; a pattern of last signals; a good view beside the middle column.  For `lev_or` and `snd_off` the level is `v` or `v - 5/2` |
| `Fv.turn`: the new target of a follower | PROVED | `Fv`, `Fix`, a follower, no `WaitAt`, `0 < ρ`, a `Turn`; the conclusion is no new target, a last signal of the pattern of `v`, a call to a row below its right row while all others are on their rows, or `Mc` |
| `Fv.move`, `Fv.lead`, `Fv.foll`, `Fv.lead_low` | PROVED | `Fv`, `Fix`; `Fix` after the move; a *Look* with `0 < ρ`.  `Fv.foll` has the outcome `Mc`, a call under `v - 5/2` |
| `te_short`, `fv_short` | PROVED | `Going`, `Te` or `Fv` at `s`; while `Cm` holds, never at rest and no complete break; `fv_short` ends with `Mc` |
| `fv_or` (task 7609) | PROVED | `Going` for `v`, `v ≤ ρ ≤ v + 1/4`, `Fv` at `s`; `8 (n (n + 1) cap + 1)` epochs; the conclusion is the end or a time with `Mc` |
| `fw_soon` (the final phase) | PROVED | `Going` for `v`, `v ≤ ρ ≤ v + 1/4`, `Fw` or `Te` at `s`; `8 (n (n + 1) cap + 1)` epochs |
| `fp_soon` (the final phase) | PROVED | `Going` for `v`, `v ≤ ρ ≤ v + 1/4`, `Fp` or `Te` at `s`; `8 (n (n + 1) cap + 1)` epochs |
| `few` | PROVED | `Sk`, `FewPaid` |
| `kx_move`, `kx_lead`, `kx_foll`, `kx_last`, `kx_step` | PROVED | `Sk`, `Kx`; except for a move `Fix`, `FewPaid` and a *Look*; `kx_lead`: not `Fin4`; `kx_foll`, `kx_last`: `n = 7`, `κ = 3`, a leader of the last rank |
| `fp_of` | PROVED | `Sk`, `Kx`, `Fin4`, `Fix`, `FewPaid`, `n = 7`, `κ = 3`, a leader of the last rank, **`one`**, **a follower of the first rank with place and target above `V - 5/2`** |
| `sk_rank` | PROVED | `Going`, `Dear … η 4`, `n = 7`, `κ = 3`, a leader of the last rank, `Sk` and `Kx` at `s`, **`one`**, **`a` has the first rank or three other followers have it**, not over and not at rest near `v`; then fewer than `time n (δ / α)` epochs |
| `sunk_seven_rank` (item 1, part) | PROVED | `Run`, `n = 7`, `κ = 3`, `Start (3/50)`, a leader of the last rank, **`one`**, **`a` has the first rank and its target is above `v - 5/2`, or three other followers have the first rank**; `time 7 (δ / α)` epochs |
| (α) two followers with the colour of the leader, two of each other rank | OPEN | a view for a level at most `1/4` below `v` is not excluded |
| (β) one follower with the colour of the leader, and either `a` has the second rank and only two followers have the first, or `a` has the first rank and its target is not above `v - 5/2` (**two or three** followers of the first rank, `a` included) | OPEN | a view for the level `v - 5/2` is not excluded |
| item (2): that a run after an `Entry` comes to `Start (3/50)`, and the hypotheses on the colours there | NOT PROVED, no attempt | |
| item (3): targets of others between `3/50` and `1/10` below `v`, or a second far target | OPEN, no attempt | |
| `SevenOddDrain.LooseDrain`, `SevenOddFresh.LooseMany`, `LooseLeft` | OPEN | |

(α) and (β) are places where this proof stops.  They are not counterexamples: no run without an end was found, and none was searched for.

## How much this covers (evidence, not a proof)

The states that #7521 recorded after an entry (`n = 7`, three colours, floating point, three digits) were compared with the hypotheses; no new search.  In 26 of the 67 the leader has the last rank.  `sunk_seven_rank`
applies to 15 of them: 5 with two followers of the first rank (there the target of `a` is about `2.451` below `v`) and 10 with three.  `SevenOddDrain.rested` covers one more.  10 stay open: 5 of (α) and 5 of (β).

Import closure: 135 modules of this library with this file.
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

namespace SevenOddRank

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Dn rad lead_see out_step rad_ge rad_eq way_ray)
open SevenOddExact (Go Hm)
open SevenOddShort (goal ends dnc upc cap dnc_lt upc_lt dnc_le upc_le)
open SevenOddMany (Bp Low dg dg_lt dg_le rank_eq)
open SevenOddBottom (two_of mate least ub ub_lt F1 F2 f_le)
open SevenOddSingle (Ray)

/-! ## What the leader keeps -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l p q f g g₁ g₂ : Fin n} {z : ℝ × ℝ} {v ρ Ξ M : ℝ} {B : Finset (Fin n)}

/-- The leader is less than `2/5` out and at most `1/3` below the level. -/
def Nr (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := |(x l).1| < 2 / 5 ∧ v - 1 / 3 ≤ (x l).2

/-- **Bounds, `κ ≥ 3` colours, a leader of the last rank**: no follower is above its right row or more than `1/4` below the lowest row; and the ways of the leader that make a complete break settled. -/
structure Cm (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  c3 : 3 ≤ (palette col).card
  rl : rr col l = (palette col).card
  fx : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2
  fy : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2
  xl : v - 3 * (palette col).card - 11 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 11 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ v - (palette col).card < (x l).2) ∨
    (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4)
  ld : Go x y l ∨ Hm col x y l v

namespace Cm

variable (I : Cm col x y l v)
include I

theorem k3 : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast I.c3

theorem rl' : rr col l = (palette col).card := I.rl

omit I in
theorem le3 (_ : Cm col x y l v) (j : Fin n) : rr col j ≤ (palette col).card := rk_le _ _

/-- A follower with the colour of the leader. -/
theorem low (C : Fix col x y e l) : ∃ g, g ≠ l ∧ rr col g = (palette col).card := by
  obtain ⟨g, g1, g2⟩ := mate C I.rl'
  exact ⟨g, g1, g2⟩

/-- **A complete break is settled.** -/
theorem settled (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy : 2 / 5 ≤ |(y l).1| := by
    rcases I.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
    · exact o.far h1.ge
    · rw [h0, abs_zero] at h1; norm_num at h1
    · linarith [(SevenOddBottom.Bt.ray_hm C h).2.1]
  obtain ⟨p1, p2, p3⟩ := ((I.hh (.inl h1.le)).resolve_left (not_lt.2 hy)).resolve_left fun h' => by
    obtain ⟨g, g1, g2⟩ := I.low C
    have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
    linarith [h3 g (C.inn g1), (I.fx g g1).2, h'.2]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact p1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- Before a move that ends near the level the leader was near it. -/
theorem nr (C : Fix col x y e l) (nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2) (h : Mv x y x') (hN : Nr x' l v) : Nr x l v := by
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  obtain ⟨h1, h2⟩ := hN
  rcases I.ld with (⟨-, o⟩ | ⟨h0, -⟩) | H
  · rw [hβ] at h1 h2
    obtain ⟨w1, -, w3⟩ := (o.way b0 b1).1 h1
    exact ⟨w1, h2.trans w3⟩
  · refine ⟨by rw [h0, abs_zero]; norm_num, (nu h0).elim (fun h' => h2.trans (h.le le_rfl h')) id⟩
  · obtain ⟨⟨a1, -⟩, a2, -⟩ := SevenOddBottom.Bt.ray_hm C H
    exact ⟨by linarith, a1⟩

theorem move (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : Cm col x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩
  refine ⟨I.c3, I.rl, fun j hj => ⟨h.ge (I.fx j hj).1 (I.fy j hj).1, h.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy,
    ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, fun hx => ?_, I.ld.imp (fun G => G.move h) hm⟩
  have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
    rcases I.ld with (⟨-, h1⟩ | ⟨h0, -⟩) | H
    · by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
    · left; rw [h0, abs_zero]; norm_num
    · left; linarith [(SevenOddBottom.Bt.ray_hm C H).2.1]
  rcases I.hh hx' with p | ⟨p1, p2⟩ | ⟨p1, p2, p3⟩
  · exact .inl p
  · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
    exact .inr (.inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2⟩)
  · have e4 : (x' l).2 = (x l).2 := by rw [e2, p2]; ring
    exact .inr (.inr ⟨p1, by rw [e4]; exact p2, by rw [e4]; exact p3⟩)

/-- A follower with a new target. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2) : Cm col x y' l v := by
  have hl := hy l hi.symm
  refine ⟨I.c3, I.rl, I.fx, fun j j1 => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.hh, ?_⟩
  · by_cases h : j = i
    · rw [h]; exact h1
    · rw [hy j h]; exact I.fy j j1
  · have := I.ld
    unfold Go Hm at this ⊢
    rw [hl]; exact this

/-- The leader with a new target. -/
theorem led (hy : ∀ j, j ≠ l → y' j = y j) (h1 : v - 3 * (palette col).card - 11 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v)
    (h2 : |(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → |(y' l).1| < 2 / 5 ∨ ((y' l).2 = (x l).2 ∧ v - (palette col).card < (x l).2) ∨
      (|(y' l).1| = 2 / 5 ∧ (y' l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4)) (h3 : Go x y' l ∨ Hm col x y' l v) : Cm col x y' l v :=
  ⟨I.c3, I.rl, I.fx, fun j j1 => by rw [hy j j1]; exact I.fy j j1, I.xl, h1, h2, h3⟩

/-- **The leader looks and has no good view**: it goes outwards or down, and near the level it keeps its height. -/
theorem brk (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hS : ¬ Snd col x l) (hf : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Cm col x y' l v ∧ (y' l).2 ≤ (x l).2 ∧
      ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ (Nr x l v → (y' l).2 = (x l).2) ∧ (|(x l).1| < 2 / 5 → (y' l).2 = (x l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4) := by
  have kk := I.k3
  obtain ⟨g, g1, g2⟩ := I.low C
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  have hg := (I.fx g g1).2
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨h, -⟩
  · exact absurd h1 (hf V)
  swap
  · exact absurd h hS
  have hO : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
  have dn : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4 := fun hx => by
    rcases K.le.eq_or_lt with h | h
    · exact .inl h
    · right; linarith [K.dn hx h g g1]
  refine ⟨I.led hy ⟨?_, K.le.trans I.xl.2⟩ (fun hp => ?_) (.inl ?_), K.le, hO, fun hx => (dn hx.1).resolve_right fun h' => by linarith [hx.2], dn⟩
  · have := K.ge (v - (palette col).card - 3 / 4) (fun j hj => (I.fx j hj).1) (by linarith [I.xl.1])
    linarith
  · obtain ⟨β, t, ⟨b0, b1⟩, ⟨e1, e2⟩, h⟩ := least C hS hW hf hT
    rcases h with ⟨h, ht⟩ | ⟨h, ⟨h1, ht, h3⟩ | ⟨h1, ht, j, j1, j2⟩ | ht⟩
    · right; left
      have hz : (y' l).2 = (x l).2 := by rw [e2, ht]; ring
      refine ⟨hz, ?_⟩
      rcases I.hh (.inl h.le) with p | p | ⟨-, -, p⟩
      · rw [hyl, h] at p; exact absurd p (lt_irrefl _)
      · exact p.2
      · refine absurd (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩) hW
        · obtain ⟨rfl, rfl⟩ := C.ld hb
          exact ⟨by rw [offs_mid]; exact h, rfl⟩
        · linarith [(I.fx f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]
    · have hz : (y' l).2 = (x l).2 := by rw [e2, ht]; ring
      have hlow : (x l).2 ≤ v - (palette col).card - 3 / 4 := by linarith [h3 g g1]
      have hle : |(y' l).1| ≤ 2 / 5 := by
        rcases lt_or_gt_of_ne h with h | h
        · have t1 := abs_le.1 h1.le
          have t2 := abs_lt.1 h
          rw [e1, abs_le]
          constructor <;> nlinarith
        · exact hp.resolve_left (not_le.2 h)
      rcases hle.lt_or_eq with h' | h'
      · exact .inl h'
      · exact .inr (.inr ⟨h', hz, hlow⟩)
    · right; left
      exact ⟨by rw [e2, ht]; ring, by linarith [(I.fx j j1).1]⟩
    · have hz : (y' l).1 = (x l).1 := by rw [e1, ht]; ring
      rw [hz] at hp ⊢
      exact .inl (lt_of_le_of_ne (hp.elim id id) h)
  · by_cases h0 : (x l).1 = 0
    · exact .inr ⟨h0, .inr K.le⟩
    · exact .inl ⟨h0, hO h0⟩

end Cm

/-! ## After a wrong call -/

/-- **After a wrong call of `q`**, while two other followers `g₁` and `g₂` rest on their right rows: the leader goes outwards, at least `1/3` from `(0, v)`; at exactly `1/3` it is on the signal point of
this call.  All others can be anywhere between their right rows and `1/4` below the lowest row, and one of them, `p`, stays above this row (`pp`). -/
structure Te (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (q g₁ g₂ : Fin n) : Prop where
  cm : Cm col x y l v
  ql : q ≠ l
  gg : g₁ ≠ g₂
  a1 : (g₁ ≠ l ∧ g₁ ≠ q) ∧ y g₁ = x g₁ ∧ (x g₁).2 = v - rr col g₁ - 1 / 2
  a2 : (g₂ ≠ l ∧ g₂ ≠ q) ∧ y g₂ = x g₂ ∧ (x g₂).2 = v - rr col g₂ - 1 / 2
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  hi : |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  dx : 1 / 9 ≤ rad v (x l)
  ca : rad v (x l) = 1 / 9 → ∃ k, rr col q < k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x q).1 k
  pp : ∃ p, (p ≠ l ∧ p ≠ q) ∧ v - (palette col).card - 1 / 2 < (x p).2 ∧ v - (palette col).card - 1 / 2 < (y p).2

/-- A robot whose place and target are above a height stays above it. -/
theorem gt_mv {c : ℝ} (h : Mv x y x') (h1 : c < (x j).2) (h2 : c < (y j).2) : c < (x' j).2 := by
  obtain ⟨β, b0, b1, hβ⟩ := id h j
  have e2 : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [hβ]; rfl
  rw [e2]
  rcases b1.lt_or_eq with hb | hb
  · nlinarith [mul_nonneg b0 (sub_pos.2 h2).le, mul_pos (sub_pos.2 hb) (sub_pos.2 h1)]
  · rw [hb]; linarith

namespace Te

variable (I : Te col x y l v q g₁ g₂) (C : Fix col x y e l)
include I

/-- One of the two that rest is not `i`. -/
theorem other (i : Fin n) : ∃ g, g ≠ l ∧ g ≠ i ∧ (x g).2 = v - rr col g - 1 / 2 := by
  by_cases h : g₁ = i
  · exact ⟨g₂, I.a2.1.1, fun h' => I.gg (h.trans h'.symm), I.a2.2.2⟩
  · exact ⟨g₁, I.a1.1.1, h, I.a1.2.2⟩

/-- **One resting follower fixes the level.** -/
theorem lev (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hx : |(x l).1| < 2 / 5) (hΞ : (x l).2 ≤ Ξ) : Ξ = v := by
  obtain ⟨g, g1, g2, g3⟩ := I.other i
  have h := hG g g1 g2
  have := rr_one col g
  have := (I.hi hx).1
  simp only [Gd, row_eq] at h
  rcases h with h | h <;> linarith

include C

theorem flat (V : ℝ) : ¬ ∀ j, j ≠ l → (x j).2 = V := fun h => by
  obtain ⟨g, g1, g2⟩ := I.cm.low C
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  obtain ⟨p, ⟨p1, -⟩, p2, -⟩ := I.pp
  linarith [h g g1, h p p1, (I.cm.fx g g1).2]

/-- **The leader has no good view any more.** -/
theorem snd : ¬ Snd col x l := fun h => by
  obtain ⟨-, Ξ, p, hp, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl I.o0 h
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hp t0 t1 ht
  obtain rfl : Ξ = v := by
    by_cases hj : ∃ i, i ≠ l ∧ x l = signalFor col x 0 Ξ i
    · obtain ⟨i, i1, i2⟩ := hj
      refine I.lev (i := i) (fun j j1 j2 => ?_) (by linarith) r2
      rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (C.dec j1 i1 (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col i)) (rk_le _ _) h i2).1 j2
    · refine I.lev (i := l) (fun j j1 _ => ?_) (by linarith) r2
      rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
      · exact h
      · exact absurd ⟨j, j1, h⟩ hj
  have h1 := I.dx
  rw [r0] at h1
  have e1 : t = 1 := by nlinarith
  obtain ⟨k, k1, k2, hk⟩ := I.ca (by rw [r0, e1]; norm_num)
  have hs : x l = signalFor col x 0 Ξ p := ht.trans (by rw [e1, onWay_one])
  obtain ⟨h3, h4⟩ := C.dec hp I.ql (rk_pos (mem_palette col p)) (rk_le _ _) (by omega) k2 hs hk
  subst h3
  exact absurd h4 (ne_of_lt k1)

theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Te col x' y l v q g₁ g₂ := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have hs := out_step (x := x) I.ou b0 b1
  have hm := I.ou.move b0 b1
  rw [← hβ] at hs hm
  have hv := I.cm.xl.2
  have hr := rad_ge hs hv
  refine ⟨I.cm.move C H C', I.ql, I.gg, ⟨I.a1.1, by rw [H.fix I.a1.2.1]; exact I.a1.2⟩, ⟨I.a2.1, by rw [H.fix I.a2.2.1]; exact I.a2.2⟩, fun h' => ?_, hm.mono fun j hj => hj.elim, fun hx => ?_,
    hr.elim I.dx.trans fun h => by linarith, fun h => ?_, I.pp.imp fun p h => ⟨h.1, gt_mv H h.2.1 h.2.2, h.2.2⟩⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · have := I.hi (not_le.1 fun h' => absurd (hs.far h') (not_le.2 hx))
    exact ⟨H.ge this.1 this.2, this.2⟩
  · have h0 : rad v (x l) = 1 / 9 := le_antisymm (hr.elim (fun g => g.trans h.le) fun g => by linarith) I.dx
    obtain ⟨k, k1, k2, hk⟩ := I.ca h0
    have hl := (C.facts I.ql (by omega) k2 hk).2.1
    exact ⟨k, k1, k2, by rw [rad_eq hs hl h0 h.le, C.same C' I.ql]; exact hk⟩

theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Te col x y' l v q g₁ g₂ := by
  obtain ⟨h1, -, h4, h5, -⟩ := I.cm.brk C hW (I.snd C) (I.flat C) hyl hy hT
  exact ⟨h1, I.ql, I.gg, ⟨I.a1.1, by rw [hy _ I.a1.1.1]; exact I.a1.2⟩, ⟨I.a2.1, by rw [hy _ I.a2.1.1]; exact I.a2.2⟩, I.o0, h4 I.o0,
    fun h => ⟨(I.hi h).1, by rw [h5 ⟨h, (I.hi h).1⟩]; exact (I.hi h).1⟩, I.dx, I.ca, I.pp.imp fun p h => ⟨h.1, by rw [hy p h.1.1]; exact h.2⟩⟩

/-- **Only `q` can get a new target, and only a lower one.** -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Te col x y' l v q g₁ g₂ ∧ (y' i = y i ∨ (i = q ∧ dg ρ v (palette col).card (y' i).2 < dg ρ v (palette col).card (y i).2)) := by
  have hl := hy l hi.symm
  have kk := I.cm.k3
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact ⟨I, .inl rfl⟩
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  rcases goal C hi hW hT hz with ⟨h0, -⟩ | ⟨-, Ξ, k, k1, k2, hs, hd⟩
  · exact absurd h0 I.o0
  obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl I.o0 hi hW hL).resolve_left hz
  obtain ⟨d1, d2, -, -, d5⟩ := C.facts hi p1 p2 p3
  obtain rfl : Ξ' = v := I.lev hG (by linarith) d2.le
  obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
  subst ek
  have eΞ : Ξ = Ξ' := by
    have := congrArg Prod.snd (hs.symm.trans p3)
    unfold sig at this; simp only at this; linarith
  subst eΞ
  unfold row at z2 hd
  have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  obtain ⟨k', k1', k2', hs'⟩ := I.ca d1
  obtain ⟨rfl, -⟩ := C.dec hi I.ql k1 k2 (by omega) k2' hs hs'
  have k2r : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  refine ⟨⟨I.cm.put hi hy ⟨by linarith, hlt.le.trans (I.cm.fx i hi).2⟩, I.ql, I.gg, ⟨I.a1.1, by rw [hy _ I.a1.1.2]; exact I.a1.2⟩, ⟨I.a2.1, by rw [hy _ I.a2.1.2]; exact I.a2.2⟩, I.o0,
    by rw [hl]; exact I.ou, by rw [hl]; exact I.hi, I.dx, I.ca, I.pp.imp fun p h => ⟨h.1, by rw [hy p h.1.2]; exact h.2⟩⟩, .inr ⟨rfl, ?_⟩⟩
  rw [hyi]
  refine dg_lt hρ k2 (by linarith) hlt (hd.imp (fun h => by linarith) fun h => ?_)
  have : ρ ≤ |(y' i).2 - (x i).2| := (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rwa [abs_of_neg (by linarith), neg_sub] at this

end Te

/-! ## The final phase with several followers off their rows -/

/-- Somebody has a reason to be seen off its row: a follower of `B` below its row, or back on it and at rest; or one of the last rank below its row. -/
def Wt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) : Prop :=
  ∃ w, w ≠ l ∧ ((w ∈ B ∧ ((x w).2 < v - rr col w - 1 / 2 ∨ (y w = x w ∧ (x w).2 = v - rr col w - 1 / 2))) ∨ (rr col w = (palette col).card ∧ (x w).2 < v - rr col w - 1 / 2))

/-- **Why the leader is where it is, near the level**: on a ray to a right signal point; at the height `v`; on its height while a follower of the last rank rests on the lowest row; or `Wt`. -/
def Wi (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) : Prop :=
  Ray col x y l v ∨ ((x l).2 = v ∧ (y l).2 = v) ∨ ((y l).2 = (x l).2 ∧ ∃ g, (g ≠ l ∧ rr col g = (palette col).card) ∧ y g = x g ∧ (x g).2 = v - rr col g - 1 / 2) ∨ Wt col x y l v B

/-- **The final phase, a leader of the last rank, `κ ≥ 3` colours, any number of followers off their rows.**  The followers of `B` do not have the last rank and are anywhere between their right rows and
`1/4` below the lowest row.  All others before the last rank rest exactly on their rows (`ex`), at least two of them (`an`).  `p1`: the follower `p` with a rank below `κ - 1` is always higher than `v - κ + 1/2`. -/
structure Fp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) (p : Fin n) : Prop where
  cm : Cm col x y l v
  bl : ∀ j ∈ B, j ≠ l ∧ rr col j < (palette col).card
  an : ∀ i, ∃ f, f ≠ l ∧ f ∉ B ∧ f ≠ i ∧ rr col f < (palette col).card
  p1 : (p ≠ l ∧ rr col p + 1 < (palette col).card) ∧ v - (palette col).card + 1 / 2 < (x p).2 ∧ v - (palette col).card + 1 / 2 < (y p).2
  ex : ∀ j, j ≠ l → j ∉ B → rr col j < (palette col).card → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  hs : |(x l).1| < 2 / 5 → (y l).1 = 0 ∨ (y l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4
  nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2
  dw : Nr x l v → ∀ g, g ≠ l → rr col g = (palette col).card → (y g).2 ≤ (x g).2
  wi : Nr x l v → Wi col x y l v B

/-- **`g` never leaves its row in the final phase**: it is before the last rank and not in `B`; or it has the last rank and another follower of this rank is nearer to the middle column.  In a pattern of last signals only a closest follower of the last rank
goes down (`SevenSpanMid.LastSig.down`). -/
def Px (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (B : Finset (Fin n)) (g : Fin n) : Prop :=
  g ≠ l ∧ ((g ∉ B ∧ rr col g < (palette col).card) ∨ (rr col g = (palette col).card ∧ ∃ g', g' ≠ l ∧ rr col g' = (palette col).card ∧ |(x g').1| < |(x g).1|))

/-- **What fixes the level in the final phase**: besides any robot a follower before the last rank rests on its row for ever; or besides any robot two robots `Px` do, and a second follower before the last rank stays above the lowest row. -/
def Lv (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) (p : Fin n) : Prop :=
  (∀ i, ∃ f, f ≠ l ∧ f ∉ B ∧ f ≠ i ∧ rr col f < (palette col).card) ∨
    ((∀ i, ∃ f f', f ≠ f' ∧ (f ≠ i ∧ Px col x l B f) ∧ f' ≠ i ∧ Px col x l B f') ∧ (∀ j, Px col x l B j → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2) ∧
      ∃ p', (p' ≠ l ∧ p' ≠ p ∧ rr col p' < (palette col).card) ∧ v - (palette col).card - 1 / 2 < (x p').2 ∧ v - (palette col).card - 1 / 2 < (y p').2)

/-- **The final phase, more general than `Fp`**: as `Fp`, but the level is fixed by `Lv`.  So one follower before the last rank on its row is enough, or none, if the last rank has followers at different distances.
And the follower `p` before the last rank is only asked to stay above the lowest row, if besides any robot there is a follower of the last rank (`hr`, task 7606). -/
structure Fw (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) (p : Fin n) : Prop where
  cm : Cm col x y l v
  bl : ∀ j ∈ B, j ≠ l ∧ rr col j < (palette col).card
  an : Lv col x y l v B p
  p1 : (p ≠ l ∧ rr col p < (palette col).card) ∧ v - (palette col).card - 1 / 2 < (x p).2 ∧ v - (palette col).card - 1 / 2 < (y p).2
  hr : (rr col p + 1 < (palette col).card ∧ v - (palette col).card + 1 / 2 < (x p).2 ∧ v - (palette col).card + 1 / 2 < (y p).2) ∨ ∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr col g = (palette col).card
  ex : ∀ j, j ≠ l → j ∉ B → rr col j < (palette col).card → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  hs : |(x l).1| < 2 / 5 → (y l).1 = 0 ∨ (y l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4
  nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2
  dw : Nr x l v → ∀ g, g ≠ l → rr col g = (palette col).card → (y g).2 ≤ (x g).2
  wi : Nr x l v → Wi col x y l v B

/-- **A good view of the leader beside the middle column**: it stays, or no signal is still to be obeyed, and all followers are good for the level it serves. -/
theorem snd_live (C : Fix col x y e l) (hS' : Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hH : ∀ H, ¬ SevenOver.HomeX x H)
    (hL : Look col x l z) (hf : Srv col x l Ξ) : z = x l ∨ ∀ j, j ≠ l → Gd col x Ξ j := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨-, hT⟩ | ⟨hno, -⟩
  swap
  · exfalso
    obtain ⟨c, hcK, hS⟩ := hS'
    refine hno ⟨c, hcK, ?_⟩
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS
  obtain ⟨-, -, -, -, hfs⟩ := hf
  refine or_iff_not_imp_right.2 fun hng => ?_
  obtain ⟨j, hj, hnj⟩ : ∃ j, j ≠ l ∧ ¬ Gd col x Ξ j := by
    by_contra h
    exact hng fun j hj => by_contra fun h' => h ⟨j, hj, h'⟩
  obtain ⟨d1, d2, d3⟩ := (or_assoc.2 (hfs j hj)).resolve_left hnj
  have rj := rk_pos (mem_palette col j)
  have hLive : Two.Live n (palette col) Q 0 ((x l).1, 0) (Ξ - (x l).2) := by
    refine ⟨_, hQ.mem hj, rk (palette col) (col j), ⟨?_, rj, rk_le _ _, SevenSpanOdd.own_mid _, (C.inn hj).foll, fun q hq _ _ hne => ?_⟩, ?_, ?_⟩
    · have := SevenSpanOdd.sig_up (n := n) (palette col).card (Ξ - (x l).2) (x j).1 (x l).2 (rk (palette col) (col j))
      rw [sub_add_cancel] at this
      have d3 : x l = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := d3
      rw [this] at d3
      refine Prod.ext (congrArg Prod.fst d3 :) ?_
      have := congrArg Prod.snd d3
      simp only at this
      show (0 : ℝ) = (sig n (palette col).card 0 (Ξ - (x l).2) (x j).1 (rk (palette col) (col j))).2
      linarith
    · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
      rcases or_assoc.2 (hfs g hg) with h | ⟨-, -, h⟩
      · exact SevenSpanMid.of_gd h
      · refine absurd ?_ hne
        rw [(C.dec hg hj (rk_pos (mem_palette col g)) (rk_le _ _) rj (rk_le _ _) h d3).1]
    · show row _ _ < (x j).2 - (x l).2
      rw [row_eq] at d1; unfold row; linarith
    · show (x j).2 - (x l).2 ≤ _; linarith
  unfold Three.LeaderStep at hT
  rw [hTq] at hT
  rcases hT with ⟨-, ht⟩ | ⟨hno, -⟩
  · rw [ht]; exact SevenSpan.way_self (x l) β
  · exact absurd ⟨_, hLive⟩ hno

/-- A follower with a rank below `κ - 1` at `v - κ + 1/2` or lower has no higher target. -/
def Dl (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := ∀ j, j ≠ l → rr col j + 1 < (palette col).card → (x j).2 ≤ v - (palette col).card + 1 / 2 → (y j).2 ≤ v - (palette col).card + 1 / 2

/-- **The final phase, more general than `Fw`** (task 7609): `hr` has a third case, `p` has the rank `κ - 1`.  Then a follower of the last rank can read the level `v - κ + 1/2` (`Mc`). -/
structure Fv (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (B : Finset (Fin n)) (p : Fin n) : Prop where
  cm : Cm col x y l v
  bl : ∀ j ∈ B, j ≠ l ∧ rr col j < (palette col).card
  an : Lv col x y l v B p
  p1 : (p ≠ l ∧ rr col p < (palette col).card) ∧ v - (palette col).card - 1 / 2 < (x p).2 ∧ v - (palette col).card - 1 / 2 < (y p).2
  hr : (rr col p + 1 < (palette col).card ∧ v - (palette col).card + 1 / 2 < (x p).2 ∧ v - (palette col).card + 1 / 2 < (y p).2) ∨ (∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr col g = (palette col).card) ∨ (rr col p + 1 = (palette col).card ∧ Dl col x y l v)
  ex : ∀ j, j ≠ l → j ∉ B → rr col j < (palette col).card → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  hs : |(x l).1| < 2 / 5 → (y l).1 = 0 ∨ (y l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4
  nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2
  dw : Nr x l v → ∀ g, g ≠ l → rr col g = (palette col).card → (y g).2 ≤ (x g).2
  wi : Nr x l v → Wi col x y l v B

theorem Fw.fv (I : Fw col x y l v B p) : Fv col x y l v B p := ⟨I.cm, I.bl, I.an, I.p1, I.hr.imp_right .inl, I.ex, I.hs, I.nu, I.dw, I.wi⟩

/-- **A call under `v - κ + 1/2`** (task 7609): the follower `i` of the last rank looks and gets the lower target `z`, the leader is at a signal point of `i` under `v - κ + 1/2`, and all other followers are exactly at this height. -/
structure Mc (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (p i : Fin n) (z : ℝ × ℝ) : Prop where
  p2 : rr col p + 1 = (palette col).card ∧ Dl col x y l v
  il : i ≠ l ∧ rr col i = (palette col).card
  al : ∀ j, j ≠ l → j ≠ i → (x j).2 = v - (palette col).card + 1 / 2
  h0 : (x l).1 ≠ 0
  sg : ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 (v - (palette col).card + 1 / 2) (x i).1 k ∧ v - (palette col).card + 1 / 2 - k - 1 / 2 ≤ z.2
  nw : ¬ ∃ h, WaitAt n (Finset.univ.image x) h
  lk : Look col x i z
  lt : z.2 < (x i).2

theorem Fp.fw (I : Fp col x y l v B p) : Fw col x y l v B p := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := I.p1
  exact ⟨I.cm, I.bl, .inl I.an, ⟨⟨h1, by omega⟩, by linarith, by linarith⟩, .inl ⟨h2, h3, h4⟩, I.ex, I.hs, I.nu, I.dw, I.wi⟩

theorem Wt.lift (h : Wt col x y l v B) (hy : ∀ w, w ≠ l → w ∈ B → (x w).2 = v - rr col w - 1 / 2 → y' w = y w) : Wt col x y' l v B := by
  obtain ⟨w, w1, ⟨w2, w3 | ⟨w3, w4⟩⟩ | w2⟩ := h
  · exact ⟨w, w1, .inl ⟨w2, .inl w3⟩⟩
  · exact ⟨w, w1, .inl ⟨w2, .inr ⟨by rw [hy w w1 w2 w4]; exact w3, w4⟩⟩⟩
  · exact ⟨w, w1, .inr w2⟩

namespace Fv

variable (I : Fv col x y l v B p) (C : Fix col x y e l)
include I

/-- A follower that is good for `v` is on its row. -/
theorem exact (hj : j ≠ l) (h : Gd col x v j) : (x j).2 = v - rr col j - 1 / 2 := by
  have := (I.cm.fx j hj).2
  have := rr_one col j
  simp only [Gd, row_eq] at h
  rcases h with h | h <;> linarith

/-- A follower that is not on its row is below it, and it is in `B` or has the last rank. -/
theorem offs (hj : j ≠ l) (h : (x j).2 ≠ v - rr col j - 1 / 2) : Wt col x y' l v B := by
  have h1 : (x j).2 < v - rr col j - 1 / 2 := lt_of_le_of_ne (I.cm.fx j hj).2 h
  by_cases hB : j ∈ B
  · exact ⟨j, hj, .inl ⟨hB, .inl h1⟩⟩
  · refine ⟨j, hj, .inr ⟨?_, h1⟩⟩
    by_contra h3
    exact h (I.ex j hj hB (lt_of_le_of_ne (I.cm.le3 j) h3)).2

/-- Besides any robot a follower rests on its row for ever; if it has the last rank, a follower other than this robot is above the lowest row. -/
theorem one (i : Fin n) : ∃ f, f ≠ l ∧ f ≠ i ∧ (y f = x f ∧ (x f).2 = v - rr col f - 1 / 2) ∧ (rr col f < (palette col).card ∨ (rr col f = (palette col).card ∧ ∃ p', p' ≠ l ∧ p' ≠ i ∧ v - (palette col).card - 1 / 2 < (x p').2)) := by
  rcases I.an with h | ⟨h, hx, p', ⟨p1, p2, p3⟩, p4, -⟩
  · obtain ⟨f, f1, f2, f3, f4⟩ := h i
    exact ⟨f, f1, f3, I.ex f f1 f2 f4, .inl f4⟩
  · obtain ⟨f, -, -, ⟨f1, f2⟩, -⟩ := h i
    refine ⟨f, f2.1, f1, hx f f2, f2.2.imp And.right fun h => ⟨h.1, ?_⟩⟩
    by_cases hi : p = i
    · exact ⟨p', p1, fun h => p2 (h.trans hi.symm), p4⟩
    · exact ⟨p, I.p1.1.1, hi, I.p1.2.1⟩

include C

theorem an_move (h : Mv x y x') (C' : Fix col x' y e l) : Lv col x' y l v B p := by
  have hP : ∀ {g}, Px col x' l B g ↔ Px col x l B g := fun {g} => by
    unfold Px
    refine and_congr_right fun hg => or_congr_right (and_congr_right fun _ => exists_congr fun g' => and_congr_right fun hg' => ?_)
    rw [C.same C' hg, C.same C' hg']
  refine I.an.imp_right fun ⟨h1, h2, p', p1, p2, p3⟩ => ⟨fun i => ?_, fun j hj => ?_, p', p1, gt_mv h p2 p3, p3⟩
  · obtain ⟨f, f', f1, ⟨f2, f3⟩, f4, f5⟩ := h1 i
    exact ⟨f, f', f1, ⟨f2, hP.2 f3⟩, f4, hP.2 f5⟩
  · have := h2 j (hP.1 hj)
    rw [h.fix this.1]; exact this

omit C in
theorem an_put (h3 : ∀ j, Px col x l B j → (x j).2 = v - rr col j - 1 / 2 → y j = x j → y' j = x j) (h4 : ∀ j, j ≠ l → rr col j < (palette col).card → v - (palette col).card - 1 / 2 < (x j).2 → v - (palette col).card - 1 / 2 < (y j).2 → v - (palette col).card - 1 / 2 < (y' j).2) :
    Lv col x y' l v B p :=
  I.an.imp_right fun ⟨h1, h2, p', p1, p2, p3⟩ => ⟨h1, fun j hj => ⟨h3 j hj (h2 j hj).2 (h2 j hj).1, (h2 j hj).2⟩, p', p1, p2, h4 p' p1.1 p1.2.2 p2 p3⟩

/-- **The level**, for every view of all followers but `i`, at any height of the leader: it is `v`; or `p` has the rank `κ - 1`, the view is for `v - κ + 1/2`, `i` has the last rank and all others are exactly at this height. -/
theorem lev_or (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) :
    Ξ = v ∨ ((rr col p + 1 = (palette col).card ∧ Dl col x y l v) ∧ Ξ = v - (palette col).card + 1 / 2 ∧ (i ≠ l ∧ rr col i = (palette col).card) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 = v - (palette col).card + 1 / 2) := by
  obtain ⟨f, f1, f3, ⟨-, ef⟩, f4⟩ := I.one i
  have gf := hG f f1 f3
  have rf := rr_one col f
  simp only [Gd, row_eq] at gf
  rcases gf with gf | gf
  swap
  · left; linarith
  rcases f4 with f4 | ⟨f4, p', a1, a2, a3⟩
  swap
  · exfalso
    have f4' : ((rr col f : ℕ) : ℝ) = (palette col).card := by exact_mod_cast f4
    have h := hG p' a1 a2
    have := rr_one col p'
    simp only [Gd, row_eq] at h
    rcases h with h | h <;> linarith
  have rf4 : ((rr col f : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast f4
  obtain ⟨g, g1, g2⟩ := I.cm.low C
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  have hg := I.cm.fx g g1
  by_cases hgi : g = i
  swap
  · exfalso
    have h := hG g g1 hgi
    simp only [Gd, row_eq] at h
    rcases h with h | h <;> linarith [hg.1, hg.2]
  subst hgi
  -- a follower of the last rank but one is at this height too, so `f` has this rank
  obtain ⟨h, -, -, ⟨a1, a2⟩, -⟩ := two_of C I.cm.rl' (k := (palette col).card - 1) (by have := I.cm.c3; omega) (by have := I.cm.c3; omega)
  have a2 : rr col h + 1 = (palette col).card := by have := I.cm.c3; omega
  have hh := hG h a1 fun h' => by rw [h', g2] at a2; omega
  have a2' : ((rr col h : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast a2
  have hhx := I.cm.fx h a1
  simp only [Gd, row_eq] at hh
  have hf : ((rr col f : ℕ) : ℝ) + 1 = (palette col).card := by
    rcases hh with hh | hh <;> linarith [hhx.1, hhx.2]
  have hΞ : Ξ = v - (palette col).card + 1 / 2 := by linarith
  rcases I.hr with ⟨q2, q3, -⟩ | hr | hd
  · exfalso
    have q1 := I.p1.1.1
    have hh := hG p q1 fun h' => by rw [h', g2] at q2; omega
    have q2' := rr_one col p
    simp only [Gd, row_eq] at hh
    rcases hh with hh | hh <;> linarith
  · exfalso
    obtain ⟨g', a1, a2, a3⟩ := hr g
    have a3' : ((rr col g' : ℕ) : ℝ) = (palette col).card := by exact_mod_cast a3
    have hh := hG g' a1 a2
    simp only [Gd, row_eq] at hh
    rcases hh with hh | hh <;> linarith [(I.cm.fx g' a1).1, (I.cm.fx g' a1).2]
  · refine .inr ⟨hd, hΞ, ⟨g1, g2⟩, fun j j1 j2 => ?_⟩
    have hj := hG j j1 j2
    have := rr_one col j
    simp only [Gd, row_eq] at hj
    rcases hj with hj | hj <;> linarith [(I.cm.fx j j1).1]

/-- The level, if the leader looks, or if a view for `v - κ + 1/2` is excluded. -/
theorem lev (hG : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = v := (I.lev_or C (i := l) fun j j1 _ => hG j j1).resolve_right fun h => h.2.2.1.1 rfl

theorem flat (V : ℝ) : ¬ ∀ j, j ≠ l → (x j).2 = V := fun h => by
  obtain ⟨g, g1, g2⟩ := I.cm.low C
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  linarith [h g g1, h p I.p1.1.1, (I.cm.fx g g1).2, I.p1.2.1]

/-- **A pattern of last signals is that of `v`**: one follower that rests exactly on its row is enough. -/
theorem pin (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨f, f1, f3, ⟨-, h3⟩, -⟩ := I.one i
  have h1 := (h.1 f ⟨f1, f3⟩).2
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  have := (I.cm.fx g g1).2
  linarith

/-- **A good view beside the middle column**: the leader is on a ray of the signals of `v` or of `v - κ + 1/2`. -/
theorem snd_off (h0 : (x l).1 ≠ 0) (h : Snd col x l) : ∃ Ξ, (Ξ = v ∨ Ξ = v - (palette col).card + 1 / 2) ∧
    ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t := by
  obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  refine ⟨Ξ, ?_, q, hq, t, t0, t1, ht⟩
  by_cases hj : ∃ i, i ≠ l ∧ x l = signalFor col x 0 Ξ i
  · obtain ⟨i, i1, i2⟩ := hj
    refine (I.lev_or C (i := i) (fun j j1 j2 => ?_)).imp_right fun h => h.2.1
    rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
    · exact h
    · exact absurd (C.dec j1 i1 (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col i)) (rk_le _ _) h i2).1 j2
  · refine .inl (I.lev C fun j j1 => ?_)
    rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
    · exact h
    · exact absurd ⟨j, j1, h⟩ hj

/-- **A move keeps the state.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Fv col x' y l v B p := by
  have hN := I.cm.nr C I.nu h
  refine ⟨I.cm.move C h C', I.bl, I.an_move C h C', ⟨I.p1.1, gt_mv h I.p1.2.1 I.p1.2.2, I.p1.2.2⟩,
    I.hr.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, gt_mv h h2 h3, h3⟩) (.imp_right fun ⟨h1, h2⟩ => ⟨h1, fun j j1 j2 j3 => by_contra fun h' =>
      absurd j3 (not_le.2 (gt_mv h (not_le.1 fun h'' => h' (h2 j j1 j2 h'')) (not_le.1 h')))⟩), fun j j1 j2 j3 => ?_, fun hx => ?_, fun h0' => ?_, fun hx g g1 g2 => ?_, fun hx => ?_⟩
  · have := I.ex j j1 j2 j3
    rw [h.fix this.1]; exact this
  · by_cases hx1 : |(x l).1| < 2 / 5
    · rcases I.hs hx1 with p | p | p | p
      · exact .inl p
      · refine .inr (.inl ?_)
        obtain ⟨β, -, -, hβ⟩ := id h l
        have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
        rw [e2, p]; ring
      · exact .inr (.inr (.inl p))
      · rcases I.cm.ld with (⟨-, o⟩ | ⟨h0, h1 | h1⟩) | H
        · obtain ⟨β, b0, b1, hβ⟩ := id h l
          rw [hβ] at hx ⊢
          exact .inr (.inr (.inr (((o.way b0 b1).1 hx).2.2.trans p)))
        · exact .inl h1
        · exact .inr (.inr (.inr ((h.le le_rfl h1).trans p)))
        · linarith [(SevenOddBottom.Bt.ray_hm C H).1.1, I.cm.k3]
    · rcases I.cm.ld with (⟨-, o⟩ | ⟨h0, -⟩) | H
      · obtain ⟨β, b0, b1, hβ⟩ := id h l
        rw [hβ] at hx
        exact absurd ((o.way b0 b1).1 hx).1 hx1
      · rw [h0, abs_zero] at hx1; norm_num at hx1
      · linarith [(SevenOddBottom.Bt.ray_hm C H).2.1]
  · rcases I.cm.ld with (⟨h0, o⟩ | ⟨h0, -⟩) | H
    · obtain ⟨β, b0, b1, hβ⟩ := id h l
      have := (o.move b0 b1).side
      rw [← hβ, h0', zero_mul] at this
      exact absurd this (lt_irrefl _)
    · rcases I.nu h0 with p | p
      · exact .inl (h.ge p le_rfl)
      · by_cases h' : (y l).2 ≤ (x l).2
        · exact .inl (h.ge h' le_rfl)
        · exact .inr (h.ge p (p.trans (not_le.1 h').le))
    · exact .inr (h.ge (SevenOddBottom.Bt.ray_hm C H).1.1 (SevenOddBottom.Bt.ray_hm C H).1.2)
  · exact h.ge (I.dw (hN hx) g g1 g2) le_rfl
  · obtain ⟨β, b0, b1, hβ⟩ := id h l
    have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
    rcases I.wi (hN hx) with ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, g, g1, g2, g3⟩ | ⟨w, w1, ⟨w2, w3 | ⟨w3, w4⟩⟩ | ⟨w2, w3⟩⟩
    · have sg : signalFor col x' 0 v q = signalFor col x 0 v q := by unfold signalFor; rw [C.same C' hq]
      refine .inl ⟨q, hq, t + β * (t' - t), t', by nlinarith, by nlinarith, t0', t1', ?_, by rw [sg]; exact p2⟩
      rw [sg, hβ, p1, p2, way_ray]
    · exact .inr (.inl ⟨by rw [e2, p1, p2]; ring, p2⟩)
    · exact .inr (.inr (.inl ⟨by rw [e2, p1]; ring, g, g1, by rw [h.fix g2]; exact g2, by rw [h.fix g2]; exact g3⟩))
    · refine .inr (.inr (.inr ⟨w, w1, .inl ⟨w2, ?_⟩⟩))
      obtain ⟨γ, c0, c1, hγ⟩ := id h w
      have f2 : (x' w).2 = (x w).2 + γ * ((y w).2 - (x w).2) := by rw [hγ]; rfl
      have hyw := (I.cm.fy w w1).2
      rcases c1.lt_or_eq with hc | hc
      · left; rw [f2]
        nlinarith [mul_nonneg c0 (sub_nonneg.2 hyw), mul_pos (sub_pos.2 hc) (sub_pos.2 w3)]
      · have : x' w = y w := by rw [hγ, hc]; unfold partWay; ext <;> simp only <;> ring
        rw [this]
        rcases hyw.lt_or_eq with h' | h'
        · exact .inl h'
        · exact .inr ⟨rfl, h'⟩
    · exact .inr (.inr (.inr ⟨w, w1, .inl ⟨w2, .inr (by rw [h.fix w3]; exact ⟨w3, w4⟩)⟩⟩))
    · exact .inr (.inr (.inr ⟨w, w1, .inr ⟨w2, (h.le le_rfl (I.dw (hN hx) w w1 w2)).trans_lt w3⟩⟩))

omit C in
/-- A follower with a new target. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2) (h3 : i ∉ B → rr col i < (palette col).card → y' i = x i)
    (h4 : v - (palette col).card + 1 / 2 < (x i).2 → v - (palette col).card + 1 / 2 < (y' i).2) (h5 : Nr x l v → rr col i = (palette col).card → (y' i).2 ≤ (x i).2) (h6 : Nr x l v → Wi col x y' l v B)
    (h7 : Px col x l B i → (x i).2 = v - rr col i - 1 / 2 → y' i = x i) (h8 : rr col i < (palette col).card → v - (palette col).card - 1 / 2 < (x i).2 → v - (palette col).card - 1 / 2 < (y' i).2)
    (h9 : (x i).2 ≤ v - (palette col).card + 1 / 2 → (y' i).2 ≤ v - (palette col).card + 1 / 2) : Fv col x y' l v B p := by
  have hl := hy l hi.symm
  have hA : Lv col x y' l v B p := I.an_put (fun j a1 a2 a3 => by
    by_cases h : j = i
    · subst h; exact h7 a1 a2
    · rw [hy j h]; exact a3) fun j _ a2 a3 a4 => by
    by_cases h : j = i
    · subst h; exact h8 a2 a3
    · rw [hy j h]; exact a4
  refine ⟨I.cm.put hi hy h1, I.bl, hA, ⟨I.p1.1, I.p1.2.1, ?_⟩, 
    I.hr.imp (fun ⟨a1, a2, a3⟩ => ⟨a1, a2, if h : p = i then h ▸ h4 (h ▸ a2) else by rw [hy p h]; exact a3⟩) (.imp_right fun ⟨a1, a2⟩ => ⟨a1, fun j j1 j2 j3 => by
      by_cases h : j = i
      · subst h; exact h9 j3
      · rw [hy j h]; exact a2 j j1 j2 j3⟩), fun j j1 j2 j3 => ?_, by rw [hl]; exact I.hs, by rw [hl]; exact I.nu, fun hN g g1 g2 => ?_, h6⟩
  · by_cases h : p = i
    · rw [h]; exact h8 (h ▸ I.p1.1.2) (h ▸ I.p1.2.1)
    · rw [hy p h]; exact I.p1.2.2
  · refine ⟨?_, (I.ex j j1 j2 j3).2⟩
    by_cases h : j = i
    · subst h; exact h3 j2 j3
    · rw [hy j h]; exact (I.ex j j1 j2 j3).1
  · by_cases h : g = i
    · subst h; exact h5 hN g2
    · rw [hy g h]; exact I.dw hN g g1 g2

/-- **The new target of a follower**: none; or a last signal of the pattern of `v`; or a call to a row below its right row, while all others are on their rows; or `Mc`, a call under `v - κ + 1/2`. -/
theorem turn (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) :
    z = x i ∨
    ((x l).1 = 0 ∧ z.2 ≠ (x i).2 ∧ ∃ k : ℕ, rr col i ≤ k ∧ k ≤ (palette col).card ∧
      (v - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ v - 1 / 2 - k) ∧ (v - 1 / 2 - k - 1 / 4 ≤ z.2 ∧ z.2 ≤ v - 1 / 2 - k) ∧
      (z.2 = v - 1 / 2 - k ∨ z.2 = v - 1 / 2 - k - 1 / 4 ∨ ρ ≤ |z.2 - (x i).2|) ∧
      ((x i).2 < z.2 → k = (palette col).card → (x l).2 = v - (palette col).card - 1 / 2) ∧ (z.2 < (x i).2 → k = (palette col).card ∧ (x l).2 ≠ v - (palette col).card - 1 / 2 ∧ (Nr x l v → (x l).2 = v) ∧ ∀ j, j ≠ l → j ≠ i → rr col j = (palette col).card → |(x i).1| ≤ |(x j).1|)) ∨
    ((x l).1 ≠ 0 ∧ (∀ j, j ≠ l → j ≠ i → (x j).2 = v - rr col j - 1 / 2) ∧ ∃ k : ℕ, rr col i < k ∧ k ≤ (palette col).card ∧
      x l = sig n (palette col).card 0 v (x i).1 k ∧ v - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = v - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2)) ∨
    Mc col x y l v p i z := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have hfi := I.cm.fx i hi
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have far : ∀ {p : ℝ}, ρ ^ 2 ≤ p ^ 2 → ρ ≤ |p| := fun h => (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rcases goal C hi hW hT hz with ⟨h0, M, k, k1, k2, hP, hown, -, hd⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · left
    obtain rfl := I.pin C hi hP
    obtain ⟨M', k', h⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain rfl := I.pin C hi h.pat
    obtain rfl := rank_eq hown h.own
    have hz2 : z.2 ≠ (x i).2 := fun h' => hz (Prod.ext h.side h')
    obtain ⟨M'', k'', q1, q2, q3, hP'', hup, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    obtain rfl := I.pin C hi hP''
    obtain rfl := rank_eq hown q3
    refine ⟨h0, hz2, k, ?_, k2, hown, h.new, hd.imp_right fun h => h.imp_right far, fun g g3 => ?_, fun g => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k + 1 := by linarith [hown.1]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · rw [(hup g).2 (g3.trans I.cm.rl.symm), g3]; ring
    · obtain ⟨g1, g0, -, g4⟩ := h.down g
      have g3 := g1.trans I.cm.rl
      have g3r : ((k : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g3
      refine ⟨g3, fun h' => ?_, fun hN => ?_, fun j j1 j2 j3 => g0 j j1 j2 (j3.trans g3.symm)⟩
      · rcases g4 with g4 | ⟨k₀, -, a2, a3⟩
        · linarith
        · have : ((k₀ : ℕ) : ℝ) = (palette col).card := by linarith
          exact a2 (by rw [g3]; exact_mod_cast this)
      · rcases g4 with g4 | ⟨k₀, a1, -, a3⟩
        · linarith
        · have : (1 : ℝ) ≤ k₀ := by exact_mod_cast a1
          linarith [hN.2]
  · right
    obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    rcases I.lev_or C hG with hΞ | ⟨m1, m2, ⟨-, m3⟩, m4⟩
    swap
    · right
      rw [m2] at p3 z2
      exact ⟨m1, ⟨hi, m3⟩, m4, h0, ⟨k', p1, p2, p3, by unfold row at z2; linarith⟩, hW, hL, lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)⟩
    left
    obtain rfl := hΞ
    obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
    subst ek
    have eΞ : Ξ = Ξ' := by
      have := congrArg Prod.snd (hs.symm.trans p3)
      unfold sig at this; simp only at this; linarith
    subst eΞ
    unfold row at r1 z2 hd
    have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    refine ⟨h0, fun j j1 j2 => I.exact j1 (hG j j1 j2), k, ?_, k2, hs, by linarith, hlt, hd.imp (fun h => by linarith) fun h => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k := by linarith [hfi.2]
      exact_mod_cast this
    · have := far h
      rwa [abs_of_neg (by linarith), neg_sub] at this

/-- **The leader looks**: the state stays; and without a good view the leader does not go up. -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x l ρ (y' l)) : Fv col x y' l v B p ∧ ((x l).1 = 0 ∨ ¬ Snd col x l → (y' l).2 ≤ (x l).2) := by
  have kk := I.cm.k3
  have mk : Cm col x y' l v → (|(x l).1| < 2 / 5 → (y' l).1 = 0 ∨ (y' l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y' l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4) →
      ((x l).1 = 0 → (y' l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2) → (Nr x l v → Wi col x y' l v B) → Fv col x y' l v B p := fun h1 h2 h3 h4 =>
    ⟨h1, I.bl, I.an_put (fun j a1 _ a3 => by rw [hy j a1.1]; exact a3) fun j a1 _ _ a4 => by rw [hy j a1]; exact a4, ⟨I.p1.1, I.p1.2.1, by rw [hy p I.p1.1.1]; exact I.p1.2.2⟩,
      I.hr.imp (fun ⟨a1, a2, a3⟩ => ⟨a1, a2, by rw [hy p I.p1.1.1]; exact a3⟩) (.imp_right fun ⟨a1, a2⟩ => ⟨a1, fun j j1 => by rw [hy j j1]; exact a2 j j1⟩), fun j j1 j2 j3 => by rw [hy j j1]; exact I.ex j j1 j2 j3, h2, h3,
      fun hN g g1 g2 => by rw [hy g g1]; exact I.dw hN g g1 g2, h4⟩
  have lift : Wt col x y l v B → Wt col x y' l v B := fun h => h.lift fun w w1 _ _ => hy w w1
  by_cases hS : Snd col x l
  swap
  · obtain ⟨c1, c2, -, c4, c5⟩ := I.cm.brk C hW hS (I.flat C) hyl hy hT
    refine ⟨mk c1 (fun hx => (c5 hx).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))) (fun _ => .inl c2) fun hN => ?_, fun _ => c2⟩
    by_cases hE : ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2
    · rcases I.wi hN with ⟨q, hq, t, -, t0, t1, -, -, p1, -⟩ | ⟨p1, -⟩ | ⟨-, g, g1, g2, g3⟩ | h
      · exact absurd (SevenOddSingle.snd_ray C hE hq t0 t1 p1) hS
      · exact .inr (.inl ⟨p1, (c4 hN).trans p1⟩)
      · exact .inr (.inr (.inl ⟨c4 hN, g, g1, by rw [hy g g1.1]; exact g2, g3⟩))
      · exact .inr (.inr (.inr (lift h)))
    · push Not at hE
      obtain ⟨j, j1, j2⟩ := hE
      exact .inr (.inr (.inr (I.offs j1 j2)))
  by_cases h0 : (x l).1 = 0
  · have x0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    obtain ⟨M, d, hV⟩ : ∃ M d, SevenOddPattern.Vw col x l M d := by
      rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with h | hG
      · exact h
      have hv : (x l).2 = v := I.lev C hG
      have hE : ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2 := fun j hj => I.exact hj (by rw [← hv]; exact hG j hj)
      have : (0 : ℝ) ≤ rk (palette col) (col l) := Nat.cast_nonneg _
      exact ⟨v - 1 / 2, col l, mem_palette col l, fun j hj => by rw [hE j hj]; constructor <;> linarith, fun j hj h => absurd (by rw [hE j hj]; ring) h, h0,
        by rw [hv]; linarith, by rw [hv]; linarith, .inl (by rw [hv]; ring)⟩
    -- the old targets play no part in a *Look*
    set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
    have hne : y₁ ≠ x := fun h => by
      have := congrArg Prod.snd (congrFun h l)
      simp only [hy₁] at this; linarith
    have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
    obtain ⟨p1, p2, p3, p4⟩ := ((SevenOddPattern.lead_look K h0 hρ hT).resolve_left fun h => h.1 hS).2 M d hV
    obtain rfl := I.pin C I.p1.1.1 (hV.pat.mono fun j hj => hj.1)
    have : ((rk (palette col) d : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have hxv := I.cm.xl.2
    refine ⟨mk (I.cm.led hy ⟨by linarith, p3.trans hxv⟩ (fun _ => .inl (by rw [p1, abs_zero]; norm_num)) (.inl (.inr ⟨h0, .inl p1⟩))) (fun _ => .inl p1) (fun _ => .inl p3) fun hN => ?_,
      fun _ => p3⟩
    by_cases hq : ∀ f, f ≠ l → col f = d → (x f).2 ≠ v - 1 / 2 - rk (palette col) d - 1 / 4
    · have : y' = y := funext fun j => by
        by_cases hj : j = l
        · rw [hj, p4 hq, hyl]
        · exact hy j hj
      rw [this]; exact I.wi hN
    · push Not at hq
      obtain ⟨f, f1, f2, f3⟩ := hq
      refine .inr (.inr (.inr (I.offs f1 fun h => ?_)))
      have : ((rr col f : ℕ) : ℝ) = rk (palette col) d := by unfold rr; rw [f2]
      linarith
  -- a good view beside the column: home, or the leader rests (also in a view for `v - 5/2`)
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact ⟨I, fun h => h.elim (fun h => absurd h h0) fun h => absurd hS h⟩
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨hE, q, hq, t, t0, t1, ht⟩ : (∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) ∧ ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
    obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
    have hG := (snd_live C hS hW (fun H hH => I.flat C H fun j hj => hH.1 j (C.inn hj)) hL hSr).resolve_left hz
    obtain rfl := I.lev C hG
    obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -⟩ := hSr
    exact ⟨fun j hj => I.exact hj (hG j hj), q, hq, t, t0, t1, ht⟩
  obtain ⟨β, b0, b1, h⟩ := SevenOddSingle.ray_home C hE h0 hS hW (fun H hH => I.flat C H fun j hj => hH.1 j (C.inn hj)) hL
  have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by
    rw [h, ← way_ray, ← ht, onWay_zero]
  have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
  have s1 : t + β * (0 - t) ≤ t := by nlinarith
  obtain ⟨-, q1, q2, q3⟩ := C.ray hq s0 (s1.trans t1) h
  exact ⟨mk (I.cm.led hy ⟨by linarith, q2⟩ (fun _ => .inl (by linarith)) (.inr ⟨q, hq, t, _, s0, s1, t1, ht, h⟩)) (fun _ => .inr (.inr (.inl q1))) (fun h => absurd h h0)
    fun _ => .inl ⟨q, hq, t, _, t0, t1, s0, s1.trans t1, ht, h⟩, fun h => h.elim (fun h => absurd h h0) fun h => absurd hS h⟩

/-- **A follower looks**: it gets a wrong call and the state is `Te`; or it gets a call under `v - κ + 1/2` (`Mc`); or the state stays, and its target stays or its number goes down (`SevenOddBottom.F2` while the leader is on the lowest row, else `F1`). -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : (∃ g₁ g₂, Te col x y' l v i g₁ g₂) ∨ Mc col x y l v p i (y' i) ∨ (Fv col x y' l v B p ∧ (y' i = y i ∨
      (Bp col x l v ∧ F2 col ρ v (if i ∈ B then i else l) i (y' i).2 < F2 col ρ v (if i ∈ B then i else l) i (y i).2) ∨
      (¬ Bp col x l v ∧ F1 col ρ v (if i ∈ B then i else l) i (y' i).2 < F1 col ρ v (if i ∈ B then i else l) i (y i).2))) := by
  have kk := I.cm.k3
  have c3 := I.cm.c3
  have rl' : ((rr col l : ℕ) : ℝ) = (palette col).card := by exact_mod_cast I.cm.rl
  have hfi := I.cm.fx i hi
  have hl := hy l hi.symm
  rcases I.turn C hW hi hρ hT with h | ⟨h0, hz2, k, k1, k2, hown, hnew, hd, hup, hdn⟩ | ⟨h0, hE, k, k1, k2, hs, z1, z2, -⟩ | h
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact .inr (.inr ⟨I, .inl rfl⟩)
  · right; right
    have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have k1' : ((rr col i : ℕ) : ℝ) ≤ k := by exact_mod_cast k1
    -- a follower exactly on its row goes down only, and then it has the last rank
    have own : (x i).2 = v - rr col i - 1 / 2 → rr col i = (palette col).card ∧ (y' i).2 < (x i).2 := fun h1 => by
      obtain rfl : rr col i = k := rank_eq (M := v - 1 / 2) (p := (x i).2) ⟨by linarith, by linarith⟩ hown
      rcases lt_or_gt_of_ne hz2 with g | g
      · exact ⟨(hdn g).1, g⟩
      · linarith [hnew.2]
    have key : i ∈ B ∨ (i ∉ B ∧ rr col i = (palette col).card) := by
      by_cases hia : i ∈ B
      · exact .inl hia
      refine .inr ⟨hia, by_contra fun hr => hr (own (I.ex i hi hia (lt_of_le_of_ne (I.cm.le3 i) hr)).2).1⟩
    refine ⟨I.put hi hy ⟨by linarith [hnew.1], by linarith [hnew.2]⟩ (fun h1 h3 => ?_) (fun h => ?_) (fun hN h3 => ?_) (fun hN => ?_)
      (fun ⟨_, a1⟩ a2 => ?_) (fun _ a2 => ?_) (fun a2 => ?_), .inr ?_⟩
    · rcases key with h | ⟨-, h⟩
      · exact absurd h h1
      · omega
    · have h1 := h
      have : ((k : ℕ) : ℝ) + 1 < (palette col).card := by linarith [hown.2]
      have : k + 1 < (palette col).card := by exact_mod_cast this
      have : ((k : ℕ) : ℝ) + 1 + 1 ≤ (palette col).card := by exact_mod_cast this
      linarith [hnew.1]
    · by_contra g
      have := hup (not_le.1 g) (by omega)
      linarith [hN.2]
    · rcases I.wi hN with ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, g, g1, g2, g3⟩ | h
      · exact .inl ⟨q, hq, t, t', t0, t1, t0', t1', p1, by rw [hl]; exact p2⟩
      · exact .inr (.inl ⟨p1, by rw [hl]; exact p2⟩)
      · by_cases hgi : g = i
        · subst hgi
          have := (hdn (own g3).2).2.2.1 hN
          exact .inr (.inl ⟨this, by rw [hl, p1]; exact this⟩)
        · exact .inr (.inr (.inl ⟨by rw [hl]; exact p1, g, g1, by rw [hy g hgi]; exact g2, g3⟩))
      · refine .inr (.inr (.inr (h.lift fun w w1 w2 w3 => hy w fun hwi => ?_)))
        subst hwi
        have := (I.bl w w2).2
        have := (own w3).1
        omega
    · rcases a1 with ⟨a1, a3⟩ | ⟨-, g', g1, g2, g3⟩
      · exact absurd (own a2).1 (by omega)
      · exact absurd ((hdn (own a2).2).2.2.2 g' g1 (fun h => by rw [h] at g3; exact lt_irrefl _ g3) g2) (not_le.2 g3)
    · have : ((k : ℕ) : ℝ) < (palette col).card := by linarith [hown.2]
      have : ((k : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast (by exact_mod_cast this : k < (palette col).card)
      linarith [hnew.1]
    · have : ((palette col).card : ℝ) < k + 2 := by linarith [hown.1]
      have : (palette col).card < k + 2 := by exact_mod_cast this
      have : ((palette col).card : ℝ) ≤ k + 1 := by exact_mod_cast Nat.lt_succ_iff.1 this
      linarith [hnew.2]
    rw [hyi]
    have mem : ∀ {p : ℝ}, p = v - 1 / 2 - (palette col).card ∨ p = v - 1 / 2 - (palette col).card - 1 / 4 → p ∈ ends (v - (palette col).card + 1) := fun h => by
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with h | h
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
    have il : i ∉ B → i ≠ (if i ∈ B then i else l) := fun h => by rw [ite_eq_right h]; exact hi
    have ib : i ∈ B → i = (if i ∈ B then i else l) := fun h => by rw [ite_eq_left h]
    generalize (if i ∈ B then i else l) = a at il ib ⊢
    rcases lt_or_gt_of_ne hz2 with g | g
    · -- down: the rank read is the last one
      obtain ⟨e1, e2, -⟩ := hdn g
      have e1' : ((k : ℕ) : ℝ) = (palette col).card := by exact_mod_cast e1
      rw [e1'] at hown hnew hd
      have hlt : dnc ρ (v - (palette col).card + 1) (y' i).2 < dnc ρ (v - (palette col).card + 1) (x i).2 := by
        refine dnc_lt hρ (by linarith [hnew.1]) g ?_
        rw [← or_assoc] at hd
        exact hd.imp mem fun h => by rwa [abs_of_neg (by linarith), neg_sub] at h
      refine .inr ⟨fun hB => e2 (by rw [hB.2, rl']), ?_⟩
      unfold F1
      rcases key with h | ⟨h, h'⟩
      · simp only [ite_eq_left (ib h)]
        rw [ite_eq_left (by linarith [hnew.2]), ite_eq_left (by linarith [hown.2])]; exact hlt
      · simp only [ite_eq_right (il h), ite_eq_left (h')]; exact hlt
    · -- up
      have hd' : (y' i).2 = v - k - 1 / 2 ∨ ρ ≤ (y' i).2 - (x i).2 := by
        rcases hd with h | h | h
        · exact .inl (by linarith)
        · linarith [hown.1]
        · right; rwa [abs_of_pos (by linarith)] at h
      have hub := ub_lt hρ (k2) (by linarith [hnew.2]) g hd'
      by_cases hB : Bp col x l v
      · refine .inl ⟨hB, ?_⟩
        unfold F2
        rcases key with h | ⟨h, h'⟩
        · simp only [ite_eq_left (ib h)]; exact hub
        · simp only [ite_eq_right (il h), ite_eq_left (h')]
          have hk : ((k : ℕ) : ℝ) = (palette col).card := by exact_mod_cast le_antisymm k2 (h' ▸ k1)
          rw [hk] at hd' hnew
          exact upc_lt hρ (by linarith [hnew.2]) g (hd'.imp (fun h => mem (.inl (by linarith))) id)
      · refine .inr ⟨hB, ?_⟩
        have hk : k ≠ (palette col).card := fun h => hB ⟨h0, by rw [hup g h, rl']⟩
        have hk' : ((k : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast lt_of_le_of_ne k2 hk
        unfold F1
        rcases key with h | ⟨-, h'⟩
        · simp only [ite_eq_left (ib h)]
          rw [ite_eq_right (by linarith [hnew.1]), ite_eq_right (by linarith [hown.1])]; exact hub
        · exact absurd (le_antisymm k2 (h' ▸ k1)) hk
  · -- a wrong call
    left
    have k2c := k2
    obtain ⟨c1, c2, c3', -, c5⟩ := C.facts hi (by omega) k2c hs
    have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have hN : Nr x l v := ⟨by linarith, c3'.le⟩
    have noray : ∀ {q t}, q ≠ l → 0 ≤ t → t ≤ 1 → x l = onWay 0 v (signalFor col x 0 v q) t → False := fun {q t} hp t0 t1 p1 => by
      have hr := (C.ray hp t0 t1 p1).1
      rw [c1] at hr
      have ht : t = 1 := by nlinarith
      have h : x l = signalFor col x 0 v q := p1.trans (by rw [ht, onWay_one])
      obtain ⟨h1, h3⟩ := C.dec hi hp (by omega) k2c (rk_pos (mem_palette col q)) (rk_le _ _) hs h
      subst h1
      exact absurd h3 (ne_of_gt k1)
    have o : Out (x l) (y l) (fun _ : Fin n => False) x := by
      rcases I.cm.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨p, hp, t, t', t0, t1, t2, p1, -⟩
      · exact o
      · exact absurd h h0
      · exact (noray hp (t0.trans t1) t2 p1).elim
    -- two others that rest on their rows, and one above the lowest row
    obtain ⟨f, w, ⟨f1, f3⟩, ef, w1, w2, w3, hpp⟩ : ∃ f w, (f ≠ l ∧ f ≠ i) ∧ (y f = x f ∧ (x f).2 = v - rr col f - 1 / 2) ∧ (w ≠ l ∧ w ≠ i) ∧ f ≠ w ∧ (y w = x w ∧ (x w).2 = v - rr col w - 1 / 2) ∧
        ∃ p', (p' ≠ l ∧ p' ≠ i) ∧ v - (palette col).card - 1 / 2 < (x p').2 ∧ v - (palette col).card - 1 / 2 < (y p').2 := by
      rcases I.an with an | ⟨an, hx, p', ⟨p1, p2, -⟩, p4, p5⟩
      swap
      · obtain ⟨f, w, h1, ⟨h2, h3⟩, h4, h5⟩ := an i
        refine ⟨f, w, ⟨h3.1, h2⟩, hx f h3, ⟨h5.1, h4⟩, h1, hx w h5, ?_⟩
        by_cases hpi : p = i
        · exact ⟨p', ⟨p1, fun h => p2 (h.trans hpi.symm)⟩, p4, p5⟩
        · exact ⟨p, ⟨I.p1.1.1, hpi⟩, I.p1.2.1, I.p1.2.2⟩
      have more : i ∈ B ∨ ∃ w, (w ≠ l ∧ w ≠ i) ∧ (w ∈ B ∨ rr col w = (palette col).card) ∧ y w = x w ∧ (x w).2 = v - rr col w - 1 / 2 := by
        rcases I.wi hN with ⟨q, hq, t, -, t0, t1, -, -, p1, -⟩ | ⟨p1, -⟩ | ⟨-, g, g1, g2, g3⟩ | ⟨w, w1, ⟨w2, w3⟩ | ⟨w2, w3⟩⟩
        · exact (noray hq t0 t1 p1).elim
        · linarith
        · exact .inr ⟨g, ⟨g1.1, fun h => by rw [h] at g1; omega⟩, .inr g1.2, g2, g3⟩
        · by_cases hwi : w = i
          · exact .inl (hwi ▸ w2)
          · rcases w3 with w3 | w3
            · exact absurd (hE w w1 hwi) w3.ne
            · exact .inr ⟨w, ⟨w1, hwi⟩, .inl w2, w3⟩
        · exact absurd (hE w w1 fun h => by rw [h] at w2; omega) w3.ne
      obtain ⟨f, f1, f2, f3, f4⟩ := an i
      obtain ⟨w, w1, w2, w3⟩ : ∃ w, (w ≠ l ∧ w ≠ i) ∧ f ≠ w ∧ y w = x w ∧ (x w).2 = v - rr col w - 1 / 2 := by
        rcases more with h | ⟨w, w1, w2, w3⟩
        · obtain ⟨g, g1, g2, g3, g4⟩ := an f
          exact ⟨g, ⟨g1, fun h' => g2 (h' ▸ h)⟩, g3.symm, I.ex g g1 g2 g4⟩
        · exact ⟨w, w1, fun h => w2.elim (fun h' => f2 (h ▸ h')) fun h' => by rw [← h] at h'; omega, w3⟩
      have ef := I.ex f f1 f2 f4
      have f5 : ((rr col f : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast f4
      exact ⟨f, w, ⟨f1, f3⟩, ef, w1, w2, w3, f, ⟨f1, f3⟩, by linarith [ef.2], by rw [ef.1]; linarith [ef.2]⟩
    refine ⟨f, w, I.cm.put hi hy ⟨by linarith, z2.le.trans hfi.2⟩, hi, w2, ⟨⟨f1, f3⟩, by rw [hy f f3]; exact ef⟩, ⟨w1, by rw [hy w w1.2]; exact w3⟩, h0,
      by rw [hl]; exact o, fun hx => ⟨c3'.le, ?_⟩, c1.ge, fun _ => ⟨k, k1, k2c, hs⟩, hpp.imp fun p' h => ⟨h.1, by rw [hy p' h.1.2]; exact h.2⟩⟩
    rw [hl]
    rcases I.hs hx with h | h | h | h
    · have := o.side; rw [h, mul_zero] at this; exact absurd this (lt_irrefl _)
    · rw [h]; exact c3'.le
    · exact h
    · linarith
  · exact .inr (.inl h)

omit C in
/-- **How the leader leaves the lowest row**, by a move. -/
theorem bp_move (H : Mv x y x') (hB : Bp col x l v) : Bp col x' l v ∨ Low col x' y l v := by
  have rl' : ((rr col l : ℕ) : ℝ) = (palette col).card := by exact_mod_cast I.cm.rl
  by_cases h : Bp col x' l v
  · exact .inl h
  have hy : (y l).2 ≤ v - rr col l - 1 / 2 := by
    rcases I.nu hB.1 with h | h
    · rw [← hB.2]; exact h
    · linarith [hB.2]
  exact .inr ⟨H.le hB.2.le hy, hy, h⟩

theorem low_move (H : Mv x y x') (hL : Low col x y l v) : Low col x' y l v := by
  obtain ⟨h1, h3, h4⟩ := hL
  have rl' : ((rr col l : ℕ) : ℝ) = (palette col).card := by exact_mod_cast I.cm.rl
  refine ⟨H.le h1 h3, h3, fun hB => ?_⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  rcases I.cm.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
  · have := (o.move b0 b1).side
    rw [← hβ, hB.1, zero_mul] at this
    exact lt_irrefl _ this
  · have h5 : (x l).2 < v - rr col l - 1 / 2 := lt_of_le_of_ne h1 fun h => h4 ⟨h0, h⟩
    have h6 : (y l).2 ≤ (x l).2 := (I.nu h0).resolve_right fun h => by linarith
    linarith [H.le le_rfl h6, hB.2]
  · linarith [(SevenOddBottom.Bt.ray_hm C h).1.1]

/-- On the lowest row or below it the leader does not get a higher target. -/
theorem lead_low (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x l ρ (y' l)) (hL : Low col x y l v) : Low col x y' l v := by
  have rl' : ((rr col l : ℕ) : ℝ) = (palette col).card := by exact_mod_cast I.cm.rl
  refine ⟨hL.1, le_trans ((I.lead C hW hyl hy hρ hT).2 ?_) hL.1, hL.2.2⟩
  by_cases h0 : (x l).1 = 0
  · exact .inl h0
  refine .inr fun hS => ?_
  obtain ⟨Ξ, hΞ, q, hq, t, t0, t1, ht⟩ := I.snd_off C h0 hS
  rcases hΞ with rfl | rfl <;> linarith [(C.ray hq t0 t1 ht).2.1, hL.1]

end Fv

/-! ## From `SevenOddSink.Sk` to the final phase -/

section enter

open SevenOddSink (Sk Fin4 Dear Rd serve)

variable {η V : ℝ} {a : Fin n} {P : Finset (Fin n)}

/-- **What `Sk` does not say.**  A leader on the middle column that stays there keeps its height; and `a`, if it has the first rank, is higher than `v - 5/2`, or it has landed far below its row and the
leader goes outwards for ever. -/
def Kx (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v η : ℝ) (a : Fin n) : Prop :=
  ((x l).1 = 0 → (y l).1 = 0 → (y l).2 = (x l).2) ∧ (rr col a = 1 → (v - 5 / 2 < (x a).2 ∧ v - 5 / 2 < (y a).2) ∨
    ((x a).2 < v - η - rr col a - 1 / 2 ∧ (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x))

variable (I : Sk col x y e l v η V a P q) (C : Fix col x y e l) (D : SevenOddSink.FewPaid n (palette col).card e l η P)
include I

include D in
/-- Fewer than `n - 4` calls are paid. -/
theorem few : P.card + 4 < n := by
  by_contra h
  have := D P Finset.Subset.rfl I.pl (not_lt.1 h)
  linarith [I.pay, I.lv.1]

theorem kx_move (K : Kx col x y l v η a) (h : Mv x y x') : Kx col x' y l v η a := by
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  refine ⟨fun h1 h2 => ?_, fun ra => ?_⟩
  · by_cases h0 : (x l).1 = 0
    · rw [e2, K.1 h0 h2]; ring
    · rw [h2] at e1
      have : (1 - β) * (x l).1 = 0 := by rw [← h1, e1]; ring
      have hb : β = 1 := by linarith [(mul_eq_zero.1 this).resolve_right h0]
      rw [e2, hb]; ring
  · rcases K.2 ra with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      obtain ⟨γ, c0, c1, hγ⟩ := id h a
      have f2 : (x' a).2 = (x a).2 + γ * ((y a).2 - (x a).2) := by rw [hγ]; rfl
      refine ⟨?_, h2⟩
      rw [f2]
      rcases c1.lt_or_eq with hc | hc
      · nlinarith [mul_nonneg c0 (sub_pos.2 h2).le, mul_pos (sub_pos.2 hc) (sub_pos.2 h1)]
      · rw [hc]; linarith
    · right
      have hm := h3.move b0 b1
      rw [← hβ] at hm
      refine ⟨SevenOddServed.mv_lt h h1 I.yaa, fun h' => ?_, hm.mono fun j hj => hj.elim⟩
      have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this

include C D

/-- **`a` looks while the leader is on the middle column**: it does not go below `v - 5/2`.  Else it would read the last rank in a pattern in which three followers, one of the last rank and two of the
second, are neither near the level nor on their rows; so three calls would be paid. -/
theorem kx_last (h7 : n = 7) (c3 : (palette col).card = 3) (rl : rr col l = 3) (ra : rr col a = 1) (h0 : (x l).1 = 0) {k : ℕ} (hxa : v - 5 / 2 < (x a).2)
    (hL : SevenSpanMid.LastSig col x l a z M k) : v - 5 / 2 < z.2 := by
  by_contra hz
  have hlt : z.2 < (x a).2 := lt_of_le_of_lt (not_lt.1 hz) hxa
  have hk : k = 3 := (hL.down hlt).1.trans rl
  have hk' : ((k : ℕ) : ℝ) = 3 := by exact_mod_cast hk
  have ra' : ((rr col a : ℕ) : ℝ) = 1 := by exact_mod_cast ra
  obtain ⟨o1, o2⟩ := hL.own
  have xa := I.xa
  have hv := I.lv
  have e1 := I.e1
  have e0 := I.e0
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
    · exact h
    · have := hR.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D a
  obtain ⟨p1, p2⟩ := hL.pat.1 g ⟨g2, g1⟩
  have rg := rr_one col g
  have gV := (I.fo g g2).1.2
  rcases g5 with ⟨h, -⟩ | ⟨-, h⟩
  swap
  · rw [row_eq] at h; linarith
  have rg1 : rr col g = 1 := by
    have : ((rr col g : ℕ) : ℝ) < 2 := by linarith
    have : rr col g < 2 := by exact_mod_cast this
    have : 1 ≤ rr col g := by exact_mod_cast rg
    omega
  have rg1' : ((rr col g : ℕ) : ℝ) = 1 := by exact_mod_cast rg1
  -- every follower of a higher rank has a paid call
  have paid : ∀ f, f ≠ l → 2 ≤ rr col f → f ∈ P := fun f f1 f2 => by
    have hfa : f ≠ a := fun h => by rw [h] at f2; omega
    obtain ⟨s1, s2⟩ := hL.pat.1 f ⟨f1, hfa⟩
    have f2' : (2 : ℝ) ≤ rr col f := by exact_mod_cast f2
    by_contra hP
    rcases I.gd f f1 hfa (by rw [ql]; exact f1) hP with ⟨h', -⟩ | ⟨-, h'⟩
    · linarith
    · rw [row_eq] at h'; linarith
  have rlc : rr col l = (palette col).card := rl.trans c3.symm
  obtain ⟨g₃, b1, b2⟩ := mate C rlc
  obtain ⟨h₁, h₂, d1, ⟨d2, d3⟩, d4, d5⟩ := two_of C rlc (k := 2) (by norm_num) (by rw [c3]; norm_num)
  have hs : ({g₃, h₁, h₂} : Finset (Fin n)) ⊆ P := fun f hf => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact paid _ b1 (by omega)
    · exact paid _ d2 d3.ge
    · exact paid _ d4 d5.ge
  have hc := Finset.card_le_card hs
  rw [Finset.card_eq_three.2 ⟨g₃, h₁, h₂, fun h => by rw [h] at b2; omega, fun h => by rw [h] at b2; omega, d1, rfl⟩] at hc
  have := few I D
  omega

theorem kx_foll (h7 : n = 7) (c3 : (palette col).card = 3) (rl : rr col l = 3) (K : Kx col x y l v η a) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) : Kx col x y' l v η a := by
  have hl := hy l hi.symm
  refine ⟨by rw [hl]; exact K.1, fun ra => ?_⟩
  rw [hl]
  by_cases hia : i = a
  swap
  · rw [hy a (Ne.symm hia)]; exact K.2 ra
  subst hia
  rcases K.2 ra with ⟨h1, h2⟩ | h
  swap
  · exact .inr h
  by_cases hz : y' i = x i
  · rw [hz]; exact .inl ⟨h1, h1⟩
  have hya := I.yaa
  rw [hyi] at hya
  by_cases h0 : (x l).1 = 0
  · have hL : Look col x i (y' i) := by
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    obtain ⟨M, k, hL⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    exact .inl ⟨h1, kx_last I C D h7 c3 rl ra h0 h1 hL⟩
  refine .inr ⟨hya, h0, ?_⟩
  obtain ⟨Ξ, k, k1, k2, hs, -, -, z1, z2, -, hr, -, -⟩ := I.call C D hW h0 hi hρ hT hz
  obtain ⟨c1, c2, -, c4, -⟩ := C.facts hi k1 k2 hs
  rcases I.ld with ⟨-, ⟨-, h1, -⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, b3⟩ | ⟨h, -⟩⟩ | ⟨-, _, _, -, -, -, -, h1, -⟩
  · exact h1
  · exfalso
    have r0 := (C.ray hp t0 t1 b1).1
    have hΞ : Ξ = V := by
      by_contra h
      have := SevenOddSink.inside c1 c2 (lt_of_le_of_ne hr.2 h)
      rw [r0] at this; nlinarith
    rw [hΞ] at c1 hs z1
    rw [c1] at r0
    have ht : t = 1 := by nlinarith
    have hx : x l = signalFor col x 0 V p := by rw [b1, ht, onWay_one]
    obtain ⟨-, rfl⟩ := C.dec hi hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs hx
    obtain ⟨rfl, -⟩ := C.dec hi hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs hx
    change V - ((rr col i : ℕ) : ℝ) - 1 / 2 ≤ _ at z1
    linarith [hr.1, hr.2, I.lv.1, I.e0]
  · exact absurd h c4
  · exact h1

theorem kx_lead (K : Kx col x y l v η a) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hF : ¬ Fin4 col x l a V)
    (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) : Kx col x y' l v η a := by
  have ra := rr_one col a
  refine ⟨fun h0 hz1 => ?_, fun r1 => ?_⟩
  swap
  · rcases K.2 r1 with h | ⟨h1, h2, -⟩
    · left; rw [hy a I.bd.al]; exact h
    · rcases I.exit C D hW h1 hF hρ hT with ⟨-, h⟩ | ⟨h, -⟩
      · exact .inr ⟨h1, h2, h⟩
      · exact absurd h h2
  have hh := (I.hh (by rw [h0, abs_zero]; norm_num)).1
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | H | ⟨hS, hSd⟩
  · exact absurd h0 h
  · refine H.le.eq_or_lt.resolve_right fun h => ?_
    linarith [H.dn (by rw [h0, abs_zero]; norm_num) h a I.bd.al, I.xa]
  rcases hSd with h | ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
  · rw [h]
  · exact absurd (I.pat_fin C D h0 hP) hF
  have hG' : ∀ j, j ≠ l → Gd col x (x l).2 j := by
    rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, d, hV⟩ | h
    · exact absurd (I.pat_fin C D h0 hV.pat) hF
    · exact h
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  have hΞ : Ξ = (x l).2 := SevenOddHeld.gd_two (hG' p hp) (hG' p' hp') (hG p hp) (hG p' hp') hne
  rcases h with ⟨-, -, f, hf, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · have c4 := (C.facts (p := signalFor col x 0 Ξ f) (Ξ := Ξ) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).2.2.2.1
    have e1 : (y' l).1 = β * (signalFor col x 0 Ξ f).1 := by rw [h]; unfold onWay; simp only; ring
    rw [hz1] at e1
    have hb := (mul_eq_zero.1 e1.symm).resolve_right c4
    rw [h, hb, onWay_zero]; exact hΞ
  · exact absurd h0 h
  · rw [h, hΞ]; unfold partWay; simp only; ring

/-- **The final phase begins, a leader of the last rank, seven robots, with any paid calls**: the state is `Fp`.  Hypotheses: only one follower has the last rank (`hone`), and the follower `p` of the
first rank is higher than `V - 5/2`. -/
theorem fp_of (h7 : n = 7) (c3 : (palette col).card = 3) (rl : rr col l = 3) (hone : ∀ i j, i ≠ l → j ≠ l → rr col i = 3 → rr col j = 3 → i = j)
    (hF : Fin4 col x l a V) (K : Kx col x y l v η a) (hp : (p ≠ l ∧ rr col p = 1) ∧ V - 5 / 2 < (x p).2 ∧ V - 5 / 2 < (y p).2) :
    Fp col x y l V ((insert a P).filter fun j => rr col j < (palette col).card) p := by
  have kk : ((palette col).card : ℝ) = 3 := by rw [c3]; norm_num
  have hp : (p ≠ l ∧ rr col p + 1 < (palette col).card) ∧ V - (palette col).card + 1 / 2 < (x p).2 ∧ V - (palette col).card + 1 / 2 < (y p).2 := by
    rw [kk, c3]; exact ⟨⟨hp.1.1, by rw [hp.1.2]; norm_num⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h0 := hF.1
  obtain ⟨h1, h3⟩ := I.hh (by rw [h0, abs_zero]; norm_num)
  obtain ⟨m1, m2⟩ := I.fin_lead C h0
  have hv := I.lv
  have e1 := I.e1
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
    · exact h
    · have := hR.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  obtain ⟨g, g1, g2⟩ := mate C (rl.trans c3.symm)
  have g2 := g2.trans c3
  have g2' : ((rr col g : ℕ) : ℝ) = 3 := by exact_mod_cast g2
  have fo := fun j hj => I.fo j hj
  rw [kk] at fo
  have gx : (x g).2 = V - rr col g - 1 / 2 := by linarith [(fo g g1).1.1, hF.2.1 g g1]
  have gy : y g = x g := Prod.ext (C.yx g1) (by linarith [(fo g g1).2.1, I.fin_y hF g1])
  have cm : Cm col x y l V := by
    refine ⟨c3.ge, rl.trans c3.symm, fun j hj => ⟨by linarith [(fo j hj).1.1], hF.2.1 j hj⟩, fun j hj => ⟨by linarith [(fo j hj).2.1], I.fin_y hF hj⟩, ⟨by linarith, I.xl.1⟩, ⟨by linarith, I.xl.2⟩,
      fun _ => m2.imp_right fun h => .inl ⟨h, by linarith⟩, .inl (.inr ⟨h0, .inr m1⟩)⟩
  refine ⟨cm, fun j hj => ?_, fun i => ?_, hp, fun j j1 j2 j3 => ?_, fun _ => .inr (.inr (.inl h3)), fun _ => .inl m1, fun _ j j1 j2 => ?_, fun _ => ?_⟩
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hj
    refine ⟨(Finset.mem_insert.1 h).elim (fun h => by rw [h]; exact I.bd.al) (I.pl j), h'⟩
  · obtain ⟨f, hf⟩ : ∃ f, f ∉ insert i (insert l (insert g (insert a P))) := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (fun g _ => h g : (Finset.univ : Finset (Fin n)) ⊆ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_insert_le i (insert l (insert g (insert a P)))
      have h3 := Finset.card_insert_le l (insert g (insert a P))
      have h4 := Finset.card_insert_le g (insert a P)
      have h5 := Finset.card_insert_le a P
      have := few I D
      omega
    simp only [Finset.mem_insert, not_or] at hf
    obtain ⟨f1, f2, f3, f4, f5⟩ := hf
    refine ⟨f, f2, fun h => ?_, f1, lt_of_le_of_ne (cm.le3 f) fun h => f3 (hone f g f2 g1 (h.trans c3) g2)⟩
    exact (Finset.mem_insert.1 (Finset.mem_filter.1 h).1).elim f4 f5
  · have h : ¬ j ∈ insert a P := fun h => j2 (Finset.mem_filter.2 ⟨h, j3⟩)
    rw [Finset.mem_insert, not_or] at h
    rcases I.gd j j1 h.1 (by rw [ql]; exact j1) h.2 with ⟨h, -⟩ | ⟨h4, h5⟩
    · linarith [hF.2.1 j j1, rr_one col j]
    · exact ⟨h4, by rw [h5, row_eq]⟩
  · rw [hone j g j1 g1 (j2.trans c3) g2, gy]
  · have same : (y l).2 = (x l).2 → Wi col x y l V ((insert a P).filter fun j => rr col j < (palette col).card) := fun h => .inr (.inr (.inl ⟨h, g, ⟨g1, g2.trans c3.symm⟩, gy, gx⟩))
    rcases I.ld with ⟨-, ⟨h, -⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, -⟩ | ⟨-, -, h⟩⟩ | ⟨h, -⟩
    · exact absurd h0 h
    · exact .inl ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2⟩
    · exact same (h.elim (K.1 h0) id)
    · exact absurd ql h.1

end enter

end states

/-! ## Runs -/

section runs

open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow near_of_close rests_of_units)
open SevenOddShort (count)
open SevenOddSink (Sk SkAt Fin4 Dear step no_end sk_of dear_seven two_of_three)
open SevenOddSeveral (going_of)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v η V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a p q g₁ g₂ : Fin w.1.n} {s T t : ℕ} {B P : Finset (Fin w.1.n)}

/-- The state at time `t` is `Fp`. -/
abbrev FpAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (B : Finset (Fin w.1.n)) (p : Fin w.1.n) (t : ℕ) : Prop :=
  Fp w.1.col (plc r α c t) (tgt r α c t) l v B p

/-- The state at time `t` is `Fw`. -/
abbrev FwAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (B : Finset (Fin w.1.n)) (p : Fin w.1.n) (t : ℕ) : Prop :=
  Fw w.1.col (plc r α c t) (tgt r α c t) l v B p

/-- The state at time `t` is `Fv`. -/
abbrev FvAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (B : Finset (Fin w.1.n)) (p : Fin w.1.n) (t : ℕ) : Prop :=
  Fv w.1.col (plc r α c t) (tgt r α c t) l v B p

/-- **At time `t` a follower gets a call under `v - κ + 1/2`**, in the state `Fv`. -/
def McAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (B : Finset (Fin w.1.n)) (p : Fin w.1.n) (t : ℕ) : Prop :=
  FvAt r α c v l B p t ∧ plc r α c (t + 1) = plc r α c t ∧ ∃ i, (tgt r α c t i = plc r α c t i ∧ ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∧
    Mc w.1.col (plc r α c t) (tgt r α c t) l v p i (tgt r α c (t + 1) i)

/-- The state at time `t` is `Te`. -/
abbrev TeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l q g₁ g₂ : Fin w.1.n) (t : ℕ) : Prop := Te w.1.col (plc r α c t) (tgt r α c t) l v q g₁ g₂

/-- The number of a target height `z` of the follower `i` while the leader is not on the lowest row (`up = false`), or on it. -/
def nb (col : Fin w.1.n → Fin w.1.m) (ρ v : ℝ) (B : Finset (Fin w.1.n)) (l : Fin w.1.n) (up : Bool) (i : Fin w.1.n) (z : ℝ) : ℕ :=
  if up then F2 col ρ v (if i ∈ B then i else l) i z else F1 col ρ v (if i ∈ B then i else l) i z

/-- **One event after a wrong call.** -/
theorem te_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : TeAt r α c v l q g₁ g₂ t) : TeAt r α c v l q g₁ g₂ (t + 1) ∧ ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
      (i = q ∧ dg (δ / α) v (palette w.1.col).card (tgt r α c (t + 1) i).2 < dg (δ / α) v (palette w.1.col).card (tgt r α c t i).2) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold TeAt
    rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', fun _ _ => .inl rfl⟩
  · unfold TeAt
    rw [h3]
    by_cases hi : i = l
    · subst hi
      exact ⟨I.lead C hW h1 h4 hT, fun j hj => .inl (h4 j hj)⟩
    · obtain ⟨h, h'⟩ := I.foll C hW hi h1 h4 hρ hT
      refine ⟨h, fun j hj => ?_⟩
      by_cases hji : j = i
      · rw [hji]; exact h'
      · exact .inl (h4 j hji)

/-- **One event before a wrong call.** -/
theorem fv_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : FvAt r α c v l B p t) : (∃ q g₁ g₂, TeAt r α c v l q g₁ g₂ (t + 1)) ∨ McAt r α c v l B p t ∨ (FvAt r α c v l B p (t + 1) ∧
      (∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        (Bp w.1.col (plc r α c t) l v ∧ nb w.1.col (δ / α) v B l true i (tgt r α c (t + 1) i).2 < nb w.1.col (δ / α) v B l true i (tgt r α c t i).2) ∨
        (¬ Bp w.1.col (plc r α c t) l v ∧ nb w.1.col (δ / α) v B l false i (tgt r α c (t + 1) i).2 < nb w.1.col (δ / α) v B l false i (tgt r α c t i).2)) ∧
      (Bp w.1.col (plc r α c t) l v → Bp w.1.col (plc r α c (t + 1)) l v ∨ Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (Low w.1.col (plc r α c t) (tgt r α c t) l v → Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · right; right
    unfold FvAt
    rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', fun _ _ => .inl rfl, I.bp_move h3, I.low_move C h3⟩
  · by_cases hM : McAt r α c v l B p t
    · exact .inr (.inl hM)
    have h3' := h3
    unfold FvAt TeAt
    rw [h3]
    by_cases hi : i = l
    · subst hi
      exact .inr (.inr ⟨(I.lead C hW h1 h4 hρ hT).1, fun j hj => .inl (h4 j hj), .inl, I.lead_low C hW h1 h4 hρ hT⟩)
    have hl := h4 l (Ne.symm hi)
    rcases I.foll C hW hi h1 h4 hρ hT with ⟨g₁, g₂, h⟩ | h | ⟨h, h'⟩
    · exact .inl ⟨i, g₁, g₂, h⟩
    · exact absurd ⟨I, h3', i, ⟨h1, h4⟩, h⟩ hM
    refine .inr (.inr ⟨h, fun j hj => ?_, .inl, fun h => ⟨h.1, by rw [hl]; exact h.2.1, h.2.2⟩⟩)
    by_cases hji : j = i
    · rw [hji]; simpa only [nb, ite_true, Bool.false_eq_true, ite_false] using h'
    · exact .inl (h4 j hji)

/-- A state of a start that is not over soon is not at rest and no complete break. -/
theorem goes_of (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hα : 0 < α) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hno : ¬ Soon r α c (ρ * α) s T) (h1 : s ≤ t)
    (h3 : t ≤ T) (S : Cm w.1.col (plc r α c t) (tgt r α c t) l v) : tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have hN : NearRow r α (ρ * α) t := near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have := S.k3
    have key : ∀ {z : ℝ}, v - 3 * (palette w.1.col).card - 11 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 := fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      have a1 := S.fx i hi
      have a3 := S.fy i hi
      exact ⟨key (by linarith [a1.1]) (by linarith [a1.2]), key (by linarith [a3.1]) (by linarith [a3.2])⟩
  exact ⟨fun h => hno ⟨t, h1, h3, .inr (rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h3, .inl (.inr (.inl (S.settled C h))), hN⟩⟩

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → Cm w.1.col (plc r α c t) (tgt r α c t) l v → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

/-- **After a wrong call such a run has fewer than `2 (n cap + 1)` epochs.** -/
theorem te_short (I : TeAt r α c v l q g₁ g₂ s) (hE : r.EpochsBetween (2 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → TeAt r α c v l q g₁ g₂ t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih => exact fun h3 => (te_step G h1 (H t h1 (by omega) (ih (by omega)).cm).2 (ih (by omega))).1
  refine count G (fun p p1 p2 => (H p p1 p2 (at_ p1 p2).cm).1) (fun i => if i = q then dg (δ / α) v (palette w.1.col).card else fun _ => 0)
    (fun p p1 p2 i hi => ?_) (w.1.n * cap (δ / α)) s le_rfl ?_ hE
  · rcases (te_step G p1 (H p p1 p2.le (at_ p1 p2.le).cm).2 (at_ p1 p2.le)).2 i hi with h | ⟨h, h'⟩
    · exact .inl h
    · right; simpa only [ite_eq_left h] using h'
  · rw [Finset.sum_eq_single q]
    · rw [ite_eq_right I.ql, ite_eq_left rfl]
      have h1 := (I.cm.fy q I.ql).2
      have h3 := rr_one w.1.col q
      exact dg_le hρ (two_colours_le w) ((by norm_num : 1 ≤ 3).trans I.cm.c3) (by linarith)
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The bound for all numbers together: `n (n + 1) cap`. -/
def top (n : ℕ) (ρ : ℝ) : ℕ := n * ((n + 1) * cap ρ)

/-- **From the state `Fv` such a run has fewer than `8 (n (n + 1) cap + 1)` epochs**, or a follower gets a call under `v - κ + 1/2`. -/
theorem fv_short (I : FvAt r α c v l B p s) (hE : r.EpochsBetween (8 * (top w.1.n (δ / α) + 1)) s T) : ∃ t, s ≤ t ∧ t < T ∧ McAt r α c v l B p t := by
  by_contra hmc
  have nm : ∀ {t}, s ≤ t → t < T → ¬ McAt r α c v l B p t := fun h1 h2 h => hmc ⟨_, h1, h2, h⟩
  set N := top w.1.n (δ / α) with hN
  have hle : w.1.n * cap (δ / α) ≤ N := by
    rw [hN]; unfold top
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨q₁, e1, hE⟩ := epochs_add (2 * (N + 1)) (b := 6 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₂, e2, hE⟩ := epochs_add (2 * (N + 1)) (b := 4 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₃, e3, e4⟩ := epochs_add (2 * (N + 1)) (b := 2 * (N + 1)) (epochs_fewer hE (by omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have cut : ∀ {s₁ T₁ : ℕ}, s ≤ s₁ → T₁ ≤ T → Going r α c v e l (fun j => j ≠ l) s₁ T₁ := fun {s₁ T₁} h1 h3 =>
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (h1.trans ht), (G.fix h1).hl, G.crew, fun t t1 t2 B => G.goes t (h1.trans t1) (t2.trans h3) B⟩
  by_cases hd : ∃ t, s ≤ t ∧ t ≤ q₃ ∧ ∃ q g₁ g₂, TeAt r α c v l q g₁ g₂ t
  · obtain ⟨t, t1, t2, q, g₁, g₂, W⟩ := hd
    exact te_short (cut (T₁ := T) t1 le_rfl) (fun p p1 p2 => H p (by omega) p2) W (epochs_earlier t2 (epochs_fewer e4 (by omega)))
  push Not at hd
  have at_ : ∀ {t}, s ≤ t → t ≤ q₃ → FvAt r α c v l B p t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih =>
      intro h3
      have J := ih (by omega)
      exact (((fv_step G h1 (H t h1 (by omega) J.cm).2 J).resolve_left fun ⟨q, g₁, g₂, W⟩ => hd (t + 1) (by omega) h3 q g₁ g₂ W).resolve_left (nm h1 (by omega))).1
  have rest : ∀ t, s ≤ t → t ≤ q₃ → tgt r α c t ≠ plc r α c t := fun t t1 t2 => (H t t1 (by omega) (at_ t1 t2).cm).1
  have st := fun {t : ℕ} (t1 : s ≤ t) (t2 : t < q₃) =>
    (((fv_step G t1 (H t t1 (by omega) (at_ t1 t2.le).cm).2 (at_ t1 t2.le)).resolve_left fun ⟨q, g₁, g₂, W⟩ => hd (t + 1) (by omega) t2 q g₁ g₂ W).resolve_left (nm t1 (by omega))).2
  -- the numbers at the beginning of a stretch
  have cp : ∀ (up : Bool) t, s ≤ t → t ≤ q₃ → (∑ i, if i = l then 0 else nb w.1.col (δ / α) v B l up i (tgt r α c t i).2) ≤ N := fun up t t1 t2 => by
    calc _ ≤ ∑ _i : Fin w.1.n, (w.1.n + 1) * cap (δ / α) := Finset.sum_le_sum fun i _ => by
          by_cases hi : i = l
          · rw [ite_eq_left hi]; exact Nat.zero_le _
          rw [ite_eq_right hi]
          have J := at_ t1 t2
          have k3 : 3 ≤ (palette w.1.col).card := J.cm.c3
          obtain ⟨h1, h3⟩ := f_le (a := if i ∈ B then i else l) hρ (two_colours_le w) k3 ⟨by linarith [(J.cm.fy i hi).1], (J.cm.fy i hi).2⟩
          have h4 : (cap (δ / α) + if i = (if i ∈ B then i else l) then w.1.n * cap (δ / α) else 0) ≤ (w.1.n + 1) * cap (δ / α) := by
            split_ifs <;> nlinarith [Nat.zero_le (w.1.n * cap (δ / α))]
          unfold nb
          cases up
          · exact h1.trans h4
          · exact h3.trans h4
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hN]; rfl
  -- first stretch: the leader is not on the lowest row
  have hx : ∃ t, s ≤ t ∧ t ≤ q₁ ∧ Bp w.1.col (plc r α c t) l v := by
    by_contra hno
    push Not at hno
    refine count (cut (T₁ := q₁) le_rfl (by omega)) (fun p p1 p2 => rest p p1 (by omega)) (nb w.1.col (δ / α) v B l false) (fun p p1 p2 i hi => ?_) N s le_rfl
      (cp _ s le_rfl (by omega)) e1
    rcases (st p1 (by omega)).1 i hi with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact absurd h (hno p p1 p2.le)
    · exact .inr h
  obtain ⟨t, t1, t2, hB⟩ := hx
  -- second stretch: it is on this row
  have hy : ∃ p, t ≤ p ∧ p ≤ q₂ ∧ Low w.1.col (plc r α c p) (tgt r α c p) l v := by
    by_contra hno
    push Not at hno
    have on : ∀ p, t ≤ p → p ≤ q₂ → Bp w.1.col (plc r α c p) l v := fun p p1 => by
      induction p, p1 using Nat.le_induction with
      | base => exact fun _ => hB
      | succ p p1 ih => exact fun p2 => ((st (t := p) (by omega) (by omega)).2.1 (ih (by omega))).resolve_right (hno (p + 1) (by omega) p2)
    refine count (cut (T₁ := q₂) t1 (by omega)) (fun p p1 p2 => rest p (by omega) (by omega)) (nb w.1.col (δ / α) v B l true)
      (fun p p1 p2 i hi => ?_) N t le_rfl (cp _ t t1 (by omega)) (epochs_earlier t2 e2)
    rcases (st (t := p) (by omega) (by omega)).1 i hi with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (on p p1 p2.le) h
  -- third stretch: it has left this row
  obtain ⟨p', p1, p2, hL⟩ := hy
  have low : ∀ q, p' ≤ q → q ≤ q₃ → Low w.1.col (plc r α c q) (tgt r α c q) l v := fun q h1 => by
    induction q, h1 using Nat.le_induction with
    | base => exact fun _ => hL
    | succ q h1 ih => exact fun h3 => (st (t := q) (by omega) (by omega)).2.2 (ih (by omega))
  refine count (cut (s₁ := p') (T₁ := q₃) (by omega) l4) (fun q h1 h3 => rest q (by omega) h3) (nb w.1.col (δ / α) v B l false) (fun q h1 h3 i hi => ?_) N p' le_rfl
    (cp _ p' (by omega) (by omega)) (epochs_earlier p2 e3)
  rcases (st (t := q) (by omega) (by omega)).1 i hi with h | ⟨h, -⟩ | ⟨-, h⟩
  · exact .inl h
  · exact absurd h (low q h1 h3.le).2.2
  · exact .inr h

end after

/-- **The final phase from the more general state `Fv`** (task 7609): within `8 (n (n + 1) cap + 1)` epochs the start is over or all robots rest, near the level; or at some time a follower gets a call under `v - κ + 1/2`. -/
theorem fv_or (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : FvAt r α c v l B p s) (hE : r.EpochsBetween (8 * (top w.1.n (δ / α) + 1)) s T) :
    Soon r α c (ρ * α) s T ∨ ∃ t, s ≤ t ∧ t < T ∧ McAt r α c v l B p t :=
  or_iff_not_imp_left.2 fun hno => fv_short G (fun _ h1 h3 S => goes_of (G.fix h1) (G.stay s le_rfl).1 hρ hno h1 h3 S) I hE

/-- **The final phase with several followers off their rows ends**: from `Fw`, or from the state `Te` after a wrong call, the start is over or all robots rest within `8 (n (n + 1) cap + 1)` epochs, near
the level. -/
theorem fw_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : FwAt r α c v l B p s ∨ TeAt r α c v l q g₁ g₂ s)
    (hE : r.EpochsBetween (8 * (top w.1.n (δ / α) + 1)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  have H : ∀ t, s ≤ t → t ≤ T → Cm w.1.col (plc r α c t) (tgt r α c t) l v → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun t h1 h3 S => goes_of (G.fix h1) (G.stay s le_rfl).1 hρ hno h1 h3 S
  rcases I with I | I
  · obtain ⟨t, -, -, J, -, i, -, M⟩ := fv_short G H I.fv hE
    rcases I.hr with h | h
    · have := M.p2.1; have := h.1; omega
    · obtain ⟨g, g1, g2, g3⟩ := h i
      have g3 : ((rr w.1.col g : ℕ) : ℝ) = (palette w.1.col).card := by exact_mod_cast g3
      linarith [M.al g g1 g2, (J.cm.fx g g1).2]
  · refine te_short G H I (epochs_fewer hE ?_)
    have : w.1.n * cap (δ / α) ≤ top w.1.n (δ / α) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega

/-- **The final phase with several followers off their rows ends, from `Fp`**: from `Fp`, or from the state `Te` after a wrong call, the start is over or all robots rest within `8 (n (n + 1) cap + 1)` epochs, near
the level. -/
theorem fp_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : FpAt r α c v l B p s ∨ TeAt r α c v l q g₁ g₂ s)
    (hE : r.EpochsBetween (8 * (top w.1.n (δ / α) + 1)) s T) : Soon r α c (ρ * α) s T :=
  fw_soon G hρ (I.imp_left Fp.fw) hE

/-- `Kx` at time `t`. -/
abbrev KxAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (v η : ℝ) (a : Fin w.1.n) (t : ℕ) : Prop := Kx w.1.col (plc r α c t) (tgt r α c t) l v η a

/-- **One event** keeps `Kx` until the final phase can begin. -/
theorem kx_step (G : Going r α c v e l (fun j => j ≠ l) s T) (D : SevenOddSink.FewPaid w.1.n (palette w.1.col).card e l η P) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (rl : rr w.1.col l = 3)
    (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : SkAt r α c e l v η V a P q t) (hF : ¬ Fin4 w.1.col (plc r α c t) l a V)
    (K : KxAt r α c l v η a t) : KxAt r α c l v η a (t + 1) := by
  have C := G.fix ht
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold KxAt
    rw [h1]; exact kx_move I K h3
  · unfold KxAt
    rw [h3]
    by_cases hi : i = l
    · subst hi; exact kx_lead I C D K hW hF h4 hρ hT
    · exact kx_foll I C D h7 c3 rl K hW hi h1 h4 hρ hT

/-- The number of epochs: `4 + 2 (n cap + 1) + 8 (n (n + 1) cap + 1)`, `cap ρ = ⌊5 / (4 ρ)⌋ + 4`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 4 + 2 * (n * cap ρ + 1) + 8 * (top n ρ + 1)

/-- **From the state `Sk`, seven robots, a leader of the last rank**, any paid calls. -/
theorem sk_rank (hno : ¬ Soon r α c (v * α) s T) (G : Going r α c v e l (fun j => j ≠ l) s T) (D : Dear w.1.n (palette w.1.col).card e l η 4) (h7 : w.1.n = 7)
    (c3 : (palette w.1.col).card = 3) (rl : rr w.1.col l = 3) (hone : ∀ i j, i ≠ l → j ≠ l → rr w.1.col i = 3 → rr w.1.col j = 3 → i = j)
    (h1 : rr w.1.col a = 1 ∨ 3 ≤ (Finset.univ.filter fun j => (j ≠ l ∧ j ≠ a) ∧ rr w.1.col j = 1).card)
    (I : SkAt r α c e l v η V a P q s) (K : KxAt r α c l v η a s) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : False := by
  have hα := (G.stay s le_rfl).1
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have hη := I.e1
  have he0 := I.e0
  have H : ∀ {t V P q}, s ≤ t → t ≤ T → SkAt r α c e l v η V a P q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h3 J => SevenOddSeveral.goes_of (G.fix h1) hα ⟨by linarith, by linarith⟩ hno h1 h3 J.bd
  by_cases hF : ∃ t, s ≤ t ∧ t ≤ u ∧ ∃ V P q, SkAt r α c e l v η V a P q t ∧ Fin4 w.1.col (plc r α c t) l a V
  swap
  · have G' : Going r α c v e l (fun j => j ≠ l) s u := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact no_end G' (D.few _) I (fun h1 h3 J => H h1 (by omega) J) (fun {t V P q} h1 h3 _ J h => hF ⟨t, h1, h3, V, P, q, J, h⟩) e1
  -- the first such time
  obtain ⟨t1, t2, V', P', q', J, hFt⟩ := Nat.find_spec hF
  have hmin := fun {p : ℕ} (h : p < Nat.find hF) => Nat.find_min hF h
  generalize Nat.find hF = t at t1 t2 J hFt hmin
  have kx : ∀ p, s ≤ p → p ≤ t → (∃ V P q, SkAt r α c e l v η V a P q p) ∧ KxAt r α c l v η a p := fun p p1 => by
    induction p, p1 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨V, P, q, I⟩, K⟩
    | succ p p1 ih =>
      intro p2
      obtain ⟨⟨V₁, P₁, q₁, J₁⟩, K₁⟩ := ih (by omega)
      have hW := (H p1 (by omega) J₁).2
      have hF₁ : ¬ Fin4 w.1.col (plc r α c p) l a V₁ := fun h => hmin (p := p) (by omega) ⟨p1, by omega, V₁, P₁, q₁, J₁, h⟩
      obtain ⟨⟨V₂, P₂, q₂, J₂, -⟩, -⟩ := step G (D.few _) p1 hW J₁ hF₁
      exact ⟨⟨V₂, P₂, q₂, J₂⟩, kx_step G (D.few _) h7 c3 rl p1 hW J₁ hF₁ K₁⟩
  have K' := (kx t t1 le_rfl).2
  have C := G.fix t1
  have hv := J.lv
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have G' : Going r α c V' e l (fun j => j ≠ l) t T := by
    refine ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), C.hl, G.crew, fun p p1 p2 B => ?_⟩
    have hN : NearRow r α (v * α) p := near_of_close (c := c) hα fun i => by
      change |(plc r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      by_cases hi : i = l
      · rw [hi]
        exact ⟨abs_le.2 ⟨by linarith [B.xl.1], by linarith [B.xl.2]⟩, abs_le.2 ⟨by linarith [B.yl.1], by linarith [B.yl.2]⟩⟩
      · obtain ⟨b1, b2, b3⟩ := B.fo i hi
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨fun h => hno ⟨p, by omega, p2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
      fun h => hno ⟨p, by omega, p2, .inl (.inr (.inl (B.settled (G.fix (by omega)) h))), hN⟩⟩
  -- a follower of the first rank that is never at `V' - 5/2`
  obtain ⟨p, hp⟩ : ∃ p, (p ≠ l ∧ rr w.1.col p = 1) ∧ V' - 5 / 2 < (plc r α c t p).2 ∧ V' - 5 / 2 < (tgt r α c t p).2 := by
    rcases h1 with h | h
    · refine ⟨a, ⟨J.bd.al, h⟩, ?_⟩
      rcases K'.2 h with ⟨h2, h3⟩ | ⟨-, h2, -⟩
      · exact ⟨by linarith, by linarith⟩
      · exact absurd hFt.1 h2
    · have hc := few J (D.few _)
      obtain ⟨p, hp, hP⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le (by omega : P'.card < 3) h)
      obtain ⟨-, ⟨p1, p2⟩, p3⟩ := Finset.mem_filter.1 hp
      have p3' : ((rr w.1.col p : ℕ) : ℝ) = 1 := by exact_mod_cast p3
      have ql : q' = l := by
        rcases J.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
        · exact h
        · have := hR.1; rw [hFt.1, mul_zero] at this; exact absurd this (lt_irrefl _)
      refine ⟨p, ⟨p1, p3⟩, ?_⟩
      rcases J.gd p p1 p2 (by rw [ql]; exact p1) hP with ⟨h, -⟩ | ⟨h4, h5⟩
      · linarith [hFt.2.1 p p1]
      · rw [row_eq] at h5
        rw [h4]; constructor <;> linarith
  obtain ⟨p', p1, p2, h⟩ := fp_soon (q := l) (g₁ := l) (g₂ := l) G' ⟨hv.2, by linarith⟩ (.inl (fp_of J C (D.few _) h7 c3 rl hone hFt K' hp)) (epochs_earlier t2 e2)
  exact hno ⟨p', by omega, p2, h⟩

/-- **Seven robots, three colours, a leader of the last rank, one far old target**, any number of others at rest, also none.  The places and targets are as in `SevenOddSink.sunk_seven`: the leader is at a
place of a service under `v`, it rests or goes outwards at its height; the target of `a` is more than `3/50` below its right row, and every other follower has its target at most `3/50` below `v`, or
rests on its right row, or is being served.  **Two more hypotheses**: only one follower has the colour of the leader (`hone`); and `a` has the first rank with its target above `v - 5/2`, or three other
followers have the first rank (`h1`).  Then within `time 7 (δ / α)` epochs the start is over or all robots rest, near the level. -/
theorem sunk_seven_rank (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card) (hL : rr w.1.col l = (palette w.1.col).card)
    (hone : ∀ i j, i ≠ l → j ≠ l → w.1.col i = w.1.col l → w.1.col j = w.1.col l → i = j)
    (h1 : (rr w.1.col a = 1 ∧ v - 5 / 2 < (tgt r α c s a).2) ∨ 3 ≤ (Finset.univ.filter fun j => (j ≠ l ∧ j ≠ a) ∧ rr w.1.col j = 1).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  have c3 : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  have rl := hL.trans c3
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr (by rw [h7]; decide) (by omega) (two_of_three k3) hFr hl hno
  have C := G.fix le_rfl
  obtain ⟨q, I⟩ := sk_of C (by norm_num) (by norm_num) hSr hyl hal hx hya hlo hot
  have hc : ∀ {j}, rr w.1.col j = 3 → w.1.col j = w.1.col l := fun h => SevenSpanMid.rr_col (h.trans rl.symm)
  refine sk_rank hno G (dear_seven h7 c3 C) h7 c3 rl (fun i j i1 j1 i2 j2 => hone i j i1 j1 (hc i2) (hc j2)) (h1.imp_left And.left) I ⟨fun _ _ => hyl.1, fun ra => .inl ?_⟩ hE
  rcases h1 with ⟨-, h⟩ | h
  · exact ⟨h.trans_le (hlo a hal).2, h⟩
  · -- `a` and three others of the first rank, and two robots of each other rank, are eight
    exfalso
    have rlc := hL
    obtain ⟨g₃, b1, b2⟩ := mate C rlc
    obtain ⟨h₁, h₂, d1, ⟨d2, d3⟩, d4, d5⟩ := two_of C rlc (k := 2) (by norm_num) (by rw [c3]; norm_num)
    have hd : Disjoint (Finset.univ.filter fun j => (j ≠ l ∧ j ≠ a) ∧ rr w.1.col j = 1) ({a, l, g₃, h₁, h₂} : Finset (Fin w.1.n)) :=
      Finset.disjoint_left.2 fun f hf hf' => by
        obtain ⟨-, ⟨f1, f2⟩, f3⟩ := Finset.mem_filter.1 hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf'
        rcases hf' with rfl | rfl | rfl | rfl | rfl
        · exact f2 rfl
        · exact f1 rfl
        · omega
        · omega
        · omega
    have h5 : ({a, l, g₃, h₁, h₂} : Finset (Fin w.1.n)).card = 5 := by
      have n1 : ∀ {i j : Fin w.1.n}, rr w.1.col i ≠ rr w.1.col j → i ≠ j := fun h h' => h (by rw [h'])
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using d1
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨n1 (by omega), n1 (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨b1.symm, d2.symm, d4.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hal, n1 (by omega), n1 (by omega), n1 (by omega)⟩
    have := Finset.card_le_univ ((Finset.univ.filter fun j => (j ≠ l ∧ j ≠ a) ∧ rr w.1.col j = 1) ∪ {a, l, g₃, h₁, h₂})
    rw [Finset.card_union_of_disjoint hd, h5, Fintype.card_fin] at this
    omega

end runs

end SevenOddRank
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
