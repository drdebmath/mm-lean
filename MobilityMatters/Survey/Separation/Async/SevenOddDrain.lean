module

public import MobilityMatters.Survey.Separation.Async.SevenOddBottom
public import MobilityMatters.Survey.Separation.Async.SevenOddSeveral

/-!
# Seventh revision, odd teams, three colours or more: a drained band without harm, and one reduction for `LooseMany`

`SevenOddSeveral.several` ends a run with one old target far below its row, up to an exception: `Drain`, the band near the level is used up before the follower `a` with this target looks.  This file
removes the exception **if at least three other followers rest**, and joins the reductions of `SevenOddSeveral` and `SevenOddBottom`.  **Item (1) of the task is not proved in full, and item (3) is open.**

**Results.**

* `rested`: the leader is at a place of a service under `v`; `a` is not above its right row, with a target more than `1/4` below it; at least three other followers rest on `v` or on their right rows;
  the rest have targets less than `3/4` below `v`, or one of them is being served.  Within `time n (δ / α) = 1 + 2 (N + 1) + 3 + 8 (2 N + 1)` epochs, `N = n (⌊5 α / (4 δ)⌋ + 4)`, the start is over or
  all robots rest near `v`.  Any rank of the leader.  There is no exception: the band can be used up, and the run still ends.
* `st_soon`: the same from the states `Ar`, `Lo`, `En` of this file, at any time of the run.
* `many_iff_drain`: `SevenOddFresh.LooseMany` holds if and only if `LooseDrain` holds.  This is `LooseMany` only for runs that stay in `LeftSeveral` **and** in `LeftSome` **and** in no state of this file.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`),
not the program of the paper.  The states, the argument and the numbers of epochs are ours and are not in the paper.

## Why

*One resting follower fixes the level* (`Co.lev`).  A leader that gives a signal is at most `1/3` below the level that is read, and near the middle column it is not more than `1/3` below `v`.  So a follower
that rests on `v` or on its row for `v` leaves only the level `v`.  With three of them there is always one that is neither the robot that looks nor the one follower `q` off its place.

*One follower at a time* (`Ar.foll`, `Lo.foll`, `Lo.lead`).  A call is given from the circle of the signals.  After it, right or wrong, the leader is at least `1/3` from `(0, v)`; on the circle it can call only
the same follower.  The level stays `v`, so the leader has a good view again only on the signal point of a right call, and leaves it for home only when the called follower is on its right row, at rest.

*The end.*  If all others come to their right rows, the state is `En`, which is `SevenOddMany.Dp` or `SevenOddBottom.Bt`, and `fs_soon` or `bt_soon` ends the run.  Otherwise `a` lands below its right row within one
epoch.  Then no other follower is called (`Co.not_call`), `a` is only sent lower, and `SevenOddShort.count` bounds the epochs (`st_short`).

## Status

`Fix`: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  `Run`: `0 < δ`, admitted run, odd `n ≥ 5`, three colours or more, a frame at `s`, `l` leads.  `Going`: as in `SevenOddHeld`.
A *Look* is one with no complete break, with `0 < ρ` for followers.

| statement | status | hypotheses |
|---|---|---|
| `other` | PROVED | `Fix`, three colours or more |
| `Co.lev`, `Co.not_call`, `Co.call`, `Co.flat`, `Co.serve` | PROVED | `Co`; `Fix` for the last three; the leader beside the middle column for `call` and `serve` |
| `Ar.no_pat`, `Ar.turn`, `Ar.move`, `Ar.foll`, `Ar.lead` | PROVED | `Ar`, `Fix`; a move or a *Look* |
| `Lo.move`, `Lo.foll`, `Lo.lead` | PROVED | `Lo`, `Fix`; a move or a *Look* |
| `En.dp`, `En.bt` | PROVED | `En`; the leader does not have, or has, the last rank |
| `st_of`: the state is `Ar`, `Lo` or `En` | PROVED | `Fix`, three colours or more, and at this time the places, the targets and the three resting followers as in `rested` below |
| `st_step`, `st_short` | PROVED | `Going`, `Ar` or `Lo`; no complete break for `st_step`; `1 + 2 (N + 1)` epochs for `st_short` |
| `st_soon` | PROVED | `Going`, `Ar`, `Lo` or `En` at `s`, `v ≤ ρ ≤ v + 1/4`, `time n (δ / α)` epochs |
| `rested` (item 1, part) | PROVED | `Run`; the places of a service under `v`; the leader rests or goes outwards at its height; `a ≠ l` not above its right row, its target **more than `1/4`** below; no target of a follower above its place or below the lowest row; every other follower has its target less than `3/4` below `v`, or rests on its right row, or is served and has its target not below its right row; **at least three others rest on `v` or on their right rows**; `time n (δ / α)` epochs |
| `soon_or_drain` | PROVED | `Run`, not `LeftDrain` at `s`, `SevenOddEqual.time n (δ / α)` epochs |
| `many_iff_drain` (item 2), `same_iff` | PROVED | none |
| `any_of_drain_at` | PROVED (CONDITIONAL: `LooseDrainAt` for the one team; hub task 7612) | `0 < δ`, odd `n ≥ 5`, three colours or more |
| `separates_of_drain` | PROVED (CONDITIONAL: `SevenOddFresh.LooseLeft`, `LooseDrain`) | |
| `LooseDrain` | STATED ONLY | |
| item (1) with fewer than three resting followers, or a target of `a` between `1/10` and `1/4` below its right row, or another target above its place, or another follower that `hot` of `rested` excludes: its target is `3/4` or more below `v`, it does not rest on its right row, and it is not being served with a target not below this row | OPEN | |
| that three followers rest after an `Entry` | NOT PROVED, and **mostly not so in the recorded search**, see below | |
| item (3), a bound for the states with no far target or no place of a service | OPEN, no attempt | |
| `SevenOddFresh.LooseMany`, `LooseLeft` | OPEN | |

## How much this covers (evidence, not a proof)

No new search.  The 67 states that #7521 recorded after an entry (`n = 7`, three colours, floating point) were counted by the number of followers other than `a` at rest: none in 23 states, one in 28, two in 14,
**three in 2**.  So the hypothesis on three resting followers fails in 65 of the 67.  In those the other followers still have the old target of rule W, about `0.05` below `v`.

With fewer resting followers the argument breaks: when all but the robot that looks are on their way, the whole team can sink in step, and the level sinks with it.  By hand, not in Lean: while `a` is on
its way, the level of every call of another follower is the height of `a` plus its rank plus `1/2`, so it never rises; and by `SevenOddTwo.lower` each call after which the leader serves again costs a part of the
way down.  Rule W leaves at most `1/10`.  The cost of a call is about `π cos θ / (3 n κ)` for the angle `θ` of the signal, so for many colours this does not bound the number of such calls well enough.  For seven robots
it may; this was not carried out.  `SevenOddTwo` is not used in this file.

Limits.  "All robots rest" is said of one moment.  Two colours and even teams are not treated.  Import closure: 131 library modules.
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

namespace SevenOddDrain

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn Pin rad lead_see out_step rad_ge rad_eq way_ray gd_two)
open SevenOddExact (Go Hm)
open SevenOddShort (goal cap)
open SevenOddMany (Fs Dp Sl dg dg_lt dg_le has_low)
open SevenOddBottom (Bt Wq)
open SevenOddFresh (tilt tilt_ne tilt_self)

/-! ## The states -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q p : Fin n} {z : ℝ × ℝ} {v ρ Ξ M : ℝ} {D : Fin n → Prop}

/-- **One far target `a`, and at most one follower `q` off its place** (`q = l`: none).  The target of `a` is more than `1/4` below its right row for the level `v`.  Every other follower but `q` has
its target less than `3/4` below `v`, or it rests on its right row.  The followers of `D`, at least three, rest on `v` or on their right rows, but for `q`. -/
structure Co (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a q : Fin n) (D : Fin n → Prop) : Prop where
  ba : SevenOddHeld.Base col x y l v
  k3 : 3 ≤ (palette col).card
  al : a ≠ l
  xa : (x a).2 ≤ v - rr col a - 1 / 2
  ya : (y a).2 < v - rr col a - 3 / 4
  ok : ∀ j, j ≠ l → j ≠ a → j ≠ q → v - 3 / 4 < (y j).2 ∨ Dn col x y v j
  dd : ∀ j, D j → (j ≠ l ∧ j ≠ a) ∧ (j ≠ q → Pin col x y v j)
  d3 : ∀ i i', ∃ j, D j ∧ j ≠ i ∧ j ≠ i'
  hh : |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2

/-- **The ways of the leader**: outwards; on the ray to a signal point, home only if the follower of this point is served; or on the middle column. -/
def Ro (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨
    (∃ p, p ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v p) t ∧ y l = onWay 0 v (signalFor col x 0 v p) t' ∧
      (t = 1 → t' = 1 ∨ p = a ∨ Dn col x y v p)) ∨
    ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

/-- **In service**: no follower but `a` is off its place, and some follower is still near the level. -/
structure Ar (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) (D : Fin n → Prop) : Prop where
  co : Co col x y l v a l D
  up : ∃ p, (p ≠ l ∧ p ≠ a) ∧ v - 3 / 4 < (y p).2
  ld : Ro col x y l v a

/-- **After a call of `q`**, right or wrong: the leader rests or goes outwards, at least `1/3` from `(0, v)`; at exactly `1/3` it is on the signal point of this call. -/
structure Lo (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a q : Fin n) (D : Fin n → Prop) : Prop where
  co : Co col x y l v a q D
  ql : q ≠ l
  qa : q ≠ a
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  dx : 1 / 9 ≤ rad v (x l)
  ca : rad v (x l) = 1 / 9 → ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x q).1 k ∧ (k = rr col q → v - rr col q - 1 / 2 ≤ (y q).2)

/-- **All followers but `a` rest on their right rows.** -/
structure En (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  ba : SevenOddHeld.Base col x y l v
  k3 : 3 ≤ (palette col).card
  al : a ≠ l
  xa : (x a).2 ≤ v - rr col a - 1 / 2
  ya : (y a).2 < v - rr col a - 3 / 4
  dn : ∀ j, j ≠ l → j ≠ a → Dn col x y v j
  hh : v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  hy : |(y l).1| < 2 / 5 ∨ (y l).2 = (x l).2
  ld : Go x y l ∨ Hm col x y l v

/-- Three colours or more: without any three robots there is still a robot that does not have a given rank. -/
theorem other (C : Fix col x y e l) (hκ : 3 ≤ (palette col).card) (r : ℕ) (b c d : Fin n) : ∃ f, f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ rr col f ≠ r := by
  by_contra hno
  push Not at hno
  have one : ∀ j, rr col j ≠ r → j = b ∨ j = c ∨ j = d := fun j hj => by
    by_contra h'
    push Not at h'
    exact hj (hno j h'.1 h'.2.1 h'.2.2)
  have two : ∀ k, 1 ≤ k → k ≤ (palette col).card → ∃ p q, p ≠ q ∧ rr col p = k ∧ rr col q = k := fun k k1 k2 => by
    obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) k1 k2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨q, q1, q2⟩ := C.tw p
    exact ⟨p, q, q1.symm, hk, by unfold rr; rw [q2]; exact hk⟩
  obtain ⟨k, k', hk, hk', hkk, k1, k2, k1', k2'⟩ : ∃ k k' : ℕ, k ≠ r ∧ k' ≠ r ∧ k ≠ k' ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧ 1 ≤ k' ∧ k' ≤ (palette col).card := by
    by_cases h1 : r = 1
    · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : r = 2
      · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨p, q, hpq, rp, rq⟩ := two k k1 k2
  obtain ⟨p', q', hpq', rp', rq'⟩ := two k' k1' k2'
  have d1 : p ≠ p' := fun h => hkk (by rw [← rp, ← rp', h])
  have d2 : p ≠ q' := fun h => hkk (by rw [← rp, ← rq', h])
  have d3 : q ≠ p' := fun h => hkk (by rw [← rq, ← rp', h])
  have d4 : q ≠ q' := fun h => hkk (by rw [← rq, ← rq', h])
  have o1 := one p (by rw [rp]; exact hk)
  have o2 := one q (by rw [rq]; exact hk)
  have o3 := one p' (by rw [rp']; exact hk')
  have o4 := one q' (by rw [rq']; exact hk')
  have hs : ({p, q, p', q'} : Finset (Fin n)) ⊆ {b, c, d} := fun f hf => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  have c1 : ({p, q, p', q'} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, d1, d2]), Finset.card_insert_of_notMem (by simp [d3, d4]), Finset.card_insert_of_notMem (by simp [hpq']),
      Finset.card_singleton]
  have := Finset.card_le_card hs
  have := (Finset.card_le_three : ({b, c, d} : Finset (Fin n)).card ≤ 3)
  omega

/-- **A call of the follower `i` under the level `v`**, from the signal point for some rank `k`: the new target is lower. -/
def Cl (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (i : Fin n) (ρ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x i).1 k ∧ (∀ j, j ≠ l → j ≠ i → Gd col x v j) ∧
    v - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = v - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2)

namespace Co

variable (I : Co col x y l v a q D) (C : Fix col x y e l)
include I

/-- **One resting follower fixes the level**: a level not below the leader and at most `1/3` above it, good for all followers but one, is `v`. -/
theorem lev (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) : Ξ = v := by
  obtain ⟨d, hd, d1, d2⟩ := I.d3 i q
  obtain ⟨⟨d3, -⟩, hp⟩ := I.dd d hd
  exact SevenOddHeld.lev (hp d2).2 (hG d d3 d1) h1 h2 I.ba.xl.2 fun _ => (I.hh hlt).1

/-- When `a` is below its right row, no other follower is called. -/
theorem not_call (hx : (x a).2 < v - rr col a - 1 / 2) (hia : i ≠ a) : ¬ Cl col x l v i ρ z := fun ⟨_, _, _, _, hG, _⟩ => by
  have h := hG a I.al hia.symm
  have := rr_one col a
  simp only [Gd, row_eq] at h
  rcases h with h | h <;> linarith

theorem up_x (hj : j ≠ l) (h : v - 3 / 4 < (y j).2) : v - 3 / 4 < (x j).2 := h.trans_le (I.ba.fo j hj).2.1

theorem lt25 (H : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  by_contra h
  rw [not_lt] at h
  have h' := I.ba.fa h
  have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h; linarith
  have p2 : (y l).1 ≠ 0 := fun h'' => by rw [h'', abs_zero] at h'; linarith
  have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.ba.sd (mul_ne_zero p1 p2).symm
  rw [e1, (mix_abs hs b0 b1).1] at hlt
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

theorem move (H : Mv x y x') : Co col x' y l v a q D := by
  refine ⟨I.ba.move H, I.k3, I.al, H.le I.xa (by linarith [I.ya]), I.ya, fun j h1 h2 h3 => (I.ok j h1 h2 h3).imp_right fun h => ?_,
    fun j hj => ⟨(I.dd j hj).1, fun h => ?_⟩, I.d3, fun hx => ?_⟩
  · have hx := H.fix h.1
    exact ⟨by rw [hx]; exact h.1, by rw [hx]; exact h.2⟩
  · have h := (I.dd j hj).2 h
    have hx := H.fix h.1
    exact ⟨by rw [hx]; exact h.1, by unfold Gd; rw [hx]; exact h.2⟩
  · obtain ⟨h1, h2⟩ := I.hh (I.lt25 H hx)
    exact ⟨H.ge h1 h2, h2⟩

/-- A follower `i` gets a target not above its place: `a`, or the follower `q'` that is then off its place. -/
theorem put {q' : Fin n} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (hqq : ∀ j, j ≠ l → j ≠ q' → j ≠ q) (hiq : i = a ∨ i = q')
    (h1 : v - (palette col).card - 1 / 2 ≤ (y' i).2) (h2 : (y' i).2 ≤ (x i).2) (h3 : i = a → (y' i).2 < v - rr col a - 3 / 4) : Co col x y' l v a q' D := by
  have ne : ∀ {j}, j ≠ a → j ≠ q' → j ≠ i := fun h h' h'' => hiq.elim (fun g => h (h''.trans g)) fun g => h' (h''.trans g)
  refine ⟨I.ba.follow hi hy h1 h2, I.k3, I.al, I.xa, ?_, fun j j1 j2 j3 => ?_, fun j hj => ⟨(I.dd j hj).1, fun h => ?_⟩, I.d3, by rw [hy l hi.symm]; exact I.hh⟩
  · by_cases h : a = i
    · rw [h] at h3 ⊢; exact h3 rfl
    · rw [hy a h]; exact I.ya
  · unfold Dn; rw [hy j (ne j2 j3)]; exact I.ok j j1 j2 (hqq j j1 j3)
  · have hd := (I.dd j hj).1
    unfold Pin; rw [hy j (ne hd.2 h)]; exact (I.dd j hj).2 (hqq j hd.1 h)

/-- The leader gets a new target. -/
theorem led (hy : ∀ j, j ≠ l → y' j = y j) (hb : SevenOddHeld.Base col x y' l v) (h : |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (y' l).2) : Co col x y' l v a q D := by
  refine ⟨hb, I.k3, I.al, I.xa, by rw [hy a I.al]; exact I.ya, fun j j1 j2 j3 => ?_, fun j hj => ⟨(I.dd j hj).1, fun h' => ?_⟩, I.d3, fun hx => ⟨(I.hh hx).1, h hx⟩⟩
  · unfold Dn; rw [hy j j1]; exact I.ok j j1 j2 j3
  · unfold Pin; rw [hy j (I.dd j hj).1.1]; exact (I.dd j hj).2 h'

theorem brk (hy : ∀ j, j ≠ l → y' j = y j) (K : Brk col x l (y' l)) : Co col x y' l v a q D := by
  refine I.led hy (I.ba.brk I.al hy K) fun hx => ?_
  have h := (I.hh hx).1
  have : ¬ (y' l).2 < (x l).2 := fun h' => by linarith [K.dn hx h' a I.al, I.xa, rr_one col a]
  linarith [not_lt.1 this]

include C

/-- **A new target from a leader beside the middle column** is a call under the level `v`. -/
theorem call (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) : z = x i ∨ Cl col x l v i ρ z := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  rcases goal C hi hW hT hz with ⟨h, -⟩ | ⟨-, Ξ, k, k1, k2, hs, hd⟩
  · exact absurd h h0
  obtain ⟨Ξ', k', p1, p2, p3, hG, -, -, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
  subst ek
  have eΞ : Ξ = Ξ' := by
    have := congrArg Prod.snd (hs.symm.trans p3)
    unfold sig at this; simp only at this; linarith
  subst eΞ
  obtain ⟨-, c2, c3, -, c5⟩ := C.facts hi k1 k2 hs
  obtain rfl := I.lev hG (by linarith) c2.le (by linarith)
  unfold row at z2 hd
  have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  refine ⟨k, k1, k2, hs, hG, by linarith, hlt, hd.imp (fun h => by linarith) fun h => ?_⟩
  have : ρ ≤ |z.2 - (x i).2| := (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rwa [abs_of_neg (by linarith), neg_sub] at this

/-- Not all followers are on one height. -/
theorem flat {V : ℝ} (h : ∀ j, j ≠ l → (x j).2 = V) : False := by
  obtain ⟨d, hd, -, d2⟩ := I.d3 q q
  obtain ⟨⟨d3, -⟩, hp⟩ := I.dd d hd
  have hp := (hp d2).2
  have h1 := h a I.al
  have h2 := I.xa
  have h3 := rr_one col a
  have h4 := h d d3
  obtain ⟨f, f1, f2, f3, f4⟩ := other C I.k3 (rr col d) l a q
  have h5 := h f f1
  simp only [Gd, row_eq] at hp
  rcases hp with hp | hp
  · linarith
  rcases I.ok f f1 f2 f3 with h6 | ⟨-, h6⟩
  · linarith [I.up_x f1 h6]
  · rw [row_eq] at h6
    have : ((rr col f : ℕ) : ℝ) = rr col d := by linarith
    exact f4 (by exact_mod_cast this)

/-- **The leader looks in a good view beside the middle column** and does not stay: it is on a ray under `v`, and leaves a signal point only if its follower is on its row. -/
theorem serve (h0 : (x l).1 ≠ 0) (hS : Snd col x l) (hSd : Sd col x l z) (hz : z ≠ x l) :
    ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧ z = onWay 0 v (signalFor col x 0 v q) t' ∧
      (t = 1 → (x q).2 = rowOf col v q) := by
  obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := hgd Ξ h0 hSr
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain rfl := I.lev (i := l) (fun j hj _ => hg j hj) r1 r2 (by linarith)
  have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → z = partWay (x l) (0, Ξ) β → ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ z = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := fun {β} b0 b1 h =>
    ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
  rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
  · obtain ⟨β, b0, b1, h⟩ := h h0
    obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
    rw [← e1] at h
    obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h
    exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
  rcases h with ⟨h1, -⟩ | ⟨-, f, hf, s, s0, h1, h3⟩ | ⟨h1, h3⟩
  · exact absurd h1 h0
  · have s1 : s ≤ 1 := by
      have c1 := (C.facts (p := signalFor col x 0 Ξ' f) (Ξ := Ξ') hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).1
      have c2 : rad Ξ' (x l) = s ^ 2 * rad Ξ' (signalFor col x 0 Ξ' f) := by
        rw [h1]; unfold rad onWay; simp only; ring
      rw [r0, c1] at c2
      nlinarith
    have e : z = onWay 0 Ξ' (signalFor col x 0 Ξ' f) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
    refine ⟨f, hf, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
    rw [e, h1, hs]; congr 1; ring
  · obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h3
    exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩

/-- The new target of the leader on a ray under `v`. -/
theorem on_ray {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hp : p ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (ht : x l = onWay 0 v (signalFor col x 0 v p) t) (ht' : y' l = onWay 0 v (signalFor col x 0 v p) t') :
    Co col x y' l v a q D ∧ (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y' l).2) ∧ |(y' l).1| ≤ 1 / 3 := by
  obtain ⟨-, r1, r2, r3⟩ := C.ray hp t0 t1 ht
  obtain ⟨-, r1', r2', r3'⟩ := C.ray hp t0' t1' ht'
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hside : 0 ≤ (x l).1 * (y' l).1 := by
    rw [ht, ht']; unfold onWay; simp only
    have : (0 + t * ((signalFor col x 0 v p).1 - 0)) * (0 + t' * ((signalFor col x 0 v p).1 - 0)) = t * t' * (signalFor col x 0 v p).1 ^ 2 := by ring
    rw [this]; positivity
  exact ⟨I.led hy (I.ba.near hy (by linarith) (by linarith) hside ⟨by linarith, r2'⟩) fun _ => r1', ⟨r1, r1'⟩, r3'⟩

end Co

namespace Ar

variable (I : Ar col x y l v a D) (C : Fix col x y e l)
include I

/-- **While some follower is near the level, there is no pattern of last signals of all other followers**, `a` left aside. -/
theorem no_pat (C : Fix col x y e l) {F : Fin n → Prop} (h : Pat col x F M) (hF : ∀ j, j ≠ l → j ≠ a → F j) : False := by
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := I.up
  have hp := (h.1 p (hF p p1 p2)).2
  have p4 := I.co.up_x p1 p3
  have rp := rr_one col p
  obtain ⟨d, hd, d1, -⟩ := I.co.d3 l l
  obtain ⟨⟨-, d2⟩, hq⟩ := I.co.dd d hd
  have hq := (hq d1).2
  have hd' := h.1 d (hF d d1 d2)
  simp only [Gd, row_eq] at hq
  rcases hq with hq | hq
  swap
  · linarith [hd'.1]
  obtain ⟨f, f1, f2, -, f4⟩ := other C I.co.k3 (rr col d) l a l
  have hf := h.1 f (hF f f1 f2)
  have f5 := (I.co.ba.fo f f1).2.2
  rcases I.co.ok f f1 f2 f1 with h6 | ⟨-, h6⟩
  · have h6 := I.co.up_x f1 h6
    rcases lt_or_gt_of_ne f4 with h | h
    · have : ((rr col f : ℕ) : ℝ) + 1 ≤ rr col d := by exact_mod_cast h
      linarith [hf.1, hd'.1, hd'.2]
    · have : ((rr col d : ℕ) : ℝ) + 1 ≤ rr col f := by exact_mod_cast h
      linarith [hf.2, hd'.1, hd'.2]
  · rw [row_eq] at h6; linarith [hf.1]

include C

/-- **The new target of a follower**: none, or a call. -/
theorem turn (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) : z = x i ∨ Cl col x l v i ρ z := by
  by_cases h0 : (x l).1 = 0
  swap
  · exact I.co.call C hW h0 hi hρ hT
  left
  by_contra hz
  rcases goal C hi hW hT hz with ⟨-, M, k, k1, -, hP, ⟨-, hx⟩, -⟩ | ⟨h, -⟩
  swap
  · exact h h0
  by_cases hia : i = a
  · exact I.no_pat C hP fun j j1 j2 => ⟨j1, by rw [hia]; exact j2⟩
  have h1 := (hP.1 a ⟨I.co.al, fun h => hia h.symm⟩).1
  have h2 := I.co.xa
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨p, ⟨p1, -⟩, p3⟩ := I.up
  have p4 := I.co.up_x p1 p3
  by_cases hpi : p = i
  · rw [hpi] at p4; linarith
  · linarith [(hP.1 p ⟨p1, hpi⟩).2, rr_one col p]

theorem move (C' : Fix col x' y e l) (H : Mv x y x') : Ar col x' y l v a D := by
  refine ⟨I.co.move H, I.up, ?_⟩
  have dn : ∀ {j}, Dn col x y v j → Dn col x' y v j := fun {j} ⟨h1, h3⟩ => by
    have hx := H.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  have hs : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun {q} hq => by unfold signalFor; rw [C.same C' hq]
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  rcases I.ld with ⟨h0, h1⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1⟩
  · left
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim⟩
    have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · refine .inr (.inl ⟨q, hq, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
    · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
    · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
    · rw [hs hq]; exact h3
    · rcases t1.lt_or_eq with ht1 | ht1
      · left
        rcases b1.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
        · rw [hb] at ht; linarith
      · exact (h4 ht1).imp_right fun h => h.imp_right dn
  · by_cases h0' : (x' l).1 = 0
    · refine .inr (.inr ⟨h0', h1.imp_right fun h1 => ?_⟩)
      rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
    · left
      have h1 : (y l).2 = (x l).2 := h1.resolve_left fun h1 => h0' (by rw [e1, h0, h1]; ring)
      exact ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h1 (by rw [← hβ]; exact h0')⟩

/-- **A follower looks**: the state stays, or this follower is called and is then the only one off its place. -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Ar col x y' l v a D ∨ Lo col x y' l v a i D := by
  have hyl := hy l hi.symm
  rcases I.turn C hW hi hρ hT with h | ⟨k, k1, k2, hs, -, z1, z2, -⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact .inl I
  have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  by_cases hia : i = a
  · left
    refine ⟨I.co.put hi hy (fun _ h _ => h) (.inl hia) (by linarith) z2.le fun h => ?_, ?_, ?_⟩
    · have := I.co.ya; rw [← h, hyi] at this; rw [← h]; exact z2.trans this
    · obtain ⟨p, ⟨p1, p2⟩, p3⟩ := I.up
      exact ⟨p, ⟨p1, p2⟩, by rw [hy p (by rw [hia]; exact p2)]; exact p3⟩
    · have hL := I.ld
      unfold Ro at hL ⊢
      rw [hyl]
      refine hL.imp_right (Or.imp_left ?_)
      rintro ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, h4⟩
      refine ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, fun ht => (h4 ht).imp_right fun h => ?_⟩
      by_cases hpa : p = a
      · exact .inl hpa
      · right; unfold Dn; rw [hy p (by rw [hia]; exact hpa)]; exact h.resolve_left hpa
  · right
    obtain ⟨c1, -, -, c4, -⟩ := C.facts hi k1 k2 hs
    refine ⟨I.co.put hi hy (fun _ h _ => h) (.inr rfl) (by linarith) z2.le fun h => absurd h hia, hi, hia, c4, ?_, c1.ge, fun _ => ⟨k, k1, k2, hs, fun h => ?_⟩⟩
    · rw [hyl]
      rcases I.ld with ⟨-, h⟩ | ⟨p, hp, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩
      · exact h
      · have r0 := (C.ray hp t0 t1 h1).1
        rw [c1] at r0
        have ht : t = 1 := by nlinarith
        have hx : x l = signalFor col x 0 v p := by rw [h1, ht, onWay_one]
        obtain ⟨rfl, rfl⟩ := C.dec hi hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs hx
        rcases h4 ht with h | h | ⟨-, h⟩
        · have : y l = x l := by rw [h1, h3, h, ht]
          rw [this]; exact Out.self c4
        · exact absurd h hia
        · rw [row_eq] at h
          change v - ((rr col i : ℕ) : ℝ) - 1 / 2 ≤ _ at z1
          linarith
      · exact absurd h c4
    · rw [← h]; exact z1

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Ar col x y' l v a D := by
  have hup : ∃ p, (p ≠ l ∧ p ≠ a) ∧ v - 3 / 4 < (y' p).2 := by
    obtain ⟨p, hp, h⟩ := I.up; exact ⟨p, hp, by rw [hy p hp.1]; exact h⟩
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact I
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨hS, hSd⟩
  · exact (I.co.flat C h1).elim
  · refine ⟨I.co.brk hy K, hup, ?_⟩
    by_cases h0 : (x l).1 = 0
    · exact .inr (.inr ⟨h0, K.mid h0⟩)
    · exact .inl ⟨h0, (K.out h0).mono fun j hj => hj.elim⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, h4⟩ := I.co.serve C h0 hS hSd hz
    refine ⟨(I.co.on_ray C hy hp t0 t1 t0' t1' h1 h3).1, hup, .inr (.inl ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, fun ht => .inr ?_⟩)⟩
    by_cases hpa : p = a
    · exact .inl hpa
    right
    have hr := h4 ht
    unfold Dn; rw [hy p hp]
    refine (I.co.ok p hp hpa hp).resolve_left fun h => ?_
    have := I.co.up_x hp h
    rw [hr, row_eq] at this
    linarith [rr_one col p]
  have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  have hB := I.co.ba
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
  · exact (I.no_pat C hP fun j hj _ => hj).elim
  have hΞ : Ξ = v := by
    obtain ⟨d, hd, d1, -⟩ := I.co.d3 l l
    have hq := ((I.co.dd d hd).2 d1).2
    have g1 := hG d d1
    have g2 := hG a I.co.al
    obtain ⟨p, ⟨p1, -⟩, p3⟩ := I.up
    have g3 := hG p p1
    have p4 := I.co.up_x p1 p3
    have := rr_one col d
    have := rr_one col a
    have := rr_one col p
    have := I.co.xa
    simp only [Gd, row_eq] at hq g1 g2 g3
    rcases hq with hq | hq <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;> linarith
  subst hΞ
  rcases h with ⟨-, h1, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 Ξ (signalFor col x 0 Ξ f) 0 := by rw [onWay_zero]; exact Prod.ext h0 h1
    exact ⟨(I.co.on_ray C hy hf le_rfl zero_le_one b0 b1 hx h3).1, hup,
      .inr (.inl ⟨f, hf, 0, β, le_rfl, zero_le_one, b0, b1, hx, h3, fun h => absurd h zero_ne_one⟩)⟩
  · exact absurd h0 h1
  · have e1 : (y' l).1 = 0 := by rw [h1]; show (x l).1 + β * (0 - (x l).1) = 0; rw [h0]; ring
    have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h1]; rfl
    have hv := hB.xl
    have e3 : (x l).2 ≤ (y' l).2 := by rw [e2]; nlinarith
    exact ⟨I.co.led hy (hB.near hy hlt (by rw [e1, abs_zero]; norm_num) (by rw [h0, zero_mul]) ⟨hv.1.trans e3, by rw [e2]; nlinarith⟩)
      fun hx => (I.co.hh hx).1.trans e3, hup, .inr (.inr ⟨h0, .inl e1⟩)⟩

end Ar

namespace Lo

variable (I : Lo col x y l v a q D) (C : Fix col x y e l)
include I C

theorem move (C' : Fix col x' y e l) (H : Mv x y x') : Lo col x' y l v a q D := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have hs := out_step (x := x) I.ou b0 b1
  have hm := I.ou.move b0 b1
  rw [← hβ] at hs hm
  have hr := rad_ge hs I.co.ba.xl.2
  refine ⟨I.co.move H, I.ql, I.qa, fun h' => ?_, hm.mono fun j hj => hj.elim, hr.elim I.dx.trans fun h => by linarith, fun h => ?_⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · have h0 : rad v (x l) = 1 / 9 := le_antisymm (hr.elim (fun g => g.trans h.le) fun g => by linarith) I.dx
    obtain ⟨k, k1, k2, hk, h3⟩ := I.ca h0
    have hl := (C.facts I.ql k1 k2 hk).2.1
    exact ⟨k, k1, k2, by rw [rad_eq hs hl h0 h.le, C.same C' I.ql]; exact hk, h3⟩

/-- **A follower looks**: only `q` can be called. -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Lo col x y' l v a q D := by
  have hyl := hy l hi.symm
  rcases I.co.call C hW I.o0 hi hρ hT with h | ⟨k, k1, k2, hs, -, z1, z2, -⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact I
  have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  obtain ⟨k', k1', k2'', hs', -⟩ := I.ca (C.facts hi k1 k2 hs).1
  obtain ⟨rfl, -⟩ := C.dec hi I.ql k1 k2 k1' k2'' hs hs'
  exact ⟨I.co.put hi hy (fun _ _ h => h) (.inr rfl) (by linarith) z2.le fun h => absurd h I.qa, I.ql, I.qa, I.o0, by rw [hyl]; exact I.ou, I.dx,
    fun _ => ⟨k, k1, k2, hs, fun h => by rw [← h]; exact z1⟩⟩

/-- **The leader looks**: it stays, goes outwards, or goes home after `q` has come to its right row. -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Lo col x y' l v a q D ∨ Ar col x y' l v a D ∨ En col x y' l v a := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inl I
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨hS, hSd⟩
  · exact (I.co.flat C h1).elim
  · exact .inl ⟨I.co.brk hy K, I.ql, I.qa, I.o0, (K.out I.o0).mono fun j hj => hj.elim, I.dx, by rw [hy q I.ql]; exact I.ca⟩
  right
  obtain ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, h4⟩ := I.co.serve C I.o0 hS hSd hz
  have r0 := (C.ray hp t0 t1 h1).1
  have hd := I.dx
  rw [r0] at hd
  have ht : t = 1 := by nlinarith
  obtain ⟨k, k1, k2, hs, h5⟩ := I.ca (by rw [r0, ht]; norm_num)
  have hx : x l = signalFor col x 0 v p := by rw [h1, ht, onWay_one]
  obtain ⟨rfl, hk⟩ := C.dec hp I.ql (rk_pos (mem_palette col p)) (rk_le _ _) k1 k2 hx hs
  have h6 := h5 hk.symm
  have h4 := h4 ht
  have dq : Dn col x y v p := ⟨Prod.ext (C.yx hp) (le_antisymm (I.co.ba.fo p hp).2.1 (by rw [h4, row_eq]; exact h6)), h4⟩
  obtain ⟨J, hh, hy1⟩ := I.co.on_ray C hy hp t0 t1 t0' t1' h1 h3
  have ok : ∀ j, j ≠ l → j ≠ a → v - 3 / 4 < (y' j).2 ∨ Dn col x y' v j := fun j j1 j2 => by
    by_cases hj : j = p
    · right; unfold Dn; rw [hj, hy p hp]; exact dq
    · exact J.ok j j1 j2 hj
  have dq' : Dn col x y' v p := by unfold Dn; rw [hy p hp]; exact dq
  by_cases hup : ∃ p, (p ≠ l ∧ p ≠ a) ∧ v - 3 / 4 < (y' p).2
  · left
    refine ⟨⟨J.ba, J.k3, J.al, J.xa, J.ya, fun j j1 j2 _ => ok j j1 j2, fun j hj => ⟨(J.dd j hj).1, fun _ => ?_⟩, J.d3, J.hh⟩, hup,
      .inr (.inl ⟨p, hp, t, t', t0, t1, t0', t1', h1, h3, fun _ => .inr (.inr dq')⟩)⟩
    by_cases h : j = p
    · rw [h]; exact ⟨dq'.1, .inr dq'.2⟩
    · exact (J.dd j hj).2 h
  · right
    push Not at hup
    exact ⟨J.ba, J.k3, J.al, J.xa, J.ya, fun j j1 j2 => (ok j j1 j2).resolve_left (not_lt.2 (hup j ⟨j1, j2⟩)), hh, .inl (by linarith),
      .inr ⟨p, hp, t, t', t0', by rw [ht]; exact t1', t1, h1, h3⟩⟩

end Lo

namespace En

variable (I : En col x y l v a) (C : Fix col x y e l)
include I

theorem ra : rr col a < (palette col).card := by
  have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith [(I.ba.fo a I.al).1, I.ya]
  exact_mod_cast this

theorem fx (hj : j ≠ l) : v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := by
  refine ⟨by linarith [(I.ba.fo j hj).1, (I.ba.fo j hj).2.1], ?_⟩
  by_cases h : j = a
  · rw [h]; exact I.xa
  · rw [(I.dn j hj h).2, row_eq]

theorem fy (hj : j ≠ l) : v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 :=
  ⟨by linarith [(I.ba.fo j hj).1], (I.ba.fo j hj).2.1.trans (I.fx hj).2⟩

/-- The leader does not have the last rank: the state is `Dp`. -/
theorem dp (hl : rr col l < (palette col).card) {b : Fin n} (hb : b ≠ l) (rb : rr col b + 1 = (palette col).card) : Dp col x y l v b a := by
  have rb' : ((rr col b : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast rb
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast I.k3
  have b1 := rr_one col b
  have tl : tilt y b (v - (palette col).card + 2) l = y l := tilt_ne hb.symm
  obtain ⟨h1, h3⟩ := I.hh
  refine ⟨⟨⟨hb, rb, hl, fun j j1 j2 => ?_, fun j hj => I.fx hj, fun j hj => ?_, ?_, ⟨by linarith, I.ba.xl.2⟩, by rw [tl]; exact ⟨by linarith, I.ba.yl.2⟩,
    fun _ => .inl ?_, ?_⟩, I.fy hb⟩, I.al, I.ya⟩
  · have hja : j ≠ a := fun h => by have := I.ra; rw [← h, j2] at this; exact lt_irrefl _ this
    have hjb : j ≠ b := fun h => by rw [h] at j2; omega
    obtain ⟨h4, h5⟩ := I.dn j j1 hja
    rw [tilt_ne hjb]
    exact ⟨h4, by rw [h5, row_eq, j2]⟩
  · by_cases h : j = b
    · rw [h, tilt_self]; simp only; constructor <;> linarith
    · rw [tilt_ne h]; exact I.fy hj
  · rw [tilt_self]; simp only; linarith
  · rw [tl]; constructor <;> linarith
  · have := I.ld
    unfold Go Hm at this ⊢
    rw [tl]; exact this

/-- The leader has the last rank: the state is `Bt`. -/
theorem bt (hl : rr col l = (palette col).card) : Bt col x y l v a a := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast I.k3
  obtain ⟨h1, h3⟩ := I.hh
  refine ⟨I.k3, hl, I.al, I.ra, I.al, I.ra, fun j j1 j2 _ _ => ?_, fun j hj => I.fx hj, fun j hj => I.fy hj, ⟨by linarith, I.ba.xl.2⟩, ⟨by linarith, I.ba.yl.2⟩,
    fun _ => I.hy.imp_right fun h => .inl ⟨h, by linarith⟩, fun _ => .inr (.inr (.inl h3)), fun _ => .inr h1, I.ld⟩
  obtain ⟨h4, h5⟩ := I.dn j j1 j2
  exact ⟨h4, by rw [h5, row_eq]⟩

end En

end states

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held Entry)
open SevenOddShort (count)
open SevenOddFresh (LooseMany)
open SevenOddMany (LeftMany LooseLast fs_soon)
open SevenOddBottom (LeftSome LooseSome bt_soon)
open SevenOddSeveral (LeftSeveral LooseSeveral going_of soon_or_several)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v ρ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i j a q : Fin w.1.n} {s T t t₁ : ℕ}
  {D : Fin w.1.n → Prop}

/-- **The states of this file at time `t`** that are not yet `En`: in service, or after a call. -/
def St (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (D : Fin w.1.n → Prop) (t : ℕ) : Prop :=
  Ar w.1.col (plc r α c t) (tgt r α c t) l v a D ∨ ∃ q, Lo w.1.col (plc r α c t) (tgt r α c t) l v a q D

/-- The state at time `t` is `En`. -/
abbrev EnAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop := En w.1.col (plc r α c t) (tgt r α c t) l v a

theorem St.co (I : St r α c v l a D t) : ∃ q, Co w.1.col (plc r α c t) (tgt r α c t) l v a q D := I.elim (fun I => ⟨l, I.co⟩) fun ⟨q, I⟩ => ⟨q, I.co⟩

/-- **One event.**  The state stays, or it is `En`.  When `a` is below its right row, it stays there, and only `a` can get a new target, which is lower. -/
theorem st_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : St r α c v l a D t) :
    (St r α c v l a D (t + 1) ∨ EnAt r α c v l a (t + 1)) ∧ ((plc r α c t a).2 < v - rr w.1.col a - 1 / 2 →
      (plc r α c (t + 1) a).2 < v - rr w.1.col a - 1 / 2 ∧ ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        (i = a ∧ dg (δ / α) v (palette w.1.col).card (tgt r α c (t + 1) i).2 < dg (δ / α) v (palette w.1.col).card (tgt r α c t i).2)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  obtain ⟨q₀, K⟩ := I.co
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold St EnAt
    rw [h1] at C' ⊢
    exact ⟨.inl (I.imp (fun I => I.move C C' h3) fun ⟨q, I⟩ => ⟨q, I.move C C' h3⟩), fun hx => ⟨SevenOddServed.mv_lt h3 hx (by linarith [K.ya]), fun _ _ => .inl rfl⟩⟩
  unfold St EnAt
  rw [h3]
  by_cases hi : i = l
  · subst hi
    refine ⟨?_, fun hx => ⟨hx, fun j hj => .inl (h4 j hj)⟩⟩
    rcases I with I | ⟨q, I⟩
    · exact .inl (.inl (I.lead C hW h1 h4 hT))
    · rcases I.lead C hW h1 h4 hT with h | h | h
      · exact .inl (.inr ⟨q, h⟩)
      · exact .inl (.inl h)
      · exact .inr h
  refine ⟨.inl ?_, fun hx => ⟨hx, fun j hj => ?_⟩⟩
  · rcases I with I | ⟨q, I⟩
    · exact (I.foll C hW hi h1 h4 hρ hT).imp_right fun h => ⟨i, h⟩
    · exact .inr ⟨q, I.foll C hW hi h1 h4 hρ hT⟩
  by_cases hji : j = i
  swap
  · exact .inl (h4 j hji)
  subst hji
  have key : tgt r α c (t + 1) j = plc r α c t j ∨ Cl w.1.col (plc r α c t) l v j (δ / α) (tgt r α c (t + 1) j) := by
    rcases I with I | ⟨q, I⟩
    · exact I.turn C hW hi hρ hT
    · exact I.co.call C hW I.o0 hi hρ hT
  rcases key with h | h
  · exact .inl (h.trans h1.symm)
  by_cases hja : j = a
  · obtain ⟨k, -, k2, -, -, z1, z2, z3⟩ := h
    right
    rw [h1]
    exact ⟨hja, dg_lt hρ k2 z1 z2 z3⟩
  · exact absurd h (K.not_call hx hja)

/-- **Such a run comes to `En` within `1 + 2 (n cap + 1)` epochs.** -/
theorem st_short (G : Going r α c v e l (fun j => j ≠ l) s T) (I : St r α c v l a D s) (hE : r.EpochsBetween (1 + 2 * (w.1.n * cap (δ / α) + 1)) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ EnAt r α c v l a t := by
  by_contra hno
  push Not at hno
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have H : ∀ {t}, s ≤ t → t ≤ T → St r α c v l a D t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h3 S => by
    obtain ⟨q, K⟩ := S.co
    exact G.goes _ h1 h3 K.ba
  have at_ : ∀ {t}, s ≤ t → t ≤ T → St r α c v l a D t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih => exact fun h3 => (st_step G h1 (H h1 (by omega) (ih (by omega))).2 (ih (by omega))).1.resolve_right (hno _ (by omega) h3)
  have st := fun {t : ℕ} (h1 : s ≤ t) (h3 : t ≤ T) => (st_step G h1 (H h1 h3 (at_ h1 h3)).2 (at_ h1 h3)).2
  obtain ⟨u, e1, e2⟩ := epochs_add 1 hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  -- one epoch: `a` has landed below its right row
  obtain ⟨p, p1, p2, p3⟩ := looks_in e1 a
  have low : ∀ {t}, p ≤ t → t ≤ T → (plc r α c t a).2 < v - rr w.1.col a - 1 / 2 := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨q, K⟩ := (at_ p1 (by omega)).co
      rw [← (look_turn G.pos G.adm G.n5 G.two (G.stay p p1) p3).1]
      linarith [K.ya]
    | succ t h1 ih => exact fun h3 => (st (t := t) (by omega) (by omega) (ih (by omega))).1
  have G' : Going r α c v e l (fun j => j ≠ l) u T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (by omega), (G.fix (by omega)).hl, G.crew, fun t t1 t2 B => G.goes t (by omega) t2 B⟩
  obtain ⟨q, K⟩ := (at_ (t := u) (by omega) l2).co
  refine count G' (fun t t1 t2 => (H (by omega) t2 (at_ (by omega) t2)).1) (fun i => if i = a then dg (δ / α) v (palette w.1.col).card else fun _ => 0)
    (fun t t1 t2 i hi => ?_) (w.1.n * cap (δ / α)) u le_rfl ?_ e2
  · rcases (st (t := t) (by omega) t2.le (low (by omega) t2.le)).2 i hi with h | ⟨rfl, h⟩
    · exact .inl h
    · right; simp only [ite_true]; exact h
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_right K.al, ite_eq_left rfl]
      exact dg_le hρ (two_colours_le w) ((rk_pos (mem_palette w.1.col a)).trans (rk_le _ _)) (by linarith [K.ya, rr_one w.1.col a])
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The number of epochs. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 1 + 2 * (n * cap ρ + 1) + (3 + 8 * (2 * (n * cap ρ) + 1))

theorem time_mono (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : time n ρ ≤ SevenOddEqual.time n ρ := by
  have h : cap ρ ≤ SevenOddEqual.top ρ := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
  have := Nat.mul_le_mul_left n h
  unfold time SevenOddEqual.time SevenOddEqual.Nn
  omega

/-- **From the states of this file** the start is over or all robots rest within `time n (δ / α)` epochs, near the level. -/
theorem st_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : St r α c v l a D s ∨ EnAt r α c v l a s)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (ρ * α) s T := by
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨t, t1, t2, J⟩ : ∃ t, s ≤ t ∧ t ≤ u ∧ EnAt r α c v l a t := by
    rcases I with I | I
    · have G' : Going r α c v e l (fun j => j ≠ l) s u :=
        ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
      exact st_short G' I e1
    · exact ⟨s, le_rfl, l1, I⟩
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix t1).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
  have e3 := epochs_earlier t2 e2
  have : Soon r α c (ρ * α) t T := by
    by_cases hl : rr w.1.col l < (palette w.1.col).card
    · obtain ⟨b, hb, rb⟩ := has_low (G.fix t1)
      exact fs_soon G' hρ (.inl ⟨a, J.dp hl hb rb⟩) (epochs_fewer e3 (by omega))
    · exact bt_soon (q := a) G' hρ (.inl (J.bt (le_antisymm (rk_le _ _) (not_lt.1 hl)))) (epochs_fewer e3 (by omega))
  obtain ⟨p, p1, p2, h⟩ := this
  exact ⟨p, by omega, p2, h⟩

/-- **From the places of a service to the states of this file.** -/
theorem st_of (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (k3 : 3 ≤ (palette w.1.col).card) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 4 < (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (h3 : ∀ i i', ∃ j, ((j ≠ l ∧ j ≠ a) ∧ Pin w.1.col (plc r α c s) (tgt r α c s) v j) ∧ j ≠ i ∧ j ≠ i') :
    St r α c v l a (fun j => (j ≠ l ∧ j ≠ a) ∧ Pin w.1.col (plc r α c s) (tgt r α c s) v j) s ∨ EnAt r α c v l a s := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hSr
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain ⟨y2, y1, y3⟩ := hyl
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rw [row_eq] at hx hya
  have hB : SevenOddHeld.Base w.1.col (plc r α c s) (tgt r α c s) l v := by
    refine ⟨fun j hj => ⟨by have := (hlo j hj).1; unfold row at this; linarith, (hlo j hj).2, ?_⟩, ⟨by linarith, r2⟩, by rw [y2]; exact ⟨by linarith, r2⟩, y1,
      fun h => h.trans y3, fun _ => .inr (.inl ⟨y2, a, hal, by linarith [rr_one w.1.col a]⟩)⟩
    have := rr_one w.1.col j
    rcases hall j hj with h | h | ⟨-, h, -⟩
    · exact h.le
    · rw [h, row_eq]; linarith
    · exact h.le
  have hh : v - 1 / 3 ≤ (plc r α c s l).2 ∧ v - 1 / 3 ≤ (tgt r α c s l).2 := by rw [y2]; exact ⟨r1, r1⟩
  have ou : (plc r α c s l).1 ≠ 0 → Out (plc r α c s l) (tgt r α c s l) (fun _ : Fin w.1.n => False) (plc r α c s) := fun h0 => by
    have h1 : (tgt r α c s l).1 ≠ 0 := fun h => by rw [h, abs_zero] at y3; exact h0 (abs_eq_zero.1 (le_antisymm y3 (abs_nonneg _)))
    exact ⟨lt_of_le_of_ne y1 (mul_ne_zero h0 h1).symm, fun _ => ⟨y3, y2.le, fun h => absurd y2 (ne_of_lt h)⟩, fun h => h.trans y3⟩
  have co : ∀ q, (∀ j, j ≠ l → j ≠ a → j ≠ q → v - 3 / 4 < (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j) →
      Co w.1.col (plc r α c s) (tgt r α c s) l v a q (fun j => (j ≠ l ∧ j ≠ a) ∧ Pin w.1.col (plc r α c s) (tgt r α c s) v j) := fun q h =>
    ⟨hB, k3, hal, hx, by linarith, h, fun j hj => ⟨hj.1, fun _ => hj.2⟩, h3, fun _ => hh⟩
  by_cases hc : ∃ j, (j ≠ l ∧ j ≠ a) ∧ plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2
  · obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := hc
    obtain ⟨c1, -, -, c4, -⟩ := C.facts (Ξ := v) g1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) g3
    rw [row_eq] at g4
    refine .inl (.inr ⟨g, co g fun j j1 j2 j3 => ?_, g1, g2, c4, ou c4, c1.ge, fun _ => ⟨_, rk_pos (mem_palette w.1.col g), rk_le _ _, g3, fun _ => g4⟩⟩)
    rcases hot j j1 j2 with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (C.dec j1 g1 (rk_pos (mem_palette w.1.col j)) (rk_le _ _) (rk_pos (mem_palette w.1.col g)) (rk_le _ _) h g3).1 j3
  have ok : ∀ j, j ≠ l → j ≠ a → v - 3 / 4 < (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j := fun j j1 j2 =>
    (hot j j1 j2).imp_right fun h => h.resolve_right fun h => hc ⟨j, ⟨j1, j2⟩, h⟩
  by_cases hup : ∃ p, (p ≠ l ∧ p ≠ a) ∧ v - 3 / 4 < (tgt r α c s p).2
  · refine .inl (.inl ⟨co l fun j j1 j2 _ => ok j j1 j2, hup, ?_⟩)
    by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr (.inr ⟨h0, .inr y2⟩)
    · exact .inl ⟨h0, ou h0⟩
  · right
    push Not at hup
    refine ⟨hB, k3, hal, hx, by linarith, fun j j1 j2 => (ok j j1 j2).resolve_left (not_lt.2 (hup j ⟨j1, j2⟩)), hh, .inr y2, .inl ?_⟩
    by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr ⟨h0, .inr y2.le⟩
    · exact .inl ⟨h0, ou h0⟩

/-- **Item (1), no `Drain` left, if three other followers rest.**  Odd `n ≥ 5`, three colours or more, any rank of the leader.  The leader is at a place of a service under `v`; it rests or goes
outwards at its height.  `a` is not above its right row, and its target is more than `1/4` below it.  Every other follower has its target less than `3/4` below `v`, or rests on its right row, or is
the one that is being served.  **At least three of them rest on `v` or on their right rows** (`h3`).  No target is above its place or below the lowest row.  Then within `time n (δ / α)` epochs the
start is over or all robots rest, near the level. -/
theorem rested (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 4 < (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (h3 : ∀ i i', ∃ j, ((j ≠ l ∧ j ≠ a) ∧ Pin w.1.col (plc r α c s) (tgt r α c s) v j) ∧ j ≠ i ∧ j ≠ i')
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl hno
  exact hno (st_soon G ⟨le_rfl, by linarith⟩ (st_of (G.fix le_rfl) k3 hSr hyl hal hx hya hlo hot h3) hE)

/-! ## One reduction for `LooseMany` -/

/-- **A state of this file**, under some level, for some follower with a far target and some three resting followers. -/
def HandledRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ v a, (∃ D, St r α c v l a D t) ∨ EnAt r α c v l a t

/-- **The states that are left for three colours or more**: those of `SevenOddSeveral.LeftSeveral` **and** of `SevenOddBottom.LeftSome` that are no state of this file. -/
def LeftDrain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  LeftSeveral r α c l t ∧ LeftSome r α c l t ∧ ¬ HandledRest r α c l t

/-- **From a state that is not `LeftDrain`** the start is over or all robots rest within `SevenOddEqual.time n (δ / α)` epochs. -/
theorem soon_or_drain (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (k3 : 3 ≤ (palette w.1.col).card) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : ¬ LeftDrain r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  by_cases h1 : LeftSeveral r α c l s
  swap
  · exact soon_or_several hδ hr ho hn h2 hFr hl h1 hE
  by_cases h3 : LeftSome r α c l s
  swap
  · exact SevenOddBottom.soon_or_left hδ hr ho hn h2 k3 hFr hl h3 hE
  obtain ⟨v, a, I⟩ : HandledRest r α c l s := by
    by_contra h; exact H ⟨h1, h3, h⟩
  by_contra hno
  push Not at hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl (hno (v * α))
  have hE := epochs_fewer hE (time_mono w.1.n (div_pos hδ hFr.1))
  have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
  rcases I with ⟨D, I⟩ | I
  · exact hno _ (st_soon G hv (.inl I) hE)
  · exact hno _ (st_soon (D := fun _ => False) G hv (.inr I) hE)

/-- **`LooseMany` only for runs that stay in the states `LeftDrain`** (STATED ONLY). -/
def LooseDrain : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → 3 ≤ (palette w.1.col).card →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → LeftDrain r α c l t) → ∃ Y, Soon r α c Y s T

/-- **`LooseDrain` for one team `w` and one `δ`**, with the constant `K` (STATED ONLY, as a hypothesis for one team). -/
def LooseDrainAt (K : ℕ) (δ : ℝ) (w : SepWorld) : Prop :=
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → LeftDrain r α c l t) → ∃ Y, Soon r α c Y s T

/-- **One team of three colours or more**: `LooseDrainAt` gives `SevenOddExact.LooseAnyAt`, with `K + 252` for `K`. -/
theorem any_of_drain_at (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (h3 : 3 ≤ (palette w.1.col).card) {K : ℕ} (h : LooseDrainAt K δ w) :
    SevenOddExact.LooseAnyAt (K + 252) δ w := by
  intro r hr α c ρ s t₁ l hE hρ hs hH hC T hT
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ ¬ LeftDrain r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := soon_or_drain hδ hr ho hn h2 h3 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  · push Not at hx
    obtain ⟨Y, q, q1, q2, h⟩ := h r hr α c ρ s t₁ l hE hρ hs hH hC u e1 hx
    exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- **Item (2), one reduction**: `LooseMany` holds if and only if `LooseDrain` holds. -/
theorem many_iff_drain : LooseMany ↔ LooseDrain := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ => h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩
  rintro ⟨K, h⟩
  exact ⟨K + 252, fun δ hδ w hn ho h2 h3 => any_of_drain_at hδ hn ho h2 h3 (h δ hδ w hn ho h2 h3)⟩

/-- `SevenOddSeveral.LooseSeveral`, `SevenOddBottom.LooseSome` and `LooseDrain` are the same open statement. -/
theorem same_iff : (LooseSeveral ↔ LooseDrain) ∧ (LooseSome ↔ LooseDrain) :=
  ⟨SevenOddSeveral.several_iff.symm.trans many_iff_drain, SevenOddBottom.many_iff_some.symm.trans many_iff_drain⟩

/-- **Every odd team separates under our program, if `SevenOddFresh.LooseLeft` and `LooseDrain` hold.** -/
theorem separates_of_drain (h : SevenOddFresh.LooseLeft) (h' : LooseDrain) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddFresh.separates_of_left h (many_iff_drain.2 h')

end runs

end SevenOddDrain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
