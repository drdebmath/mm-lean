module

public import MobilityMatters.Survey.Separation.Async.SevenOddMany

/-!
# Seventh revision, odd teams: several pending followers after an entry, and what is left of `LooseMany`

`SevenOddMany.lean` treats one pending follower, and any number of them from the states `Dp` and `Sl`, always with a leader that does not have the last rank.  Here **any number of robots** is pending
and the leader can have **any rank**, also the last one.

**Results.**

* `several`: the leader is at a place of a service for the level `v`; it rests or goes outwards at its height.  One follower `a` is not above its right row, and its old target is more than `1/10` below this row.
  The other followers can have any targets from `1/10` below the lowest row up to `2/5` above `v`, so also **above their right rows**.  Within `2 + 2 (n cap + 1)` epochs, `cap = ⌊5 α / (4 δ)⌋ + 4`, the
  start is over or all robots rest near `v`, **or** the band `[v - 1/10, v + 2/5]` is used up before `a` looks (`Drain`): all followers in it have one colour, one follower left aside.
* `sunk_soon`: no exception, if `a` has passed its right row and two followers of different ranks are in the band.
* `rows`: item (1) of the task if all followers are **on their right rows**: this follows at once from `Dp` and `Sl`.
* `several_iff`: `SevenOddFresh.LooseMany` holds if and only if `LooseSeveral` holds, which is `LooseMany` only for runs that stay in the states `LeftSeveral`.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`),
not the program of the paper.  The states, the argument and the numbers of epochs are ours and are not in the paper.

## Why

Let `u` be the lower end of the band, which is `1/2` high.  Two followers `j`, `g` of different ranks in the band fix every level that a robot reads: it is the common height of `j` and `g` (`band_gd`).  They
are in no pattern of the final phase, since their right heights differ by at least `1` (`band_pat`).  So nobody else gets a last signal, and every call is for a level in the band (`Bd.call`).  No hypothesis on
the level is needed, and it can sink inside the band while old moves go on.

If `a` is below its right row for `u`, then no level in the band is right for `a`.  Then no follower but `a` gets a new target (`Bd.quiet`), and `a` is only sent lower.  After one epoch `j` rests for ever and
fixes the rows, so `SevenOddMany.dg` counts the targets of `a` and `SevenOddShort.count` bounds the epochs.  The way of the leader need not be followed; only its height matters, so that a complete break is a
settled one (`Bd.lead`, `Bd.settled`).

Before `a` lands, the leader can still serve, and calls take followers out of the band, also calls for a wrong rank.  This is the exception `Drain`.  With three colours or more it does not hold at the start if
all followers but `a` are in the band (`two_ranks_left`).

## Item (1) against `Dp` and `Sl`

`Dp` and `Sl` ask that the followers of the last rank **rest on the lowest row** and that no follower has a place above its right row.  At a place of a service every follower is at `v`, on its right row or
between the two.  So the states of item (1) that are neither `Dp` nor `Sl` (for this level) are those in which some follower is still above its right row, at `v` or on its way.  If none is, `rows_handled`
gives `Dp` or `Sl`.  If one is, `several` applies when some other follower has passed or reached its right row and has a far target; its exception stays.

## Status

`Fix`: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  `Run`: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads.  `Going`: as in `SevenOddHeld`.
"Two in the band" are two followers other than `a`, of different ranks, places and targets in `[u, u + 1/2]`.

| statement | status | hypotheses |
|---|---|---|
| `band_gd`, `band_pat` | PROVED | two in the band, both good for the level, or both in the pattern |
| `Bd.move`, `Bd.settled` | PROVED | `Bd`; a move; `Fix` and a complete break for `settled` |
| `Bd.lead` | PROVED | `Bd`, `Fix`, two in the band, a *Look* of the leader at rest, no complete break |
| `Bd.call` | PROVED | `Fix`, two in the band other than the robot that looks, no complete break, `0 < ρ` |
| `Bd.quiet` | PROVED | `Bd`, `Fix`, two in the band, the place of `a` below its right row for `u`, no complete break, a follower other than `a` looks |
| `two_ranks_left` | PROVED | `Fix`, three colours or more, all followers but `a` in the band |
| `rows_handled`, `rows` (item 1, part) | PROVED | `Fix` or `Run`; **all followers on their right rows**; the leader rests at a place of a service and **does not have the last rank**; targets from the lowest row to the right rows; for `rows` `SevenOddEqual.time n (δ / α)` epochs |
| `bd_of` | PROVED | `Fix` and the hypotheses of `several` on the places and targets |
| `sunk_soon` | PROVED | `Going`, `Bd`, two in the band, the place of `a` below its right row for `u`, `u ≤ v ≤ u + 1/2`, `1 + 2 (n cap + 1)` epochs |
| `band_soon` | PROVED | `Going`, `Bd`, **not `Drain`**, `u ≤ v ≤ u + 1/2`, `2 + 2 (n cap + 1)` epochs |
| `several` | PROVED | `Run`; the places of a service under `v`; the leader rests or goes outwards at its height; `a ≠ l` not above its right row, its target more than `1/10` below; all targets from `1/10` below the lowest row to `2/5` above `v`; `2 + 2 (n cap + 1)` epochs; **`Drain` is an alternative of the conclusion** |
| `soon_or_several` | PROVED | `Run`, not `LeftSeveral` at `s`, `SevenOddEqual.time n (δ / α)` epochs |
| `several_iff`, `last_iff` | PROVED | none |
| `separates_of_several` | PROVED (CONDITIONAL: `SevenOddFresh.LooseLeft`, `LooseSeveral`) | |
| `LooseSeveral` | STATED ONLY | |
| item (1) with a follower above its right row, item (2), without the hypotheses of `several` | OPEN | |
| item (3), an invariant after an `Entry` | OPEN; no Lean attempt; the two examples of the task are discussed below | |
| `SevenOddFresh.LooseMany`, `LooseLeft`, `SevenOddExact.LooseAny` | OPEN | |

**The states left** (`LeftSeveral`): the states `LeftMany` in which no follower has passed its right row with two others in the band, and such that from every state `Bd` the band is used up before `a` looks.
Among them are: no place of a service; no far target; every far target belongs to a follower that is still less than `5/4` below the band; the followers near the level have one colour.

Limits.  "All robots rest" is said of one moment.  It is **not proved** that `Drain` occurs in a run from an entry, and not that it cannot.  `several` needs a frame and the places of a service at `s`; nothing here says
that a run after an entry comes to such places.  Even teams are not treated.

## Search (evidence, not a proof)

No new search.  The two recorded seeds of `SevenOddMany` were run again (`n = 7`, three colours, long double, tolerance `1e-11`, **not exact arithmetic**; the least move `δ` is not enforced), and the
state was printed at the first service with a target below its right row.  **All 67 states are of one kind**: `a` is on its right row with a target about `0.95` below it; every other follower is at the level
`v`, at rest or with an old target `0.051` or `0.054` below `v`, at least two of them pending; the leader rests at a signal point or goes outwards from it.

* None of the 67 is of kind (1) or (2) of the task: each has a pending follower with a target **above** its right row, the old target of rule W.  So a target above the right row, one of the two examples in
  item (3), is not something that an entry forbids, as far as this search shows.
* A pending follower of the last rank occurs too, with such a target above its row.
* A second replay checked `several`.  It is limited by CPU time and came to 63 of the 67 runs.  All 63 states satisfy the hypotheses, and `Drain` occurred in none: in 32 runs `a` looked first, and 31 ended before.

Import closure: 129 library modules.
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

namespace SevenOddSeveral

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix lead_see)
open SevenOddShort (goal cap)
open SevenOddMany (Fs Dp Sl dg dg_lt dg_le has_low)
open SevenOddFresh (tilt tilt_ne tilt_self)

/-! ## The state -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j g l a : Fin n} {z : ℝ × ℝ} {u ρ Ξ : ℝ}

/-- **The follower `j` is in the band**: it is not `a`, and its place and its target are at most `1/2` above `u` and not below `u`. -/
def InB (x y : Fin n → ℝ × ℝ) (l a : Fin n) (u : ℝ) (j : Fin n) : Prop :=
  (j ≠ l ∧ j ≠ a) ∧ (u ≤ (x j).2 ∧ (x j).2 ≤ u + 1 / 2) ∧ u ≤ (y j).2 ∧ (y j).2 ≤ u + 1 / 2

/-- **One old target far below, any number of pending robots.**  The follower `a` is more than `5/4` below `u` and its target is below its right row for the level `u`.  The
other followers are anywhere between the lowest row for `u` and `u + 1/2`, places and targets.  A leader less than `2/5` from the middle column is at most `1/2` below
`u`, or it is below all followers and comes to `2/5`. -/
structure Bd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (u : ℝ) (a : Fin n) : Prop where
  al : a ≠ l
  ax : (x a).2 < u - 5 / 4
  ay : (y a).2 < u - rr col a - 1 / 2
  fx : ∀ j, j ≠ l → u - (palette col).card - 1 / 2 ≤ (x j).2 ∧ (x j).2 ≤ u + 1 / 2
  fy : ∀ j, j ≠ l → u - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ u + 1 / 2
  xl : u - 3 * (palette col).card - 5 / 2 ≤ (x l).2 ∧ (x l).2 ≤ u + 1 / 2
  yl : u - 3 * (palette col).card - 5 / 2 ≤ (y l).2 ∧ (y l).2 ≤ u + 1 / 2
  sd : 0 ≤ (x l).1 * (y l).1
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → (u - 1 / 2 ≤ (x l).2 ∧ u - 1 / 2 ≤ (y l).2) ∨
    ((y l).2 = (x l).2 ∧ (x l).2 ≤ u - (palette col).card - 1 / 2 ∧ 2 / 5 ≤ |(y l).1| ∧ |(y l).1| ≤ |(x l).1|)

/-- Two ranks differ by at least one. -/
theorem rank_gap (h : rr col j ≠ rr col g) : ((rr col j : ℕ) : ℝ) + 1 ≤ rr col g ∨ ((rr col g : ℕ) : ℝ) + 1 ≤ rr col j := by
  rcases lt_or_gt_of_ne h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- **Two followers of different ranks in the band fix the level.** -/
theorem band_gd (hj : InB x y l a u j) (hg : InB x y l a u g) (hr : rr col j ≠ rr col g) (h1 : Gd col x Ξ j) (h2 : Gd col x Ξ g) : Ξ = (x j).2 := by
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := hj
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := hg
  have r1 := rr_one col j
  have r2 := rr_one col g
  simp only [Gd, row_eq] at h1 h2
  rcases h1 with h1 | h1
  · exact h1.symm
  · exfalso
    rcases h2 with h2 | h2
    · linarith
    · rcases rank_gap hr with h | h <;> linarith

/-- **They are in no pattern of the final phase.** -/
theorem band_pat {F : Fin n → Prop} {M : ℝ} (hj : InB x y l a u j) (hg : InB x y l a u g) (hr : rr col j ≠ rr col g) (h : Pat col x F M) (h1 : F j) (h2 : F g) :
    False := by
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := hj
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := hg
  have p1 := h.1 j h1
  have p2 := h.1 g h2
  rcases rank_gap hr with h | h <;> linarith [p1.1, p1.2, p2.1, p2.2]

theorem InB.move (hj : InB x y l a u j) (H : Mv x y x') : InB x' y l a u j :=
  ⟨hj.1, ⟨H.ge hj.2.1.1 hj.2.2.1, H.le hj.2.1.2 hj.2.2.2⟩, hj.2.2⟩

theorem InB.keep (hj : InB x y l a u j) (h : y' j = y j) : InB x y' l a u j := ⟨hj.1, hj.2.1, by rw [h]; exact hj.2.2⟩

namespace Bd

variable (I : Bd col x y l u a) (C : Fix col x y e l)

theorem k1 (_ : Bd col x y l u a) : (1 : ℝ) ≤ (palette col).card := by exact_mod_cast (rk_pos (mem_palette col a)).trans (rk_le _ _)

include I

/-- **A move.** -/
theorem move (H : Mv x y x') : Bd col x' y l u a := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have r1 := rr_one col a
  refine ⟨I.al, SevenOddServed.mv_lt H I.ax (by linarith [I.ay]), I.ay, fun j hj => ⟨H.ge (I.fx j hj).1 (I.fy j hj).1, H.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy,
    ⟨H.ge I.xl.1 I.yl.1, H.le I.xl.2 I.yl.2⟩, I.yl, ?_, fun hx => ?_⟩
  · rw [e1]; nlinarith [I.sd, mul_nonneg (sub_nonneg.2 b1) I.sd, mul_nonneg b0 (mul_self_nonneg (y l).1)]
  have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have hx := hx.resolve_right (not_le.2 n2)
    have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.sd fun h => by
      rcases mul_eq_zero.1 h.symm with h | h
      · rw [h, abs_zero] at n1; linarith
      · rw [h, abs_zero] at n2; linarith
    rw [e1, (mix_abs s b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
  rcases I.hh hx' with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
  · exact .inl ⟨H.ge p1 p2, p2⟩
  · right
    have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.sd fun h => by
      rcases mul_eq_zero.1 h.symm with h | h
      · rw [h, abs_zero] at p4; linarith
      · rw [h, abs_zero] at p3; linarith
    have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact (mix_abs s b0 b1).1
    have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
    exact ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, p3, by rw [e3]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p4)]⟩

include C

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨-, p2, p3, p4⟩ := (I.hh (.inl h1.le)).resolve_left fun h' => by
    have := h3 a (C.inn I.al)
    linarith [h'.1, I.ax]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact le_antisymm (p4.trans h1.le) p3⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- **The leader looks**, while two followers of different ranks are in the band. -/
theorem lead (hj : InB x y l a u j) (hg : InB x y l a u g) (hr : rr col j ≠ rr col g) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Bd col x y' l u a := by
  have k1 := I.k1
  have hja : (x a).2 < (x j).2 := by linarith [I.ax, hj.2.1.1]
  have fin : ∀ (_ : u - 3 * (palette col).card - 5 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ u + 1 / 2) (_ : 0 ≤ (x l).1 * (y' l).1)
      (_ : |(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → (u - 1 / 2 ≤ (x l).2 ∧ u - 1 / 2 ≤ (y' l).2) ∨
        ((y' l).2 = (x l).2 ∧ (x l).2 ≤ u - (palette col).card - 1 / 2 ∧ 2 / 5 ≤ |(y' l).1| ∧ |(y' l).1| ≤ |(x l).1|)), Bd col x y' l u a :=
    fun h1 h2 h3 => ⟨I.al, I.ax, by rw [hy a I.al]; exact I.ay, I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, h1, h2, h3⟩
  -- near the middle column the leader is high
  have high : |(x l).1| ≤ 2 / 5 → u - 1 / 2 ≤ (x l).2 := fun hx => by
    rcases I.hh (.inl hx) with ⟨p, -⟩ | ⟨-, p2, p3, -⟩
    · exact p
    exfalso
    rw [hyl] at p3
    refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      exact ⟨by rw [offs_mid]; exact le_antisymm hx p3, rfl⟩
    · linarith [(I.fx g ((foll_iff C.ho C.hn C.hc C.hl).1 hg)).1]
  have near : (x l).1 ≠ 0 → Snd col x l → |(x l).1| ≤ 1 / 3 := fun h0 h => by
    obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
    exact (C.ray hq t0 t1 ht).2.2.2
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨hS, hD⟩
  · linarith [h1 a I.al, h1 j hj.1.1]
  · refine fin ⟨?_, K.le.trans I.xl.2⟩ ?_ fun hp => ?_
    · have := K.ge (u - (palette col).card - 1 / 2) (fun j hj => (I.fx j hj).1) (by linarith [I.xl.1])
      linarith
    · by_cases h0 : (x l).1 = 0
      · rw [h0, zero_mul]
      · exact (K.out h0).side.le
    by_cases hx : |(x l).1| ≤ 2 / 5
    · left
      have p := high hx
      refine ⟨p, ?_⟩
      rcases hx.lt_or_eq with hlt | heq
      · by_contra hlt'
        have := K.dn hlt (by linarith [not_le.1 hlt']) a I.al
        linarith [I.ax]
      · have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at heq; norm_num at heq
        rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
        · exact absurd ((K.out h0).far heq.ge) (not_le.2 h)
        · rw [h]; exact p
        · rw [h]; exact p
    · rw [not_le] at hx
      have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at hx; norm_num at hx
      have hz := hp.resolve_left (not_le.2 hx)
      have hfa := (K.out h0).far hx.le
      obtain ⟨β, s, w, t, -, -, hw, ⟨e1, e2⟩, -, hB⟩ := SevenOddExact.breaks_home C (fun h => by linarith [near h0 h]) hW
        (fun H h => by linarith [h.1 a (C.inn I.al), h.1 j (C.inn hj.1.1)]) hT
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
      · exact absurd h hx.ne'
      · exact .inr ⟨by rw [e2, ht]; ring, by linarith [hw a I.al, I.ax], hfa, hz.trans hx.le⟩
      · exact absurd h.1 (not_lt.2 hx.le)
      · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith
  · have p : u - 1 / 2 ≤ (x l).2 := by
      by_cases h0 : (x l).1 = 0
      · exact high (by rw [h0, abs_zero]; norm_num)
      · exact high (by linarith [near h0 hS])
    have fin' : (u - 1 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ u + 1 / 2) → 0 ≤ (x l).1 * (y' l).1 → Bd col x y' l u a := fun h1 h2 =>
      fin ⟨by linarith, h1.2⟩ h2 fun _ => .inl ⟨p, h1.1⟩
    rcases hD with h | ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · exact fin' (by rw [h]; exact ⟨p, I.xl.2⟩) (by rw [h]; exact mul_self_nonneg _)
    · exact (band_pat hj hg hr hP hj.1.1 hg.1.1).elim
    have hΞ := band_gd hj hg hr (hG j hj.1.1) (hG g hg.1.1)
    have v1 : u ≤ Ξ := by rw [hΞ]; exact hj.2.1.1
    have v2 : Ξ ≤ u + 1 / 2 := by rw [hΞ]; exact hj.2.1.2
    have mixy : ∀ {A B : ℝ}, u - 1 / 2 ≤ A ∧ A ≤ u + 1 / 2 → u - 1 / 2 ≤ B ∧ B ≤ u + 1 / 2 → u - 1 / 2 ≤ A + β * (B - A) ∧ A + β * (B - A) ≤ u + 1 / 2 := by
      rintro A B ⟨a1, a2⟩ ⟨c1, c2⟩
      constructor
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 c1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 c2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2)]
    have sg : ∀ {q}, q ≠ l → u - 1 / 2 ≤ (signalFor col x 0 Ξ q).2 ∧ (signalFor col x 0 Ξ q).2 ≤ u + 1 / 2 := fun {q} hq => by
      obtain ⟨-, c2, c3, -, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
      constructor <;> linarith
    rcases h with ⟨h0, -, q, hq, h⟩ | ⟨-, q, hq, s, s0, p1, h⟩ | ⟨-, h⟩
    · have e2 : (y' l).2 = Ξ + β * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [h]; rfl
      exact fin' (by rw [e2]; exact mixy ⟨by linarith, v2⟩ (sg hq)) (by rw [h0, zero_mul])
    · have e1 : (y' l).1 = (x l).1 + β * ((signalFor col x 0 Ξ q).1 - (x l).1) := by rw [h]; rfl
      have e2 : (y' l).2 = (x l).2 + β * ((signalFor col x 0 Ξ q).2 - (x l).2) := by rw [h]; rfl
      have e3 : (x l).1 = s * (signalFor col x 0 Ξ q).1 := by rw [p1]; unfold onWay; simp only; ring
      refine fin' (by rw [e2]; exact mixy ⟨p, I.xl.2⟩ (sg hq)) ?_
      have h3 : 0 ≤ (x l).1 * (signalFor col x 0 Ξ q).1 := by rw [e3, mul_assoc]; exact mul_nonneg s0.le (mul_self_nonneg _)
      rw [e1]; nlinarith [mul_nonneg b0 h3, mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (x l).1)]
    · have e1 : (y' l).1 = (x l).1 + β * (0 - (x l).1) := by rw [h]; rfl
      have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h]; rfl
      refine fin' (by rw [e2]; exact mixy ⟨p, I.xl.2⟩ ⟨by linarith, v2⟩) ?_
      rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (x l).1)]

omit I in
/-- **The new target of a follower, while two others of different ranks are in the band**: none, or a call to a row for the level at which these two are. -/
theorem call (hj : InB x y l a u j) (hg : InB x y l a u g) (hr : rr col j ≠ rr col g) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hij : i ≠ j)
    (hig : i ≠ g) (hρ : 0 < ρ) (hT : Turn col x i ρ z) :
    z = x i ∨ ∃ k : ℕ, k ≤ (palette col).card ∧ (x j).2 - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = (x j).2 - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2) := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  rcases goal C hi hW hT hz with ⟨-, M, k, -, -, hP, -⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · exact (band_pat hj hg hr hP ⟨hj.1.1, hij.symm⟩ ⟨hg.1.1, hig.symm⟩).elim
  obtain ⟨Ξ', k', p1, p2, p3, hG, -, -, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
  subst ek
  have eΞ : Ξ = Ξ' := by
    have := congrArg Prod.snd (hs.symm.trans p3)
    unfold sig at this; simp only at this; linarith
  subst eΞ
  have hΞ := band_gd hj hg hr (hG j hj.1.1 hij.symm) (hG g hg.1.1 hig.symm)
  unfold row at z2 hd
  have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  refine ⟨k, k2, by rw [← hΞ]; linarith, hlt, hd.imp (fun h => by rw [← hΞ]; linarith) fun h => ?_⟩
  have : ρ ≤ |z.2 - (x i).2| := (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rwa [abs_of_neg (by linarith), neg_sub] at this

/-- **When `a` itself is below its right row, no other follower gets a new target.** -/
theorem quiet (hj : InB x y l a u j) (hg : InB x y l a u g) (hr : rr col j ≠ rr col g) (hx : (x a).2 < u - rr col a - 1 / 2)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hia : i ≠ a) (hT : Turn col x i ρ z) : z = x i := by
  by_contra hz
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  -- one of the two is not `i`
  obtain ⟨f, hf, hfi⟩ : ∃ f, InB x y l a u f ∧ f ≠ i := by
    by_cases h : j = i
    · exact ⟨g, hg, fun h' => hr (by rw [h, h'])⟩
    · exact ⟨j, hj, h⟩
  obtain ⟨hf0, ⟨f1, f2⟩, -⟩ := hf
  have rf := rr_one col f
  rcases goal C hi hW hT hz with ⟨-, M, k, -, -, hP, -⟩ | ⟨h0, -⟩
  · have p1 := hP.1 f ⟨hf0.1, hfi⟩
    have p2 := hP.1 a ⟨I.al, hia.symm⟩
    linarith [p1.2, p2.1]
  · obtain ⟨Ξ, k, -, -, -, hG, -⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    have g1 := hG f hf0.1 hfi
    have g2 := hG a I.al hia.symm
    have ra := rr_one col a
    simp only [Gd, row_eq] at g1 g2
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> linarith

omit C in
/-- A follower gets a target between the lowest row and its place; for `a` it is still below its right row. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : u - (palette col).card - 1 / 2 ≤ (y' i).2) (h2 : (y' i).2 ≤ (x i).2)
    (h3 : i = a → (y' i).2 < u - rr col a - 1 / 2) : Bd col x y' l u a := by
  have hl := hy l hi.symm
  refine ⟨I.al, I.ax, ?_, I.fx, fun f hf => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.sd, by rw [hl]; exact I.hh⟩
  · by_cases h : a = i
    · rw [h]; have := h3 h.symm; rwa [h] at this
    · rw [hy a h]; exact I.ay
  · by_cases h : f = i
    · rw [h]; exact ⟨h1, h2.trans (I.fx i hi).2⟩
    · rw [hy f h]; exact I.fy f hf

end Bd

/-- **Three colours or more**: if all followers but `a` are in the band, then two of them have different ranks, also without any one follower `i`. -/
theorem two_ranks_left (C : Fix col x y e l) (hκ : 3 ≤ (palette col).card) (i : Fin n) (h : ∀ j, j ≠ l → j ≠ a → InB x y l a u j) :
    ∃ j g, j ≠ i ∧ g ≠ i ∧ InB x y l a u j ∧ InB x y l a u g ∧ rr col j ≠ rr col g := by
  obtain ⟨b, b1, b2, b3⟩ := SevenSpanOdd.fourth C.hn l a i
  by_contra hno
  push Not at hno
  have one : ∀ j, rr col j ≠ rr col b → j = l ∨ j = a ∨ j = i := fun j hj => by
    by_contra h'
    push Not at h'
    exact hj (hno j b h'.2.2 b3 (h j h'.1 h'.2.1) (h b b1 b2))
  -- two other ranks, with two robots each
  have two : ∀ k, 1 ≤ k → k ≤ (palette col).card → k ≠ rr col b → ∃ p q, p ≠ q ∧ rr col p = k ∧ rr col q = k := fun k k1 k2 _ => by
    obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) k1 k2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨q, q1, q2⟩ := C.tw p
    exact ⟨p, q, q1.symm, hk, by unfold rr; rw [q2]; exact hk⟩
  obtain ⟨k, k', hk, hk', hkk, k1, k2, k1', k2'⟩ : ∃ k k' : ℕ, k ≠ rr col b ∧ k' ≠ rr col b ∧ k ≠ k' ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧ 1 ≤ k' ∧
      k' ≤ (palette col).card := by
    by_cases h1 : rr col b = 1
    · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : rr col b = 2
      · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨p, q, hpq, rp, rq⟩ := two k k1 k2 hk
  obtain ⟨p', q', hpq', rp', rq'⟩ := two k' k1' k2' hk'
  have d1 : p ≠ p' := fun h => hkk (by rw [← rp, ← rp', h])
  have d2 : p ≠ q' := fun h => hkk (by rw [← rp, ← rq', h])
  have d3 : q ≠ p' := fun h => hkk (by rw [← rq, ← rp', h])
  have d4 : q ≠ q' := fun h => hkk (by rw [← rq, ← rq', h])
  have o1 := one p (by rw [rp]; exact hk)
  have o2 := one q (by rw [rq]; exact hk)
  have o3 := one p' (by rw [rp']; exact hk')
  have o4 := one q' (by rw [rq']; exact hk')
  have hs : ({p, q, p', q'} : Finset (Fin n)) ⊆ {l, a, i} := fun f hf => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  have c1 : ({p, q, p', q'} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, d1, d2]), Finset.card_insert_of_notMem (by simp [d3, d4]), Finset.card_insert_of_notMem (by simp [hpq']),
      Finset.card_singleton]
  have := Finset.card_le_card hs
  have := (Finset.card_le_three : ({l, a, i} : Finset (Fin n)).card ≤ 3)
  omega

/-- **All followers are on their right rows, the leader rests at a place of a service and does not have the last rank**, and every target is between the lowest row and
the right row: the state is `Dp` or `Sl`. -/
theorem rows_handled {v : ℝ} (C : Fix col x y e l) (hS : Srv col x l v) (hyl : y l = x l) (hl : rr col l < (palette col).card)
    (hx : ∀ j, j ≠ l → (x j).2 = rowOf col v j) (hy : ∀ j, j ≠ l → row v (palette col).card ≤ (y j).2 ∧ (y j).2 ≤ rowOf col v j) :
    ∃ b, (∃ a, Dp col x y l v b a) ∨ Sl col x y l v b := by
  obtain ⟨b, hb, rb⟩ := has_low C
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := hS
  obtain ⟨-, r1, r2, -⟩ := C.ray hq t0 t1 ht
  have rb' : ((rr col b : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast rb
  have b1 := rr_one col b
  have rk : ∀ j, ((rr col j : ℕ) : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast rk_le _ _
  simp only [row_eq] at hx hy
  have hy' : ∀ j, j ≠ l → v - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    have := hy j hj
    unfold row at this
    exact ⟨by linarith [this.1], this.2⟩
  have tl : tilt y b (v - (palette col).card + 2) l = y l := tilt_ne hb.symm
  have F : Fs col x y l v b := by
    refine ⟨⟨hb, rb, hl, fun j j1 j2 => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ⟨by linarith, r2⟩, by rw [tl, hyl]; exact ⟨by linarith, r2⟩, fun _ => .inl ?_,
      .inl ?_⟩, by linarith [(hy' b hb).1], (hy' b hb).2⟩
    · have hjb : j ≠ b := fun h => by rw [h] at j2; omega
      have h1 := hy' j j1
      have h2 := hx j j1
      rw [j2] at h1 h2
      rw [tilt_ne hjb]
      exact ⟨Prod.ext (C.yx j1) (by linarith [h1.1, h1.2]), h2⟩
    · rw [hx j hj]; exact ⟨by linarith [rk j], le_rfl⟩
    · by_cases h : j = b
      · rw [h, tilt_self]; simp only; constructor <;> linarith
      · rw [tilt_ne h]; exact ⟨by linarith [(hy' j hj).1], (hy' j hj).2⟩
    · rw [tilt_self]; simp only; linarith
    · rw [tl, hyl]; constructor <;> linarith
    · unfold SevenOddExact.Go
      rw [tl, hyl]
      by_cases h0 : (x l).1 = 0
      · exact .inr ⟨h0, .inr le_rfl⟩
      · exact .inl ⟨h0, Out.self h0⟩
  by_cases hd : ∃ a, a ≠ l ∧ (y a).2 < v - rr col a - 3 / 4
  · obtain ⟨a, h1, h2⟩ := hd
    exact ⟨b, .inl ⟨a, F, h1, h2⟩⟩
  · push Not at hd
    exact ⟨b, .inr ⟨F, fun j hj => ⟨by rw [hx j hj]; linarith, hd j hj⟩, fun _ => .inl (by rw [hyl])⟩⟩

/-- **From the places of a service to `Bd`**: the leader rests or goes outwards at its height, `a` is not above its right row and its target is more than `1/10` below. -/
theorem bd_of {v : ℝ} (C : Fix col x y e l) (hS : Srv col x l v) (hyl : (y l).2 = (x l).2 ∧ 0 ≤ (x l).1 * (y l).1) (hal : a ≠ l) (hx : (x a).2 ≤ rowOf col v a)
    (hya : (y a).2 < rowOf col v a - 1 / 10) (hy : ∀ j, j ≠ l → row v (palette col).card - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ v + 2 / 5) :
    Bd col x y l (v - 1 / 10) a := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hS
  obtain ⟨-, r1, r2, -⟩ := C.ray hq t0 t1 ht
  have ra := rr_one col a
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rw [row_eq] at hx hya
  unfold row at hy
  refine ⟨hal, by linarith, by linarith, fun j hj => ?_, fun j hj => ⟨by linarith [(hy j hj).1], by linarith [(hy j hj).2]⟩, ⟨by linarith, by linarith⟩,
    by rw [hyl.1]; constructor <;> linarith, hyl.2, fun _ => .inl (by rw [hyl.1]; constructor <;> linarith)⟩
  have h1 := rr_one col j
  have h2 : ((rr col j : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have h3 := row_eq col v j
  rcases hall j hj with h | h | ⟨h, h', -⟩
  · rw [h]; constructor <;> linarith
  · rw [h, h3]; constructor <;> linarith
  · rw [h3] at h; constructor <;> linarith

end states

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held Entry rests_of_units near_of_close)
open SevenOddShort (count)
open SevenOddFresh (LooseMany)
open SevenOddMany (LeftMany LooseLast many_iff soon_or_left)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c u v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i j g a : Fin w.1.n} {s T t t₁ : ℕ}

/-- The state at time `t` is `Bd`. -/
abbrev BdAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c u : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop := Bd w.1.col (plc r α c t) (tgt r α c t) l u a

/-- The follower `j` is in the band at time `t`. -/
abbrev InAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c u : ℝ) (l a : Fin w.1.n) (t : ℕ) (j : Fin w.1.n) : Prop :=
  InB (plc r α c t) (tgt r α c t) l a u j

/-- **The follower `a` has passed its right row**, and two followers of different ranks are in the band. -/
structure SkAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c u : ℝ) (l a j g : Fin w.1.n) (t : ℕ) : Prop where
  b : BdAt r α c u l a t
  x : (plc r α c t a).2 < u - rr w.1.col a - 1 / 2
  hj : InAt r α c u l a t j
  hg : InAt r α c u l a t g
  hr : rr w.1.col j ≠ rr w.1.col g

/-- **One event when `a` has passed its row**: the state stays, and only `a` can get a new target, which is lower. -/
theorem sk_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : SkAt r α c u l a j g t) : SkAt r α c u l a j g (t + 1) ∧ ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
      (i = a ∧ ∃ k : ℕ, k ≤ (palette w.1.col).card ∧ (plc r α c t j).2 - k - 1 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 < (tgt r α c t i).2 ∧
        ((tgt r α c (t + 1) i).2 = (plc r α c t j).2 - k - 1 / 2 ∨ δ / α ≤ (tgt r α c t i).2 - (tgt r α c (t + 1) i).2)) := by
  obtain ⟨B, hx, hj, hg, hr⟩ := I
  have C := G.fix ht
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · refine ⟨⟨?_, SevenOddServed.mv_lt h3 hx B.ay, ?_, ?_, hr⟩, fun i _ => .inl (by rw [h1])⟩
    · unfold BdAt; rw [h1]; exact B.move h3
    · unfold InAt; rw [h1]; exact hj.move h3
    · unfold InAt; rw [h1]; exact hg.move h3
  by_cases hi : i = l
  · subst hi
    refine ⟨⟨?_, by rw [h3]; exact hx, ?_, ?_, hr⟩, fun f hf => .inl (h4 f hf)⟩
    · unfold BdAt; rw [h3]; exact B.lead C hj hg hr hW h1 h4 hT
    · unfold InAt; rw [h3]; exact hj.keep (h4 _ hj.1.1)
    · unfold InAt; rw [h3]; exact hg.keep (h4 _ hg.1.1)
  by_cases hia : i = a
  swap
  · have hz := (B.quiet C hj hg hr hx hW hi hia hT).trans h1.symm
    have hy : tgt r α c (t + 1) = tgt r α c t := funext fun f => by
      by_cases h : f = i
      · rw [h]; exact hz
      · exact h4 f h
    refine ⟨⟨?_, by rw [h3]; exact hx, ?_, ?_, hr⟩, fun f _ => .inl (by rw [hy])⟩
    · unfold BdAt; rw [h3, hy]; exact B
    · unfold InAt; rw [h3, hy]; exact hj
    · unfold InAt; rw [h3, hy]; exact hg
  subst hia
  have key := Bd.call C hj hg hr hW hi hj.1.2.symm hg.1.2.symm hρ hT
  have b1 : u - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
    rcases key with h | ⟨k, k2, z1, z2, -⟩
    · rw [h]; exact ⟨(B.fx i hi).1, le_rfl⟩
    · have : ((k : ℕ) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
      exact ⟨by linarith [hj.2.1.1], z2.le⟩
  refine ⟨⟨?_, by rw [h3]; exact hx, ?_, ?_, hr⟩, fun f hf => ?_⟩
  · unfold BdAt; rw [h3]; exact B.put hi h4 b1.1 b1.2 fun _ => b1.2.trans_lt hx
  · unfold InAt; rw [h3]; exact hj.keep (h4 _ hj.1.2)
  · unfold InAt; rw [h3]; exact hg.keep (h4 _ hg.1.2)
  by_cases hfi : f = i
  · subst hfi
    rw [h1]
    exact key.imp id fun h => ⟨rfl, h⟩
  · exact .inl (h4 f hfi)

/-- A state `Bd` of a start that is not over soon is not at rest and no complete break. -/
theorem goes_of (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hα : 0 < α) (hv : u ≤ v ∧ v ≤ u + 1 / 2) (hno : ¬ Soon r α c (v * α) s T) (h1 : s ≤ t)
    (h3 : t ≤ T) (B : BdAt r α c u l a t) : tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have k0 := B.k1
  have hN : NearRow r α (v * α) t := near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, u - 3 * (palette w.1.col).card - 5 / 2 ≤ z ∧ z ≤ u + 1 / 2 → |z - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 :=
      fun h => abs_le.2 ⟨by linarith [h.1, hv.2], by linarith [h.2, hv.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key B.xl, key B.yl⟩
    · have a1 := B.fx i hi
      have a3 := B.fy i hi
      exact ⟨key ⟨by linarith [a1.1], a1.2⟩, key ⟨by linarith [a3.1], a3.2⟩⟩
  exact ⟨fun h => hno ⟨t, h1, h3, .inr (rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h3, .inl (.inr (.inl (B.settled C h))), hN⟩⟩

/-- **When `a` has passed its right row and two followers of different ranks are in the band, the start is over or all robots rest** within `1 + 2 (n cap + 1)` epochs,
near the level: any rank of the leader, any number of pending robots. -/
theorem sunk_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hv : u ≤ v ∧ v ≤ u + 1 / 2) (I : SkAt r α c u l a j g s)
    (hE : r.EpochsBetween (1 + 2 * (w.1.n * cap (δ / α) + 1)) s T) : Soon r α c (v * α) s T := by
  by_contra hno
  have hα := (G.stay s le_rfl).1
  have hρ : 0 < δ / α := div_pos G.pos hα
  have H : ∀ {t}, s ≤ t → t ≤ T → SkAt r α c u l a j g t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h3 S => goes_of (G.fix h1) hα hv hno h1 h3 S.b
  have at_ : ∀ {t}, s ≤ t → t ≤ T → SkAt r α c u l a j g t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih => exact fun h3 => (sk_step G h1 (H h1 (by omega) (ih (by omega))).2 (ih (by omega))).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h3 : t ≤ T) => (sk_step G h1 (H h1 h3 (at_ h1 h3)).2 (at_ h1 h3)).2
  obtain ⟨q, e1, e2⟩ := epochs_add 1 hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  -- one epoch: `j` has landed, for ever
  obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
  have hja : j ≠ a := I.hj.1.2
  have hjl : j ≠ l := I.hj.1.1
  have rest : ∀ {t}, p ≤ t → t ≤ T → tgt r α c t j = plc r α c t j ∧ plc r α c t j = plc r α c p j := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨(look_turn G.pos G.adm G.n5 G.two (G.stay p p1) p3).1, rfl⟩
    | succ t h1 ih =>
      intro h3
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hy := (st (t := t) (by omega) (by omega) j hjl).resolve_right fun h => hja h.1
      have hx : plc r α c (t + 1) j = plc r α c t j := by
        rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨-, h⟩ | ⟨-, -, h, -⟩
        · exact h.fix i1
        · rw [h]
      exact ⟨by rw [hy, hx, i1], hx.trans i2⟩
  set X := (plc r α c p j).2 with hX
  have G' : Going r α c v e l (fun j => j ≠ l) q T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (by omega), (G.fix (by omega)).hl, G.crew, fun t t1 t2 B => G.goes t (by omega) t2 B⟩
  have J := at_ (t := q) (by omega) l2
  refine count G' (fun t t1 t2 => (H (by omega) t2 (at_ (by omega) t2)).1) (fun i => if i = a then dg (δ / α) X (palette w.1.col).card else fun _ => 0)
    (fun t t1 t2 i hi => ?_) (w.1.n * cap (δ / α)) q le_rfl ?_ e2
  · rcases st (t := t) (by omega) t2.le i hi with h | ⟨rfl, k, k2, z1, z2, z3⟩
    · exact .inl h
    · right
      rw [(rest (t := t) (by omega) t2.le).2] at z1 z3
      simp only [ite_true]
      exact dg_lt hρ k2 (by linarith) z2 (z3.imp (fun h => by linarith) id)
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_right I.b.al, ite_eq_left rfl]
      have h1 := J.b.ay
      have h3 := rr_one w.1.col a
      have h4 : u ≤ X := by have := J.hj.2.1.1; rwa [(rest (t := q) (by omega) l2).2] at this
      exact dg_le hρ (two_colours_le w) ((rk_pos (mem_palette w.1.col a)).trans (rk_le _ _)) (by linarith)
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **The band is used up**: at some time `t' ≥ t`, before the next *Look* of `a`, all followers in the band have one colour, one follower `i` left aside. -/
def Drain (r : SepERun (axesAt δ) program w.1 w.junk) (α c u : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ t', t ≤ t' ∧ (∀ p, t ≤ p → p < t' → ¬ r.Looks p a) ∧
    ∃ i, ∀ j g, InAt r α c u l a t' j → InAt r α c u l a t' g → j ≠ i → g ≠ i → rr w.1.col j = rr w.1.col g

/-- **From the state `Bd`**, any rank of the leader, any number of pending robots: within `2 + 2 (n cap + 1)` epochs the start is over or all robots rest, near the
level, if the band is not used up before `a` looks. -/
theorem band_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hv : u ≤ v ∧ v ≤ u + 1 / 2) (I : BdAt r α c u l a s) (hD : ¬ Drain r α c u l a s)
    (hE : r.EpochsBetween (2 + 2 * (w.1.n * cap (δ / α) + 1)) s T) : Soon r α c (v * α) s T := by
  by_contra hno
  have hα := (G.stay s le_rfl).1
  have hρ : 0 < δ / α := div_pos G.pos hα
  obtain ⟨q, e1, e2⟩ := epochs_add 1 (b := 1 + 2 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by omega))
  have l2 := epochs_le e2
  have ex : ∃ b, s ≤ b ∧ r.Looks b a := by
    obtain ⟨b, b1, -, b3⟩ := looks_in e1 a; exact ⟨b, b1, b3⟩
  obtain ⟨b1, b3⟩ := Nat.find_spec ex
  have b2 : Nat.find ex < q := by
    obtain ⟨b, h1, h2, h3⟩ := looks_in e1 a
    exact (Nat.find_min' ex ⟨h1, h3⟩).trans_lt h2
  have b4 : ∀ p, s ≤ p → p < Nat.find ex → ¬ r.Looks p a := fun p p1 p2 h => Nat.find_min ex p2 ⟨p1, h⟩
  generalize Nat.find ex = b at b1 b2 b3 b4
  have two : ∀ {t}, s ≤ t → t ≤ b → ∀ i, ∃ j g, InAt r α c u l a t j ∧ InAt r α c u l a t g ∧ j ≠ i ∧ g ≠ i ∧ rr w.1.col j ≠ rr w.1.col g := fun {t} t1 t2 i => by
    by_contra h
    push Not at h
    exact hD ⟨t, t1, fun p p1 p2 => b4 p p1 (by omega), i, h⟩
  -- `a` never lands in the state `Bd`: the state after that ends in time
  have fly : ∀ {t}, s ≤ t → t ≤ b → BdAt r α c u l a t → tgt r α c t a ≠ plc r α c t a := fun {t} t1 t2 B h => by
    obtain ⟨j, g, hj, hg, -, -, hr⟩ := two t1 t2 l
    have G' : Going r α c v e l (fun j => j ≠ l) t T :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix t1).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
    obtain ⟨p, p1, p2, h'⟩ := sunk_soon G' hv ⟨B, by rw [← h]; exact B.ay, hj, hg, hr⟩ (epochs_earlier (by omega) e2)
    exact hno ⟨p, by omega, p2, h'⟩
  have at_ : ∀ {t}, s ≤ t → t ≤ b → BdAt r α c u l a t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih =>
      intro h3
      have B := ih (by omega)
      have C := G.fix h1
      have hW := (goes_of C hα hv hno h1 (by omega) B).2
      rcases event G.pos G.adm G.n5 G.two (G.stay t h1) with ⟨h5, h6⟩ | ⟨i, h5, h6, h7, hT⟩
      · unfold BdAt; rw [h5]; exact B.move h6
      obtain ⟨j, g, hj, hg, hji, hgi, hr⟩ := two h1 (by omega) i
      unfold BdAt
      rw [h6]
      by_cases hi : i = l
      · subst hi; exact B.lead C hj hg hr hW h5 h7 hT
      have hia : i ≠ a := fun h => fly h1 (by omega) B (by rw [← h]; exact h5)
      rcases Bd.call C hj hg hr hW hi hji.symm hgi.symm hρ hT with h | ⟨k, k2, z1, z2, -⟩
      · exact B.put hi h7 (by rw [h]; exact (B.fx i hi).1) (by rw [h]) fun h => absurd h hia
      · have : ((k : ℕ) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
        exact B.put hi h7 (by linarith [hj.2.1.1]) z2.le fun h => absurd h hia
  exact fly b1 le_rfl (at_ b1 le_rfl) (look_turn G.pos G.adm G.n5 G.two (G.stay b b1) b3).1

/-- A run in a frame that is not over soon satisfies `Going`. -/
theorem going_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hno : ¬ Soon r α c (v * α) s T) :
    ∃ e, Going r α c v e l (fun j => j ≠ l) s T := by
  obtain ⟨hα, e, he⟩ := id hFr
  have st : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (st t t1) hl⟩
  refine ⟨e, hδ, hr, hn, ho, h2, st, hl, SevenOddPending.crew_all hn h2 w.2.2.2 l, fun t t1 t2 B => ?_⟩
  have hN : NearRow r α (v * α) t := near_of_close (c := c) hα B.close
  exact ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl (B.settled (fx t t1) h))), hN⟩⟩

/-- **Item (1) when all followers are on their right rows**: the leader rests at a place of a service and does not have the last rank; any number of followers is pending,
with targets between the lowest row and their right rows.  Within `SevenOddEqual.time n (δ / α)` epochs the start is over or all robots rest. -/
theorem rows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hL : rr w.1.col l < (palette w.1.col).card) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : tgt r α c s l = plc r α c s l) (hx : ∀ j, j ≠ l → (plc r α c s j).2 = rowOf w.1.col v j)
    (hy : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ rowOf w.1.col v j)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  obtain ⟨hα, e, he⟩ := id hFr
  have C : Fix w.1.col (plc r α c s) (tgt r α c s) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩
  obtain ⟨b, I⟩ := rows_handled C hSr hyl hL hx hy
  exact soon_or_left hδ hr ho hn h2 hFr hl (fun h => h.2 ⟨v, b, I⟩) hE

/-- **Several pending followers with one old target far below, from the places of a service**, any rank of the leader, odd `n ≥ 5`: the leader rests or goes outwards at its
height; `a` is not above its right row, its target is more than `1/10` below it; all targets are between `1/10` below the lowest row and `2/5` above the level, so they can be above
the right rows.  Within `2 + 2 (n cap + 1)` epochs the start is over or all robots rest near the level, or the band `[v - 1/10, v + 2/5]` is used up before `a` looks. -/
theorem several (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1) (hal : a ≠ l)
    (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 10)
    (hy : ∀ j, j ≠ l → row v (palette w.1.col).card - 1 / 10 ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ v + 2 / 5)
    (hE : r.EpochsBetween (2 + 2 * (w.1.n * cap (δ / α) + 1)) s T) : Soon r α c (v * α) s T ∨ Drain r α c (v - 1 / 10) l a s := by
  by_contra hno
  push Not at hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl hno.1
  exact hno.1 (band_soon G ⟨by linarith, by linarith⟩ (bd_of (G.fix le_rfl) hSr hyl hal hx hya hy) hno.2 hE)

/-! ## What is left of `LooseMany` -/

/-- **The states that are left**: `LeftMany`; no follower has passed its right row with two followers of different ranks in the band; and from every state `Bd` the band is used up
before the follower with the far target looks. -/
def LeftSeveral (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  LeftMany r α c l t ∧ (∀ u a j g, ¬ SkAt r α c u l a j g t) ∧ ∀ u a, BdAt r α c u l a t → Drain r α c u l a t

/-- **From a state that is not `LeftSeveral`** the start is over or all robots rest within `SevenOddEqual.time n (δ / α)` epochs. -/
theorem soon_or_several (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : ¬ LeftSeveral r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  by_cases h1 : LeftMany r α c l s
  swap
  · exact soon_or_left hδ hr ho hn h2 hFr hl h1 hE
  have hE := epochs_fewer hE (SevenOddMany.time_mono w.1.n (div_pos hδ hFr.1))
  have hv : ∀ u : ℝ, u ≤ u ∧ u ≤ u + 1 / 2 := fun u => ⟨le_rfl, by linarith⟩
  by_contra hno
  push Not at hno
  refine H ⟨h1, fun u a j g I => ?_, fun u a B => ?_⟩
  · obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl (hno (u * α))
    exact hno _ (sunk_soon G (hv u) I (epochs_fewer hE (by unfold SevenOddMany.time; omega)))
  · by_contra hD
    obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl (hno (u * α))
    exact hno _ (band_soon G (hv u) B hD (epochs_fewer hE (by unfold SevenOddMany.time; omega)))

/-- **`LooseMany` only for runs that stay in the states `LeftSeveral`** (STATED ONLY). -/
def LooseSeveral : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → 3 ≤ (palette w.1.col).card →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → LeftSeveral r α c l t) → ∃ Y, Soon r α c Y s T

/-- **The reduction**: `LooseMany` holds if and only if `LooseSeveral` holds. -/
theorem several_iff : LooseMany ↔ LooseSeveral := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ => h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩
  rintro ⟨K, h⟩
  refine ⟨K + 252, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ ¬ LeftSeveral r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := soon_or_several hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  · push Not at hx
    obtain ⟨Y, q, q1, q2, h⟩ := h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC u e1 hx
    exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- `SevenOddMany.LooseLast` is the same statement. -/
theorem last_iff : LooseLast ↔ LooseSeveral := many_iff.symm.trans several_iff

/-- **Every odd team separates under our program, if `SevenOddFresh.LooseLeft` and `LooseSeveral` hold.** -/
theorem separates_of_several (h : SevenOddFresh.LooseLeft) (h' : LooseSeveral) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddFresh.separates_of_left h (several_iff.2 h')

end runs

end SevenOddSeveral

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
