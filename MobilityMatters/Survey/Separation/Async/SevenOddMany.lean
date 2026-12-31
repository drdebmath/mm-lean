module

public import MobilityMatters.Survey.Separation.Async.SevenOddFresh

/-!
# Seventh revision, odd teams, any number of colours: one pending follower when the leader does not have the last rank, and what is left of `LooseMany`

One wrong call is pending: a follower `a` has a target below its right row, all other robots rest, and the leader is at a place of a service.  For three colours or more only
`SevenOddExact.pending_low` was known: `a` has the last rank but one, its target is more than `1/4` below the row, and the leader does not have the last rank.

**Results.**

* `pending`: any odd `n ≥ 5`, two colours or more, the leader does **not** have the last rank, `a` has **any** rank, its target is anywhere below its right row and not below the lowest row.
  Within `time n (δ / α)` epochs the start is over or all robots rest, near the old row.  Here `time n ρ = 9 + 8 (n (⌊5 / (4 ρ)⌋ + 4) + 1)`.
* `fs_soon`: the same from the states `Dp` and `Sl`, in which **any number** of followers can be pending.
* `many_iff`: `SevenOddFresh.LooseMany` holds if and only if `LooseLast` holds.  `LooseLast` is `LooseMany` only for runs that stay in the states `LeftMany`.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision
(`RevisedSeven`), not the program of the paper.  The states, the counting argument and the numbers of epochs are ours and are not in the paper.

## Why

The leader does not have the last rank `κ`.  So at least two followers have it; they rest on the lowest row for ever, and they fix the level `v` of every view (`Fs`).  The state `SevenOddExact.Ws` asks
that the pending follower has the last rank but one.  But its lemmas on the level, the moves and the leader need only **some** follower `b` of this rank, and there always is one (`has_low`).
So `Fs` is `Ws` for `b`, with the target of `b` put on the lowest row (`SevenOddFresh.tilt`), and the pending follower can have any rank.

A follower of a middle rank is never sent above its right row.  Its new target is one of these (`Fs.turn`, `Sl.newt`):

* **a last signal**, while the leader is on the middle column.  A follower with the rank of the leader goes down, except when the leader is on the row of its own colour; there it goes up.  A
  follower of another rank goes up, as long as it is at most `1/4` below its row;
* **a call**, while the leader is beside this column.  A follower that is not above its right row can only be called for a later rank, so this is a wrong call.  The leader is then on a signal point that is
  not right for anybody, it goes outwards, and it has no good view any more (`Wr`, `Sl.wr_snd`, `Sl.wr_move`).

*No target more than `1/4` below its row* (`Sl`).  The leader comes at most once to the row of its colour on the middle column, since it does not go up there (`Sl.lead_le`, `Sl.low_move`).  So every follower
changes its direction at most twice: before the leader is on its row, while it is there, and after that; or before and after the first wrong call.  In each stretch `SevenOddShort.count` bounds the epochs
(`sl_short`).

*Some target more than `1/4` below its row* (`Dp`).  One epoch until this follower is there.  From then on nobody else gets a new target, and no view of the leader is good (`Fs.no_snd`, `Dp.only`).  Two epochs
until the leader is beside the middle column for ever.  Then this follower is only called down, and the new targets are counted once more (`dp_short`).

## Status

`Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  "A *Look*" is one with no complete break and `0 < ρ`.  `Going`: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or
more, a frame and a leader from `s` on, and no state `SevenOddHeld.Base` up to `T` is at rest or a complete break.

| statement | status | hypotheses |
|---|---|---|
| `has_low` | PROVED | `Fix` |
| `Fs.move`, `Fs.lead`, `Fs.foll`, `Fs.settled`, `Fs.turn`, `Fs.lead_col`, `Fs.brk` | PROVED | `Fs`, `Fix`; a move for `move`, a complete break for `settled`, else a *Look* (`lead`, `brk`: also for `ρ ≤ 0`), of a robot at rest for `lead`; leader on the middle column for `lead_col`; beside it and no good view for `brk` |
| `Fs.no_snd` | PROVED | `Fs`, `Fix`, the place of a follower `a` more than `1/4` below its row |
| `Dp.foll`, `Dp.only`, `Dp.exit` | PROVED | `Dp`, `Fix`, a *Look*; the place of `a` more than `1/4` below its row for `only`, `exit` |
| `Sl.newt` | PROVED | `Sl`, `Fix`, a *Look* of a follower, its new target at most `1/4` below its row |
| `Sl.move`, `Sl.lead`, `Sl.lead_le`, `Sl.bp_move`, `Sl.low_move`, `Sl.wr_snd`, `Sl.wr_move`, `Sl.wr_lead` | PROVED | `Sl`, `Fix` (not for `bp_move`); a move or a *Look*; the leader not above its row for `lead_le`, on it for `bp_move`; `Low` for `low_move`; `Wr` for the last three |
| `fs_of` | PROVED | `Fix`, `SevenOddPending.Pe` with `0 ≤ θ`, `Served`, the leader not of the last rank, a follower `b` of the last rank but one |
| `dp_short`, `sl_short` | PROVED | `Going`, `Dp` or `Sl` at `s`; no state `Fs` up to `T` is at rest or a complete break |
| `fs_soon` | PROVED | `Going`, `v ≤ ρ ≤ v + 1/4`, `Dp` or `Sl` at `s`, `3 + 8 (n cap + 1)` epochs from `s` |
| `pending` (item 1) | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, **the leader does not have the last rank**, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target below its right row, `time n (δ / α)` epochs from `s` |
| `soon_or_left` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads, not `LeftMany` at `s`, `SevenOddEqual.time n (δ / α)` epochs from `s` |
| `many_iff` (item 3) | PROVED | none |
| `separates_of_last` | PROVED (CONDITIONAL: `SevenOddFresh.LooseLeft`, `LooseLast`) | |
| `LooseLast` | STATED ONLY | |
| one pending follower, three colours or more, **the leader of the last rank** (item 2) | OPEN; searched, no proof attempt here | |
| `SevenOddFresh.LooseMany`, `LooseLeft`, `SevenOddExact.LooseAny` | OPEN | |

**The states left** (`LeftMany`).  Not `Handled`, that is, neither `Dp` nor `Sl` under any level, and one of these: all robots rest; the leader is at no place of a service; two robots are pending; only
the leader is; one follower is pending, with its target above its place, on or above its right row, or below the lowest row; or one follower is pending as in `pending`, but the leader has the last rank.

Limits.  "All robots rest" is said of one moment.  `LeftMany` is not claimed to be reached after an entry in each of its kinds, and nothing here says how long a run can stay in these states.  Even teams are
not treated.

## Search (evidence, not a proof)

A search came before the proof: the C++ port of the rules used for `SevenOddFresh` (long double, tolerance `1e-11`, **not exact arithmetic**; the least move `δ` is not enforced), from entry states, `n = 7` with
three colours, at most 300 steps, 150 CPU-seconds for each line.  In the last line most walks go on from stored states of earlier walks.  The columns count runs by the largest number of followers with a target below
their right row at a place of a service.  In every case with one such target it was more than `1/4` below.

| seed | runs | no service | none | one | two | three |
|---|---|---|---|---|---|---|
| 1 | 1424466 | 1224753 | 199679 | 34 | 0 | 0 |
| 2 | 1420015 | 1221609 | 198373 | 33 | 0 | 0 |
| 3, with stored states | 873346 | 814651 | 56459 | 2188 | 48 | 0 |

In the 67 runs of seeds 1 and 2 with such a follower, the leader had the last rank in 26, the colour of this follower in 20, and another colour in 21.  All 67 ended, over or at rest, at most 3 completed epochs after the
service; in all of them another follower was pending too, so none was in the state of `pending` at its first such service.  With stored states the longest took 6 epochs, and 54 runs were cut off at 300
steps; they are not decided.

Import closure: 128 library modules.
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

namespace SevenOddMany

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd nat_near)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix rad lead_see out_step rad_ge rad_eq)
open SevenOddPending (Pe Served top_rank)
open SevenOddExact (Go Hm Ws)
open SevenOddShort (goal ends dnc upc cap dnc_lt upc_lt dnc_le upc_le)
open SevenOddFresh (tilt tilt_ne tilt_self tilt_fix)

/-! ## A frame whose followers of the last rank rest, with any number of pending followers -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b : Fin n} {z : ℝ × ℝ} {v ρ : ℝ}

/-- **The leader does not have the last rank, and the followers of this rank rest on the lowest row**; any number of other followers can be pending, with places and
targets not above their right rows.  It is the state `SevenOddExact.Ws` for a follower `b` of the last rank but one, with the target of `b` put on the lowest row. -/
structure Fs (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (b : Fin n) : Prop where
  w : Ws col x (tilt y b (v - (palette col).card + 2)) l v b
  yb : v - (palette col).card - 3 / 4 ≤ (y b).2 ∧ (y b).2 ≤ v - rr col b - 1 / 2

theorem rank_eq {M p : ℝ} {k k' : ℕ} (h : M - k - 1 / 4 ≤ p ∧ p ≤ M - k) (h' : M - k' - 1 / 4 ≤ p ∧ p ≤ M - k') : k = k' :=
  nat_near (by linarith [h.1, h.2, h'.1, h'.2]) (by linarith [h.1, h.2, h'.1, h'.2])

/-- A follower of the last rank but one. -/
theorem has_low (C : Fix col x y e l) : ∃ b, b ≠ l ∧ rr col b + 1 = (palette col).card := by
  have hc : 1 < (palette col).card := by
    obtain ⟨i, j, hij⟩ := C.h2
    exact Finset.one_lt_card.2 ⟨_, mem_palette col i, _, mem_palette col j, hij⟩
  obtain ⟨c, hcm, hk⟩ := SevenManyLooks.rk_onto (palette col) (k := (palette col).card - 1) (by omega) (by omega)
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hcm
  by_cases h : g = l
  · obtain ⟨g', h1, h3⟩ := C.tw g
    refine ⟨g', fun h' => h1 (h'.trans h.symm), ?_⟩
    unfold rr; rw [h3, hk]; omega
  · exact ⟨g, h, by unfold rr; rw [hk]; omega⟩

namespace Fs

variable (I : Fs col x y l v b) (C : Fix col x y e l)
include I

theorem tl : tilt y b (v - (palette col).card + 2) l = y l := tilt_ne I.w.al.symm

theorem rl : ((rr col l : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast I.w.rl

theorem fy (hj : j ≠ l) : v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := by
  by_cases h : j = b
  · rw [h]; exact I.yb
  · have := I.w.fy j hj
    rwa [tilt_ne h] at this

theorem dn (hj : j ≠ l) (rj : rr col j = (palette col).card) : y j = x j ∧ (x j).2 = v - (palette col).card - 1 / 2 := by
  have hja : j ≠ b := fun h => by have := I.w.ra; rw [← h, rj] at this; omega
  have := I.w.dn j hj rj
  rwa [tilt_ne hja] at this

theorem yl : v - 3 * (palette col).card - 11 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v := by have := I.w.yl; rwa [I.tl] at this

theorem ld : Go x y l ∨ Hm col x y l v := by
  have := I.w.ld
  unfold Go Hm at this ⊢
  rwa [I.tl] at this

include C

omit I in
theorem ray_hm (h : Hm col x y l v) : v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2 := by
  obtain ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ := h
  exact ⟨(C.ray hq (t0.trans t1) t2 p1).2.1, (C.ray hq t0 (t1.trans t2) p2).2.1⟩

/-- A follower with a new target. -/
theorem put (C' : Fix col x y' e l) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (h1 : v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2) (h3 : rr col i = (palette col).card → y' i = x i) :
    Fs col x y' l v b := by
  by_cases hib : i = b
  · subst hib
    have : tilt y' i (v - (palette col).card + 2) = tilt y i (v - (palette col).card + 2) := funext fun j => by
      by_cases h : j = i
      · rw [h, tilt_self, tilt_self, C'.yx hi, C.yx hi]
      · rw [tilt_ne h, tilt_ne h, hy j h]
    exact ⟨by rw [this]; exact I.w, h1⟩
  · refine ⟨I.w.put hi (fun j hj => ?_) (by rw [tilt_ne hib]; exact h1) (fun h => absurd h hib) fun h => by rw [tilt_ne hib]; exact h3 h,
      by rw [hy b (Ne.symm hib)]; exact I.yb⟩
    by_cases h : j = b
    · rw [h, tilt_self, tilt_self, hy b (Ne.symm hib)]
    · rw [tilt_ne h, tilt_ne h, hy j hj]

/-- **A move.** -/
theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Fs col x' y l v b := by
  have hal := I.w.al
  set x₁ : Fin n → ℝ × ℝ := Function.update x' b (x b) with hx₁
  have u1 : ∀ {j}, j ≠ b → x₁ j = x' j := fun h => Function.update_of_ne h _ _
  have u2 : x₁ b = x b := Function.update_self _ _ _
  have H₁ : Mv x (tilt y b (v - (palette col).card + 2)) x₁ := fun j => by
    by_cases h : j = b
    · rw [h, u2]; exact ⟨0, le_rfl, zero_le_one, by unfold partWay; simp⟩
    · rw [u1 h, tilt_ne h]; exact H j
  have C₁ : Fix col x₁ (tilt y b (v - (palette col).card + 2)) e l := by
    refine ⟨C.ho, C.hn, C.h2, C.tw, fun j => ?_, (tilt_fix C).hy, ?_⟩
    · by_cases h : j = b
      · rw [h, u2]; exact C.hc b
      · rw [u1 h]; exact C'.hc j
    · have := C'.hl
      unfold Leads at this ⊢
      rw [u1 hal.symm]; exact this
  have W := I.w.move (tilt_fix C) H₁ C₁
  have el : x₁ l = x' l := u1 hal.symm
  refine ⟨⟨hal, W.ra, W.rl, fun j j1 j2 => ?_, fun j hj => ?_, W.fy, W.ya, by rw [← el]; exact W.xl, W.yl, by rw [← el]; exact W.hh, ?_⟩, I.yb⟩
  · have hja : j ≠ b := fun h => by have := W.ra; rw [← h, j2] at this; omega
    have := W.dn j j1 j2
    rwa [u1 hja] at this
  · by_cases h : j = b
    · have h1 := I.w.fx b hal
      rw [h]; exact ⟨H.ge h1.1 I.yb.1, H.le h1.2 I.yb.2⟩
    · have := W.fx j hj
      rwa [u1 h] at this
  · have sg : ∀ {q}, q ≠ l → signalFor col x₁ 0 v q = signalFor col x' 0 v q := fun hq => by
      unfold signalFor; rw [C₁.same (e := e) (y' := y) C' hq]
    rcases W.ld with (⟨h0, o⟩ | h) | ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩
    · rw [el] at h0 o
      exact .inl (.inl ⟨h0, o.mono fun j hj => hj.elim⟩)
    · rw [el] at h; exact .inl (.inr h)
    · rw [sg hq] at p1 p2; rw [el] at p1
      exact .inr ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Fs col x y' l v b := by
  have hal := I.w.al
  have e2 : tilt y' b (v - (palette col).card + 2) l = y' l := tilt_ne hal.symm
  have hy₀ : ∀ j, j ≠ l → tilt y' b (v - (palette col).card + 2) j = tilt y b (v - (palette col).card + 2) j := fun j hj => by
    by_cases h : j = b
    · rw [h, tilt_self, tilt_self, hy b hal]
    · rw [tilt_ne h, tilt_ne h, hy j hj]
  refine ⟨?_, by rw [hy b hal]; exact I.yb⟩
  by_cases h0 : (x l).1 = 0
  · refine I.w.mid_step (tilt_fix C) hy₀ h0 ?_
    rw [e2]
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  · exact (I.w.off_step (ρ := ρ) (tilt_fix C) hW (by rw [I.tl]; exact hyl) hy₀ h0 (by rw [e2]; exact hT)).1

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have S := I.w.settled (tilt_fix C) h
  intro c l' hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := S c l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  rw [I.tl] at h2
  refine ⟨⟨h1, h2⟩, fun f hf => ⟨(h3 f hf).1, ?_⟩⟩
  have hfl := (foll_iff C.ho C.hn C.hc C.hl).1 hf
  obtain ⟨g, g1, -, -, g4⟩ := I.w.low (tilt_fix C) l'
  have g5 := (h3 g (C.inn g1)).1
  rw [offs_mid] at h1
  have h6 := (I.w.hh (.inl h1.le)).resolve_left fun h => by linarith [h.1]
  linarith [(I.fy hfl).1, h6.2.1]

/-- **The new target of a follower**: none; or a last signal of the pattern of `v`, for a rank `k` not before its own; or a call to a row below its right row. -/
theorem turn (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) :
    z = x i ∨
    ((x l).1 = 0 ∧ Pat col x (fun j => j ≠ l ∧ j ≠ i) (v - 1 / 2) ∧ z.2 ≠ (x i).2 ∧ ∃ k : ℕ, rr col i ≤ k ∧ k ≤ (palette col).card ∧
      (v - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ v - 1 / 2 - k) ∧ (v - 1 / 2 - k - 1 / 4 ≤ z.2 ∧ z.2 ≤ v - 1 / 2 - k) ∧
      (z.2 = v - 1 / 2 - k ∨ z.2 = v - 1 / 2 - k - 1 / 4 ∨ ρ ≤ |z.2 - (x i).2|) ∧
      ((x i).2 < z.2 → k = rr col l → (x l).2 = v - 1 / 2 - k) ∧ (z.2 < (x i).2 → k = rr col l ∧ (x l).2 ≠ v - 1 / 2 - k)) ∨
    ((x l).1 ≠ 0 ∧ (∀ j, j ≠ l → j ≠ i → (x j).2 = v - rr col j - 1 / 2) ∧ ∃ k : ℕ, rr col i < k ∧ k ≤ (palette col).card ∧
      x l = sig n (palette col).card 0 v (x i).1 k ∧ v - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = v - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2)) := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have C₀ : Fix col x (tilt y b (v - (palette col).card + 2)) e l := tilt_fix C
  have hfi := I.w.fx i hi
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have far : ∀ {p : ℝ}, ρ ^ 2 ≤ p ^ 2 → ρ ≤ |p| := fun h => (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rcases goal C hi hW hT hz with ⟨h0, M, k, k1, k2, hP, hown, -, hd⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · left
    obtain rfl := I.w.pin C₀ hi hP
    obtain ⟨M', k', h⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain rfl := I.w.pin C₀ hi h.pat
    obtain rfl := rank_eq hown h.own
    have hz2 : z.2 ≠ (x i).2 := fun h' => hz (Prod.ext h.side h')
    obtain ⟨M'', k'', q1, q2, q3, hP'', hup, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    obtain rfl := I.w.pin C₀ hi hP''
    obtain rfl := rank_eq hown q3
    refine ⟨h0, hP, hz2, k, ?_, k2, hown, h.new, hd.imp_right fun h => h.imp_right far, fun g => (hup g).2, fun g => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k + 1 := by linarith [hown.1]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · obtain ⟨g1, -, -, g4⟩ := h.down g
      refine ⟨g1, fun h' => ?_⟩
      rcases g4 with g4 | ⟨k₀, -, a2, a3⟩
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      · have : ((k₀ : ℕ) : ℝ) = k := by linarith
        exact a2 (by exact_mod_cast this)
  · right
    obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain ⟨-, d2, -, -, d5⟩ := C.facts hi p1 p2 p3
    obtain rfl : Ξ' = v := I.w.level C₀ hG (by linarith [(I.w.high (by linarith)).1])
    obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
    subst ek
    have eΞ : Ξ = Ξ' := by
      have := congrArg Prod.snd (hs.symm.trans p3)
      unfold sig at this; simp only at this; linarith
    subst eΞ
    unfold row at r1 z2 hd
    have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    refine ⟨h0, fun j j1 j2 => I.w.exact j1 (hG j j1 j2), k, ?_, k2, hs, by linarith, hlt, hd.imp (fun h => by linarith) fun h => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k := by linarith [hfi.2]
      exact_mod_cast this
    · have := far h
      rwa [abs_of_neg (by linarith), neg_sub] at this

/-- **A follower looks.** -/
theorem foll (C' : Fix col x y' e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Fs col x y' l v b ∧ (rr col i = (palette col).card → y' i = x i) := by
  have hfi := I.w.fx i hi
  have hκ : rr col i = (palette col).card → y' i = x i := fun g => by
    have hx := (I.dn hi g).2
    rcases I.turn C hW hi hρ hT with h | ⟨-, -, h2, k, k1, k2, -, ⟨-, h4⟩, -, -, h7⟩ | ⟨-, -, k, k1, k2, -⟩
    · exact h
    · obtain rfl : k = (palette col).card := le_antisymm k2 (g ▸ k1)
      rcases lt_or_gt_of_ne h2 with h | h
      · exact absurd I.w.rl (by rw [← (h7 h).1]; exact lt_irrefl _)
      · linarith
    · omega
  refine ⟨I.put C C' hi hy ?_ hκ, hκ⟩
  rcases I.turn C hW hi hρ hT with h | ⟨-, -, -, k, k1, k2, -, ⟨h3, h4⟩, -⟩ | ⟨-, -, k, k1, k2, -, h3, h4, -⟩
  · rw [h]; exact hfi
  · have : ((rr col i : ℕ) : ℝ) ≤ k := by exact_mod_cast k1
    have : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    constructor <;> linarith
  · have : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    constructor <;> linarith [hfi.2]

/-- The leader looks on the middle column: it stays, goes down, or goes straight sideways; or it is at home. -/
theorem lead_col (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (h0 : (x l).1 = 0) (hT : Turn col x l ρ z) :
    (¬ Snd col x l ∧ z.1 ≠ 0 ∧ z.2 = (x l).2) ∨ (Snd col x l ∧ (z.2 ≤ (x l).2 ∨ (x l).2 = v)) := by
  obtain ⟨f, f1, -, f3, f4⟩ := I.w.low (tilt_fix C) l
  have hx := (I.w.high (by rw [h0, abs_zero]; norm_num)).1
  -- the old targets play no part in a *Look*
  set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
  have hne : y₁ ≠ x := fun h => by
    have := congrArg Prod.snd (congrFun h l)
    simp only [hy₁] at this; linarith
  have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
  rcases SevenOddPattern.lead_look K h0 hρ hT with ⟨hS, h | ⟨-, -, h⟩⟩ | ⟨hS, h⟩
  · exact .inl ⟨hS, h⟩
  · linarith [h f f1]
  right
  refine ⟨hS, ?_⟩
  rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, d, hV⟩ | hG
  · exact .inl (h M d hV).2.2.1
  · exact .inr (I.w.level (tilt_fix C) (i := l) (fun j hj _ => hG j hj) hx)

/-- **A pending follower more than `1/4` below its row spoils every view of the leader.** -/
theorem no_snd (ha : a ≠ l) (hx : (x a).2 < v - rr col a - 3 / 4) : ¬ Snd col x l := fun h => by
  have C₀ : Fix col x (tilt y b (v - (palette col).card + 2)) e l := tilt_fix C
  by_cases h0 : (x l).1 = 0
  · rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 h with ⟨M, hM⟩ | hG
    · obtain rfl := I.w.pin C₀ I.w.al (hM.mono fun j hj => hj.1)
      linarith [(hM.1 a ha).1]
    · have hv := I.w.level C₀ (i := l) (fun j j1 _ => hG j j1) (I.w.high (by rw [h0, abs_zero]; norm_num)).1
      rw [hv] at hG
      linarith [I.w.exact ha (hG a ha)]
  · linarith [(I.w.snd_off C₀ h0 h).1 a ha]

/-- Beside the middle column a leader without a good view goes outwards and not up. -/
theorem brk (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hS : ¬ Snd col x l) (hT : Turn col x l ρ z) :
    Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 := by
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K | ⟨h, -⟩
  · exfalso
    obtain ⟨f, f1, -, -, f4⟩ := I.w.low (tilt_fix C) l
    have hV := h1 f f1
    have := abs_nonneg (x l).1
    rcases I.w.hh (.inl h2) with ⟨p, -⟩ | ⟨-, p, -⟩ <;> linarith
  · exact ⟨(K.out h0).mono fun j hj => hj.elim, K.le⟩
  · exact absurd h hS

end Fs

/-! ## One target more than `1/4` below its row -/

/-- **`Fs`, and the target of the follower `a` is more than `1/4` below its right row.** -/
structure Dp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (b a : Fin n) : Prop where
  f : Fs col x y l v b
  al : a ≠ l
  ya : (y a).2 < v - rr col a - 3 / 4

/-- **The leader is beside the middle column and goes outwards, or it is on this column with a target beside it, not higher.** -/
def Ex (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ (y l).1 ≠ 0 ∧ (y l).2 ≤ (x l).2)

theorem Ex.go (h : Ex x y l) : Go x y l := h.imp_right fun h => ⟨h.1, .inr h.2.2⟩

theorem Ex.move (h : Ex x y l) (H : Mv x y x') : Ex x' y l ∧ ((x l).1 ≠ 0 → (x' l).1 ≠ 0) := by
  have hG := h.go.move H
  refine ⟨?_, fun h0 => ?_⟩
  · rcases hG with h' | ⟨h', -⟩
    · exact .inl h'
    rcases h with ⟨h0, o⟩ | ⟨-, h1, h3⟩
    · obtain ⟨β, b0, b1, hβ⟩ := H l
      have := (o.move b0 b1).side
      rw [← hβ, h', zero_mul] at this
      exact absurd this (lt_irrefl _)
    · exact .inr ⟨h', h1, H.ge h3 le_rfl⟩
  · rcases h with ⟨-, o⟩ | ⟨h1, -⟩
    · obtain ⟨β, b0, b1, hβ⟩ := H l
      have := (o.move b0 b1).side
      rw [← hβ] at this
      exact fun h' => by rw [h', zero_mul] at this; exact lt_irrefl _ this
    · exact absurd h1 h0

namespace Dp

variable (I : Dp col x y l v b a) (C : Fix col x y e l)
include I C

theorem foll (C' : Fix col x y' e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Dp col x y' l v b a := by
  refine ⟨(I.f.foll C C' hW hi hy hρ hT).1, I.al, ?_⟩
  by_cases h : a = i
  swap
  · rw [hy a h]; exact I.ya
  subst h
  have hx := I.ya
  rw [hyi] at hx
  rcases I.f.turn C hW hi hρ hT with h | ⟨-, -, -, k, k1, -, ⟨h1, -⟩, ⟨-, h4⟩, -⟩ | ⟨-, -, k, -, -, -, -, h4, -⟩
  · rw [h]; exact hx
  · have : rr col a < k := lt_of_le_of_ne k1 fun h => by rw [← h] at h1; linarith
    have : ((rr col a : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  · exact h4.trans hx

/-- **When the place of `a` is more than `1/4` below its row, only `a` can get a new target.** -/
theorem only (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - rr col a - 3 / 4) (hi : i ≠ l) (hia : i ≠ a) (hρ : 0 < ρ)
    (hT : Turn col x i ρ z) : z = x i := by
  rcases I.f.turn C hW hi hρ hT with h | ⟨-, hP, -⟩ | ⟨-, hE, -⟩
  · exact h
  · linarith [(hP.1 a ⟨I.al, hia.symm⟩).1]
  · linarith [hE a I.al hia.symm]

/-- **Then the leader leaves the middle column.** -/
theorem exit (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - rr col a - 3 / 4) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) : Ex x y' l := by
  have hS := I.f.no_snd C I.al hx
  by_cases h0 : (x l).1 = 0
  · obtain ⟨-, h1, h3⟩ := (I.f.lead_col C hW hρ h0 hT).resolve_right fun h => hS h.1
    exact .inr ⟨h0, h1, h3.le⟩
  · exact .inl ⟨h0, (I.f.brk C hW h0 hS hT).1⟩

end Dp

/-! ## No target more than `1/4` below its row -/

/-- The leader is on the middle column, on the row of its colour. -/
def Bp (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := (x l).1 = 0 ∧ (x l).2 = v - rr col l - 1 / 2

/-- **The leader has left its row**: it is not above this row, and not on it on the middle column. -/
def Low (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  (x l).2 ≤ v - rr col l - 1 / 2 ∧ (y l).2 ≤ v - rr col l - 1 / 2 ∧ ¬ Bp col x l v

/-- **After a wrong call**: the leader goes outwards, at least `1/3` from `(0, v)`, and it is on no signal point that is right under `v`. -/
def Wr (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ 1 / 9 ≤ rad v (x l) ∧ ∀ q, q ≠ l → x l ≠ signalFor col x 0 v q

/-- **`Fs`, and no follower has a place or a target more than `1/4` below its row.** -/
structure Sl (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (b : Fin n) : Prop where
  f : Fs col x y l v b
  sh : ∀ j, j ≠ l → v - rr col j - 3 / 4 ≤ (x j).2 ∧ v - rr col j - 3 / 4 ≤ (y j).2
  nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2

/-- The number of new targets that follower `i` can still get on the way down. -/
def dw (col : Fin n → Fin m) (ρ v : ℝ) (i : Fin n) : ℝ → ℕ := dnc ρ (v - rr col i + 1)

/-- The number of new targets that follower `i` can still get on the way up. -/
def uw (col : Fin n → Fin m) (ρ v : ℝ) (i : Fin n) : ℝ → ℕ := upc ρ (v - rr col i + 1)

theorem mem_ends {p : ℝ} (h : p = v - 1 / 2 - rr col i ∨ p = v - 1 / 2 - rr col i - 1 / 4) : p ∈ ends (v - rr col i + 1) := by
  unfold ends
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))

namespace Sl

variable (I : Sl col x y l v b) (C : Fix col x y e l)
include I C

/-- **The new target of a follower.** -/
theorem newt (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyl : y' l = y l) (hρ : 0 < ρ) (hT : Turn col x i ρ z)
    (hz : v - rr col i - 3 / 4 ≤ z.2) :
    z = x i ∨ (uw col ρ v i z.2 < uw col ρ v i (x i).2 ∧ (x l).1 = 0 ∧ (rr col i = rr col l → Bp col x l v)) ∨
      (dw col ρ v i z.2 < dw col ρ v i (x i).2 ∧ (x l).1 = 0 ∧ rr col i = rr col l ∧ ¬ Bp col x l v) ∨
      (dw col ρ v i z.2 < dw col ρ v i (x i).2 ∧ v - 1 / 3 < (x l).2 ∧ Wr col x y' l v) := by
  have hfi := I.f.w.fx i hi
  have hsi := (I.sh i hi).1
  rcases I.f.turn C hW hi hρ hT with h | ⟨h0, -, hz2, k, k1, -, hown, hnew, hd, hup, hdn⟩ | ⟨h0, -, k, k1, k2, hs, z1, z2, hd⟩
  · exact .inl h
  · right
    obtain rfl : rr col i = k := rank_eq (M := v - 1 / 2) (p := (x i).2) ⟨by linarith, by linarith [hfi.2]⟩ hown
    rcases lt_or_gt_of_ne hz2 with g | g
    · refine .inr (.inl ⟨dnc_lt hρ (by linarith) g ?_, h0, (hdn g).1, fun hB => (hdn g).2 ?_⟩)
      · rw [← or_assoc] at hd
        exact hd.imp mem_ends fun h => by rwa [abs_of_neg (by linarith), neg_sub] at h
      · rw [hB.2, (hdn g).1]; ring
    · refine .inl ⟨upc_lt hρ (by linarith [hnew.2]) g ?_, h0, fun h => ⟨h0, ?_⟩⟩
      · rw [← or_assoc] at hd
        exact hd.imp mem_ends fun h => by rwa [abs_of_pos (by linarith)] at h
      · rw [hup g h, h]; ring
  · right; right; right
    have hk : ((rr col i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast k1
    have k0 : 1 ≤ k := by omega
    obtain ⟨c1, c2, c3, -, -⟩ := C.facts hi k0 k2 hs
    have wrong : ∀ q, q ≠ l → x l ≠ signalFor col x 0 v q := fun q hq h => by
      obtain ⟨h1, h3⟩ := C.dec hi hq k0 k2 (rk_pos (mem_palette col q)) (rk_le _ _) hs h
      subst h1
      exact absurd h3 (ne_of_gt k1)
    refine ⟨dnc_lt hρ (by linarith) z2 (.inr (hd.resolve_left fun h => by linarith)), c3, h0, ?_, c1.ge, wrong⟩
    rw [hyl]
    rcases I.f.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
    · exact o
    · exact absurd h h0
    · exfalso
      have hr := (C.ray hq (t0.trans t1) t2 p1).1
      rw [c1] at hr
      have ht : t = 1 := by nlinarith [t0.trans t1]
      refine wrong q hq (p1.trans ?_)
      rw [ht]; unfold onWay; ext <;> simp

/-- **A move.** -/
theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Sl col x' y l v b := by
  refine ⟨I.f.move C H C', fun j hj => ⟨H.ge (I.sh j hj).1 (I.sh j hj).2, (I.sh j hj).2⟩, fun h0' => ?_⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  rcases I.f.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
  · exfalso
    have := (o.move b0 b1).side
    rw [← hβ, h0', zero_mul] at this
    exact lt_irrefl _ this
  · rcases I.nu h0 with h | h
    · exact .inl (H.ge h le_rfl)
    · by_cases h' : (y l).2 ≤ (x l).2
      · exact .inl (H.ge h' le_rfl)
      · exact .inr (H.ge h (h.trans (not_le.1 h').le))
  · exact .inr (H.ge (Fs.ray_hm C h).1 (Fs.ray_hm C h).2)

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    Sl col x y' l v b := by
  refine ⟨I.f.lead C hW hyl hy hT, fun j hj => by rw [hy j hj]; exact I.sh j hj, fun h0 => ?_⟩
  rcases I.f.lead_col C hW hρ h0 hT with ⟨-, -, h⟩ | ⟨-, h | h⟩
  · exact .inl h.le
  · exact .inl h
  · exact .inr (by rw [h]; linarith)

/-- On its row or below it the leader does not get a higher target. -/
theorem lead_le (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hx : (x l).2 ≤ v - rr col l - 1 / 2) (hT : Turn col x l ρ z) :
    z.2 ≤ (x l).2 := by
  have h1 := rr_one col l
  by_cases h0 : (x l).1 = 0
  · rcases I.f.lead_col C hW hρ h0 hT with ⟨-, -, h⟩ | ⟨-, h | h⟩
    · exact h.le
    · exact h
    · linarith
  · refine (I.f.brk C hW h0 (fun h => ?_) hT).2
    obtain ⟨-, q, hq, t, t0, t1, ht⟩ := I.f.w.snd_off (tilt_fix C) h0 h
    linarith [(C.ray hq t0 t1 ht).2.1]

omit C in
/-- **How the leader leaves its row**, by a move. -/
theorem bp_move (H : Mv x y x') (hB : Bp col x l v) : Bp col x' l v ∨ Low col x' y l v := by
  have h1 := rr_one col l
  by_cases h : Bp col x' l v
  · exact .inl h
  have hy : (y l).2 ≤ v - rr col l - 1 / 2 := by
    rcases I.nu hB.1 with h | h
    · rw [← hB.2]; exact h
    · linarith [hB.2]
  exact .inr ⟨H.le hB.2.le hy, hy, h⟩

theorem low_move (H : Mv x y x') (hL : Low col x y l v) : Low col x' y l v := by
  obtain ⟨h1, h3, h4⟩ := hL
  have r1 := rr_one col l
  refine ⟨H.le h1 h3, h3, fun hB => ?_⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  rcases I.f.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
  · have := (o.move b0 b1).side
    rw [← hβ, hB.1, zero_mul] at this
    exact lt_irrefl _ this
  · have h5 : (x l).2 < v - rr col l - 1 / 2 := lt_of_le_of_ne h1 fun h => h4 ⟨h0, h⟩
    have h6 : (y l).2 ≤ (x l).2 := (I.nu h0).resolve_right fun h => by linarith
    linarith [H.le le_rfl h6, hB.2]
  · linarith [(Fs.ray_hm C h).1]

/-- **After a wrong call the leader has no good view.** -/
theorem wr_snd (hR : Wr col x y l v) : ¬ Snd col x l := fun h => by
  obtain ⟨h0, -, h1, h3⟩ := hR
  obtain ⟨-, q, hq, t, t0, t1, ht⟩ := I.f.w.snd_off (tilt_fix C) h0 h
  rw [(C.ray hq t0 t1 ht).1] at h1
  have e1 : t = 1 := by nlinarith
  refine h3 q hq (ht.trans ?_)
  rw [e1]; unfold onWay; ext <;> simp

theorem wr_move (H : Mv x y x') (C' : Fix col x' y e l) (hR : Wr col x y l v) : Wr col x' y l v := by
  obtain ⟨h0, o, h1, h3⟩ := hR
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have hs := out_step (x := x) o b0 b1
  have hm := o.move b0 b1
  rw [← hβ] at hs hm
  have hv := I.f.w.xl.2
  have hr : 1 / 9 ≤ rad v (x' l) := (rad_ge hs hv).elim h1.trans fun h => by linarith
  refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim, hr, fun q hq h => ?_⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · obtain ⟨c1, c2, -, -, c5⟩ := C'.facts hq (rk_pos (mem_palette col q)) (rk_le _ _) h
    have hlt : |(x l).1| < 2 / 5 := not_le.1 fun h' => by linarith [hs.far h']
    have h4 : rad v (x l) = 1 / 9 := by
      rcases rad_ge hs hv with g | g
      · linarith
      · linarith
    have hl : (x l).2 < v := lt_of_le_of_ne hv fun h' => by
      have g := (hs.near hlt).1
      unfold rad at h4
      rw [h', sub_self] at h4
      have : |(x l).1| ^ 2 < (1 / 3) ^ 2 := pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
      rw [sq_abs] at this
      nlinarith
    have ex := rad_eq hs hl h4 c1.le
    refine h3 q hq (ex.symm.trans (h.trans ?_))
    unfold signalFor; rw [C.same C' hq]

theorem wr_lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l ρ (y' l)) (hR : Wr col x y l v) : Wr col x y' l v :=
  ⟨hR.1, (I.f.brk C hW hR.1 (I.wr_snd C hR) hT).1, hR.2.2⟩

end Sl

/-- **From `Served` to `Fs`**, and then to `Dp` or `Sl`, for a pending follower with its target anywhere below its right row. -/
theorem fs_of {θ : ℝ} (C : Fix col x y e l) (I : Pe col x y l v a θ) (hS : Served col x y l v a) (hθ : 0 ≤ θ) (hl : rr col l < (palette col).card)
    (hb : b ≠ l) (rb : rr col b + 1 = (palette col).card) : Dp col x y l v b a ∨ Sl col x y l v b := by
  obtain ⟨h0, hD, hle⟩ := hS
  have rb' : ((rr col b : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast rb
  have hl' : ((rr col l : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast hl
  have hwr := I.wr
  rw [row_eq] at hle hwr
  obtain ⟨j, j1, j2, -⟩ := SevenSpanOdd.fourth C.hn l a a
  obtain ⟨d1, d3⟩ := I.dp ⟨j, ⟨j1, j2⟩, .inl (hD j j1 j2)⟩ (by rw [h0, abs_zero]; norm_num)
  have hya := I.ba.fo a I.al
  have r1 := rr_one col b
  have rk : ∀ j, ((rr col j : ℕ) : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast rk_le _ _
  have lo : ∀ j, j ≠ l → j ≠ a → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := fun j j1 j2 => by
    have := hD j j1 j2
    exact ⟨this.1, by rw [this.2, row_eq]⟩
  have hra : rr col a < (palette col).card := by
    have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith [hya.1]
    exact_mod_cast this
  have rgx : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    by_cases h : j = a
    · rw [h]; exact ⟨by linarith [hya.1, hya.2.1], hle⟩
    · rw [(lo j hj h).2]; exact ⟨by linarith [rk j], le_rfl⟩
  have rgy : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    by_cases h : j = a
    · rw [h]; exact ⟨by linarith [hya.1], by linarith⟩
    · rw [(lo j hj h).1]; exact rgx j hj
  have tl : tilt y b (v - (palette col).card + 2) l = y l := tilt_ne hb.symm
  have xl := I.ba.xl
  have yl := I.ba.yl
  have F : Fs col x y l v b := by
    refine ⟨⟨hb, rb, hl, fun j j1 j2 => ?_, rgx, fun j hj => ?_, ?_, ⟨by linarith, xl.2⟩, by rw [tl]; exact ⟨by linarith, yl.2⟩, fun _ => .inl ?_,
      .inl (.inr ⟨h0, ?_⟩)⟩, rgy b hb⟩
    · have hja : j ≠ a := fun h => by rw [h] at j2; omega
      have hjb : j ≠ b := fun h => by rw [h] at j2; omega
      obtain ⟨h1, h3⟩ := lo j j1 hja
      rw [tilt_ne hjb]
      exact ⟨h1, by rw [h3, j2]⟩
    · by_cases h : j = b
      · rw [h, tilt_self]; simp only; constructor <;> linarith
      · rw [tilt_ne h]; exact rgy j hj
    · rw [tilt_self]; simp only; linarith
    · rw [tl]; constructor <;> linarith
    · rw [tl]
      rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
      · exact absurd h0 h
      · right
        have c4 := (C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
        have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
        have ht : t = 0 := by rw [h0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
        have e2 : (x l).2 = v := by rw [h1, ht]; unfold onWay; simp
        rw [e2]; exact yl.2
      · exact h.imp_right le_of_eq
  by_cases hd : (y a).2 < v - rr col a - 3 / 4
  · exact .inl ⟨F, I.al, hd⟩
  · refine .inr ⟨F, fun j hj => ?_, fun _ => .inr d1⟩
    by_cases h : j = a
    · rw [h]; exact ⟨by linarith [hya.2.1], not_lt.1 hd⟩
    · obtain ⟨h1, h3⟩ := lo j hj h
      rw [h1, h3]; constructor <;> linarith

/-- The number of new targets that a follower with target height `p` can still get on the way down to the lowest row, if it is called for rows only. -/
def dg (ρ v : ℝ) (κ : ℕ) (p : ℝ) : ℕ := ⌊(p - (v - κ - 1 / 2)) / ρ⌋₊ + ((Finset.range (κ + 1)).filter fun k : ℕ => v - k - 1 / 2 < p).card

theorem dg_lt {κ k : ℕ} {p q : ℝ} (hρ : 0 < ρ) (hk : k ≤ κ) (h0 : v - k - 1 / 2 ≤ q) (h1 : q < p) (h : q = v - k - 1 / 2 ∨ ρ ≤ p - q) :
    dg ρ v κ q < dg ρ v κ p := by
  have hk' : ((k : ℕ) : ℝ) ≤ κ := by exact_mod_cast hk
  have hs : ((Finset.range (κ + 1)).filter fun k : ℕ => v - k - 1 / 2 < q) ⊆ (Finset.range (κ + 1)).filter fun k : ℕ => v - k - 1 / 2 < p := fun d hd => by
    rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.trans h1⟩
  have hf : ⌊(q - (v - κ - 1 / 2)) / ρ⌋₊ ≤ ⌊(p - (v - κ - 1 / 2)) / ρ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)
  unfold dg
  rcases h with h | h
  · refine add_lt_add_of_le_of_lt hf (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun he => ?_⟩))
    have : k ∈ (Finset.range (κ + 1)).filter fun k : ℕ => v - k - 1 / 2 < q := by
      rw [he]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [← h]; exact h1⟩
    exact absurd (Finset.mem_filter.1 this).2 (by rw [h]; exact lt_irrefl _)
  · have := SevenOddShort.floor_step hρ (c := q - (v - κ - 1 / 2)) (d := p - (v - κ - 1 / 2)) (by linarith) (by linarith)
    have := Finset.card_le_card hs
    omega

theorem dg_le {N κ : ℕ} {p : ℝ} (hρ : 0 < ρ) (hN : 2 * κ ≤ N) (h1 : 1 ≤ κ) (h : p ≤ v - 1 / 2) : dg ρ v κ p ≤ N * cap ρ := by
  have h3 : ((Finset.range (κ + 1)).filter fun k : ℕ => v - k - 1 / 2 < p).card ≤ κ + 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hc : (κ : ℝ) ≤ N := by exact_mod_cast (by omega : κ ≤ N)
  have h4 : ⌊(p - (v - κ - 1 / 2)) / ρ⌋₊ ≤ N * (⌊5 / 4 / ρ⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have g1 : (p - (v - κ - 1 / 2)) / ρ ≤ κ / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
    have g2 : (1 : ℝ) / ρ ≤ 5 / 4 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
    have g3 := (Nat.lt_floor_add_one (5 / 4 / ρ)).le
    have g4 : (κ : ℝ) / ρ = κ * (1 / ρ) := by ring
    have g5 : (0 : ℝ) ≤ 1 / ρ := by positivity
    push_cast
    calc _ ≤ (κ : ℝ) * (1 / ρ) := by rw [← g4]; exact g1
      _ ≤ N * (1 / ρ) := mul_le_mul_of_nonneg_right hc g5
      _ ≤ _ := mul_le_mul_of_nonneg_left (g2.trans g3) (Nat.cast_nonneg _)
  unfold dg cap
  nlinarith

end states

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held Entry rests_of_units near_of_close)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe)
open SevenOddExact (LooseAny)
open SevenOddShort (count)
open SevenOddFresh (Left LooseMany called_or_left)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a b : Fin w.1.n} {s T t t₁ : ℕ}

/-- The state at time `t` is `Fs`. -/
abbrev FsAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l b : Fin w.1.n) (t : ℕ) : Prop := Fs w.1.col (plc r α c t) (tgt r α c t) l v b

/-- The state at time `t` is `Dp`. -/
abbrev DpAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l b a : Fin w.1.n) (t : ℕ) : Prop := Dp w.1.col (plc r α c t) (tgt r α c t) l v b a

/-- The state at time `t` is `Sl`. -/
abbrev SlAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l b : Fin w.1.n) (t : ℕ) : Prop := Sl w.1.col (plc r α c t) (tgt r α c t) l v b

theorem same_tgt (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hq : r.Looks t i) :
    plc r α c (t + 1) = plc r α c t ∧ ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := by
  have hx := (G.stay t ht).framed.inj G.n5
  obtain ⟨z, σ, d, β, O, -, hp, hg, -⟩ := (run_event G.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i hq
  refine ⟨by unfold plc; rw [hp], fun j hj => ?_⟩
  unfold tgt shape
  rw [hg, Function.update_of_ne hj]

/-- **One event in the state `Dp`.** -/
theorem dp_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : DpAt r α c v l b a t) : DpAt r α c v l b a (t + 1) ∧ ((plc r α c t a).2 < v - rr w.1.col a - 3 / 4 →
      (plc r α c (t + 1) a).2 < v - rr w.1.col a - 3 / 4 ∧ (r.Looks t l → Ex (plc r α c (t + 1)) (tgt r α c (t + 1)) l) ∧
      (Ex (plc r α c t) (tgt r α c t) l → Ex (plc r α c (t + 1)) (tgt r α c (t + 1)) l ∧ ((plc r α c t l).1 ≠ 0 → (plc r α c (t + 1) l).1 ≠ 0)) ∧
      ((plc r α c t l).1 ≠ 0 → ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        i = a ∧ dg (δ / α) v (palette w.1.col).card (tgt r α c (t + 1) a).2 < dg (δ / α) v (palette w.1.col).card (tgt r α c t a).2)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have out : ∀ {y'}, (plc r α c t a).2 < v - rr w.1.col a - 3 / 4 → Turn w.1.col (plc r α c t) l (δ / α) (y' l) → Ex (plc r α c t) y' l :=
    fun hx hT => I.exit C hW hx hρ hT
  have look : (plc r α c t a).2 < v - rr w.1.col a - 3 / 4 → r.Looks t l → Ex (plc r α c (t + 1)) (tgt r α c (t + 1)) l := fun hx hq => by
    rw [(same_tgt G ht hq).1]
    exact out hx (look_turn G.pos G.adm G.n5 G.two (G.stay t ht) hq).2
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold DpAt
    rw [h1] at C' ⊢
    refine ⟨⟨I.f.move C h3 C', I.al, I.ya⟩, fun hx => ⟨SevenOddServed.mv_lt h3 hx I.ya, fun hq => ?_, fun h => h.move h3, fun _ _ _ => .inl rfl⟩⟩
    have := look hx hq
    rwa [h1] at this
  · unfold DpAt
    rw [h3] at C' ⊢
    by_cases hi : i = l
    · subst hi
      refine ⟨⟨I.f.lead C hW h1 h4 hT, I.al, by rw [h4 a I.al]; exact I.ya⟩, fun hx => ⟨hx, fun _ => out hx hT, fun _ => ⟨out hx hT, id⟩,
        fun _ j hj => .inl (h4 j hj)⟩⟩
    · refine ⟨I.foll C C' hW hi h1 h4 hρ hT, fun hx => ⟨hx, fun hq => by have := look hx hq; rwa [h3] at this, fun h => ⟨?_, id⟩, fun h0 j hj => ?_⟩⟩
      · unfold Ex at h ⊢; rw [h4 l (Ne.symm hi)]; exact h
      · by_cases hji : j = i
        swap
        · exact .inl (h4 j hji)
        subst hji
        by_cases hja : j = a
        swap
        · exact .inl ((I.only C hW hx hi hja hρ hT).trans h1.symm)
        subst hja
        rcases I.f.turn C hW hi hρ hT with h | ⟨h, -⟩ | ⟨-, -, k, -, k2, -, z1, z2, z3⟩
        · exact .inl (h.trans h1.symm)
        · exact absurd h h0
        · right
          rw [h1]
          exact ⟨rfl, dg_lt hρ k2 z1 z2 z3⟩

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → FsAt r α c v l b t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

/-- **From the state `Dp` such a run has fewer than `3 + 2 (n cap + 1)` epochs.** -/
theorem dp_short (I : DpAt r α c v l b a s) (hE : r.EpochsBetween (3 + 2 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 2 + 2 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by omega))
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 1 + 2 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by omega))
  obtain ⟨u3, e3, e4⟩ := epochs_add 1 hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → DpAt r α c v l b a t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih => exact fun h3 => (dp_step G h1 (H t h1 (by omega) (ih (by omega)).f).2 (ih (by omega))).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h3 : t ≤ T) => (dp_step G h1 (H t h1 h3 (at_ h1 h3).f).2 (at_ h1 h3)).2
  have look : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h => (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  -- first epoch: `a` has landed
  obtain ⟨t1, a1, b1, c1⟩ := looks_in e1 a
  have land : ∀ {t}, t1 ≤ t → t ≤ T → (plc r α c t a).2 < v - rr w.1.col a - 3 / 4 := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => by rw [← look a1 c1]; exact (at_ a1 (by omega)).ya
    | succ t h1 ih => exact fun h3 => (st (t := t) (by omega) (by omega) (ih (by omega))).1
  -- second epoch: the leader looks
  obtain ⟨t2, a2, b2, c2⟩ := looks_in e2 l
  have ex : ∀ {t}, t2 + 1 ≤ t → t ≤ T → Ex (plc r α c t) (tgt r α c t) l := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => (st (t := t2) (by omega) (by omega) (land (by omega) (by omega))).2.1 c2
    | succ t h1 ih => exact fun h3 => ((st (t := t) (by omega) (by omega) (land (by omega) (by omega))).2.2.1 (ih (by omega))).1
  -- third epoch: it is beside the middle column, for ever
  obtain ⟨t3, a3, b3, c3⟩ := looks_in e3 l
  have off : ∀ {t}, t3 ≤ t → t ≤ T → (plc r α c t l).1 ≠ 0 := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base =>
      refine fun _ h0 => ?_
      rcases ex (t := t3) (by omega) (by omega) with h | ⟨-, h, -⟩
      · exact h.1 h0
      · rw [look (by omega) c3] at h; exact h h0
    | succ t h1 ih =>
      exact fun h3 => ((st (t := t) (by omega) (by omega) (land (by omega) (by omega))).2.2.1 (ex (by omega) (by omega))).2 (ih (by omega))
  -- from then on only `a` gets new targets, and these are lower
  have G' : Going r α c v e l (fun j => j ≠ l) u3 T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix (by omega)).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
  have J := at_ (t := u3) (by omega) l4
  refine count G' (fun p p1 p2 => (H p (by omega) p2 (at_ (by omega) p2).f).1) (fun i => if i = a then dg (δ / α) v (palette w.1.col).card else fun _ => 0)
    (fun p p1 p2 i hi => ?_) (w.1.n * cap (δ / α)) u3 le_rfl ?_ e4
  · rcases (st (t := p) (by omega) (by omega) (land (by omega) (by omega))).2.2.2 (off (by omega) (by omega)) i hi with h | ⟨h, h'⟩
    · exact .inl h
    · subst h; right; simpa using h'
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_right I.al, ite_eq_left rfl]
      have h1 := (J.f.fy I.al).2
      have h3 := rr_one w.1.col a
      exact dg_le hρ (two_colours_le w) ((rk_pos (mem_palette w.1.col a)).trans (rk_le _ _)) (by linarith)
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

omit H in
/-- **One event in the state `Sl`**: some target is now more than `1/4` below its row, or the state stays; and what the new targets are. -/
theorem sl_step (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : SlAt r α c v l b t) :
    (∃ a, DpAt r α c v l b a (t + 1)) ∨ (SlAt r α c v l b (t + 1) ∧
      (∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        (uw w.1.col (δ / α) v i (tgt r α c (t + 1) i).2 < uw w.1.col (δ / α) v i (tgt r α c t i).2 ∧ (plc r α c t l).1 = 0 ∧
          (rr w.1.col i = rr w.1.col l → Bp w.1.col (plc r α c t) l v)) ∨
        (dw w.1.col (δ / α) v i (tgt r α c (t + 1) i).2 < dw w.1.col (δ / α) v i (tgt r α c t i).2 ∧ (plc r α c t l).1 = 0 ∧
          rr w.1.col i = rr w.1.col l ∧ ¬ Bp w.1.col (plc r α c t) l v) ∨
        (dw w.1.col (δ / α) v i (tgt r α c (t + 1) i).2 < dw w.1.col (δ / α) v i (tgt r α c t i).2 ∧ v - 1 / 3 < (plc r α c t l).2 ∧
          Wr w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v)) ∧
      (Bp w.1.col (plc r α c t) l v → Bp w.1.col (plc r α c (t + 1)) l v ∨ Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (Low w.1.col (plc r α c t) (tgt r α c t) l v → Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (Wr w.1.col (plc r α c t) (tgt r α c t) l v → Wr w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · right
    unfold SlAt
    rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', fun _ _ => .inl rfl, I.bp_move h3, I.low_move C h3, I.wr_move C h3 C'⟩
  · unfold SlAt DpAt
    rw [h3] at C' ⊢
    by_cases hi : i = l
    · subst hi
      exact .inr ⟨I.lead C hW h1 h4 hρ hT, fun j hj => .inl (h4 j hj), .inl, fun h => ⟨h.1, (I.lead_le C hW hρ h.1 hT).trans h.1, h.2.2⟩, I.wr_lead C hW hT⟩
    have hl := h4 l (Ne.symm hi)
    have F := (I.f.foll C C' hW hi h4 hρ hT).1
    by_cases hd : (tgt r α c (t + 1) i).2 < v - rr w.1.col i - 3 / 4
    · exact .inl ⟨i, F, hi, hd⟩
    refine .inr ⟨⟨F, fun j hj => ?_, by rw [hl]; exact I.nu⟩, fun j hj => ?_, .inl, fun h => ⟨h.1, by rw [hl]; exact h.2.1, h.2.2⟩, fun h => ?_⟩
    · by_cases hji : j = i
      · rw [hji]; exact ⟨(I.sh i hi).1, not_lt.1 hd⟩
      · rw [h4 j hji]; exact I.sh j hj
    · by_cases hji : j = i
      swap
      · exact .inl (h4 j hji)
      rw [hji, h1]
      exact I.newt C hW hi hl hρ hT (not_lt.1 hd)
    · unfold Wr at h ⊢; rw [hl]; exact h

/-- **From the state `Sl` such a run has fewer than `3 + 8 (n cap + 1)` epochs.** -/
theorem sl_short (I : SlAt r α c v l b s) (hE : r.EpochsBetween (3 + 8 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  set N := w.1.n * cap (δ / α) with hN
  obtain ⟨q₁, e1, hE⟩ := epochs_add (2 * (N + 1)) (b := 3 + 6 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₂, e2, hE⟩ := epochs_add (2 * (N + 1)) (b := 3 + 4 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₃, e3, e4⟩ := epochs_add (2 * (N + 1)) (b := 3 + 2 * (N + 1)) (epochs_fewer hE (by omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have cut : ∀ {s₁ T₁ : ℕ}, s ≤ s₁ → T₁ ≤ T → Going r α c v e l (fun j => j ≠ l) s₁ T₁ := fun {s₁ T₁} h1 h3 =>
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (h1.trans ht), (G.fix h1).hl, G.crew, fun t t1 t2 B => G.goes t (h1.trans t1) (t2.trans h3) B⟩
  by_cases hd : ∃ t, s ≤ t ∧ t ≤ q₃ ∧ ∃ a, DpAt r α c v l b a t
  · obtain ⟨t, t1, t2, a, W⟩ := hd
    exact dp_short (cut (T₁ := T) t1 le_rfl) (fun p p1 p2 W => H p (by omega) p2 W) W (epochs_earlier t2 e4)
  push Not at hd
  have at_ : ∀ {t}, s ≤ t → t ≤ q₃ → SlAt r α c v l b t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih =>
      intro h3
      have J := ih (by omega)
      exact ((sl_step G h1 (H t h1 (by omega) J.f).2 J).resolve_left fun ⟨a, W⟩ => hd (t + 1) (by omega) h3 a W).1
  have rest : ∀ t, s ≤ t → t ≤ q₃ → tgt r α c t ≠ plc r α c t := fun t t1 t2 => (H t t1 (by omega) (at_ t1 t2).f).1
  have st := fun {t : ℕ} (t1 : s ≤ t) (t2 : t < q₃) =>
    ((sl_step G t1 (H t t1 (by omega) (at_ t1 t2.le).f).2 (at_ t1 t2.le)).resolve_left fun ⟨a, W⟩ => hd (t + 1) (by omega) t2 a W).2
  -- the numbers at the beginning of a stretch
  have cp : ∀ (f : Fin w.1.n → ℝ → ℕ), (∀ i, f i = dw w.1.col (δ / α) v i ∨ f i = uw w.1.col (δ / α) v i) → ∀ t, s ≤ t → t ≤ q₃ →
      (∑ i, if i = l then 0 else f i (tgt r α c t i).2) ≤ N := fun f hf t t1 t2 => by
    calc _ ≤ ∑ _i : Fin w.1.n, cap (δ / α) := Finset.sum_le_sum fun i _ => by
          by_cases hi : i = l
          · rw [ite_eq_left hi]; exact Nat.zero_le _
          rw [ite_eq_right hi]
          have J := at_ t1 t2
          have h1 := (J.sh i hi).2
          have h3 := (J.f.fy hi).2
          rcases hf i with h | h <;> rw [h]
          · exact dnc_le hρ (by linarith)
          · exact upc_le hρ (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- the numbers while the leader is not on its row
  set f₁ : Fin w.1.n → ℝ → ℕ := fun i => if rr w.1.col i = rr w.1.col l then dw w.1.col (δ / α) v i else uw w.1.col (δ / α) v i with hf₁
  have hf : ∀ i, f₁ i = dw w.1.col (δ / α) v i ∨ f₁ i = uw w.1.col (δ / α) v i := fun i => by
    by_cases h : rr w.1.col i = rr w.1.col l
    · exact .inl (by simp only [hf₁]; exact ite_eq_left h)
    · exact .inr (by simp only [hf₁]; exact ite_eq_right h)
  have f1 : ∀ i, rr w.1.col i = rr w.1.col l → f₁ i = dw w.1.col (δ / α) v i := fun i h => by simp only [hf₁]; exact ite_eq_left h
  have f3 : ∀ i, rr w.1.col i ≠ rr w.1.col l → f₁ i = uw w.1.col (δ / α) v i := fun i h => by simp only [hf₁]; exact ite_eq_right h
  -- first stretch: the leader is not on its row, and no wrong call
  have hx : ∃ t, s ≤ t ∧ t ≤ q₁ ∧ (Bp w.1.col (plc r α c t) l v ∨ Wr w.1.col (plc r α c t) (tgt r α c t) l v) := by
    by_contra hno
    push Not at hno
    refine count (cut (T₁ := q₁) le_rfl (by omega)) (fun p p1 p2 => rest p p1 (by omega)) f₁ (fun p p1 p2 i hi => ?_) N s le_rfl
      (cp f₁ hf s le_rfl (by omega)) e1
    rcases (st p1 (by omega)).1 i hi with h | ⟨h, -, h'⟩ | ⟨h, -, h', -⟩ | ⟨-, -, h⟩
    · exact .inl h
    · right; rw [f3 i fun h3 => (hno p p1 p2.le).1 (h' h3)]; exact h
    · right; rw [f1 i h']; exact h
    · exact absurd h (hno (p + 1) (by omega) p2).2
  obtain ⟨t, t1, t2, hB | hR⟩ := hx
  · -- second stretch: it is on its row
    have hy : ∃ p, t ≤ p ∧ p ≤ q₂ ∧ Low w.1.col (plc r α c p) (tgt r α c p) l v := by
      by_contra hno
      push Not at hno
      have on : ∀ p, t ≤ p → p ≤ q₂ → Bp w.1.col (plc r α c p) l v := fun p p1 => by
        induction p, p1 using Nat.le_induction with
        | base => exact fun _ => hB
        | succ p p1 ih => exact fun p2 => ((st (t := p) (by omega) (by omega)).2.1 (ih (by omega))).resolve_right (hno (p + 1) (by omega) p2)
      refine count (cut (T₁ := q₂) t1 (by omega)) (fun p p1 p2 => rest p (by omega) (by omega)) (fun i => uw w.1.col (δ / α) v i)
        (fun p p1 p2 i hi => ?_) N t le_rfl (cp _ (fun _ => .inr rfl) t t1 (by omega)) (epochs_earlier t2 e2)
      have hp := on p p1 p2.le
      rcases (st (t := p) (by omega) (by omega)).1 i hi with h | ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd hp h
      · have := rr_one w.1.col l
        linarith [hp.2]
    -- third stretch: it has left its row
    obtain ⟨p, p1, p2, hL⟩ := hy
    have low : ∀ q, p ≤ q → q ≤ q₃ → Low w.1.col (plc r α c q) (tgt r α c q) l v := fun q h1 => by
      induction q, h1 using Nat.le_induction with
      | base => exact fun _ => hL
      | succ q h1 ih => exact fun h3 => (st (t := q) (by omega) (by omega)).2.2.1 (ih (by omega))
    refine count (cut (s₁ := p) (T₁ := q₃) (by omega) l4) (fun q h1 h3 => rest q (by omega) h3) f₁ (fun q h1 h3 i hi => ?_) N p le_rfl
      (cp f₁ hf p (by omega) (by omega)) (epochs_earlier p2 e3)
    have hq := low q h1 h3.le
    rcases (st (t := q) (by omega) (by omega)).1 i hi with h | ⟨h, -, h'⟩ | ⟨h, -, h', -⟩ | ⟨-, h, -⟩
    · exact .inl h
    · right; rw [f3 i fun h3 => hq.2.2 (h' h3)]; exact h
    · right; rw [f1 i h']; exact h
    · have := rr_one w.1.col l
      linarith [hq.1]
  · -- after a wrong call
    have wr : ∀ p, t ≤ p → p ≤ q₃ → Wr w.1.col (plc r α c p) (tgt r α c p) l v := fun p p1 => by
      induction p, p1 using Nat.le_induction with
      | base => exact fun _ => hR
      | succ p p1 ih => exact fun p2 => (st (t := p) (by omega) (by omega)).2.2.2 (ih (by omega))
    refine count (cut (T₁ := q₂) t1 (by omega)) (fun p p1 p2 => rest p (by omega) (by omega)) (fun i => dw w.1.col (δ / α) v i)
      (fun p p1 p2 i hi => ?_) N t le_rfl (cp _ (fun _ => .inl rfl) t t1 (by omega)) (epochs_earlier t2 e2)
    rcases (st (t := p) (by omega) (by omega)).1 i hi with h | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact absurd h (wr p p1 (by omega)).1
    · exact .inr h
    · exact .inr h

end after

/-- The number of epochs for `n` robots and `ρ = δ / α`; `cap ρ = ⌊5 / (4 ρ)⌋ + 4`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 9 + 8 * (n * cap ρ + 1)

theorem time_mono (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : time n ρ ≤ SevenOddEqual.time n ρ := by
  have h : cap ρ ≤ SevenOddEqual.top ρ := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
  have := Nat.mul_le_mul_left n h
  unfold time SevenOddEqual.time SevenOddEqual.Nn
  omega

/-- A state `Fs` of a start that is not over soon is not at rest and no complete break. -/
theorem goes_of (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hα : 0 < α) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hno : ¬ Soon r α c (ρ * α) s T) (h1 : s ≤ t)
    (h3 : t ≤ T) (S : FsAt r α c v l b t) : tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN : NearRow r α (ρ * α) t := near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, v - 3 * (palette w.1.col).card - 11 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 :=
      fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.w.xl.1 S.w.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      have a1 := S.w.fx i hi
      have a3 := S.fy hi
      exact ⟨key (by linarith [a1.1]) (by linarith [a1.2]), key (by linarith [a3.1]) (by linarith [a3.2])⟩
  exact ⟨fun h => hno ⟨t, h1, h3, .inr (rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h3, .inl (.inr (.inl (S.settled C h))), hN⟩⟩

/-- **From `Dp` or `Sl`** the start is over or all robots rest within `3 + 8 (n cap + 1)` epochs, near the level.  Any number of followers can be pending. -/
theorem fs_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : (∃ a, DpAt r α c v l b a s) ∨ SlAt r α c v l b s)
    (hE : r.EpochsBetween (3 + 8 * (w.1.n * cap (δ / α) + 1)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  have H : ∀ t, s ≤ t → t ≤ T → FsAt r α c v l b t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun t h1 h3 S => goes_of (G.fix h1) (G.stay s le_rfl).1 hρ hno h1 h3 S
  rcases I with ⟨a, I⟩ | I
  · exact dp_short G H I (epochs_fewer hE (by omega))
  · exact sl_short G H I hE

/-- **Item (1): one wrong call is pending and the leader does not have the last rank**, any number of colours from two on, any odd `n ≥ 5`, any rank of the called follower `a`, its
target anywhere below its right row and not below the lowest row: within `time n (δ / α)` epochs the start is over or all robots rest, near the old row. -/
theorem pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hL : rr w.1.col l < (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨q, e1, e2⟩ := epochs_add 6 (b := 3 + 8 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by unfold time; omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest le_rfl ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ hno
  have hS : ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s q :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix t1).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
  obtain ⟨b, hb, rb⟩ := has_low (G.fix t1)
  obtain ⟨u, u1, u2, h⟩ := fs_soon G' hρ ((fs_of (G.fix t1) J hS le_rfl hL hb rb).imp_left fun h => ⟨a, h⟩) (epochs_earlier t2 e2)
  exact hno ⟨u, by omega, u2, h⟩

/-! ## What is left of `LooseMany` -/

/-- **A state `Fs` that is `Dp` or `Sl`**, under some level: the leader does not have the last rank and is not below the row of the last rank but one while it is less than `2/5` from the
middle; the followers of the last rank rest on the lowest row; no follower is above its right row; any number of them can be pending. -/
def Handled (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ v b, (∃ a, DpAt r α c v l b a t) ∨ SlAt r α c v l b t

/-- **The states that are left for three colours or more**: those of `SevenOddFresh.Left`, or one pending follower as in `SevenOddFresh.Called` with a leader of the last rank; and none that is
`Handled`. -/
def LeftMany (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  (Left r α c l t ∨ (SevenOddFresh.Called r α c l t ∧ rr w.1.col l = (palette w.1.col).card)) ∧ ¬ Handled r α c l t

/-- **From a state that is not `LeftMany`** the start is over or all robots rest within `SevenOddEqual.time n (δ / α)` epochs. -/
theorem soon_or_left (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : ¬ LeftMany r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  have hv : ∀ v : ℝ, v ≤ v ∧ v ≤ v + 1 / 4 := fun v => ⟨le_rfl, by linarith⟩
  have hE := epochs_fewer hE (time_mono w.1.n (div_pos hδ hFr.1))
  by_cases hh : Handled r α c l s
  · obtain ⟨v, b, I⟩ := hh
    obtain ⟨hα, e, he⟩ := id hFr
    by_contra hno
    push Not at hno
    -- a run that is not over soon satisfies `Going`
    have st : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
    have fx : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
      ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (st t t1) hl⟩
    have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have G : Going r α c v e l (fun j => j ≠ l) s T := ⟨hδ, hr, hn, ho, h2, st, hl, SevenOddPending.crew_all hn h2 w.2.2.2 l, fun t t1 t2 B => by
      have hN : NearRow r α (v * α) t := near_of_close (c := c) hα fun i => by
        change |(plc r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
        rw [abs_le, abs_le]
        by_cases hi : i = l
        · rw [hi]
          obtain ⟨a1, a2⟩ := B.xl
          obtain ⟨b1, b2⟩ := B.yl
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · obtain ⟨a1, a2, a3⟩ := B.fo i hi
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact ⟨fun h => hno _ ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩,
        fun h => hno _ ⟨t, t1, t2, .inl (.inr (.inl (B.settled (fx t t1) h))), hN⟩⟩⟩
    exact hno _ (fs_soon G (hv v) I (epochs_fewer hE (by unfold time; omega)))
  · rcases called_or_left r α c l s with hc | hc
    swap
    · exact absurd ⟨.inl hc, hh⟩ H
    have hL : rr w.1.col l < (palette w.1.col).card := lt_of_le_of_ne (rk_le _ _) fun h => H ⟨.inr ⟨hc, h⟩, hh⟩
    obtain ⟨v, a, hal, hSr, hrest, hw⟩ := hc
    exact ⟨_, pending hδ hr ho hn h2 hL hFr hl hSr (hv v) hal hrest hw hE⟩

/-- **`LooseMany` only for runs that stay in the states `LeftMany`** (STATED ONLY). -/
def LooseLast : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → 3 ≤ (palette w.1.col).card →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → LeftMany r α c l t) → ∃ Y, Soon r α c Y s T

/-- **The reduction**: `LooseMany` holds if and only if `LooseLast` holds. -/
theorem many_iff : LooseMany ↔ LooseLast := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ => h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩
  rintro ⟨K, h⟩
  refine ⟨K + 252, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ ¬ LeftMany r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := soon_or_left hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  · push Not at hx
    obtain ⟨Y, q, q1, q2, h⟩ := h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC u e1 hx
    exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- **Every odd team separates under our program, if `SevenOddFresh.LooseLeft` and `LooseLast` hold.** -/
theorem separates_of_last (h : SevenOddFresh.LooseLeft) (h' : LooseLast) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddFresh.separates_of_left h (many_iff.2 h')

end runs

end SevenOddMany

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
