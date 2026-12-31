module

public import MobilityMatters.Survey.Separation.Async.SevenOddAfterLast

/-!
# Seventh revision, seven robots, three colours: the run ends from every first last phase

Hub task 7585, after task 7576 (`SevenOddAfterLast.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Since task 7614 the lemmas for `n ≥ 7` are for three colours or more.**  `Bnd` has the number of colours as a last argument (`3` if it is not said): the last row is `V - κ - 1/2`.  All lemmas on `Gone`, `Up`, `Rows` and the ends `gone_end`, `rows_mid`, `rows_end`, `sunk_end'`, `exit_end`, `up_end` ask for `κ ≥ 3` where they asked for
three colours.  For seven robots this is the same (`three_of`).  `last_ends` and `view_above` are unchanged.

`SevenOddAfterLast.after_last` follows a run after an `Entry` from the first `LastPhase` (the leader on the middle column, all followers but at most one, `i`, in a pattern of last signals) to its end, **but for two states** `LeftLast`, in which `i`
is still above its row.

**Results.**  Seven robots, three colours, a leader of any rank.

* **Item (1), both states: the run ends** (`last_ends`).  This is `after_last` without `LeftLast`: from the first `LastPhase` after an `Entry` the run is over or all robots rest within `7 + SevenOddRank.time 7 (δ / α)` epochs.
* **Item (2), the height**: `last_ends` ends at a height `v` with `ρ - 1/10 ≤ v ≤ ρ`, where `after_last` had `ρ + 7/100`.  It would not have mattered for the next step: `SevenOddDrain.LooseDrain` concludes `∃ Y, Soon r α c Y s T` and
  `many_iff_drain` passes this on, so any height is good there.
* **Any state with one follower above its row** (`up_end`), not only at a `LastPhase`: `i` is above its row with any target under the level, the leader is on a ray of the service, goes outwards, or is at the level (`Ldr`), and the other followers rest on
  their rows, or one or two of them are low by at most `1/10` (`Oth`).
* **Item (3), in part** (`view_above`): a good view with a follower above its row, if the other followers rest on their rows.  In full it is open.

## Why

*Nobody else reads a pattern* (`Up.no_pat`).  While `i` is above its row, a pattern in which one follower is missing is that of the level (`Oth.pat`; else three followers would be displaced equally far, against `SevenOddSink.three_far`), and `i` is not
in it.  So a last signal goes to `i` only, and the leader does not see the end of the phase.  The signal can go **upwards**; for that reason the bounds `Bnd` do not ask that a target is below its place.

*A wrong call sends the leader away for ever* (`Up.gone`, `Gone`).  At the signal point of a wrong rank, or on the way from a right one, the leader goes outwards (`Ldr.ring`).  Two followers rest on their rows, so there is no homecoming and no good view
any more.  After five epochs all robots rest (`gone_end`).

*The six epochs of* `up_end`.  Without a way out: (a) the other followers stop, and `i` is below the level; from then on the leader has no good view; (b) after the next time at which the leader rests it goes sideways or outwards (`Om`); (c) when `i` rests
the leader moves, so its target or its place is off the middle column; (d) when it rests again it is off the middle column; (e) when `i` rests again it gets no new target, for a right call needs a leader at rest, and then all robots would rest;
(f) when the leader rests again all robots rest.

*The ways out* (`Exit`).  `i` comes down to its row: then a follower has a low target and the state is that of `SevenOddSink.Sk` and `SevenOddMates.Km` (`sunk_end`), or all followers rest on their rows (`Rows`, `rows_end`); or the leader has left.

*The height.*  In the second state of `LeftLast` the follower `i` was never called.  It is not counted as paid here, so only one low follower is paid for, and the account gives `v ≤ ρ`.  This replaces every use of `SevenOddAfterLast.sk_pay`.

## Status

`Fix` is: odd `n ≥ 5`, two colours, each used twice, cells and columns.  "No complete break" is: no leader waits at `2/5`.  `Size` (since task 7596): `n = 7`, or `n ≥ 7` and `v = V`, that is, no price is paid.

| statement | status | hypotheses |
|---|---|---|
| `dn_low` | PROVED | a follower at rest on its row |
| `Bnd.move`, `Bnd.put`, `Bnd.near` | PROVED | `Bnd`; a move; a new target of one follower between `V - κ - 1/2` and `V`; a new target of the leader near the level and on its side |
| `three_of` | PROVED | `Fix`, `n = 7`, three colours or more |
| `Bnd.settled` | PROVED | `Bnd`, `Fix`, `κ ≥ 3` colours, a follower at rest on its row, a complete break |
| `Bnd.brk`, `brk_flat` | PROVED | `Bnd`, `Fix`, `κ ≥ 3` colours, a follower at rest on its row, no complete break, the leader at rest, a break; for `brk_flat` only the break, that follower, and the leader near the middle column and the level |
| `Ldr.move`, `Ldr.put` | PROVED | `Ldr`, `Fix`; a move; a new target of a follower, not above the old one or with the leader on the middle column |
| `Ldr.ring` | PROVED | `Ldr`, `Fix`, the leader at a signal point of `j`, of a wrong rank or on its way while the target of `j` is above its row |
| `Gone.move`, `Gone.foll`, `Gone.lead`, `Gone.far`, `Gone.step` | PROVED | `Gone`, `Fix`; for a *Look* also `κ ≥ 3` colours and no complete break; for `Gone.far` the leader moves or is outside the circle |
| `Lw.move`, `dn_move`, `Oth.move`, `Oth.put`, `Oth.le` | PROVED | `Lw`, `Dn`, `Oth` and a move; for `Oth.put` a new target of `i` not below its row |
| `sz`, `time_sink` | PROVED | small steps on `n` and the times |
| `Oth.pins`, `Oth.pat` | PROVED | `Oth`, `n ≥ 7`; for `Oth.pat` also `Fix` and a pattern of all followers but one |
| `sunk_of` | PROVED | `Fix`, `Size`, `κ ≥ 3` colours, `Bnd`, `Ldr`, `V ≤ v ≤ V + 3/50`, `a` not above its row and with a target below it, the paid followers low and with prices at most `v - V`, the others at rest on their rows |
| `Up.no_pat`, `Up.level`, `Up.same`, `Up.gone`, `Up.om` | PROVED | `Up`, `Size`, `Fix` where needed; the pattern, the good followers, or the call that is named |
| `Up.move`, `Up.foll_i`, `Up.foll_j`, `Up.lead`, `Up.step` | PROVED | `Up`, `Fix`, `Size`, `κ ≥ 3` colours; for a *Look* also no complete break; for `Up.step` also: not all robots rest |
| `Rows.step` | PROVED | `Rows`, `Fix`, `n ≥ 7`, `κ ≥ 3` colours, no complete break, not all robots rest, the leader off the middle column |
| `look_of`, `mid_of`, `persist`, `not_soon`, `ev_at`, `idle_at`, `later`, `quiet`, `rest_all` | PROVED | small steps; a run with `Going`; for `quiet` also `¬ Soon`, `Bnd`, `κ ≥ 3` colours, a follower at rest on its row |
| `gone_end`, `rows_mid`, `rows_end`, `sunk_end`, `sunk_end'`, `exit_end`, `up_end` | PROVED (each by contradiction) | `¬ Soon` until `T` and `Going` (both only negate the conclusion), `κ ≥ 3` colours, `n = 7` for `sunk_end`, `Size` for `exit_end` and `up_end`, `n ≥ 7` for `rows_mid`, `rows_end` and `sunk_end'` (there `η = 0`), any `n` for `gone_end`; the state that is named at the time `s`, the epochs until `T`; `V ≤ v ≤ V + 3/50` where `V` and `v` differ |
| `last_ends` (items (1) and (2)) | PROVED | `0 < δ`, an admitted run, `n = 7`, three colours, an `Entry` at `s ≤ t₀`, `l` leads at `s`, `Dropped` at `t₀`; `t` is the first time since `t₀` with the run over or in `LastPhase`, and it is in `LastPhase` |
| `view_above` (item (3) in part) | PROVED | the same up to `Dropped`; the run was not over or in `LastPhase` between `t₀` and `t`; the leader rests at a place of a service under `Ξ`; **the followers other than `a` rest on their rows**; `a` is above its row with a target under `Ξ` |
| item (3) in full: `SevenOddPastPhase.far_view` for a follower above its row, the others with old targets | OPEN | |
| item (4): arrival from every `Entry`; `SevenOddDrain.LooseDrain` for `n = 7`, three colours | OPEN | |

## Limits

* `last_ends` speaks about the **first** `LastPhase` after `t₀`; that a run comes to a `LastPhase`, to a good view or to the end is item (4).  "All robots rest" is said of one moment.
* Whether runs reach the states `LeftLast` is not decided; it is not needed any more.
* In item (3) the other followers can still have targets in `[ρ - 1/10, Ξ)` or be paid for; then two followers can be above their rows, `Oth.le` fails, and with it `Up.no_pat`.
* Search before the proof (evidence only): own C++ driver with the rules of task 7576, long double with tolerance `1e-11`, about 2 CPU-minutes, 2.8 million short random schedules from planted states of the two kinds, all colourings with each colour used
  at least twice.  All ended, within 3 epochs; about 37 thousand of them had a last signal upwards.  The planted states were not derived from an `Entry`, and the least step `δ` was not enforced.
* Two colours and even teams are not treated.  `up_end`, `exit_end` and `rows_end` cover `n ≥ 7` when `v = V` (the `Size` hypothesis); `last_ends` itself is for `n = 7`.  Import closure: 158 modules of this library with this file (limit 175).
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

namespace SevenOddLeftLast

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff same_col mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd LastSig)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see event out_step rad_ge rad_eq way_ray lev gd_two)
open SevenOddEnter (Entry Soon NearRow)
open SevenQuiet (looks_in)
open SevenOddMates (Oc Hi hi_ray Km InnPaid)
open SevenOddSink (Rd Sk FewPaid wt)
open SevenOddWrongCalls (Acc LastPhase same_side)
open SevenRowRest (Dropped)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q g : Fin n} {z : ℝ × ℝ} {v V δ M Ξ : ℝ} {k κ : ℕ}

/-! ## The bounds, with followers that may rise -/

/-- **The bounds.**  As `SevenOddHeld.Base` for `κ` colours (three if nothing is said), but a target of a follower may be above its place. -/
structure Bnd (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (κ : ℕ := 3) : Prop where
  fx : ∀ j, j ≠ l → V - κ - 1 / 2 ≤ (x j).2 ∧ (x j).2 ≤ V
  fy : ∀ j, j ≠ l → V - κ - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ V
  xl : V - 3 * κ - 5 / 2 ≤ (x l).2 ∧ (x l).2 ≤ V
  yl : V - 3 * κ - 5 / 2 ≤ (y l).2 ∧ (y l).2 ≤ V
  sd : 0 ≤ (x l).1 * (y l).1
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → (V - 1 / 2 ≤ (x l).2 ∧ V - 1 / 2 ≤ (y l).2) ∨
    ((y l).2 = (x l).2 ∧ (x l).2 ≤ V - κ - 1 / 2 ∧ 2 / 5 ≤ |(y l).1| ∧ |(y l).1| ≤ |(x l).1|)

/-- A follower on its row is low. -/
theorem dn_low (h : Dn col x y V p) : (x p).2 ≤ V - 3 / 2 := by
  have := h.2; rw [row_eq] at this; linarith [rr_one col p]

namespace Bnd

theorem move (I : Bnd x y l V κ) (H : Mv x y x') : Bnd x' y l V κ := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  refine ⟨fun j hj => ⟨H.ge (I.fx j hj).1 (I.fy j hj).1, H.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy,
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

/-- **A complete break is settled.** -/
theorem settled (c3 : 3 ≤ κ) (I : Bnd x y l V κ) (C : Fix col x y e l) (hp : p ≠ l) (hd : Dn col x y V p) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have low := dn_low hd
  have k3 : (3 : ℝ) ≤ κ := by exact_mod_cast c3
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨-, p2, p3, p4⟩ := (I.hh (.inl h1.le)).resolve_left fun h' => by
    have := h3 p (C.inn hp)
    linarith [h'.1]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact le_antisymm (p4.trans h1.le) p3⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- A follower gets a new target. -/
theorem put (I : Bnd x y l V κ) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h : V - κ - 1 / 2 ≤ (y' i).2 ∧ (y' i).2 ≤ V) : Bnd x y' l V κ := by
  have hl := hy l hi.symm
  refine ⟨I.fx, fun j hj => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.sd, by rw [hl]; exact I.hh⟩
  by_cases h' : j = i
  · rw [h']; exact h
  · rw [hy j h']; exact I.fy j hj

/-- The leader gets a new target near the level. -/
theorem near (I : Bnd x y l V κ) (hy : ∀ j, j ≠ l → y' j = y j) (h : V - 1 / 2 ≤ (x l).2) (h1 : V - 1 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ V) (h2 : 0 ≤ (x l).1 * (y' l).1) : Bnd x y' l V κ :=
  ⟨I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, ⟨by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)], h1.2⟩, h2, fun _ => .inl ⟨h, h1.1⟩⟩

/-- **The leader breaks.** -/
theorem brk (I : Bnd x y l V κ) (C : Fix col x y e l) (ck : (palette col).card = κ) (c3 : 3 ≤ κ) (hp : p ≠ l) (hd : Dn col x y V p) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (K : Brk col x l (y' l)) : Bnd x y' l V κ := by
  have low := dn_low hd
  have kk : ((palette col).card : ℝ) = κ := by rw [ck]
  have k3 : (3 : ℝ) ≤ κ := by exact_mod_cast c3
  have high : |(x l).1| ≤ 2 / 5 → V - 1 / 2 ≤ (x l).2 := fun hx => by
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
  refine ⟨I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, ⟨?_, K.le.trans I.xl.2⟩, ?_, fun hp' => ?_⟩
  · have := K.ge (V - κ - 1 / 2) (fun j hj => (I.fx j hj).1) (by rw [kk]; linarith [I.xl.1])
    rw [kk] at this; linarith
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  by_cases hx : |(x l).1| ≤ 2 / 5
  · left
    have p1 := high hx
    refine ⟨p1, ?_⟩
    rcases hx.lt_or_eq with hlt | heq
    · by_contra hlt'
      have := K.dn hlt (by linarith [not_le.1 hlt']) p hp
      linarith
    · have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at heq; norm_num at heq
      rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd ((K.out h0).far heq.ge) (not_le.2 h)
      · rw [h]; exact p1
      · rw [h]; exact p1
  · rw [not_le] at hx
    have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at hx; norm_num at hx
    have hz := hp'.resolve_left (not_le.2 hx)
    have hfa := (K.out h0).far hx.le
    obtain ⟨β, s, w, t, -, -, hw, ⟨e1, e2⟩, -, hB⟩ := SevenOddExact.breaks_home C (fun h => by linarith [near h0 h]) hW
      (fun H h => by have := (h.2.1 0 l C.hl).1.2; rw [offs_mid] at this; linarith) hT
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
    · exact absurd h hx.ne'
    · rw [kk] at h
      exact .inr ⟨by rw [e2, ht]; ring, by linarith [hw p hp], hfa, hz.trans hx.le⟩
    · exact absurd h.1 (not_lt.2 hx.le)
    · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith

end Bnd

/-- Near the middle column and near the level a break goes sideways. -/
theorem brk_flat (K : Brk col x l z) (hp : p ≠ l) (hd : Dn col x y V p) (h : |(x l).1| < 2 / 5) (h' : V - 1 / 3 ≤ (x l).2) : z.2 = (x l).2 :=
  le_antisymm K.le (not_lt.1 fun hlt => by linarith [K.dn h hlt p hp, dn_low hd])

/-! ## The leader -/

/-- **The leader** goes outwards at its height, or is on a ray of the service under `V`, or on the middle column at the level: `SevenOddSink.Rd`, with its height and what `SevenOddMates.Km` asks of it. -/
structure Ldr (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop where
  rd : Rd col x y l V
  dp : |(x l).1| < 2 / 5 → V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2
  md : (x l).1 = 0 → (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)
  hi : (x l).1 ≠ 0 → |(x l).1| < 2 / 5 → Hi col x l V

namespace Ldr

/-- On the middle column the target is not above the level, and at the level if it is not on a ray. -/
theorem move (L : Ldr col x y l V) (C : Fix col x y e l) (C' : Fix col x' y e l) (H : Mv x y x') : Ldr col x' y l V := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have f1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have f2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {p}, p ≠ l → signalFor col x' 0 V p = signalFor col x 0 V p := fun hp => by unfold signalFor; rw [C.same C' hp]
  rcases L.rd with ⟨h0, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, c3⟩ | ⟨h0, h1, h2⟩
  · have hm := h1.move b0 b1
    have hw := (h1.way b0 b1).1
    have hs := (out_step (x := x) h1 b0 b1).side
    rw [← hβ] at hm hw hs
    have o1 : (x' l).1 ≠ 0 := fun h' => by rw [h', mul_zero] at hs; exact lt_irrefl _ hs
    have o3 : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 ∧ (x' l).2 = (x l).2 := fun h => ⟨(hw h).1, by rw [f2, h2 (hw h).1]; ring⟩
    refine ⟨.inl ⟨o1, hm.mono fun j hj => hj.elim, fun h => by rw [(o3 h).2]; exact h2 (o3 h).1⟩, fun h => ?_, fun h => absurd h o1, fun _ h => ?_⟩
    · rw [(o3 h).2]; exact L.dp (o3 h).1
    · rcases L.hi h0 (o3 h).1 with h' | ⟨p, hp, g1, g2⟩
      · exact .inl (by rw [(o3 h).2]; exact h')
      · exact .inr ⟨p, hp, by rw [sg hp]; exact same_side (by rw [mul_comm]; exact hs) g1, by rw [sg hp, (o3 h).2]; exact g2⟩
  · have s0 : 0 ≤ t + β * (t' - t) := by nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    have s1 : t + β * (t' - t) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
    have c4 : x' l = onWay 0 V (signalFor col x' 0 V p) (t + β * (t' - t)) := by rw [sg hp, hβ, ← way_ray, ← c1, ← c2]
    have c5 := (C.facts (p := signalFor col x 0 V p) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) rfl).2.2.2.1
    have mid : ∀ {P : ℝ × ℝ} {u : ℝ}, P = onWay 0 V (signalFor col x 0 V p) u → P.1 = 0 → P.2 = V := fun {P u} h h' => by
      have e1 : P.1 = u * (signalFor col x 0 V p).1 := by rw [h]; unfold onWay; simp only; ring
      rw [e1] at h'
      rw [h, (mul_eq_zero.1 h').resolve_right c5, onWay_zero]
    refine ⟨.inr (.inl ⟨p, hp, _, t', s0, s1, t0', t1', c4, by rw [sg hp]; exact c2, fun ht => ?_⟩), fun _ => ⟨(C'.ray hp s0 s1 c4).2.1, (C.ray hp t0' t1' c2).2.1⟩,
      fun h => ⟨mid (by rw [← sg hp]; exact c4) h, mid c2⟩, fun h _ => hi_ray C' hp s0 s1 c4 h⟩
    rcases t1.lt_or_eq with ht1 | ht1
    · left
      rcases b1.lt_or_eq with hb | hb
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
      · rw [hb] at ht; linarith
    · exact c3 ht1
  · obtain ⟨m1, m2⟩ := L.md h0
    have hy : (y l).2 = V := h2.elim m2 fun h => h.trans m1
    have hx : (x' l).2 = V := by rw [f2, hy, m1]; ring
    refine ⟨?_, fun _ => by rw [hx, hy]; constructor <;> linarith, fun _ => ⟨hx, fun _ => hy⟩, fun _ _ => .inl hx.ge⟩
    by_cases h0' : (x' l).1 = 0
    · exact .inr (.inr ⟨h0', by rw [hx, hy], .inr (by rw [hx, hy])⟩)
    · exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 (hy.trans m1.symm) (by rw [← hβ]; exact h0'), fun _ => by rw [hx, hy]⟩

/-- A follower gets a new target. -/
theorem put (L : Ldr col x y l V) (C : Fix col x y e l) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h : (x l).1 = 0 ∨ (y' i).2 ≤ (y i).2) : Ldr col x y' l V := by
  have hl := hy l hi.symm
  refine ⟨?_, by rw [hl]; exact L.dp, by rw [hl]; exact L.md, L.hi⟩
  unfold Rd
  rw [hl]
  rcases L.rd with h1 | ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, c3⟩ | h1
  · exact .inl h1
  · refine .inr (.inl ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, fun ht => (c3 ht).imp_right fun h4 => ?_⟩)
    by_cases hpi : p = i
    · subst hpi
      refine (h.resolve_left fun h0 => ?_).trans h4
      rw [ht, onWay_one] at c1
      exact (C.facts (p := x l) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) c1).2.2.2.1 h0
    · rw [hy p hpi]; exact h4
  · exact .inr (.inr h1)

/-- **At a signal point that is not the right one, or on the way from it, the leader goes outwards.** -/
theorem ring (L : Ldr col x y l V) (C : Fix col x y e l) (hj : j ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 V (x j).1 k)
    (h : k ≠ rr col j ∨ (y l ≠ x l ∧ rowOf col V j < (y j).2)) : Out (x l) (y l) (fun _ : Fin n => False) x := by
  obtain ⟨f1, -, -, f4, -⟩ := C.facts hj k1 k2 hs
  rcases L.rd with ⟨-, h1, -⟩ | ⟨p, hp, t, t', t0, t1, -, -, c1, c2, c3⟩ | ⟨h1, -⟩
  · exact h1
  · exfalso
    have r1 := (C.ray hp t0 t1 c1).1
    rw [f1] at r1
    have ht : t = 1 := by nlinarith
    have c1' := c1
    rw [ht, onWay_one] at c1'
    obtain ⟨rfl, hk⟩ := C.dec hj hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs c1'
    rcases h with h | ⟨h, h'⟩
    · exact h hk
    · rcases c3 ht with h4 | h4
      · exact h (by rw [c2, c1, ht, h4])
      · rw [row_eq] at h'; linarith
  · exact absurd h1 f4

end Ldr

/-! ## The leader has left for ever -/

/-- **The leader has left for ever**, with the call of `g`; `p` and `q` rest on their rows.  As `SevenOddHeld.Ex`, but the other followers may rise, and the leader may still rest at a **wrong** signal point. -/
structure Gone (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (g p q : Fin n) : Prop where
  b : Bnd x y l V (palette col).card
  gl : g ≠ l
  pl : p ≠ l
  ql : q ≠ l
  pg : p ≠ g
  qg : q ≠ g
  pq : p ≠ q
  hp : Dn col x y V p
  hq : Dn col x y V q
  dh : |(x l).1| < 2 / 5 → V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  dx : 1 / 9 ≤ rad V (x l)
  ca : rad V (x l) = 1 / 9 → ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 V (x g).1 k ∧ (y l = x l → k ≠ rr col g)

namespace Gone

theorem move (E : Gone col x y l V g p q) (C : Fix col x y e l) (H : Mv x y x') (C' : Fix col x' y e l) : Gone col x' y l V g p q := by
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have hs := out_step (x := x) E.ou b0 b1
  have hm := E.ou.move b0 b1
  have hw := (E.ou.way b0 b1).1
  rw [← hβ] at hs hm hw
  have fp := H.fix E.hp.1
  have fq := H.fix E.hq.1
  have hr := rad_ge hs E.b.xl.2
  refine ⟨E.b.move H, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [fp]; exact E.hp.1, by rw [fp]; exact E.hp.2⟩, ⟨by rw [fq]; exact E.hq.1, by rw [fq]; exact E.hq.2⟩, fun h => ?_, fun h' => ?_,
    hm.mono fun j hj => hj.elim, ?_, fun h' => ?_⟩
  · obtain ⟨p1, p2⟩ := E.dh (hw h).1
    exact ⟨H.ge p1 p2, p2⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hr with hr | hr
    · exact E.dx.trans hr
    · linarith
  · have h1 : rad V (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) E.dx
      · linarith
    obtain ⟨k, k1, k2, k3, k4⟩ := E.ca h1
    have hx := rad_eq hs (C.facts E.gl k1 k2 k3).2.1 h1 h'.le
    exact ⟨k, k1, k2, by rw [hx, C.same C' E.gl]; exact k3, fun h => k4 (h.trans hx)⟩

/-- **A follower looks.**  Only the call of `g` can be repeated, and only from the signal point. -/
theorem foll (E : Gone col x y l V g p q) (C : Fix col x y e l) (_c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : Gone col x y' l V g p q ∧ (y' = y ∨ (i = g ∧ rad V (x l) = 1 / 9)) := by
  have hyl : y' l = y l := hy l hi.symm
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl E.o0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    exact ⟨by rw [this]; exact E, .inl this⟩
  obtain ⟨c1, c2, c4, -, c5⟩ := C.facts hi k1 k2 k3
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain rfl : Ξ = V := by
    by_cases h : p = i
    · exact lev (.inr E.hq.2) (hG q E.ql fun h' => E.pq (h.trans h'.symm)) c4.le c2.le E.b.xl.2 fun _ => (E.dh hlt).1
    · exact lev (.inr E.hp.2) (hG p E.pl h) c4.le c2.le E.b.xl.2 fun _ => (E.dh hlt).1
  obtain ⟨k', k1', k2', k3', -⟩ := E.ca c1
  obtain ⟨rfl, -⟩ := C.dec hi E.gl k1 k2 k1' k2' k3 k3'
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hb : Bnd x y' l Ξ (palette col).card := E.b.put hi hy ⟨by unfold row at z2; linarith, z3.trans r2⟩
  refine ⟨⟨hb, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [hy p E.pg]; exact E.hp.1, E.hp.2⟩, ⟨by rw [hy q E.qg]; exact E.hq.1, E.hq.2⟩, by rw [hyl]; exact E.dh, E.o0,
    by rw [hyl]; exact E.ou, E.dx, by rw [hyl]; exact E.ca⟩, .inr ⟨rfl, c1⟩⟩

/-- **The leader looks.**  Its view is not good. -/
theorem lead (E : Gone col x y l V g p q) (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l δ (y' l)) : Gone col x y' l V g p q := by
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hSnd, -⟩
  · exact (C.no_home hW E.pl (.inr E.hp.2) E.b.xl.2 (fun _ hlt => (E.dh hlt).1) h0 h1 h2 h3).elim
  · refine ⟨E.b.brk C rfl c3 E.pl E.hp hW hyl hy hT K, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [hy p E.pl]; exact E.hp.1, E.hp.2⟩, ⟨by rw [hy q E.ql]; exact E.hq.1, E.hq.2⟩, fun h => ?_, E.o0,
      (K.out E.o0).mono fun j hj => hj.elim, E.dx, fun h => ?_⟩
    · rw [brk_flat K E.pl E.hp h (E.dh h).1]; exact ⟨(E.dh h).1, (E.dh h).1⟩
    · obtain ⟨k, k1, k2, k3, k4⟩ := E.ca h
      exact ⟨k, k1, k2, k3, fun _ => k4 hyl⟩
  · exfalso
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl E.o0 hSnd
    obtain ⟨rfl, q', hq', t, t0, t1, ht⟩ := C.srv_lev E.pl E.ql E.pq (.inr E.hp.2) (.inr E.hq.2) hS E.b.xl.2 fun _ hlt => (E.dh hlt).1
    have r1 := (C.ray hq' t0 t1 ht).1
    have r2 := E.dx
    have ht1 : t = 1 := by nlinarith
    obtain ⟨k, k1, k2, k3, k4⟩ := E.ca (by rw [r1, ht1]; norm_num)
    rw [ht1, onWay_one] at ht
    obtain ⟨rfl, hk⟩ := C.dec E.gl hq' k1 k2 (rk_pos (mem_palette col q')) (rk_le _ _) k3 ht
    exact k4 hyl hk

/-- On its way from the circle the leader goes outside it. -/
theorem far (E : Gone col x y l V g p q) (C : Fix col x y e l) (h : y l ≠ x l ∨ 1 / 9 < rad V (x l)) : 1 / 9 < rad V (y l) := by
  have key : 1 / 9 < rad V (x l) → 1 / 9 < rad V (y l) := fun h => by
    rcases rad_ge E.ou E.b.xl.2 with h' | h' <;> linarith
  rcases E.dx.eq_or_lt with h1 | h1
  · obtain ⟨k, k1, k2, k3, -⟩ := E.ca h1.symm
    rcases h with h | h
    · exact not_le.1 fun h' => h (rad_eq E.ou (C.facts E.gl k1 k2 k3).2.1 h1.symm h')
    · exact key h
  · exact key h1

end Gone

/-! ## A follower above its row -/

/-- **A low follower**: not above its row, with a target below it, by at most `1/10`, and outside the outermost columns. -/
def Lw (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (V : ℝ) (j : Fin n) : Prop :=
  (x j).2 ≤ rowOf col V j ∧ rowOf col V j - 1 / 10 ≤ (y j).2 ∧ (y j).2 < rowOf col V j ∧ (y j).2 ≤ (x j).2 ∧ ¬ Oc e j

/-- **The followers other than `i`.**  They rest on their rows; or one or two are low, the target of `i` is not below its row, and the price of the second low follower fits between `V` and `v`. -/
def Oth (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (V v : ℝ) : Prop :=
  (v = V ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j) ∨
    (rowOf col V i ≤ (y i).2 ∧ (V ≤ v ∧ v ≤ V + 3 / 50) ∧ ∃ a, ∃ L : Finset (Fin n), a ≠ l ∧ a ≠ i ∧ Lw col x y e V a ∧ L.card ≤ 1 ∧ (∀ j ∈ L, j ≠ l ∧ j ≠ i ∧ j ≠ a ∧ Lw col x y e V j) ∧
      (∀ j, j ≠ l → j ≠ i → j ≠ a → j ∉ L → Dn col x y V j) ∧ ∑ j ∈ L, wt n (palette col).card e j ≤ v - V)

/-- **`i` is above its row**, on its way down or up or at rest; the others are as in `Oth`, the leader as in `Ldr`. -/
structure Up (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (V v : ℝ) : Prop where
  il : i ≠ l
  b : Bnd x y l V (palette col).card
  ld : Ldr col x y l V
  hx : rowOf col V i < (x i).2
  hy : (y i).2 < V
  ot : Oth col x y e l i V v

theorem Lw.move (h : Lw col x y e V j) (H : Mv x y x') : Lw col x' y e V j := ⟨H.le h.1 h.2.2.1.le, h.2.1, h.2.2.1, H.ge h.2.2.2.1 le_rfl, h.2.2.2.2⟩

theorem dn_move (h : Dn col x y V j) (H : Mv x y x') : Dn col x' y V j := by
  have := H.fix h.1; exact ⟨by rw [this]; exact h.1, by rw [this]; exact h.2⟩

namespace Oth

theorem move (O : Oth col x y e l i V v) (H : Mv x y x') : Oth col x' y e l i V v := by
  rcases O with ⟨h, h'⟩ | ⟨h1, h2, a, L, a1, a2, a3, a4, a5, a6, a7⟩
  · exact .inl ⟨h, fun j j1 j2 => dn_move (h' j j1 j2) H⟩
  · exact .inr ⟨h1, h2, a, L, a1, a2, a3.move H, a4, fun j hj => ⟨(a5 j hj).1, (a5 j hj).2.1, (a5 j hj).2.2.1, (a5 j hj).2.2.2.move H⟩, fun j j1 j2 j3 j4 => dn_move (a6 j j1 j2 j3 j4) H, a7⟩

theorem put (O : Oth col x y e l i V v) (hy : ∀ j, j ≠ l → j ≠ i → y' j = y j) (h : rowOf col V i ≤ (y' i).2) : Oth col x y' e l i V v := by
  have lw : ∀ {j}, j ≠ l → j ≠ i → Lw col x y e V j → Lw col x y' e V j := fun h1 h2 h => by unfold Lw at h ⊢; rw [hy _ h1 h2]; exact h
  have dn : ∀ {j}, j ≠ l → j ≠ i → Dn col x y V j → Dn col x y' V j := fun h1 h2 h => by unfold Dn at h ⊢; rw [hy _ h1 h2]; exact h
  rcases O with ⟨h, h'⟩ | ⟨h1, h2, a, L, a1, a2, a3, a4, a5, a6, a7⟩
  · exact .inl ⟨h, fun j j1 j2 => dn j1 j2 (h' j j1 j2)⟩
  · exact .inr ⟨h, h2, a, L, a1, a2, lw a1 a2 a3, a4, fun j hj => ⟨(a5 j hj).1, (a5 j hj).2.1, (a5 j hj).2.2.1, lw (a5 j hj).1 (a5 j hj).2.1 (a5 j hj).2.2.2⟩, fun j j1 j2 j3 j4 => dn j1 j2 (a6 j j1 j2 j3 j4), a7⟩

/-- No other follower is above its row, and no other target is above its place. -/
theorem le (O : Oth col x y e l i V v) (hj : j ≠ l) (hji : j ≠ i) : (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := by
  have dn : Dn col x y V j → (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := fun h => ⟨h.2.le, by rw [h.1]⟩
  rcases O with ⟨-, h⟩ | ⟨-, -, a, L, -, -, a3, -, a5, a6, -⟩
  · exact dn (h j hj hji)
  · by_cases h1 : j = a
    · rw [h1]; exact ⟨a3.1, a3.2.2.2.1⟩
    by_cases h2 : j ∈ L
    · exact ⟨(a5 j h2).2.2.2.1, (a5 j h2).2.2.2.2.2.2.1⟩
    · exact dn (a6 j hj hji h1 h2)

/-- **Two followers that rest on their rows**, other than `i` and any `g`. -/
theorem pins (O : Oth col x y e l i V v) (h7 : 7 ≤ n) (g : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ Dn col x y V p) ∧ q ≠ l ∧ q ≠ i ∧ q ≠ g ∧ Dn col x y V q := by
  obtain ⟨a, L, hL, hD⟩ : ∃ a, ∃ L : Finset (Fin n), L.card ≤ 1 ∧ ∀ j, j ≠ l → j ≠ i → j ≠ a → j ∉ L → Dn col x y V j := by
    rcases O with ⟨-, h⟩ | ⟨-, -, a, L, -, -, -, a4, -, a6, -⟩
    · exact ⟨l, ∅, by simp, fun j j1 j2 _ _ => h j j1 j2⟩
    · exact ⟨a, L, a4, a6⟩
  have hc : 1 < ((Finset.univ \ insert l (insert i (insert a (insert g L)))) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff (insert l (insert i (insert a (insert g L)))) (Finset.univ : Finset (Fin n))
    have h2 := Finset.card_insert_le l (insert i (insert a (insert g L)))
    have h3 := Finset.card_insert_le i (insert a (insert g L))
    have h4 := Finset.card_insert_le a (insert g L)
    have h5 := Finset.card_insert_le g L
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hp hq
  exact ⟨p, q, hpq, ⟨hp.1, hp.2.1, hp.2.2.2.1, hD p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2⟩, hq.1, hq.2.1, hq.2.2.2.1, hD q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.2⟩

/-- **The level of a pattern** in which at most one follower `g` is missing. -/
theorem pat (O : Oth col x y e l i V v) (C : Fix col x y e l) (h7 : 7 ≤ n) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : M = V - 1 / 2 := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := O.pins h7 g
  have h1 := (hP.1 p ⟨p1, p3⟩).2
  have h2 := p4.2
  rw [row_eq] at h2
  refine le_antisymm (not_lt.1 fun hlt => ?_) (by linarith)
  have hc : 2 < ((Finset.univ \ insert l (insert i {g})) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff (insert l (insert i {g})) (Finset.univ : Finset (Fin n))
    have h2 := Finset.card_insert_le l (insert i {g})
    have h3 := Finset.card_insert_le i {g}
    rw [Finset.card_singleton] at h3
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ≠ g → (x j).2 ≠ M - rr col j := fun j hj h => by
    have := (O.le hj.1 hj.2.1).1
    rw [row_eq] at this; linarith
  exact SevenOddSink.three_far C ha.1 hb.1 hc.1 ab ac bc (hP.2 a b ⟨ha.1, ha.2.2⟩ ⟨hb.1, hb.2.2⟩ (off a ha) (off b hb)) (hP.2 a c ⟨ha.1, ha.2.2⟩ ⟨hc.1, hc.2.2⟩ (off a ha) (off c hc))

end Oth

/-! ## The ways out -/

/-- **The state of `SevenOddSink` and `SevenOddMates`**: a follower `a` not above its row has a target below it. -/
def Sunk (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (V v : ℝ) : Prop :=
  ∃ a P', v - V ≤ 3 / 50 ∧ Sk col x y e l v (v - V) V a P' l ∧ Km col x y e l V a l ∧ FewPaid n (palette col).card e l (v - V) P' ∧ InnPaid n (palette col).card e l (v - V) P'

/-- **All followers rest on their rows.** -/
structure Rows (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop where
  b : Bnd x y l V (palette col).card
  ld : Ldr col x y l V
  dn : ∀ j, j ≠ l → Dn col x y V j

/-- **Seven robots have at most three colours**, since every colour is used twice. -/
theorem three_of (C : Fix col x y e l) (h7 : n = 7) (c3 : 3 ≤ (palette col).card) : (palette col).card = 3 := by
  have h1 := Finset.card_eq_sum_card_image col (Finset.univ : Finset (Fin n))
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.image col) (fun b => (Finset.univ.filter fun i => col i = b).card) 2 fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j, hj, hc⟩ := C.tw i
    exact Finset.one_lt_card.2 ⟨i, by simp, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, hj.symm⟩
  rw [← h1, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  change 3 ≤ (Finset.univ.image col).card at c3
  change (Finset.univ.image col).card = 3
  omega

/-- Seven robots, or more and nothing is paid. -/
theorem sz (h : n = 7 ∨ 7 ≤ n ∧ v = V) : 7 ≤ n := h.elim Eq.ge And.left

theorem sunk_of (C : Fix col x y e l) (h7 : n = 7 ∨ 7 ≤ n ∧ v = V) (c3 : 3 ≤ (palette col).card) (B : Bnd x y l V (palette col).card) (L : Ldr col x y l V) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (ha : a ≠ l) (hx : (x a).2 ≤ rowOf col V a)
    (hy : (y a).2 < rowOf col V a) (P' : Finset (Fin n)) (hP : ∀ j ∈ P', j ≠ l ∧ Lw col x y e V j) (ho : ∀ j, j ≠ l → j ≠ a → j ∉ P' → Dn col x y V j)
    (hS : ∑ j ∈ P', wt n (palette col).card e j ≤ v - V) : Sunk col x y e l V v := by
  have hr := rr_one col
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast c3
  have e0 : v - (v - V) = V := by ring
  have hx' := hx
  have hy' := hy
  rw [row_eq] at hx' hy'
  have price : FewPaid n (palette col).card e l (v - V) P' ∧ InnPaid n (palette col).card e l (v - V) P' := by
    rcases h7 with h7 | ⟨h7, rfl⟩
    · have c3 := three_of C h7 c3
      exact ⟨fun Q q1 q2 q3 => lt_of_le_of_lt (by linarith) ((SevenOddSink.dear_seven h7 c3 C).few P' Q q1 q2 q3),
        fun Q q1 q2 f hf g hg q3 q4 q5 => lt_of_le_of_lt (by linarith) (SevenOddMates.inn_seven C h7 c3 P' Q q1 q2 f hf g hg q3 q4 q5)⟩
    · rw [sub_self]
      exact ⟨fun Q _ q2 q3 => Finset.sum_pos (fun j hj => SevenOddSink.wt_pos C (q2 j hj)) (Finset.card_pos.1 (by omega)),
        fun Q _ q2 f hf _ _ _ _ _ => Finset.sum_pos (fun j hj => SevenOddSink.wt_pos C (q2 j hj)) ⟨f, hf⟩⟩
  refine ⟨a, P', by linarith, ?_, ?_, price⟩
  · refine ⟨by linarith, by linarith, ?_, ⟨by linarith, hv.1⟩, fun j hj => ?_, ⟨B.xl.2, B.yl.2⟩, L.dp, hx', fun j j1 j2 => ?_, fun j j1 j2 _ j4 => .inr (ho j j1 j2 j4), fun j hj => (hP j hj).1, hS, .inl ⟨rfl, L.rd⟩⟩
    · rw [e0]
      refine ⟨ha, by linarith [hr a], hy', fun j hj => ?_, fun j hj => ?_, ?_, ?_, B.sd, fun h => ?_⟩
      · constructor <;> linarith [(B.fx j hj).1, (B.fx j hj).2]
      · constructor <;> linarith [(B.fy j hj).1, (B.fy j hj).2]
      · constructor <;> linarith [B.xl.1, B.xl.2]
      · constructor <;> linarith [B.yl.1, B.yl.2]
      · rcases B.hh h with h | ⟨h1, h2, h3⟩
        · exact .inl h
        · exact .inr ⟨h1, by linarith, h3⟩
    · exact ⟨⟨by linarith [(B.fx j hj).1], (B.fx j hj).2⟩, by linarith [(B.fy j hj).1], (B.fy j hj).2⟩
    · left
      by_cases h : j ∈ P'
      · exact (hP j h).2.2.2.2.1
      · rw [(ho j j1 j2 h).1]
  · refine ⟨L.md, L.hi, fun h => absurd rfl h, fun j j1 j2 _ => ?_⟩
    by_cases h : j ∈ P'
    · obtain ⟨-, w1, w2, -, w4⟩ := (hP j h).2
      rw [row_eq] at w1
      exact ⟨fun h => absurd h w4, fun h1 => by rw [h1] at w1; push_cast at w1; linarith⟩
    · obtain ⟨h1, h2⟩ := ho j j1 j2 h
      rw [row_eq] at h2
      exact ⟨fun _ => by rw [h1, h2], fun h3 => by rw [h3] at h2; push_cast at h2; rw [h1]; linarith⟩

/-! ## The events -/

namespace Up

variable (U : Up col x y e l i V v) (C : Fix col x y e l) (h7 : n = 7 ∨ 7 ≤ n ∧ v = V)
include U C h7

/-- **While `i` is above its row no other robot can read a pattern**: neither another follower nor the leader. -/
theorem no_pat (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : g = i := by
  by_contra h
  have h1 := U.ot.pat C (sz h7) hP
  have h2 := (hP.1 i ⟨U.il, Ne.symm h⟩).2
  have h3 := U.hx
  rw [row_eq] at h3; linarith

/-- **A move**: `i` stays above its row, or a state is reached from which the end is known. -/
theorem move (c3 : 3 ≤ (palette col).card) (C' : Fix col x' y e l) (H : Mv x y x') : Up col x' y e l i V v ∨ Sunk col x' y e l V v ∨ (v = V ∧ Rows col x' y l V) := by
  have B := U.b.move H
  have L := U.ld.move C C' H
  have O := U.ot.move H
  by_cases h : rowOf col V i < (x' i).2
  · exact .inl ⟨U.il, B, L, h, U.hy, O⟩
  right
  have hx := U.hx
  have rest : rowOf col V i ≤ (y i).2 → Dn col x' y V i := fun hy => by
    have h1 : (x' i).2 = rowOf col V i := le_antisymm (not_lt.1 h) (H.ge hx.le hy)
    have h2 : (y i).2 = rowOf col V i := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hy
      obtain ⟨β, b0, b1, hβ⟩ := H i
      have : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hβ]; rfl
      rcases b1.lt_or_eq with hb | hb
      · nlinarith [mul_nonneg b0 (sub_pos.2 hlt).le, mul_pos (sub_pos.2 hb) (sub_pos.2 hx)]
      · rw [hb] at this; linarith
    exact ⟨Prod.ext (C'.yx U.il) (h2.trans h1.symm), h1⟩
  rcases O with ⟨hv, hD⟩ | ⟨h1, h2, a, P, a1, a2, a3, -, a5, a6, a7⟩
  · by_cases hy : (y i).2 < rowOf col V i
    · left
      refine sunk_of C' h7 c3 B L ⟨hv.ge, by linarith⟩ U.il (not_lt.1 h) hy ∅ (by simp) (fun j j1 j2 _ => hD j j1 j2) (by simp [hv])
    · refine .inr ⟨hv, B, L, fun j hj => ?_⟩
      by_cases hji : j = i
      · rw [hji]; exact rest (not_lt.1 hy)
      · exact hD j hj hji
  · left
    refine sunk_of C' h7 c3 B L h2 a1 a3.1 a3.2.2.1 P (fun j hj => ⟨(a5 j hj).1, (a5 j hj).2.2.2⟩) (fun j j1 j2 j3 => ?_) a7
    by_cases hji : j = i
    · rw [hji]; exact rest h1
    · exact a6 j j1 hji j2 j3

omit C in
/-- The level of a call. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) : Ξ = V := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := U.ot.pins (sz h7) g
  exact lev (.inr p4.2) (hG p p1 p3) h1 h2 U.b.xl.2 fun _ => (U.ld.dp hlt).1

omit C h7 in
theorem same (h : y' = y) : Up col x y' e l i V v := by rw [h]; exact U

/-- The call of `g`, from a point that the leader leaves for ever. -/
theorem gone (hg : g ≠ l) (hy : ∀ j, j ≠ g → y' j = y j) (hb : Bnd x y' l V (palette col).card) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 V (x g).1 k)
    (hr : k ≠ rr col g ∨ (y l ≠ x l ∧ rowOf col V g < (y g).2)) : ∃ p q, Gone col x y' l V g p q := by
  obtain ⟨p, q, pq, ⟨p1, -, p3, p4⟩, q1, -, q3, q4⟩ := U.ot.pins (sz h7) g
  obtain ⟨f1, -, -, f4, -⟩ := C.facts hg k1 k2 hs
  have hyl := hy l hg.symm
  exact ⟨p, q, hb, hg, p1, q1, p3, q3, pq, ⟨by rw [hy p p3]; exact p4.1, p4.2⟩, ⟨by rw [hy q q3]; exact q4.1, q4.2⟩, by rw [hyl]; exact U.ld.dp, f4, by rw [hyl]; exact U.ld.ring C hg k1 k2 hs hr, f1.ge,
    fun _ => ⟨k, k1, k2, hs, fun h => hr.resolve_right fun h' => h'.1 (hyl.symm.trans h)⟩⟩

/-- **`i` looks**: it stays, or it gets a last signal (the leader is on the middle column), or it gets the right call from a leader at rest; or the leader has left for ever. -/
theorem foll_i (_c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (Up col x y' e l i V v ∧ (y' = y ∨ (x l).1 = 0 ∨ y l = x l)) ∨ ∃ p q, Gone col x y' l V i p q := by
  have r3 : ((rr col i : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le (palette col) (col i)
  have still : y' i = x i → y' = y := fun h => funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj
  have hx := U.hx
  by_cases h0 : (x l).1 = 0
  · left
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 U.il hW hL with h | ⟨M, k, h⟩
    · exact ⟨U.same (still h), .inl (still h)⟩
    have hM := U.ot.pat C (sz h7) h.pat
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
    rw [row_eq] at hx
    have hk : ((k : ℕ) : ℝ) + 1 ≤ rr col i := by
      have : ((k : ℕ) : ℝ) < rr col i := by linarith [h.own.2]
      have : k < rr col i := by exact_mod_cast this
      exact_mod_cast this
    obtain ⟨z1, z2⟩ := h.new
    exact ⟨⟨U.il, U.b.put U.il hy ⟨by linarith, by linarith⟩, U.ld.put C U.il hy (.inl h0), U.hx, by linarith, U.ot.put (fun j _ h => hy j h) (by rw [row_eq]; linarith)⟩, .inr (.inl h0)⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 U.il hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl ⟨U.same (still h), .inl (still h)⟩
  by_cases hz : (y' i).2 = (x i).2
  · have := still (Prod.ext z1 hz); exact .inl ⟨U.same this, .inl this⟩
  obtain ⟨-, c2, c4, -, c5⟩ := C.facts U.il k1 k2 k3
  obtain rfl : Ξ = V := U.level h7 hG c4.le c2.le (by linarith)
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hb : Bnd x y' l Ξ (palette col).card := U.b.put U.il hy ⟨by unfold row at z2; linarith, z3.trans r2⟩
  by_cases hc : k = rr col i ∧ y l = x l
  · refine .inl ⟨⟨U.il, hb, U.ld.put C U.il hy (.inr (by rw [hyi]; exact z3)), hx, lt_of_lt_of_le (lt_of_le_of_ne z3 hz) r2, U.ot.put (fun j _ h => hy j h) ?_⟩, .inr (.inr hc.2)⟩
    rw [hc.1] at z2; exact z2
  · refine .inr (U.gone C h7 U.il hy hb k1 k2 k3 ?_)
    by_cases h : k = rr col i
    · exact .inr ⟨fun h' => hc ⟨h, h'⟩, by rw [hyi]; exact hx⟩
    · exact .inl h

/-- **Another follower looks**: it stays, or it is called for a wrong rank and the leader has left for ever. -/
theorem foll_j (_c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hj : j ≠ l) (hji : j ≠ i) (hyj : y j = x j) (hy : ∀ g, g ≠ j → y' g = y g) (hL : Look col x j (y' j)) :
    y' = y ∨ ∃ p q, Gone col x y' l V j p q := by
  have still : y' j = x j → y' = y := fun h => funext fun g => by
    by_cases hg : g = j
    · rw [hg, h, hyj]
    · exact hy g hg
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨M, k, h⟩
    · exact .inl (still h)
    · exact absurd (U.no_pat C h7 h.pat) hji
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  by_cases hz : (y' j).2 = (x j).2
  · exact .inl (still (Prod.ext z1 hz))
  obtain ⟨-, c2, c4, -, c5⟩ := C.facts hj k1 k2 k3
  obtain rfl : Ξ = V := U.level h7 hG c4.le c2.le (by linarith)
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  refine .inr (U.gone C h7 hj hy (U.b.put hj hy ⟨by unfold row at z2; linarith, z3.trans r2⟩) k1 k2 k3 (.inl fun h => ?_))
  have h1 := (U.ot.le hj hji).1
  have h2 : row Ξ k = rowOf col Ξ j := by rw [h]; rfl
  exact hz (le_antisymm z3 (h1.trans (by rw [← h2]; exact z2)))

/-- **The leader looks.**  If `i` is below the level, its view is not good: it goes sideways or outwards, or stays. -/
theorem lead (c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    Up col x y' e l i V v ∧ ((x i).2 < V → ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ ((x l).1 = 0 → (y' l).2 = V)) := by
  obtain ⟨p, -, -, ⟨p1, p2, -, p4⟩, -⟩ := U.ot.pins (sz h7) i
  have mk : Bnd x y' l V (palette col).card → Ldr col x y' l V → Up col x y' e l i V v := fun B L => by
    refine ⟨U.il, B, L, U.hx, by rw [hy i U.il]; exact U.hy, ?_⟩
    rcases U.ot with h | h
    · exact Oth.move (x := x) (.inl ⟨h.1, fun j j1 j2 => by have := h.2 j j1 j2; unfold Dn at this ⊢; rw [hy j j1]; exact this⟩) fun j => ⟨0, le_rfl, zero_le_one, by unfold partWay; simp⟩
    · exact Oth.put (.inr h) (fun j j1 _ => hy j j1) (by rw [hy i U.il]; exact h.1)
  -- a good view needs `i` on the level
  have top : (∀ j, j ≠ l → Gd col x V j) → ¬ (x i).2 < V := fun hG h => by
    rcases hG i U.il with h' | h'
    · exact absurd h' h.ne
    · exact absurd h' U.hx.ne'
  by_cases hz : y' l = x l
  · have hs : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    refine ⟨U.same hs, fun _ => ⟨fun h0 => by rw [hz]; exact Out.self h0, fun h0 => by rw [hz]; exact (U.ld.md h0).1⟩⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (C.no_home hW p1 (.inr p4.2) U.b.xl.2 (fun _ hlt => (U.ld.dp hlt).1) h0 h1 h2 h3).elim
  · have B := U.b.brk C rfl c3 p1 p4 hW hyl hy hT K
    have fl : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 := fun h => brk_flat K p1 p4 h (U.ld.dp h).1
    by_cases h0 : (x l).1 = 0
    · obtain ⟨m1, -⟩ := U.ld.md h0
      have h1 : (y' l).2 = V := (fl (by rw [h0, abs_zero]; norm_num)).trans m1
      exact ⟨mk B ⟨.inr (.inr ⟨h0, by rw [h1, m1], .inr (h1.trans m1.symm)⟩), fun _ => by rw [h1, m1]; constructor <;> linarith, fun _ => ⟨m1, fun _ => h1⟩, U.ld.hi⟩, fun _ => ⟨fun h => absurd h0 h, fun _ => h1⟩⟩
    · have hO := (K.out h0).mono (F' := fun _ : Fin n => False) (s := x) fun j hj => hj.elim
      exact ⟨mk B ⟨.inl ⟨h0, hO, fl⟩, fun h => by rw [fl h]; exact ⟨(U.ld.dp h).1, (U.ld.dp h).1⟩, fun h => absurd h h0, U.ld.hi⟩, fun _ => ⟨fun _ => hO, fun h => absurd h h0⟩⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, q, hq, hG, t, t', t0, t1, t0', t1', c1, c2, c4⟩ := SevenOddSink.serve C h0 hS hSd hz
    obtain ⟨-, a1, a2, a3⟩ := C.ray hq t0 t1 c1
    obtain rfl : Ξ = V := U.level h7 (g := i) (fun j h _ => hG j h) a1 a2 (by linarith)
    obtain ⟨-, b1, b2, -⟩ := C.ray hq t0' t1' c2
    have q1 : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [c1]; unfold onWay; simp only; ring
    have q2 : (y' l).1 = t' * (signalFor col x 0 Ξ q).1 := by rw [c2]; unfold onWay; simp only; ring
    refine ⟨mk (U.b.near hy (by linarith) ⟨by linarith, b2⟩ ?_) ⟨.inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', c1, c2, fun ht => .inr ?_⟩), fun _ => ⟨a1, b1⟩, fun h => absurd h h0, U.ld.hi⟩, fun h => absurd h (top hG)⟩
    · rw [q1, q2]
      have := mul_nonneg (mul_nonneg t0 t0') (mul_self_nonneg (signalFor col x 0 Ξ q).1)
      linarith
    · have h1 := c4 ht
      have hqi : q ≠ i := fun h => U.hx.ne' (by rw [← h]; exact h1)
      rw [hy q hq]
      have h2 := (U.ot.le hq hqi).2
      rw [h1, row_eq] at h2; exact h2
  have nP : ∀ M, ¬ Pat col x (fun j => j ≠ l) M := fun M hP => p2 (U.no_pat C h7 (g := p) (hP.mono fun j hj => hj.1))
  obtain ⟨m1, -⟩ := U.ld.md h0
  have hG := (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left fun ⟨M, hP⟩ => nP M hP
  rw [m1] at hG
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  obtain ⟨Ξ, hG', β, b0, b1, h⟩ := hSd.resolve_left fun ⟨M, hP, _⟩ => nP M hP
  obtain ⟨p₁, p₂, h1, h2, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG p₁ h1) (hG p₂ h2) (hG' p₁ h1) (hG' p₂ h2) hne
  rcases h with ⟨-, -, q, hq, h3⟩ | ⟨h1, -⟩ | ⟨-, h3⟩
  · obtain ⟨-, c1, c2, -⟩ := C.ray hq b0 b1 h3
    have c4 := (C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
    have q2 : (y' l).1 = β * (signalFor col x 0 Ξ q).1 := by rw [h3]; unfold onWay; simp only; ring
    refine ⟨mk (U.b.near hy (by linarith) ⟨by linarith, c2⟩ (by rw [h0, zero_mul])) ⟨.inr (.inl ⟨q, hq, 0, β, le_rfl, zero_le_one, b0, b1, by rw [onWay_zero]; exact Prod.ext h0 m1, h3, fun h => absurd h zero_ne_one⟩),
      fun _ => ⟨by linarith, c1⟩, fun _ => ⟨m1, fun h => ?_⟩, U.ld.hi⟩, fun h => absurd h (top hG)⟩
    rw [h3, (mul_eq_zero.1 (q2.symm.trans h)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), Ξ) = x l := Prod.ext h0.symm m1.symm
    rw [h3, this]; exact mix_self _ _

end Up

/-! ## One event -/

/-- **One event**: a move of any robots with the same targets, or a *Look* of one robot at rest. -/
def Ev (col : Fin n → Fin m) (x y x' y' : Fin n → ℝ × ℝ) (δ : ℝ) : Prop :=
  (y' = y ∧ Mv x y x') ∨ ∃ i, y i = x i ∧ x' = x ∧ (∀ j, j ≠ i → y' j = y j) ∧ Turn col x i δ (y' i)

theorem look_of (h : Turn col x i δ z) : Look col x i z := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := h
  exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩

/-- **One event after the leader has left.**  The other followers stop for good; once the leader is on its way outside the circle this holds for `g` too. -/
theorem Gone.step (E : Gone col x y l V g p q) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c3 : 3 ≤ (palette col).card) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' δ) :
    Gone col x' y' l V g p q ∧ (∀ j, j ≠ l → y j = x j → (j = g → 1 / 9 < rad V (x l)) → y' j = x' j) ∧ (1 / 9 < rad V (y l) → 1 / 9 < rad V (y' l)) ∧
      (1 / 9 < rad V (x l) → 1 / 9 < rad V (x' l)) := by
  rcases H with ⟨rfl, H⟩ | ⟨i, hyi, rfl, hy, hT⟩
  · refine ⟨E.move C H C', fun j _ h _ => by rw [H.fix h, h], id, fun h => ?_⟩
    obtain ⟨β, b0, b1, hβ⟩ := H l
    rw [hβ]
    rcases rad_ge (out_step (x := x) E.ou b0 b1) E.b.xl.2 with h' | h' <;> linarith
  by_cases hi : i = l
  · subst hi
    have E' := E.lead C c3 hW hyi hy hT
    exact ⟨E', fun j hj h _ => by rw [hy j hj, h], fun h => E'.far C' (.inr (by rw [← hyi]; exact h)), id⟩
  · obtain ⟨E', h⟩ := E.foll C c3 hW hi hyi hy (look_of hT)
    refine ⟨E', fun j hj h1 h2 => ?_, fun h' => by rw [hy l (Ne.symm hi)]; exact h', id⟩
    rcases h with h | ⟨rfl, h⟩
    · rw [h, h1]
    · by_cases hji : j = i
      · exact absurd h (h2 hji).ne'
      · rw [hy j hji, h1]

/-- **The leader goes outwards, or is on the middle column and goes sideways or stays.** -/
def Om (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop := ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ (y l).2 = V)

/-- A way out of the state `Up`. -/
def Exit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (V v : ℝ) : Prop :=
  Sunk col x y e l V v ∨ (v = V ∧ Rows col x y l V) ∨ ∃ g p q, Gone col x y l V g p q

theorem Up.om (U : Up col x y e l i V v) (h : y l = x l) : Om x y l V := by
  by_cases h0 : (x l).1 = 0
  · exact .inr ⟨h0, (U.ld.md h0).2 (by rw [h]; exact h0)⟩
  · exact .inl ⟨h0, by rw [h]; exact Out.self h0⟩

/-- **One event while `i` is above its row**, and what it keeps. -/
theorem Up.step (U : Up col x y e l i V v) (C : Fix col x y e l) (C' : Fix col x' y' e l) (h7 : n = 7 ∨ 7 ≤ n ∧ v = V) (c3 : 3 ≤ (palette col).card) (hne : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (H : Ev col x y x' y' δ) : Exit col x' y' e l V v ∨ (Up col x' y' e l i V v ∧ (∀ j, j ≠ l → j ≠ i → y j = x j → y' j = x' j) ∧ ((x i).2 < V → (x' i).2 < V) ∧
      ((x i).2 < V → Om x y l V → Om x' y' l V) ∧ ((x i).2 < V → Om x y l V → ((x l).1 ≠ 0 ∨ (y l).1 ≠ 0) → ((x' l).1 ≠ 0 ∨ (y' l).1 ≠ 0)) ∧ (Om x y l V → (x l).1 ≠ 0 → (x' l).1 ≠ 0) ∧
      ((x l).1 ≠ 0 → (∀ j, j ≠ l → y j = x j) → y' i = x' i)) := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · rcases U.move C h7 c3 C' H with U' | h | h
    · right
      have side : Om x y' l V → (x l).1 ≠ 0 → (x' l).1 ≠ 0 ∧ Out (x' l) (y' l) (fun _ : Fin n => False) x' := fun O h0 => by
        obtain ⟨-, hO⟩ := O.resolve_right fun h => h0 h.1
        obtain ⟨β, b0, b1, hβ⟩ := id H l
        have hm := hO.move b0 b1
        rw [← hβ] at hm
        exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩
      refine ⟨U', fun j _ _ h => by rw [H.fix h, h], fun h => ?_, fun _ O => ?_, fun _ O h => ?_, fun O h => (side O h).1, fun _ h => by rw [H.fix (h i U.il), h i U.il]⟩
      · obtain ⟨β, b0, b1, hβ⟩ := H i
        have e2 : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [hβ]; rfl
        have := U.hy
        rcases b1.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 this.le), mul_pos (sub_pos.2 hb) (sub_pos.2 h)]
        · rw [e2, hb]; linarith
      · by_cases h0 : (x l).1 = 0
        · have h2 := (O.resolve_left fun h => h.1 h0).2
          by_cases h0' : (x' l).1 = 0
          · exact .inr ⟨h0', h2⟩
          · obtain ⟨β, b0, b1, hβ⟩ := H l
            exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 (h2.trans (U.ld.md h0).1.symm) (by rw [← hβ]; exact h0')⟩
        · exact .inl (side O h0)
      · by_cases h0 : (x l).1 = 0
        · exact .inr (h.resolve_left fun h => h h0)
        · exact .inl (side O h0).1
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
  by_cases hg : g = l
  · subst hg
    obtain ⟨U', hL⟩ := U.lead C h7 c3 hW hyg hy hT
    refine .inr ⟨U', fun j hj _ h => by rw [hy j hj, h], id, fun h _ => ?_, fun _ _ h => .inl ?_, fun _ h => h, fun _ h => by rw [hy i U.il, h i U.il]⟩
    · by_cases h0 : (x' g).1 = 0
      · exact .inr ⟨h0, (hL h).2 h0⟩
      · exact .inl ⟨h0, (hL h).1 h0⟩
    · rw [hyg] at h; exact h.elim id id
  have hyl := hy l (Ne.symm hg)
  by_cases hgi : g = i
  · subst hgi
    rcases U.foll_i C h7 c3 hW hyg hy (look_of hT) with ⟨U', h⟩ | ⟨p, q, h⟩
    · refine .inr ⟨U', fun j _ hj h => by rw [hy j hj, h], id, fun _ O => by unfold Om; rw [hyl]; exact O, fun _ _ => by rw [hyl]; exact id, fun _ h => h, fun h0 ha => ?_⟩
      rcases h with h | h | h
      · rw [h, hyg]
      · exact absurd h h0
      · exact absurd (funext fun j => by
          by_cases hj : j = l
          · rw [hj]; exact h
          · exact ha j hj) hne
    · exact .inl (.inr (.inr ⟨g, p, q, h⟩))
  · rcases U.foll_j C h7 c3 hW hg hgi hyg hy (look_of hT) with h | ⟨p, q, h⟩
    · exact .inr ⟨U.same h, fun j _ _ h' => by rw [h, h'], id, fun _ O => by rw [h]; exact O, fun _ _ => by rw [h]; exact id, fun _ h => h, fun _ ha => by rw [h, ha i U.il]⟩
    · exact .inl (.inr (.inr ⟨g, p, q, h⟩))

/-- **One event while all followers rest on their rows and the leader does not rest.** -/
theorem Rows.step (R : Rows col x y l V) (C : Fix col x y e l) (C' : Fix col x' y' e l) (h7 : 7 ≤ n) (_c3 : 3 ≤ (palette col).card) (hne : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h0 : (x l).1 ≠ 0) (H : Ev col x y x' y' δ) : Rows col x' y' l V ∨ ∃ g p q, Gone col x' y' l V g p q := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact .inl ⟨R.b.move H, R.ld.move C C' H, fun j hj => dn_move (R.dn j hj) H⟩
  by_cases hg : g = l
  · refine absurd (funext fun j => ?_) hne
    by_cases hj : j = l
    · rw [hj, ← hg]; exact hyg
    · exact (R.dn j hj).1
  have still : y' g = x' g → y' = y := fun h => funext fun j => by
    by_cases hj : j = g
    · rw [hj, h, hyg]
    · exact hy j hj
  have stay : y' = y → Rows col x' y' l V := fun h => by rw [h]; exact R
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hg hW (look_of hT) with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (stay (still h))
  by_cases hz : (y' g).2 = (x' g).2
  · exact .inl (stay (still (Prod.ext z1 hz)))
  obtain ⟨f1, c2, c4, f4, c5⟩ := C.facts hg k1 k2 k3
  obtain ⟨p, q, pq, ⟨p1, -, p3, p4⟩, q1, -, q3, q4⟩ := Oth.pins (e := e) (i := g) (v := V) (.inl ⟨rfl, fun j hj _ => R.dn j hj⟩) h7 g
  obtain rfl : Ξ = V := lev (.inr p4.2) (hG p p1 p3) c4.le c2.le R.b.xl.2 fun _ => (R.ld.dp (by linarith)).1
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hr : k ≠ rr col g := fun h => by
    have h2 : row Ξ k = rowOf col Ξ g := by rw [h]; rfl
    exact hz (le_antisymm z3 ((R.dn g hg).2.le.trans (by rw [← h2]; exact z2)))
  have hyl := hy l (Ne.symm hg)
  exact .inr ⟨g, p, q, R.b.put hg hy ⟨by unfold row at z2; linarith, z3.trans r2⟩, hg, p1, q1, p3, q3, pq, ⟨by rw [hy p p3]; exact p4.1, p4.2⟩, ⟨by rw [hy q q3]; exact q4.1, q4.2⟩,
    by rw [hyl]; exact R.ld.dp, f4, by rw [hyl]; exact R.ld.ring C hg k1 k2 k3 (.inl hr), f1.ge, fun _ => ⟨k, k1, k2, k3, fun _ => hr⟩⟩

/-- `SevenOddAfterLast.rest_mid`, without the rank of the leader. -/
theorem mid_of (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (hd : ∀ j, j ≠ l → Dn col x y V j) (h0 : (x l).1 = 0) (hx : (x l).2 = V) (hr : SevenOddSingle.Ray col x y l V ∨ (y l).2 = V) :
    (∃ b, SevenOddMany.Sl col x y l V b) ∨ ∃ p, SevenOddRank.Fp col x y l V ∅ p := by
  exact (SevenOddAfterLast.rest_mid C c3 hd h0 hx hr).imp (fun h => h.2) fun h => h.2

end state

/-! ## The end of a run -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i g p q : Fin w.1.n} {s t t₀ T : ℕ}

theorem persist {P : ℕ → Prop} {p T : ℕ} (h : P p) (st : ∀ t, p ≤ t → t < T → P t → P (t + 1)) : ∀ t, p ≤ t → t ≤ T → P t := fun t h1 => by
  induction t, h1 using Nat.le_induction with
  | base => exact fun _ => h
  | succ t h1 ih => exact fun h3 => st t h1 h3 (ih (by omega))

theorem not_soon {s' : ℕ} (hno : ¬ Soon r α c v s T) (h : s ≤ s') : ¬ Soon r α c v s' T := fun ⟨u, u1, u2, h3⟩ => hno ⟨u, h.trans u1, u2, h3⟩

variable (hno : ¬ Soon r α c (v * α) s T) (G : SevenOddHeld.Going r α c v e l (fun j => j ≠ l) s T)
include G

theorem ev_at (ht : s ≤ t) : Ev w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) :=
  event G.pos G.adm G.n5 G.two (G.stay t ht)

theorem idle_at (ht : s ≤ t) (h : r.Looks t i) : tgt r α c t i = plc r α c t i := (SevenOddHeld.look_turn G.pos G.adm G.n5 G.two (G.stay t ht) h).1

include hno

/-- **A state within the bounds that is not over soon** is not at rest and is no complete break. -/
theorem quiet (c3 : 3 ≤ (palette w.1.col).card) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (h1 : s ≤ t) (h2 : t ≤ T) (B : Bnd (plc r α c t) (tgt r α c t) l V (palette w.1.col).card) (hp : p ≠ l) (hd : Dn w.1.col (plc r α c t) (tgt r α c t) V p) :
    tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have hα := (G.stay s le_rfl).1
  have kk : (3 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast c3
  have C := G.fix h1
  have hN : NearRow r α (v * α) t := SevenOddEnter.near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, V - 3 * (palette w.1.col).card - 5 / 2 ≤ z ∧ z ≤ V → |z - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 := fun h => abs_le.2 ⟨by linarith [h.1, hv.2], by linarith [h.2, hv.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key B.xl, key B.yl⟩
    · have a1 := B.fx i hi
      have a3 := B.fy i hi
      exact ⟨key ⟨by linarith [a1.1], a1.2⟩, key ⟨by linarith [a3.1], a3.2⟩⟩
  exact ⟨fun h => hno ⟨t, h1, h2, .inr (SevenOddEnter.rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h2, .inl (.inr (.inl (B.settled c3 C hp hd h))), hN⟩⟩

omit hno G in
/-- All followers at rest and the leader at rest: not before the end. -/
theorem rest_all (h : tgt r α c t ≠ plc r α c t) (hf : ∀ j, j ≠ l → tgt r α c t j = plc r α c t j) (hl : tgt r α c t l = plc r α c t l) : False :=
  h (funext fun j => by
    by_cases hj : j = l
    · rw [hj]; exact hl
    · exact hf j hj)

/-- **After the leader has left for ever the run ends within five epochs.** -/
theorem gone_end (c3 : 3 ≤ (palette w.1.col).card) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (E : Gone w.1.col (plc r α c s) (tgt r α c s) l V g p q) (hE : r.EpochsBetween 5 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u4, e4, e5⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have Q : ∀ {t}, s ≤ t → t ≤ T → Gone w.1.col (plc r α c t) (tgt r α c t) l V g p q → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h2 E => quiet hno G c3 hv h1 h2 E.b E.pl E.hp
  have at_ := persist (T := T) (P := fun t => Gone w.1.col (plc r α c t) (tgt r α c t) l V g p q) E fun t h1 h2 E =>
    (E.step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) c3 (Q h1 h2.le E).2 (ev_at G h1)).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h2 : t < T) => ((at_ t h1 h2.le).step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) c3 (Q h1 h2.le (at_ t h1 h2.le)).2 (ev_at G h1)).2
  have F1 : ∀ j, j ≠ l → j ≠ g → ∀ t, u1 ≤ t → t ≤ T → tgt r α c t j = plc r α c t j := fun j hj hg t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := T) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (st (by omega) h2).1 j hj h fun h => absurd h hg) t (by omega) t2
  obtain ⟨p2, a1, a2, a3⟩ := looks_in e2 g
  have F2 := persist (T := T) (P := fun t => 1 / 9 < rad V (tgt r α c t l))
    ((at_ p2 (by omega) (by omega)).far (G.fix (by omega)) (.inl fun h => rest_all (Q (by omega) (by omega) (at_ p2 (by omega) (by omega))).1 (fun j hj => by
      by_cases hg : j = g
      · rw [hg]; exact idle_at G (by omega) a3
      · exact F1 j hj hg p2 a1 (by omega)) h)) fun t h1 h2 h => (st (by omega) h2).2.1 h
  obtain ⟨p3, b1, b2, b3⟩ := looks_in e3 l
  have F3 := persist (T := T) (P := fun t => 1 / 9 < rad V (plc r α c t l)) (by have := F2 p3 (by omega) (by omega); rwa [idle_at G (by omega) b3] at this) fun t h1 h2 h => (st (by omega) h2).2.2 h
  obtain ⟨p4, d1, d2, d3⟩ := looks_in e4 g
  have F4 := persist (T := T) (P := fun t => tgt r α c t g = plc r α c t g) (idle_at G (by omega) d3) fun t h1 h2 h => (st (by omega) h2).1 g E.gl h fun _ => F3 t (by omega) h2.le
  obtain ⟨p5, f1, f2, f3⟩ := looks_in e5 l
  refine rest_all (Q (by omega) (by omega) (at_ p5 (by omega) (by omega))).1 (fun j hj => ?_) (idle_at G (by omega) f3)
  by_cases hg : j = g
  · rw [hg]; exact F4 p5 (by omega) (by omega)
  · exact F1 j hj hg p5 (by omega) (by omega)

/-- **All followers rest on their rows and the leader is on the middle column**: the services of `SevenOddMany` or `SevenOddRank` begin. -/
theorem rows_mid (_ : 7 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (R : Rows w.1.col (plc r α c s) (tgt r α c s) l v) (h0 : (plc r α c s l).1 = 0) (hE : r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) s T) : False := by
  have hr : SevenOddSingle.Ray w.1.col (plc r α c s) (tgt r α c s) l v ∨ (tgt r α c s l).2 = v := by
    rcases R.ld.rd with ⟨h, -⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', b1, b2, -⟩ | ⟨-, -, h⟩
    · exact absurd h0 h
    · exact .inl ⟨q, hq, t, t', t0, t1, t0', t1', b1, b2⟩
    · exact .inr (h.elim (R.ld.md h0).2 fun h => h.trans (R.ld.md h0).1)
  rcases mid_of (G.fix le_rfl) c3 R.dn h0 (R.ld.md h0).1 hr with ⟨b, J⟩ | ⟨p, J⟩
  · have hE' : r.EpochsBetween (3 + 8 * (w.1.n * SevenOddShort.cap (δ / α) + 1)) s T := epochs_fewer hE (by
      have := Nat.mul_le_mul_left w.1.n (show SevenOddShort.cap (δ / α) ≤ (w.1.n + 1) * SevenOddShort.cap (δ / α) from Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      unfold SevenOddRank.time SevenOddRank.top
      omega)
    have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
    exact hno (SevenOddMany.fs_soon (b := b) G hv (.inr J) hE')
  · have hE' : r.EpochsBetween (8 * (SevenOddRank.top w.1.n (δ / α) + 1)) s T := epochs_fewer hE (by unfold SevenOddRank.time; omega)
    have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
    exact hno (SevenOddRank.fp_soon (B := ∅) (p := p) (q := l) (g₁ := l) (g₂ := l) G hv (.inl J) hE')

omit hno in
theorem later (ht : s ≤ t) : SevenOddHeld.Going r α c v e l (fun j => j ≠ l) t T :=
  ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun u hu => G.stay u (ht.trans hu), (G.fix ht).hl, G.crew, fun u u1 u2 B => G.goes u (ht.trans u1) u2 B⟩

/-- **All followers rest on their rows**: the end. -/
theorem rows_end (h7 : 7 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (R : Rows w.1.col (plc r α c s) (tgt r α c s) l v) (hE : r.EpochsBetween (1 + SevenOddRank.time w.1.n (δ / α)) s T) : False := by
  obtain ⟨u1, e1, e2⟩ := epochs_add 1 hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨p, p1, p2, p3⟩ := looks_in e1 l
  have hv : v ≤ v ∧ v ≤ v + 3 / 50 := ⟨le_rfl, by linarith⟩
  obtain ⟨p₀, -, -, ⟨q1, -⟩, -⟩ := Oth.pins (e := e) (i := l) (v := v) (.inl ⟨rfl, fun j hj _ => R.dn j hj⟩) h7 l
  have mid : ∀ t, s ≤ t → t ≤ u1 → Rows w.1.col (plc r α c t) (tgt r α c t) l v → (plc r α c t l).1 ≠ 0 := fun t t1 t2 R h0 =>
    rows_mid (not_soon hno t1) (later G t1) h7 c3 R h0 (epochs_earlier t2 e2)
  have Q : ∀ {t}, s ≤ t → t ≤ T → Rows w.1.col (plc r α c t) (tgt r α c t) l v → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h2 R => quiet hno G c3 hv h1 h2 R.b q1 (R.dn p₀ q1)
  have at_ := persist (T := u1) (P := fun t => Rows w.1.col (plc r α c t) (tgt r α c t) l v) R fun t h1 h2 R => by
    rcases R.step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) h7 c3 (Q h1 (by omega) R).1 (Q h1 (by omega) R).2 (mid t h1 h2.le R) (ev_at G h1) with h | ⟨g, p, q, h⟩
    · exact h
    · exfalso
      have G' : SevenOddHeld.Going r α c v e l (fun j => j ≠ l) (t + 1) T := later G (by omega)
      refine gone_end (not_soon hno (by omega)) G' c3 hv h (epochs_fewer (epochs_earlier (by omega) e2) ?_)
      unfold SevenOddRank.time; omega
  have R' := at_ p p1 p2.le
  exact rest_all (Q p1 (by omega) R').1 (fun j hj => (R'.dn j hj).1) (idle_at G p1 p3)

omit G hno in
/-- The time of `SevenOddSink` is not longer than that of `SevenOddRank`. -/
theorem time_sink {n : ℕ} (h7 : 7 ≤ n) (d : ℝ) : SevenOddSink.time n d ≤ SevenOddRank.time n d := by
  have h1 : 4 ≤ SevenOddShort.cap d := by unfold SevenOddShort.cap; omega
  have h2 := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (SevenOddShort.cap d) (by omega : 8 ≤ n + 1))
  have h3 := Nat.mul_le_mul h7 h1
  have h4 : n * (8 * SevenOddShort.cap d) = 8 * (n * SevenOddShort.cap d) := by ring
  unfold SevenOddSink.time SevenOddRank.time SevenOddRank.top
  omega

/-- **The state of `SevenOddSink` and `SevenOddMates`**: the end.  With more than seven robots only if nothing is paid, `η = 0`. -/
theorem sunk_end' (h7 : 7 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card) {a : Fin w.1.n} {P' : Finset (Fin w.1.n)} (J : Sk w.1.col (plc r α c s) (tgt r α c s) e l v 0 V a P' l)
    (F : FewPaid w.1.n (palette w.1.col).card e l 0 P') (hE : r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) s T) : False :=
  SevenOddSink.sk_soon hno G c3 F (.inr fun Q q1 q2 => Finset.sum_pos (fun j hj => SevenOddSink.wt_pos (G.fix le_rfl) (q1 j hj)) (Finset.card_pos.1 (by omega))) J
    (epochs_fewer hE (time_sink h7 _))

/-- **The state of `SevenOddSink` and `SevenOddMates`**: the end. -/
theorem sunk_end (h7 : w.1.n = 7) (c3 : 3 ≤ (palette w.1.col).card) {η : ℝ} {a : Fin w.1.n} {P' : Finset (Fin w.1.n)} (hη : η ≤ 681 / 10000) (J : Sk w.1.col (plc r α c s) (tgt r α c s) e l v η V a P' l)
    (K : Km w.1.col (plc r α c s) (tgt r α c s) e l V a l) (F : FewPaid w.1.n (palette w.1.col).card e l η P') (N : InnPaid w.1.n (palette w.1.col).card e l η P')
    (hE : r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) s T) : False := by
  by_cases hr3 : rr w.1.col l < (palette w.1.col).card
  · refine SevenOddSink.sk_soon hno G c3 F (.inl hr3) J (epochs_fewer hE ?_)
    exact time_sink h7.ge _
  · have c3 := three_of (G.fix le_rfl) h7 c3
    have hr3 := le_antisymm (rk_le (palette w.1.col) (w.1.col l)) (not_lt.1 hr3)
    exact SevenOddMates.sk_mates_of hno G hη F N h7 c3 (hr3.trans c3) J K hE

/-- **From every way out the run ends.** -/
theorem exit_end (h7 : w.1.n = 7 ∨ 7 ≤ w.1.n ∧ v = V) (c3 : 3 ≤ (palette w.1.col).card) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (X : Exit w.1.col (plc r α c s) (tgt r α c s) e l V v)
    (hE : r.EpochsBetween (1 + SevenOddRank.time w.1.n (δ / α)) s T) : False := by
  rcases X with ⟨a, P', h1, J, K, F, N⟩ | ⟨rfl, R⟩ | ⟨g, p, q, E⟩
  · have hE' : r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) s T := epochs_fewer hE (by omega)
    rcases h7 with h7 | ⟨h7, rfl⟩
    · exact sunk_end hno G h7 c3 (by linarith) J K F N hE'
    · rw [sub_self] at J F
      exact sunk_end' hno G h7 c3 J F hE'
  · exact rows_end hno G (sz h7) c3 R hE
  · exact gone_end hno G c3 hv E (epochs_fewer hE (by unfold SevenOddRank.time; omega))

/-- **A follower above its row**: the end, within `7 + time 7 (δ / α)` epochs. -/
theorem up_end (h7 : w.1.n = 7 ∨ 7 ≤ w.1.n ∧ v = V) (c3 : 3 ≤ (palette w.1.col).card) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (U : Up w.1.col (plc r α c s) (tgt r α c s) e l i V v)
    (hE : r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) s T) : False := by
  rw [show 7 + SevenOddRank.time w.1.n (δ / α) = 6 + (1 + SevenOddRank.time w.1.n (δ / α)) by ring] at hE
  obtain ⟨u6, hE, eX⟩ := epochs_add 6 hE
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u5, e5, e6⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have l7 := epochs_le eX
  have Q : ∀ {t}, s ≤ t → t ≤ T → Up w.1.col (plc r α c t) (tgt r α c t) e l i V v → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 U => by
    obtain ⟨p, -, -, ⟨q1, -, -, q4⟩, -⟩ := U.ot.pins (sz h7) l
    exact quiet hno G c3 hv h1 h2 U.b q1 q4
  have nx : ∀ {t}, s ≤ t → t < u6 → Up w.1.col (plc r α c t) (tgt r α c t) e l i V v → _ := fun {t} h1 h2 U =>
    (U.step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) h7 c3 (Q h1 (by omega) U).1 (Q h1 (by omega) U).2 (ev_at G h1)).resolve_left fun X => by
      have G' : SevenOddHeld.Going r α c v e l (fun j => j ≠ l) (t + 1) T := later G (by omega)
      exact exit_end (not_soon hno (by omega)) G' h7 c3 hv X (epochs_earlier h2 eX)
  have at_ := persist (T := u6) (P := fun t => Up w.1.col (plc r α c t) (tgt r α c t) e l i V v) U fun t h1 h2 U => (nx h1 h2 U).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h2 : t < u6) => (nx h1 h2 (at_ t h1 h2.le)).2
  -- the first epoch: the other followers stop, `i` is below the level
  have F1 : ∀ j, j ≠ l → j ≠ i → ∀ t, u1 ≤ t → t ≤ u6 → tgt r α c t j = plc r α c t j := fun j hj hi t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := u6) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (st (by omega) h2).1 j hj hi h) t (by omega) t2
  have F2 : ∀ t, u1 ≤ t → t ≤ u6 → (plc r α c t i).2 < V := fun t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 i
    refine persist (p := p) (T := u6) (P := fun t => (plc r α c t i).2 < V) ?_ (fun t h1 h2 h => (st (by omega) h2).2.1 h) t (by omega) t2
    show (plc r α c p i).2 < V
    rw [← idle_at G p1 p3]; exact (at_ p p1 (by omega)).hy
  -- the second: the leader goes sideways or outwards
  obtain ⟨p2, a1, a2, a3⟩ := looks_in e2 l
  have F3 := persist (T := u6) (P := fun t => Om (plc r α c t) (tgt r α c t) l V) ((at_ p2 (by omega) (by omega)).om (idle_at G (by omega) a3)) fun t h1 h2 h =>
    (st (by omega) h2).2.2.1 (F2 t (by omega) h2.le) h
  -- the third: it moves, for `i` rests
  obtain ⟨p3, b1, b2, b3⟩ := looks_in e3 i
  have all : ∀ {t}, u1 ≤ t → t ≤ u6 → tgt r α c t i = plc r α c t i → ∀ j, j ≠ l → tgt r α c t j = plc r α c t j := fun {t} t1 t2 h j hj => by
    by_cases hi : j = i
    · rw [hi]; exact h
    · exact F1 j hj hi t t1 t2
  have mv : ∀ {t}, u1 ≤ t → t ≤ u6 → tgt r α c t i = plc r α c t i → tgt r α c t l ≠ plc r α c t l := fun {t} t1 t2 h h' =>
    rest_all (Q (by omega) (by omega) (at_ t (by omega) t2)).1 (all t1 t2 h) h'
  have F4 := persist (T := u6) (P := fun t => (plc r α c t l).1 ≠ 0 ∨ (tgt r α c t l).1 ≠ 0) (by
    by_contra h
    push Not at h
    have h1 := (F3 p3 (by omega) (by omega)).resolve_left fun h' => h'.1 h.1
    exact mv (by omega) (by omega) (idle_at G (by omega) b3) (Prod.ext (h.2.trans h.1.symm) (h1.2.trans ((at_ p3 (by omega) (by omega)).ld.md h.1).1.symm))) fun t h1 h2 h =>
      (st (by omega) h2).2.2.2.1 (F2 t (by omega) h2.le) (F3 t (by omega) h2.le) h
  -- the fourth: it is off the middle column
  obtain ⟨p4, d1, d2, d3⟩ := looks_in e4 l
  have F5 := persist (T := u6) (P := fun t => (plc r α c t l).1 ≠ 0) (by have := F4 p4 (by omega) (by omega); rw [idle_at G (by omega) d3] at this; exact this.elim id id) fun t h1 h2 h =>
    (st (by omega) h2).2.2.2.2.1 (F3 t (by omega) h2.le) h
  -- the fifth: `i` stops
  obtain ⟨p5, f1, f2, f3⟩ := looks_in e5 i
  have F6 := persist (T := u6) (P := fun t => tgt r α c t i = plc r α c t i) (idle_at G (by omega) f3) fun t h1 h2 h =>
    (st (by omega) h2).2.2.2.2.2 (F5 t (by omega) h2.le) (all (by omega) h2.le h)
  -- the sixth: all rest
  obtain ⟨p6, g1, g2, g3⟩ := looks_in e6 l
  exact mv (by omega) (by omega) (F6 p6 (by omega) (by omega)) (idle_at G (by omega) g3)

omit G hno

/-- **From the first `LastPhase` to the end.**  Seven robots, three colours, a leader of any rank; `t` is the first time since `t₀` at which the run is over or in the final phase, and it is in the final phase. -/
theorem last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) {t : ℕ} (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  obtain ⟨e, H⟩ := SevenOddAfterLast.account_more hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, h | ⟨S, V, P, q, k, I, D⟩⟩ := H t ht
  · obtain ⟨u, u1, u2, h⟩ := h
    exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have hn : 5 ≤ 7 := by decide
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (hs.trans ht)
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t (hs.trans ht)) hl
  obtain ⟨h0, i, M, hP⟩ := hL
  have hlv := I.lv
  have hρ := I.top C
  have hr1 := rr_one col
  obtain ⟨ql, hM, hrow⟩ := SevenOddAfterLast.last_rows I S C c3 h0 hP
  obtain ⟨j₀, a1, a2, -, a4⟩ := I.pin C c3 i
  have d0 := hrow j₀ a1 a2 a4
  have low0 : (tgt r α c t j₀).2 < ρ - 1 / 10 := by
    have := d0.2
    rw [d0.1, this, row_eq]; linarith [hr1 j₀]
  have hm := (D h0).resolve_right fun h => absurd (h j₀ a1 a4) (not_le.2 low0)
  have hyl := ((I.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => absurd (h j₀ a1 (by rw [ql]; exact a1) a4) (not_le.2 low0)).2
  have why := SevenOddAfterLast.lead_why I C h0 ql hm
  -- a run that is not over soon, with the same cells
  have going : ∀ {v T}, ¬ Soon r α c (v * α) t T → SevenOddHeld.Going r α c v e l (fun j => j ≠ l) t T := fun hno => by
    obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr (show Odd 7 by decide) hn h2 hFr hl' hno
    obtain rfl := SevenOddAfterLast.fix_one C (G.fix le_rfl)
    exact G
  have ylV : (tgt r α c t l).2 ≤ V := by
    rcases why with ⟨g, hg, t₁, t', -, -, t0', t1', -, b2⟩ | h
    · exact (C.ray hg t0' t1' b2).2.2.1
    · exact h.le
  have B : Bnd (plc r α c t) (tgt r α c t) l V (palette col).card := by
    rw [c3]
    refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hm.1]; constructor <;> push_cast <;> linarith, ⟨by push_cast; linarith, ylV⟩, by rw [h0, zero_mul], fun _ => .inl ⟨by rw [hm.1]; linarith, by linarith⟩⟩ <;>
    · obtain ⟨b1, b2, b3⟩ := I.fo j hj
      constructor <;> push_cast <;> linarith
  have L : Ldr col (plc r α c t) (tgt r α c t) l V := by
    refine ⟨?_, fun _ => ⟨by rw [hm.1]; linarith, hyl⟩, fun _ => hm, fun h => absurd h0 h⟩
    rcases why with ⟨g, hg, t₁, t', t0, t1, t0', t1', b1, b2⟩ | h
    · refine .inr (.inl ⟨g, hg, t₁, t', t0, t1, t0', t1', b1, b2, fun h => ?_⟩)
      rw [h, onWay_one] at b1
      exact absurd h0 (C.facts (p := plc r α c t l) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) b1).2.2.2.1
    · exact .inr (.inr ⟨h0, by rw [h, hm.1], .inr (h.trans hm.1.symm)⟩)
  -- the ends
  have far : ∀ a u, a ≠ l → (ρ - 1 / 10 ≤ u ∧ u ≤ V) → (plc r α c t a).2 ≤ rowOf col V a → (tgt r α c t a).2 < rowOf col u a →
      (∀ j, j ≠ l → j ≠ a → j ∉ P → (u ≤ (plc r α c t j).2 ∧ u ≤ (tgt r α c t j).2) ∨ Dn col (plc r α c t) (tgt r α c t) V j) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun a u ha hu hx hy ho => by
    obtain ⟨v, η, P', hv, ⟨-, e2⟩, J, K, F, N⟩ := SevenOddAfterLast.sk_last I C c3 h0 ql hm hyl ha hu hx hy ho
    refine ⟨v, hv, fun T hE => ?_⟩
    by_contra hno
    exact sunk_end hno (going hno) rfl c3.ge e2 J K F N (epochs_fewer hE (Nat.le_add_left _ _))
  have above : ∀ v, (V ≤ v ∧ v ≤ V + 3 / 50) → v ≤ ρ → (Up col (plc r α c t) (tgt r α c t) e l i V v ∨ Exit col (plc r α c t) (tgt r α c t) e l V v) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun v hv hvρ h => by
    refine ⟨v, ⟨by linarith [hv.1], hvρ⟩, fun T hE => ?_⟩
    by_contra hno
    rcases h with U | X
    · exact up_end hno (going hno) (.inl rfl) c3.ge hv U hE
    · exact exit_end hno (going hno) (.inl rfl) c3.ge hv X (epochs_fewer hE (by change 1 + SevenOddRank.time 7 (δ / α) ≤ _; omega))
  have inP : ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 j3 => I.gd j j1 (by rw [ql]; exact j1) j3
  have xrow : ∀ j, j ≠ l → j ≠ i → (plc r α c t j).2 ≤ rowOf col V j := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2]
  have dn : ∀ j, j ≠ l → (plc r α c t j).2 ≤ rowOf col V j → rowOf col V j ≤ (tgt r α c t j).2 → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 g1 g2 =>
    ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 (g1.trans g2)), le_antisymm g1 (g2.trans (I.fo j j1).2.1)⟩
  by_cases hA : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf col V a
  · obtain ⟨a, b1, b2, b3⟩ := hA
    by_cases hi : i ≠ l ∧ i ∉ P ∧ (tgt r α c t i).2 < V ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V i
    · obtain ⟨c1, c2, c4, c5⟩ := hi
      have c6 := (inP i c1 c2).resolve_right c5
      by_cases hy : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf col (tgt r α c t i).2 a
      · obtain ⟨a, b1, b2, hy⟩ := hy
        refine far a _ b1 ⟨c6, c4.le⟩ (xrow a b1 b2) hy fun j j1 j2 j3 => ?_
        by_cases hj : j = i
        · rw [hj]; exact .inl ⟨(I.fo i c1).2.1, le_rfl⟩
        · exact .inr (hrow j j1 hj j3)
      -- the second state of `LeftLast`
      push Not at hy
      have nd : ∀ j, j ≠ l → j ≠ i → ¬ Dn col (plc r α c t) (tgt r α c t) V j → j ∈ P ∧ Lw col (plc r α c t) (tgt r α c t) e V j := fun j j1 j2 h => by
        have hjP : j ∈ P := by_contra fun h' => h (hrow j j1 j2 h')
        refine ⟨hjP, xrow j j1 j2, ?_, not_le.1 fun h' => h (dn j j1 (xrow j j1 j2) h'), (I.fo j j1).2.1, I.no j hjP⟩
        have := hy j j1 j2
        rw [row_eq] at this ⊢; linarith
      obtain ⟨haP, haL⟩ := nd a b1 b2 fun d => by rw [d.1, d.2] at b3; exact lt_irrefl _ b3
      set Q := P.filter fun j => j ≠ i ∧ j ≠ a ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V j with hQ
      have memQ : ∀ j ∈ Q, j ∈ P ∧ j ≠ i ∧ j ≠ a ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V j := fun j hj => Finset.mem_filter.1 hj
      have hQP : Q ⊆ P.erase a := fun j hj => Finset.mem_erase.2 ⟨(memQ j hj).2.2.1, (memQ j hj).1⟩
      have cQ : Q.card ≤ 1 := by
        have h1 := Finset.card_le_card hQP
        rw [Finset.card_erase_of_mem haP] at h1
        have h2 : P.card ≤ 2 := I.card_two C c3
        omega
      have pos : ∀ j ∈ P, 0 ≤ wt 7 (palette col).card e j := fun j hj => (SevenOddSink.wt_pos C fun h => I.nl (h ▸ hj)).le
      have s1 : ∑ j ∈ Q, wt 7 (palette col).card e j ≤ ∑ j ∈ P, wt 7 (palette col).card e j := Finset.sum_le_sum_of_subset_of_nonneg (hQP.trans (Finset.erase_subset _ _)) fun j hj _ => pos j hj
      have s2 : 0 ≤ ∑ j ∈ Q, wt 7 (palette col).card e j := Finset.sum_nonneg fun j hj => pos j (memQ j hj).1
      have s3 : ∑ j ∈ Q, wt 7 (palette col).card e j ≤ 1 / 20 := by
        have h1 := Finset.sum_le_card_nsmul Q (fun j => wt 7 (palette col).card e j) (1 / 20) fun j _ => SevenOddAfterLast.wt_up c3 e j
        rw [nsmul_eq_mul] at h1
        have h2 : (Q.card : ℝ) ≤ 1 := by exact_mod_cast cQ
        linarith
      have hpay := I.pay
      refine above (V + ∑ j ∈ Q, wt 7 (palette col).card e j) ⟨by linarith, by linarith⟩ (by linarith) (.inl ⟨c1, B, L, ?_, c4, .inr ⟨?_, ⟨by linarith, by linarith⟩, a, Q, b1, b2, haL, cQ, fun j hj => ?_, fun j j1 j2 j3 j4 => ?_, by linarith⟩⟩)
      · rw [row_eq]; linarith [(I.fo i c1).2.1, hr1 i]
      · rw [row_eq]; linarith [hr1 i]
      · obtain ⟨q1, q2, q3, q4⟩ := memQ j hj
        have q5 : j ≠ l := fun h => I.nl (h ▸ q1)
        exact ⟨q5, q2, q3, (nd j q5 q2 q4).2⟩
      · by_contra h
        exact j4 (Finset.mem_filter.2 ⟨(nd j j1 j2 h).1, j2, j3, h⟩)
    · refine far a V b1 ⟨hlv, le_rfl⟩ (xrow a b1 b2) b3 fun j j1 j2 j3 => ?_
      by_cases hj : j = i
      · subst hj
        by_cases c5 : Dn col (plc r α c t) (tgt r α c t) V j
        · exact .inr c5
        · have : V ≤ (tgt r α c t j).2 := not_lt.1 fun h => hi ⟨j1, j3, h, c5⟩
          exact .inl ⟨this.trans (I.fo j j1).2.1, this⟩
      · exact .inr (hrow j j1 hj j3)
  push Not at hA
  have hd : ∀ j, j ≠ l → j ≠ i → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 j2 => dn j j1 (xrow j j1 j2) (hA j j1 j2)
  by_cases hi : i ≠ l ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V i
  · obtain ⟨c1, c2⟩ := hi
    by_cases c4 : (plc r α c t i).2 ≤ rowOf col V i
    · exact far i V c1 ⟨hlv, le_rfl⟩ c4 (not_le.1 fun h => c2 (dn i c1 c4 h)) fun j j1 j2 _ => .inr (hd j j1 j2)
    by_cases c3' : (tgt r α c t i).2 < V
    · -- the first state of `LeftLast`
      exact above V ⟨le_rfl, by linarith⟩ hρ (.inl ⟨c1, B, L, not_le.1 c4, c3', .inl ⟨rfl, hd⟩⟩)
    refine ⟨V, ⟨hlv, hρ⟩, fun T hE => ?_⟩
    by_contra hno
    have G := going hno
    obtain ⟨p, g, p1, p2, q1, q2, hne⟩ := SevenOddAfterLast.two_in C c3 i
    have crew : SevenOddHeld.Three3 col l (fun j => j ≠ l ∧ j ≠ i) := by
      refine ⟨fun _ h => h.1, fun f g => ?_, p, g, ⟨p1, p2⟩, ⟨q1, q2⟩, hne⟩
      have : (({l, i, f, g} : Finset (Fin 7))).card < (Finset.univ : Finset (Fin 7)).card := lt_of_le_of_lt Finset.card_le_four (by decide)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, ⟨hj.1, hj.2.1⟩, hj.2.2⟩
    have G' : SevenOddHeld.Going r α c V e l (fun j => j ≠ l ∧ j ≠ i) t T := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, crew, G.goes⟩
    have top : V - 1 / 10 ≤ (tgt r α c t i).2 := by linarith [not_lt.1 c3']
    refine G'.short (SevenOddAfterLast.in_last I C c3 h0 ql hm hyl hd (fun _ => .inl top) (.inr ⟨i, c1, top⟩)) (epochs_fewer hE ?_)
    change 6 ≤ 7 + SevenOddRank.time 7 (δ / α)
    omega
  have hall : ∀ j, j ≠ l → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 => by
    by_cases hj : j = i
    · subst hj; by_contra h; exact hi ⟨j1, h⟩
    · exact hd j j1 hj
  exact above V ⟨le_rfl, by linarith⟩ hρ (.inr (.inr (.inl ⟨rfl, B, L, hall⟩)))

/-- **Item (3), in part: a good view with a follower above its row**, when the other followers rest on their rows.  The view may come at any time after an `Entry` before the run is over or in the final phase; the target of `a` may be anywhere under the level. -/
theorem view_above {Ξ : ℝ} {a : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ SevenOddWrongCalls.Ended r α c l t₀ t) (hSr : SevenSpanOdd.Srv w.1.col (plc r α c t) l Ξ) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l)
    (ho : ∀ j, j ≠ l → j ≠ a → Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) (hx : rowOf w.1.col Ξ a < (plc r α c t a).2) (hy : (tgt r α c t a).2 < Ξ) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (Ξ * α) t T := by
  obtain ⟨e, H⟩ := SevenOddWrongCalls.account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k, I⟩ := hA.resolve_left hE
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have hn : 5 ≤ 7 := by decide
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := hSr
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg u0 u1 hu
  have hρ := I.top C
  have hlv := I.lv
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 a
  have d := ho j j1 j2
  have hj := rr_one col j
  have hj3 : ((rr col j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (rk_le (palette col) (col j)).trans c3.le
  have e1 := d.2
  rw [row_eq] at e1
  have hΞ : Ξ = V := by
    rcases I.gd j j1 j3 j4 with h | h
    · exfalso
      have h1 := (I.fo j j1).2.2
      have h3 := I.xl.1
      rw [d.1] at h; linarith
    · have h1 := h.2
      rw [row_eq] at h1; linarith
  subst hΞ
  refine ⟨⟨hlv, hρ⟩, fun T hT => ?_⟩
  by_contra hno
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (hs.trans ht)
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t (hs.trans ht)) hl
  obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr (show Odd 7 by decide) hn h2 hFr hl' hno
  have B : Bnd (plc r α c t) (tgt r α c t) l Ξ (palette col).card := by
    rw [c3]
    refine ⟨fun j hj => ?_, fun j hj => ?_, by constructor <;> push_cast <;> linarith, by rw [hyl]; constructor <;> push_cast <;> linarith, by rw [hyl]; exact mul_self_nonneg _, fun _ => .inl ⟨by linarith, by rw [hyl]; linarith⟩⟩ <;>
    · obtain ⟨b1, b2, b3⟩ := I.fo j hj
      constructor <;> push_cast <;> linarith
  have L : Ldr col (plc r α c t) (tgt r α c t) l Ξ := by
    have md : (plc r α c t l).1 = 0 → (plc r α c t l).2 = Ξ := fun h => by
      have c5 := (C.facts (p := signalFor col (plc r α c t) 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl).2.2.2.1
      have e1 : (plc r α c t l).1 = u * (signalFor col (plc r α c t) 0 Ξ g).1 := by rw [hu]; unfold onWay; simp only; ring
      rw [e1] at h
      rw [hu, (mul_eq_zero.1 h).resolve_right c5, onWay_zero]
    exact ⟨.inr (.inl ⟨g, hg, u, u, u0, u1, u0, u1, hu, hyl.trans hu, .inl⟩), fun _ => by rw [hyl]; exact ⟨b1, b1⟩, fun h => ⟨md h, fun _ => by rw [hyl]; exact md h⟩, fun h _ => hi_ray C hg u0 u1 hu h⟩
  exact up_end hno G (.inl rfl) c3.ge ⟨le_rfl, by linarith⟩ (i := a) ⟨ha, B, L, hx, hy, .inl ⟨rfl, ho⟩⟩ hT

end run

end SevenOddLeftLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
