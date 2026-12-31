module

public import MobilityMatters.Survey.Separation.Async.SevenLateLoss

@[expose] public section

/-!
# Seventh revision for `separation/async`: after the loss of two rows nothing more is lost, and the start ends (odd `n`, any number of colours)

Hub task 7329, continues task 7321.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenIdleLoss` and `SevenLateLoss` have a run (`n = 7`, three colours) in which a follower is called two rows below its row.  This file says what
comes next, in **every** admitted run that is in such a state: no other view is good, no second call follows, the leader goes out, down and back,
and the first complete break leads to a clean run.

`κ` is the number of colours, `Ξ` the height of the leader at the call, `f` the called follower, `k` the rank that the leader showed to it.

| source | Lean | status |
|---|---|---|
| ours: the state after the call of `f` to the row of a later rank `k` | `SevenMoreLoss.Fell` | DEFINITION; it holds right after such a call (`Fell.start`) and after the known loss of two rows (`lost_fell`) |
| ours: in this state no view of the leader is good, for any own colour, and there is no homecoming | `Fell.unseen` | PROVED (odd `n >= 5`) |
| ours: every event keeps the state while no break is complete; only `f` may get a new target, on its way to the row of rank `k` | `Fell.evt`, `Fell.look_foll`, `Fell.look_lead` | PROVED (odd `n >= 5`) |
| ours: in this state only `f` is off its row, by at most `κ - 1` rows | `Fell.loss` | PROVED |
| ours: the first complete break is `3 κ + 5/2` below `Ξ`, whatever row `f` was sent to, and no pending move spoils it | `Fell.firm` | PROVED (odd `n >= 5`) |
| ours: it comes within `N` epochs, `3 κ + 4 <= N min (δ / α, 1/10)` | `fell_breaks` | PROVED (odd `n >= 5`) |
| ours: the whole course, up to a run that is clean for ever, within `4 N` epochs | `fell_ends`, `Course` | PROVED (odd `n >= 5`) |
| ours: an admitted run from idle robots with the loss of exactly two rows and then this course | `reach_lost`, `loss_once` | PROVED (`n = 7`, three colours, `0 < δ <= 1/100`; the course within `4 N` epochs, `13 <= N δ`) |
| ours: a bound on the loss for every start with `n = 7` | none | NOT STATED, open (searched only, see below) |
| ours: a view that `Fit` leaves out after more than a constant times `1/δ` epochs | none | NOT STATED, open |

The theorems have no open `Prop` as a hypothesis.  Hypotheses of `fell_ends`: the run is admitted with least move `δ > 0`, `n` is odd and at least `5`, there are two colours,
the robots are in a frame of spacing `α` at time `s`, and the state at `s` is `Fell` with `rk f < k <= κ`.  Every fair run has the epochs
that are asked for (`epochs_exist`).

## Why nothing more can be lost

* The leader is at a point of the circle of the signals about `(0, Ξ)`, or outside the circle.  A sound view needs one height `Ξ'` for the rows and the leader on the ray
  of the **own** rank of some follower.  Two followers other than `f` rest on their rows, which forces `Ξ' = Ξ`; outside the circle there is no signal, and the point where the
  leader stopped is a signal for `f` only, for the rank `k`, which is not the rank of `f`.
* So the leader breaks: out to `1/2`, then straight down to `2 κ + 2` below the lowest follower, then back to `2/5`.  The lowest row is that of the last rank `κ`.  There is a
  follower of that rank on it, never `f`, as the rank of `f` is less than `k`.  This is why the height of the break does not depend on the loss.
* No follower but `f` can be called, and `f` only to the row of rank `k` and only while the leader is still at the point.
* From the complete break on this is `SevenOver.firm_ends`, `SevenOver.coming_ends` and `clean_keeps` (`SevenService`).

**What this does not say.**  The state starts with the call.  Nothing here bounds what happens *before* it: a run with a different view that `Fit` leaves out, or with two calls
before the leader stops, is not covered.  For a fixed `δ` the course is finite: the bound is a constant times `α / δ` epochs.  The program is neither refuted nor proved.

## The search that came first

Exact arithmetic on the program for `n = 7` (images modulo a prime of 61 bits, with a check in floating point), about 5 CPU-minutes, only with moves that are stopped at the end or half-way.
* Control: the known loss of two rows was found from the **planted** last view of `SevenIdleLoss`, in 8 events as in `SevenIdleLoss.loss_acts`.  That search was cut at 200000 states.
* From the state after the loss, all schedules with these stops: 84 states, not cut; no second loss, first complete break `23/2` below `Ξ`.
* 968 of 8904 **planted** starts, colourings with two or three colours: 741 graphs complete, 227 cut at 6000 states.  At most one follower lost rows, at most two rows with three colours and one with two.
  This is no proof of a bound: the starts are planted, not reached from idle robots, and a part of the graphs was cut.

The proofs do not use the search.

## What is left (a flat list)

1. A bound on the total loss of rows for `n = 7` over all admitted runs; the search suggests `κ - 1`.
2. Whether every loss before the first complete break is a call as in `Fell`.
3. Whether a view that `Fit` leaves out can come after more than a constant times `1/δ` epochs.
4. Even `n`.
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

namespace SevenMoreLoss

open Settle (Cells same_lead inner_at inner_or lead_one)
open SevenOver (HomeX WaitX homeAt_iff part_fst part_snd unit_event Toward completes_aims epochs_falls Firm firm_step firm_ends coming_ends)
open SevenRow (toward_side break_dest abs_mix side_mix offs_mid)
open SevenRowRest (cells_run Dropped off_follower leader_breaks image_places)
open SevenSideEnds (foll_of onCol_of own_zero same_col sig_same ray_sq one_of_sq same_x)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead)
open SevenColumnHeight (Evt row_le)

/-! ## The state after a call that is no service -/

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {Ξ q d : ℝ} {k κ : ℕ}
  {a z p : ℝ × ℝ}

/-- **The height at which the break is complete**: `2 κ + 2` below the last row under `Ξ`. -/
def base (κ : ℕ) (Ξ : ℝ) : ℝ := Ξ - 3 * κ - 5 / 2

/-- The leader goes out at its height; it is at the signal point `p`, or outside the circle of the signals. -/
def Out (p : ℝ × ℝ) (Ξ : ℝ) (a z : ℝ × ℝ) : Prop := (Ξ - 1 / 3 < a.2 ∧ a.2 < Ξ) ∧ z.2 = a.2 ∧ 0 < a.1 * z.1 ∧ |a.1| ≤ |z.1| ∧
  |z.1| ≤ 1 / 2 ∧ (a = p ∨ 1 / 9 < a.1 ^ 2 + (a.2 - Ξ) ^ 2)

/-- The leader goes straight down, more than `2/5` from the middle. -/
def Sink (Z Ξ : ℝ) (a z : ℝ × ℝ) : Prop := (2 / 5 < |a.1| ∧ |a.1| ≤ 1 / 2) ∧ z.1 = a.1 ∧ Z ≤ z.2 ∧ z.2 ≤ a.2 ∧ a.2 < Ξ

/-- The leader is at the height `Z` and comes back to `2/5`. -/
def Back (Z : ℝ) (a z : ℝ × ℝ) : Prop := (a.2 = Z ∧ z.2 = Z) ∧ 0 < a.1 * z.1 ∧ 2 / 5 ≤ |z.1| ∧ |z.1| ≤ |a.1| ∧ |a.1| ≤ 1 / 2

/-- **The state after the call**, places `x` and targets `y`: the leader `l` was at the signal point of the follower `f` for the rank `k` under
`Ξ` and is on its way out, down, or back to `2/5`; `f` is between its row and the row of rank `k`; every other follower rests on its row. -/
structure Fell (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (l f : Fin n) (k : ℕ) : Prop where
  rest : ∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf col Ξ g ∧ (y g).2 = rowOf col Ξ g
  fall : row Ξ k ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Ξ f
  lead : Out (sig n (palette col).card 0 Ξ (x f).1 k) Ξ (x l) (y l) ∨ Sink (base (palette col).card Ξ) Ξ (x l) (y l) ∨
    Back (base (palette col).card Ξ) (x l) (y l)

theorem Fell.off (h : Fell col x y Ξ l f k) : (x l).1 ≠ 0 := by
  rcases h.lead with ⟨-, -, h, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨-, h, -⟩
  · exact left_ne_zero_of_mul h.ne'
  · exact abs_pos.1 (by linarith)
  · exact left_ne_zero_of_mul h.ne'

/-- All followers are between the last row and the first one. -/
theorem Fell.band (h : Fell col x y Ξ l f k) (hk : k ≤ (palette col).card) (hg : g ≠ l) :
    (row Ξ (palette col).card ≤ (x g).2 ∧ row Ξ (palette col).card ≤ (y g).2) ∧ (x g).2 ≤ Ξ - 3 / 2 ∧ (y g).2 ≤ Ξ - 3 / 2 := by
  have top := row_le (Ξ := Ξ) (rk_pos (mem_palette col g))
  have top : rowOf col Ξ g ≤ Ξ - 3 / 2 := top
  have low : ∀ j : ℕ, j ≤ (palette col).card → row Ξ (palette col).card ≤ row Ξ j := fun j hj => by
    have : (j : ℝ) ≤ (palette col).card := by exact_mod_cast hj
    unfold row; linarith
  by_cases hf : g = f
  · subst hf
    obtain ⟨a, b, c⟩ := h.fall
    have := low k hk
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := h.rest g hg hf
    have := low _ (rk_le (palette col) (col g))
    rw [a, b]
    exact ⟨⟨this, this⟩, top, top⟩

theorem row_base (κ : ℕ) (Ξ : ℝ) : row Ξ κ - 2 * (κ : ℝ) - 2 = base κ Ξ := by unfold row base; ring

theorem base_low (κ : ℕ) (Ξ : ℝ) : base κ Ξ ≤ Ξ - 5 / 2 := by
  have : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  unfold base; linarith

/-! ## The leader's way, as a length -/

/-- What is left of the leader's way to `(± 2/5, Z)`, with the bonus `d` for the turn. -/
def left (d Z : ℝ) (a : ℝ × ℝ) : ℝ := if a.2 = Z then |a.1| - 2 / 5 else a.2 - Z + 1 / 10 + d + (1 / 2 - |a.1|)

/-- The three kinds of a leader's move, without the rest of the state. -/
def Way (p : ℝ × ℝ) (Z Ξ : ℝ) (a z : ℝ × ℝ) : Prop := Out p Ξ a z ∨ Sink Z Ξ a z ∨ Back Z a z

theorem Way.left_nonneg (h : Way p Z Ξ a z) (hZ : Z ≤ Ξ - 5 / 2) (hd : 0 ≤ d) : 0 ≤ left d Z a := by
  unfold left
  rcases h with ⟨⟨h1, h2⟩, h3, h4, h5, h6, -⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  · rw [ite_eq_right (by intro h; linarith)]; linarith
  · split_ifs <;> linarith
  · rw [ite_eq_left h1]; linarith

theorem Way.left_le (h : Way p Z Ξ a z) (hZ : Z ≤ Ξ - 5 / 2) (hd : 0 ≤ d) (ha : 0 ≤ |a.1|) :
    max (left d Z a) (left d Z z) ≤ Ξ - Z + 3 / 5 + d := by
  have hz := abs_nonneg z.1
  unfold left
  rcases h with ⟨⟨h1, h2⟩, h3, h4, h5, h6, -⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  · rw [ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]
    exact max_le (by linarith) (by linarith)
  · rw [h3]; refine max_le ?_ ?_ <;> split_ifs <;> linarith
  · rw [ite_eq_left h1, ite_eq_left h2]; exact max_le (by linarith) (by linarith)

/-- **Moving on keeps the kind of the move**, and the way gets no longer. -/
theorem Way.move (h : Way p Z Ξ a z) (hZ : Z ≤ Ξ - 5 / 2) (hd : 0 ≤ d) (hp : p.1 ^ 2 + (p.2 - Ξ) ^ 2 = 1 / 9) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Way p Z Ξ (partWay a z β) z ∧ left d Z (partWay a z β) ≤ left d Z a := by
  set t := partWay a z β with ht
  have e1 : t.1 = a.1 + β * (z.1 - a.1) := part_fst a z β
  have e2 : t.2 = a.2 + β * (z.2 - a.2) := part_snd a z β
  have ab : 0 < a.1 * z.1 → |t.1| = |a.1| + β * (|z.1| - |a.1|) ∧ 0 ≤ t.1 * z.1 ∧ 0 ≤ a.1 * t.1 := fun h => by
    obtain ⟨s1, s2⟩ := side_mix h.le b0 b1
    rw [e1]
    exact ⟨abs_mix h.le b0 b1, s1, s2⟩
  rcases h with ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  · obtain ⟨c1, c2, c3⟩ := ab h4
    have a0 : 0 < |a.1| := abs_pos.2 (left_ne_zero_of_mul h4.ne')
    have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
    rw [h3, sub_self, mul_zero, add_zero] at e2
    have k1 : |a.1| ≤ |t.1| := by linarith
    refine ⟨.inl ⟨by rw [e2]; exact ⟨h1, h2⟩, by rw [e2]; exact h3, lt_of_le_of_ne c2 (mul_ne_zero (abs_pos.1 (a0.trans_le k1))
      (right_ne_zero_of_mul h4.ne')).symm, by linarith, h6, ?_⟩, ?_⟩
    · rcases k1.lt_or_eq with hlt | heq
      · have hsq := sq_lt_sq.2 hlt
        refine .inr ?_
        rw [e2]
        rcases h7 with rfl | h7 <;> linarith
      · have ta : t = a := by
          refine Prod.ext ?_ e2
          rcases abs_eq_abs.1 heq with h | h
          · exact h.symm
          · exfalso
            have : a.1 * t.1 = -(a.1 * a.1) := by rw [show t.1 = -a.1 by linarith]; ring
            have := mul_self_pos.2 (abs_pos.1 a0)
            linarith
        rw [ta]; exact h7
    · unfold left
      rw [e2]
      split_ifs <;> linarith
  · rw [h3, sub_self, mul_zero, add_zero] at e1
    have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
    have k1 : t.2 ≤ a.2 := by linarith
    have k2 : z.2 ≤ t.2 := by linarith
    refine ⟨.inr (.inl ⟨by rw [e1]; exact ⟨h1, h2⟩, by rw [e1]; exact h3, h4, k2, by linarith⟩), ?_⟩
    unfold left
    rw [e1]
    split_ifs with c1 c2 c2
    · exact le_rfl
    · linarith [lt_of_le_of_ne (h4.trans (k2.trans k1)) (Ne.symm c2)]
    · exact absurd (le_antisymm (by linarith) (h4.trans k2)) c1
    · linarith
  · obtain ⟨c1, c2, c3⟩ := ab h3
    have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
    rw [h1, h2, sub_self, mul_zero, add_zero] at e2
    have t0 : 0 < |t.1| := by linarith
    refine ⟨.inr (.inr ⟨⟨e2, h2⟩, lt_of_le_of_ne c2 (mul_ne_zero (abs_pos.1 t0) (right_ne_zero_of_mul h3.ne')).symm, h4, by linarith,
      by linarith⟩), ?_⟩
    unfold left
    rw [ite_eq_left e2, ite_eq_left h1]; linarith

/-! ## No view of the leader is good -/

/-- **What a sound view of the leader says while it is off the middle column**, for odd `n`: under one `Ξ'` every follower is on `Ξ'`, on its row,
or called by its own rank, and the leader is on the ray of the own rank of some follower. -/
theorem view_ray (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {S : GridView m}
    (hV : View col x l 0 S) (hS : Sound n (palette col) S) : |(x l).1| < 1 / 3 ∧ ∃ Ξ',
      (∀ g, g ≠ l → (x g).2 = Ξ' ∨ (x g).2 = rowOf col Ξ' g ∨ x l = sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g))) ∧
      ∃ g, g ≠ l ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧ x l = onWay 0 Ξ' (sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g))) s := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hnear, Ξ', hs⟩ := hS
  obtain ⟨cl, hcl, -⟩ := hV.all l
  have near : Near (x l).1 0 := (hnear 0 hb _ hcl hl.2).1
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have hsee : ∀ g, g ≠ l → (((x g).1, (x g).2 - 0), col g) ∈ S := fun g hg => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hg] at h1
  have ray : Reach n (palette col) S 0 Ξ' ((x l).1, (x l).2 - 0) → ∃ g, g ≠ l ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧
      x l = onWay 0 Ξ' (sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g))) s := by
    rintro (h0 | ⟨p, hp, hf, -, ⟨s, s0, s1, e1, e2⟩, -⟩)
    · exact absurd (congrArg Prod.fst h0) l0
    obtain ⟨j, hj, hcj⟩ := hV.back p hp
    have hjl : j ≠ l := by
      rintro rfl
      exact hf 0 hb (by rw [hj]; exact near)
    have hsig : sigOf n (palette col) 0 Ξ' p = sig n (palette col).card 0 Ξ' (x j).1 (rk (palette col) (col j)) := by
      unfold sigOf; rw [hj, hcj (inn j hjl) hjl]
    rw [hsig] at e1 e2
    have e1 : (x l).1 - 0 = _ := e1
    have e2 : (x l).2 - 0 - Ξ' = _ := e2
    refine ⟨j, hjl, s, lt_of_le_of_ne s0 fun h0 => l0 ?_, s1, ?_⟩
    · rw [← h0, zero_mul, sub_zero] at e1; exact e1
    · refine Prod.ext ?_ ?_
      · show (x l).1 = 0 + s * _; linarith
      · show (x l).2 = Ξ' + s * _; linarith
  refine ⟨by have := near; unfold Near at this; rwa [sub_zero] at this, Ξ', ?_⟩
  rcases hs with ⟨-, hgood, hr⟩ | ⟨-, hr⟩
  · refine ⟨fun g hg => ?_, ray (hr 0 hb _ hcl hl.2)⟩
    rcases hgood _ (hsee g hg) (foll_of (inn g hg)) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
    · have h : (x g).2 - 0 = Ξ' := h
      exact .inl (by linarith)
    · have h : (x g).2 - 0 = rowOf col Ξ' g := h
      exact .inr (.inl (by linarith))
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      rw [hj] at hw' h
      obtain rfl : j = l := lead_one hn hc (show Leads x 0 j from ⟨hb, hw'⟩) hl
      have h : ((x j).1, (x j).2 - 0) = sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g)) := h
      rw [sub_zero] at h
      exact .inr (.inr h)
  · rcases hr 0 hb _ hcl hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact absurd h l0
    · exact absurd (congrArg Prod.fst h) l0
    · exact absurd h l0
    · refine ⟨fun g hg => ?_, ray h⟩
      have h : (x g).2 - 0 = rowOf col Ξ' g := hall _ (hsee g hg) (foll_of (inn g hg))
      exact .inr (.inl (by linarith))
    · exact absurd h l0

/-- Two robots that are neither `l` nor `f`. -/
theorem two_more (hn : 5 ≤ n) (l f : Fin n) : ∃ a b : Fin n, a ≠ b ∧ (a ≠ l ∧ a ≠ f) ∧ b ≠ l ∧ b ≠ f := by
  have hcard : 1 < ((Finset.univ.erase l).erase f).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase l) (a := f)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n))) (a := l)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hb
  exact ⟨a, b, hab, ⟨(Finset.mem_erase.1 a2).1, a1⟩, (Finset.mem_erase.1 b2).1, b1⟩

/-- **After the call no view of the leader is good**: no homecoming, and no own colour makes the places sound. -/
theorem Fell.unseen (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card) (hW : ¬ ∃ h, WaitX x h) :
    (¬ ∃ H, HomeAt n (Finset.univ.image x) H) ∧
      ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j)) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  constructor
  · rintro ⟨H, hH⟩
    have hH := (homeAt_iff (image_places x)).1 hH
    obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 0 l hl
    have b1 := hH.1 f (inn f hfl)
    have b2 := (h.band hk.2 hfl).2.1
    rw [offs_mid] at a1 a2 a3
    rcases h.lead with ⟨⟨h1, -⟩, -⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨⟨h1, -⟩, -, h2, h3, -⟩
    · linarith
    · linarith
    · refine hW ⟨base (palette col).card Ξ, fun b l' hl' => ?_, fun g hg => ?_⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        rw [lead_one hn hc hl' hl, offs_mid]
        exact ⟨by linarith, h1⟩
      · have := (h.band hk.2 ((inner_ne ho hn hc hl).1 hg)).1.1
        have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
        have := row_base (palette col).card Ξ
        linarith
  · rintro ⟨c, hcK, hS⟩
    obtain ⟨hnear, Ξ', hall, g, hg, s, s0, s1, hray⟩ := view_ray ho hn hc hl h.off (view_lead x l hcK) hS
    rcases h.lead with ⟨⟨h1, h2⟩, -, -, -, -, h7⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨-, -, h2, h3, -⟩
    · have sq := ray_sq ho (onCol_of hn hc (inn g hg)) (foll_of (inn g hg)) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ' s
      rw [← hray] at sq
      have s2 : s ^ 2 ≤ 1 := by nlinarith
      have hΞ : Ξ - 2 / 3 < Ξ' := by nlinarith [sq_nonneg (x l).1]
      have key : Ξ' = Ξ := by
        obtain ⟨a, b, hab, ⟨a1, a2⟩, b1, b2⟩ := two_more hn l f
        have one : ∀ j, j ≠ l → j ≠ f → Ξ' = Ξ ∨ x l = sig n (palette col).card 0 Ξ' (x j).1 (rk (palette col) (col j)) := fun j j1 j2 => by
          have hj : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := (h.rest j j1 j2).1
          have hj' := (h.band hk.2 j1).2.1
          rcases hall j j1 with h | h | h
          · linarith
          · have h : (x j).2 = Ξ' - ((rk (palette col) (col j) : ℕ) + 1 / 2) := h
            exact .inl (by linarith)
          · exact .inr h
        rcases one a a1 a2 with h | h3
        · exact h
        rcases one b b1 b2 with h | h4
        · exact h
        exact absurd (same_col hn hc (inn a a1) (inn b b1) (sig_same ho (onCol_of hn hc (inn a a1)) (foll_of (inn a a1))
          (onCol_of hn hc (inn b b1)) (foll_of (inn b b1)) (rk_pos (mem_palette col a)) (rk_le _ _) (rk_pos (mem_palette col b)) (rk_le _ _)
          (h3.symm.trans h4)).2.1) hab
      subst key
      rcases h7 with h7 | h7
      swap
      · nlinarith
      have k1 : 1 ≤ k := (rk_pos (mem_palette col f)).trans hk.1.le
      have circ := (SevenRow.sig_circle ho (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl)) k1 hk.2 Ξ').1
      rw [← h7, sq] at circ
      obtain rfl := one_of_sq s0 circ
      have e1 : onWay 0 Ξ' (sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g))) 1 =
          sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g)) := by
        unfold onWay; exact Prod.ext (by simp) (by simp)
      rw [e1] at hray
      obtain ⟨-, e2, e3⟩ := sig_same ho (onCol_of hn hc (inn g hg)) (foll_of (inn g hg)) (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl))
        (rk_pos (mem_palette col g)) (rk_le _ _) k1 hk.2 (hray.symm.trans h7)
      obtain rfl := same_col hn hc (inn g hg) (inn f hfl) e2
      omega
    · linarith
    · linarith

/-! ## One event -/

theorem Fell.way (h : Fell col x y Ξ l f k) : Way (sig n (palette col).card 0 Ξ (x f).1 k) (base (palette col).card Ξ) Ξ (x l) (y l) := h.lead

/-- **A look of the leader** after the call: out to `1/2`, down, or back to `2/5`; the way gets shorter by `d`. -/
theorem Fell.look_lead (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card) (hB : ∃ g, g ≠ l ∧ (x g).2 = row Ξ (palette col).card)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hd : 0 ≤ d ∧ d ≤ q ∧ d ≤ 1 / 10) {σ : ℝ} {Q : GridView m} {s z : ℝ × ℝ}
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s) (hT : Toward q (x l) z s) :
    Way (sig n (palette col).card 0 Ξ (x f).1 k) (base (palette col).card Ξ) Ξ (x l) z ∧
      left d (base (palette col).card Ξ) z ≤ max 0 (left d (base (palette col).card Ξ) (x l) - d) := by
  obtain ⟨u1, u2⟩ := h.unseen ho hn hc hl hfl hk hW
  have hM := leader_breaks ho hW hQ hs hl u1 u2
  have x0 := h.off
  have hbase := row_base (palette col).card Ξ
  have hlow := base_low (palette col).card Ξ
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  obtain ⟨W, ⟨j, hj, e1⟩, hmin, hdest⟩ := break_dest ho hn hc x0 hW hQ hM hl
  have eW : W = row Ξ (palette col).card := by
    obtain ⟨g, g1, g2⟩ := hB
    have h1 := hmin g (inn g g1)
    have h2 := (h.band hk.2 ((inner_ne ho hn hc hl).1 hj)).1.1
    linarith
  rw [eW] at hdest
  set Z := base (palette col).card Ξ with hZ
  have pos : ∀ {z : ℝ × ℝ}, 0 ≤ (x l).1 * z.1 → 0 < |z.1| → 0 < (x l).1 * z.1 := fun h h' =>
    lt_of_le_of_ne h (mul_ne_zero x0 (abs_pos.1 h')).symm
  have ax : 0 < |(x l).1| := abs_pos.2 x0
  -- straight down
  have down : 2 / 5 < |(x l).1| ∧ |(x l).1| ≤ 1 / 2 → (x l).2 < Ξ → Z < (x l).2 → s = ((x l).1, Z - (x l).2) →
      Way (sig n (palette col).card 0 Ξ (x f).1 k) Z Ξ (x l) z ∧ left d Z z ≤ max 0 (left d Z (x l) - d) := fun a1 a2 a3 a4 => by
    rw [a4] at hT
    obtain ⟨c1, c2, c3, c4⟩ := hT.vert hq a3.le
    refine ⟨.inr (.inl ⟨a1, c1, c2, c3, a2⟩), ?_⟩
    refine le_max_of_le_right ?_
    unfold left
    rw [ite_eq_right a3.ne', c1]
    split_ifs with hz
    · linarith [a1.2]
    · rcases le_max_iff.1 c4 with c4 | c4
      · exact absurd (le_antisymm (by linarith) c2) hz
      · linarith [hd.2.1]
  -- back to `2/5`
  have back : 2 / 5 ≤ |(x l).1| ∧ |(x l).1| ≤ 1 / 2 → (x l).2 = Z → (∃ T, 0 ≤ (x l).1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) →
      Way (sig n (palette col).card 0 Ξ (x f).1 k) Z Ξ (x l) z ∧ left d Z z ≤ max 0 (left d Z (x l) - d) := fun a1 a2 a3 => by
    obtain ⟨T, t1, t2, rfl⟩ := a3
    obtain ⟨c1, c2, -, c3⟩ := toward_side hq hT t1 t2
    obtain ⟨c3, c4, c5⟩ := c3 a1.1
    refine ⟨.inr (.inr ⟨⟨a2, c1.trans a2⟩, pos c2 (by linarith), c3, c4, a1.2⟩), ?_⟩
    unfold left
    rw [ite_eq_left a2, ite_eq_left (c1.trans a2)]
    exact c5.trans (max_le_max le_rfl (by linarith [hd.2.1]))
  rcases h.lead with ⟨⟨h1, h2⟩, -, h4, h5, h6, h7⟩ | ⟨h1, -, h4, h5, h6⟩ | ⟨⟨h1, -⟩, -, h4, h5, h6⟩
  · have hne : (x l).2 ≠ Z := by intro h; linarith
    rcases hdest with ⟨d1, -, T, t1, t2, rfl⟩ | ⟨d1, -⟩ | ⟨d1, d2, d3⟩
    · obtain ⟨c1, c2, c3, -⟩ := toward_side hq hT t1 t2
      obtain ⟨c3, c4, c5⟩ := c3 (by linarith)
      refine ⟨.inl ⟨⟨h1, h2⟩, c1, pos c2 (by linarith), c3, c4, h7⟩, le_max_of_le_right ?_⟩
      unfold left
      rw [ite_eq_right hne, c1, ite_eq_right hne]
      rcases le_max_iff.1 c5 with c5 | c5 <;> linarith [hd.2.1, hd.2.2]
    · linarith
    · have far : 2 / 5 < |(x l).1| := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm d1)
        obtain ⟨w, ⟨⟨p, hp, hpf, hpw⟩, -⟩, hA⟩ := hM
        obtain ⟨p1, p2⟩ := tidy_inner hn hp hpf
        obtain ⟨j', -, rfl⟩ := (hQ p).1 p1
        have hpw : (x j').2 - (x l).2 = w := hpw
        have hw := (h.band hk.2 ((inner_ne ho hn hc hl).1 p2)).2.1
        unfold BreakAt at hA
        rw [offs_mid] at hA
        rcases hA with ⟨hA, -⟩ | ⟨-, ⟨hA, -⟩ | ⟨-, ⟨-, hA⟩ | ⟨hA, -⟩⟩⟩
        · exact d1 hA
        · linarith
        · have hA := congrArg Prod.fst hA
          rw [d3] at hA
          have hA : (x l).1 = 0 + outward σ 0 (x l).1 / 2 := hA
          unfold outward at hA
          rw [ite_eq_left rfl, ite_eq_right x0] at hA
          rcases lt_or_gt_of_ne x0 with hx | hx
          · rw [Real.sign_of_neg hx] at hA
            rw [abs_of_neg hx] at hlt; linarith
          · rw [Real.sign_of_pos hx] at hA
            rw [abs_of_pos hx] at hlt; linarith
        · exact hA ⟨hlt, by linarith⟩
      exact down ⟨far, h5.trans h6⟩ h2 (by linarith) (by rw [d3, hbase])
  · rcases hdest with ⟨d1, -⟩ | ⟨d1, d2⟩ | ⟨-, d2, d3⟩
    · linarith [h1.1]
    · exact back ⟨h1.1.le, h1.2⟩ (le_antisymm (by linarith) (h4.trans h5)) d2
    · exact down h1 h6 (by linarith) (by rw [d3, hbase])
  · rcases hdest with ⟨-, d1, -⟩ | ⟨-, d2⟩ | ⟨-, d2, -⟩
    · linarith
    · exact back ⟨h4.trans h5, h6⟩ h1 d2
    · linarith

/-- **A look of a follower** after the call: it stays, or it is `f` and goes on to the row of rank `k`. -/
theorem Fell.look_foll (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hi : i ≠ l) {σ : ℝ} {Q : GridView m}
    {s z : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) z s) :
    z.2 = (x i).2 ∨ i = f ∧ row Ξ k ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  rcases off_follower ho hn hc (fun l' hl' => by rw [lead_one hn hc hl' hl]; exact h.off) hW hQ hs (inn i hi) with
    rfl | ⟨Ξ', k', k1, k2, rfl, k3, k4, k5⟩
  · obtain ⟨-, c2, c3, -⟩ := Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact .inl (le_antisymm c3 c2)
  obtain ⟨-, c2, c3, -⟩ := hT.vert hq k3
  have hsig := k4 l hl
  obtain ⟨o1, o2, -⟩ := SevenRow.sig_circle ho (onCol_of hn hc (inn i hi)) (foll_of (inn i hi)) k1 k2 Ξ'
  rw [← hsig] at o1 o2
  have near : |(x l).1| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((x l).2 - Ξ')]) (by norm_num)
  rcases h.lead with ⟨⟨h1, h2⟩, -, -, -, -, h7⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨-, -, h2, h3, -⟩
  · have hΞ : Ξ - 2 / 3 < Ξ' := by linarith
    have key : Ξ' = Ξ := by
      obtain ⟨a, b, hab, ⟨a1, a2⟩, b1, b2⟩ := two_more hn l f
      have one : ∀ j, j ≠ l → j ≠ f → j ≠ i → Ξ' = Ξ := fun j j1 j2 j3 => by
        have hj : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := (h.rest j j1 j2).1
        have hj' := (h.band hk.2 j1).2.1
        rcases k5 j j3 (inn j j1) with h | h
        · linarith
        · have h : (x j).2 = Ξ' - ((rk (palette col) (col j) : ℕ) + 1 / 2) := h
          linarith
      by_cases hai : a = i
      · exact one b b1 b2 fun h => hab (hai.trans h.symm)
      · exact one a a1 a2 hai
    subst key
    rcases h7 with h7 | h7
    swap
    · linarith
    obtain ⟨-, e2, e3⟩ := sig_same ho (onCol_of hn hc (inn i hi)) (foll_of (inn i hi)) (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl))
      k1 k2 ((rk_pos (mem_palette col f)).trans hk.1.le) hk.2 (hsig.symm.trans h7)
    obtain rfl := same_col hn hc (inn i hi) (inn f hfl) e2
    rw [← e3]
    exact .inr ⟨rfl, c2, c3⟩
  · linarith
  · linarith

/-- **One event keeps the state after the call** as long as the break is not complete: nobody else is called, and the leader never comes back.  The
last clauses are about the leader's way. -/
theorem Fell.evt (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card) (hB : ∃ g, g ≠ l ∧ (x g).2 = row Ξ (palette col).card)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hd : 0 ≤ d ∧ d ≤ q ∧ d ≤ 1 / 10) (hE : Evt col q x y x' y') :
    Fell col x' y' Ξ l f k ∧ left d (base (palette col).card Ξ) (x' l) ≤ left d (base (palette col).card Ξ) (x l) ∧
      left d (base (palette col).card Ξ) (y' l) ≤ left d (base (palette col).card Ξ) (y l) := by
  have k1 : 1 ≤ k := (rk_pos (mem_palette col f)).trans hk.1.le
  have hf : Inner n (x f).1 := (inner_ne ho hn hc hl).2 hfl
  have hp := (SevenRow.sig_circle ho (onCol_of hn hc hf) (foll_of hf) k1 hk.2 Ξ).1
  have hZ := base_low (palette col).card Ξ
  -- robots that move on
  have moved : (∀ g, ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ x' g = partWay (x g) (y g) γ) → y' = y → Fell col x' y' Ξ l f k ∧
      left d (base (palette col).card Ξ) (x' l) ≤ left d (base (palette col).card Ξ) (x l) ∧
      left d (base (palette col).card Ξ) (y' l) ≤ left d (base (palette col).card Ξ) (y l) := fun hm hy => by
    subst hy
    obtain ⟨β, b0, b1, hb⟩ := hm l
    obtain ⟨w1, w2⟩ := h.way.move hZ hd.1 hp b0 b1
    rw [← hb] at w1 w2
    refine ⟨⟨fun g g1 g2 => ?_, ?_, ?_⟩, w2, le_rfl⟩
    · obtain ⟨γ, -, -, hγ⟩ := hm g
      obtain ⟨r1, r2⟩ := h.rest g g1 g2
      exact ⟨by rw [hγ, part_snd, r1, r2]; ring, r2⟩
    · obtain ⟨γ, c0, c1, hγ⟩ := hm f
      obtain ⟨r1, r2, r3⟩ := h.fall
      have p1 := mul_nonneg c0 (sub_nonneg.2 r2)
      have p2 := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 r2)
      rw [hγ, part_snd]
      exact ⟨r1, by linarith, by linarith⟩
    · rw [same_x hn hc hc' hf]; exact w1
  have self : ∀ g, x g = partWay (x g) (y g) 0 := fun g => by unfold partWay; exact Prod.ext (by simp) (by simp)
  rcases hE with ⟨rfl, hy⟩ | ⟨i, β, b0, b1, hi, hne, hy⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hs, hT⟩
  · exact moved (fun g => ⟨0, le_rfl, zero_le_one, self g⟩) hy
  · refine moved (fun g => ?_) hy
    by_cases hg : g = i
    · subst hg; exact ⟨β, b0, b1, hi⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hne g hg]; exact self g⟩
  · by_cases hil : i = l
    · subst hil
      obtain ⟨w1, w2⟩ := h.look_lead ho hn hc hl hfl hk hB hW hq hd hQ hs hT
      have n0 := h.way.left_nonneg hZ hd.1
      refine ⟨⟨fun g g1 g2 => ?_, ?_, w1⟩, le_rfl, ?_⟩
      · rw [hne g g1]; exact h.rest g g1 g2
      · rw [hne f hfl]; exact h.fall
      · rw [hy]; exact w2.trans (max_le n0 (by linarith [hd.1]))
    · have hz := h.look_foll ho hn hc hl hfl hk hW hq hil hQ hs hT
      have el : y' l = y l := hne l (Ne.symm hil)
      refine ⟨⟨fun g g1 g2 => ?_, ?_, by rw [el]; exact h.lead⟩, le_rfl, by rw [el]⟩
      · by_cases hg : g = i
        · subst hg
          rcases hz with hz | ⟨hz, -⟩
          · rw [hz]; exact ⟨(h.rest g g1 g2).1, (h.rest g g1 g2).1⟩
          · exact absurd hz g2
        · rw [hne g hg]; exact h.rest g g1 g2
      · obtain ⟨r1, r2, r3⟩ := h.fall
        by_cases hg : f = i
        · subst hg
          rcases hz with hz | ⟨-, hz, hz'⟩
          · rw [hz]; exact ⟨r1.trans r2, le_rfl, r3⟩
          · exact ⟨hz, hz', r3⟩
        · rw [hne f hg]; exact ⟨r1, r2, r3⟩

/-! ## The complete break -/

/-- **When the break is complete, it is firm, at the height `base`**, whatever row `f` was sent to. -/
theorem Fell.firm (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : k ≤ (palette col).card) {H : ℝ} (hW : WaitX x H) :
    H = base (palette col).card Ξ ∧ Settled x y ∧ Firm x y (base (palette col).card Ξ) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hbase := row_base (palette col).card Ξ
  obtain ⟨a1, a2⟩ := hW.1 0 l hl
  rw [offs_mid] at a1
  have a3 := hW.2 f (inn f hfl)
  have a4 := (h.band hk hfl).2.1
  rcases h.lead with ⟨⟨h1, -⟩, -⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨⟨h1, h1'⟩, h2, h3, h4, -⟩
  · linarith
  · linarith
  have e1 : (y l).1 = (x l).1 := by
    rcases abs_eq_abs.1 (le_antisymm h4 (by linarith)) with h | h
    · exact h
    · rw [h] at h2; nlinarith [mul_self_nonneg (x l).1]
  have only : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one hn hc hl' hl⟩
  refine ⟨by rw [← a2, h1], fun b l' hl' => ?_, ⟨fun b l' hl' => ?_, ⟨0, l, hl, h1⟩, fun g hg => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := only b l' hl'
    refine ⟨⟨by rw [offs_mid]; exact a1, by rw [offs_mid, e1]; exact a1⟩, fun g hg => ?_⟩
    obtain ⟨⟨c1, c2⟩, -⟩ := h.band hk ((inner_ne ho hn hc hl).1 hg)
    constructor <;> linarith
  · obtain ⟨rfl, rfl⟩ := only b l' hl'
    exact ⟨by rw [offs_mid]; exact a1, e1, h1'.ge, by rw [h1, h1']⟩
  · obtain ⟨⟨c1, c2⟩, -⟩ := h.band hk ((inner_ne ho hn hc hl).1 hg)
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith⟩

end grid

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l f g : Fin n} {col : Fin n → Fin m} {Ξ : ℝ} {k : ℕ}

/-- **The loss while the state lasts**: only `f` is off its row, and by at most `κ - 1` rows, `κ` the number of colours. -/
theorem Fell.loss (h : Fell col x y Ξ l f k) (hk : k ≤ (palette col).card) (hg : g ≠ l) :
    (g ≠ f → (x g).2 = rowOf col Ξ g) ∧ rowOf col Ξ g - ((palette col).card - 1) ≤ (x g).2 ∧ (x g).2 ≤ rowOf col Ξ g := by
  have h1 : (1 : ℝ) ≤ (palette col).card := by exact_mod_cast (rk_pos (mem_palette col g)).trans (rk_le _ _)
  refine ⟨fun hf => (h.rest g hg hf).1, ?_⟩
  by_cases hf : g = f
  · subst hf
    obtain ⟨a, b, c⟩ := h.fall
    refine ⟨?_, c⟩
    have h2 : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
    have h3 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast hk
    have e1 : rowOf col Ξ g = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := rfl
    have e2 : row Ξ k = Ξ - (k + 1 / 2) := rfl
    linarith
  · rw [(h.rest g hg hf).1]
    exact ⟨by linarith, le_rfl⟩

/-- **Where the state starts**: all followers on their rows, the leader stopped at the signal point of `f` for another rank `k`, and `f` called to
the row of that rank. -/
theorem Fell.start (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l)
    (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card) (hx : ∀ g, g ≠ l → (x g).2 = rowOf col Ξ g)
    (hp : x l = sig n (palette col).card 0 Ξ (x f).1 k) (hy : ∀ g, g ≠ f → y g = x g) (hf : y f = ((x f).1, row Ξ k)) :
    Fell col x y Ξ l f k := by
  have inn := (inner_ne ho hn hc hl).2 hfl
  obtain ⟨o1, o2, o3⟩ := SevenRow.sig_circle ho (onCol_of hn hc inn) (foll_of inn) ((rk_pos (mem_palette col f)).trans hk.1.le) hk.2 Ξ
  rw [← hp] at o1 o2 o3
  have near : |(x l).1| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((x l).2 - Ξ)]) (by norm_num)
  have h1 : (rk (palette col) (col f) : ℝ) ≤ k := by exact_mod_cast hk.1.le
  refine ⟨fun g g1 g2 => ⟨hx g g1, by rw [hy g g2, hx g g1]⟩, ⟨by rw [hf], ?_, (hx f hfl).le⟩, .inl ?_⟩
  · rw [hf, hx f hfl]
    show Ξ - ((k : ℝ) + 1 / 2) ≤ Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2)
    linarith
  · rw [hy l hfl.symm]
    exact ⟨⟨by nlinarith [sq_pos_of_ne_zero o3], o2⟩, rfl, mul_self_pos.2 o3, le_rfl, by linarith, .inl hp⟩

/-- When nothing is left of the leader's way, the break is complete. -/
theorem Fell.done (h : Fell col x y Ξ l f k) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hk : k ≤ (palette col).card)
    {d : ℝ} (hd : 0 ≤ d) (h0 : left d (base (palette col).card Ξ) (x l) ≤ 0) : WaitX x (base (palette col).card Ξ) := by
  have hlow := base_low (palette col).card Ξ
  have hbase := row_base (palette col).card Ξ
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have key : (x l).2 = base (palette col).card Ξ ∧ |(x l).1| = 2 / 5 := by
    unfold left at h0
    rcases h.lead with ⟨⟨h1, h2⟩, -, -, h5, h6, -⟩ | ⟨⟨h1, h2⟩, -, h4, h5, -⟩ | ⟨⟨h1, -⟩, -, h3, h4, -⟩
    · rw [ite_eq_right (by intro h; linarith)] at h0; linarith
    · split_ifs at h0 <;> linarith
    · rw [ite_eq_left h1] at h0; exact ⟨h1, by linarith⟩
  refine ⟨fun b l' hl' => ?_, fun g hg => ?_⟩
  · obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl, offs_mid]
    exact ⟨key.2, key.1⟩
  · have := (h.band hk ((inner_ne ho hn hc hl).1 hg)).1.1
    linarith

/-- A follower of the last rank is on the last row. -/
theorem Fell.bottom (h : Fell col x y Ξ l f k) (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : ∃ g, g ≠ l ∧ (x g).2 = row Ξ (palette col).card := by
  obtain ⟨c, hcK, hr⟩ := SevenLateLooks.rank_onto (palette col) (k := (palette col).card) ((rk_pos (mem_palette col f)).trans (rk_le _ _)) le_rfl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hcK
  obtain ⟨j, hj, hr'⟩ : ∃ j, j ≠ l ∧ rk (palette col) (col j) = (palette col).card := by
    by_cases hi : i = l
    · obtain ⟨j, h1, h2⟩ := htw i
      exact ⟨j, by rwa [← hi], by rw [h2]; exact hr⟩
    · exact ⟨i, hi, hr⟩
  have hjf : j ≠ f := by rintro rfl; omega
  refine ⟨j, hj, (h.rest j hj hjf).1.trans ?_⟩
  unfold rowOf; rw [hr']

end grid

/-! ## Runs -/

section runs

variable {δ α c : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {Ξ : ℝ} {l f : Fin w.1.n} {k s T N : ℕ}

/-- **The whole course after the call**: up to the time `t` of the first complete break the state is `Fell`, so only `f` is off its row; the break is
complete at the height `base`, and nothing pending spoils it; it is firm up to `t₁`, when all followers are `1/10` lower on one row; from
`t₂` on the run is clean. -/
structure Course (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (l f : Fin w.1.n) (k s t t₁ t₂ : ℕ) : Prop where
  order : s ≤ t ∧ t ≤ t₁ ∧ t₁ ≤ t₂
  fell : ∀ u, s ≤ u → u ≤ t → Fell w.1.col (placesAt r α c u) (aimsAt r α c u) Ξ l f k
  first : ∀ u, s ≤ u → u < t → ¬ ∃ h, WaitX (placesAt r α c u) h
  wait : WaitX (placesAt r α c t) (base (palette w.1.col).card Ξ)
  ended : Over r α c t
  firm : ∀ u, t ≤ u → u ≤ t₁ → Firm (placesAt r α c u) (aimsAt r α c u) (base (palette w.1.col).card Ξ)
  home : HomeX (placesAt r α c t₁) (base (palette w.1.col).card Ξ - 1 / 10)
  clean : ∀ u, t₂ ≤ u → Clean α c (r.posAt u) (aimAt r u) w.1.col

/-- **The state lasts until the first complete break**, in every admitted run. -/
theorem fell_keeps (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hfl : f ≠ l)
    (hk : rk (palette w.1.col) (w.1.col f) < k ∧ k ≤ (palette w.1.col).card)
    (hS : Fell w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ l f k) :
    ∀ t, s ≤ t → (∀ u, s ≤ u → u < t → ¬ ∃ h, WaitX (placesAt r α c u) h) → Fell w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l f k := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hq := (div_pos hδ hFr.1).le
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hS
  | succ t ht ih =>
    intro hno
    have h := ih fun u h1 h2 => hno u h1 (h2.trans (Nat.lt_succ_self t))
    exact (h.evt (d := 0) ho hn (hc t ht) (hc (t + 1) (ht.trans (Nat.le_succ t))) (same_lead hn (hc s le_rfl) (hc t ht) hl) hfl hk (h.bottom hk w.2.2.2)
      (hno t ht (Nat.lt_succ_self t)) hq ⟨le_rfl, hq, by norm_num⟩ (unit_event hδ hr hn h2 (fr t ht)).2.1).1

/-- **The break is complete in time**: within `N` epochs, `3 κ + 4 ≤ N min (δ / α, 1 / 10)`. -/
theorem fell_breaks (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hfl : f ≠ l)
    (hk : rk (palette w.1.col) (w.1.col f) < k ∧ k ≤ (palette w.1.col).card)
    (hS : Fell w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ l f k)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween N s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ ∃ h, WaitX (placesAt r α c t) h := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hq := div_pos hδ hFr.1
  have sT := epochs_le hT
  by_contra hno
  push Not at hno
  have no : ∀ t, s ≤ t → t ≤ T → ¬ ∃ h, WaitX (placesAt r α c t) h := fun t h1 h2 ⟨h, h3⟩ => hno t h1 h2 h h3
  have key : ∀ t, s ≤ t → t ≤ T → Fell w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l f k := fun t h1 h3 =>
    fell_keeps hδ hr ho hn h2 hFr hl hfl hk hS t h1 fun u h4 h5 => no u h4 (h5.le.trans h3)
  have hL : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  set d := min (δ / α) (1 / 10) with hd'
  have hd : 0 ≤ d ∧ d ≤ δ / α ∧ d ≤ 1 / 10 := ⟨le_min hq.le (by norm_num), min_le_left _ _, min_le_right _ _⟩
  set Z := base (palette w.1.col).card Ξ with hZ
  have fall := epochs_falls (r := r) (i := l) hd.1 (X := fun t => left d Z (placesAt r α c t l)) (Y := fun t => left d Z (aimsAt r α c t l)) N hT
    (fun t h1 h4 => by
      obtain ⟨-, a1, a2⟩ := (key t h1 h4.le).evt ho hn (hc t h1) (hc (t + 1) (h1.trans (Nat.le_succ t))) (hL t h1) hfl hk
        ((key t h1 h4.le).bottom hk w.2.2.2) (no t h1 h4.le) hq.le hd (unit_event hδ hr hn h2 (fr t h1)).2.1
      exact ⟨a2, a1.trans (le_max_left _ _)⟩)
    (fun t h1 h4 => ⟨fun hk' => by
      obtain ⟨-, -, -, Q, σ, s', hQ, hs, hz⟩ := (unit_event hδ hr hn h2 (fr t h1)).2.2 l hk'
      exact ((key t h1 h4.le).look_lead ho hn (hc t h1) (hL t h1) hfl hk ((key t h1 h4.le).bottom hk w.2.2.2) (no t h1 h4.le) hq.le hd hQ hs hz).2,
      fun hk' => by
        show left d Z (placesAt r α c (t + 1) l) = left d Z (aimsAt r α c t l)
        rw [completes_aims (α := α) (c := c) hk']⟩)
  have hm := hS.way.left_le (base_low _ _) hd.1 (abs_nonneg _)
  have e0 : Ξ - Z = 3 * ((palette w.1.col).card : ℝ) + 5 / 2 := by rw [hZ]; unfold base; ring
  have h0 : left d Z (placesAt r α c T l) ≤ 0 :=
    (le_max_left _ _).trans (fall.trans (max_le le_rfl (by linarith [hm, hd.2.2])))
  exact no T sT le_rfl ⟨Z, (key T sT le_rfl).done ho hn (hc T sT) (hL T sT) hk.2 hd.1 h0⟩

/-- **After such a call nothing more is lost, and the start ends**: in every admitted run from the state `Fell`, for odd `n`, within `4 N` epochs,
the whole course is `Course`. -/
theorem fell_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hfl : f ≠ l)
    (hk : rk (palette w.1.col) (w.1.col f) < k ∧ k ≤ (palette w.1.col).card)
    (hS : Fell w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ l f k)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (N + ((N + N) + N)) s T) :
    ∃ t t₁ t₂, t₂ ≤ T ∧ Course r α c Ξ l f k s t t₁ t₂ := by
  obtain ⟨T₁, b1, hT⟩ := epochs_add N hT
  obtain ⟨T₂, b2, b3⟩ := epochs_add (N + N) hT
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hex := fell_breaks hδ hr ho hn h2 hFr hl hfl hk hS hN b1
  have hex' : ∃ t, s ≤ t ∧ ∃ h, WaitX (placesAt r α c t) h := by obtain ⟨t, a, -, b⟩ := hex; exact ⟨t, a, b⟩
  obtain ⟨st, H, hW⟩ := Nat.find_spec hex'
  have hmin : ∀ u, s ≤ u → u < Nat.find hex' → ¬ ∃ h, WaitX (placesAt r α c u) h := fun u h1 h3 h4 => Nat.find_min hex' h3 ⟨h1, h4⟩
  have tT : Nat.find hex' ≤ T₁ := by obtain ⟨t, a, b, d⟩ := hex; exact (Nat.find_min' hex' ⟨a, d⟩).trans b
  generalize Nat.find hex' = t at st hW hmin tT
  have hF : ∀ u, s ≤ u → u ≤ t → Fell w.1.col (placesAt r α c u) (aimsAt r α c u) Ξ l f k := fun u h1 h3 =>
    fell_keeps hδ hr ho hn h2 hFr hl hfl hk hS u h1 fun v h4 h5 => hmin v h4 (h5.trans_le h3)
  have hLt := same_lead hn (hc s le_rfl) (hc t st) hl
  obtain ⟨rfl, hset, hfirm⟩ := (hF t st le_rfl).firm ho hn (hc t st) hLt hfl hk.2 hW
  set Z := base (palette w.1.col).card Ξ with hZ
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * (δ / α) :=
    hN.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have e0 : Ξ - Z = 3 * ((palette w.1.col).card : ℝ) + 5 / 2 := by rw [hZ]; unfold base; ring
  obtain ⟨t', H', tt', t'T, -, hH'⟩ := firm_ends hδ hr hn h2 (fr t st) hfirm (N := N) (fun i => by
    by_cases hi : i = l
    · subst hi
      have a1 := (hW.1 0 i hLt).2
      have a2 := (hfirm.lead 0 i hLt).2.2.2
      constructor <;> linarith
    · have := (hF t st le_rfl).band hk.2 hi
      constructor <;> linarith [this.2.1, this.2.2]) (epochs_earlier tT b2)
  have hex2 : ∃ u, t ≤ u ∧ ∃ H, HomeX (placesAt r α c u) H := ⟨t', tt', H', hH'⟩
  obtain ⟨tt₁, H₁, hH₁⟩ := Nat.find_spec hex2
  have hmin2 : ∀ u, t ≤ u → u < Nat.find hex2 → ¬ ∃ h, HomeX (placesAt r α c u) h := fun u h1 h3 h4 => Nat.find_min hex2 h3 ⟨h1, h4⟩
  have t₁t' : Nat.find hex2 ≤ t' := Nat.find_min' hex2 ⟨tt', H', hH'⟩
  generalize Nat.find hex2 = t₁ at tt₁ hH₁ hmin2 t₁t'
  have hfi : ∀ u, t ≤ u → u ≤ t₁ → Firm (placesAt r α c u) (aimsAt r α c u) Z := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hfirm
    | succ u hu ih => exact fun h => firm_step hδ hr hn h2 (fr u (st.trans hu)) (ih (by omega)) (hmin2 u hu h)
  have hH : H₁ = Z - 1 / 10 := by
    have F := hfi t₁ tt₁ le_rfl
    obtain ⟨b, l', hl', e1⟩ := F.low
    have e2 := (hH₁.2.1 b l' hl').2
    rw [(F.lead b l' hl').1] at e2
    linarith
  obtain ⟨t₂, a1, a2, a3⟩ := coming_ends hδ hr hn h2 (fr t₁ (st.trans tt₁)) ((hfi t₁ tt₁ le_rfl).coming hH₁) (N := N) (by linarith)
    (epochs_earlier (t₁t'.trans t'T) b3)
  refine ⟨t, t₁, t₂, a2, ⟨st, tt₁, a1⟩, hF, hmin, hW, .inr (.inl hset), hfi, hH ▸ hH₁, fun u hu => ?_⟩
  induction u, hu using Nat.le_induction with
  | base => exact a3
  | succ u _ ih => exact clean_keeps δ hδ w r hr hn h2 α c u ih

end runs

/-! ## An event run from idle robots with this course -/

section final

open SevenHeightLoss (hue)
open SevenLossRun (leads_of low seat begun olds begun_cells half_seven begun_drop seat_far seat_four no_wait)
open SevenQuarterOther (Hush)
open SevenIdleLoss
open SevenLateLoss (lost lost_lead lost_six lost_foll lost_cells lost_leads lost_rules loss_chain)

variable {δ : ℝ}

/-- The places after the loss of two rows are such a state, with `f = 6` of rank `1` and `k = 3`. -/
theorem lost_fell {h : ℝ} (h1 : low - 1 / 3 < h) (h2 : h < low) : Fell hue (lost h) (lost h) low 3 6 3 := by
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have e6 : (lost h 6).2 = rowOf hue low 6 - 2 := by rw [lost_six]
  have r3 : row low 3 = rowOf hue low 6 - 2 := by unfold rowOf row; rw [r6]; push_cast; ring
  refine ⟨fun g g1 g2 => ?_, ⟨by rw [e6, r3], le_rfl, by rw [e6]; linarith⟩, .inr (.inl ?_)⟩
  · rw [lost_foll h g1 g2]; exact ⟨rfl, rfl⟩
  · rw [lost_lead, pK]
    have e1 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    refine ⟨⟨?_, ?_⟩, rfl, ?_, le_rfl, h2⟩
    · show 2 / 5 < |(1 / 2 : ℝ)|; rw [e1]; norm_num
    · show |(1 / 2 : ℝ)| ≤ 1 / 2; rw [e1]
    · show base (3 : ℕ) low ≤ h; unfold base; push_cast; linarith

/-- **An admitted run from idle robots reaches the state after the loss of two rows**, with no complete break since `begun`, `olds`.  The run is that of
`SevenIdleLoss.idle_loss`; here the places and targets at the end are given in full. -/
theorem reach_lost (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run δ, EAdmitted (axesAt δ) World.1 r ∧ ∃ s T, s ≤ T ∧ Framed 1 0 (r.posAt s) (aimAt r s) ∧
      (placesAt r 1 0 s = begun ∧ aimsAt r 1 0 s = olds) ∧ (∀ u, s ≤ u → u ≤ T → ¬ ∃ h, WaitX (placesAt r 1 0 u) h) ∧
      ∃ h, low - 1 / 3 < h ∧ h < low ∧ placesAt r 1 0 T = lost h ∧ aimsAt r 1 0 T = lost h := by
  have ho : Odd 7 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  obtain ⟨r₁, s, g₁, F₁, m₁⟩ := reach_begun h0 h1
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  obtain ⟨x, y, H₁, hc, hx, hr, ha, hy⟩ := SevenQuarterOther.reach_old hq
  have x4 : (x 4).1 = seat 4 := by rw [hr 4 (by decide)]
  have x6 : x 6 = (3, rowOf hue low 6) := by rw [hr 6 (by decide), s6]
  have row6 : rowOf hue low 6 = low - 3 / 2 := by unfold rowOf row; rw [r6]; push_cast; ring
  have near4 : ∀ g, g ≠ 3 → |(x 4).1| ≤ |(x g).1| := fun g hg => by rw [x4, hr g hg, seat_four, abs_one]; exact seat_far g hg
  have hl : Leads x 0 3 := leads_of ho (by rw [hx]; norm_num)
  have e1 : ang 7 3 0 3 3 = Real.pi / 2 - Real.pi / 14 := by
    unfold ang; rw [sub_zero, abs_of_pos (by norm_num)]; push_cast; ring
  have p0 := Real.pi_pos
  have hsig : δ ≤ low - (sig 7 (palette hue).card 0 low (x 6).1 3).2 := by
    rw [pK, x6]
    show δ ≤ low - (low - Real.sin (ang 7 3 0 3 3) / 3)
    rw [e1, Real.sin_pi_div_two_sub]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 14)
    have h2 := Real.pi_lt_d2
    have h4 : (Real.pi / 14) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [hq.2]
  have hpos : 0 < (sig 7 (palette hue).card 0 low (x 6).1 3).1 := by
    rw [pK, x6]
    show 0 < 0 + Real.sign (3 - 0) * (Real.cos (ang 7 3 0 3 3) / 3)
    rw [e1, Real.cos_pi_div_two_sub, sub_zero, Real.sign_of_pos (by norm_num)]
    have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 14) (by linarith) (by linarith)
    linarith
  obtain ⟨x', y', h, H₂, a3, a4, a5, a6, a7, a8⟩ := loss_chain (y := y) (q := δ) (e := Equiv.refl _) (l := 3) (a := 4) (f := 6) (k := 3) ho le_rfl
    (by rw [half_seven]; norm_num) hc hl twice hx (fun g hg => by rw [hr g hg]) (by decide) (by decide) (fun g hg _ => near4 g hg)
    ⟨0, 6, by decide⟩ (by rw [x4]; exact ha) hy (by decide) ⟨by rw [r6]; norm_num, by rw [pK]⟩ ⟨4, by decide, by decide, by rw [r4]; norm_num⟩ ⟨hq.1, hsig⟩ hpos
  have y6 : y' 6 = (3, rowOf hue low 6 - 2) := by
    rw [a4, x6, row6]; unfold row; exact Prod.ext rfl (by push_cast; ring)
  have six : ∀ g : Fin 7, y' g = lost h g := fun g => by
    by_cases g3 : g = 3
    · rw [g3, a6, lost_lead]
    · by_cases g6 : g = 6
      · rw [g6, y6, lost_six, s6]
      · rw [a5 g g3 g6, hr g g3, lost_foll h g3 g6]
  have ey : y' = lost h := funext six
  -- the run
  obtain ⟨r₂, a, g₂, E₂, m₂⟩ := chain_ext h0 (fun _ _ h => h.1.1) H₁ g₁ le_rfl F₁ m₁
  have F₂ : Fr (r₂.state s) := by rw [E₂.old s le_rfl]; exact F₁
  obtain ⟨r₃, b, g₃, E₃, m₃⟩ := chain_ext h0 (fun _ _ h => h.1) H₂ g₂ E₂.le F₂ m₂
  have near : ∀ k, s ≤ k → k ≤ b → |((vis (r₃.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [E₃.old s E₂.le, E₂.old s le_rfl, m₁.vis]; exact begun_drop.2.2
    | succ k hk ih =>
      intro hT
      have ih := ih (by omega)
      by_cases h : k < a
      · rw [E₃.old (k + 1) h]
        rw [E₃.old k h.le] at ih
        rcases E₂.step k hk h with h | h
        · rw [h]; exact ih
        · exact h.1.2.2
      · rcases E₃.step k (not_lt.1 h) hT with h | h
        · rw [h]; exact ih
        · exact h.2.2
  have sb : s ≤ b := E₂.le.trans E₃.le
  have near' : |(x' 3).1| < 2 / 5 := by have := near b sb le_rfl; rwa [m₃.vis] at this
  let NW : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ p => ¬ ∃ h, WaitX p.1 h
  have one' : ∀ a b : ℝ × ℝ, partWay a b 1 = b := fun a b => by unfold partWay; exact Prod.ext (by simp) (by simp)
  have ex : Function.update (Function.update x' 6 (y' 6)) 3 (y' 3) = lost h := by
    funext g
    by_cases g3 : g = 3
    · subst g3; exact (Function.update_self ..).trans (six 3)
    · rw [Function.update_of_ne g3]
      by_cases g6 : g = 6
      · subst g6; exact (Function.update_self ..).trans (six 6)
      · rw [Function.update_of_ne g6, a3 g g3, ← a5 g g3 g6]; exact six g
  obtain ⟨r₄, T₁, g₄, E₄, m₄⟩ := move_ext (R := NW) (i := 6) (β := 1) g₃ m₃ zero_le_one le_rfl
    (no_wait ho (by
      show |(Function.update x' 6 (partWay (x' 6) (y' 6) 1) 3).1| < 2 / 5
      rw [Function.update_of_ne (by decide)]; exact near'))
  obtain ⟨r₅, T, g₅, E₅, m₅⟩ := move_ext (R := NW) (i := 3) (β := 1) g₄ m₄ zero_le_one le_rfl
    (by rw [one', one']; show ¬ ∃ k, WaitX (Function.update (Function.update x' 6 (y' 6)) 3 (y' 3)) k; rw [ex]; exact (lost_rules h).2)
  rw [one', one', ex, ey] at m₅
  have E := E₄.trans E₅
  obtain ⟨r, hr', st⟩ := fair_run g₅ T
  have sT : s ≤ T := sb.trans E.le
  have Vs : r.state s = r₁.state s := by rw [st s sT, E.old s sb, E₃.old s E₂.le, E₂.old s le_rfl]
  have VT : vis (r.state T) = (lost h, lost h) := by rw [st T le_rfl, m₅.vis]
  have nb : ∀ u, s ≤ u → u ≤ b → ¬ ∃ h, WaitX (vis (r₅.state u)).1 h := fun u h h' => by
    rw [E.old u h']; exact no_wait ho (near u h h')
  have nw : ∀ u, b ≤ u → u ≤ T → ¬ ∃ h, WaitX (vis (r₅.state u)).1 h := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => nb b sb le_rfl
    | succ u hu ih =>
      intro hT
      rcases E.step u hu hT with h | h
      · rw [h]; exact ih (by omega)
      · exact h
  refine ⟨r, hr', s, T, sT, ?_, ⟨?_, ?_⟩, fun u h h' => ?_, h, a7, a8, ?_, ?_⟩
  · have : Fr (r.state s) := by rw [Vs]; exact F₁
    exact this
  · rw [places_vis, Vs, m₁.vis]
  · rw [aims_vis, Vs, m₁.vis]
  · rw [places_vis, st u h']
    rcases le_total u b with hb | hb
    · exact nb u h hb
    · exact nw u hb h'
  · rw [places_vis, VT]
  · rw [aims_vis, VT]

/-- **The loss of two rows in a run from idle robots, and all that comes after it** (`n = 7`, three colours, least move `δ ≤ 1/100` of the spacing).  At time
`T` robot `6` rests exactly two rows below its row, the other followers on their rows.  Then, within `4 N` epochs for every `N` with `13 ≤ N δ`: nobody else
leaves its row before the first complete break, which is exactly `23/2` below `low`; then all followers meet at `low - 58/5`, and the run is clean for ever. -/
theorem loss_once (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run δ, EAdmitted (axesAt δ) World.1 r ∧ ∃ s T, s ≤ T ∧ (placesAt r 1 0 s = begun ∧ aimsAt r 1 0 s = olds) ∧
      (∀ u, s ≤ u → u ≤ T → ¬ ∃ h, WaitX (placesAt r 1 0 u) h) ∧ (∃ h, placesAt r 1 0 T = lost h ∧ aimsAt r 1 0 T = lost h) ∧
      ∀ N T' : ℕ, 13 ≤ N * δ → r.EpochsBetween (N + ((N + N) + N)) T T' → ∃ t t₁ t₂, t₂ ≤ T' ∧
        Course (w := World) r 1 0 low 3 6 3 T t t₁ t₂ ∧ WaitX (placesAt r 1 0 t) (low - 23 / 2) ∧ HomeX (placesAt r 1 0 t₁) (low - 58 / 5) := by
  obtain ⟨r, hr, s, T, sT, hF, hb, hno, h, l1, l2, hx, hy⟩ := reach_lost h0 h1
  refine ⟨r, hr, s, T, sT, hb, hno, ⟨h, hx, hy⟩, fun N T' hN hT => ?_⟩
  have pK : (palette hue).card = 3 := by decide
  have h5 : 5 ≤ World.1.n := by show 5 ≤ 7; norm_num
  have hF' : Framed 1 0 (r.posAt T) (aimAt r T) := p2_frame δ h0 World r hr h5 two_hues 1 0 s hF T sT
  have hd : min (δ / 1) (1 / 10) = δ := by rw [div_one]; exact min_eq_left (by linarith)
  obtain ⟨t, t₁, t₂, a, C⟩ := fell_ends (w := World) (r := r) (l := (3 : Fin 7)) (f := (6 : Fin 7)) (k := 3) (Ξ := low) h0 hr
    (by show Odd 7; decide) h5 two_hues hF' (by rw [hx]; exact lost_leads h) (by show (6 : Fin 7) ≠ 3; decide)
    (by show rk (palette hue) (hue 6) < 3 ∧ 3 ≤ (palette hue).card; decide) (by rw [hx, hy]; exact lost_fell l1 l2)
    (by show 3 * ((palette hue).card : ℝ) + 4 ≤ _; rw [pK, hd]; push_cast; linarith) hT
  have eZ : base (palette World.1.col).card low = low - 23 / 2 := by
    show base (palette hue).card low = _; rw [pK]; unfold base; push_cast; ring
  refine ⟨t, t₁, t₂, a, C, by rw [← eZ]; exact C.wait, ?_⟩
  have := C.home
  rwa [eZ, show low - 23 / 2 - 1 / 10 = low - 58 / 5 by ring] at this

end final

end SevenMoreLoss

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
