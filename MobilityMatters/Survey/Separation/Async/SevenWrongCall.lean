module

public import MobilityMatters.Survey.Separation.Async.SevenRichRests

@[expose] public section

/-!
# `Rich` teams: the common height can be lost while the start is open (our revised program, seventh revision)

Hub task 7385, after task 7381 (`SevenRichRests`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

## Results

* `fixed_fails`: **`Fixed` fails** (item 1).  For every least move `0 < δ ≤ 1/10` (spacing `1`) there are 18 idle robots of two colours, a frame,
  `Rich`, not `Full`, `OnRows` for `Ξ = 0`, and an admitted run in which the start is open up to a time `T`, the height is `Fixed` at time `0` and
  **not** `Fixed` at time `T`.  Before `T` a follower *Looked* at a wrong signal (`WrongLook`), so the second case of
  `SevenRichRests.tidy_or_wrong` does occur, and `Clear` cannot be left out in `fixed_of_clear`.
* `not_fixed_all`: so the general statement for `OnRows` starts of `Rich` teams is false.
* `clear_start`, `clear_over` (item 4): the same team with both leaders at their bases has `Rich`, `OnRows`, a low follower and `Clear` together in
  every admitted run; such runs exist, and in each of them the start gets over (`SevenRichRests.over_from_frame`).  So task 7381 is not vacuous.
* `look_ext`, `move_ext`, `fair_run`: events of the folded grid as stretches of an admitted run, for these 18 robots (even `n`; before only 6, 7).

`18` is the least size of a `Rich` team (`SevenNotFull.rich_eighteen`), and `Full` needs `30` robots (`SevenNotFull.full_thirty`).

## The run

Robot `j` is in the folded column `j`; the colours alternate; the leaders are `0` and `17`.  Followers `5, ..., 8` are on `Ξ = 0`, all others on their
rows, leader `17` is at its base.  Leader `0` stands at the point that calls follower `3` to rank `2`; its own rank is `1`.
1. Follower `3` *Looks*.  It cannot see its own colour, takes the signal, and gets the target `-5/2`; its own row is `-3/2`.  It waits.
2. Leader `0` *Looks*.  With the true colour of `3` its view is not sound, so it breaks out at its own height `-1/6`.
   The scheduler stops it `1/6` inside its base, which is exactly on the ray to the right signal of follower `5`.
3. Leader `0` *Looks* there: the view is sound, since `3` has not moved, and it goes on to that signal.
4. Follower `5` *Looks*, obeys, and moves half of its way, to `-3/4`.  Then follower `3` moves to `-5/2`.
Now `3` and `5` are neither on `0` nor on their rows, and `7` is the only other far follower of their colour in this half.
The start stays open: with the target `-5/2` of `3` no height gives a service, and the rows and `Ξ` are both occupied, so there is no final phase.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| `0 < δ ≤ 1/10`, spacing `1` | hypothesis of `chain` (with `0 ≤ δ`) and `fixed_fails`; for larger `δ` nothing is said |
| `0 < δ`, admitted run from `calm` | hypotheses of `clear_start`, `clear_over` |
| `Fixed` in every `OnRows` start of a `Rich` team (item 1) | REFUTED (`not_fixed_all`) |
| Item 3 (`over_or_rests`, `over_from_frame` for all `OnRows` starts of `Rich` teams) by way of `Fixed` | that way is closed; the statements are NOT DECIDED |
| Item 2: after the loss the start still gets over, or `Rests` holds | PROVED in `SevenAfterWrong.lean` (hub task 7390): `first_over` for every admitted run from `first`; `over_or_rests`, `over_from_frame` for `Rich` teams and `OnRows` starts with a follower `5/4` below `Ξ`. OPEN without such a follower |
| Theorem 2 of the paper | NOT STATED here |

**Search** (C++, all rules literally, `n = 18`, two colours).  The run above was replayed before the proof.  Random runs from idle `OnRows` starts did
not find it: 138488 runs (seed 5), 4828 with a wrong call, `Fixed` never lost.  From places like those at time `T`: 116832 random runs (seeds 11, 12),
all over within 8 epochs, no second wrong call, no target below `-5/2`.  This is evidence for item 2, not a proof (the proof is in `SevenAfterWrong.lean`).

## What still separates this from the row

* `Rich` teams, `OnRows` starts that are not `Clear`, or with no follower `5/4` below `Ξ`: the end of the start, with an invariant weaker than `Fixed`.
* Teams that are not `Rich`, in particular all even `n ≤ 16`.
* Odd `n`.
* Starts that are not `OnRows`.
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

namespace SevenWrongCall

open Settle (Cells)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenCalls (Even even_of)
open SevenRowGroups (Fol Far Ex Rich colOf fol_iff at_col on_col sig_point shows_lead quiet_ray offs_base)
open SevenRowCalm (AtRow Wrong)
open SevenRowsNear (Fixed OnRows fixed_spot at_row rowOf_eq)
open SevenRichRests (WrongLook Tidy tidy_or_wrong)
open Six.Service (InOrder UnitDest OffRow Obeys serve_dest_lead serve_dest_foll inOrder_shift team_shift)

/-! ## The team: 18 robots, two colours in turn -/

/-- The colours: robot `j` is in the folded column number `j`; the colours alternate. -/
def hue (j : Fin 18) : Fin 2 := ⟨((j : ℕ) + 1) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The abscissa of the column of robot `j`. -/
def seat (j : Fin 18) : ℝ := ((j : ℕ) : ℝ) - 17 / 2

/-- The heights of the robots that never move in the run: the followers `6, 7, 8` and the leader `17` on `0`, all others on their rows under `0`. -/
def alt (j : Fin 18) : ℝ := if j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 17 then 0 else rowOf hue 0 j

/-- **The places of the run**: leader `0` at `p`, follower `3` at height `a`, follower `5` at height `c`. -/
def pos (p : ℝ × ℝ) (a c : ℝ) (j : Fin 18) : ℝ × ℝ :=
  if j = 0 then p else if j = 3 then (seat j, a) else if j = 5 then (seat j, c) else (seat j, alt j)

theorem half18 : half 18 = 17 / 2 := by unfold half; norm_num

theorem odd18 : ¬ Odd 18 := by decide

theorem five18 : 5 ≤ 18 := by norm_num

theorem base18 (b : ℝ) : Base 18 b ↔ b = 17 / 2 ∨ b = -(17 / 2) := by rw [base_even odd18, half18]

theorem baseL : Base 18 (-(17 / 2)) := (base18 _).2 (.inr rfl)

theorem baseR : Base 18 (17 / 2) := (base18 _).2 (.inl rfl)

theorem two_hues : ∃ i j : Fin 18, hue i ≠ hue j := by decide

theorem twice : ∀ i : Fin 18, ∃ j, j ≠ i ∧ hue j = hue i := by decide

theorem pal : palette hue = Finset.univ := by unfold palette; decide

theorem rk_univ (c : Fin 2) : rk (Finset.univ : Finset (Fin 2)) c = (c : ℕ) + 1 := by unfold rk; revert c; decide

theorem row_col {col : Fin 18 → Fin 2} (h : palette col = Finset.univ) (j : Fin 18) : rowOf col 0 j = -(((col j : ℕ) : ℝ) + 3 / 2) := by
  unfold rowOf row; rw [h, rk_univ]; push_cast; ring

theorem hue0 {j : Fin 18} (h : hue j = 0) : rowOf hue 0 j = -(3 / 2) := by rw [row_col pal, h]; norm_num

theorem hue1 {j : Fin 18} (h : hue j = 1) : rowOf hue 0 j = -(5 / 2) := by rw [row_col pal, h]; norm_num

theorem row_or (j : Fin 18) : rowOf hue 0 j = -(3 / 2) ∨ rowOf hue 0 j = -(5 / 2) := by
  have : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  exact (this (hue j)).imp hue0 hue1

variable {p p' : ℝ × ℝ} {a a' c c' : ℝ} {j : Fin 18}

theorem pos_l : pos p a c 0 = p := ite_eq_left rfl

theorem pos_f : pos p a c 3 = (seat 3, a) := by unfold pos; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem pos_g : pos p a c 5 = (seat 5, c) := by
  unfold pos; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem pos_o (h0 : j ≠ 0) (h3 : j ≠ 3) (h5 : j ≠ 5) : pos p a c j = (seat j, alt j) := by
  unfold pos; rw [ite_eq_right h0, ite_eq_right h3, ite_eq_right h5]

theorem pos_fst (h0 : j ≠ 0) : (pos p a c j).1 = seat j := by unfold pos; rw [ite_eq_right h0]; split_ifs <;> rfl

theorem upd_l : Function.update (pos p a c) 0 p' = pos p' a c := funext fun j => by
  by_cases h : j = 0
  · subst h; rw [Function.update_self, pos_l]
  · rw [Function.update_of_ne h]; unfold pos; rw [ite_eq_right h, ite_eq_right h]

theorem upd_f : Function.update (pos p a c) 3 (seat 3, a') = pos p a' c := funext fun j => by
  by_cases h : j = 3
  · subst h; rw [Function.update_self, pos_f]
  · rw [Function.update_of_ne h]; unfold pos; rw [ite_eq_right h, ite_eq_right h]

theorem upd_g : Function.update (pos p a c) 5 (seat 5, c') = pos p a c' := funext fun j => by
  by_cases h : j = 5
  · subst h; rw [Function.update_self, pos_g]
  · rw [Function.update_of_ne h]; unfold pos; rw [ite_eq_right h, ite_eq_right h]

theorem alt_row (h : ¬ (j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 17)) : alt j = rowOf hue 0 j := ite_eq_right h

theorem alt_zero (h : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 17) : alt j = 0 := ite_eq_left h

theorem alt_or (j : Fin 18) : alt j = 0 ∨ alt j = rowOf hue 0 j := by unfold alt; split_ifs <;> simp

theorem seat_l : seat 0 = -(17 / 2) := by unfold seat; norm_num

theorem seat_r : seat 17 = 17 / 2 := by unfold seat; norm_num

theorem col_refl (j : Fin 18) : colOf (Equiv.refl _) j = seat j := by
  show ((j : ℕ) : ℝ) - half 18 = _; rw [half18]; rfl

theorem seat_base : Base 18 (seat j) ↔ j = 0 ∨ j = 17 := by
  rw [base18]
  constructor
  · rintro (h | h)
    · right; unfold seat at h
      have : ((j : ℕ) : ℝ) = (17 : ℕ) := by push_cast; linarith
      exact Fin.ext (by exact_mod_cast this)
    · left; unfold seat at h
      have : ((j : ℕ) : ℝ) = 0 := by linarith
      have : (j : ℕ) = 0 := by exact_mod_cast this
      exact Fin.ext this
  · rintro (rfl | rfl)
    · right; exact seat_l
    · left; exact seat_r

theorem fol18 : Fol (Equiv.refl _) j ↔ j ≠ 0 ∧ j ≠ 17 := by
  unfold Fol; rw [col_refl, seat_base, not_or]

/-- The leader `0` is in the column of its base. -/
def Mid (p : ℝ × ℝ) : Prop := -(1 / 2) ≤ p.1 + 17 / 2 ∧ p.1 + 17 / 2 < 1 / 3

theorem cell_l {u : ℝ} (h : -(1 / 2) ≤ u + 17 / 2 ∧ u + 17 / 2 < 1 / 3) : FCol 18 ((0 : Fin 18) : ℕ) u := by
  unfold FCol Sel
  left
  rw [half18, show ((((0 : Fin 18) : ℕ) : ℝ) - 17 / 2) = -(17 / 2) by norm_num, wide_neg_half (by norm_num)]
  exact ⟨baseL, h.2, h.1⟩

theorem cell_seat (j : Fin 18) : FCol 18 j (seat j) := by
  by_cases h0 : j = 0
  · subst h0; exact cell_l (by rw [seat_l]; norm_num)
  unfold FCol Sel
  have e : ((j : ℕ) : ℝ) - half 18 = seat j := by rw [half18]; rfl
  rw [e]
  by_cases h : j = 17
  · subst h
    left
    rw [seat_r, wide_half (by norm_num)]
    exact ⟨baseR, by norm_num, by norm_num⟩
  · exact .inr ⟨fun hb => (seat_base.1 hb).elim h0 h, rfl⟩

theorem cells_pos (hp : Mid p) : Cells (pos p a c) (Equiv.refl _) := fun j => by
  show FCol 18 j _
  by_cases h : j = 0
  · subst h; rw [pos_l]; exact cell_l hp
  · rw [pos_fst h]; exact cell_seat j

section places

variable {x y : Fin 18 → ℝ × ℝ} {b : ℝ} {l f : Fin 18}

theorem leads18 (hc : Cells x (Equiv.refl _)) : Leads x b l ↔ (l = 0 ∧ b = -(17 / 2)) ∨ (l = 17 ∧ b = 17 / 2) := by
  rw [Settle.lead_iff five18 hc]
  show Base 18 b ∧ b = ((l : ℕ) : ℝ) - half 18 ↔ _
  rw [show ((l : ℕ) : ℝ) - half 18 = seat l by rw [half18]; rfl]
  constructor
  · rintro ⟨h, rfl⟩
    rcases seat_base.1 h with rfl | rfl
    · exact .inl ⟨rfl, seat_l⟩
    · exact .inr ⟨rfl, seat_r⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨baseL, seat_l.symm⟩
    · exact ⟨baseR, seat_r.symm⟩

theorem inner18 (hc : Cells x (Equiv.refl _)) : Inner 18 (x f).1 ↔ f ≠ 0 ∧ f ≠ 17 := (fol_iff five18 hc).symm.trans fol18

theorem foll18 (hc : Cells x (Equiv.refl _)) (h : f ≠ 0 ∧ f ≠ 17) : Foll 18 (x f).1 := ((inner18 hc).2 h).foll

theorem own_l : Own (-(17 / 2)) (seat j) ↔ (j : ℕ) ≤ 8 := by
  unfold Own seat
  constructor
  · intro h
    by_contra hj
    have : (9 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ (j : ℕ) by omega)
    nlinarith
  · intro h
    have : ((j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast h
    nlinarith

theorem own_r : Own (17 / 2) (seat j) ↔ 9 ≤ (j : ℕ) := by
  unfold Own seat
  constructor
  · intro h
    by_contra hj
    have : ((j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show (j : ℕ) ≤ 8 by omega)
    nlinarith
  · intro h
    have : (9 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith

theorem dist_l (j : Fin 18) : |seat j - -(17 / 2)| = ((j : ℕ) : ℝ) := by
  unfold seat; rw [show ((j : ℕ) : ℝ) - 17 / 2 - -(17 / 2) = ((j : ℕ) : ℝ) by ring]; exact abs_of_nonneg (Nat.cast_nonneg _)

/-- Places in the columns, and the leaders near their bases: a team for the lemmas of the service. -/
theorem team18 {col : Fin 18 → Fin 2} (h2 : ∃ i j, col i ≠ col j) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hc : Cells x (Equiv.refl _))
    (h0 : Near (x 0).1 (-(17 / 2))) (h17 : Near (x 17).1 (17 / 2)) : Team x col (Equiv.refl _) := by
  refine ⟨five18, fun j => ?_, h2, ht⟩
  show Col 18 j (x j).1
  have e : ((j : ℕ) : ℝ) - half 18 = seat j := by rw [half18]; rfl
  unfold Col Sel
  rw [e]
  by_cases hj : j = 0
  · subst hj; rw [seat_l]; exact .inl ⟨baseL, h0⟩
  by_cases hj' : j = 17
  · subst hj'; rw [seat_r]; exact .inl ⟨baseR, h17⟩
  refine .inr ⟨fun hb => (seat_base.1 hb).elim hj hj', ?_⟩
  rw [at_col five18 hc (fol18.2 ⟨hj, hj'⟩), col_refl]

/-- **Places in order**: every follower on `0` or on its row; the leader `0` on the ray to the signal point of `f₀`, all nearer followers on
their rows; `f₀` itself may be on its way down if the leader is at the signal point. -/
theorem in_order {col : Fin 18 → Fin 2} (hp : palette col = Finset.univ) (hT : Team x col (Equiv.refl _)) (hc : Cells x (Equiv.refl _))
    (h12 : col 1 ≠ col 2) (h17 : x 17 = (17 / 2, 0)) {f₀ : Fin 18} (hf₀ : f₀ ≠ 0 ∧ (f₀ : ℕ) ≤ 8) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1)
    (h0 : x 0 = onWay (-(17 / 2)) 0 (signalFor col x (-(17 / 2)) 0 f₀) s)
    (good : ∀ j : Fin 18, j ≠ 0 → j ≠ 17 → j ≠ f₀ → (x j).2 = 0 ∨ (x j).2 = rowOf col 0 j)
    (hf : ((x f₀).2 = 0 ∨ (x f₀).2 = rowOf col 0 f₀) ∨ s = 1 ∧ rowOf col 0 f₀ ≤ (x f₀).2 ∧ (x f₀).2 ≤ 0)
    (near : ∀ j : Fin 18, j ≠ 0 → (j : ℕ) < f₀ → (x j).2 = rowOf col 0 j) : InOrder col x x 0 := by
  have hl0 : Leads x (-(17 / 2)) 0 := (leads18 hc).2 (.inl ⟨rfl, rfl⟩)
  have hl17 : Leads x (17 / 2) 17 := (leads18 hc).2 (.inr ⟨rfl, rfl⟩)
  have fo : ∀ {f : Fin 18}, Foll 18 (x f).1 → f ≠ 0 ∧ f ≠ 17 := fun {f} h =>
    ⟨fun h0 => by subst h0; exact hT.not_foll hl0 h, fun h0 => by subst h0; exact hT.not_foll hl17 h⟩
  have atc : ∀ {f : Fin 18}, f ≠ 0 ∧ f ≠ 17 → (x f).1 = seat f := fun {f} h => by rw [at_col five18 hc (fol18.2 h), col_refl]
  have hf17 : f₀ ≠ 0 ∧ f₀ ≠ 17 := ⟨hf₀.1, fun h => by have := hf₀.2; rw [h] at this; exact absurd this (by decide)⟩
  have F0 := foll18 hc hf17
  have O0 : Own (-(17 / 2)) (x f₀).1 := by rw [atc hf17]; exact own_l.2 hf₀.2
  have F16 := foll18 (x := x) (f := 16) hc ⟨by decide, by decide⟩
  have O16 : Own (17 / 2) (x 16).1 := by rw [atc ⟨by decide, by decide⟩]; exact own_r.2 (by decide)
  have w0 : ∀ (b : ℝ) (S : ℝ × ℝ), onWay b 0 S 0 = (b, 0) := fun b S => by unfold onWay; simp
  have w1 : ∀ (b : ℝ) (S : ℝ × ℝ), onWay b 0 S 1 = S := fun b S => by unfold onWay; ext <;> simp
  refine ⟨.inl ⟨⟨⟨1, 2, foll18 hc ⟨by decide, by decide⟩, foll18 hc ⟨by decide, by decide⟩, h12⟩, fun f hff => ⟨rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : f = f₀
    · subst h
      rcases hf with hf | ⟨rfl, h1, h2⟩
      · exact .inl ⟨rfl, hf⟩
      · exact .inr ⟨h1, le_rfl, h2, _, 0, hl0, O0, by rw [h0, w1], rfl⟩
    · exact .inl ⟨rfl, good f (fo hff).1 (fo hff).2 h⟩
  · intro b l hl
    rcases (leads18 hc).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f₀, F0, O0, s, s, s0.le, s1, s0.le, s1, h0, h0, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨16, F16, O16, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [w0, h17], by rw [w0, h17],
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · have key : ∀ b l, Leads x b l → OrdAt col x b 0 (x l) := fun b l hl f hff hfo s' s0' s1' he => by
      rcases (leads18 hc).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h0] at he
        obtain ⟨-, rfl⟩ := ray_one hT baseL F0 O0 hff hfo s0 s1 s0'.le s1' he
        intro f' h1 h2 h3
        rw [atc (fo h1), atc hf17, dist_l, dist_l] at h3
        exact near f' (fo h1).1 (by exact_mod_cast h3)
      · rw [h17] at he
        have he : onWay (17 / 2) 0 (signalFor col x (17 / 2) 0 f) s' = onWay (17 / 2) 0 (signalFor col x (17 / 2) 0 16) 0 := by
          rw [w0, ← he]
        obtain ⟨h, -⟩ := ray_one hT baseR hff hfo F16 O16 s0' s1' le_rfl zero_le_one he
        exact absurd h s0'.ne'
    exact fun b l hl => ⟨key b l hl, key b l hl⟩
  · intro b l hl _ _
    rw [hp]
    have e : row 0 (Finset.univ : Finset (Fin 2)).card = -(5 / 2) := by unfold row; rw [Finset.card_univ, Fintype.card_fin]; norm_num
    rw [e]
    rcases (leads18 hc).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0]
      show _ ≤ 0 + s * (0 - Real.sin _ / 3 - 0)
      have := Real.sin_le_one (ang 18 (palette col).card (-(17 / 2)) (x f₀).1 (rk (palette col) (col f₀)))
      nlinarith
    · rw [h17]; norm_num

/-- **In an ordered state the rules of the seventh revision are those of the service.** -/
theorem ordered_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hT : Team x col e) (hC : InOrder col x y Ξ) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep 1 n (palette col) Q (x i).1 s) :
    UnitDest col x i (s.1, s.2 + (x i).2) :=
  ⟨Q, 1, s, .inl rfl, hQ, (Six.Service.look_same (team_shift hT _) (inOrder_shift _ hC) hQ (sub_self _)).1
    ((look_six (team_shift hT _) (inOrder_shift _ hC) hQ (sub_self _)).1 hs), rfl⟩

end places

/-! ## The numbers of the run -/

/-- The wrong signal: the point that calls follower `3` to the row of rank `2`. -/
def bad : ℝ × ℝ := (-(17 / 2) + √3 / 6, -(1 / 6))

/-- The stop of the leader on its way out: on the ray to `sgn`. -/
def mid : ℝ × ℝ := (-(17 / 2) + 1 / 6, -(1 / 6))

/-- The right signal point for follower `5`. -/
def sgn : ℝ × ℝ := (-(17 / 2) + √2 / 6, -(√2 / 6))

/-- The destination of the leader when it breaks out. -/
def out : ℝ × ℝ := (-9, -(1 / 6))

theorem sq3 : √3 * √3 = 3 ∧ 17 / 10 < √3 ∧ √3 < 9 / 5 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  exact ⟨h, by nlinarith, by nlinarith⟩

theorem sq2 : √2 * √2 = 2 ∧ 7 / 5 < √2 ∧ √2 < 3 / 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  exact ⟨h, by nlinarith, by nlinarith⟩

theorem mid_bad : Mid bad := by obtain ⟨-, h1, h2⟩ := sq3; unfold Mid bad; constructor <;> simp only <;> linarith
theorem mid_mid : Mid mid := by unfold Mid mid; constructor <;> norm_num
theorem mid_sgn : Mid sgn := by obtain ⟨-, h1, h2⟩ := sq2; unfold Mid sgn; constructor <;> simp only <;> linarith
theorem mid_out : Mid out := by unfold Mid out; constructor <;> norm_num

theorem near_of {p : ℝ × ℝ} (h : -(1 / 3) < p.1 + 17 / 2 ∧ p.1 + 17 / 2 < 1 / 3) : Near p.1 (-(17 / 2)) := by
  unfold Near; rw [abs_lt]; constructor <;> linarith

theorem near_bad : Near bad.1 (-(17 / 2)) := near_of (by obtain ⟨-, h1, h2⟩ := sq3; unfold bad; constructor <;> simp only <;> linarith)
theorem near_mid : Near mid.1 (-(17 / 2)) := near_of (by unfold mid; constructor <;> norm_num)
theorem near_sgn : Near sgn.1 (-(17 / 2)) := near_of (by obtain ⟨-, h1, h2⟩ := sq2; unfold sgn; constructor <;> simp only <;> linarith)

theorem sig_bad : sig 18 2 (-(17 / 2)) 0 (seat 3) 2 = bad := by
  have e : seat 3 - -(17 / 2) = 3 := by unfold seat; norm_num
  have h : ang 18 2 (-(17 / 2)) (seat 3) 2 = Real.pi / 6 := by unfold ang; rw [e]; norm_num; ring
  unfold sig bad
  rw [h, e, Real.sign_of_pos (by norm_num), Real.cos_pi_div_six, Real.sin_pi_div_six]
  ext <;> simp only <;> ring

theorem sig_sgn : sig 18 2 (-(17 / 2)) 0 (seat 5) 1 = sgn := by
  have e : seat 5 - -(17 / 2) = 5 := by unfold seat; norm_num
  have h : ang 18 2 (-(17 / 2)) (seat 5) 1 = Real.pi / 4 := by unfold ang; rw [e]; norm_num; ring
  unfold sig sgn
  rw [h, e, Real.sign_of_pos (by norm_num), Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext <;> simp only <;> ring

theorem card2 {col : Fin 18 → Fin 2} (h : palette col = Finset.univ) : (palette col).card = 2 := by rw [h]; rfl

/-! ## The looks -/

theorem pos17 : pos p a c 17 = (17 / 2, 0) := by
  rw [pos_o (by decide) (by decide) (by decide), alt_zero (by decide), seat_r]

theorem near17 : Near (pos p a c 17).1 (17 / 2) := by rw [pos17]; unfold Near; norm_num

/-- Follower `3` seen as if it had the other colour. -/
def hue' : Fin 18 → Fin 2 := Function.update hue 3 1

theorem pal' : palette hue' = Finset.univ := by unfold palette hue'; decide

/-- The followers that are not `3` or `5` are on `0` or on their rows. -/
theorem good_o (h0 : j ≠ 0) (h3 : j ≠ 3) (h5 : j ≠ 5) : (pos p a c j).2 = 0 ∨ (pos p a c j).2 = rowOf hue 0 j := by
  rw [pos_o h0 h3 h5]; exact alt_or j

theorem low_o (h0 : j ≠ 0) (h3 : j ≠ 3) (h : (j : ℕ) < 5) : (pos p a c j).2 = rowOf hue 0 j := by
  have h5 : ∀ j : Fin 18, (j : ℕ) < 5 → j ≠ 5 ∧ ¬ (j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 17) := by decide
  rw [pos_o h0 h3 (h5 j h).1]; exact alt_row (h5 j h).2

/-- **The wrong call.**  Follower `3` cannot see its own colour: it takes the signal and goes to the row of rank `2`. -/
theorem look_f {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (pos bad (-(3 / 2)) 0 3).2 (pos bad (-(3 / 2)) 0)) hue 3 Q)
    (hs : GridStep 1 18 (palette hue) Q (pos bad (-(3 / 2)) 0 3).1 s) :
    (s.1, s.2 + (pos bad (-(3 / 2)) 0 3).2) = (seat 3, -(5 / 2)) := by
  set x := pos bad (-(3 / 2)) 0 with hx
  have hc : Cells x (Equiv.refl _) := cells_pos mid_bad
  have eo : ∀ j : Fin 18, j ≠ 3 → hue' j = hue j := fun j h => Function.update_of_ne h _ _
  have ro : ∀ j : Fin 18, j ≠ 3 → rowOf hue' 0 j = rowOf hue 0 j := fun j h => by rw [row_col pal', row_col pal, eo j h]
  have r3 : rowOf hue' 0 3 = -(5 / 2) := by rw [row_col pal', show hue' 3 = 1 from Function.update_self ..]; norm_num
  have hT : Team x hue' (Equiv.refl _) := team18 (by unfold hue'; decide) (by unfold hue'; decide) hc (by rw [hx, pos_l]; exact near_bad) near17
  have hsig : x 0 = signalFor hue' x (-(17 / 2)) 0 3 := by
    unfold signalFor
    rw [card2 pal', pal', rk_univ, show hue' 3 = 1 from Function.update_self .., hx, pos_l, pos_f]
    exact sig_bad.symm
  have x3 : (x 3).2 = -(3 / 2) := by rw [hx, pos_f]
  have hO : InOrder hue' x x 0 := by
    refine in_order pal' hT hc (by unfold hue'; decide) pos17 (f₀ := 3) ⟨by decide, by decide⟩ one_pos le_rfl ?_ (fun j h0 _ h3 => ?_)
      (.inr ⟨rfl, by rw [r3, x3]; norm_num, by rw [x3]; norm_num⟩) fun j h0 h3 => ?_
    · rw [← hsig]; unfold onWay; ext <;> simp
    · rw [ro j h3]
      by_cases h5 : j = 5
      · subst h5; left; rw [hx, pos_g]
      · exact good_o h0 h3 h5
    · have h3 : (j : ℕ) < 3 := h3
      have : j ≠ 3 := fun h => by rw [h] at h3; exact absurd h3 (by decide)
      rw [ro j this]; exact low_o h0 this (by omega)
  have hQ' : Sight (lower (x 3).2 x) hue' 3 Q := fun q => (hQ q).trans
    ⟨fun ⟨j, h, e⟩ => ⟨j, h, by rw [eo j h]; exact e⟩, fun ⟨j, h, e⟩ => ⟨j, h, by rw [← eo j h]; exact e⟩⟩
  have hs' : GridStep 1 18 (palette hue') Q (x 3).1 s := by rw [pal', ← pal]; exact hs
  have F3 : Foll 18 (x 3).1 := foll18 hc ⟨by decide, by decide⟩
  have x31 : (x 3).1 = seat 3 := pos_fst (by decide)
  have := (serve_dest_foll hT (hO.1.elim And.left fun h => ?_) ⟨3, F3, by rw [r3, x3]; norm_num⟩ F3 (ordered_dest hT hO hQ' hs')).2
    (-(17 / 2)) 0 ((leads18 hc).2 (.inl ⟨rfl, rfl⟩)) ⟨F3, by rw [x31]; exact own_l.2 (by decide), by rw [r3, x3]; norm_num,
      by rw [x3]; norm_num, hsig⟩
  · rw [this, r3, x31]
  · exfalso
    have h1 := (h.foll 3 F3).2.1
    unfold gap at h1
    rw [r3, x3] at h1
    norm_num [abs_le] at h1

/-- The state while leader `0` is on the ray to the signal point of follower `5`. -/
theorem order_ray {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (hp : p = onWay (-(17 / 2)) 0 sgn s) (hm : Mid p) (hN : Near p.1 (-(17 / 2))) :
    Team (pos p (-(3 / 2)) 0) hue (Equiv.refl _) ∧ InOrder hue (pos p (-(3 / 2)) 0) (pos p (-(3 / 2)) 0) 0 ∧
      signalFor hue (pos p (-(3 / 2)) 0) (-(17 / 2)) 0 5 = sgn := by
  have hc : Cells (pos p (-(3 / 2)) 0) (Equiv.refl _) := cells_pos hm
  have hT : Team (pos p (-(3 / 2)) 0) hue (Equiv.refl _) := team18 two_hues twice hc (by rw [pos_l]; exact hN) near17
  have hsig : signalFor hue (pos p (-(3 / 2)) 0) (-(17 / 2)) 0 5 = sgn := by
    unfold signalFor
    rw [card2 pal, pal, rk_univ, show hue 5 = 0 by decide, pos_g]
    exact sig_sgn
  refine ⟨hT, in_order pal hT hc (by decide) pos17 (f₀ := 5) ⟨by decide, by decide⟩ s0 s1 (by rw [hsig, pos_l]; exact hp)
    (fun j h0 _ h5 => ?_) (.inl (.inl (by rw [pos_g]))) fun j h0 h5 => ?_, hsig⟩
  · by_cases h3 : j = 3
    · subst h3; right; rw [pos_f, hue0 (by decide)]
    · exact good_o h0 h3 h5
  · by_cases h3 : j = 3
    · subst h3; rw [pos_f, hue0 (by decide)]
    · exact low_o h0 h3 h5

/-- **The stop is on the ray, and the leader goes on to the right signal of follower `5`.** -/
theorem look_l {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (pos mid (-(3 / 2)) 0 0).2 (pos mid (-(3 / 2)) 0)) hue 0 Q)
    (hs : GridStep 1 18 (palette hue) Q (pos mid (-(3 / 2)) 0 0).1 s) : (s.1, s.2 + (pos mid (-(3 / 2)) 0 0).2) = sgn := by
  obtain ⟨q1, q2, q3⟩ := sq2
  have s0 : 0 < √2 / 2 := by linarith
  have s1 : √2 / 2 < 1 := by linarith
  have hp : mid = onWay (-(17 / 2)) 0 sgn (√2 / 2) := by
    unfold mid sgn onWay
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith [show √2 / 2 * (√2 / 6) = 1 / 6 by linarith]
  obtain ⟨hT, hO, hsig⟩ := order_ray s0 s1.le hp mid_mid near_mid
  set x := pos mid (-(3 / 2)) 0 with hx
  have hc : Cells x (Equiv.refl _) := cells_pos mid_mid
  have F5 : Foll 18 (x 5).1 := foll18 hc ⟨by decide, by decide⟩
  have O5 : Own (-(17 / 2)) (x 5).1 := by rw [show (x 5).1 = seat 5 from pos_fst (by decide)]; exact own_l.2 (by decide)
  have off : OffRow hue x 0 5 := ⟨F5, by rw [hx, pos_g, hue0 (by decide)]; norm_num⟩
  have h0 : x 0 = onWay (-(17 / 2)) 0 (signalFor hue x (-(17 / 2)) 0 5) (√2 / 2) := by rw [hsig, hx, pos_l]; exact hp
  have hS : Serve hue x x 0 := hO.1.elim And.left fun h => by
    exfalso
    have h1 := (h.foll 5 F5).2.1
    unfold gap at h1
    rw [hx, pos_g, hue0 (by decide)] at h1
    norm_num [abs_le] at h1
  rcases serve_dest_lead hT hS ⟨5, off⟩ ((leads18 hc).2 (.inl ⟨rfl, rfl⟩)) (ordered_dest hT hO hQ hs) with
    ⟨-, ⟨g, g1, g2, -, -, g3⟩ | h⟩ | ⟨f, f1, f2, s', a0, a1, e, h⟩
  · exfalso
    have g3 : onWay (-(17 / 2)) 0 (signalFor hue x (-(17 / 2)) 0 5) (√2 / 2) = onWay (-(17 / 2)) 0 (signalFor hue x (-(17 / 2)) 0 g) 1 := by
      rw [← h0, g3]; unfold onWay; ext <;> simp
    have := (ray_one hT baseL F5 O5 g1 g2 s0 s1.le zero_le_one le_rfl g3).1
    linarith
  · exact absurd O5 (h 5 off)
  · rw [h0] at e
    obtain ⟨-, rfl⟩ := ray_one hT baseL F5 O5 f1 f2 s0 s1.le a0 a1 e
    rcases h with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [h, hsig]
    · exact absurd h off.2

/-- **The right call** of follower `5`. -/
theorem look_g {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (pos sgn (-(3 / 2)) 0 5).2 (pos sgn (-(3 / 2)) 0)) hue 5 Q)
    (hs : GridStep 1 18 (palette hue) Q (pos sgn (-(3 / 2)) 0 5).1 s) :
    (s.1, s.2 + (pos sgn (-(3 / 2)) 0 5).2) = (seat 5, -(3 / 2)) := by
  have hp : sgn = onWay (-(17 / 2)) 0 sgn 1 := by unfold onWay; ext <;> simp
  obtain ⟨hT, hO, hsig⟩ := order_ray one_pos le_rfl hp mid_sgn near_sgn
  set x := pos sgn (-(3 / 2)) 0 with hx
  have hc : Cells x (Equiv.refl _) := cells_pos mid_sgn
  have F5 : Foll 18 (x 5).1 := foll18 hc ⟨by decide, by decide⟩
  have x5 : x 5 = (seat 5, 0) := pos_g
  have r5 : rowOf hue 0 5 = -(3 / 2) := hue0 (by decide)
  have off : OffRow hue x 0 5 := ⟨F5, by rw [x5, r5]; norm_num⟩
  have hS : Serve hue x x 0 := hO.1.elim And.left fun h => by
    exfalso
    have h1 := (h.foll 5 F5).2.1
    unfold gap at h1
    rw [x5, r5] at h1
    norm_num [abs_le] at h1
  have := (serve_dest_foll hT hS ⟨5, off⟩ F5 (ordered_dest hT hO hQ hs)).2 (-(17 / 2)) 0 ((leads18 hc).2 (.inl ⟨rfl, rfl⟩))
    ⟨F5, by rw [x5]; exact own_l.2 (by decide), by rw [r5, x5]; norm_num, by rw [x5], by rw [hsig, hx, pos_l]⟩
  rw [this, r5, x5]

/-! ## The start: `Rich`, not `Full`, `OnRows`; a wrong signal is no good view -/

theorem far18 (h : 3 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 14) : Far (Equiv.refl _) hue j := by
  have key : ∀ j : Fin 18, 3 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 14 → (j ≠ 0 ∧ j ≠ 17) ∧
      (∃ g : Fin 18, (g ≠ 0 ∧ g ≠ 17) ∧ hue g = hue j ∧ (g : ℕ) < j) ∧ ∃ g : Fin 18, (g ≠ 0 ∧ g ≠ 17) ∧ hue g = hue j ∧ (j : ℕ) < g := by decide
  obtain ⟨h0, ⟨g, g1, g2, g3⟩, g', k1, k2, k3⟩ := key j h
  refine ⟨fol18.2 h0, fun b hb => ?_⟩
  rcases (base18 b).1 hb with rfl | rfl
  · refine ⟨g', fol18.2 k1, k2, ?_⟩
    have a1 : ((j : ℕ) : ℝ) < ((g' : ℕ) : ℝ) := by exact_mod_cast k3
    have a2 : ((g' : ℕ) : ℝ) ≤ 17 := by exact_mod_cast (show (g' : ℕ) ≤ 17 by omega)
    rw [col_refl, col_refl]; unfold seat
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · refine ⟨g, fol18.2 g1, g2, ?_⟩
    rw [col_refl, col_refl, dist_l, dist_l]; exact_mod_cast g3

theorem ex18 {b : ℝ} (h : 3 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 14) (ho : Own b (seat j)) : Ex (Equiv.refl _) hue b j :=
  ⟨far18 h, by rw [col_refl]; exact ho⟩

/-- **Three far followers of each colour in each half.** -/
theorem rich18 : Rich (Equiv.refl _) hue := fun b hb => by
  have three : ∀ (S : Finset (Fin 18)) (k : Fin 2), S.card = 3 → (∀ f ∈ S, Ex (Equiv.refl _) hue b f ∧ hue f = k) →
      3 ≤ (Finset.univ.filter fun f => Ex (Equiv.refl _) hue b f ∧ hue f = k).card := fun S k h1 h2 => by
    rw [← h1]; exact Finset.card_le_card fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 f hf⟩
  refine ⟨0, 1, by decide, ?_⟩
  rcases (base18 b).1 hb with rfl | rfl
  · have k1 : ∀ f ∈ ({9, 11, 13} : Finset (Fin 18)), ((3 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 14) ∧ 9 ≤ (f : ℕ)) ∧ hue f = 0 := by decide
    have k2 : ∀ f ∈ ({10, 12, 14} : Finset (Fin 18)), ((3 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 14) ∧ 9 ≤ (f : ℕ)) ∧ hue f = 1 := by decide
    exact ⟨three _ 0 (by decide) fun f hf => ⟨ex18 (k1 f hf).1.1 (own_r.2 (k1 f hf).1.2), (k1 f hf).2⟩,
      three _ 1 (by decide) fun f hf => ⟨ex18 (k2 f hf).1.1 (own_r.2 (k2 f hf).1.2), (k2 f hf).2⟩⟩
  · have k1 : ∀ f ∈ ({3, 5, 7} : Finset (Fin 18)), ((3 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 14) ∧ (f : ℕ) ≤ 8) ∧ hue f = 0 := by decide
    have k2 : ∀ f ∈ ({4, 6, 8} : Finset (Fin 18)), ((3 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 14) ∧ (f : ℕ) ≤ 8) ∧ hue f = 1 := by decide
    exact ⟨three _ 0 (by decide) fun f hf => ⟨ex18 (k1 f hf).1.1 (own_l.2 (k1 f hf).1.2), (k1 f hf).2⟩,
      three _ 1 (by decide) fun f hf => ⟨ex18 (k2 f hf).1.1 (own_l.2 (k2 f hf).1.2), (k2 f hf).2⟩⟩

theorem not_full18 : ¬ SevenRowCalm.Full (Equiv.refl (Fin 18)) hue := fun h => by
  have := SevenNotFull.full_thirty five18 odd18 h
  omega

/-- The only far followers of the first colour in the half of leader `0` are `3, 5, 7`. -/
theorem only (h : Ex (Equiv.refl _) hue (-(17 / 2)) j) (h0 : hue j = 0) : j = 3 ∨ j = 5 ∨ j = 7 := by
  have k1 := fol18.1 h.1.1
  have k2 := own_l.1 (by rw [← col_refl]; exact h.2)
  have k3 : j ≠ 1 := by
    rintro rfl
    obtain ⟨g, g1, -, g3⟩ := h.1.2 _ baseL
    rw [col_refl, col_refl, dist_l, dist_l] at g3
    have g3 : (g : ℕ) < 1 := by exact_mod_cast g3
    exact (fol18.1 g1).1 (Fin.ext (by show (g : ℕ) = 0; omega))
  have key : ∀ j : Fin 18, hue j = 0 → j ≠ 0 ∧ j ≠ 17 → (j : ℕ) ≤ 8 → j ≠ 1 → j = 3 ∨ j = 5 ∨ j = 7 := by decide
  exact key j h0 k1 k2 k3

/-- **At the end two of these three are on their way.** -/
theorem lost (p : ℝ × ℝ) : ¬ Fixed (Equiv.refl _) hue 0 (pos p (-(5 / 2)) (-(3 / 4))) := by
  have two : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  refine SevenRichRests.not_fixed_of_two (f := 3) (g := 5) (i := 7) baseL (fun j => two (hue j)) (fun j h1 h2 => only h1 h2) ?_ ?_
  · rw [pos_f, hue0 (by decide)]; constructor <;> norm_num
  · rw [pos_g, hue0 (by decide)]; constructor <;> norm_num

/-- The places of the start, for any place of leader `0`: all followers on `0` or on their rows. -/
theorem start_good (h0 : j ≠ 0) : (pos p (-(3 / 2)) 0 j).2 = 0 ∨ (pos p (-(3 / 2)) 0 j).2 = rowOf hue 0 j := by
  by_cases h3 : j = 3
  · subst h3; right; rw [pos_f, hue0 (by decide)]
  by_cases h5 : j = 5
  · subst h5; left; rw [pos_g]
  exact good_o h0 h3 h5

theorem start_fixed (p : ℝ × ℝ) : Fixed (Equiv.refl _) hue 0 (pos p (-(3 / 2)) 0) :=
  SevenRichRests.fixed_of_one (C := fun _ => False) five18 odd18 rich18 (fun _ _ _ _ _ _ h => h.elim) fun _ hf _ => start_good (fol18.1 hf.1).1

theorem start_rows (p : ℝ × ℝ) : OnRows (Equiv.refl _) hue 0 (pos p (-(3 / 2)) 0) := by
  refine ⟨fun b _ => ⟨0, fun f hf _ _ => (start_good (fol18.1 hf).1).imp_right at_row⟩, fun f hf => ?_⟩
  rw [card2 pal]
  rcases start_good (p := p) (fol18.1 hf).1 with h | h
  · rw [h]; norm_num
  · rw [h]; rcases row_or f with h | h <;> rw [h] <;> norm_num

theorem wrong_bad : Wrong (Equiv.refl _) hue (-(17 / 2)) 0 3 bad := by
  refine ⟨fol18.2 ⟨by decide, by decide⟩, by rw [col_refl]; exact own_l.2 (by decide), 2, by norm_num, by rw [card2 pal], ?_, ?_⟩
  · rw [pal, rk_univ, show hue 3 = 0 by decide]; norm_num
  · rw [card2 pal, col_refl, sig_bad]

/-- **At the wrong signal the leader has no good view.** -/
theorem not_sound {Q : GridView 2} (hQ : Sight (lower (pos bad (-(3 / 2)) 0 0).2 (pos bad (-(3 / 2)) 0)) hue 0 Q) (k : Fin 2) :
    ¬ Sound 18 (palette hue) (insert (((pos bad (-(3 / 2)) 0 0).1, 0), k) Q) := fun hS => by
  have hc : Cells (pos bad (-(3 / 2)) 0) (Equiv.refl _) := cells_pos mid_bad
  have loud := wrong_bad.loud five18 odd18 baseL
  rcases fixed_spot five18 hc (start_fixed bad) ((leads18 hc).2 (.inl ⟨rfl, rfl⟩)) (shows_lead hQ k) hS with h | ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h⟩
  · rw [pos_l] at h
    obtain ⟨-, h1, -⟩ := sq3
    unfold bad at h; simp only at h; linarith
  · rw [pos_l] at h
    rw [h] at loud
    exact loud (quiet_ray five18 odd18 baseL f1 f2 t0 t1).1

/-- **So it goes straight out.** -/
theorem look_out {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (pos bad (-(3 / 2)) 0 0).2 (pos bad (-(3 / 2)) 0)) hue 0 Q)
    (hs : GridStep 1 18 (palette hue) Q (pos bad (-(3 / 2)) 0 0).1 s) : (s.1, s.2 + (pos bad (-(3 / 2)) 0 0).2) = out := by
  have hG := not_sound hQ
  set x := pos bad (-(3 / 2)) 0 with hx
  have hc : Cells x (Equiv.refl _) := cells_pos mid_bad
  have hl : Leads x (-(17 / 2)) 0 := (leads18 hc).2 (.inl ⟨rfl, rfl⟩)
  have hl' : Leads x (17 / 2) 17 := (leads18 hc).2 (.inr ⟨rfl, rfl⟩)
  have hv := view_pts hQ
  have x1 : (x 1).2 = -(3 / 2) := by rw [hx, pos_o (by decide) (by decide) (by decide), alt_row (by decide), hue0 (by decide)]
  have x2 : (x 2).2 = -(5 / 2) := by rw [hx, pos_o (by decide) (by decide) (by decide), alt_row (by decide), hue1 (by decide)]
  have I : ∀ f : Fin 18, f ≠ 0 ∧ f ≠ 17 → Inner 18 (x f).1 := fun f h => (inner18 hc).2 h
  have e0 : x 0 = bad := pos_l
  have o0 : offs (-(17 / 2)) (x 0).1 < 0 := by
    obtain ⟨-, h1, -⟩ := sq3
    rw [e0]; unfold offs bad
    rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; simp only; linarith
  suffices H : s = (-9, 0) by rw [H, e0]; unfold out bad; simp
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have h := (homeAt_iff hv).1 h
    have a1 := h.1 1 (I 1 ⟨by decide, by decide⟩)
    have a2 := h.1 2 (I 2 ⟨by decide, by decide⟩)
    rw [x1] at a1; rw [x2] at a2; linarith
  · have := (((waitAt_iff hv).1 hW).1 _ 0 hl).1
    linarith
  · exact absurd hl.2 (h' _ hl.1)
  have e1 := wide_unique five18 hb₁ hl.1 hw₁ hl.2
  subst e1
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (hG k)
  have hwf : w ≤ (x 2).2 - (x 0).2 := hw _ (inner_tidy (hQ.mem (j := 2) (by decide)) (I 2 ⟨by decide, by decide⟩)) (I 2 ⟨by decide, by decide⟩).foll
  have e2 : (x 0).2 = -(1 / 6) := by rw [e0]; rfl
  rw [x2, e2] at hwf
  have hκ : (0 : ℝ) ≤ (palette hue).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num
  · exact absurd ⟨by linarith, by linarith⟩ h

/-! ## The start stays open -/

/-- The followers `6`, `9`, `10` and the leader `17` keep the start open; follower `3` or the wrong signal excludes a service. -/
theorem not_order {Ξ : ℝ} (hm : Mid p) (h : a' = -(5 / 2) ∨ (p = bad ∧ a = -(3 / 2) ∧ c = 0))
    (hO : InOrder hue (pos p a c) (pos p' a' c') Ξ) : False := by
  have hc : Cells (pos p a c) (Equiv.refl _) := cells_pos hm
  have F : ∀ f : Fin 18, f ≠ 0 ∧ f ≠ 17 → Foll 18 (pos p a c f).1 := fun f h => foll18 hc h
  have same : ∀ f : Fin 18, f ≠ 0 → f ≠ 3 → f ≠ 5 → (pos p a c f).2 = alt f := fun f h0 h3 h5 => by rw [pos_o h0 h3 h5]
  have r : ∀ f : Fin 18, rowOf hue Ξ f = Ξ + rowOf hue 0 f := fun f => by unfold rowOf row; ring
  have a9 : (pos p a c 9).2 = -(3 / 2) := by rw [same 9 (by decide) (by decide) (by decide), alt_row (by decide), hue0 (by decide)]
  have a10 : (pos p a c 10).2 = -(5 / 2) := by rw [same 10 (by decide) (by decide) (by decide), alt_row (by decide), hue1 (by decide)]
  have a6 : (pos p a c 6).2 = 0 := by rw [same 6 (by decide) (by decide) (by decide), alt_zero (by decide)]
  rcases hO.1 with ⟨hS, -⟩ | hF
  · -- the leader `17` gives no signal
    have quiet : ∀ f : Fin 18, f ≠ 0 ∧ f ≠ 17 → 9 ≤ (f : ℕ) → (pos p a c f).2 = Ξ ∨ (pos p a c f).2 = rowOf hue Ξ f := fun f hf h9 => by
      rcases (hS.foll f (F f hf)).2 with ⟨-, h⟩ | ⟨-, -, -, b, l, hl, ho, hs, -⟩
      · exact h
      · exfalso
        have o : Own (17 / 2) (pos p a c f).1 := by rw [pos_fst hf.1]; exact own_r.2 h9
        rcases (leads18 hc).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [pos_fst hf.1] at ho
          have := own_l.1 ho
          omega
        · have hon : OnCol 18 (pos p a c f).1 := by rw [pos_fst hf.1, ← col_refl]; exact on_col f
          have h1 := (sig_point (Ξ := Ξ) five18 odd18 baseR hon o (F f hf) (rk_pos (mem_palette hue f)) (rk_le _ _)).1
          have h2 : pos p a c 17 = sig 18 (palette hue).card (17 / 2) Ξ (pos p a c f).1 (rk (palette hue) (hue f)) := hs
          rw [← h2, pos17] at h1
          rw [offs_base (by norm_num)] at h1
          exact lt_irrefl _ h1
    have h9 := quiet 9 ⟨by decide, by decide⟩ (by decide)
    have h10 := quiet 10 ⟨by decide, by decide⟩ (by decide)
    rw [a9, r, hue0 (by decide)] at h9
    rw [a10, r, hue1 (by decide)] at h10
    obtain rfl : Ξ = 0 := by rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10 <;> linarith
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · have r3 : rowOf hue 0 3 = -(3 / 2) := hue0 (by decide)
      have y3 : (pos p' a' c' 3).2 = -(5 / 2) := by rw [pos_f, h]
      rcases (hS.foll 3 (F 3 ⟨by decide, by decide⟩)).2 with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rw [← h1, y3, r3] at h2; rcases h2 with h2 | h2 <;> norm_num at h2
      · rw [y3, r3] at h1; norm_num at h1
    · obtain ⟨f, f1, f2, s, -, s0, s1, -, -, e, -⟩ := hS.lead _ 0 ((leads18 hc).2 (.inl ⟨rfl, rfl⟩))
      have hf : Fol (Equiv.refl _) f := by
        by_contra hf
        have hf : f = 0 ∨ f = 17 := by by_contra h; exact hf (fol18.2 (not_or.1 h))
        rcases hf with rfl | rfl
        · rw [pos_l] at f1; exact f1 _ baseL near_bad
        · exact f1 _ baseR near17
      have ec := at_col five18 hc hf
      rw [ec] at f2
      have hq := (quiet_ray (col := hue) (Ξ := 0) five18 odd18 baseL hf f2 s0 s1).1
      have e : bad = partWay (-(17 / 2), 0) (SevenRowGroups.sg (Equiv.refl _) hue (-(17 / 2)) 0 f) s := by
        unfold SevenRowGroups.sg; rw [← ec, ← pos_l (p := bad) (a := -(3 / 2)) (c := 0)]; exact e
      rw [← e] at hq
      exact wrong_bad.loud five18 odd18 baseL hq
  · have h1 := (hF.foll 6 (F 6 ⟨by decide, by decide⟩)).2.1
    have h2 := (hF.foll 10 (F 10 ⟨by decide, by decide⟩)).2.1
    unfold gap at h1 h2
    rw [a6, r, hue1 (by decide), abs_le] at h1
    rw [a10, r, hue1 (by decide), abs_le] at h2
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Event runs: gluing (as in `Async/SevenIdleLoss.lean`, there for seven robots) -/

section generic

variable {sys : System (Fin 18)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
def join (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 18 sys.Pos) (a : ℕ → sys.Adv) : ERun sys alg paths where
  c₀ := r.c₀
  ev k := if k < N then r.ev k else e (k - N)
  adv k := if k < N then r.adv k else a (k - N)

theorem join_state (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 18 sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (join r N e a).state k = r.state k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : k < N := h
    have h1 : (join r N e a).ev k = r.ev k := ite_eq_left hk
    have h2 : (join r N e a).adv k = r.adv k := ite_eq_left hk
    show ((join r N e a).state k).run _ _ ((join r N e a).adv k) ((join r N e a).ev k) =
      (r.state k).run _ _ (r.adv k) (r.ev k)
    rw [join_state r N e a k hk.le, h1, h2]

theorem join_ev (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 18 sys.Pos) (a : ℕ → sys.Adv) (u : ℕ) : (join r N e a).ev (N + u) = e u := by
  have h : (join r N e a).ev (N + u) = e (N + u - N) := ite_eq_right (by omega)
  rw [h, Nat.add_sub_cancel_left]

theorem join_adv (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 18 sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) : X ((join r N e a).adv k) := by
  by_cases hk : k < N
  · have : (join r N e a).adv k = r.adv k := ite_eq_left hk
    rw [this]; exact h k
  · have : (join r N e a).adv k = a (k - N) := ite_eq_right hk
    rw [this]; exact h' _

theorem join_succ (r : ERun sys alg paths) (N : ℕ) (e : Ev 18 sys.Pos) (a : sys.Adv) :
    (join r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e := by
  have h1 : (join r N (fun _ => e) (fun _ => a)).ev N = e := ite_eq_right (lt_irrefl N)
  have h2 : (join r N (fun _ => e) (fun _ => a)).adv N = a := ite_eq_right (lt_irrefl N)
  show ((join r N _ _).state N).run _ _ ((join r N _ _).adv N) ((join r N _ _).ev N) = _
  rw [join_state r N _ _ N le_rfl, h1, h2]

theorem ev_look (s : EState sys S) (a : sys.Adv) (i : Fin 18) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) = { s with phase := Function.update s.phase i (.looked a s.seen) } := by
  simp only [EState.run, h]

theorem ev_compute (s : EState sys S) (a a' : sys.Adv) (cf : Fin 18 → sys.Pos × sys.Light) (i : Fin 18) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } := by
  simp only [EState.run, h]

/-- The end of a *Compute* of a robot that has not looked changes nothing. -/
theorem ev_nothing (s : EState sys S) (a : sys.Adv) (i : Fin 18) (h : ∀ b cf, s.phase i ≠ .looked b cf) : s.run alg paths a (.compute i) = s := by
  cases hp : s.phase i with
  | idle => simp [EState.run, hp]
  | looked b cf => exact absurd hp (h b cf)
  | moving z => simp [EState.run, hp]

theorem ev_progress (s : EState sys S) (a : sys.Adv) (i : Fin 18) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) = { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } := by
  simp only [EState.run, h, hq, ite_true]

theorem ev_arrive (s : EState sys S) (a : sys.Adv) (i : Fin 18) (y : sys.Pos) (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } := by
  simp only [EState.run, h]

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
def rest {Q : Type*} (k : ℕ) : Ev 18 Q :=
  if k % 4 = 0 then .arrive ⟨k / 4 % 18, Nat.mod_lt _ (by norm_num)⟩
  else if k % 4 = 1 then .look ⟨k / 4 % 18, Nat.mod_lt _ (by norm_num)⟩
  else if k % 4 = 2 then .compute ⟨k / 4 % 18, Nat.mod_lt _ (by norm_num)⟩
  else .arrive ⟨k / 4 % 18, Nat.mod_lt _ (by norm_num)⟩

theorem join_fair (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) : (join r N rest a).Fair := by
  intro i T
  have hev := join_ev r N rest a
  generalize join r N rest a = g at hev
  have hi : i.val < 18 := i.isLt
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (18 * T + i.val) := ⟨_, rfl⟩
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % 18, Nat.mod_lt _ (by norm_num)⟩ : Fin 18) = i := fun u hu =>
    Fin.ext (by show (K + u) / 4 % 18 = i.val; omega)
  have e0 : g.ev (N + K) = .arrive i := by
    rw [hev, ← hrob 0 (by norm_num)]
    exact ite_eq_left (by omega)
  have e1 : g.ev (N + K + 1) = .look i := by
    rw [Nat.add_assoc, hev, ← hrob 1 (by norm_num)]
    exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
  have e2 : g.ev (N + K + 2) = .compute i := by
    rw [Nat.add_assoc, hev, ← hrob 2 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left (by omega)))
  have e3 : g.ev (N + K + 3) = .arrive i := by
    rw [Nat.add_assoc, hev, ← hrob 3 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  have s1 : ∀ y, (g.state (N + K + 1)).phase i ≠ .moving y := by
    intro y
    show ((g.state (N + K)).run alg paths (g.adv (N + K)) (g.ev (N + K))).phase i ≠ _
    rw [e0]
    cases hp : (g.state (N + K)).phase i with
    | idle => simp [EState.run, hp]
    | looked a cf => simp [EState.run, hp]
    | moving z => simp [EState.run, hp]
  have s2 : ∃ a cf, (g.state (N + K + 2)).phase i = .looked a cf := by
    show ∃ a cf, ((g.state (N + K + 1)).run alg paths (g.adv (N + K + 1)) (g.ev (N + K + 1))).phase i = _
    rw [e1]
    cases hp : (g.state (N + K + 1)).phase i with
    | idle => exact ⟨g.adv (N + K + 1), (g.state (N + K + 1)).seen, by simp [EState.run, hp]⟩
    | looked a cf => exact ⟨a, cf, by simp [EState.run, hp]⟩
    | moving z => exact absurd hp (s1 z)
  have s3 : ∃ y, (g.state (N + K + 3)).phase i = .moving y := by
    obtain ⟨a, cf, hp⟩ := s2
    show ∃ y, ((g.state (N + K + 2)).run alg paths (g.adv (N + K + 2)) (g.ev (N + K + 2))).phase i = _
    rw [e2, ev_compute _ a _ cf i hp]
    exact ⟨_, Function.update_self ..⟩
  exact ⟨N + K + 3, by omega, e3, s3⟩

end generic

/-! ## The plane: grid places as points -/

/-- Folded grid places as points of the plane, with spacing `1` about the line `x = 0`. -/
def plane (x : Fin 18 → ℝ × ℝ) (i : Fin 18) : P := pt (unfold 18 (x i).1) (x i).2

theorem fold_plane {x : Fin 18 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) (i : Fin 18) : fold 18 ((plane x i 0 - 0) / 1) = (x i).1 := by
  rw [sub_zero, div_one]; unfold plane; rw [pt_zero]; exact fold_unfold five18 i.isLt (hc i)

theorem shape_plane {x : Fin 18 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : shape 18 1 0 (plane x) = x := funext fun j => by
  show (fold 18 ((plane x j 0 - 0) / 1), (plane x j 1 - 0) / 1) = _
  rw [fold_plane hc, sub_zero, div_one]; unfold plane; rw [pt_one]

theorem framed_plane {x : Fin 18 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : Framed 1 0 (plane x) (plane x) :=
  ⟨one_pos, Equiv.refl _, fun i => by rw [fold_plane hc]; exact ⟨hc i, hc i⟩⟩

theorem plane_inj {x : Fin 18 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : Function.Injective (plane x) := fun _ _ h =>
  (framed_plane hc).inj five18 (congrArg (fun q : P => q 0) h)

/-- Inside a cell the unfolding is a translation. -/
theorem unfold_sub (j : Fin 18) {u v : ℝ} (hu : FCol 18 j u) (hv : FCol 18 j v) : unfold 18 v - unfold 18 u = v - u := by
  have e : ((j : ℕ) : ℝ) - half 18 = seat j := by rw [half18]; rfl
  unfold FCol Sel at hu hv
  rw [e] at hu hv
  rcases hu with ⟨hb, hu⟩ | ⟨hb, hu⟩ <;> rcases hv with ⟨hb', hv⟩ | ⟨hb', hv⟩
  · rcases seat_base.1 hb with rfl | rfl
    · rw [seat_l, wide_neg_half (by norm_num)] at hu hv
      have key : ∀ {w : ℝ}, w + 17 / 2 < 1 / 3 ∧ -(1 / 2) ≤ w + 17 / 2 → unfold 18 w = w + 8 := fun {w} h => by
        unfold Three.unfold
        rw [ite_eq_right odd18, abs_of_neg (by linarith [h.1]), ite_eq_right (by push_cast; linarith [h.1]), Real.sign_of_neg (by linarith [h.1])]
        push_cast; ring
      rw [key hu, key hv]; ring
    · rw [seat_r, wide_half (by norm_num)] at hu hv
      have key : ∀ {w : ℝ}, -(1 / 3) < w - 17 / 2 ∧ w - 17 / 2 ≤ 1 / 2 → unfold 18 w = w - 8 := fun {w} h => by
        unfold Three.unfold
        rw [ite_eq_right odd18, abs_of_pos (by linarith [h.1]), ite_eq_right (by push_cast; linarith [h.1]), Real.sign_of_pos (by linarith [h.1])]
        push_cast; ring
      rw [key hu, key hv]; ring
  · exact absurd hb hb'
  · exact absurd hb' hb
  · rw [hu, hv]; ring

theorem dist_mul (a b c d : ℝ) : dist (pt a b) (pt c d) * dist (pt a b) (pt c d) = (c - a) ^ 2 + (d - b) ^ 2 := by
  have h := EuclideanSpace.dist_eq (pt a b) (pt c d)
  rw [Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h
  rw [h, Real.mul_self_sqrt (by positivity)]; ring

/-- A stop on the way, in grid units, is a stop of the model. -/
theorem stop_toward {δ : ℝ} {a z d : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay a d β)
    (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist a z) : stopPoint (pt a.1 a.2) (pt d.1 d.2) β δ = pt z.1 z.2 := by
  have ez : pt z.1 z.2 = pt a.1 a.2 + β • (pt d.1 d.2 - pt a.1 a.2) := by
    refine (eq_pt ?_ ?_).symm
    · show (pt a.1 a.2) 0 + β * ((pt d.1 d.2) 0 - (pt a.1 a.2) 0) = _
      rw [pt_zero, pt_zero, hz]; rfl
    · show (pt a.1 a.2) 1 + β * ((pt d.1 d.2) 1 - (pt a.1 a.2) 1) = _
      rw [pt_one, pt_one, hz]; rfl
  by_cases hβ : β = 1
  · refine stop_eq (.inl ⟨?_, hβ⟩)
    rw [ez, hβ, one_smul, add_sub_cancel]
  · refine stop_eq (.inr ⟨b0, lt_of_le_of_ne b1 hβ, ?_, ez⟩)
    have h := h.resolve_left hβ
    have hd := dist_mul a.1 a.2 d.1 d.2
    have e : Six.Service.sqDist a z = β ^ 2 * ((d.1 - a.1) ^ 2 + (d.2 - a.2) ^ 2) := by
      rw [hz]; unfold Six.Service.sqDist partWay; ring
    rw [e, ← hd] at h
    by_contra hn
    have := mul_self_lt_mul_self (mul_nonneg b0 dist_nonneg) (not_le.1 hn)
    nlinarith

/-! ## The worlds and their runs -/

/-- The world of these 18 robots that starts at the grid places `x`. -/
abbrev World (x : Fin 18 → ℝ × ℝ) (hc : Cells x (Equiv.refl _)) : SepWorld :=
  ⟨⟨18, 2, hue, plane x⟩, ⟨by show 0 < 18; norm_num, plane_inj hc, twice⟩⟩

/-- The start is a frame. -/
theorem frame18 {x : Fin 18 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : IsFrame 18 1 0 (Finset.univ.image (plane x)) :=
  (framed_plane hc).isFrame

section runs

variable {δ : ℝ} {x₀ : Fin 18 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)}

/-- The event runs of the program from this start. -/
abbrev Run (δ : ℝ) (x₀ : Fin 18 → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) := SepERun (axesAt δ) program (World x₀ h₀).1 (World x₀ h₀).junk

/-- In every admitted run the cell of robot `j` is number `j`. -/
theorem even18 (hδ : 0 < δ) {r : Run δ x₀ h₀} (hr : EAdmitted (axesAt δ) (World x₀ h₀).1 r) :
    Even r 1 0 (Equiv.refl _) ∧ placesAt r 1 0 0 = x₀ := by
  have e0 : placesAt r 1 0 0 = x₀ := by
    show shape 18 1 0 (r.posAt 0) = x₀
    rw [start_at hr]; exact shape_plane h₀
  obtain ⟨e, D⟩ := even_of (w := World x₀ h₀) hδ hr five18 two_hues odd18 (frame18 h₀)
  have : e = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
    have h1 : FCol 18 (e j) (placesAt r 1 0 0 j).1 := D.cells 0 j
    rw [e0] at h1
    exact h1.index five18 (h₀ j))
  rw [this] at D
  exact ⟨D, e0⟩

/-- The states. -/
abbrev St (δ : ℝ) := EState (colouredSystem (axesAt δ) 18 2) (Fin 2)

/-- Compass frames; a *Look* leads to a stop at the fraction `τ`. -/
def halt (τ : ℝ) : PlaneAdv 18 := ⟨fun _ => compassFrame, fun _ => τ⟩

theorem halt_ok (δ τ : ℝ) : FramesOk (framesValue (axesAt δ).frames) (halt τ) := fun _ => (framesValue (axesAt δ).frames).frames.one_mem

/-- One event with these choices. -/
def go (s : St δ) (τ : ℝ) (e : Ev 18 P) : St δ :=
  s.run (progAlg (axesAt δ) program 18 2 (World x₀ h₀).junk) (colouredPaths (axesAt δ) 18 2) (halt τ) e

/-- The places and the targets in a state, folded. -/
def vis (s : St δ) : (Fin 18 → ℝ × ℝ) × (Fin 18 → ℝ × ℝ) :=
  (shape 18 1 0 fun i => (s.conf i).1.1, shape 18 1 0 (Two.aimBy program s))

/-- **Between two cycles**: the places are `x`; every robot is idle with its place for its target, or it is on its way to its target `y`. -/
structure Norm (s : St δ) (x y : Fin 18 → ℝ × ℝ) : Prop where
  conf : ∀ j, s.conf j = ((plane x j, hue j), hue j)
  phase : ∀ j, (s.phase j = .idle ∧ y j = x j) ∨ s.phase j = .moving (plane y j)
  cx : Cells x (Equiv.refl _)
  cy : Cells y (Equiv.refl _)

variable {x y : Fin 18 → ℝ × ℝ} {i : Fin 18}

theorem Norm.vis {s : St δ} (h : Norm s x y) : vis s = (x, y) := by
  refine Prod.ext ?_ ?_
  · show shape 18 1 0 (fun i => (s.conf i).1.1) = x
    rw [show (fun i => (s.conf i).1.1) = plane x from funext fun j => by rw [h.conf j]]
    exact shape_plane h.cx
  · show shape 18 1 0 (Two.aimBy program s) = y
    rw [show Two.aimBy program s = plane y from funext fun j => ?_]
    · exact shape_plane h.cy
    · rcases h.phase j with ⟨h1, h2⟩ | h1
      · unfold Two.aimBy; rw [h1]
        show (s.conf j).1.1 = _
        rw [h.conf j]; unfold plane; rw [h2]
      · unfold Two.aimBy; rw [h1]

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run δ x₀ h₀) : Prop where
  start : r.c₀ = startConf (axesAt δ) (World x₀ h₀).1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and places and targets have the property `O` all the time. -/
structure Ext (O : (Fin 18 → ℝ × ℝ) × (Fin 18 → ℝ × ℝ) → Prop) (r r' : Run δ x₀ h₀) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  ok : ∀ k, N ≤ k → k ≤ N' → O (vis (r'.state k))

variable {O : (Fin 18 → ℝ × ℝ) × (Fin 18 → ℝ × ℝ) → Prop} {r r' r'' : Run δ x₀ h₀} {N N' N'' : ℕ}

theorem Ext.refl (r : Run δ x₀ h₀) {N : ℕ} (h : O (vis (r.state N))) : Ext O r r N N :=
  ⟨le_rfl, fun _ _ => rfl, fun k h1 h2 => by rw [le_antisymm h2 h1]; exact h⟩

theorem Ext.trans (h : Ext O r r' N N') (h' : Ext O r' r'' N' N'') : Ext O r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k ≤ N'
  · rw [h'.old k hk]; exact h.ok k h1 hk
  · exact h'.ok k (not_le.1 hk).le h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev 18 P) (h0 : O (vis (r.state N))) (h : O (vis (go (x₀ := x₀) (h₀ := h₀) (r.state N) τ e))) :
    ∃ r' : Run δ x₀ h₀, Good r' ∧ Ext O r r' N (N + 1) ∧ r'.state (N + 1) = go (x₀ := x₀) (h₀ := h₀) (r.state N) τ e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k h1 h2 => ?_⟩, hs⟩
  rcases Nat.lt_or_ge N k with h3 | h3
  · obtain rfl : k = N + 1 := by omega
    rw [hs]; exact h
  · rw [ho k h3, le_antisymm h3 h1]; exact h0

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (hG : Good r) (hN : Norm (r.state N) x y) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h0 : O (x, y))
    {x' : Fin 18 → ℝ × ℝ} (hx' : Function.update x i (partWay (x i) (y i) β) = x') (hc : Cells x' (Equiv.refl _)) (h1 : O (x', y)) :
    ∃ (r' : Run δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm (r'.state N') x' y := by
  have hO : O (SevenWrongCall.vis (r.state N)) := by rw [hN.vis]; exact h0
  rcases hN.phase i with ⟨h2, h3⟩ | h2
  · refine ⟨r, N, hG, Ext.refl r hO, ?_⟩
    have e : x' = x := by
      have : partWay (x i) (y i) β = x i := by rw [h3]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [← hx', this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · have x'i : x' i = partWay (x i) (y i) β := by rw [← hx']; exact Function.update_self ..
    have x'o : ∀ j, j ≠ i → x' j = x j := fun j hj => by rw [← hx']; exact Function.update_of_ne hj _ _
    have hq : (colouredPaths (axesAt δ) 18 2).on ((r.state N).conf i).1.1 (plane y i) (plane x' i) := by
      rw [hN.conf i]
      show plane x' i ∈ segment ℝ (plane x i) (plane y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      refine eq_pt ?_ ?_
      · show (pt (unfold 18 (x i).1) (x i).2) 0 + β * ((pt (unfold 18 (y i).1) (y i).2) 0 - (pt (unfold 18 (x i).1) (x i).2) 0) = _
        rw [pt_zero, pt_zero, unfold_sub i (hN.cx i) (hN.cy i)]
        have h4 := unfold_sub i (hN.cx i) (hc i)
        rw [x'i] at h4 ⊢
        unfold partWay at h4 ⊢; simp only at h4 ⊢; linarith
      · show (pt (unfold 18 (x i).1) (x i).2) 1 + β * ((pt (unfold 18 (y i).1) (y i).2) 1 - (pt (unfold 18 (x i).1) (x i).2) 1) = _
        rw [pt_one, pt_one, x'i]; rfl
    have e1 : go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.progress i (plane x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((plane x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (plane y i) (plane x' i) h2 hq
    have n1 : Norm (go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.progress i (plane x' i))) x' y := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_, hc, hN.cy⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.conf j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.conf j)).trans ?_
          unfold plane; rw [x'o j hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h2
        · exact (hN.phase j).imp (fun h => ⟨h.1, by rw [x'o j hj]; exact h.2⟩) id
    obtain ⟨r', g, E, e⟩ := one (O := O) hG N 1 (.progress i (plane x' i)) hO (by rw [n1.vis]; exact h1)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (hG : Good r) (hN : Norm (r.state N) x y) (hy : y i = x i) (h0 : O (x, y)) :
    ∃ (r' : Run δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm (r'.state N') x y ∧ (r'.state N').phase i = .idle := by
  have hO : O (SevenWrongCall.vis (r.state N)) := by rw [hN.vis]; exact h0
  rcases hN.phase i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r hO, hN, h1⟩
  · have e1 : go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((plane y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (plane y i) h1
    have p1 : (go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm (go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.arrive i)) x y := by
      refine ⟨fun j => ?_, fun j => ?_, hN.cx, hN.cy⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.conf j]; unfold plane; rw [hy]; rfl
        · exact (Function.update_of_ne hj _ _).trans (hN.conf j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go (x₀ := x₀) (h₀ := h₀) (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by
            rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.phase j
    obtain ⟨r', g, E, e⟩ := one (O := O) hG N 1 (.arrive i) hO (by rw [n1.vis]; exact h0)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

/-- **The destination of the program** is the one of the grid rules. -/
theorem dest_grid (hc : Cells x (Equiv.refl _)) {d : ℝ × ℝ}
    (hd : ∀ Q s, Sight (lower (x i).2 x) hue i Q → GridStep 1 18 (palette hue) Q (x i).1 s → (s.1, s.2 + (x i).2) = d) :
    worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt (unfold 18 d.1) d.2 := by
  have he : ∀ i, FCol (World x hc).1.n ((Equiv.refl (Fin 18)) i) (fold (World x hc).1.n ((plane x i 0 - 0) / 1)) := fun i => by
    show FCol 18 i (fold 18 ((plane x i 0 - 0) / 1))
    rw [fold_plane hc]; exact hc i
  have hinj := plane_inj hc
  have hv := Two.viewOf (c := hue) hinj twice i
  have sp := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (World x hc).2 (p := plane x) hinj i)
  obtain ⟨Q, s, hQ, hs, hsp, hC⟩ := step_units (w := World x hc) five18 two_hues (framed_plane hc) he hv (.inl rfl) sp
  have hQ : Sight (lower (shape 18 1 0 (plane x) i).2 (shape 18 1 0 (plane x))) hue i Q := hQ
  have hs : GridStep 1 18 (palette hue) Q (shape 18 1 0 (plane x) i).1 s := hs
  rw [shape_plane hc] at hQ hs
  have h := hd Q s hQ hs
  have key : ∀ W : P, spot 18 1 0 (plane x i 1) W = s → FCol 18 i (fold 18 ((W 0 - 0) / 1)) → W = pt (unfold 18 d.1) d.2 := fun W h1 h2 => by
    have h3 := unfold_fold five18 i.isLt h2
    have h4 : fold 18 ((W 0 - 0) / 1) = s.1 := congrArg Prod.fst h1
    have h5 : (W 1 - plane x i 1) / 1 = s.2 := congrArg Prod.snd h1
    rw [h4, sub_zero, div_one] at h3
    rw [div_one, show plane x i 1 = (x i).2 from pt_one _ _] at h5
    rw [← h]
    exact eq_pt h3.symm (sub_eq_iff_eq_add.1 h5)
  exact key _ hsp hC

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events. -/
theorem look_ext (hG : Good r) (hN : Norm (r.state N) x y) (hy : y i = x i) {z d : ℝ × ℝ}
    (hd : ∀ Q s, Sight (lower (x i).2 x) hue i Q → GridStep 1 18 (palette hue) Q (x i).1 s → (s.1, s.2 + (x i).2) = d)
    (hcd : FCol 18 i d.1) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z)
    {y' : Fin 18 → ℝ × ℝ} (hy' : Function.update y i z = y') (hc' : Cells y' (Equiv.refl _)) (h0 : O (x, y)) (h1 : O (x, y')) :
    ∃ (r' : Run δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm (r'.state N') x y' := by
  have y'i : y' i = z := by rw [← hy']; exact Function.update_self ..
  have y'o : ∀ j, j ≠ i → y' j = y j := fun j hj => by rw [← hy']; exact Function.update_of_ne hj _ _
  have hD := dest_grid hN.cx hd
  obtain ⟨r₁, N₁, g₁, E₁, n₁, hi⟩ := idle_ext (O := O) hG hN hy h0
  set cfg : Fin 18 → P × Fin 2 := fun j => (plane x j, hue j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = plane y' i := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    have hzc : FCol 18 i z.1 := by rw [← y'i]; exact hc' i
    have u1 := unfold_sub i (hN.cx i) hcd
    have u2 := unfold_sub i (hN.cx i) hzc
    have h2 := stop_toward (δ := δ) (a := (unfold 18 (x i).1, (x i).2)) (z := (unfold 18 z.1, z.2)) (d := (unfold 18 d.1, d.2)) b0 b1 (by
      rw [hz] at u2 ⊢
      unfold partWay at u2 ⊢
      refine Prod.ext ?_ rfl
      simp only at u2 ⊢
      rw [u1]; linarith) (h.imp_right fun h => by
        unfold Six.Service.sqDist at h ⊢
        simp only
        rw [u2]; exact h)
    have e3 : plane y' i = pt (unfold 18 z.1) z.2 := by unfold plane; rw [y'i]
    rw [e3]
    refine Eq.trans ?_ h2
    show _ = stopPoint (pt (unfold 18 (x i).1) (x i).2) (pt (unfold 18 d.1) d.2) β δ
    rw [← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.conf j)
  have e1 : go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i) =
      { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : SevenWrongCall.vis (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)) = (x, y') := by
    refine Prod.ext ?_ ?_
    · show shape 18 1 0 (fun j => ((go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)).conf j).1.1) = x
      rw [c1]; exact congrArg Prod.fst n₁.vis
    · show shape 18 1 0 (Two.aimBy program (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i))) = y'
      rw [show Two.aimBy program (go (x₀ := x₀) (h₀ := h₀) (r₁.state N₁) β (.look i)) = plane y' from funext fun j => ?_]
      · exact shape_plane hc'
      · by_cases hj : j = i
        · subst hj; unfold Two.aimBy; rw [p1]; exact hstop
        · have e4 : plane y' j = plane y j := by unfold plane; rw [y'o j hj]
          rw [e4]
          unfold Two.aimBy; rw [o1 j hj, c1]
          rcases n₁.phase j with ⟨q1, q2⟩ | q1
          · rw [q1]
            show ((r₁.state N₁).conf j).1.1 = _
            rw [n₁.conf j]; unfold plane; rw [q2]
          · rw [q1]
  obtain ⟨r₂, g₂, E₂, s₂⟩ := one (O := O) g₁ N₁ β (.look i) (by rw [n₁.vis]; exact h0) (by rw [v1]; exact h1)
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : SevenWrongCall.vis (r₂.state (N₁ + 1)) = (x, y') := by rw [s₂]; exact v1
  have e2 : go (x₀ := x₀) (h₀ := h₀) (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm (go (x₀ := x₀) (h₀ := h₀) (r₂.state (N₁ + 1)) β (.compute i)) x y' := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_, hN.cx, hc'⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.conf j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.conf j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ y' j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (plane y' j)
      by_cases hj : j = i
      · subst hj; exact .inr (Function.update_self ..)
      · rw [Function.update_of_ne hj, y'o j hj, o2 j hj]
        have : plane y' j = plane y j := by unfold plane; rw [y'o j hj]
        rw [this]; exact n₁.phase j
  obtain ⟨r₃, g₃, E₃, s₃⟩ := one (O := O) g₂ (N₁ + 1) β (.compute i) (by rw [v2]; exact h1) (by rw [n2.vis]; exact h1)
  exact ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2⟩

/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run δ x₀ h₀, EAdmitted (axesAt δ) (World x₀ h₀).1 r' ∧ ∀ k ≤ N, r'.state k = r.state k :=
  ⟨join r N rest (fun _ => halt 1), ⟨hG.start, join_fair r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩, join_state r N _ _⟩

/-- The start with idle robots. -/
theorem init (δ : ℝ) (x₀ : Fin 18 → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) : ∃ r : Run δ x₀ h₀, Good r ∧ Norm (r.state 0) x₀ x₀ :=
  ⟨⟨startConf (axesAt δ) (World x₀ h₀).1, fun _ => .idle, fun _ => halt 1⟩, ⟨rfl, fun _ => halt_ok δ 1⟩,
    ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩, h₀, h₀⟩⟩

/-! ## The run -/

/-- Places and targets of the run: follower `3` has the wrong target, or it is still the start. -/
def Now (q : (Fin 18 → ℝ × ℝ) × (Fin 18 → ℝ × ℝ)) : Prop :=
  ∃ p a c p' a' c', q = (pos p a c, pos p' a' c') ∧ Mid p ∧ (a' = -(5 / 2) ∨ (p = bad ∧ a = -(3 / 2) ∧ c = 0))

/-- **In these states the start is open.** -/
theorem now_open {t : ℕ} (h : Now (placesAt r 1 0 t, aimsAt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨p, a, c, p', a', c', e, hm, hA⟩ := h
  have ex : shape 18 1 0 (r.posAt t) = pos p a c := congrArg Prod.fst e
  have ey : shape 18 1 0 (aimAt r t) = pos p' a' c' := congrArg Prod.snd e
  have hc : Cells (pos p a c) (Equiv.refl _) := cells_pos hm
  rintro (h | h | h)
  · obtain ⟨-, -, Ξ, hO⟩ := (Six.Service.clean_iff (n := 18) five18 two_hues twice).1 h
    rw [ex, ey] at hO
    exact not_order hm hA hO
  · have h : Settled (shape 18 1 0 (r.posAt t)) (shape 18 1 0 (aimAt r t)) := h
    rw [ex, ey] at h
    have := (h (17 / 2) 17 ((leads18 hc).2 (.inr ⟨rfl, rfl⟩))).1.1
    rw [pos17, offs_base (by norm_num)] at this
    norm_num at this
  · have h : Homing (shape 18 1 0 (r.posAt t)) (shape 18 1 0 (aimAt r t)) := h
    rw [ex, ey] at h
    obtain ⟨H, ⟨h1, -⟩, -⟩ := h
    have a9 := h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ 9)) ((inner18 hc).2 ⟨by decide, by decide⟩)
    have a10 := h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ 10)) ((inner18 hc).2 ⟨by decide, by decide⟩)
    rw [pos_o (by decide) (by decide) (by decide), alt_row (by decide), hue0 (by decide)] at a9
    rw [pos_o (by decide) (by decide) (by decide), alt_row (by decide), hue1 (by decide)] at a10
    simp only at a9 a10
    linarith

end runs

/-- The start: all robots idle, leader `0` at the wrong signal of follower `3`. -/
abbrev first : Fin 18 → ℝ × ℝ := pos bad (-(3 / 2)) 0

theorem part_one (p z : ℝ × ℝ) : partWay p z 1 = z := by unfold partWay; ext <;> simp

/-- **The eight steps.** -/
theorem chain {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : Run δ first (cells_pos mid_bad)) (T : ℕ), Good r ∧
    (∀ t ≤ T, Now (vis (r.state t))) ∧ Norm (r.state T) (pos sgn (-(5 / 2)) (-(3 / 4))) (pos sgn (-(5 / 2)) (-(3 / 2))) := by
  have mk : ∀ {p p' : ℝ × ℝ} {a c c' : ℝ}, Mid p → Now (pos p a c, pos p' (-(5 / 2)) c') := fun h => ⟨_, _, _, _, _, _, rfl, h, .inl rfl⟩
  have st : Now (first, first) := ⟨_, _, _, _, _, _, rfl, mid_bad, .inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨-, q1, q2⟩ := sq3
  have f0 : first 0 = bad := pos_l
  obtain ⟨r₀, g₀, n₀⟩ := init δ first (cells_pos mid_bad)
  -- the wrong call
  obtain ⟨r₁, N₁, g₁, E₁, n₁⟩ := look_ext (O := Now) (i := 3) g₀ n₀ rfl (fun Q s => look_f) (cell_seat 3) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) upd_f (cells_pos mid_bad) st (mk mid_bad)
  -- the leader breaks out and is stopped on the ray
  have hD : 0 < √3 / 6 + 1 / 2 := by linarith
  have hβ : (√3 / 6 - 1 / 6) / (√3 / 6 + 1 / 2) * (√3 / 6 + 1 / 2) = √3 / 6 - 1 / 6 := div_mul_cancel₀ _ hD.ne'
  obtain ⟨r₂, N₂, g₂, E₂, n₂⟩ := look_ext (O := Now) (i := 0) (z := mid) (β := (√3 / 6 - 1 / 6) / (√3 / 6 + 1 / 2)) g₁ n₁ (by rw [f0, pos_l])
    (fun Q s => look_out) (cell_l mid_out) (div_nonneg (by linarith) hD.le) ((div_le_one hD).2 (by linarith))
    (by
      rw [f0]; unfold mid bad out partWay
      refine Prod.ext ?_ ?_ <;> simp only
      · linear_combination hβ
      · ring)
    (.inr (by
      rw [f0]; unfold Six.Service.sqDist mid bad; simp only
      nlinarith))
    upd_l (cells_pos mid_mid) (mk mid_bad) (mk mid_bad)
  obtain ⟨r₃, N₃, g₃, E₃, n₃⟩ := move_ext (O := Now) (i := 0) g₂ n₂ zero_le_one le_rfl (mk mid_bad) (x' := pos mid (-(3 / 2)) 0)
    (by rw [part_one, pos_l, upd_l]) (cells_pos mid_mid) (mk mid_mid)
  -- on to the right signal of follower 5
  obtain ⟨r₄, N₄, g₄, E₄, n₄⟩ := look_ext (O := Now) (i := 0) g₃ n₃ (by rw [pos_l, pos_l]) (fun Q s => look_l) (cell_l mid_sgn) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) upd_l (cells_pos mid_sgn) (mk mid_mid) (mk mid_mid)
  obtain ⟨r₅, N₅, g₅, E₅, n₅⟩ := move_ext (O := Now) (i := 0) g₄ n₄ zero_le_one le_rfl (mk mid_mid) (x' := pos sgn (-(3 / 2)) 0)
    (by rw [part_one, pos_l, upd_l]) (cells_pos mid_sgn) (mk mid_sgn)
  -- the right call, and half of the way down
  obtain ⟨r₆, N₆, g₆, E₆, n₆⟩ := look_ext (O := Now) (i := 5) g₅ n₅ (by rw [pos_g, pos_g]) (fun Q s => look_g) (cell_seat 5) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) upd_g (cells_pos mid_sgn) (mk mid_sgn) (mk mid_sgn)
  obtain ⟨r₇, N₇, g₇, E₇, n₇⟩ := move_ext (O := Now) (i := 5) (β := 1 / 2) g₆ n₆ (by norm_num) (by norm_num) (mk mid_sgn)
    (x' := pos sgn (-(3 / 2)) (-(3 / 4)))
    (by
      have : partWay (seat 5, (0 : ℝ)) (seat 5, -(3 / 2)) (1 / 2) = (seat 5, -(3 / 4)) := by
        unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
      rw [pos_g, pos_g, this, upd_g]) (cells_pos mid_sgn) (mk mid_sgn)
  -- follower 3 ends the wrong move
  obtain ⟨r₈, N₈, g₈, E₈, n₈⟩ := move_ext (O := Now) (i := 3) g₇ n₇ zero_le_one le_rfl (mk mid_sgn) (x' := pos sgn (-(5 / 2)) (-(3 / 4)))
    (by rw [part_one, pos_f, upd_f]) (cells_pos mid_sgn) (mk mid_sgn)
  have E := ((((((E₁.trans E₂).trans E₃).trans E₄).trans E₅).trans E₆).trans E₇).trans E₈
  exact ⟨r₈, N₈, g₈, fun t ht => E.ok t (Nat.zero_le t) ht, n₈⟩

/-- **The counterexample.**  For `0 < δ ≤ 1/10` the 18 robots of `first`, all idle, are a frame with `Rich`, not `Full`, and `OnRows` for `Ξ = 0`,
and there is an admitted run of our seventh revision and a time `T` such that the start is open up to `T`, the height is `Fixed` at time `0` and not
`Fixed` at time `T`.  A *Look* at a wrong signal (`WrongLook`) happened before. -/
theorem fixed_fails {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : Run δ first (cells_pos mid_bad)) (T : ℕ),
    Even r 1 0 (Equiv.refl _) ∧ IsFrame 18 1 0 (Finset.univ.image (plane first)) ∧ Rich (Equiv.refl (Fin 18)) hue ∧
      ¬ SevenRowCalm.Full (Equiv.refl (Fin 18)) hue ∧ OnRows (Equiv.refl _) hue 0 (placesAt r 1 0 0) ∧ (∀ t ≤ T, ¬ Over r 1 0 t) ∧
      Fixed (Equiv.refl _) hue 0 (placesAt r 1 0 0) ∧ ¬ Fixed (Equiv.refl _) hue 0 (placesAt r 1 0 T) ∧
      ∃ u < T, WrongLook r 1 0 (Equiv.refl _) 0 u ∧ ∀ v ≤ u, Tidy r 1 0 (Equiv.refl _) 0 v := by
  obtain ⟨r₀, T, g, hO, hN⟩ := chain hδ.le hδ'
  obtain ⟨r, hr, hs⟩ := fair_run g T
  obtain ⟨D, e0⟩ := even18 hδ hr
  have hopen : ∀ t ≤ T, ¬ Over r 1 0 t := fun t ht => now_open (by
    have : (placesAt r 1 0 t, aimsAt r 1 0 t) = vis (r.state t) := rfl
    rw [this, hs t ht]; exact hO t ht)
  have eT : placesAt r 1 0 T = pos sgn (-(5 / 2)) (-(3 / 4)) := by
    have : placesAt r 1 0 T = (vis (r.state T)).1 := rfl
    rw [this, hs T le_rfl, hN.vis]
  have hrow : OnRows (Equiv.refl _) hue 0 (placesAt r 1 0 0) := by rw [e0]; exact start_rows bad
  have hno : ¬ Fixed (Equiv.refl _) hue 0 (placesAt r 1 0 T) := by rw [eT]; exact lost sgn
  have hF := frame18 (cells_pos (a := -(3 / 2)) (c := 0) mid_bad)
  refine ⟨r, T, D, hF, rich18, not_full18, hrow, hopen, by rw [e0]; exact start_fixed bad, hno, ?_⟩
  exact (tidy_or_wrong D hF rich18 hopen hrow T le_rfl).resolve_left fun h => hno (h.fixed D rich18)

/-- **So the statement "`Fixed` as long as the start is open" is false** for `Rich` teams and `OnRows` starts without `Clear`. -/
theorem not_fixed_all : ¬ ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (T : ℕ),
    Even r α c e → IsFrame w.1.n α c (Finset.univ.image w.1.start) → Rich e w.1.col → OnRows e w.1.col Ξ (placesAt r α c 0) →
      (∀ t ≤ T, ¬ Over r α c t) → Fixed e w.1.col Ξ (placesAt r α c T) := fun h => by
  obtain ⟨r, T, D, hF, hR, -, h0, hO, -, hno, -⟩ := fixed_fails (δ := 1 / 10) (by norm_num) le_rfl
  exact hno (h _ _ r 1 0 0 _ T D hF hR h0 hO)

/-! ## A start with `Rich`, `OnRows`, a low follower and `Clear` -/

theorem mid_home : Mid (-(17 / 2), 0) := by unfold Mid; constructor <;> norm_num

/-- The same places with both leaders at their bases. -/
abbrev calm : Fin 18 → ℝ × ℝ := pos (-(17 / 2), 0) (-(3 / 2)) 0

/-- **The hypotheses of `SevenRichRests` hold together**, in every admitted run from `calm`. -/
theorem clear_start {δ : ℝ} (hδ : 0 < δ) {r : Run δ calm (cells_pos mid_home)} (hr : EAdmitted (axesAt δ) (World calm (cells_pos mid_home)).1 r) :
    Even r 1 0 (Equiv.refl _) ∧ IsFrame 18 1 0 (Finset.univ.image (plane calm)) ∧ Rich (Equiv.refl (Fin 18)) hue ∧
      ¬ SevenRowCalm.Full (Equiv.refl (Fin 18)) hue ∧ OnRows (Equiv.refl _) hue 0 (placesAt r 1 0 0) ∧
      (∃ f, Fol (Equiv.refl _) f ∧ (placesAt r 1 0 0 f).2 ≤ 0 - 5 / 4) ∧ SevenRichRests.Clear r 1 0 (Equiv.refl _) 0 ∧
      ∀ i j, |(placesAt r 1 0 0 i).2 - (placesAt r 1 0 0 j).2| ≤ 5 / 2 := by
  obtain ⟨D, e0⟩ := even18 hδ hr
  have c0 : calm 0 = (-(17 / 2), 0) := pos_l
  have c17 : calm 17 = (17 / 2, 0) := pos17
  have c3 : calm 3 = (seat 3, -(3 / 2)) := pos_f
  refine ⟨D, frame18 (cells_pos mid_home), rich18, not_full18, by rw [e0]; exact start_rows _, ⟨3, fol18.2 ⟨by decide, by decide⟩, ?_⟩, fun b l hl => .inl (.inl ?_), ?_⟩
  · rw [e0, c3]; norm_num
  · rw [e0] at hl ⊢
    rcases (leads18 (cells_pos mid_home)).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [c0, offs_base (by norm_num)]
    · rw [c17, offs_base (by norm_num)]
  · have h : ∀ i, -(5 / 2) ≤ (calm i).2 ∧ (calm i).2 ≤ 0 := fun i => by
      by_cases h0 : i = 0
      · subst h0; rw [c0]; norm_num
      rcases start_good (p := (-(17 / 2), 0)) h0 with h | h
      · rw [h]; norm_num
      · rw [h]; rcases row_or i with h | h <;> rw [h] <;> norm_num
    intro i j
    rw [e0, abs_le]
    constructor <;> linarith [(h i).1, (h i).2, (h j).1, (h j).2]

/-- **So the theorems of `SevenRichRests` are not vacuous**: there is an admitted run from `calm`, and in every one the start gets over. -/
theorem clear_over {δ : ℝ} (hδ : 0 < δ) : (∃ r : Run δ calm (cells_pos mid_home), EAdmitted (axesAt δ) (World calm (cells_pos mid_home)).1 r) ∧
    ∀ r : Run δ calm (cells_pos mid_home), EAdmitted (axesAt δ) (World calm (cells_pos mid_home)).1 r → ∃ t, Over r 1 0 t := by
  refine ⟨exists_admitted (axesAt δ) program _ _ (by show 0 < 18; norm_num), fun r hr => ?_⟩
  obtain ⟨D, hF, hR, -, h0, hlow, hC, hH⟩ := clear_start hδ hr
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * (5 / 2 + 4 * ((palette hue).card : ℝ) + 4) + 8 * (palette hue).card + 10 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (SevenRichRests.clearEpochs 18 N (SevenStartEnds.size δ (World calm (cells_pos mid_home)).1)) 0
  obtain ⟨t, -, h⟩ := SevenRichRests.over_from_frame D hF hR h0 hlow hC hH ((div_le_iff₀ (by rw [div_one]; exact hδ)).1 hN) hT
  exact ⟨t, h⟩

end SevenWrongCall

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
