module

public import MobilityMatters.Survey.Separation.Async.SevenHeightLoss

@[expose] public section

/-!
# Seventh revision for `separation/async`: from the first last view to the end of the start (odd `n ≥ 7`)

Hub task 7265, continues tasks 7243 and 7253.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenHeightFinal.first_last_view` follows a run to the first last view, `SevenHeightLoss.order_run` and `ended_keeps` start from a state in
order.  This file is the link between them for a view of the **resting leader** in the second phase.  Heights are in units of the spacing;
the right row of a follower under `Z` is `rowOf col Z f`; "nearest" means next to the middle column.

**The answer.**  After a call of a follower at distance at least 3, in a last view of the resting leader, the leader is on `(0, Z)`, every
follower at distance at least 2 rests on its row, and the nearest ones are at most `1/4` below, those that are off with one colour.  If the
nearest followers have no old target, and none is exactly `1/4` below its row with another colour than the leader's, then the start ends
within `N` epochs, `1/4 ≤ N δ/α`, and the height `Z` holds from then on with a loss of at most `1/4`.  Some old targets are allowed (`Fit`).

**Hypotheses, not proved**: `Dropped`, `Quiet` up to the view, `FarCall`, that the leader rests and has a last view, `Fit`, and that two
followers have the leader's colour.  Nothing here says that a run reaches them, one by one or together.

| source | Lean | status |
|---|---|---|
| ours, on p. 188, final phase: what a last view of the leader says in the second phase | `SevenAfterFinal.view_rows` | PROVED for odd `n ≥ 7` |
| ours: nearest followers of the leader's colour below their rows, also with old targets, are in order | `SevenAfterFinal.order_low` | PROVED for odd `n ≥ 5` |
| ours: a reading of the final phase by a follower gives the true height and its own colour | `SevenAfterFinal.Slack.read` | PROVED for odd `n ≥ 7`, in a state `Slack` |
| ours, on p. 188, LAST SIGNAL: the leader stays, a follower goes to its row | `SevenAfterFinal.Slack.leader`, `Slack.back` | PROVED for odd `n ≥ 7`, in a state `Slack`, two followers of the leader's colour |
| ours: one event keeps `Slack` while a follower is off its row | `SevenAfterFinal.Slack.evt` | PROVED (same hypotheses) |
| ours: from `Slack` to `SevenHeightLoss.EndedAt` in `N` epochs | `SevenAfterFinal.slack_ends` | PROVED for odd `n ≥ 7` (same hypotheses) |
| ours: the start ends after a last view of the resting leader, then the height is kept | `SevenAfterFinal.last_view_ends` | PROVED for odd `n ≥ 7` under the hypotheses named above |
| ours: the same within `30 * epochs` | `SevenAfterFinal.last_view_over` | PROVED (also: the width bound of `SevenRowRest.budget`) |
| ours: every first last view leads to the end of the start | none | NOT STATED, open |
| ours: `ColumnFixed` for odd `n ≥ 7` | none | NOT PROVED, open |

## The proof

* **The view.**  For odd `n` all calls go down.  If the height that is read were not `Z`, both a follower at distance 2 and a nearest one
  would be off their rows; so they would have one colour and the farther one would not be a closest one.
* **`Slack`.**  The followers off their rows have one colour, not the leader's, are closest ones of it and less than `1/4` below.  The leader
  does not know its colour; with their colour for its own (`SevenHeightLoss.swap`) the places are in order, and it has no complete call, so
  it stays.  A follower reads the true height, since of the distances 1, 2, 3 one is free of followers that are off under either height.
  Nobody waits for the signal of a follower that is off, so it goes to its row; one on its row stays, since another one is off.
* **The end.**  Each follower gains the least move `δ/α` in an epoch or arrives.

## The search that came first

Own random walks with the literal rules in exact arithmetic (integer vectors over a cyclotomic basis), `n = 7` and `n = 9`, two colours, about
4 CPU-minutes; random, so not complete; states with too large numbers are thrown.

* **From an idle level row** (a run from a frame has this start), `n = 7`: 318 first last views, all in a clean state.
* **Planted** states of the second phase, which say nothing about what a run reaches: with a nearest follower of another colour at rest less
  than `1/4` below its row all 258 views of the leader led to a clean state; with one exactly `1/4` below some led to a break; with an old
  target of a follower of another colour **on** its row some led to a break.  So `Fit` leaves these two out.
* **Planted** dropped rows with old targets at most `1/10`: only 2 first last views (`n = 7`), both of a leader with a pending target, and both
  starts ended in a complete break.  This bears on item 1 below.
* The walks missed the run of `SevenHeightLoss.loss_fails`, so they are no evidence for item 5 below.  Control: the homecoming of task 7160
  (even `n`) was found again for `n = 6`, 1345 times with one seed and not at all with another.

The theorems do not use the search.

## What is left (a flat list)

1. The first last view of a **follower**, or of a leader with a pending target.
2. A first last view in the first phase, before a call of a follower at distance at least 3.
3. An old target of a nearest follower of another colour that is still on its row: the start can end in a break.
4. A nearest follower of another colour exactly `1/4` below its row, or with an old target there or lower.
5. The run of `SevenHeightLoss.loss_fails`: how low followers get, and whether the start still ends.
6. Only one follower of the leader's colour.  `last_view_ends` and `last_view_over` leave this case out; the proof needs two only if a nearest
   follower of another colour is off its row.
7. `ColumnFixed` for odd `n ≥ 7`.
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

namespace SevenAfterFinal

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event Toward completes_aims epochs_falls part_le_max)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnHeight (Evt Team' geo hts row_le col_dist FixedAt FarCall fixed_of)
open SevenHeightFinal (LastView)
open SevenHeightLoss
open Six.Service (InOrder)

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g o : Fin n} {col : Fin n → Fin m} {Ξ Ξ' ρ Z q σ : ℝ}
  {Q : GridView m} {s z : ℝ × ℝ} {c c' : Fin m}

/-! ## Followers of the leader's colour below their rows -/

/-- **The leader waits, and the followers off their rows are closest ones of its colour**, at most `1/4` below, with targets that are not
above their places: this is in order, with or without old targets. -/
theorem order_low (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hy : y l = x l)
    (htw : ∃ g, g ≠ l ∧ col g = col l)
    (hf : ∀ f, f ≠ l → (y f).1 = (x f).1 ∧ ((x f).2 = rowOf col Ξ f ∧ (y f).2 = rowOf col Ξ f ∨ col f = col l ∧
      (∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|) ∧
        rowOf col Ξ f - 1 / 4 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Ξ f)) : InOrder col x y Ξ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e', hx]; unfold Near; norm_num)
  have lead : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' h => by
    obtain rfl := (base_odd ho).1 h.1
    exact ⟨rfl, lead_one hn hc h hl⟩
  have key : ∀ f, Foll n (x f).1 → (gap col x Ξ f = 0 ∧ gap col y Ξ f = 0) ∨
      (-(1 / 4) ≤ gap col y Ξ f ∧ gap col y Ξ f ≤ gap col x Ξ f ∧ gap col x Ξ f ≤ 0) ∧ Caller col x 0 l f := fun f hff => by
    unfold gap
    rcases (hf f (ne_l hff)).2 with ⟨h, h'⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact .inl ⟨by rw [h, sub_self], by rw [h', sub_self]⟩
    · refine .inr ⟨⟨by linarith, by linarith, by linarith⟩, hff, h1, fun g hg hcg => ?_⟩
      rw [sub_zero, sub_zero]; exact h2 g (ne_l hg) hcg
  have call : ∀ f, Foll n (x f).1 → (gap col x Ξ f ≠ 0 ∨ gap col y Ξ f ≠ 0) →
      (-(1 / 4) ≤ gap col y Ξ f ∧ gap col y Ξ f ≤ gap col x Ξ f ∧ gap col x Ξ f ≤ 0) ∧ Caller col x 0 l f := fun f hff h0 =>
    (key f hff).resolve_left fun h => h0.elim (fun a => a h.1) fun a => a h.2
  have hF : Finish col x y Ξ := by
    refine ⟨fun f hff => ?_, fun f hff h0 => ?_, fun f hff h0 => ?_, fun f hff h0 => ?_, fun b l' hl' => ?_,
      fun f hff h0 => ⟨fun g hg h1 => ?_, fun b l' hl' => ?_⟩⟩
    · refine ⟨(hf f (ne_l hff)).1, ?_⟩
      rcases key f hff with ⟨h, h'⟩ | ⟨⟨h1, h2, h3⟩, -⟩
      · rw [h, h', abs_zero]; norm_num
      · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨⟨a1, a2, a3⟩, b⟩ := call f hff (.inl h0)
      have a4 := lt_of_le_of_ne a3 h0
      exact ⟨0, l, hl, b, .inl ⟨a4, own_zero _⟩, fun h => absurd h (not_lt.2 (by nlinarith [mul_nonneg_of_nonpos_of_nonpos a3 (sub_nonpos.2 a2)]))⟩
    · obtain ⟨⟨a1, a2, a3⟩, b⟩ := call f hff (.inr h0)
      exact ⟨0, l, hl, b, .inl ⟨lt_of_le_of_ne (a2.trans a3) h0, own_zero _⟩, fun _ => .inl ho⟩
    · exfalso
      rcases key f hff with ⟨h, h'⟩ | ⟨⟨h1, h2, h3⟩, -⟩
      · rw [h, h'] at h0; exact h0.elim (lt_irrefl _) (lt_irrefl _)
      · rcases h0 with h | h <;> linarith
    · obtain ⟨rfl, rfl⟩ := lead b l' hl'
      exact .inr (.inl ⟨hx, hy⟩)
    · rw [(call f hff h0).2.2.1, (call g hg h1).2.2.1]
    · obtain ⟨rfl, rfl⟩ := lead b l' hl'
      have := (call f hff h0).2.2.1
      exact ⟨fun h => absurd h (by rw [this]; exact lt_irrefl _), fun h => absurd h (by rw [this]; exact lt_irrefl _)⟩
  refine ⟨.inr hF, fun b l' hl' hno _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := lead b l' hl'
  obtain ⟨g, hg, hcg⟩ := htw
  exact absurd hcg (hno g (foll_of ((inner_ne ho hn hc hl).2 hg)))

/-- **Without a complete call the leader on `(0, Ξ)` has no other target.** -/
theorem lead_stays (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hO : InOrder col x y Ξ)
    (hf : ∀ f, f ≠ l → rowOf col Ξ f - 1 / 4 < (x f).2 ∧ (x f).2 ≤ rowOf col Ξ f) (ha : ∃ a, a ≠ l ∧ col a = col l) : y l = x l := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e', hx]; unfold Near; norm_num)
  have sx : ∀ f, Foll n (x f).1 → (signalFor col x 0 Ξ f).1 ≠ 0 := fun f hff =>
    (SevenRow.sig_circle ho (onCol_of hn hc (inn f (ne_l hff))) hff (rk_pos (mem_palette col f)) (rk_le _ _) Ξ).2.2
  have ray : ∀ f, Foll n (x f).1 → ∀ s s' : ℝ, x l = onWay 0 Ξ (signalFor col x 0 Ξ f) s → 0 ≤ s' → s' ≤ s →
      y l = onWay 0 Ξ (signalFor col x 0 Ξ f) s' → y l = x l := by
    intro f hff s s' ex h0 h1 ey
    have e1 : (0 : ℝ) = 0 + s * ((signalFor col x 0 Ξ f).1 - 0) := by
      have := congrArg Prod.fst ex
      rw [hx] at this; exact this
    rw [zero_add, sub_zero] at e1
    have s0 := (mul_eq_zero.1 e1.symm).resolve_right (sx f hff)
    have s0' : s' = 0 := le_antisymm (h1.trans s0.le) h0
    rw [ey, s0', onWay_zero, hx]
  rcases hO.1 with ⟨hS, -⟩ | hF
  · obtain ⟨f, hff, -, s, s', s0, s1, s0', s1', ex, ey, h1, -⟩ := hS.lead 0 l hl
    rcases lt_or_ge s s' with h | h
    · exfalso
      have hr := h1 h
      have b := (hf f (ne_l hff)).2
      have hrl := rowOf_le col Ξ f
      obtain ⟨-, ⟨-, h4 | h4⟩ | ⟨-, -, -, b', l', hl', -, h4, -⟩⟩ := hS.foll f hff
      · linarith
      · exact hr h4
      · obtain rfl := (base_odd ho).1 hl'.1
        have := lead_one hn hc hl' hl
        exact sx f hff (by rw [← h4, this, hx])
    · exact ray f hff s s' ex s0' h ey
  · rcases hF.lead 0 l hl with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, -, -, -, -, f, hC, -, h, -⟩ | ⟨-, ⟨f, hff, -, s, s', a0, a1, -, ex, ey⟩ | ⟨h, -⟩⟩
    · have : Ξ = rowOf col Ξ l := congrArg Prod.snd (hx.symm.trans h)
      linarith [rowOf_le col Ξ l]
    · exact h
    · have b := hf f (ne_l hC.1)
      unfold gap at h
      have : |(x f).2 - rowOf col Ξ f| < 1 / 4 := abs_lt.2 ⟨by linarith [b.1], by linarith [b.2]⟩
      linarith
    · exact ray f hff s s' ex a0 a1 ey
    · obtain ⟨a, h1, h2⟩ := ha
      exact absurd h2 (h a (foll_of (inn a h1)))

/-! ## Followers of another colour below their rows -/

/-- The follower `f` with the target `z` is **slightly off** its row: it has the colour `c`, is a closest one of it, and is less than `1/4`
below its row; its target is there too, or on the row. -/
structure Off (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (z : ℝ × ℝ) (Ξ : ℝ) (l : Fin n) (c : Fin m) (f : Fin n) : Prop where
  col_eq : col f = c
  near : ∀ g, g ≠ l → col g = c → |(x f).1| ≤ |(x g).1|
  fst : z.1 = (x f).1
  xlo : rowOf col Ξ f - 1 / 4 < (x f).2
  xhi : (x f).2 < rowOf col Ξ f
  ylo : rowOf col Ξ f - 1 / 4 < z.2
  yhi : z.2 ≤ rowOf col Ξ f

/-- **The leader rests on `(0, Ξ)`, and every follower rests on its row or is slightly off it**, the latter with one colour `c`, not that
of the leader. -/
structure Slack (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (l : Fin n) (c : Fin m) : Prop where
  ne : c ≠ col l
  lead : x l = (0, Ξ)
  rest : y l = x l
  foll : ∀ f, f ≠ l → ((x f).2 = rowOf col Ξ f ∧ y f = x f) ∨ Off col x (y f) Ξ l c f

theorem Slack.bound (hS : Slack col x y Ξ l c) (hf : f ≠ l) : rowOf col Ξ f - 1 / 4 < (x f).2 ∧ (x f).2 ≤ rowOf col Ξ f := by
  rcases hS.foll f hf with ⟨h, -⟩ | h
  · rw [h]; constructor <;> linarith
  · exact ⟨h.xlo, h.xhi.le⟩

theorem Slack.slight (hS : Slack col x y Ξ l c) (hf : f ≠ l) (h : (x f).2 ≠ rowOf col Ξ f) : Off col x (y f) Ξ l c f :=
  (hS.foll f hf).resolve_left fun a => h a.1

/-- With the leader's colour replaced by `c` the places are in order. -/
theorem Slack.order (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hol : o ≠ l) (hoc : col o = c) : InOrder (swap col l o) x x Ξ := by
  refine order_low ho hn hc hl hS.lead rfl ⟨o, hol, by rw [swap_self, swap_of hol]⟩ fun f hf => ?_
  rw [swap_row htw hf, swap_of hf, swap_self]
  rcases hS.foll f hf with ⟨h, -⟩ | h
  · exact ⟨rfl, .inl ⟨h, h⟩⟩
  · exact ⟨rfl, .inr ⟨h.col_eq.trans hoc.symm, fun g hg hcg => h.near g hg (by rw [swap_of hg, hoc] at hcg; exact hcg), h.xlo.le, le_rfl,
      h.xhi.le⟩⟩

theorem swap_team (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hol : o ≠ l) (hcol : col o ≠ col l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) : Team x (swap col l o) e := by
  obtain ⟨f, g, hf, hg, hfg, ef, eg⟩ := h3
  have : ∀ i, ∃ j, j ≠ i ∧ swap col l o j = swap col l o i := by
    intro i
    by_cases hi : i = l
    · subst hi; exact ⟨o, hol, by rw [swap_self, swap_of hol]⟩
    by_cases hci : col i = col l
    · by_cases hif : i = f
      · exact ⟨g, fun h => hfg (hif.symm.trans h.symm), by rw [swap_of hg, swap_of hi, eg, hci]⟩
      · exact ⟨f, Ne.symm hif, by rw [swap_of hf, swap_of hi, ef, hci]⟩
    · obtain ⟨j, h1, h2⟩ := htw i
      have hj : j ≠ l := by rintro rfl; exact hci h2.symm
      exact ⟨j, h1, by rw [swap_of hj, swap_of hi, h2]⟩
  exact team_near hn ho hc ⟨o, f, by rw [swap_of hol, swap_of hf, ef]; exact hcol⟩ this hl (by rw [hx]; unfold Near; norm_num)

/-- **The leader stays**: it does not know its own colour, but no call is complete. -/
theorem Slack.leader (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) (hz : Toward q (x l) z s) : z = x l := by
  obtain ⟨o, hol, hoo⟩ := hoff
  have hoc := (hS.slight hol hoo).col_eq
  have hT := swap_team ho hn hc hl hS.lead htw hol (by rw [hoc]; exact hS.ne) h3
  have hQ' : Sight (lower (x l).2 x) (swap col l o) l Q := fun q => (hQ q).trans
    ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, by rw [h, swap_of hj]⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, by rw [h, swap_of hj]⟩⟩
  have hE : Evt (swap col l o) q x x x (Function.update x l z) :=
    .inr (.inr ⟨l, rfl, rfl, fun j hj => Function.update_of_ne hj .., Q, σ, s, hQ', by rw [swap_palette htw]; exact hs,
      by rw [Function.update_self]; exact hz⟩)
  obtain ⟨-, hO⟩ := order_evt hT (hS.order ho hn hc hl htw hol hoc) hE
  have := lead_stays ho hn hc hl hS.lead hO (fun f hf => by rw [swap_row htw hf]; exact hS.bound hf)
    ⟨o, hol, by rw [swap_self, swap_of hol]⟩
  rwa [Function.update_self] at this

/-- **A reading gives the true height and the own colour**: of the distances 1, 2, 3 one has only followers on their rows under both
heights. -/
theorem Slack.read (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (hil : i ≠ l) (hQ : Sight (lower (x i).2 x) col i Q) (hcK : c' ∈ palette col)
    (hP : OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ') : Ξ' = Ξ - (x i).2 ∧ c' = col i := by
  have h5 : 5 ≤ n := by omega
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  obtain ⟨⟨-, hall, -⟩, hlone⟩ := hP
  have mem : ∀ j, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun j hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have offo : ∀ j, off (palette col) Ξ' (lower (x i).2 x j, col j) = (x j).2 - rowOf col Ξ j + (Ξ - (x i).2 - Ξ') := fun j => by
    show (x j).2 - (x i).2 - (Ξ' - ((rk (palette col) (col j) : ℕ) + 1 / 2)) =
      (x j).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2)) + (Ξ - (x i).2 - Ξ')
    ring
  have distA : ∀ f g, f ≠ i → g ≠ i → f ≠ l → g ≠ l → off (palette col) Ξ' (lower (x i).2 x f, col f) ≠ 0 →
      off (palette col) Ξ' (lower (x i).2 x g, col g) ≠ 0 → |(x f).1| ≤ |(x g).1| := fun f g hf hg hfl hgl h h' => by
    obtain ⟨b, hb', hcl, -⟩ := (hall _ (mem f hf) (foll_of (inn f hfl))).2 h
    obtain rfl := (base_odd ho).1 hb'
    have := hcl _ (mem g hg) (foll_of (inn g hgl)) (hlone _ (mem g hg) _ (mem f hf) (foll_of (inn g hgl)) (foll_of (inn f hfl)) h' h)
    have : |(x f).1 - 0| ≤ |(x g).1 - 0| := this
    rwa [sub_zero, sub_zero] at this
  have distB : ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col Ξ f → (x g).2 ≠ rowOf col Ξ g → |(x f).1| ≤ |(x g).1| := fun f g hf hg h h' =>
    (hS.slight hf h).near g hg (hS.slight hg h').col_eq
  have pick : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ f, f ≠ i ∧ f ≠ l ∧ |(x f).1| = d := fun d hd => by
    obtain ⟨f, f1, f2⟩ := (geo ho hn col hle).ex 1 (.inl rfl) d hd
    obtain ⟨g, g1, g2⟩ := (geo ho hn col hle).ex (-1) (.inr rfl) d hd
    by_cases hfi : f.1 = i
    · refine ⟨g.1, fun h => ?_, g.2, by rw [col_dist ho hn col hle hc (inn _ g.2) g.2]; exact g2⟩
      have : f = g := Subtype.ext (hfi.trans h.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, hfi, f.2, by rw [col_dist ho hn col hle hc (inn _ f.2) f.2]; exact f2⟩
  have hD : Ξ - (x i).2 - Ξ' = 0 := by
    by_contra hD
    obtain ⟨f₁, a1, b1, d1⟩ := pick 1 (.inl rfl)
    obtain ⟨f₂, a2, b2, d2⟩ := pick 2 (.inr (.inl rfl))
    obtain ⟨f₃, a3, b3, d3⟩ := pick 3 (.inr (.inr rfl))
    have cl : ∀ f, off (palette col) Ξ' (lower (x i).2 x f, col f) ≠ 0 ∨ (x f).2 ≠ rowOf col Ξ f := fun f => by
      by_contra h
      push Not at h
      have h1 := h.1
      rw [offo, h.2] at h1
      exact hD (by linarith)
    have A21 := distA f₂ f₁ a2 a1 b2 b1
    have A31 := distA f₃ f₁ a3 a1 b3 b1
    have A32 := distA f₃ f₂ a3 a2 b3 b2
    have B21 := distB f₂ f₁ b2 b1
    have B31 := distB f₃ f₁ b3 b1
    have B32 := distB f₃ f₂ b3 b2
    rw [d2, d1] at A21 B21
    rw [d3, d1] at A31 B31
    rw [d3, d2] at A32 B32
    rcases cl f₁ with a | a <;> rcases cl f₂ with b | b <;> rcases cl f₃ with d | d <;> first
      | exact absurd (A21 b a) (by norm_num)
      | exact absurd (A31 d a) (by norm_num)
      | exact absurd (A32 d b) (by norm_num)
      | exact absurd (B21 b a) (by norm_num)
      | exact absurd (B31 d a) (by norm_num)
      | exact absurd (B32 d b) (by norm_num)
  refine ⟨by linarith, ?_⟩
  have hv := (hall _ (Finset.mem_insert_self _ _) (foll_of (inn i hil))).1
  have ev : off (palette col) Ξ' (((x i).1, (0 : ℝ)), c') =
      (x i).2 - rowOf col Ξ i + ((rk (palette col) c' : ℝ) - (rk (palette col) (col i) : ℝ)) := by
    show (0 : ℝ) - (Ξ' - ((rk (palette col) c' : ℕ) + 1 / 2)) = (x i).2 - (Ξ - ((rk (palette col) (col i) : ℕ) + 1 / 2)) + _
    linarith
  rw [ev] at hv
  have hv := abs_le.1 hv
  have hbd := hS.bound hil
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := rk_lt (mem_palette col i) h
    have : (rk (palette col) c' : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast this
    linarith
  · have := rk_lt hcK h
    have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) c' := by exact_mod_cast this
    linarith

/-- **A follower that is off goes to its row, one on its row stays**, by the literal rule, while some follower is off. -/
theorem Slack.back (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hil : i ≠ l) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) :
    ((x i).2 = rowOf col Ξ i ∧ s = ((x i).1, 0)) ∨ s = ((x i).1, rowOf col Ξ i - (x i).2) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have x0 : (x l).1 = 0 := by rw [hS.lead]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have ne_l : ∀ {j}, Foll n (x j).1 → j ≠ l := fun {j} hf e' => hf 0 hb (by rw [e', x0]; unfold Near; norm_num)
  have isl : ∀ {j b}, Base n b → Near (x j).1 b → b = 0 ∧ j = l := fun {j b} hb' hj => by
    obtain rfl := (base_odd ho).1 hb'
    exact ⟨rfl, lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hj⟩) hl⟩
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  have mem : ∀ q, q ∈ insert (((x i).1, (0 : ℝ)), col i) Q ↔ ∃ j, q = (lower (x i).2 x j, col j) := hQ.all h0
  have hrow : row (Ξ - (x i).2) (rk (palette col) (col i)) = rowOf col Ξ i - (x i).2 := by unfold rowOf row; ring
  have offv : ∀ j, off (palette col) (Ξ - (x i).2) (lower (x i).2 x j, col j) = (x j).2 - rowOf col Ξ j := fun j => by
    show (x j).2 - (x i).2 - (Ξ - (x i).2 - ((rk (palette col) (col j) : ℕ) + 1 / 2)) =
      (x j).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2))
    ring
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ m1
  · exact absurd ⟨_, (waitAt_iff hv).1 h⟩ m2
  swap
  · exact absurd (inn i hil) h
  rcases hs with ⟨-, hs⟩ | ⟨hg, hs⟩
  swap
  · -- the gate is closed
    by_cases hr : (x i).2 = rowOf col Ξ i
    · exact .inl ⟨hr, hs⟩
    refine absurd ?_ hg
    have hi := hS.slight hil hr
    have h1 := Six.Service.inOrder_sound (Six.Service.team_shift (swap_team ho h5 hc hl hS.lead htw hil (by rw [hi.col_eq]; exact hS.ne) h3) (x i).2)
      (Six.Service.inOrder_shift (x i).2 (hS.order ho h5 hc hl htw hil hi.col_eq))
    rw [swap_palette htw] at h1
    refine ⟨col i, mem_palette col i, fun _ => col i, fun _ => mem_palette col i, ?_⟩
    convert h1 using 1
    ext q
    have one : ∀ j, ((lower (x i).2 x j, if Inner n (lower (x i).2 x j).1 then col j else col i) : (ℝ × ℝ) × Fin m) =
        (lower (x i).2 x j, swap col l i j) := fun j => by
      refine Prod.ext rfl ?_
      show (if Inner n (x j).1 then col j else col i) = swap col l i j
      by_cases hj : j = l
      · rw [hj, swap_self]; exact ite_eq_right fun h => h 0 hb hl.2
      · rw [swap_of hj]; exact ite_eq_left (inn j hj)
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, rfl⟩ := (mem p).1 hp
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (one j).symm⟩
    · intro hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_image.2 ⟨_, (mem _).2 ⟨j, rfl⟩, one j⟩
  rcases hs with ⟨⟨t', ob⟩, -⟩ | ⟨-, ⟨aw, -⟩ | ⟨-, ⟨-, c', hc', Ξ', hR, hRep⟩ | ⟨hno, hs⟩⟩⟩
  · -- no signal: the leader is on the middle column
    exfalso
    rw [hT] at ob
    obtain ⟨b, hb', q, hq, hN, Ξ', k, ⟨h1, k1, k2, -⟩, -⟩ := ob
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, rfl⟩ := isl hb' hN
    refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn i hil)) (foll_of (inn i hil)) k1 k2 Ξ').2.2 ?_
    have h1 : lower (x i).2 x j = sig n (palette col).card 0 Ξ' (x i).1 k := h1
    rw [← h1]; exact x0
  · exfalso
    obtain ⟨b, hb', q, hq, hw, hne⟩ := aw
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this] at hne; exact hne x0
  · -- a reading
    rw [hT] at hR hRep
    obtain ⟨e1, e2⟩ := hS.read ho hn hle hc hl hil hQ hc' hR.1
    subst e1 e2
    rcases hRep with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hb', -, q, hq, h1, h2, -⟩, -⟩, hS'⟩ | ⟨-, hs⟩⟩
    · exact absurd ho h
    · obtain ⟨j, rfl⟩ := (mem q).1 hq
      obtain rfl := (base_odd ho).1 hb'
      have h1 : (x j).1 = 0 := h1
      have hj : j = l := (isl (j := j) hb (by rw [h1]; unfold Near; norm_num)).2
      have h2 : col j = col i := h2
      rw [hj] at h2
      rcases hS' with ⟨⟨-, hset⟩, -⟩ | ⟨-, hs⟩
      · exfalso
        obtain ⟨o, hol, hoo⟩ := hoff
        have := hset _ ((mem _).2 ⟨o, rfl⟩) (foll_of (inn o hol)) (by
          show col o ≠ col i
          rw [(hS.slight hol hoo).col_eq, ← h2]; exact hS.ne)
        have : off (palette col) (Ξ - (x i).2) (lower (x i).2 x o, col o) = 0 := sub_eq_zero.2 this
        rw [offv] at this
        exact hoo (sub_eq_zero.1 this)
      · refine .inl ⟨?_, hs⟩
        by_contra hr
        exact hS.ne ((hS.slight hil hr).col_eq.symm.trans h2.symm)
    · exact .inr (by rw [hs, hrow])
  · by_cases hr : (x i).2 = rowOf col Ξ i
    · exact .inl ⟨hr, hs⟩
    refine absurd ?_ hno
    have hi := hS.slight hil hr
    have callj : ∀ j, j ≠ l → off (palette col) (Ξ - (x i).2) (lower (x i).2 x j, col j) ≠ 0 → col j = c ∧
        Calls n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) (lower (x i).2 x j, col j) 0 := fun j hj h => by
      have hO := hS.slight hj (by rw [offv] at h; exact fun a => h (by rw [a, sub_self]))
      refine ⟨hO.col_eq, hb, fun q hq hf hcq => ?_, .inl ⟨by rw [offv]; linarith [hO.xhi], own_zero _⟩⟩
      obtain ⟨k, rfl⟩ := (mem q).1 hq
      have hcq : col k = col j := hcq
      rw [sub_zero, sub_zero]
      exact hO.near k (ne_l hf) (hcq.trans hO.col_eq)
    obtain ⟨g, -, hg, -, -, eg, -⟩ := id h3
    have g0 : (x g).2 = rowOf col Ξ g := by
      by_contra h
      exact hS.ne ((hS.slight hg h).col_eq.symm.trans eg)
    have pat : OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) := by
      refine ⟨⟨⟨_, (mem _).2 ⟨g, rfl⟩, foll_of (inn g hg), ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hC hC' => ?_⟩,
        fun q hq q' hq' hf hf' h h' => ?_⟩
      · have := offv g
        rw [g0, sub_self] at this
        exact sub_eq_zero.1 this
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        refine ⟨?_, fun h => ⟨0, (callj j (ne_l hf) h).2⟩⟩
        have := hS.bound (ne_l (j := j) hf)
        rw [offv]
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        obtain ⟨j', rfl⟩ := (mem q').1 hq'
        have h1 := (callj j (ne_l hf) (by rcases hC.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
        have h2 := (callj j' (ne_l hf') (by rcases hC'.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
        exact h1.trans h2.symm
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        obtain ⟨j', rfl⟩ := (mem q').1 hq'
        exact (callj j (ne_l hf) h).1.trans (callj j' (ne_l hf') h').1.symm
    have nolegit : ¬ Legit n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) := fun h => by
      have hC := (callj i hil (by rw [offv]; exact sub_ne_zero.2 hr)).2
      have : col l = col i := h _ ((mem _).2 ⟨i, rfl⟩) (foll_of (inn i hil)) 0 hC _ ((mem _).2 ⟨l, rfl⟩)
        (by show Near (x l).1 0; rw [x0]; unfold Near; norm_num)
      exact hS.ne (hi.col_eq.symm.trans this.symm)
    have uniq : ∀ Ξ', OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) Ξ' → Ξ' = Ξ - (x i).2 := fun Ξ' hP =>
      (hS.read ho hn hle hc hl hil hQ (mem_palette col i) hP).1
    refine ⟨col i, mem_palette col i, Ξ - (x i).2, ?_⟩
    rw [hT]
    exact ⟨pat, .inr fun Ξ' h => by rw [uniq Ξ' h]; exact nolegit, fun Ξ' h _ => (uniq Ξ' h).le⟩

/-- The new target of a follower: it stays on its row, or it gains the least move `q` or gets the row for its target. -/
theorem Slack.look (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hq : 0 ≤ q) (hil : i ≠ l)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hz : Toward q (x i) z s) :
    ((x i).2 = rowOf col Ξ i ∧ z = x i) ∨ z.1 = (x i).1 ∧ (x i).2 < rowOf col Ξ i ∧ (x i).2 ≤ z.2 ∧ z.2 ≤ rowOf col Ξ i ∧
      rowOf col Ξ i - z.2 ≤ max 0 (rowOf col Ξ i - (x i).2 - q) := by
  have hbd := hS.bound hil
  obtain ⟨β, b0, b1, ez, hd⟩ := hz
  rcases hS.back ho hn hle hc hl htw hoff h3 hil hQ hs with ⟨h, rfl⟩ | rfl
  · refine .inl ⟨h, ?_⟩
    rw [ez]; unfold partWay
    exact Prod.ext (by simp) (by simp)
  · have e1 : z.1 = (x i).1 := by rw [ez, part_fst]; ring
    have e2 : z.2 = (x i).2 + β * (rowOf col Ξ i - (x i).2) := by rw [ez, part_snd]; ring
    rcases hbd.2.eq_or_lt with h | h
    · exact .inl ⟨h, Prod.ext e1 (by rw [e2, ← h]; ring)⟩
    have p1 := mul_nonneg b0 (sub_pos.2 h).le
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le
    refine .inr ⟨e1, h, by linarith, by linarith, ?_⟩
    rcases hd with rfl | hd
    · exact le_max_of_le_left (by linarith)
    · unfold Six.Service.sqDist at hd
      rw [e1, e2] at hd
      have hd : q ^ 2 ≤ (β * (rowOf col Ξ i - (x i).2)) ^ 2 := by nlinarith
      exact le_max_of_le_right (by linarith [(sq_le_sq₀ hq p1).1 hd])

/-- **Every event keeps `Slack`**, as long as some follower is off its row. -/
theorem Slack.evt (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hq : 0 ≤ q) (hE : Evt col q x y x' y') :
    Slack col x' y' Ξ l c := by
  rcases hE with ⟨h1, h2⟩ | ⟨i, β, b0, b1, hi, hne, hy⟩ | ⟨i, hx, hy, hne, Q, σ, s, hQ, hs, hz⟩
  · rw [h1, h2]; exact hS
  · rw [hy]
    have stay : y i = x i → Slack col x' y Ξ l c := fun h => by
      have : x' = x := by
        funext j
        by_cases hj : j = i
        · rw [hj, hi, h, mix_self]
        · exact hne j hj
      rw [this]; exact hS
    by_cases hil : i = l
    · exact stay (by rw [hil]; exact hS.rest)
    rcases hS.foll i hil with ⟨-, h⟩ | h
    · exact stay h
    have e1 : (x' i).1 = (x i).1 := by rw [hi, part_fst, h.fst]; ring
    have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi, part_snd]
    have c1 : ∀ j, (x' j).1 = (x j).1 := fun j => by
      by_cases hj : j = i
      · rw [hj, e1]
      · rw [hne j hj]
    have xl : x' l = x l := hne l (Ne.symm hil)
    refine ⟨hS.ne, by rw [xl]; exact hS.lead, by rw [xl]; exact hS.rest, fun f hf => ?_⟩
    by_cases hfi : f = i
    · subst hfi
      by_cases hr : (x' f).2 = rowOf col Ξ f
      · refine .inl ⟨hr, Prod.ext (by rw [e1]; exact h.fst) ?_⟩
        rw [e2] at hr ⊢
        have n1 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xhi).le
        have n2 := mul_nonneg b0 (sub_nonneg.2 h.yhi)
        have n3 : (1 - β) * (rowOf col Ξ f - (x f).2) = 0 := le_antisymm (by linarith) n1
        have n4 := (mul_eq_zero.1 n3).resolve_right (sub_pos.2 h.xhi).ne'
        have : β = 1 := by linarith
        rw [this]; ring
      · refine .inr ⟨h.col_eq, fun g hg hcg => by rw [c1, c1]; exact h.near g hg hcg, by rw [c1]; exact h.fst, ?_,
          lt_of_le_of_ne ?_ hr, h.ylo, h.yhi⟩ <;> rw [e2]
        · rcases b0.eq_or_lt with h0 | h0
          · rw [← h0]; linarith [h.xlo]
          · have := mul_pos h0 (sub_pos.2 h.ylo)
            have := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xlo).le
            linarith
        · have := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xhi).le
          have := mul_nonneg b0 (sub_nonneg.2 h.yhi)
          linarith
    · have xf := hne f hfi
      rcases hS.foll f hf with ⟨a1, a2⟩ | h'
      · exact .inl ⟨by rw [xf]; exact a1, by rw [xf]; exact a2⟩
      · exact .inr ⟨h'.col_eq, fun g hg hcg => by rw [c1, c1]; exact h'.near g hg hcg, by rw [c1]; exact h'.fst, by rw [xf]; exact h'.xlo,
          by rw [xf]; exact h'.xhi, h'.ylo, h'.yhi⟩
  · rw [hx]
    by_cases hil : i = l
    · subst hil
      refine ⟨hS.ne, hS.lead, hS.leader ho (by omega) hc hl htw hoff h3 hQ hs hz, fun f hf => ?_⟩
      rw [hne f hf]; exact hS.foll f hf
    · refine ⟨hS.ne, hS.lead, by rw [hne l (Ne.symm hil)]; exact hS.rest, fun f hf => ?_⟩
      by_cases hfi : f = i
      · subst hfi
        rcases hS.look ho hn hle hc hl htw hoff h3 hq hf hQ hs hz with h | ⟨a1, a2, a3, a4, -⟩
        · exact .inl h
        · have h := hS.slight hf a2.ne
          exact .inr ⟨h.col_eq, h.near, a1, h.xlo, h.xhi, by linarith [h.xlo], a4⟩
      · rw [hne f hfi]; exact hS.foll f hf

/-! ## What a last view of the leader says -/

/-- **The nearest followers fit** the end of the start under `Z`.  Either none has an old target, and one exactly `1/4` below its row has the
leader's colour; or, with old targets, those that do not rest on their rows have the leader's colour and targets at most `1/4` below; or
they have other colours, are off their rows already, and have targets less than `1/4` below. -/
def Fit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Z : ℝ) (l : Fin n) : Prop :=
  (∀ f, f ≠ l → |(x f).1| = 1 → y f = x f ∧ ((x f).2 = rowOf col Z f - 1 / 4 → col f = col l)) ∨
  (∀ f, f ≠ l → |(x f).1| = 1 → (x f).2 = rowOf col Z f ∧ y f = x f ∨ col f = col l ∧ rowOf col Z f - 1 / 4 ≤ (y f).2) ∨
  ∀ f, f ≠ l → |(x f).1| = 1 → (x f).2 = rowOf col Z f ∧ y f = x f ∨
    (x f).2 ≠ rowOf col Z f ∧ col f ≠ col l ∧ rowOf col Z f - 1 / 4 < (y f).2

/-- **A last view of the leader in the second phase**: the leader is on `(0, Z)`, the followers at distance at least 2 rest on their rows
under `Z`, the nearest ones are at most `1/4` below, and those that are off have one colour. -/
theorem view_rows (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hV : LastView col x l) : x l = (0, Z) ∧
      (∀ f, f ≠ l → 1 ≤ |(x f).1| ∧ (y f).2 ≤ (x f).2 ∧ rowOf col Z f - 1 / 4 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Z f ∧
        (|(x f).1| = 1 ∨ (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f)) ∧
      ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col Z f → (x g).2 ≠ rowOf col Z g → col g = col f := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  set G := geo ho hn col hle with hG
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have dist : ∀ f (h : f ≠ l), |(x f).1| = |G.u ⟨f, h⟩| := fun f h => col_dist ho hn col hle hc (inn f h) h
  obtain ⟨hv0, ⟨-, v, S, Ξ, hV, hF1, hF2⟩ | ⟨hi, -⟩⟩ := hV
  swap
  · exact absurd hl.2 (hi 0 hb)
  have x0 : (x l).1 = 0 := hv0 0 l hl
  have ne_0 : ∀ {u : ℝ}, Foll n u → u ≠ 0 := fun hu e' => hu 0 hb (by rw [e']; unfold Near; norm_num)
  have mem : ∀ g, g ≠ l → (((x g).1, (x g).2 - v), col g) ∈ S := fun g hg => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hg] at h1
  have offv : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = (x g).2 - rowOf col (Ξ + v) g := fun g => by
    show (x g).2 - v - (Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2)) = (x g).2 - (Ξ + v - ((rk (palette col) (col g) : ℕ) + 1 / 2))
    ring
  have F0 : ∀ g, g ≠ l → |(x g).2 - rowOf col (Ξ + v) g| ≤ 1 / 4 := fun g hg => by
    have := (hF1 _ (mem g hg) (foll_of (inn g hg))).1
    rwa [offv] at this
  have F1 : ∀ g, g ≠ l → (x g).2 ≠ rowOf col (Ξ + v) g → (x g).2 < rowOf col (Ξ + v) g ∧
      ∀ f, f ≠ l → col f = col g → |(x g).1| ≤ |(x f).1| := fun g hg h => by
    obtain ⟨-, ⟨b, -, -, -, -, hb', hcl, hsg⟩, -⟩ := (hF1 _ (mem g hg) (foll_of (inn g hg))).2 (by rw [offv]; exact sub_ne_zero.2 h)
    obtain rfl := (base_odd ho).1 hb'
    refine ⟨?_, fun f hf hcf => ?_⟩
    · rcases hsg with ⟨h, -⟩ | ⟨-, h⟩
      · rw [offv] at h; linarith
      · exact absurd (own_zero _) h
    · have := hcl _ (mem f hf) (foll_of (inn f hf)) hcf
      have : |(x g).1 - 0| ≤ |(x f).1 - 0| := this
      rwa [sub_zero, sub_zero] at this
  have F2 : ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col (Ξ + v) f → (x g).2 ≠ rowOf col (Ξ + v) g → col g = col f := fun f g hf hg h h' =>
    ((hF1 _ (mem f hf) (foll_of (inn f hf))).2 (by rw [offv]; exact sub_ne_zero.2 h)).1 _ (mem g hg) (foll_of (inn g hg))
      (by rw [offv]; exact sub_ne_zero.2 h')
  have rows : ∀ g, rowOf col Z g - rowOf col (Ξ + v) g = Z - (Ξ + v) := fun g => by unfold rowOf row; ring
  -- the height that is read
  have hZ : Ξ + v = Z := by
    by_contra hne
    obtain ⟨⟨f, hf⟩, -, f2⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
    obtain ⟨⟨g, hg⟩, -, g1⟩ := G.ex 1 (.inl rfl) 1 (.inl rfl)
    have xf : (x f).2 = rowOf col Z f := h2.1 ⟨f, hf⟩ f2
    have xg : (x g).2 ≤ rowOf col Z g := h2.2.1 ⟨g, hg⟩ g1
    have rf := rows f
    have rg := rows g
    have nf : (x f).2 ≠ rowOf col (Ξ + v) f := fun h => hne (by linarith)
    have lf := (F1 f hf nf).1
    have ng : (x g).2 ≠ rowOf col (Ξ + v) g := ne_of_lt (by linarith)
    have := (F1 f hf nf).2 g hg (F2 f g hf hg nf ng)
    rw [dist f hf, dist g hg, f2, g1] at this
    norm_num at this
  rw [hZ] at F0 F1 F2
  have le_row : ∀ f, f ≠ l → (x f).2 ≤ rowOf col Z f := fun f hf => by
    by_cases h : (x f).2 = rowOf col Z f
    · exact h.le
    · exact (F1 f hf h).1.le
  -- the leader
  have hp : (x l).2 = Z := by
    rcases h2.2.2 with ⟨g, a, a', -, -, -, ⟨r1, r2⟩, -⟩ | ⟨a, -, t, -, ⟨h, -⟩ | ⟨-, -, -, h, -⟩⟩
    · have hA := (G.pos g (G.r g) (G.rank g).1 (G.rank g).2).1
      have hsg : G.sg g ≠ 0 := by rcases G.side g with h | h <;> rw [h] <;> norm_num
      rw [x0] at r1
      have := (mul_eq_zero.1 r1.symm).resolve_right (mul_ne_zero hsg hA.ne')
      rw [r2, this]; ring
    · rw [x0, mul_zero] at h; norm_num at h
    · refine le_antisymm ?_ (h x0)
      obtain ⟨cl, hcl, -⟩ := hV.all l
      have onc : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
        obtain ⟨j, h1, -⟩ := hV.back q hq
        have hj : j ≠ l := by
          rintro rfl
          exact ne_0 hf (by rw [h1]; exact x0)
        rw [h1]; exact onCol_of h5 hc (inn j hj)
      have low : (x l).2 - v ≤ Ξ := by
        rcases hF2 0 hb _ hcl hl.2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨-, h | ⟨-, -, -, h⟩⟩
        · have h : (x l).2 - v = Ξ - ((rk (palette col) cl : ℕ) + 1 / 2) := h
          have : (0 : ℝ) ≤ (rk (palette col) cl : ℕ) := Nat.cast_nonneg _
          linarith
        · exact (congrArg Prod.snd h : (x l).2 - v = Ξ).le
        · exact h
        · exact (reach_mid ho hV.pal onc h x0 : (x l).2 - v = Ξ).le
        · exact h
      linarith
  refine ⟨Prod.ext x0 hp, fun f hf => ?_, F2⟩
  have b1 : (y f).2 ≤ (x f).2 := hB.yx ⟨f, hf⟩
  have b2 := (abs_le.1 (F0 f hf)).1
  have b3 := le_row f hf
  have far : 2 ≤ |G.u ⟨f, hf⟩| → (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f := fun h => by
    have : rowOf col Z f ≤ (y f).2 := hB.tgt ⟨f, hf⟩ h
    exact ⟨by linarith, by linarith⟩
  rw [dist f hf]
  refine ⟨?_, b1, by linarith, b3, ?_⟩
  · rcases G.cols ⟨f, hf⟩ with h | h | h <;> linarith
  · rcases G.cols ⟨f, hf⟩ with h | h | h
    · exact .inl h
    · exact .inr (far h.ge)
    · exact .inr (far (by linarith))

/-- **The link**: after such a view the state is in order, or `Slack`, if the nearest followers fit. -/
theorem view_link (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Z)) (hy : y l = x l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hcol : ∀ f, f ≠ l → (y f).1 = (x f).1)
    (h1 : ∀ f, f ≠ l → 1 ≤ |(x f).1| ∧ (y f).2 ≤ (x f).2 ∧ rowOf col Z f - 1 / 4 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Z f ∧
        (|(x f).1| = 1 ∨ (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f))
    (h2 : ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col Z f → (x g).2 ≠ rowOf col Z g → col g = col f) (hF : Fit col x y Z l) :
    (InOrder col x y Z ∧ ∀ f, f ≠ l → rowOf col Z f - 1 / 4 ≤ (y f).2) ∨ ∃ c, Slack col x y Z l c := by
  have near : ∀ f, f ≠ l → |(x f).1| = 1 → ∀ g, g ≠ l → |(x f).1| ≤ |(x g).1| := fun f _ hf g hg => by rw [hf]; exact (h1 g hg).1
  have rest : ∀ f, f ≠ l → (x f).2 = rowOf col Z f → (y f).2 = rowOf col Z f → y f = x f := fun f hf a b =>
    Prod.ext (hcol f hf) (b.trans a.symm)
  have hF' : (∀ f, f ≠ l → |(x f).1| = 1 → (x f).2 = rowOf col Z f ∧ y f = x f ∨ col f = col l ∧ rowOf col Z f - 1 / 4 ≤ (y f).2) ∨
      ∀ f, f ≠ l → |(x f).1| = 1 → (x f).2 = rowOf col Z f ∧ y f = x f ∨
        (x f).2 ≠ rowOf col Z f ∧ col f ≠ col l ∧ rowOf col Z f - 1 / 4 < (y f).2 := by
    rcases hF with hF | hF
    swap
    · exact hF
    by_cases h : ∃ g, g ≠ l ∧ (x g).2 ≠ rowOf col Z g ∧ col g ≠ col l
    · obtain ⟨g, g1, g2, g3⟩ := h
      refine .inr fun f hf hf1 => ?_
      obtain ⟨a1, a2⟩ := hF f hf hf1
      by_cases hr : (x f).2 = rowOf col Z f
      · exact .inl ⟨hr, a1⟩
      · have hcf : col f ≠ col l := by rw [h2 g f g1 hf g2 hr]; exact g3
        refine .inr ⟨hr, hcf, ?_⟩
        rw [a1]
        exact lt_of_le_of_ne (h1 f hf).2.2.1 fun h => hcf (a2 h.symm)
    · push Not at h
      refine .inl fun f hf hf1 => ?_
      obtain ⟨a1, -⟩ := hF f hf hf1
      by_cases hr : (x f).2 = rowOf col Z f
      · exact .inl ⟨hr, a1⟩
      · exact .inr ⟨h f hf hr, by rw [a1]; exact (h1 f hf).2.2.1⟩
  have inord : (∀ f, f ≠ l → |(x f).1| = 1 → (x f).2 = rowOf col Z f ∧ y f = x f ∨ col f = col l ∧ rowOf col Z f - 1 / 4 ≤ (y f).2) →
      InOrder col x y Z ∧ ∀ f, f ≠ l → rowOf col Z f - 1 / 4 ≤ (y f).2 := fun hF => by
    refine ⟨order_low ho hn hc hl hx hy (htw l) fun f hf => ⟨hcol f hf, ?_⟩, fun f hf => ?_⟩ <;> obtain ⟨-, a2, a3, a4, a5⟩ := h1 f hf <;>
      rcases a5 with a5 | a5
    · rcases hF f hf a5 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact .inl ⟨b1, by rw [b2]; exact b1⟩
      · exact .inr ⟨b1, fun g hg _ => near f hf a5 g hg, b2, a2, a4⟩
    · exact .inl a5
    · rcases hF f hf a5 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rw [b2, b1]; linarith
      · exact b2
    · rw [a5.2]; linarith
  rcases hF' with hF | hF
  · exact .inl (inord hF)
  by_cases h : ∃ g, g ≠ l ∧ (x g).2 ≠ rowOf col Z g
  · obtain ⟨g, g1, g2⟩ := h
    have gn : |(x g).1| = 1 := (h1 g g1).2.2.2.2.resolve_right fun h => g2 h.1
    have gc : col g ≠ col l := ((hF g g1 gn).resolve_left fun h => g2 h.1).2.1
    refine .inr ⟨col g, gc, hx, hy, fun f hf => ?_⟩
    obtain ⟨-, a2, a3, a4, a5⟩ := h1 f hf
    rcases a5 with a5 | ⟨a5, a6⟩
    · rcases hF f hf a5 with b | ⟨b1, b2, b3⟩
      · exact .inl b
      · exact .inr ⟨h2 g f g1 hf g2 b1, fun k hk _ => near f hf a5 k hk, hcol f hf, by linarith, lt_of_le_of_ne a4 b1, b3, a2.trans a4⟩
    · exact .inl ⟨a5, rest f hf a5 a6⟩
  · push Not at h
    exact .inl (inord fun f hf hf1 => (hF f hf hf1).imp id fun b => absurd (h f hf) b.1)

end grid

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ Z : ℝ} {s t a T N : ℕ}

/-- **From `Slack` to the end of the service**: within `N` epochs all robots rest, the leader on `(0, Ξ)` and the followers on their rows, if
`N` least moves make `1/4`. -/
theorem slack_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) {l : Fin w.1.n} {k : Fin w.1.m} (hl : Leads (placesAt r α c s) 0 l)
    (hS : Slack w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ l k)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l)
    (hN : 1 / 4 ≤ N * (δ / α)) (hT : r.EpochsBetween N s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ EndedAt r α c Ξ u := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  have hle : ((e l : ℕ) : ℝ) = half w.1.n := by linarith [((lead_iff h5 (hc s le_rfl)).1 hl).2]
  have hL : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead h5 (hc s le_rfl) (hc t ht) hl
  have sT : s ≤ T := epochs_le hT
  have ended : ∀ t ≥ s, Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k →
      (∀ f, f ≠ l → (placesAt r α c t f).2 = rowOf w.1.col Ξ f) → EndedAt r α c Ξ t := fun t ht hS h => by
    refine ⟨fun l' hl' => by rw [lead_one h5 (hc t ht) hl' (hL t ht)]; exact hS.lead,
      fun f hf => h f ((inner_ne ho h5 (hc t ht) (hL t ht)).1 hf), funext fun f => ?_⟩
    by_cases hf : f = l
    · rw [hf]; exact hS.rest
    · rcases hS.foll f hf with h' | h'
      · exact h'.2
      · exact absurd (h f hf) h'.xhi.ne
  by_contra hno
  push Not at hno
  have off : ∀ t, s ≤ t → t ≤ T → Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k →
      ∃ o, o ≠ l ∧ (placesAt r α c t o).2 ≠ rowOf w.1.col Ξ o := fun t h1 h2 hS => by
    by_contra h
    push Not at h
    exact hno t h1 h2 (ended t h1 hS h)
  have hE : ∀ t ≥ s, Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) :=
    fun t ht => (unit_event hδ hr h5 h2 (fr t ht)).2.1
  have key : ∀ t ≥ s, t ≤ T → Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hS
    | succ t ht ih =>
      intro h
      have hS := ih (by omega)
      exact hS.evt ho hn hle (hc t ht) (hL t ht) w.2.2.2 (off t ht (by omega) hS) h3 hq (hE t ht)
  refine hno T sT le_rfl (ended T sT (key T sT le_rfl) fun f hf => ?_)
  have look : ∀ t, s ≤ t → t ≤ T → ∀ {Q : GridView w.1.m} {σ : ℝ} {s' : ℝ × ℝ},
      Sight (lower (placesAt r α c t f).2 (placesAt r α c t)) w.1.col f Q → GridStep σ w.1.n (palette w.1.col) Q (placesAt r α c t f).1 s' →
      Toward (δ / α) (placesAt r α c t f) (aimsAt r α c (t + 1) f) s' → _ := fun t h1 h4 {Q σ s'} hQ hs hz =>
    (key t h1 h4).look ho hn hle (hc t h1) (hL t h1) w.2.2.2 (off t h1 h4 (key t h1 h4)) h3 hq hf hQ hs hz
  have fall := epochs_falls (r := r) (i := f) hq (X := fun t => rowOf w.1.col Ξ f - (placesAt r α c t f).2)
    (Y := fun t => rowOf w.1.col Ξ f - (aimsAt r α c t f).2) N hT (fun t h1 h4 => by
      show rowOf w.1.col Ξ f - (aimsAt r α c (t + 1) f).2 ≤ rowOf w.1.col Ξ f - (aimsAt r α c t f).2 ∧
        rowOf w.1.col Ξ f - (placesAt r α c (t + 1) f).2 ≤
          max (rowOf w.1.col Ξ f - (placesAt r α c t f).2) (rowOf w.1.col Ξ f - (aimsAt r α c t f).2)
      rcases hE t h1 with ⟨a1, a2⟩ | ⟨i, β, b0, b1, hi, hne, a2⟩ | ⟨i, a1, hy, hne, Q, σ, s', hQ, hs, hz⟩
      · rw [a1, a2]; exact ⟨le_rfl, le_max_left _ _⟩
      · rw [a2]
        refine ⟨le_rfl, ?_⟩
        by_cases hfi : f = i
        · subst hfi
          have := part_le_max (a := rowOf w.1.col Ξ f - (placesAt r α c t f).2) (b := rowOf w.1.col Ξ f - (aimsAt r α c t f).2) b0 b1
          rw [hi, part_snd]
          linarith
        · rw [hne f hfi]; exact le_max_left _ _
      · rw [a1]
        refine ⟨?_, le_max_left _ _⟩
        by_cases hfi : f = i
        · subst hfi
          rcases look t h1 h4.le hQ hs hz with ⟨-, h⟩ | ⟨-, -, h, -⟩
          · rw [h, hy]
          · rw [hy]; linarith
        · rw [hne f hfi]) (fun t h1 h4 => ⟨fun hk => by
      obtain ⟨-, -, -, Q, σ, s', hQ, hs, hz⟩ := (unit_event hδ hr h5 h2 (fr t h1)).2.2 f hk
      rcases look t h1 h4.le hQ hs hz with ⟨h, h'⟩ | ⟨-, -, -, -, h⟩
      · show rowOf w.1.col Ξ f - (aimsAt r α c (t + 1) f).2 ≤ _
        rw [h', h, sub_self]; exact le_max_left _ _
      · exact h, fun hk => by
      show rowOf w.1.col Ξ f - (placesAt r α c (t + 1) f).2 = _
      rw [completes_aims (α := α) (c := c) hk]⟩)
  have bd := hS.bound hf
  have bd' : rowOf w.1.col Ξ f - 1 / 4 ≤ (aimsAt r α c s f).2 := by
    rcases hS.foll f hf with ⟨h, h'⟩ | h
    · rw [h']; exact bd.1.le
    · exact h.ylo.le
  have hm : max (rowOf w.1.col Ξ f - (placesAt r α c s f).2) (rowOf w.1.col Ξ f - (aimsAt r α c s f).2) ≤ 1 / 4 :=
    max_le (by linarith [bd.1]) (by linarith)
  have hX : rowOf w.1.col Ξ f - (placesAt r α c T f).2 ≤ 0 :=
    (le_max_left _ _).trans (fall.trans (max_le le_rfl (by linarith)))
  exact le_antisymm ((key T sT le_rfl).bound hf).2 (by linarith)

/-- **After a call of a follower at distance at least 3 the second phase holds** while `Quiet`, as in the proof of
`SevenHeightFinal.far_call_fixes`, whose statement does not give it. -/
theorem run_two (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : SevenHeightFinal.Quiet r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n) (Z : ℝ),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l) ∧
      ∀ t ≥ a, SevenHeightFinal.Quiet r α c s t → (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
          (placesAt r α c t l) (aimsAt r α c t l) ∧
        (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 a ha (hO.sub (Nat.le_succ a))
  have two : (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) := by
    obtain ⟨hc, hl, hE⟩ := h1 a ha
    obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
    refine h.2.resolve_left fun h1 => ?_
    obtain ⟨g, hg, hg2, hg3⟩ := hC
    have hne := (inner_ne ho h5 hc hl).1 hg
    have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
      rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
      rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
    rcases hg3 with hg3 | hg3
    · exact absurd (h1.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
    · exact hF g (fun h => hg3 (by rw [h])) (SevenHeightFinal.one_far ho hn hle hc hl hW hq h.1 h1 hE hne hu hg3)
  refine ⟨e, l, hle, Z, fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h, two⟩
  | succ t ht ih =>
    intro hO'
    obtain ⟨i1, i2⟩ := ih (hO'.sub (Nat.le_succ t))
    obtain ⟨hc, hl, hE⟩ := h1 t (ha.trans ht)
    obtain ⟨hW, hF⟩ := hO' t (ha.trans ht) (Nat.lt_succ_self t)
    rcases SevenHeightFinal.evt_step ho hn hle hc h2 w.2.2.2 hl hW hq i1 hE with ⟨Z', -, a1, a2⟩ | ⟨-, i, hL, -, hne, -⟩
    · obtain ⟨rfl, a3⟩ := a2 i2
      exact ⟨a1, a3⟩
    · exact absurd hL (hF i hne)

/-- A state in order with the leader on `(0, Z)` and all followers near their rows is the end of the start near the row `ρ`. -/
theorem done_of (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt t) (aimAt r t))
    {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hc : Cells (placesAt r α c t) e) (hl : Leads (placesAt r α c t) 0 l)
    (hZ : ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) (hx : placesAt r α c t l = (0, Z)) (hy : aimsAt r α c t l = placesAt r α c t l)
    (hf : ∀ f, f ≠ l → rowOf w.1.col Z f - 1 / 4 ≤ (aimsAt r α c t f).2 ∧ (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 ∧
      (placesAt r α c t f).2 ≤ rowOf w.1.col Z f) (hO : InOrder w.1.col (placesAt r α c t) (aimsAt r α c t) Z) :
    SevenSideEnds.Done r α c ρ t := by
  refine ⟨.inl ((Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨hFr, fun b l' hl' => ?_, Z, hO⟩), SevenRow.close_of fun i => ?_⟩
  · have hl' : Leads (placesAt r α c t) b l' := hl'
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl]
    show Near (placesAt r α c t l).1 0
    rw [hx]; unfold Near; norm_num
  · have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    by_cases hi : i = l
    · rw [hi, hy, hx]
      exact ⟨by show _ ≤ Z; linarith [hZ.1], le_rfl, hZ.2⟩
    · obtain ⟨a1, a2, a3⟩ := hf i hi
      have b1 := rowOf_le w.1.col Z i
      have b2 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      have b3 : rowOf w.1.col Z i = Z - ((rk (palette w.1.col) (w.1.col i) : ℕ) + 1 / 2) := rfl
      exact ⟨by linarith [hZ.1], a2, by linarith [hZ.2]⟩

/-- **The end of the start after a last view of the resting leader**, for odd `n ≥ 7`.  Hypotheses about the run: `Dropped` at `s`; no complete
break and no new target by a last view up to `t` (`Quiet`); a call of a follower at distance at least 3 at `a`; at `t` the leader rests and
has a last view; two followers have its colour.  Then there is a height `Z`, fixed at `t`, such that, if the nearest followers fit at `t`, the
start is over within `N` epochs, in a state in order under `Z`, and after them the height `Z` is kept for ever. -/
theorem last_view_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) l)
    (hy : aimsAt r α c t l = placesAt r α c t l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧ (Fit w.1.col (placesAt r α c t) (aimsAt r α c t) Z l →
      ∀ N T : ℕ, 1 / 4 ≤ N * (δ / α) → r.EpochsBetween N t T →
        (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
        ∀ t' ≥ T, Kept r α c Z t') := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_two hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hInv, hTwo⟩ := hI t hat.le hO
  have fr : ∀ u ≥ s, Framed α c (r.posAt u) (aimAt r u) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  have hB := hInv.1
  obtain ⟨hx, hrows, hone⟩ := view_rows ho hn hle hc hl hB hTwo hV
  refine ⟨Z, fixed_of ho hn hle hc hl hInv hTwo, hx, fun hF N T hN hT => ?_⟩
  have near : ∀ u ≥ t, placesAt r α c u l = (0, Z) → ∀ l', Leads (placesAt r α c u) 0 l' → Near (placesAt r α c u l').1 0 :=
    fun u hu hx l' hl'' => by
      rw [lead_one h5 (hcl u (hst.trans hu)).1 hl'' (hcl u (hst.trans hu)).2, hx]; unfold Near; norm_num
  have fin : ∀ u ≥ t, u ≤ T → placesAt r α c u l = (0, Z) → aimsAt r α c u l = placesAt r α c u l →
      (∀ f, f ≠ l → rowOf w.1.col Z f - 1 / 4 ≤ (aimsAt r α c u f).2 ∧ (aimsAt r α c u f).2 ≤ (placesAt r α c u f).2 ∧
        (placesAt r α c u f).2 ≤ rowOf w.1.col Z f) → InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z →
      (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
        ∀ t' ≥ T, Kept r α c Z t' := fun u hu huT hx hy hf hO =>
    ⟨⟨u, hu, huT, done_of ho h5 h2 (fr u (hst.trans hu)) (hcl u (hst.trans hu)).1 (hcl u (hst.trans hu)).2 ⟨hB.low, hB.high⟩ hx hy hf hO, hO⟩,
      fun t' ht' => (order_run hδ hr ho h5 h2 (fr u (hst.trans hu)) (near u hu hx) hO (huT.trans ht')).2⟩
  have hcol : ∀ f, f ≠ l → (aimsAt r α c t f).1 = (placesAt r α c t f).1 := fun f hf => by
    obtain ⟨-, e', he⟩ := id (fr t hst)
    have hin : Inner w.1.n (placesAt r α c t f).1 := (inner_ne ho h5 hc hl).2 hf
    have h1 : FCol w.1.n (e' f) (placesAt r α c t f).1 := (he f).1
    have h2 : FCol w.1.n (e' f) (aimsAt r α c t f).1 := (he f).2
    rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact absurd b2 (hin _ b1)
    · rcases h2 with ⟨d1, -⟩ | ⟨-, d2⟩
      · exact absurd d1 b1
      · exact d2.trans b2.symm
  rcases view_link ho h5 hc hl hx hy w.2.2.2 hcol hrows hone hF with ⟨h, h'⟩ | ⟨k, hS⟩
  · exact fin t le_rfl (epochs_le hT) hx hy (fun f hf => ⟨h' f hf, (hrows f hf).2.1, (hrows f hf).2.2.2.1⟩) h
  · obtain ⟨u, hu, huT, hE⟩ := slack_ends hδ hr ho hn h2 (fr t hst) hl hS h3 hN hT
    obtain ⟨hcu, hlu⟩ := hcl u (hst.trans hu)
    obtain ⟨e1, e2, e4⟩ := hE
    have e2 : ∀ f, f ≠ l → (placesAt r α c u f).2 = rowOf w.1.col Z f := fun f hf => e2 f ((inner_ne ho h5 hcu hlu).2 hf)
    refine fin u hu huT (e1 l hlu) (by rw [e4]) (fun f hf => ?_) ?_
    · rw [e4, e2 f hf]; exact ⟨by linarith, le_rfl, le_rfl⟩
    · rw [e4]
      exact order_rest ho h5 hcu hlu (e1 l hlu) (w.2.2.2 l) fun f hf => .inl (e2 f hf)

/-- **The same with the number of epochs of the start**: `30 * epochs δ w` epochs are enough if the frame is not too wide. -/
theorem last_view_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) l)
    (hy : aimsAt r α c t l = placesAt r α c t l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧ (Fit w.1.col (placesAt r α c t) (aimsAt r α c t) Z l →
      ∀ T, r.EpochsBetween (30 * epochs δ w.1) t T →
        (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
        ∀ t' ≥ T, Kept r α c Z t') := by
  obtain ⟨Z, h1, h4, h⟩ := last_view_ends hδ hr ho hn h2 hFr hD ha hC hat hO hl hV hy h3
  refine ⟨Z, h1, h4, fun hF T hT => h hF _ T ?_ hT⟩
  have hB := (SevenRowRest.budget hδ hFr.1 (by omega) hsp).2
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) (30 * epochs δ w.1))
  linarith

end SevenAfterFinal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
