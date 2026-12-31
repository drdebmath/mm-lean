module

public import MobilityMatters.Survey.Separation.Async.SevenFollowerView
public import MobilityMatters.Survey.Separation.Async.SevenHeightBreak

@[expose] public section

/-!
# Seventh revision for `separation/async`: the first last view with a pending target of the leader (odd `n ≥ 7`)

Hub task 7310, continues task 7276 (`Async/SevenFollowerView.lean`), items 1 and 2 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own
revised program**, the seventh revision (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is
right or wrong.  No survey row is booked.

The setting is that of `SevenFollowerView`: a follower at distance at least 3 was called (the second phase, with the fixed height `Z`), and
some robot `i`, the leader or a follower, at home or not, has the first last view.  Then the leader is on `(0, Z)`.  Heights are in units of
the spacing, `κ` is the number of colours.

**The answer** (`pending_view_ends`).

1. **Which targets.**  The leader rests, or its target is `(τ, Z)` with `0 < |τ| ≤ 1/2`: beside the middle column at the same height.  It is
   never on its way to the ray of a signal.  If the target is pending, some follower is below its right row, or `i` itself has a target above
   its right row.
2. **What follows a pending target.**  The start ends in a complete break that is settled, within `2 + 2 N` epochs, where
   `3 κ + 4 ≤ N min (δ/α, 1/10)`; `N = 40 * epochs` is enough (`pending_enough`).  Later last views on the way do no harm.
3. **A viewer not at home.**  If the leader looks at the very time of that view, the first step of `lost_break` leads to the same way, and the
   start ends in the same manner, counted from the next time.

**Hypotheses, not proved**: `Dropped` at the start; `FarCall`; that a robot has a last view, and `Open` up to it (no complete break and no view
of the final phase before it, so it is literally the first one); in 3 also that the leader looks at that time.  Nothing here says that a run
from a frame reaches them, one by one or together.

| source | Lean | status |
|---|---|---|
| ours: a leader on its way out to the signal for `g` finds no low target of `g` | `SevenPendingView.Fresh`, `ordered_next`, `run_ordered` | PROVED for odd `n ≥ 7`, under `Dropped`, `Open`, `FarCall` |
| ours, on p. 188, final phase: the leader's place and target at the first last view | `SevenPendingView.last_state` | PROVED (same) |
| ours: the state `Way` after the move is kept by every event, last views included, until a break is complete | `SevenPendingView.way_next` | PROVED for odd `n ≥ 7` |
| ours: a complete break on this way is settled | `SevenPendingView.way_settled` | PROVED (same) |
| ours: from `Way` the start ends within `2 + 2 N` epochs | `SevenPendingView.way_over` | PROVED (also: a frame, the bound on `N`) |
| ours: items 1 to 3 above | `SevenPendingView.pending_view_ends` | PROVED under `Dropped`, `Open`, `FarCall`, a last view; item 3 also: the leader looks then. **VACUOUS**: these exclude a last view (`SevenRestingView.open_no_last`) |
| ours: `N = 40 * epochs` is enough | `SevenPendingView.pending_enough` | PROVED (also: the width bound of `SevenRowRest.budget`) |
| ours: a run from a frame reaches a pending target sideways at such a view | none | NOT STATED, open; the search found none |
| ours: every first last view leads to the end of the start | none | NOT STATED, open |

## The proof

* **No signal.**  In the second phase a follower at distance at least 3 that was called before is on its row or lower, or the leader rests at
  its signal point; so the leader does not set out to it again.  This is the invariant `Fresh`: if the leader is on its way out on the ray to
  `g`, the target of `g` is at least `ρ - 1/10`.  At a last view the leader is on the middle column and all followers are at least `3/2` below
  `Z`, which contradicts it.  So the target is sideways, or the leader rests.
* **The way.**  Off the middle column no view is sound (`way_dark`), so the followers come to rest where they are; before that, on the middle
  column, a look of a follower reads the height `Z` and keeps the bounds (`column_look`).
* **The end.**  After one epoch the leader is off the middle column for good, after one more the followers rest; then `N` epochs bring the
  leader `2 κ + 2` below them and `N` more to `2/5`.  This follows `SevenHeightBreak.still_ends`, which is not edited; that theorem asks for a
  run without last views.

## The search that came first

Own random walks with the literal rules in exact arithmetic (cyclotomic field; states with too large numbers are thrown), about 11
CPU-minutes; random, so not complete.

* **From an idle level row** (a run from a frame has this start), `n = 7`, two colours: 273 walks, 253 first last views, 4 of them with a
  pending target of the leader, all in the first phase and in a state already clean.  None was sideways in the second phase.
* **Planted** targets sideways, which say nothing about what a run reaches: 1373 (`n = 7`, two colours), 490 (`n = 9`, two colours) and 443
  (`n = 7`, three colours) walks, all ended in a complete break within 3 epochs; 3757, 2087 and 3295 were thrown.
* **Control**: the homecoming of task 7160 (`n = 6`) was met by the same code 1030 times.

The theorems do not use the search.

## What is left (a flat list)

1. Whether a run from a frame reaches a pending target sideways, or a viewer not at home, at the first last view of the second phase.
2. The viewer is not at home, the leader rests, and another robot acts before the leader looks.
3. Nearest followers that do not `Fit` (`Async/SevenQuarterOther.lean`) with a resting leader, and a first last view in the first phase.
4. `ColumnFixed` for odd `n ≥ 7`.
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

namespace SevenPendingView

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event robot_event Toward completes_aims epochs_falls
  part_le_max Looking)
open SevenRow (offs_mid abs_mix toward_side break_dest)
open SevenRowRest (cells_run Dropped leader_breaks image_places)
open SevenSideEnds (foll_of onCol_of own_zero)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead view_gate Lit)
open SevenColumnHeight (Evt Team' geo hts col_dist FixedAt FarCall fixed_of lead_breaks Geo Mix FinX Open lead_event foll_event)
open SevenHeightFinal (LastView)
open SevenHeightLoss
open SevenHeightBreak (dark_stays Sec Away good_next good_look away_next floor_next look_sign)
open SevenAfterFinal
open SevenFollowerView

section reals

variable {κ : ℕ} {Z q β : ℝ} {a z p s : ℝ × ℝ}

/-- **The leader on its way**: place `a` and target `z`, both on one side of the middle column.  Less than `2/5` off the middle column it goes
outwards at the height `Z`; else it goes down, or outwards at the height `Z`, or sideways towards `2/5` at least `2 κ + 1` below `Z`. -/
structure LeadWay (κ : ℕ) (Z : ℝ) (a z : ℝ × ℝ) : Prop where
  side : 0 ≤ a.1 * z.1
  out : z.1 ≠ 0
  near : |a.1| < 2 / 5 → a.2 = Z ∧ z.2 = Z ∧ |a.1| ≤ |z.1|
  lane : |a.1| = 2 / 5 → a.2 = Z ∨ a.2 ≤ Z - 2 * κ - 1
  top : a.2 ≤ Z
  mode : (z.1 = a.1 ∧ |a.1| ≠ 2 / 5 ∧ z.2 ≤ a.2) ∨ (z.2 = Z ∧ a.2 = Z ∧ |a.1| ≤ |z.1|) ∨
    (z.2 = a.2 ∧ a.2 ≤ Z - 2 * κ - 1 ∧ 2 / 5 ≤ |z.1| ∧ |z.1| ≤ |a.1|)

theorem LeadWay.down (h : LeadWay κ Z a z) : z.2 ≤ a.2 := by
  rcases h.mode with ⟨-, -, h⟩ | ⟨h, h', -⟩ | ⟨h, -⟩
  · exact h
  · rw [h, h']
  · exact h.le

/-- The leader moves on. -/
theorem LeadWay.go (h : LeadWay κ Z a z) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p = partWay a z β) : LeadWay κ Z p z := by
  have e1 : p.1 = a.1 + β * (z.1 - a.1) := by rw [hp, part_fst]
  have e2 : p.2 = a.2 + β * (z.2 - a.2) := by rw [hp, part_snd]
  have e3 : |p.1| = |a.1| + β * (|z.1| - |a.1|) := by rw [e1]; exact abs_mix h.side b0 b1
  have hd := mul_nonneg b0 (sub_nonneg.2 h.down)
  refine ⟨by rw [e1]; exact (SevenRow.side_mix h.side b0 b1).1, h.out, fun hp4 => ?_, fun hp4 => ?_, by linarith [h.top], ?_⟩
  · rcases h.mode with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3, m4⟩
    · have e4 : |p.1| = |a.1| := by rw [e3, m1]; ring
      obtain ⟨n1, n2, n3⟩ := h.near (e4 ▸ hp4)
      exact ⟨by rw [e2, n1, n2]; ring, n2, e4 ▸ n3⟩
    · exact ⟨by rw [e2, m1, m2]; ring, m1, by rw [e3]; linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m3)]⟩
    · have := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m4)
      linarith
  · rcases h.mode with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3, m4⟩
    · have e4 : |p.1| = |a.1| := by rw [e3, m1]; ring
      exact absurd (e4 ▸ hp4) m2
    · exact .inl (by rw [e2, m1, m2]; ring)
    · exact .inr (by rw [e2, m1]; linarith)
  · rcases h.mode with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3, m4⟩
    · have e4 : p.1 = a.1 := by rw [e1, m1]; ring
      have := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m3)
      exact .inl ⟨by rw [e4]; exact m1, by rw [e4]; exact m2, by linarith⟩
    · exact .inr (.inl ⟨m1, by rw [e2, m1, m2]; ring, by rw [e3]; linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m3)]⟩)
    · have e4 : p.2 = a.2 := by rw [e2, m1]; ring
      exact .inr (.inr ⟨by rw [e4]; exact m1, by rw [e4]; exact m2, m3, by rw [e3]; linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m4)]⟩)

/-- Off the middle column the leader stays off. -/
theorem LeadWay.off (h : LeadWay κ Z a z) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p = partWay a z β) (h0 : a.1 ≠ 0) : p.1 ≠ 0 := by
  have e3 : |p.1| = |a.1| + β * (|z.1| - |a.1|) := by rw [hp, part_fst]; exact abs_mix h.side b0 b1
  refine abs_pos.1 ?_
  rw [e3]
  have h1 := abs_pos.2 h0
  have h2 := abs_pos.2 h.out
  rcases b1.lt_or_eq with b | b
  · nlinarith [mul_pos (sub_pos.2 b) h1, mul_nonneg b0 h2.le]
  · rw [b]; linarith

end reals

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {Ξ ρ Z q σ v : ℝ}
  {Q S : GridView m} {s z : ℝ × ℝ}

/-- **The state after a pending move sideways at a last view**: the leader is on its way; all followers are between `Z - κ - 3/4` and `Z - 3/2`
and may rise; those at distance at most 2 are not above their right rows under `Z`. -/
structure Way (col : Fin n → Fin m) (Z : ℝ) (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop where
  lead : Leads x 0 l
  foll : ∀ f, f ≠ l → (Z - (palette col).card - 3 / 4 ≤ (x f).2 ∧ (x f).2 ≤ Z - 3 / 2) ∧
    (Z - (palette col).card - 3 / 4 ≤ (y f).2 ∧ (y f).2 ≤ Z - 3 / 2) ∧
    (|(x f).1| ≤ 2 → (x f).2 ≤ rowOf col Z f ∧ (y f).2 ≤ rowOf col Z f)
  way : LeadWay (palette col).card Z (x l) (y l)

/-- A pair of followers at distances 2 and 1, neither of which is `i`. -/
theorem two_near (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (i : Fin n) : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ i ∧ g ≠ i ∧ |(x f).1| = 2 ∧ |(x g).1| = 1 := by
  have h5 : 5 ≤ n := by omega
  set G := geo ho hn col hle with hG
  have pick : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ f, f ≠ i ∧ f ≠ l ∧ |(x f).1| = d := fun d hd => by
    obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) d hd
    obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) d hd
    have dist : ∀ f : Team' l, |(x f.1).1| = |G.u f| := fun f => col_dist ho hn col hle hc ((inner_ne ho h5 hc hl).2 f.2) f.2
    by_cases hfi : f.1 = i
    · refine ⟨g.1, fun h => ?_, g.2, (dist g).trans g2⟩
      have : f = g := Subtype.ext (hfi.trans h.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, hfi, f.2, (dist f).trans f2⟩
  obtain ⟨f, f1, f2, f3⟩ := pick 2 (.inr (.inl rfl))
  obtain ⟨g, g1, g2, g3⟩ := pick 1 (.inl rfl)
  exact ⟨f, g, f2, g2, f1, g1, f3, g3⟩

/-! ## The leader on the middle column -/

/-- **A sound view while the leader is on the middle column**: a follower at distance 1 or 2, not the one that looks, is on its right row. -/
theorem column_row (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (x0 : (x l).1 = 0)
    (hV : View col x i v S) (hS : Sound n (palette col) S) : ∃ f, f ≠ l ∧ f ≠ i ∧ (x f).2 = rowOf col Z f := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hl := h.lead
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have mem : ∀ g, g ≠ l → g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ S := fun g hg hgi => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hgi] at h1
  have onc : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
    obtain ⟨j, h1, -⟩ := hV.back q hq
    have hj : j ≠ l := by
      rintro rfl
      refine hf 0 hb ?_
      rw [h1]; show Near (x j).1 0; rw [x0]; unfold Near; norm_num
    rw [h1]; exact onCol_of h5 hc (inn j hj)
  obtain ⟨f, g, hf, hg, hfi, hgi, f2, g1⟩ := two_near ho hn col hle hc hl i
  have xf := ((h.foll f hf).2.2 f2.le).1
  have xg := ((h.foll g hg).2.2 (by linarith)).1
  have hrf := rowOf_le col Z f
  have hp : (x l).2 = Z := (h.way.near (by rw [x0, abs_zero]; norm_num)).1
  obtain ⟨cl, hcl, -⟩ := hV.all l
  obtain ⟨-, Ξ, hS⟩ := hS
  rcases hS with hS | hS
  · obtain ⟨-, hgood, hr⟩ := id hS
    have e1 : (x l).2 - v = Ξ := reach_mid ho hV.pal onc (hr 0 hb _ hcl hl.2) x0
    refine ⟨f, hf, hfi, ?_⟩
    rcases hgood _ (mem f hf hfi) (foll_of (inn f hf)) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
    · have h : (x f).2 - v = Ξ := h
      linarith
    · have h : (x f).2 - v = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := h
      show (x f).2 = Z - ((rk (palette col) (col f) : ℕ) + 1 / 2)
      linarith
    · exfalso
      obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      have hjl : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, by rw [hj] at hw'; exact hw'⟩) hl
      refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn f hf)) (foll_of (inn f hf)) (rk_pos (mem_palette col f)) (rk_le _ _) Ξ).2.2 ?_
      have h : l'.1 = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) (col f)) := h
      rw [← h, hj, hjl]; exact x0
  · obtain ⟨hF1, hF2⟩ := id hS
    have offv : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = (x g).2 - rowOf col Z g + (Z - (Ξ + v)) := fun g => by
      show (x g).2 - v - (Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2)) = (x g).2 - (Z - ((rk (palette col) (col g) : ℕ) + 1 / 2)) + (Z - (Ξ + v))
      ring
    have low : (x l).2 - v ≤ Ξ := by
      rcases hF2 0 hb _ hcl hl.2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨-, h | ⟨-, -, -, h⟩⟩
      · have h : (x l).2 - v = Ξ - ((rk (palette col) cl : ℕ) + 1 / 2) := h
        have : (0 : ℝ) ≤ (rk (palette col) cl : ℕ) := Nat.cast_nonneg _
        linarith
      · exact (congrArg Prod.snd h : (x l).2 - v = Ξ).le
      · exact h
      · exact (reach_mid ho hV.pal onc h x0 : (x l).2 - v = Ξ).le
      · exact h
    by_contra hno
    push Not at hno
    have lf : (x f).2 < rowOf col Z f := lt_of_le_of_ne xf (hno f hf hfi)
    have lg : (x g).2 < rowOf col Z g := lt_of_le_of_ne xg (hno g hg hgi)
    have nf : off (palette col) Ξ (((x f).1, (x f).2 - v), col f) ≠ 0 := by rw [offv]; exact ne_of_lt (by linarith)
    have ng : off (palette col) Ξ (((x g).1, (x g).2 - v), col g) ≠ 0 := by rw [offv]; exact ne_of_lt (by linarith)
    obtain ⟨hcol, ⟨b, -, -, -, -, hb', hcl', -⟩, -⟩ := (hF1 _ (mem f hf hfi) (foll_of (inn f hf))).2 nf
    obtain rfl := (base_odd ho).1 hb'
    have := hcl' _ (mem g hg hgi) (foll_of (inn g hg)) (hcol _ (mem g hg hgi) (foll_of (inn g hg)) ng)
    have : |(x f).1 - 0| ≤ |(x g).1 - 0| := this
    rw [sub_zero, sub_zero, f2, g1] at this
    norm_num at this

/-- **A look of a follower while the leader is on the middle column** keeps the bounds, also in a last view and whatever colour the follower
takes for its own: every reading has the height `Z`. -/
theorem column_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (x0 : (x l).1 = 0)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hil : i ≠ l) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) (y' i) s) :
    (Z - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Z - 3 / 2) ∧ (|(x i).1| ≤ 2 → (y' i).2 ≤ rowOf col Z i) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hl := h.lead
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have hi := inn i hil
  obtain ⟨hxi, -, hxn⟩ := h.foll i hil
  have stay : s = ((x i).1, 0) → (Z - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Z - 3 / 2) ∧
      (|(x i).1| ≤ 2 → (y' i).2 ≤ rowOf col Z i) := fun e' => by
    rw [e'] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    rw [le_antisymm c3 c2]
    exact ⟨hxi, fun h => (hxn h).1⟩
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hh⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · obtain ⟨-, -, b, l', hl', hne⟩ := (homeAt_iff hv).1 hh
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one h5 hc hl' hl] at hne
    exact absurd x0 hne
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨hG, hs⟩ | ⟨-, hs⟩
    swap
    · exact stay hs
    rcases hs with ⟨⟨t', b, hb', q', hq', hN, Ξ, k, ⟨e1, k1, k2, -, hfo, -⟩, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
    · exfalso
      obtain rfl := (base_odd ho).1 hb'
      have c3 := (SevenRow.sig_circle ho (onCol_of h5 hc hi) (foll_of hi) k1 k2 Ξ).2.2
      have e1 : q'.1 = sig n (palette col).card 0 Ξ (x i).1 k := e1
      rw [← e1] at c3
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq'
      obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
      have c3 : (snap n ((x j).1, (x j).2 - (x i).2)).1 ≠ 0 := c3
      have hN : Near (snap n ((x j).1, (x j).2 - (x i).2)).1 0 := hN
      unfold snap at c3 hN
      split_ifs at c3 hN with hh
      · refine c3 ?_
        show home n (x j).1 = 0
        unfold home; rw [ite_eq_left ho]
      · have hj := lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hN⟩) hl
        rw [hj] at c3; exact c3 x0
    · exact stay ht
    swap
    · exact stay ht
    -- a reading of the final phase
    obtain ⟨S, hVS, hS⟩ := view_gate hQ hG
    obtain ⟨o, hol, hoi, ho'⟩ := column_row ho hn hle hc h x0 hVS hS
    have hTi : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      obtain rfl := (base_odd ho).1 hb'
      have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
      rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
    rw [hTi] at hR hRep
    obtain ⟨⟨⟨-, hall, -⟩, hlone⟩, -⟩ := hR
    set W := Ξ + (x i).2 with hWd
    have mem : ∀ j, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c) Q := fun j hj => Finset.mem_insert_of_mem (hQ.mem hj)
    have offv : ∀ j, off (palette col) Ξ (lower (x i).2 x j, col j) = (x j).2 - rowOf col Z j + (Z - W) := fun j => by
      show (x j).2 - (x i).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2)) =
        (x j).2 - (Z - ((rk (palette col) (col j) : ℕ) + 1 / 2)) + (Z - (Ξ + (x i).2))
      ring
    have offi : off (palette col) Ξ (((x i).1, (0 : ℝ)), c) = (x i).2 - row Z (rk (palette col) c) + (Z - W) := by
      show (0 : ℝ) - (Ξ - ((rk (palette col) c : ℕ) + 1 / 2)) = (x i).2 - (Z - ((rk (palette col) c : ℕ) + 1 / 2)) + (Z - (Ξ + (x i).2))
      ring
    have call : ∀ p ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n p.1.1 → off (palette col) Ξ p ≠ 0 → off (palette col) Ξ p < 0 ∧
        ∀ p' ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n p'.1.1 → p'.2 = p.2 → |p.1.1| ≤ |p'.1.1| := fun p hp hf h => by
      obtain ⟨b, hb', hcl, hsg⟩ := (hall p hp hf).2 h
      obtain rfl := (base_odd ho).1 hb'
      refine ⟨?_, fun p' hp' hf' hcp => ?_⟩
      · rcases hsg with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd (own_zero _) h
      · have := hcl p' hp' hf' hcp
        rwa [sub_zero, sub_zero] at this
    have hWZ : W = Z := by
      rcases lt_trichotomy W Z with hlt | h0 | hgt
      · exfalso
        have e1 := offv o
        rw [ho', sub_self, zero_add] at e1
        have := (call _ (mem o hoi) (foll_of (inn o hol)) (by rw [e1]; exact (sub_pos.2 hlt).ne')).1
        rw [e1] at this; linarith
      · exact h0
      · exfalso
        obtain ⟨f, g, hf, hg, hfi, hgi, f2, g1⟩ := two_near ho hn col hle hc hl i
        have xf := ((h.foll f hf).2.2 f2.le).1
        have xg := ((h.foll g hg).2.2 (by linarith)).1
        have nf : off (palette col) Ξ (lower (x i).2 x f, col f) ≠ 0 := by rw [offv]; exact ne_of_lt (by linarith)
        have ng : off (palette col) Ξ (lower (x i).2 x g, col g) ≠ 0 := by rw [offv]; exact ne_of_lt (by linarith)
        have := (call _ (mem f hfi) (foll_of (inn f hf)) nf).2 _ (mem g hgi) (foll_of (inn g hg))
          (hlone _ (mem g hgi) _ (mem f hfi) (foll_of (inn g hg)) (foll_of (inn f hf)) ng nf)
        have : |(x f).1| ≤ |(x g).1| := this
        rw [f2, g1] at this
        norm_num at this
    rw [hWZ, sub_self, add_zero] at offi
    -- the place of the follower and its row
    set R := row Z (rk (palette col) c) with hRd
    have hRv : R = Z - ((rk (palette col) c : ℕ) + 1 / 2) := rfl
    have hk1 : (1 : ℝ) ≤ (rk (palette col) c : ℕ) := by exact_mod_cast rk_pos hcK
    have hk2 : ((rk (palette col) c : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have b1 : R - 1 / 4 ≤ (x i).2 := by
      have b := (hall _ (Finset.mem_insert_self _ _) (foll_of hi)).1
      rw [offi] at b
      linarith [(abs_le.1 b).1]
    have b2 : (x i).2 ≤ R := by
      by_cases h : (x i).2 = R
      · exact h.le
      · have := (call _ (Finset.mem_insert_self _ _) (foll_of hi) (by rw [offi]; exact sub_ne_zero.2 h)).1
        rw [offi] at this; linarith
    have low : |(x i).1| ≤ 2 → R ≤ rowOf col Z i := fun h => by
      have a := (hxn h).1
      have e1 : rowOf col Z i = Z - ((rk (palette col) (col i) : ℕ) + 1 / 2) := rfl
      have : rk (palette col) (col i) ≤ rk (palette col) c := by
        by_contra hlt
        push Not at hlt
        have : ((rk (palette col) c : ℕ) : ℝ) + 1 ≤ (rk (palette col) (col i) : ℕ) := by exact_mod_cast hlt
        linarith
      have : ((rk (palette col) (col i) : ℕ) : ℝ) ≤ (rk (palette col) c : ℕ) := by exact_mod_cast this
      linarith
    have fin : R - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ R → (Z - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Z - 3 / 2) ∧
        (|(x i).1| ≤ 2 → (y' i).2 ≤ rowOf col Z i) := fun ⟨a, a'⟩ => ⟨⟨by linarith, by linarith⟩, fun h => a'.trans (low h)⟩
    have hΞ : row Ξ (rk (palette col) c) = R - (x i).2 := by
      show Ξ - ((rk (palette col) c : ℕ) + 1 / 2) = _
      linarith
    obtain ⟨β, b0, b3, hz, -⟩ := id hT
    have e1 : (y' i).2 = (x i).2 + β * s.2 := by rw [hz, part_snd]; ring
    rcases hRep with ⟨⟨hno, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨-, ⟨-, rfl⟩ | ⟨hno, rfl⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, rfl⟩⟩
    · exact absurd ho hno
    · refine fin ?_
      have e2 : (y' i).2 = (x i).2 + β * (R - (x i).2 - 1 / 4) := by rw [e1, ← hΞ]
      have p1 := mul_nonneg b0 (sub_nonneg.2 b1)
      have p2 := mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b1)
      constructor <;> linarith
    · refine absurd ⟨b, hN, ?_⟩ hno
      obtain rfl := (base_odd ho).1 hN.1
      exact own_zero _
    · exact stay ht
    · refine fin ?_
      have e2 : (y' i).2 = (x i).2 + β * (R - (x i).2) := by rw [e1, ← hΞ]
      have p1 := mul_nonneg b0 (sub_nonneg.2 b2)
      have p2 := mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b2)
      constructor <;> linarith
  · exact absurd hi hi'

/-! ## The leader off the middle column -/

/-- **Off the middle column no view is sound**, whoever looks. -/
theorem way_dark (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (h0 : (x l).1 ≠ 0)
    (hV : View col x i v S) : ¬ Sound n (palette col) S := fun hS => by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  obtain ⟨o, hv1, hv2⟩ : ∃ o : Option (Team' l), (∀ f : Team' l, some f ≠ o → f.1 ≠ i) ∧ ∀ f : Team' l, f.1 ≠ i → some f ≠ o := by
    by_cases hil : i = l
    · exact ⟨none, fun f _ hf => f.2 (hf.trans hil), fun f _ => by simp⟩
    · exact ⟨some ⟨i, hil⟩, fun f hf hfi => hf (congrArg some (Subtype.ext hfi)), fun f hf hfi => hf (congrArg Subtype.val (Option.some.inj hfi))⟩
  obtain ⟨-, Ξ, hSn⟩ := SevenHeightFinal.sound_snd ho hn hle hc hl hV hS (fun h' => absurd h' h0) hv1
  obtain ⟨p1, -, p3⟩ := hSn.box
  have hp : (x l).2 = Z := (h.way.near (by linarith)).1
  obtain ⟨f, -, hf, -, hfi, -, f2, -⟩ := two_near ho hn col hle hc hl i
  have xf : (x f).2 ≤ Z - ((rk (palette col) (col f) : ℕ) + 1 / 2) := ((h.foll f hf).2.2 f2.le).1
  have k0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  obtain ⟨k, -, k1, k2⟩ := hSn.valid ⟨f, hf⟩
  have hk : k = rk (palette col) (col f) := k1 (hv2 ⟨f, hf⟩ hfi)
  have er : row Ξ k = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := by rw [hk]; rfl
  rw [er] at k2
  have hΞ : Ξ = Z := by
    refine le_antisymm ?_ (hp ▸ p1)
    rcases k2 with k2 | k2 | ⟨k2, -⟩
    · have k2 : (x f).2 = Ξ := k2
      linarith
    · have k2 : (x f).2 = _ := k2
      linarith
    · have k2 : _ < (x f).2 := k2
      linarith
  obtain ⟨g, k, s, hk, -, hs, ⟨r1, r2⟩, -⟩ := hSn.ray
  obtain ⟨-, B, -⟩ := (geo ho hn col hle).pos g k hk.1 hk.2
  rw [hΞ, hp] at r2
  have : s * (geo ho hn col hle).B g k = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right B.ne'
  rw [this, zero_mul] at r1
  exact h0 r1

/-- Off the middle column there is no homecoming. -/
theorem way_home (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, c1, c2, -⟩
  have h5 : 5 ≤ n := by omega
  obtain ⟨f, -, hf, -, -, -, -, -⟩ := two_near ho hn col hle hc h.lead l
  have e1 := c1 f ((inner_ne ho h5 hc h.lead).2 hf)
  obtain ⟨⟨a1, a2⟩, -⟩ := h.foll f hf
  obtain ⟨⟨-, c4⟩, c5⟩ := c2 0 l h.lead
  rw [offs_mid] at c4 c5
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hh : (x l).2 = Z ∨ (x l).2 ≤ Z - 2 * (palette col).card - 1 := by
    rcases c4.lt_or_eq with c | c
    · exact .inl (h.way.near c).1
    · exact h.way.lane c
  have := abs_nonneg (x l).1
  rcases hh with b | b <;> linarith

theorem way_views (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (h0 : (x l).1 ≠ 0) :
    ¬ SevenSideEnds.Views col x l := by
  rintro (⟨H, hH⟩ | ⟨c, hcK, hS⟩)
  · have hH' := (homeAt_iff (image_places x)).1 hH
    exact way_home ho hn hle hc h ⟨_, hH'⟩
  · exact way_dark ho hn hle hc h h0 (view_lead x l hcK) hS

theorem way_lit (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (h0 : (x l).1 ≠ 0)
    (i : Fin n) : ¬ Lit col x i := by
  rintro (hH | ⟨S, hV, hS⟩)
  · exact way_home ho hn hle hc h hH
  · exact way_dark ho hn hle hc h h0 hV hS

/-- **A look of the leader on its way.** -/
theorem lead_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (hy : y l = x l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s)
    (hT : Toward q (x l) (y' l) s) : LeadWay (palette col).card Z (x l) (y' l) := by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  have h0 : (x l).1 ≠ 0 := hy ▸ h.way.out
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have nv := way_views ho hn hle hc h h0
  have hb := leader_breaks ho hW hQ hs hl (fun h => nv (.inl h)) fun h => nv (.inr h)
  have hpos := abs_pos.2 h0
  have out : |(x l).1| ≤ |(y' l).1| → (y' l).1 ≠ 0 := fun h => abs_pos.1 (hpos.trans_le h)
  by_cases h4 : |(x l).1| < 2 / 5
  · obtain ⟨n1, -, -⟩ := h.way.near h4
    rcases lead_breaks ho h5 hc hW hQ hb hl hT with ⟨a1, a2, a3⟩ | ⟨-, -, a3⟩
    · have a4 := a3 _ hpos h4.le le_rfl
      exact ⟨a2, out a4, fun _ => ⟨n1, a1.trans n1, a4⟩, h.way.lane, h.way.top, .inr (.inl ⟨a1.trans n1, n1, a4⟩)⟩
    · exfalso
      obtain ⟨f, -, hf, -, -, -, -, -⟩ := two_near ho hn col hle hc hl l
      have a : (x l).2 ≤ (x f).2 + 3 / 4 := a3 h4 ⟨f, hf⟩
      linarith [(h.foll f hf).1.2]
  · push Not at h4
    obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := break_dest ho h5 hc h0 hW hQ hb hl
    obtain ⟨⟨w1, w2⟩, -⟩ := h.foll f ((inner_ne ho h5 hc hl).1 hf)
    rw [e1] at w1 w2
    rcases hd with ⟨d, d1, T, t1, t2, rfl⟩ | ⟨d, T, t1, t2, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, g2, g3, -⟩ := toward_side hq hT t1 t2
      obtain ⟨g3, -⟩ := g3 (by linarith)
      have e2 : (x l).2 = Z := (h.way.lane (le_antisymm d h4)).resolve_right fun c => by linarith
      exact ⟨g2, out g3, fun c => absurd h4 (not_le.2 c), h.way.lane, h.way.top, .inr (.inl ⟨g1.trans e2, e2, g3⟩)⟩
    · obtain ⟨g1, g2, -, g4⟩ := toward_side hq hT t1 t2
      obtain ⟨g4, g5, -⟩ := g4 h4
      exact ⟨g2, abs_pos.1 (by linarith), fun c => absurd h4 (not_le.2 c), h.way.lane, h.way.top, .inr (.inr ⟨g1, by linarith, g4, g5⟩)⟩
    · obtain ⟨g1, -, g3, -⟩ := hT.vert hq (by linarith)
      exact ⟨by rw [g1]; exact mul_self_nonneg _, by rw [g1]; exact h0, fun c => absurd h4 (not_le.2 c), h.way.lane, h.way.top, .inl ⟨g1, d, g3⟩⟩

/-- **One event keeps the state**, also a look in a last view. -/
theorem way_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e) (hW : ¬ ∃ h, WaitX x h)
    (hq : 0 ≤ q) (h : Way col Z x y l) (hE : Evt col q x y x' y') : Way col Z x' y' l ∧ ((x l).1 ≠ 0 → (x' l).1 ≠ 0) := by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  have hl' : Leads x' 0 l := same_lead h5 hc hc' hl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have inn' : ∀ g, g ≠ l → Inner n (x' g).1 := fun g h => (inner_ne ho h5 hc' hl').2 h
  have abscissa : ∀ f, f ≠ l → (x' f).1 = (x f).1 := fun f hf => by rw [inner_at h5 hc (inn f hf), inner_at h5 hc' (inn' f hf)]
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact ⟨h, id⟩
  · by_cases hil : i = l
    · subst hil
      refine ⟨⟨hl', fun f hf => by rw [hne f hf]; exact h.foll f hf, h.way.go b0 b1 hi⟩, h.way.off b0 b1 hi⟩
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      refine ⟨⟨hl', fun f hf => ?_, by rw [e1]; exact h.way⟩, by rw [e1]; exact id⟩
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := h.foll f hf
      rw [abscissa f hf]
      by_cases hfi : f = i
      · subst hfi
        have e2 : (x' f).2 = (1 - β) * (x f).2 + β * (y' f).2 := by rw [hi, part_snd]; ring
        have b1 := sub_nonneg.2 b1
        have mix : ∀ L, (x f).2 ≤ L → (y' f).2 ≤ L → (x' f).2 ≤ L := fun L c c' => by
          rw [e2]; nlinarith [mul_nonneg b1 (sub_nonneg.2 c), mul_nonneg b0 (sub_nonneg.2 c')]
        refine ⟨⟨?_, mix _ a2 a4⟩, ⟨a3, a4⟩, fun h => ⟨mix _ (a5 h).1 (a5 h).2, (a5 h).2⟩⟩
        rw [e2]; nlinarith [mul_nonneg b1 (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 a3)]
      · rw [hne f hfi]; exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
  · refine ⟨?_, id⟩
    by_cases hil : i = l
    · subst hil
      exact ⟨hl, fun f hf => by rw [hne f hf]; exact h.foll f hf, lead_look ho hn hle hc h hy hW hq hQ hst hT⟩
    · refine ⟨hl, fun f hf => ?_, by rw [hne l (Ne.symm hil)]; exact h.way⟩
      by_cases hfi : f = i
      · subst hfi
        obtain ⟨a1, -, a5⟩ := h.foll f hf
        by_cases h0 : (x' l).1 = 0
        · obtain ⟨c1, c2⟩ := column_look ho hn hle hc h h0 hW hq hf hQ hst hT
          exact ⟨a1, c1, fun h => ⟨(a5 h).1, c2 h⟩⟩
        · rw [dark_stays (way_lit ho hn hle hc h h0 f) hW hQ hst (inn f hf)] at hT
          obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x' f).2) hq (by rwa [sub_self]) le_rfl
          rw [le_antisymm c3 c2]
          exact ⟨a1, a1, fun h => ⟨(a5 h).1, (a5 h).1⟩⟩
      · rw [hne f hfi]; exact h.foll f hf

/-- **On this way a complete break is a settled one.** -/
theorem way_settled (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l)
    (hW : ∃ h, WaitX x h) : Settled x y := by
  have h5 : 5 ≤ n := by omega
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨k, h1, h2⟩ := hW
  obtain ⟨a, a'⟩ := h1 0 l h.lead
  rw [offs_mid] at a
  obtain ⟨g, -, hg, -, -, -, -, -⟩ := two_near ho hn col hle hc h.lead l
  have hlow : (x l).2 ≤ Z - 2 * (palette col).card - 1 := (h.way.lane a).resolve_left fun c => by
    linarith [h2 g ((inner_ne ho h5 hc h.lead).2 hg), (h.foll g hg).1.2]
  intro b l' hl'
  obtain rfl := (base_odd ho).1 hl'.1
  obtain rfl := lead_one h5 hc hl' h.lead
  refine ⟨⟨by rw [offs_mid]; exact a, ?_⟩, fun f hf => ?_⟩
  · rw [offs_mid]
    rcases h.way.mode with ⟨-, c, -⟩ | ⟨-, c, -⟩ | ⟨-, -, c, c'⟩
    · exact absurd a c
    · linarith
    · linarith
  · obtain ⟨⟨c1, -⟩, ⟨c2, -⟩, -⟩ := h.foll f ((inner_ne ho h5 hc h.lead).1 hf)
    constructor <;> linarith

end grid

/-! ## No leader goes to a follower that was called before -/

section abstract

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ β : ℝ} {X X' Y Y' : F → ℝ} {p q p' z : ℝ × ℝ} {i f g : F} {k : ℕ} {a a' : ℝ}

/-- **No leader goes to a follower that was called before**: a follower at distance at least 3 with a low target is on its row or lower, or the
leader rests at the signal point for it; if the leader is on its way out on the ray to `g`, then `g` has no low target. -/
def Fresh (G : Geo F κ) (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  (∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ Y f ∨ X f ≤ G.ro Z f ∨ G.Ray p Z f (G.r f) 1 ∧ G.Ray q Z f (G.r f) 1) ∧
    ∀ g a a', 0 ≤ a → a < a' → a' ≤ 1 → G.Ray p Z g (G.r g) a → G.Ray q Z g (G.r g) a' → ρ - 1 / 10 ≤ Y g

theorem ray_num (h : G.Ray p Z f (G.r f) a) (h' : G.Ray p Z f (G.r f) a') : a = a' := by
  obtain ⟨-, B, -⟩ := G.pos f (G.r f) (G.rank f).1 (G.rank f).2
  have : (a - a') * G.B f (G.r f) = 0 := by linarith [h.2, h'.2]
  linarith [(mul_eq_zero.1 this).resolve_right B.ne']

/-- A good look of the leader. -/
theorem fresh_sees (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (h1 : ∀ f, |G.u f| = 1 → X f ≤ G.ro Z f)
    (h : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ Y f ∨ X f ≤ G.ro Z f ∨ G.Ray p Z f (G.r f) 1) (hS : G.Sees X p z Z) : Fresh G ρ Z X Y p z := by
  obtain ⟨hV, g, s, s', hs, hs', rg, rg', d1, d2, -⟩ := hS
  refine ⟨fun f hf => ?_, fun f a a' a0 aa a1 hr hr' => ?_⟩
  · rcases h f hf with h | h | r
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨rfl, rfl, -⟩ := r.inj rg (G.rank f).1 (G.rank f).2 (G.rank g).1 (G.rank g).2 one_pos hs.1
      rcases hs'.2.lt_or_eq with c | rfl
      · exact .inr (.inl (d2 c).le)
      · exact .inr (.inr ⟨r, rg'⟩)
  · obtain ⟨rfl, rfl, -⟩ := hr'.inj rg' (G.rank f).1 (G.rank f).2 (G.rank g).1 (G.rank g).2 (a0.trans_lt aa) hs'.1
    obtain rfl := ray_num hr rg
    have one : ¬ G.Ray p Z f (G.r f) 1 := fun r => by linarith [ray_num hr r]
    have hro := G.ro_le (Z := Z) f
    rcases hV f with c | c | ⟨-, -, c⟩
    · rcases G.cols f with u | u | u
      · linarith [h1 f u]
      · linarith [h2 f u]
      · rcases h f u with d | d | d
        · exact d
        · linarith
        · exact absurd d one
    · exact absurd c (d1 aa)
    · exact absurd c one

/-- The leader moves on. -/
theorem fresh_go (hG : G.Good Z X Y p q) (h : Fresh G ρ Z X Y p q) (hM : Mix p q p' β) (b1 : β ≤ 1) : Fresh G ρ Z X Y p' q := by
  refine ⟨fun f hf => (h.1 f hf).imp id (Or.imp id fun ⟨r, r'⟩ => ⟨⟨?_, ?_⟩, r'⟩), fun g a a' a0 aa a1 hr hr' => ?_⟩
  rotate_left
  · rw [hM.1, r.1, r'.1]; ring
  · rw [hM.2, r.2, r'.2]; ring
  · obtain ⟨g₀, c, c', -, hc, hc', r, r', -⟩ := hG
    obtain ⟨rfl, rfl, -⟩ := hr'.inj r' (G.rank g).1 (G.rank g).2 (G.rank g₀).1 (G.rank g₀).2 (a0.trans_lt aa) hc'.1
    have e1 : a = c + β * (a' - c) := ray_num hr ⟨by rw [hM.1, r.1, r'.1]; ring, by rw [hM.2, r.2, r'.2]; ring⟩
    refine h.2 g c a' hc.1 ?_ a1 r hr'
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hn)]

theorem fresh_fall (h : Fresh G ρ Z X Y p q) (hX : ∀ f, X' f ≤ X f) : Fresh G ρ Z X' Y p q :=
  ⟨fun f hf => (h.1 f hf).imp id (Or.imp (hX f).trans id), h.2⟩

/-- A call. -/
theorem fresh_call (hs : Sec G ρ Z X Y p q) (hG : G.Good Z X Y p q) (h : Fresh G ρ Z X Y p q) (hY : ∀ j, j ≠ i → Y' j = Y j)
    (hC : G.Call X Y' p i Ξ k) : Fresh G ρ Z X Y' p q := by
  obtain ⟨r1, r2⟩ := hC.rank
  obtain rfl := hC.fixed hs.two (by linarith [(hG.high hs.base).1, hs.base.high])
  refine ⟨fun f hf => ?_, fun f a a' a0 aa a1 hr _ => ?_⟩
  · by_cases hfi : f = i
    · subst hfi
      obtain ⟨g, a, a', g3, ha, ha', r, r', d, -⟩ := hG
      obtain ⟨rfl, rfl, rfl⟩ := hC.sig.inj r r1 r2 (G.rank g).1 (G.rank g).2 one_pos ha.1
      rcases d with d | d
      · obtain rfl : a' = 1 := le_antisymm ha'.2 d
        exact .inr (.inr ⟨r, r'⟩)
      · exact .inr (.inl d)
    · rw [hY f hfi]; exact h.1 f hf
  · have := (hC.sig.inj hr r1 r2 (G.rank f).1 (G.rank f).2 one_pos a0).1
    linarith

end abstract

section stages

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i : Fin n} {col : Fin n → Fin m} {ρ Z q : ℝ}

/-- **The second phase in order**, with `Fresh`. -/
def Ordered (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (geo ho hn col hle).Good Z (hts l x) (hts l y) (x l) (y l) ∧
    Fresh (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)

/-- The first phase. -/
def First (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y f) ∧
    (geo ho hn col hle).One ρ Z (hts l x) (hts l y) (x l) (y l)

/-- **One event of the second phase.** -/
theorem ordered_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (h : Ordered ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') :
    Ordered ho hn col hle ρ Z x' y' ∨ Away ho hn col hle ρ Z x' y' := by
  obtain ⟨hs, hG, hf⟩ := h
  rcases good_next ho hn hle hc hc' h2 htw hl hW hF hq hs hG hE with ⟨s1, g1⟩ | h
  swap
  · exact .inr h
  suffices hh : Fresh (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l) ∨ Away ho hn col hle ρ Z x' y' from
    hh.imp (fun h => ⟨s1, g1, h⟩) id
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact .inl hf
  · left
    by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      exact fresh_go hG hf ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩ b1
    · rw [hne l (Ne.symm hil)]
      exact fresh_fall hf fun f => (SevenColumnFixed.move_foll (hs.base.yx f) b0 b1 hi hne).1
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rcases good_look ho hn hle hc h2 htw hl hW hF hs hG hy hne hQ hst hT with hS | hA
      · left
        rw [e1]
        exact fresh_sees hs.two hs.one (fun f hf' => (hf.1 f hf').imp id (Or.imp id And.left)) hS
      · exact .inr hA
    · left
      rw [hne l (Ne.symm hil)]
      have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases foll_event ho hn hle hc hl hW hF hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, -⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        rw [e1]; exact hf
      · exact fresh_call hs hG hf hj hC

/-- **One event of the first phase**, as in `SevenHeightBreak.stage_next`. -/
theorem first_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (h : First ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') :
    ∃ Z', First ho hn col hle ρ Z' x' y' ∨ Ordered ho hn col hle ρ Z' x' y' := by
  obtain ⟨hB, hf, h1⟩ := h
  have hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hB, .inl h1⟩
  have hf' := floor_next ho hn hle hc hl hW hF hq hI hf hE
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact ⟨Z, .inl ⟨hB, hf, h1⟩⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      obtain ⟨a, b, -⟩ := hI.go (β := β) (p' := x' i) ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩ b0 b1
      exact ⟨Z, .inl (by unfold First; rw [e1]; exact ⟨a, hf', b h1⟩)⟩
    · have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (hB.yx f) b0 b1 hi hne
      obtain ⟨a, b, -⟩ := hI.fall (fun f => (key f).1) fun f => (key f).2
      exact ⟨Z, .inl (by unfold First; rw [hne l (Ne.symm hil)]; exact ⟨a, hf', b h1⟩)⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [hy] at hB h1
      rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hst hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hK, -⟩
      · obtain ⟨a, b⟩ := h1.home hB hH
        rw [← e1] at a b
        exact ⟨Z, .inl ⟨a, hf', b⟩⟩
      · obtain ⟨Z', -, a, b⟩ := h1.look hB hS
        have a' := a
        rw [← e1] at a b
        rcases b with b | ⟨b2, b1, b | b⟩
        · exact ⟨Z', .inl ⟨a, hf', b⟩⟩
        · obtain rfl := hS.snd.fixed b2 (by linarith [(b.high a).1, a.high])
          exact ⟨Ξ, .inr ⟨⟨a, hf', b2, b1⟩, b, fresh_sees b2 b1 (fun f hf => .inl (by rw [e1]; exact h1.1 f hf)) hS⟩⟩
        · rw [e1] at b
          exact absurd hS fun hS => b.still.no_look (a'.sink a'.low le_rfl a'.xZ a'.hp) b2 hS
      · obtain ⟨a, b⟩ := h1.brk hB hK
        rw [← e1] at a b
        exact ⟨Z, .inl ⟨a, hf', b⟩⟩
    · have e2 : y' l = y l := hne l (Ne.symm hil)
      have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases foll_event ho hn hle hc hl hW hF hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        exact ⟨Z, .inl (by unfold First; rw [e1, e2]; exact ⟨hB, hf, h1⟩)⟩
      · obtain ⟨Z', -, a, b⟩ := h1.call hB hj hC hS
        exact ⟨Z', .inl (by unfold First; rw [e2]; exact ⟨a, hf', b⟩)⟩

/-- **The state at a last view in the second phase**, of any robot `i`: the leader is on `(0, Z)`; it rests, or its target is beside the middle
column at the same height.  In the second case some follower `f` is below its right row, or `f` is the robot `i` and its target is above its
right row; and the state is `Way`. -/
theorem last_state (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hw : |(y l).1| ≤ 1 / 2) (h : Ordered ho hn col hle ρ Z x y ∨ Away ho hn col hle ρ Z x y) (hV : LastView col x i) :
    x l = (0, Z) ∧ (y l = x l ∨ ((y l).2 = Z ∧ 0 < |(y l).1| ∧ |(y l).1| ≤ 1 / 2) ∧
      (∃ f, f ≠ l ∧ ((x f).2 < rowOf col Z f ∨ f = i ∧ rowOf col Z f < (y f).2)) ∧ Way col Z x y l) := by
  have h5 : 5 ≤ n := by omega
  have hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) := h.elim (·.1) (·.1)
  have hTwo : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l) :=
    ⟨hs.two, hs.one, h.imp (·.2.1) (·.2.1)⟩
  have rows : x l = (0, Z) ∧ ∀ f, f ≠ l → (x f).2 ≤ Z - 3 / 2 ∧ (f ≠ i → 1 < |(x f).1| → (y f).2 = rowOf col Z f) := by
    by_cases hil : i = l
    · subst hil
      obtain ⟨hx, hrows, -⟩ := view_rows ho hn hle hc hl hs.base hTwo hV
      exact ⟨hx, fun f hf => ⟨(hrows f hf).2.2.2.1.trans (rowOf_le col Z f), fun _ h1 => ((hrows f hf).2.2.2.2.resolve_left h1.ne').2⟩⟩
    · obtain ⟨hx, hrows, -, c, hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hs.base hTwo hil hV
      refine ⟨hx, fun f hf => ⟨?_, fun hfi h1 => ((hrows f hf hfi).2.2.2.2.resolve_left h1.ne').2⟩⟩
      by_cases hfi : f = i
      · rw [hfi]; exact a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
      · exact (hrows f hf hfi).2.2.2.1.trans (rowOf_le col Z f)
  obtain ⟨hx, hrows⟩ := rows
  have x0 : (x l).1 = 0 := by rw [hx]
  have xZ : (x l).2 = Z := by rw [hx]
  refine ⟨hx, ?_⟩
  rcases h with ⟨-, hG, hf⟩ | ⟨-, hL, -⟩
  · left
    obtain ⟨g, a, a', g3, ha, ha', r, r', -⟩ := hG
    obtain ⟨-, B, -⟩ := (geo ho hn col hle).pos g _ ((geo ho hn col hle).rank g).1 ((geo ho hn col hle).rank g).2
    have a0 : a = 0 := by
      have := r.2
      rw [xZ] at this
      exact (mul_eq_zero.1 (by linarith : a * _ = 0)).resolve_right B.ne'
    subst a0
    rcases ha'.1.eq_or_lt with h | h
    · subst h
      rw [hx]
      exact Prod.ext (by rw [r'.1, zero_mul]) (by rw [r'.2, zero_mul, sub_zero])
    · exfalso
      have k1 : ρ - 1 / 10 ≤ (y g.1).2 := hf.2 g 0 a' le_rfl h ha'.2 r r'
      have k2 : (y g.1).2 ≤ (x g.1).2 := hs.base.yx g
      linarith [(hrows g.1 g.2).1, hs.base.high]
  · obtain ⟨a, hbad, t, ht, ⟨o1, -⟩ | ⟨-, o3, -⟩⟩ := hL
    · rw [x0, mul_zero] at o1; norm_num at o1
    have yZ : (y l).2 = Z := o3.trans xZ
    by_cases y0 : (y l).1 = 0
    · exact .inl (Prod.ext (y0.trans x0.symm) o3)
    have dist : ∀ f (h : f ≠ l), |(x f).1| = |(geo ho hn col hle).u ⟨f, h⟩| := fun f h =>
      col_dist ho hn col hle hc ((inner_ne ho h5 hc hl).2 h) h
    refine .inr ⟨⟨yZ, abs_pos.2 y0, hw⟩, ⟨a.1, a.2, ?_⟩, hl, fun f hf => ?_, ?_⟩
    · rcases hbad with b | ⟨b1, -, b3⟩
      · exact .inl b
      · have b3 : rowOf col Z a.1 < (y a.1).2 := b3
        refine .inr ⟨?_, b3⟩
        by_contra hai
        have := (hrows a.1 a.2).2 hai (by rw [dist a.1 a.2]; linarith)
        linarith
    · have k1 : ρ - (palette col).card - 3 / 5 ≤ (y f).2 := hs.floor ⟨f, hf⟩
      have k2 : (y f).2 ≤ (x f).2 := hs.base.yx ⟨f, hf⟩
      have k3 := (hrows f hf).1
      have k4 := hs.base.high
      refine ⟨⟨by linarith, k3⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
      have k5 : (x f).2 ≤ rowOf col Z f := by
        rw [dist f hf] at h
        rcases (geo ho hn col hle).cols ⟨f, hf⟩ with u | u | u
        · exact hs.one ⟨f, hf⟩ u
        · exact (hs.two ⟨f, hf⟩ u).le
        · linarith
      exact ⟨k5, k2.trans k5⟩
    · exact ⟨by rw [x0, zero_mul], y0, fun _ => ⟨xZ, yZ, by rw [x0, abs_zero]; exact abs_nonneg _⟩, fun _ => .inl xZ, xZ.le,
        .inr (.inl ⟨yZ, xZ, by rw [x0, abs_zero]; exact abs_nonneg _⟩)⟩

end stages

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z : ℝ} {s t a b T N : ℕ}

/-- **After a call of a follower at distance at least 3** the second phase holds with `Fresh`, or the leader goes away, up to the first view of
the final phase. -/
theorem run_ordered (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Open r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n) (Z : ℝ),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      ∀ t ≥ a, Open r α c s t → Ordered ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨
        Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := SevenColumnHeight.run_held hδ hr ho hn h2 hFr hD
  have next : ∀ {t Z}, s ≤ t → Open r α c s (t + 1) → (Ordered ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨
      Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t)) →
      Ordered ho hn w.1.col hle ρ Z (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ∨
        Away ho hn w.1.col hle ρ Z (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := fun {t Z} ht hO h => by
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    have hc' := (h1 (t + 1) (by omega)).1
    rcases h with h | h
    · exact ordered_next ho hn hle hc hc' h2 w.2.2.2 hl hW hF hq h hE
    · exact .inr (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq h hE)
  have stage : ∀ t ≥ s, Open r α c s t → ∃ Z, First ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨
      Ordered ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨ Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hO
      obtain ⟨Z, hI⟩ := h3 s le_rfl hO
      obtain ⟨hc, hl, -⟩ := h1 s le_rfl
      have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      have hf : ∀ f : Team' l, ρ - 1 / 10 ≤ hts l (aimsAt r α c s) f := fun f => (hD.1.2 f.1 ((inner_ne ho h5 hc hl).2 f.2)).1
      refine ⟨Z, .inl ⟨hI.1, fun f => by linarith [hf f], hI.2.resolve_right fun h => ?_⟩⟩
      obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
      linarith [hf g, hI.1.yx g, h.1 g hg, (geo ho hn w.1.col hle).ro_le (Z := Z) g, hI.1.high]
    | succ t ht ih =>
      intro hO
      obtain ⟨Z, h | h⟩ := ih (hO.sub (Nat.le_succ t))
      · obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
        obtain ⟨hc, hl, hE⟩ := h1 t ht
        obtain ⟨Z', h⟩ := first_next ho hn hle hc h2 w.2.2.2 hl hW hF hq h hE
        exact ⟨Z', h.imp id .inl⟩
      · exact ⟨Z, .inr (next ht hO h)⟩
  obtain ⟨Z, hZ⟩ := stage a ha (hO.sub (Nat.le_succ a))
  have start := hZ.resolve_left fun ⟨hB, _, hOne⟩ => by
    obtain ⟨hc, hl, hE⟩ := h1 a ha
    obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
    obtain ⟨g, hg, hg2, hg3⟩ := hC
    have hne := (inner_ne ho h5 hc hl).1 hg
    have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
      rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
      rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
    rcases hg3 with hg3 | hg3
    · exact absurd (hOne.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
    · exact hF (SevenHeightFinal.one_far ho hn hle hc hl hW hq hB hOne hE hne hu hg3).finX
  refine ⟨e, l, hle, Z, h1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => start
  | succ t ht ih => exact fun hO' => next (ha.trans ht) hO' (ih (hO'.sub (Nat.le_succ t)))

/-- **Off the middle column the way ends in a complete break** within `1 + 2 N` epochs: one until all followers rest, `N` until the leader has a
target `2 κ + 2` below them, and `N` until it is at `2/5`.  After `SevenHeightBreak.still_ends`, for the state `Way`. -/
theorem off_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n) (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hc : ∀ t ≥ s, Cells (placesAt r α c t) e)
    (key : ∀ t, s ≤ t → t ≤ T → Way w.1.col Z (placesAt r α c t) (aimsAt r α c t) l ∧ (placesAt r α c t l).1 ≠ 0 ∧
      ¬ ∃ h, WaitX (placesAt r α c t) h)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) : False := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have hsT := epochs_le hT
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  have hl := (key s le_rfl (by omega)).1.lead
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead h5 (hc s le_rfl) (hc t ht) hl
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 ∧ |(aimsAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have a := (hl₀ t ht).2
    have a' := (same_lead (x' := aimsAt r α c t) h5 (fun j => (he j).1) (fun j => (he j).2) (hl₀ t ht)).2
    unfold Wide at a a'
    rw [ite_eq_left rfl] at a a'
    exact ⟨a, a'⟩
  -- after one epoch the followers rest
  have rest : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (Looking r α c t f ∨ (aimsAt r α c t f).2 = (placesAt r α c t f).2) →
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 → (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
    intro t ht htT f hf hh
    obtain ⟨hWy, h0, a'⟩ := key t ht htT.le
    have look : Looking r α c t f → (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 →
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
      rintro ⟨h1, -, -, Q, σ, z, hQ, hs, hTo⟩
      rw [dark_stays (way_lit ho hn hle (hc t ht) hWy h0 f) a' hQ hs hf] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f).2) hq.le (by rwa [sub_self]) le_rfl
      rw [h1]
      exact ⟨le_antisymm c3 c2, fun _ => rfl⟩
    rcases robot_event hδ hr h5 h2 (fr t ht) f with ⟨β, b0, b1, h1, h3⟩ | hk
    · rcases hh with hk | hh
      · exact look hk
      · have : (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by rw [h1, part_snd, hh]; ring
        exact ⟨by rw [h3, hh, this], fun _ => this⟩
    · exact look hk
  have inn : ∀ t t', s ≤ t → s ≤ t' → ∀ f, Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 :=
    fun t t' h1 h3 f hf => Settle.same_inner h5 (hc t h1) (hc t' h3) hf
  have still : ∀ t, A ≤ t → t ≤ T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 = (placesAt r α c A f).2 := by
    have base : ∀ f, Inner w.1.n (placesAt r α c A f).1 → (aimsAt r α c A f).2 = (placesAt r α c A f).2 := by
      intro f hf
      obtain ⟨u, hu, huA⟩ := h1A
      have huA : u ≤ A := huA
      obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu.2 f
      have : ∀ t, a + 1 ≤ t → t ≤ A → (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _
          exact (rest a a1 (by omega) f (inn A a sA a1 f hf)
            (.inl ((unit_event hδ hr h5 h2 (fr a a1)).2.2 f a4))).1
        | succ t ht ih =>
          intro h3
          exact (rest t (by omega) (by omega) f (inn A t sA (by omega) f hf) (.inr (ih (by omega)))).1
      exact this A (by omega) le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨base f hf, rfl⟩
    | succ t ht ih =>
      intro h3 f hf
      have hf := inn (t + 1) t (by omega) (by omega) f hf
      obtain ⟨a, a'⟩ := ih (by omega) f hf
      obtain ⟨b, b'⟩ := rest t (by omega) (by omega) f hf (.inr a)
      exact ⟨b, (b' a).trans a'⟩
  -- the least height of a follower
  obtain ⟨g, hg, hmin⟩ : ∃ g, Inner w.1.n (placesAt r α c A g).1 ∧ ∀ f, Inner w.1.n (placesAt r α c A f).1 →
      (placesAt r α c A g).2 ≤ (placesAt r α c A f).2 := by
    obtain ⟨f₀, hf₀⟩ := Settle.inner_ex h5 (hc A sA)
    obtain ⟨g, hg, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c A f).1)
      (fun f => (placesAt r α c A f).2) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩⟩
    exact ⟨g, (Finset.mem_filter.1 hg).2, fun f hf => hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
  set W := (placesAt r α c A g).2 with hWd
  obtain ⟨hWρ, hWZ⟩ : Z - κ - 3 / 4 ≤ W ∧ W ≤ Z - 3 / 2 :=
    ((key A sA (by omega)).1.foll g ((inner_ne ho h5 (hc A sA) (hl₀ A sA)).1 hg)).1
  -- a Look of the leader
  have look : ∀ t, A ≤ t → t < T → Looking r α c t l →
      (|(placesAt r α c t l).1| ≤ 2 / 5 ∧ W + 1 / 10 < (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1| ∧
        1 / 2 - |(aimsAt r α c (t + 1) l).1| ≤ max 0 (1 / 2 - |(placesAt r α c t l).1| - δ / α)) ∨
      ((placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α)) ∨
      (W - 2 * κ - 2 < (placesAt r α c t l).2 ∧ (aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧
        (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have hst := sA.trans ht
    obtain ⟨a, h0, a'⟩ := key t hst htT.le
    have nv := way_views ho hn hle (hc t hst) a h0
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := break_dest ho h5 (hc t hst) h0 a' hQ
        (leader_breaks ho a' hQ hs (hl₀ t hst) (fun h => nv (.inl h))
          fun h => nv (.inr h)) (hl₀ t hst)
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have h1 := inn A t sA hst g hg
        exact (hV g h1).trans (still t ht htT.le g h1).2.le
      · rw [← e1, (still t ht htT.le f hf).2]
        exact hmin f (inn t A hst sA f hf)
    subst eV
    rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, -, g3, -⟩ := toward_side hq.le hTo t1 t3
      obtain ⟨g3, -, g5⟩ := g3 (by linarith)
      exact .inl ⟨d, d1, g1, g3, g5⟩
    · obtain ⟨g1, -, g3, g4⟩ := toward_side hq.le hTo t1 t3
      refine .inr (.inl ⟨by linarith, g1, ?_⟩)
      rcases le_total |(placesAt r α c t l).1| (2 / 5) with k | k
      · obtain ⟨k1, k2, k3⟩ := g3 k
        rw [abs_of_nonpos (show |(aimsAt r α c (t + 1) l).1| - 2 / 5 ≤ 0 by linarith),
          abs_of_nonpos (show |(placesAt r α c t l).1| - 2 / 5 ≤ 0 by linarith), neg_sub, neg_sub]
        exact ⟨by linarith, k3⟩
      · obtain ⟨k1, k2, k3⟩ := g4 k
        rw [abs_of_nonneg (show 0 ≤ |(aimsAt r α c (t + 1) l).1| - 2 / 5 by linarith),
          abs_of_nonneg (show 0 ≤ |(placesAt r α c t l).1| - 2 / 5 by linarith)]
        exact ⟨by linarith, k3⟩
    · obtain ⟨g1, -, g3, g4⟩ := hTo.vert hq.le (by linarith)
      exact .inr (.inr ⟨by linarith, g1, g3, g4⟩)
  have aim_at : ∀ t, Looking r α c t l → aimsAt r α c t l = placesAt r α c t l := fun t hk => hk.2.1
  have mode : ∀ t, s ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := fun t ht htT =>
    ⟨(key t ht htT).1.way.down, (key t ht htT).1.way.side⟩
  -- the leader comes down
  obtain ⟨u, Au, uB, hu⟩ : ∃ u, A ≤ u ∧ u ≤ B ∧ (aimsAt r α c u l).2 ≤ W - 2 * κ - 2 := by
    by_contra hcon
    push Not at hcon
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        rcases robot_event hδ hr h5 h2 (fr t (sA.trans h1)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m := (mode t (sA.trans h1) (by omega)).2
          show (placesAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)
          have c1 := hcon t h1 h3.le
          rw [aim_at t hk] at c1 ⊢
          rcases look t h1 (by omega) hk with ⟨-, -, a1, a3, -⟩ | ⟨a1, -⟩ | ⟨-, a1, a3, -⟩
          · linarith
          · linarith
          · rw [a1]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have hk := (unit_event hδ hr h5 h2 (fr t (sA.trans h1))).2.2 l hk
        have c1 := hcon t h1 h3.le
        have c3 := hcon (t + 1) (by omega) (by omega)
        rw [aim_at t hk] at c1
        have m1 := min_le_left (δ / α) (1 / 10)
        have m3 := min_le_right (δ / α) (1 / 10)
        refine le_max_of_le_right ?_
        show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|) - _
        rcases look t h1 (by omega) hk with ⟨a, -, a1, -, a3⟩ | ⟨a1, -⟩ | ⟨-, a1, -, a3⟩
        · rcases le_max_iff.1 a3 with a3 | a3 <;> linarith
        · linarith
        · rw [a1]
          rcases le_max_iff.1 a3 with a3 | a3 <;> linarith,
        fun hk => by simp only [completes_aims hk]⟩)
    have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      have a := (key A sA (by omega)).1.way.top
      have a4 := (mode A sA (by omega)).1
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith [abs_nonneg (placesAt r α c A l).1]
      · linarith [abs_nonneg (aimsAt r α c A l).1]
    rw [max_eq_left b1] at f
    have f := (le_max_right _ _).trans f
    have := hcon B AB le_rfl
    linarith [(wide B (sA.trans AB)).2]
  have low : ∀ t, u ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu
    | succ t ht ih =>
      intro h3
      have i1 := ih (by omega)
      rcases robot_event hδ hr h5 h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · rw [k3]; exact i1
      · rw [aim_at t hk] at i1
        rcases look t (by omega) (by omega) hk with ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩ <;> linarith
  -- then it goes to `2/5`
  have side : ∀ t, B ≤ t → t < T → Looking r α c t l →
      |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α) := by
    intro t h1 h3 hk
    have i1 := low t (by omega) h3.le
    rw [aim_at t hk] at i1
    rcases look t (by omega) h3 hk with ⟨-, a1, -⟩ | ⟨-, -, a1⟩ | ⟨a1, -⟩
    · linarith
    · exact a1
    · linarith
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |(|(placesAt r α c t l).1| - 2 / 5)|)
    (Y := fun t => |(|(aimsAt r α c t l).1| - 2 / 5)|) N hB
    (fun t h1 h3 => by
      rcases robot_event hδ hr h5 h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m := (mode t (by omega) h3.le).2
        show |(|(placesAt r α c (t + 1) l).1| - 2 / 5)| ≤ max |(|(placesAt r α c t l).1| - 2 / 5)| |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [k1, part_fst, abs_mix m b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) - 2 / 5 =
            (1 - β) * (|(placesAt r α c t l).1| - 2 / 5) + β * (|(aimsAt r α c t l).1| - 2 / 5) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [aim_at t hk]
        exact (side t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (side t h1 h3 ((unit_event hδ hr h5 h2 (fr t (by omega))).2.2 l hk)).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |(|(placesAt r α c B l).1| - 2 / 5)| |(|(aimsAt r α c B l).1| - 2 / 5)| - N * (δ / α) ≤ 0 := by
    obtain ⟨a, a'⟩ := wide B (by omega)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sub_nonpos]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_nonneg (placesAt r α c B l).1, abs_nonneg (aimsAt r α c B l).1]
  rw [max_eq_left b1] at f
  have f := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have sT : s ≤ T := by omega
  obtain ⟨a, -, a'⟩ := key T sT le_rfl
  have hWT : ∀ f, Inner w.1.n (placesAt r α c T f).1 → W ≤ (placesAt r α c T f).2 := fun f hf => by
    rw [(still T (by omega) le_rfl f hf).2]; exact hmin f (inn T A sT sA f hf)
  have hlow := low T (by omega) le_rfl
  have hh : (placesAt r α c T l).2 ≤ W - 2 * κ - 2 := by
    rcases a.way.mode with ⟨-, d, -⟩ | ⟨d, -⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one h5 (hc T sT) hl' (hl₀ T sT), offs_mid]
  exact ⟨by linarith, rfl⟩

/-- **The way ends in a complete break that is settled**, within `2 + 2 N` epochs, whatever views occur on it. -/
theorem way_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt b) (aimAt r b)) {l : Fin w.1.n} (h : Way w.1.col Z (placesAt r α c b) (aimsAt r α c b) l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + (1 + N + N)) b T) :
    ∃ u, b ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ b, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c b hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  have hle : ((e l : ℕ) : ℝ) = half w.1.n := by linarith [((lead_iff h5 (hc b le_rfl)).1 h.lead).2]
  by_contra hno
  push Not at hno
  have wait : ∀ t ≥ b, t ≤ T → Way w.1.col Z (placesAt r α c t) (aimsAt r α c t) l → ¬ ∃ h, WaitX (placesAt r α c t) h :=
    fun t ht htT h hW => hno t ht htT (way_settled ho hn hle (hc t ht) h hW)
  have next : ∀ t ≥ b, t ≤ T → Way w.1.col Z (placesAt r α c t) (aimsAt r α c t) l →
      Way w.1.col Z (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) l ∧ ((placesAt r α c t l).1 ≠ 0 → (placesAt r α c (t + 1) l).1 ≠ 0) :=
    fun t ht htT h => way_next ho hn hle (hc t ht) (hc (t + 1) (by omega)) (wait t ht htT h) hq h (unit_event hδ hr h5 h2 (fr t ht)).2.1
  have key : ∀ t ≥ b, t ≤ T → Way w.1.col Z (placesAt r α c t) (aimsAt r α c t) l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih => exact fun hh => (next t ht (by omega) (ih (by omega))).1
  obtain ⟨C, hC, hCT⟩ := epochs_add 1 hT
  have CT := epochs_le hCT
  obtain ⟨C', hC1, hC2⟩ := hC
  have hC2 : C' ≤ C := hC2
  have bC := hC1.1
  obtain ⟨v, v', bv, vv, vC, -, hv⟩ := hC1.2 l
  have off : ∀ t ≥ v' + 1, t ≤ T → (placesAt r α c t l).1 ≠ 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [completes_aims hv]; exact (key v' (by omega) (by omega)).way.out
    | succ t ht ih => exact fun hh => (next t (by omega) (by omega) (key t (by omega) (by omega))).2 (ih (by omega))
  exact off_ends hδ hr ho hn h2 hle (fr C (by omega)) (fun t ht => hc t (by omega))
    (fun t ht htT => ⟨key t (by omega) htT, off t (by omega) htT, wait t (by omega) htT (key t (by omega) htT)⟩) hN hCT

/-- **VACUOUS**: `Dropped`, `FarCall` and `Open` exclude every last view (`SevenRestingView.open_no_last`, hub task 7324), so no run meets all
hypotheses; do not use it.  `SevenRestingView.resting_view_ends` treats a resting leader under the weaker `SevenHeightFinal.Quiet`.
**The first last view with a leader that has a pending target**, for odd `n ≥ 7`.  Hypotheses about the run: `Dropped` at `s`; a call of a
follower at distance at least 3 at `a`; at `t > a` some robot `i`, the leader or a follower, at home or not, has a last view, and before `t` no
break is complete and no view of the final phase occurs (`Open`).  Then, with the fixed height `Z`:
the leader `l` is on `(0, Z)`; it rests, or its target is `(τ, Z)` with `0 < |τ| ≤ 1/2`, never on the ray of a signal;
in the second case some follower is below its right row, or `i` has a target above its right row; and within `2 + 2 N` epochs the start is over in
a complete break;
if `i` is a follower not at home, and the leader looks at `t`, the start is over in the same way, counted from `t + 1`. -/
theorem pending_view_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : Open r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) i) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧
      (aimsAt r α c t l = placesAt r α c t l ∨
        ((aimsAt r α c t l).2 = Z ∧ 0 < |(aimsAt r α c t l).1| ∧ |(aimsAt r α c t l).1| ≤ 1 / 2) ∧
        (∃ f, f ≠ l ∧ ((placesAt r α c t f).2 < rowOf w.1.col Z f ∨ f = i ∧ rowOf w.1.col Z f < (aimsAt r α c t f).2)) ∧
        ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + N + N)) t T →
          ∃ u, t ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u) ∧
      (i ≠ l → ¬ AtHome w.1.col (placesAt r α c t) Z i → r.Looks t l →
        ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + N + N)) (t + 1) T →
          ∃ u, t < u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  have hq := div_pos hδ hFr.1
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, l', hle, Z, h1, h3⟩ := run_ordered hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl', -⟩ := h1 t hst
  obtain rfl := lead_one h5 hc hl hl'
  have hS := h3 t hat.le hO
  have hw : |(aimsAt r α c t l).1| ≤ 1 / 2 := by
    obtain ⟨-, e', he⟩ := fr t hst
    have a' := (same_lead (x' := aimsAt r α c t) h5 (fun j => (he j).1) (fun j => (he j).2) hl).2
    unfold Wide at a'
    rwa [ite_eq_left rfl] at a'
  obtain ⟨hx, hy⟩ := last_state ho hn hle hc hl hw hS hV
  have hs : Sec (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) :=
    hS.elim (·.1) (·.1)
  have hTwo : (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) :=
    ⟨hs.two, hs.one, hS.imp (·.2.1) (·.2.1)⟩
  refine ⟨Z, fixed_of ho hn hle hc hl ⟨hs.base, .inr hTwo⟩ hTwo, hx, hy.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, fun N T hN hT => ?_⟩,
    fun hil hH hk N T hN hT => ?_⟩
  swap
  · obtain ⟨u, a1, a2, a3⟩ := way_over hδ hr ho hn h2 (fr t hst) k3 hN hT
    exact ⟨u, a1, a2, a3, .inr (.inl a3)⟩
  · obtain ⟨e1, hyl, e3, Q, σ, z, hσ, hQ, hst', hTo⟩ := look_sign hδ hr h5 h2 (fr t hst) hk
    have hz := lost_break ho hn hle hc hl hs.base hTwo hil hV hH hQ hst'
    rw [hz] at hTo
    have x0 : (placesAt r α c t l).1 = 0 := by rw [hx]
    have xZ : (placesAt r α c t l).2 = Z := by rw [hx]
    obtain ⟨g1, -, g3, -⟩ := toward_side (r := 1 / 2) hq.le hTo (by rw [x0, zero_mul])
      (by rcases hσ with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos])
    obtain ⟨-, -, g5⟩ := g3 (by rw [x0, abs_zero]; norm_num)
    have y0 : (aimsAt r α c (t + 1) l).1 ≠ 0 := fun h => by
      rw [h, x0, abs_zero] at g5
      rcases le_max_iff.1 g5 with g5 | g5 <;> linarith
    have hWy : Way w.1.col Z (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) l := by
      rw [e1]
      obtain ⟨-, hrows, -, c', hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hs.base hTwo hil hV
      refine ⟨hl, fun f hf => ?_, by rw [x0, zero_mul], y0, fun _ => ⟨xZ, g1.trans xZ, by rw [x0, abs_zero]; exact abs_nonneg _⟩,
        fun _ => .inl xZ, xZ.le, .inr (.inl ⟨g1.trans xZ, xZ, by rw [x0, abs_zero]; exact abs_nonneg _⟩)⟩
      rw [e3 f hf]
      have k1 : ρ - (palette w.1.col).card - 3 / 5 ≤ (aimsAt r α c t f).2 := hs.floor ⟨f, hf⟩
      have k2 : (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 := hs.base.yx ⟨f, hf⟩
      have k4 := hs.base.high
      have k3 : (placesAt r α c t f).2 ≤ Z - 3 / 2 := by
        by_cases hfi : f = i
        · rw [hfi]; exact a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
        · exact (hrows f hf hfi).2.2.2.1.trans (rowOf_le w.1.col Z f)
      refine ⟨⟨by linarith, k3⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
      have k5 : (placesAt r α c t f).2 ≤ rowOf w.1.col Z f := by
        rw [col_dist ho hn w.1.col hle hc ((inner_ne ho h5 hc hl).2 hf) hf] at h
        rcases (geo ho hn w.1.col hle).cols ⟨f, hf⟩ with u | u | u
        · exact hs.one ⟨f, hf⟩ u
        · exact (hs.two ⟨f, hf⟩ u).le
        · linarith
      exact ⟨k5, k2.trans k5⟩
    obtain ⟨u, a1, a2, a3⟩ := way_over hδ hr ho hn h2 (fr (t + 1) (by omega)) hWy hN hT
    exact ⟨u, by omega, a2, a3, .inr (.inl a3)⟩

/-- **The number of epochs**: `N = 40 * epochs δ w` is enough in the theorem above if the frame is not too wide. -/
theorem pending_enough (hδ : 0 < δ) (hα : 0 < α) (hn : 7 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    3 * ((palette w.1.col).card : ℝ) + 4 ≤ (40 * epochs δ w.1 : ℕ) * min (δ / α) (1 / 10) := by
  have hB := (SevenRowRest.budget hδ hα (by omega) hsp).2
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  push_cast at hB ⊢
  nlinarith

end runs

end SevenPendingView

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
