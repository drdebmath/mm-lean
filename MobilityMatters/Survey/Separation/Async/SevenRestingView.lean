module

public import MobilityMatters.Survey.Separation.Async.SevenPendingView

@[expose] public section

/-!
# Seventh revision for `separation/async`: a last view of a robot not at home while the leader rests (odd `n ≥ 7`)

Hub task 7324, continues task 7310 (`Async/SevenPendingView.lean`), items 1 and 2 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own
revised program**, the seventh revision (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is
right or wrong.  No survey row is booked.

The setting: a follower at distance at least 3 was called (the second phase, with the fixed height `Z`), a follower `i` that is not at home
has a last view, and the leader rests on `(0, Z)`.  Heights are in units of the spacing, `κ` is the number of colours.

**The answer** (`resting_view_ends`).

1. **Where `i` is.**  Next to the middle column, with place and target more than `1/4` below its right row; or at distance at least 3, with
   place and target above it.  A robot high up whose target is its right row does not occur.
2. **What can come first.**  Any event of any robot.  Every event that is not a look of the leader keeps the state `Held` (`Held.next`): no
   view but that of `i` is sound, so the other followers stay, and `i`, whatever row it reads, keeps to within `1/4` below the row it is at.  A
   look of the leader leads it `1/2` sideways, and this is the state `Way` of task 7310.
3. **The end.**  Whatever comes first, the start ends in a complete break that is settled, within `3 + 2 N` epochs, where
   `3 κ + 4 ≤ N min (δ/α, 1/10)`; `N = 40 * epochs` is enough (`resting_enough`).  There is no exact chain against it.

**The hypothesis `Open` is too strong for this question** (`open_no_last`).  `Open` forbids every view of the final phase before the time, also
those with the leader beside the middle column.  With `Dropped`, `FarCall` at `a < t` and `Open` up to `t` **no robot has a last view at `t`**.
So the hypotheses of the accepted `SevenPendingView.pending_view_ends` contradict each other, and that theorem says nothing about a run; its
statements about states (`Way`, `way_next`, `way_over`) do not have these hypotheses and are used here.  The theorem here has the weaker
`Quiet`: before `t` no complete break, and no robot gets a new target by a last view.  `Quiet` follows from `Open` (`quiet_of_open`).

**Hypotheses, not proved**: `Dropped` at the start; `FarCall`; that a robot has a last view, and `Quiet` up to it; that the leader rests then;
that the viewer is not at home.  No theorem here says that a run from a frame reaches them, one by one or together.

| source | Lean | status |
|---|---|---|
| ours: in the second phase a lost leader on the middle column has a target beside it | `SevenRestingView.Firm`, `stage_next`, `run_firm` | PROVED for odd `n ≥ 7`, under `Dropped`, `Quiet`, `FarCall` |
| ours, on p. 188, final phase: place and target of the viewer (item 1) | `SevenRestingView.held_of` | PROVED for a state in that phase with a last view, a resting leader, a viewer not at home |
| ours: only the viewer can have a sound view | `SevenRestingView.Held.dark` | PROVED for every state `Held` |
| ours: every event keeps `Held` or gives `Way` (item 2) | `SevenRestingView.Held.next` | PROVED (same) |
| ours: from `Held` the start ends within `3 + 2 N` epochs | `SevenRestingView.held_over` | PROVED (also: a frame, the bound on `N`) |
| ours: items 1 to 3 above | `SevenRestingView.resting_view_ends` | PROVED under `Dropped`, `Quiet`, `FarCall`, a last view; the end also: the leader rests, the viewer is not at home |
| ours: `N = 40 * epochs` is enough | `SevenRestingView.resting_enough` | PROVED (also: the width bound of `SevenRowRest.budget`) |
| ours: with `Open` there is no last view after a far call | `SevenRestingView.open_no_last` | PROVED under `Dropped`, `Open`, `FarCall` |
| ours: a run from a frame reaches such a view | none | NOT STATED; the search has a chain for `n = 7`, three colours, that is not checked in Lean |
| ours: a run reaches a pending target sideways at such a view | none | NOT STATED, open |

## The proof

* **The phase is firm.**  `Lost` allows a leader that rests on `(0, Z)` while a follower stands wrong with its target right.  This needs an event
  after which place and target of the leader are on the middle column; each such event has the leader in order before it, and it stays in order
  (`mid_event`, `good_mid`).  In order on the middle column, a far follower with its target on its right row is there (`good_far`).
* **The state `Held`.**  The wrong place of `i` spoils the view of every other robot (the argument of `SevenFollowerView.lost_view`).  The look
  of `i` itself is `own_look`, with the proof of `SevenPendingView.column_look` and a sharper conclusion.  Rows are 1 apart, so a robot more
  than `1/4` below its right row that obeys a wrong colour reads a lower row, and one above it reads a higher row.
* **With `Open`.**  Some far follower has a target at most `1/10` below `ρ`, or the leader is off the middle column with its target
  (`High`, `high_next`): when the last far follower is served the leader is out, and once all are right its next look is a view of the final
  phase.  At a last view neither can be.

## The search that came first

Own random walks with the literal rules in exact arithmetic (cyclotomic field), five runs of 25 CPU-seconds; random, so not complete.

* **From an idle level row**, `n = 7`, three colours: one exact chain reaches the state under `Quiet` (not under `Open`).  Its first step off
  the row is taken from `Async/SevenIdleLoss.lean` and not simulated.  (Now a theorem: `SevenQuietInstance.quiet_instance`, task 7334.)  Ranks from left to right 3 2 1, leader 1, then 1 2 3; robot 1 obeys the
  wrong rank 3, pauses on its right row, and later stands on the row of rank 2.  All 43171 continuations ended in a settled complete break.
* **Planted**, viewer next to the middle, which says nothing about what a run reaches: 90679 (`n = 7`, two colours), 45019 (`n = 7`, three) and
  46197 (`n = 9`, two) walks, all ended so.
* **Planted**, viewer at distance 3 above its row (`n = 7`, three colours): 39154 of 41225 ended so, 2071 had no break.  In the two that were
  printed the target of the viewer was its right row, which item 1 excludes for the runs of `resting_view_ends`.
* **Control**: the homecoming of task 7160 (`n = 6`) was met by the code of task 7222, 66 times.

The theorems do not use the search.

## What is left (a flat list)

1. A run from a frame that reaches such a view, checked in Lean.
2. Under `Quiet`: a last view with a pending target of the leader (what task 7310 states under `Open`), and whether a run reaches one sideways.
3. A run in which a robot does get a new target by a last view with the leader at rest, before the time here (`Quiet` fails).
4. A first last view in the first phase.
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

namespace SevenRestingView

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event Toward)
open SevenRow (offs_mid toward_side)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of onCol_of own_zero)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead view_gate Lit)
open SevenColumnFirst (view_insert)
open SevenColumnHeight (Evt Team' geo hts col_dist FixedAt FarCall fixed_of Geo Mix FinX Open foll_event order_fit inFinal_of)
open SevenHeightFinal (LastView)
open SevenHeightLoss
open SevenHeightBreak (dark_stays Sec Away good_look away_next look_sign call_low call_floor lost_side)
open SevenAfterFinal
open SevenFollowerView
open SevenPendingView

/-! ## A lost leader does not rest on the middle column -/

section abstract

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z β : ℝ} {X X' Y : F → ℝ} {p q p' : ℝ × ℝ} {f : F}

/-- **The second phase, firmly**: a lost leader on the middle column has a target beside it. -/
def Firm (G : Geo F κ) (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  G.Two ρ Z X Y p q ∧ (G.Good Z X Y p q ∨ G.Lost ρ Z X Y p q ∧ (p.1 = 0 → q.1 ≠ 0))

theorem lost_off (h : G.Lost ρ Z X Y p q) (h0 : p.1 ≠ 0) : q.1 ≠ 0 := fun hq => by
  obtain ⟨_, _, t, ht, ⟨-, o⟩ | ⟨⟨o1, o2⟩, -⟩⟩ := h
  · rw [hq, mul_zero] at o; norm_num at o
  · rw [hq, mul_zero] at o2
    have : t * p.1 = 0 := le_antisymm o2 o1
    rcases ht with rfl | rfl
    · exact h0 (by linarith)
    · exact h0 (by linarith)

theorem lost_mid (h : G.Lost ρ Z X Y p q) (h0 : p.1 = 0) (hq : q.1 = 0) : q = p := by
  obtain ⟨_, _, t, _, ⟨o, -⟩ | ⟨-, o, -⟩⟩ := h
  · rw [h0, mul_zero] at o; norm_num at o
  · exact Prod.ext (hq.trans h0.symm) o

/-- Not lost with a target on the middle column. -/
theorem Firm.good (h : Firm G ρ Z X Y p q) (hq : q.1 = 0) : G.Good Z X Y p q :=
  h.2.resolve_right fun ⟨a, b⟩ => by
    by_cases h0 : p.1 = 0
    · exact b h0 hq
    · exact lost_off a h0 hq

/-- In order with the target on the middle column, after a move that ends there. -/
theorem good_mid (h : G.Good Z X Y p q) (hq : q.1 = 0) (hX : ∀ f, X' f ≤ X f) (hM : Mix p q p' β) (hp : p'.1 = 0) :
    G.Good Z X' Y p' q := by
  obtain ⟨g, a, a', g3, -, -, r, r', -, d, w⟩ := h
  have hA := (G.pos g (G.r g) (G.rank g).1 (G.rank g).2).1
  have hs : G.sg g * G.A g (G.r g) ≠ 0 := mul_ne_zero (by rcases G.side g with h | h <;> rw [h] <;> norm_num) hA.ne'
  have e1 : a' = 0 := (mul_eq_zero.1 (r'.1.symm.trans hq)).resolve_right hs
  subst e1
  have e2 : (1 - β) * a = 0 := by
    refine (mul_eq_zero.1 (?_ : (1 - β) * a * (G.sg g * G.A g (G.r g)) = 0)).resolve_right hs
    rw [← hp, hM.1, hq, r.1]; ring
  have e3 : p'.2 = Z := by
    rw [hM.2, r.2, r'.2]; linear_combination (-G.B g (G.r g)) * e2
  refine ⟨g, 0, 0, g3, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨by rw [hp, zero_mul], by rw [e3, zero_mul, sub_zero]⟩, r', .inl le_rfl,
    fun f hf => (hX f).trans (d f hf), fun f f3 hf => .inl ?_⟩
  rcases w f f3 hf with h | ⟨-, -, h⟩
  · exact (hX f).trans h
  · norm_num at h

/-- In order with the leader on the middle column, a far follower with its target on its right row is there. -/
theorem good_far (h : G.Good Z X Y p q) (h0 : p.1 = 0) (hf : 3 ≤ |G.u f|) (hY : Y f ≤ G.ro Z f) : X f ≤ G.ro Z f := by
  obtain ⟨g, a, a', -, -, -, r, -, -, -, w⟩ := h
  rcases w f hf hY with h | ⟨-, rfl, -⟩
  · exact h
  · exfalso
    have hA := (G.pos g (G.r g) (G.rank g).1 (G.rank g).2).1
    have hs : G.sg g * G.A g (G.r g) ≠ 0 := mul_ne_zero (by rcases G.side g with h | h <;> rw [h] <;> norm_num) hA.ne'
    have := r.1
    rw [h0, one_mul] at this
    exact hs this.symm

end abstract

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i j f g : Fin n} {col : Fin n → Fin m} {Ξ ρ Z q σ v : ℝ}
  {Q S : GridView m} {s z : ℝ × ℝ}

/-- A signal point is not on the middle column. -/
theorem ray_off (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) {p : ℝ × ℝ} {f : Team' l} {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k ≤ (palette col).card) (h : (geo ho hn col hle).Ray p Ξ f k 1) : p.1 ≠ 0 := fun h0 => by
  have hA := ((geo ho hn col hle).pos f k h1 h2).1
  have := h.1
  rw [h0, one_mul] at this
  rcases (geo ho hn col hle).side f with e | e <;> rw [e] at this <;> linarith

/-- **The first or the second phase**, with a bound from below for the targets. -/
def Stage (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) ∧ (∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y f) ∧
    ((geo ho hn col hle).One ρ Z (hts l x) (hts l y) (x l) (y l) ∨ Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l))

/-- The least height of a target, under `Quiet`. -/
theorem quiet_floor (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l))
    (hf : ∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y f) (hF : ∀ i, LastView col x i → y' i = y i) (hE : Evt col q x y x' y') :
    ∀ f, ρ - (palette col).card - 3 / 5 ≤ hts l y' f := by
  rcases hE with ⟨-, rfl⟩ | ⟨i, β, -, -, -, -, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact hf
  · exact hf
  · intro f
    by_cases hfi : f.1 = i
    · subst hfi
      rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq f hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hL, -⟩
      · show _ ≤ (y' f.1).2
        rw [hk, ← hy]; exact hf f
      · exact call_floor hC (call_low hI.1 hI.2 hC hS)
      · show _ ≤ (y' f.1).2
        rw [hF _ hL]; exact hf f
    · show _ ≤ (y' f.1).2
      rw [hne f.1 hfi]; exact hf f

/-- An event after which a lost leader would rest on the middle column: the phase is the old one. -/
theorem mid_event (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l))
    (hF : ∀ i, LastView col x i → y' i = y i) (hE : Evt col q x y x' y') (h0 : (x' l).1 = 0) (h1 : (y' l).1 = 0)
    (hL : (geo ho hn col hle).Lost ρ Ξ (hts l x') (hts l y') (x' l) (y' l)) :
    (geo ho hn col hle).Base ρ Z (hts l x') (hts l y') (x' l) (y' l) ∧
      ((geo ho hn col hle).One ρ Z (hts l x) (hts l y) (x l) (y l) → (geo ho hn col hle).One ρ Z (hts l x') (hts l y') (x' l) (y' l)) ∧
      (Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) → (geo ho hn col hle).Good Z (hts l x') (hts l y') (x' l) (y' l)) := by
  have hy2 := lost_mid hL h0 h1
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact ⟨hI.1, id, fun h => h.good h1⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
      obtain ⟨a, b, -⟩ := hI.go hM b0 b1
      rw [e1]
      exact ⟨a, b, fun h => good_mid (h.good h1) h1 (fun _ => le_rfl) hM h0⟩
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (hI.1.yx f) b0 b1 hi hne
      obtain ⟨a, b, -⟩ := hI.fall (fun f => (key f).1) fun f => (key f).2
      rw [e1] at h0 ⊢
      exact ⟨a, b, fun h => good_mid (β := 0) (h.good h1) h1 (fun f => (key f).1) ⟨by ring, by ring⟩ h0⟩
  · have same : y' = y → (geo ho hn col hle).Base ρ Z (hts l x') (hts l y') (x' l) (y' l) ∧
        ((geo ho hn col hle).One ρ Z (hts l x') (hts l y) (x' l) (y l) → (geo ho hn col hle).One ρ Z (hts l x') (hts l y') (x' l) (y' l)) ∧
        (Firm (geo ho hn col hle) ρ Z (hts l x') (hts l y) (x' l) (y l) → (geo ho hn col hle).Good Z (hts l x') (hts l y') (x' l) (y' l)) := by
      rintro rfl
      exact ⟨hI.1, id, fun h => h.good h1⟩
    by_cases hil : i = l
    · subst hil
      refine same (funext fun j => ?_)
      by_cases hj : j = i
      · rw [hj, hy2, hy]
      · exact hne j hj
    · have e2 : y' l = y l := hne l (Ne.symm hil)
      rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ', k, _, hC, -⟩ | ⟨hv, -⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j.1 = i
          · show (y' j.1).2 = (y j.1).2
            rw [hji, hy]; exact hk
          · show (y' j.1).2 = (y j.1).2
            rw [hne j.1 hji]
        rw [e1, e2]
        exact ⟨hI.1, id, fun h => h.good (e2 ▸ h1)⟩
      · exact absurd h0 (ray_off ho hn hle hC.rank.1 hC.rank.2 hC.sig)
      · refine same (funext fun j => ?_)
        by_cases hj : j = i
        · rw [hj]; exact hF i hv
        · exact hne j hj

/-- **One event under `Quiet`**: the second phase stays firm, with the same height. -/
theorem stage_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (hF : ∀ i, LastView col x i → y' i = y i) (h : Stage ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') :
    ∃ Z', Stage ho hn col hle ρ Z' x' y' ∧ (Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) →
      Z' = Z ∧ Firm (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l)) := by
  obtain ⟨hI, hf, hS⟩ := h
  have hf' := quiet_floor ho hn hle hc hl hW hq hI hf hF hE
  rcases SevenHeightFinal.evt_step ho hn hle hc h2 htw hl hW hq hI hE with ⟨Z', -, hI', hk⟩ | ⟨-, i, hL, -, hne, -⟩
  swap
  · exact absurd (hF i hL) hne
  have firm : ∀ Z', (geo ho hn col hle).Two ρ Z' (hts l x') (hts l y') (x' l) (y' l) →
      Firm (geo ho hn col hle) ρ Z' (hts l x') (hts l y') (x' l) (y' l) ∨
        (x' l).1 = 0 ∧ (y' l).1 = 0 ∧ (geo ho hn col hle).Lost ρ Z' (hts l x') (hts l y') (x' l) (y' l) := fun Z' hT => by
    rcases id hT.2.2 with g | L
    · exact .inl ⟨hT, .inl g⟩
    · by_cases h0 : (x' l).1 = 0
      · by_cases h1 : (y' l).1 = 0
        · exact .inr ⟨h0, h1, L⟩
        · exact .inl ⟨hT, .inr ⟨L, fun _ => h1⟩⟩
      · exact .inl ⟨hT, .inr ⟨L, fun h => absurd h h0⟩⟩
  by_cases hS2 : Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)
  · obtain ⟨rfl, hT⟩ := hk hS2.1
    suffices hh : Firm (geo ho hn col hle) ρ Z' (hts l x') (hts l y') (x' l) (y' l) from ⟨Z', ⟨hI', hf', .inr hh⟩, fun _ => ⟨rfl, hh⟩⟩
    rcases firm _ hT with h | ⟨h0, h1, L⟩
    · exact h
    · exact ⟨hT, .inl ((mid_event ho hn hle hc hl hW hq hI hF hE h0 h1 L).2.2 hS2)⟩
  · have hO := hS.resolve_right hS2
    rcases hI'.2 with h | hT
    · exact ⟨Z', ⟨hI', hf', .inl h⟩, fun h => absurd h hS2⟩
    · rcases firm _ hT with h | ⟨h0, h1, L⟩
      · exact ⟨Z', ⟨hI', hf', .inr h⟩, fun h => absurd h hS2⟩
      · obtain ⟨a, b, -⟩ := mid_event ho hn hle hc hl hW hq hI hF hE h0 h1 L
        exact ⟨Z, ⟨⟨a, .inl (b hO)⟩, hf', .inl (b hO)⟩, fun h => absurd h hS2⟩

/-! ## The state `Held` -/

/-- **The leader rests on `(0, Z)` and one follower `i` spoils every view but its own.**  The follower `i` is next to the middle column and more
than `1/4` below its right row, or at distance at least 3 and above it, with its place and with its target; the other followers at distance
at least 2 rest on their rows, those next to the middle are not above theirs; all are between `Z - κ - 3/4` and `Z - 3/2`. -/
structure Held (col : Fin n → Fin m) (Z : ℝ) (x y : Fin n → ℝ × ℝ) (l i : Fin n) : Prop where
  lead : Leads x 0 l
  ne : i ≠ l
  rest : x l = (0, Z) ∧ y l = x l
  foll : ∀ f, f ≠ l → (Z - (palette col).card - 3 / 4 ≤ (x f).2 ∧ (x f).2 ≤ Z - 3 / 2) ∧
    (Z - (palette col).card - 3 / 4 ≤ (y f).2 ∧ (y f).2 ≤ Z - 3 / 2) ∧
    (|(x f).1| ≤ 2 → (x f).2 ≤ rowOf col Z f ∧ (y f).2 ≤ rowOf col Z f)
  far : ∀ f, f ≠ l → f ≠ i → 1 < |(x f).1| → (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f
  spoil : (|(x i).1| ≤ 1 ∧ (x i).2 < rowOf col Z i - 1 / 4 ∧ (y i).2 < rowOf col Z i - 1 / 4) ∨
    (3 ≤ |(x i).1| ∧ rowOf col Z i < (x i).2 ∧ rowOf col Z i < (y i).2)

/-- With a target of the leader beside the middle column the state is `Way`. -/
theorem Held.out (h : Held col Z x y l i) (hy : ∀ f, f ≠ l → y' f = y f) (h1 : (y' l).1 ≠ 0) (h2 : (y' l).2 = Z) : Way col Z x y' l := by
  have x0 : (x l).1 = 0 := by rw [h.rest.1]
  have xZ : (x l).2 = Z := by rw [h.rest.1]
  have a0 : |(x l).1| ≤ |(y' l).1| := by rw [x0, abs_zero]; exact abs_nonneg _
  exact ⟨h.lead, fun f hf => by rw [hy f hf]; exact h.foll f hf, ⟨by rw [x0, zero_mul], h1, fun _ => ⟨xZ, h2, a0⟩, fun _ => .inl xZ, xZ.le,
    .inr (.inl ⟨h2, xZ, a0⟩)⟩⟩

theorem Held.two (h : Held col Z x y l i) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) :
    (geo ho hn col hle).Two Z Z (hts l x) (hts l x) (x l) (x l) := by
  have h5 : 5 ≤ n := by omega
  have dist : ∀ f (hf : f ≠ l), |(x f).1| = |(geo ho hn col hle).u ⟨f, hf⟩| := fun f hf =>
    col_dist ho hn col hle hc ((inner_ne ho h5 hc h.lead).2 hf) hf
  have xZ : (x l).2 = Z := by rw [h.rest.1]
  have x0 : (x l).1 = 0 := by rw [h.rest.1]
  refine ⟨fun f hf => ?_, fun f hf => ?_, .inr ⟨⟨i, h.ne⟩, ?_, 1, .inl rfl, .inr ⟨⟨by rw [x0, mul_zero], le_rfl⟩, rfl, by linarith,
    fun _ => xZ.ge, fun _ _ => ?_⟩⟩⟩
  · have d : |(x f.1).1| = 2 := (dist f.1 f.2).trans hf
    by_cases hfi : f.1 = i
    · rw [hfi] at d
      rcases h.spoil with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [d] at a <;> norm_num at a
    · exact (h.far f.1 f.2 hfi (by rw [d]; norm_num)).1
  · have d : |(x f.1).1| = 1 := (dist f.1 f.2).trans hf
    exact ((h.foll f.1 f.2).2.2 (by rw [d]; norm_num)).1
  · rcases h.spoil with ⟨-, a, -⟩ | ⟨a, b, -⟩
    · refine .inl (?_ : (x i).2 < rowOf col Z i)
      linarith
    · exact .inr ⟨by rw [← dist i h.ne]; exact a, by show (x i).2 < Z; linarith [(h.foll i h.ne).1.2], b⟩
  · have B := ((geo ho hn col hle).pos ⟨i, h.ne⟩ _ ((geo ho hn col hle).rank ⟨i, h.ne⟩).1 ((geo ho hn col hle).rank ⟨i, h.ne⟩).2).2.1
    rw [xZ, sub_self]; exact B

/-- **No robot but `i` has a sound view**, whatever colour it takes for its own. -/
theorem Held.dark (h : Held col Z x y l i) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hij : i ≠ j)
    (hV : View col x j v S) : ¬ Sound n (palette col) S := fun hS => by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  have x0 : (x l).1 = 0 := by rw [h.rest.1]
  have hin : Inner n (x i).1 := (inner_ne ho h5 hc hl).2 h.ne
  have hmem : (((x i).1, (x i).2 - v), col i) ∈ S := by
    obtain ⟨c, h1, h2⟩ := hV.all i
    rwa [h2 hin hij] at h1
  have hlow := (h.foll i h.ne).1.2
  rcases (sound_height ho hn hle hc hl x0 (h.two ho hn hle hc) hV hS).2 with ⟨-, hgood, -⟩ | ⟨hF, -⟩
  · rcases hgood _ hmem (foll_of hin) with (a | a) | ⟨b, hb', -, -, l', hl', hw', a⟩
    · have a : (x i).2 - v = Z - v := a
      linarith
    · have a : (x i).2 - v = Z - v - ((rk (palette col) (col i) : ℕ) + 1 / 2) := a
      have a : (x i).2 = rowOf col Z i := by show _ = Z - ((rk (palette col) (col i) : ℕ) + 1 / 2); linarith
      rcases h.spoil with ⟨-, b, -⟩ | ⟨-, b, -⟩ <;> linarith
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j', hj, -⟩ := hV.back l' hl'
      have hjl : j' = l := lead_one h5 hc (show Leads x 0 j' from ⟨hb', by rw [hj] at hw'; exact hw'⟩) hl
      refine (SevenRow.sig_circle ho (onCol_of h5 hc hin) (foll_of hin) (rk_pos (mem_palette col i)) (rk_le _ _) (Z - v)).2.2 ?_
      have a : l'.1 = sig n (palette col).card 0 (Z - v) (x i).1 (rk (palette col) (col i)) := a
      rw [← a, hj, hjl]; exact x0
  · have offi : off (palette col) (Z - v) (((x i).1, (x i).2 - v), col i) = (x i).2 - rowOf col Z i := by
      show (x i).2 - v - (Z - v - ((rk (palette col) (col i) : ℕ) + 1 / 2)) = (x i).2 - (Z - ((rk (palette col) (col i) : ℕ) + 1 / 2))
      ring
    obtain ⟨b1, b2⟩ := hF _ hmem (foll_of hin)
    rw [offi] at b1 b2
    have b1 := (abs_le.1 b1).1
    rcases h.spoil with ⟨-, a, -⟩ | ⟨-, a, -⟩
    · linarith
    · obtain ⟨-, ⟨b, -, -, -, -, hb', -, hsg⟩, -⟩ := b2 (by linarith : (x i).2 - rowOf col Z i > 0).ne'
      obtain rfl := (base_odd ho).1 hb'
      rcases hsg with ⟨h', -⟩ | ⟨-, h'⟩
      · rw [offi] at h'; linarith
      · exact absurd (own_zero _) h'

/-- **A look of the resting leader leads it `1/2` sideways.** -/
theorem Held.break (h : Held col Z x y l i) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s) : s = (σ / 2, 0) := by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  have hb : Base n 0 := (base_odd ho).2 rfl
  have x0 : (x l).1 = 0 := by rw [h.rest.1]
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, b, hb', -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ m1
  · exact absurd ⟨_, (waitAt_iff hv).1 h⟩ m2
  · exact absurd hl.2 (h 0 hb)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c', hc', hS⟩, -⟩ | ⟨-, w, ⟨⟨p, hp, hpf, hw⟩, -⟩, hs⟩
  · exact absurd hS (h.dark ho hn hle hc h.ne (view_insert hQ hc'))
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  rw [hT] at hp
  obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
  have hw : (x j).2 - (x l).2 = w := hw
  have := (h.foll j hj).1.2
  have hxl : (x l).2 = Z := by rw [h.rest.1]
  have hw' : w ≤ -(3 / 2) := by linarith
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rw [x0] at hs
  have o0 : offs 0 (0 : ℝ) = 0 := by rw [offs_mid, abs_zero]
  unfold BreakAt at hs
  rw [o0] at hs
  rcases hs with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · norm_num at h
  · linarith
  · rw [hs]; unfold outward; rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]
  · exact absurd ⟨by norm_num, by linarith⟩ h

/-- **A look of a follower while the leader is on the middle column**: it stays, or it stays within `1/4` below the row of the colour that it
takes for its own.  The proof is that of `SevenPendingView.column_look`, whose statement says less. -/
theorem own_look (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h : Way col Z x y l) (x0 : (x l).1 = 0)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hil : i ≠ l) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) (y' i) s) :
    (y' i).2 = (x i).2 ∨ ∃ c ∈ palette col, (row Z (rk (palette col) c) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Z (rk (palette col) c)) ∧
      row Z (rk (palette col) c) - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ row Z (rk (palette col) c) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hl := h.lead
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have hi := inn i hil
  have stay : s = ((x i).1, 0) → (y' i).2 = (x i).2 ∨ ∃ c ∈ palette col,
      (row Z (rk (palette col) c) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Z (rk (palette col) c)) ∧
      row Z (rk (palette col) c) - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ row Z (rk (palette col) c) := fun e' => by
    rw [e'] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact .inl (le_antisymm c3 c2)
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
    have b1 : R - 1 / 4 ≤ (x i).2 := by
      have b := (hall _ (Finset.mem_insert_self _ _) (foll_of hi)).1
      rw [offi] at b
      linarith [(abs_le.1 b).1]
    have b2 : (x i).2 ≤ R := by
      by_cases h : (x i).2 = R
      · exact h.le
      · have := (call _ (Finset.mem_insert_self _ _) (foll_of hi) (by rw [offi]; exact sub_ne_zero.2 h)).1
        rw [offi] at this; linarith
    have fin : R - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ R → (y' i).2 = (x i).2 ∨ ∃ c ∈ palette col,
        (row Z (rk (palette col) c) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Z (rk (palette col) c)) ∧
        row Z (rk (palette col) c) - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ row Z (rk (palette col) c) := fun a => .inr ⟨c, hcK, ⟨b1, b2⟩, a⟩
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

/-- **One event keeps `Held`**, or it is a look of the leader and gives `Way`. -/
theorem Held.next (h : Held col Z x y l i) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (hq : 0 ≤ q) (hE : Evt col q x y x' y') : Held col Z x' y' l i ∨ Way col Z x' y' l := by
  have h5 : 5 ≤ n := by omega
  have hl := h.lead
  have hl' : Leads x' 0 l := same_lead h5 hc hc' hl
  obtain ⟨hx, hyl⟩ := h.rest
  have x0 : (x l).1 = 0 := by rw [hx]
  have xZ : (x l).2 = Z := by rw [hx]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have inn' : ∀ g, g ≠ l → Inner n (x' g).1 := fun g h => (inner_ne ho h5 hc' hl').2 h
  have abscissa : ∀ f, f ≠ l → (x' f).1 = (x f).1 := fun f hf => by rw [inner_at h5 hc (inn f hf), inner_at h5 hc' (inn' f hf)]
  rcases hE with ⟨rfl, rfl⟩ | ⟨j, β, b0, b1, hj, hne, rfl⟩ | ⟨j, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact .inl h
  · left
    by_cases hjl : j = l
    · subst hjl
      have e1 : x' = x := funext fun k => by
        by_cases hk : k = j
        · rw [hk, hj, hyl]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
        · exact hne k hk
      rw [e1]; exact h
    · have e1 : x' l = x l := hne l (Ne.symm hjl)
      have e2 : (x' j).2 = (1 - β) * (x j).2 + β * (y' j).2 := by rw [hj, part_snd]; ring
      have c1 := sub_nonneg.2 b1
      have up : ∀ L, (x j).2 ≤ L → (y' j).2 ≤ L → (x' j).2 ≤ L := fun L c c' => by
        rw [e2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 c), mul_nonneg b0 (sub_nonneg.2 c')]
      have dn : ∀ L, L ≤ (x j).2 → L ≤ (y' j).2 → L ≤ (x' j).2 := fun L c c' => by
        rw [e2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 c), mul_nonneg b0 (sub_nonneg.2 c')]
      refine ⟨hl', h.ne, ⟨by rw [e1, hx], by rw [e1, hyl]⟩, fun f hf => ?_, fun f hf hfi hd => ?_, ?_⟩
      · obtain ⟨⟨a1, a2⟩, a3, a5⟩ := h.foll f hf
        rw [abscissa f hf]
        by_cases hfj : f = j
        · subst hfj
          exact ⟨⟨dn _ a1 a3.1, up _ a2 a3.2⟩, a3, fun h => ⟨up _ (a5 h).1 (a5 h).2, (a5 h).2⟩⟩
        · rw [hne f hfj]; exact ⟨⟨a1, a2⟩, a3, a5⟩
      · rw [abscissa f hf] at hd
        obtain ⟨a1, a2⟩ := h.far f hf hfi hd
        by_cases hfj : f = j
        · subst hfj
          exact ⟨le_antisymm (up _ a1.le a2.le) (dn _ a1.ge a2.ge), a2⟩
        · rw [hne f hfj]; exact ⟨a1, a2⟩
      · rw [abscissa i h.ne]
        by_cases hij : i = j
        · subst hij
          rcases h.spoil with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩
          · exact .inl ⟨a, (up _ (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt a1 a2), a2⟩
          · exact .inr ⟨a, (lt_min a1 a2).trans_le (dn _ (min_le_left _ _) (min_le_right _ _)), a2⟩
        · rw [hne i hij]; exact h.spoil
  · by_cases hjl : j = l
    · subst hjl
      rw [h.break ho hn hle hc hQ hst] at hT
      obtain ⟨β, -, -, hz, -⟩ := hT
      have e2 : (y' j).2 = Z := by rw [hz, part_snd, xZ]; ring
      by_cases h1 : (y' j).1 = 0
      · left
        have e1 : y' = y := funext fun k => by
          by_cases hk : k = j
          · rw [hk, hyl, hx]; exact Prod.ext h1 e2
          · exact hne k hk
        rw [e1]; exact h
      · exact .inr (h.out hne h1 e2)
    · left
      have key : (y' j).2 = (x' j).2 ∨ j = i ∧ ∃ c ∈ palette col,
          (row Z (rk (palette col) c) - 1 / 4 ≤ (x' j).2 ∧ (x' j).2 ≤ row Z (rk (palette col) c)) ∧
          row Z (rk (palette col) c) - 1 / 4 ≤ (y' j).2 ∧ (y' j).2 ≤ row Z (rk (palette col) c) := by
        obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
        by_cases hji : j = i
        · subst hji
          exact (own_look ho hn hle hc (h.out (y' := Function.update y l (1, Z)) (fun f hf => Function.update_of_ne hf _ _)
            (by rw [Function.update_self]; norm_num) (by rw [Function.update_self])) x0 m2 hq hjl hQ hst hT).imp id fun h => ⟨rfl, h⟩
        · left
          have hL : ¬ Lit col x' j := by
            rintro (hH | ⟨S, hV, hS⟩)
            · exact m1 hH
            · exact h.dark ho hn hle hc (Ne.symm hji) hV hS
          rw [dark_stays hL m2 hQ hst (inn j hjl)] at hT
          obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x' j).2) hq (by rwa [sub_self]) le_rfl
          exact le_antisymm c3 c2
      refine ⟨hl, h.ne, ⟨hx, by rw [hne l (Ne.symm hjl)]; exact hyl⟩, fun f hf => ?_, fun f hf hfi hd => ?_, ?_⟩
      · by_cases hfj : f = j
        · subst hfj
          obtain ⟨a1, -, a5⟩ := h.foll f hf
          rcases key with k | ⟨rfl, c, hcK, ⟨k1, k2⟩, k3, k4⟩
          · rw [k]; exact ⟨a1, a1, fun h => ⟨(a5 h).1, (a5 h).1⟩⟩
          · have g1 : (1 : ℝ) ≤ (rk (palette col) c : ℕ) := by exact_mod_cast rk_pos hcK
            have g2 : ((rk (palette col) c : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
            have g3 : row Z (rk (palette col) c) = Z - ((rk (palette col) c : ℕ) + 1 / 2) := rfl
            refine ⟨a1, ⟨by linarith, by linarith⟩, fun hd => ⟨(a5 hd).1, ?_⟩⟩
            rcases h.spoil with ⟨-, b, -⟩ | ⟨b, -⟩
            · have g4 : rowOf col Z f = Z - ((rk (palette col) (col f) : ℕ) + 1 / 2) := rfl
              have : (rk (palette col) (col f) : ℝ) ≤ (rk (palette col) c : ℕ) := by
                by_contra hlt
                push Not at hlt
                linarith
              linarith
            · linarith
        · rw [hne f hfj]; exact h.foll f hf
      · obtain ⟨a1, a2⟩ := h.far f hf hfi hd
        by_cases hfj : f = j
        · subst hfj
          rcases key with k | ⟨k, -⟩
          · exact ⟨a1, k.trans a1⟩
          · exact absurd k hfi
        · rw [hne f hfj]; exact ⟨a1, a2⟩
      · by_cases hij : i = j
        · subst hij
          rcases key with k | ⟨-, c, hcK, ⟨k1, k2⟩, k3, k4⟩
          · rw [k]
            exact h.spoil.imp (fun ⟨a, b, _⟩ => ⟨a, b, b⟩) fun ⟨a, b, _⟩ => ⟨a, b, b⟩
          · have g3 : row Z (rk (palette col) c) = Z - ((rk (palette col) c : ℕ) + 1 / 2) := rfl
            have g4 : rowOf col Z i = Z - ((rk (palette col) (col i) : ℕ) + 1 / 2) := rfl
            rcases h.spoil with ⟨a, b, -⟩ | ⟨a, b, -⟩
            · have : rk (palette col) (col i) < rk (palette col) c := by
                have : ((rk (palette col) (col i) : ℕ) : ℝ) < (rk (palette col) c : ℕ) := by linarith
                exact_mod_cast this
              have : ((rk (palette col) (col i) : ℕ) : ℝ) + 1 ≤ (rk (palette col) c : ℕ) := by exact_mod_cast this
              exact .inl ⟨a, b, by linarith⟩
            · have : rk (palette col) c < rk (palette col) (col i) := by
                have : ((rk (palette col) c : ℕ) : ℝ) < (rk (palette col) (col i) : ℕ) := by linarith
                exact_mod_cast this
              have : ((rk (palette col) c : ℕ) : ℝ) + 1 ≤ (rk (palette col) (col i) : ℕ) := by exact_mod_cast this
              exact .inr ⟨a, b, by linarith⟩
        · rw [hne i hij]; exact h.spoil

/-- **The state at a last view of a follower that is not at home while the leader rests**, in the second phase. -/
theorem held_of (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (h : Stage ho hn col hle ρ Z x y) (hF : Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)) (hil : i ≠ l)
    (hV : LastView col x i) (hy : y l = x l) (hH : ¬ AtHome col x Z i) : Held col Z x y l i := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨hI, hf, -⟩ := h
  have hB := hI.1
  obtain ⟨hx, hrows, -, c, hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hB hF.1 hil hV
  have x0 : (x l).1 = 0 := by rw [hx]
  have hG := hF.good (by rw [hy]; exact x0)
  have dist : ∀ f (h : f ≠ l), |(x f).1| = |(geo ho hn col hle).u ⟨f, h⟩| := fun f h =>
    col_dist ho hn col hle hc ((inner_ne ho h5 hc hl).2 h) h
  have hyx : ∀ f, f ≠ l → (y f).2 ≤ (x f).2 := fun f hf => hB.yx ⟨f, hf⟩
  have hhigh := hB.high
  refine ⟨hl, hil, ⟨hx, hy⟩, fun f hfl => ?_, fun f hfl hfi hd => (hrows f hfl hfi).2.2.2.2.resolve_left hd.ne', ?_⟩
  · have k1 : ρ - (palette col).card - 3 / 5 ≤ (y f).2 := hf ⟨f, hfl⟩
    have k2 := hyx f hfl
    have k3 : (x f).2 ≤ Z - 3 / 2 := by
      by_cases hfi : f = i
      · rw [hfi]; exact a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
      · exact (hrows f hfl hfi).2.2.2.1.trans (rowOf_le col Z f)
    refine ⟨⟨by linarith, k3⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
    have k5 : (x f).2 ≤ rowOf col Z f := by
      rw [dist f hfl] at h
      rcases (geo ho hn col hle).cols ⟨f, hfl⟩ with u | u | u
      · exact hF.1.2.1 ⟨f, hfl⟩ u
      · exact (hF.1.1 ⟨f, hfl⟩ u).le
      · linarith
    exact ⟨k5, k2.trans k5⟩
  · rw [dist i hil]
    rcases (geo ho hn col hle).cols ⟨i, hil⟩ with u | u | u
    · have k5 : (x i).2 ≤ rowOf col Z i := hF.1.2.1 ⟨i, hil⟩ u
      have k6 : (x i).2 < rowOf col Z i - 1 / 4 := by
        by_contra hlt
        exact hH ⟨not_lt.1 hlt, k5⟩
      exact .inl ⟨u.le, k6, (hyx i hil).trans_lt k6⟩
    · exact absurd (home_two ho hn hle hc hl hF.1 hil ((dist i hil).trans u)) hH
    · have k5 : rowOf col Z i ≤ (y i).2 := hB.tgt ⟨i, hil⟩ (by linarith)
      have k6 := hyx i hil
      have k7 : rowOf col Z i < (x i).2 := by
        refine lt_of_le_of_ne (k5.trans k6) fun h => hH ?_
        unfold AtHome; rw [← h]; constructor <;> linarith
      refine .inr ⟨u, k7, ?_⟩
      by_contra hlt
      have : (x i).2 ≤ rowOf col Z i := good_far hG x0 u (not_lt.1 hlt)
      linarith

/-! ## With `Open` there is no last view in the second phase -/

/-- All followers on their right rows and the leader on a ray: a view of the final phase. -/
theorem all_right (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (h : ∀ f : Team' l, hts l x f = (geo ho hn col hle).ro Z f) {a : Team' l} {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hr : (geo ho hn col hle).Ray (x l) Z a ((geo ho hn col hle).r a) t) : FinX col x := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl (Ξ := Z) ⟨fun f => .inr (.inl (h f)), a, t, ht, hr, fun _ g _ => h g⟩
  have hV := view_lead (col := col) x l (mem_palette col l)
  have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
    split_ifs with h
    · rw [h]
    · rfl
  rw [e1] at hV
  refine .inl ⟨l, 0, _, Z, hV, ?_⟩
  rcases hI.1 with ⟨hS, hO⟩ | hF
  swap
  · exact inFinal_of hF hI.2
  have hR := (Five.orderly_inService hS hO).2.2
  have right : ∀ q ∈ Finset.univ.image (fun j => (x j, col j)), Foll n q.1.1 → Right (palette col) Z q := fun q hq hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact h ⟨j, fun e' => hf 0 hl.1 (by rw [e']; exact hN)⟩
  refine ⟨fun q hq hf => ?_, fun b hb q hq hw => .inr (.inr (.inr ⟨right, .inl (hR b hb q hq hw)⟩))⟩
  have h0 : off (palette col) Z q = 0 := sub_eq_zero.2 (right q hq hf)
  exact ⟨by rw [h0, abs_zero]; norm_num, fun h => absurd h0 h⟩

/-- **Somebody still waits, or the leader is off the middle column**: a follower at distance at least 3 has a target at most `1/10` below the
row `ρ`; or the leader has its place and its target beside the middle column. -/
def High (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  (∃ g : Team' l, 3 ≤ |(geo ho hn col hle).u g| ∧ ρ - 1 / 10 ≤ hts l y g) ∨ (x l).1 ≠ 0 ∧ (y l).1 ≠ 0

/-- **One event keeps `High`** while no view of the final phase occurs. -/
theorem high_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    (hq : 0 ≤ q) (h : SevenPendingView.First ho hn col hle ρ Z x y ∨ Ordered ho hn col hle ρ Z x y ∨ Away ho hn col hle ρ Z x y)
    (hH : High ho hn col hle ρ x y) (hE : Evt col q x y x' y') : High ho hn col hle ρ x' y' := by
  set G := geo ho hn col hle with hG
  have hB : G.Base ρ Z (hts l x) (hts l y) (x l) (y l) := by
    rcases h with h | h | h
    · exact h.1
    · exact h.1.base
    · exact h.1.base
  by_cases hA : ∃ g : Team' l, 3 ≤ |G.u g| ∧ ρ - 1 / 10 ≤ hts l y g
  · obtain ⟨g, g3, hg⟩ := hA
    rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, -, -, -, -, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
    · exact .inl ⟨g, g3, hg⟩
    · exact .inl ⟨g, g3, hg⟩
    · by_cases hgi : g.1 = i
      swap
      · exact .inl ⟨g, g3, by show _ ≤ (y' g.1).2; rw [hne g.1 hgi]; exact hg⟩
      subst hgi
      rcases foll_event ho hn hle hc hl hW hF hq g hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
      · exact .inl ⟨g, g3, by show _ ≤ (y' g.1).2; rw [hk, ← hy]; exact hg⟩
      · have hp := ray_off ho hn hle hC.rank.1 hC.rank.2 hC.sig
        refine .inr ⟨hp, ?_⟩
        rw [hne l (Ne.symm g.2)]
        rcases h with ⟨h1, -, h3⟩ | ⟨h1, h3, -⟩ | h
        · exact absurd g3 (h3.not_far h1 hC hS)
        · obtain ⟨r1, r2⟩ := hC.rank
          obtain rfl := hC.fixed h1.two (by linarith [(h3.high h1.base).1, h1.base.high])
          obtain ⟨f, a, a', -, ha, ha', r, r', d, -⟩ := h3
          obtain ⟨rfl, rfl, rfl⟩ := hC.sig.inj r r1 r2 (G.rank f).1 (G.rank f).2 one_pos ha.1
          rcases d with d | d
          · obtain rfl : a' = 1 := le_antisymm ha'.2 d
            exact ray_off ho hn hle r1 r2 r'
          · linarith [hB.yx g, G.ro_le (Z := Ξ) g, hB.high]
        · exact lost_off h.2.1 hp
  · obtain ⟨p0, q0⟩ := hH.resolve_left hA
    have h := h.resolve_left fun h => by
      obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
      exact hA ⟨g, hg.ge, h.2.2.1 g hg.ge⟩
    rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
    · exact .inr ⟨p0, q0⟩
    · refine .inr ⟨?_, q0⟩
      by_cases hil : i = l
      swap
      · rw [hne l (Ne.symm hil)]; exact p0
      subst hil
      have side : 0 ≤ (x i).1 * (y' i).1 := by
        rcases h with ⟨-, h, -⟩ | h
        · obtain ⟨f, a, a', -, ha, ha', r, r', -⟩ := h
          have e1 : (x i).1 * (y' i).1 = a * a' * (G.A f (G.r f)) ^ 2 * (G.sg f * G.sg f) := by rw [r.1, r'.1]; ring
          rw [e1, G.sg_mul, mul_one]
          exact mul_nonneg (mul_nonneg ha.1 ha'.1) (sq_nonneg _)
        · exact lost_side h.2.1
      have e3 := SevenRow.abs_mix side b0 b1
      have e4 : (x' i).1 = (x i).1 + β * ((y' i).1 - (x i).1) := by rw [hi, part_fst]
      refine abs_pos.1 ?_
      rw [e4, e3]
      have k1 := abs_pos.2 p0
      have k2 := abs_pos.2 q0
      rcases b1.lt_or_eq with b | b
      · nlinarith [mul_pos (sub_pos.2 b) k1, mul_nonneg b0 k2.le]
      · rw [b]; linarith
    · by_cases hil : i = l
      swap
      · exact .inr ⟨p0, by rw [hne l (Ne.symm hil)]; exact q0⟩
      subst hil
      rcases h with h | h
      swap
      · exact .inr ⟨p0, lost_off (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq h (.inr (.inr ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩))).2.1 p0⟩
      obtain ⟨hs, hG', hfr⟩ := h
      rcases good_look ho hn hle hc h2 htw hl hW hF hs hG' hy hne hQ hst hT with hS | hS
      swap
      · exact .inr ⟨p0, lost_off hS.2.1 p0⟩
      refine .inr ⟨p0, fun z0 => ?_⟩
      obtain ⟨hV, f, t, t', ht, ht', r, r', -, d2, -⟩ := hS
      have A := (G.pos f (G.r f) (G.rank f).1 (G.rank f).2).1
      have hsg : G.sg f * G.A f (G.r f) ≠ 0 := mul_ne_zero (by rcases G.side f with h | h <;> rw [h] <;> norm_num) A.ne'
      have t0 : t' = 0 := (mul_eq_zero.1 (r'.1.symm.trans z0)).resolve_right hsg
      subst t0
      have tpos : 0 < t := lt_of_le_of_ne ht.1 fun h => p0 (by rw [r.1, ← h, zero_mul])
      refine hF (all_right ho hn hle hc h2 htw hl (fun g => ?_) ht r)
      have near : hts i x' g ≤ G.ro Z g → hts i x' g = G.ro Z g := fun hle' => by
        rcases hV g with c | c | ⟨c, -⟩
        · have c : hts i x' g = Z := c
          linarith [G.ro_le (Z := Z) g]
        · exact c
        · have c : G.ro Z g < hts i x' g := c
          linarith
      rcases G.cols g with u | u | u
      · exact near (hs.one g u)
      · exact hs.two g u
      · rcases hfr.1 g u with c | c | ⟨c, -⟩
        · exact absurd ⟨g, u, c⟩ hA
        · exact near c
        · obtain ⟨-, rfl, -⟩ := c.inj r (G.rank g).1 (G.rank g).2 (G.rank f).1 (G.rank f).2 one_pos ht.1
          exact d2 tpos

/-- Then no robot has a last view. -/
theorem high_none (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (h : Ordered ho hn col hle ρ Z x y ∨ Away ho hn col hle ρ Z x y) (hH : High ho hn col hle ρ x y) (i : Fin n) : ¬ LastView col x i := fun hV => by
  have hs : Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) := h.elim (·.1) (·.1)
  have hTwo : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hs.two, hs.one, h.imp (·.2.1) (·.2.1)⟩
  have rows : x l = (0, Z) ∧ ∀ f, f ≠ l → (x f).2 ≤ Z - 3 / 2 := by
    by_cases hil : i = l
    · subst hil
      obtain ⟨hx, hrows, -⟩ := view_rows ho hn hle hc hl hs.base hTwo hV
      exact ⟨hx, fun f hf => (hrows f hf).2.2.2.1.trans (rowOf_le col Z f)⟩
    · obtain ⟨hx, hrows, -, c, hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hs.base hTwo hil hV
      refine ⟨hx, fun f hf => ?_⟩
      by_cases hfi : f = i
      · rw [hfi]; exact a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
      · exact (hrows f hf hfi).2.2.2.1.trans (rowOf_le col Z f)
  rcases hH with ⟨g, -, hg⟩ | ⟨h0, -⟩
  · have a : (y g.1).2 ≤ (x g.1).2 := hs.base.yx g
    have b : ρ - 1 / 10 ≤ (y g.1).2 := hg
    linarith [rows.2 g.1 g.2, hs.base.high]
  · exact h0 (by rw [rows.1])

end grid

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z : ℝ} {s t a b T N k : ℕ}

/-- Epochs counted from an earlier time. -/
theorem epochs_early (h : r.EpochsBetween (k + 1) s T) (hb : b ≤ s) : r.EpochsBetween (k + 1) b T := by
  obtain ⟨u, h1, h2⟩ := h
  exact ⟨u, ⟨hb.trans h1.1, fun i => by
    obtain ⟨a, d, h3, h4⟩ := h1.2 i
    exact ⟨a, d, hb.trans h3, h4⟩⟩, h2⟩

/-- **From `Held` the start ends in a complete break that is settled**, within `3 + 2 N` epochs, whatever robot acts first. -/
theorem held_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt b) (aimAt r b)) {l i : Fin w.1.n} (h : Held w.1.col Z (placesAt r α c b) (aimsAt r α c b) l i)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + (1 + (1 + N + N))) b T) :
    ∃ u, b ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := div_pos hδ hFr.1
  have fr : ∀ t ≥ b, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c b hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  have hle : ((e l : ℕ) : ℝ) = half w.1.n := by linarith [((lead_iff h5 (hc b le_rfl)).1 h.lead).2]
  have key : ∀ t ≥ b, Held w.1.col Z (placesAt r α c t) (aimsAt r α c t) l i ∨
      ∃ u, b ≤ u ∧ u ≤ t ∧ Way w.1.col Z (placesAt r α c u) (aimsAt r α c u) l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl h
    | succ t ht ih =>
      rcases ih with ih | ⟨u, a1, a2, a3⟩
      · rcases ih.next ho hn hle (hc t ht) (hc (t + 1) (by omega)) hq.le (unit_event hδ hr h5 h2 (fr t ht)).2.1 with a | a
        · exact .inl a
        · exact .inr ⟨t + 1, by omega, le_rfl, a⟩
      · exact .inr ⟨u, a1, by omega, a3⟩
  obtain ⟨C, hC, hCT⟩ := epochs_add 1 hT
  obtain ⟨C', hC1, hC2⟩ := hC
  have hC2 : C' ≤ C := hC2
  obtain ⟨v, v', bv, vv, vC, hv, -⟩ := hC1.2 l
  obtain ⟨u, a1, a2, a3⟩ : ∃ u, b ≤ u ∧ u ≤ C ∧ Way w.1.col Z (placesAt r α c u) (aimsAt r α c u) l := by
    rcases key v bv with hH | ⟨u, a1, a2, a3⟩
    swap
    · exact ⟨u, a1, by omega, a3⟩
    refine ⟨v + 1, by omega, by omega, ?_⟩
    obtain ⟨e1, hyl, e3, Q, σ, z, hσ, hQ, hst, hTo⟩ := look_sign hδ hr h5 h2 (fr v bv) hv
    rw [hH.break ho hn hle (hc v bv) hQ hst] at hTo
    have x0 : (placesAt r α c v l).1 = 0 := by rw [hH.rest.1]
    have xZ : (placesAt r α c v l).2 = Z := by rw [hH.rest.1]
    obtain ⟨g1, -, g3, -⟩ := toward_side (r := 1 / 2) hq.le hTo (by rw [x0, zero_mul])
      (by rcases hσ with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos])
    obtain ⟨-, -, g5⟩ := g3 (by rw [x0, abs_zero]; norm_num)
    have y0 : (aimsAt r α c (v + 1) l).1 ≠ 0 := fun h => by
      rw [h, x0, abs_zero] at g5
      rcases le_max_iff.1 g5 with g5 | g5 <;> linarith
    rw [e1]
    exact hH.out e3 y0 (g1.trans xZ)
  rw [Nat.add_comm 1 (1 + N + N)] at hCT
  have hT' := epochs_early hCT a2
  rw [Nat.add_comm (1 + N + N) 1] at hT'
  obtain ⟨u', c1, c2, c3⟩ := way_over hδ hr ho hn h2 (fr u a1) a3 hN hT'
  exact ⟨u', a1.trans c1, c2, c3⟩

/-- A call of a follower at distance at least 3 ends the first phase. -/
theorem far_not_one (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n)
    (hc : Cells (placesAt r α c a) e) (hl : Leads (placesAt r α c a) 0 l) (hq : 0 ≤ δ / α)
    (hE : Evt w.1.col (δ / α) (placesAt r α c a) (aimsAt r α c a) (placesAt r α c (a + 1)) (aimsAt r α c (a + 1)))
    (ha : s ≤ a) (hO : SevenHeightFinal.Quiet r α c s (a + 1)) (hC : FarCall r α c ρ a)
    (hB : (geo ho hn w.1.col hle).Base ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l)) :
    ¬ (geo ho hn w.1.col hle).One ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) := fun h1 => by
  obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
  obtain ⟨g, hg, hg2, hg3⟩ := hC
  have hne := (inner_ne ho (by omega) hc hl).1 hg
  have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
    rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
    rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
  rcases hg3 with hg3 | hg3
  · exact absurd (h1.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
  · exact hF g (fun h => hg3 (by rw [h])) (SevenHeightFinal.one_far ho hn hle hc hl hW hq hB h1 hE hne hu hg3)

/-- The state at the start `Dropped`. -/
theorem dropped_first (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n)
    (hc : Cells (placesAt r α c s) e) (hl : Leads (placesAt r α c s) 0 l) (hD : Dropped r α c ρ s)
    (hI : (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c s)) (hts l (aimsAt r α c s)) (placesAt r α c s l) (aimsAt r α c s l)) :
    SevenPendingView.First ho hn w.1.col hle ρ Z (placesAt r α c s) (aimsAt r α c s) := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hf : ∀ f : Team' l, ρ - 1 / 10 ≤ hts l (aimsAt r α c s) f := fun f => (hD.1.2 f.1 ((inner_ne ho (by omega) hc hl).2 f.2)).1
  refine ⟨hI.1, fun f => by linarith [hf f], hI.2.resolve_right fun h => ?_⟩
  obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  linarith [hf g, hI.1.yx g, h.1 g hg, (geo ho hn w.1.col hle).ro_le (Z := Z) g, hI.1.high]

/-- **After a call of a follower at distance at least 3 the second phase is firm** while `Quiet`. -/
theorem run_firm (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : SevenHeightFinal.Quiet r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n) (Z : ℝ),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l) ∧
      ∀ t ≥ a, SevenHeightFinal.Quiet r α c s t → Stage ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∧
        Firm (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) := by
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  have next : ∀ {t Z}, s ≤ t → SevenHeightFinal.Quiet r α c s (t + 1) → Stage ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) →
      ∃ Z', Stage ho hn w.1.col hle ρ Z' (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ∧
        (Firm (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) → Z' = Z ∧
          Firm (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c (t + 1))) (hts l (aimsAt r α c (t + 1))) (placesAt r α c (t + 1) l)
            (aimsAt r α c (t + 1) l)) := fun {t Z} ht hO h => by
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    exact stage_next ho hn hle hc h2 w.2.2.2 hl hW hq (fun i hL => by by_contra hne; exact hF i hne hL) h hE
  have stage : ∀ t ≥ s, SevenHeightFinal.Quiet r α c s t → ∃ Z, Stage ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hO
      obtain ⟨Z, hI⟩ := h3 s le_rfl hO
      obtain ⟨hc, hl, -⟩ := h1 s le_rfl
      obtain ⟨-, k1, k2⟩ := dropped_first ho hn hle hc hl hD hI
      exact ⟨Z, hI, k1, .inl k2⟩
    | succ t ht ih =>
      intro hO
      obtain ⟨Z, h⟩ := ih (hO.sub (Nat.le_succ t))
      obtain ⟨Z', h, -⟩ := next ht hO h
      exact ⟨Z', h⟩
  obtain ⟨Z, hZ⟩ := stage a ha (hO.sub (Nat.le_succ a))
  obtain ⟨hc, hl, hE⟩ := h1 a ha
  have start := hZ.2.2.resolve_left (far_not_one ho hn hle hc hl hq hE ha hO hC hZ.1.1)
  refine ⟨e, l, hle, Z, fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨hZ, start⟩
  | succ t ht ih =>
    intro hO'
    obtain ⟨i1, i2⟩ := ih (hO'.sub (Nat.le_succ t))
    obtain ⟨Z', a1, a2⟩ := next (ha.trans ht) hO' i1
    obtain ⟨rfl, a3⟩ := a2 i2
    exact ⟨a1, a3⟩

/-- **A last view of a robot not at home while the leader rests**, for odd `n ≥ 7`.  Hypotheses about the run: `Dropped` at `s`; `Quiet` up to
`t` (no complete break, no new target by a last view); a call of a follower at distance at least 3 at `a < t`; at `t` the follower `i` has a
last view.  Then, with the fixed height `Z`, the leader `l` is on `(0, Z)`; and if it rests and `i` is not at home:
`i` is next to the middle column, more than `1/4` below its right row, or at distance at least 3 with its place **and its target** above this row;
**whatever robot acts first**, the start is over in a settled complete break within `3 + 2 N` epochs. -/
theorem resting_view_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hil : i ≠ l) (hV : LastView w.1.col (placesAt r α c t) i) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧
      (aimsAt r α c t l = placesAt r α c t l → ¬ AtHome w.1.col (placesAt r α c t) Z i →
        ((|(placesAt r α c t i).1| ≤ 1 ∧ (placesAt r α c t i).2 < rowOf w.1.col Z i - 1 / 4 ∧ (aimsAt r α c t i).2 < rowOf w.1.col Z i - 1 / 4) ∨
          (3 ≤ |(placesAt r α c t i).1| ∧ rowOf w.1.col Z i < (placesAt r α c t i).2 ∧ rowOf w.1.col Z i < (aimsAt r α c t i).2)) ∧
        ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + (1 + N + N))) t T →
          ∃ u, t ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_firm hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hS, hF⟩ := hI t hat.le hO
  refine ⟨Z, fixed_of ho hn hle hc hl hS.1 hF.1, (foll_rows ho hn hle hc hl hS.1.1 hF.1 hil hV).1, fun hy hH => ?_⟩
  have hK := held_of ho hn hle hc hl hS hF hil hV hy hH
  refine ⟨hK.spoil, fun N T hN hT => ?_⟩
  obtain ⟨u, a1, a2, a3⟩ := held_over hδ hr ho hn h2 (p2_frame δ hδ w r hr h5 h2 α c s hFr t hst) hK hN hT
  exact ⟨u, a1, a2, a3, .inr (.inl a3)⟩

/-- **With `Open` in place of `Quiet` there is no last view after a far call**, of any robot, for odd `n ≥ 7`: `Dropped` at `s`, a call of a
follower at distance at least 3 at `a < t`, and before `t` no complete break and no view of the final phase, wherever the leader is.
So the hypotheses of `SevenPendingView.pending_view_ends` contradict each other. -/
theorem open_no_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : Open r α c s t) (i : Fin w.1.n) : ¬ LastView w.1.col (placesAt r α c t) i := by
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := SevenColumnHeight.run_held hδ hr ho hn h2 hFr hD
  have stage : ∀ t ≥ s, Open r α c s t → High ho hn w.1.col hle ρ (placesAt r α c t) (aimsAt r α c t) ∧
      ∃ Z, SevenPendingView.First ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨
        Ordered ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨ Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hO
      obtain ⟨Z, hI⟩ := h3 s le_rfl hO
      obtain ⟨hc, hl, -⟩ := h1 s le_rfl
      have h := dropped_first ho hn hle hc hl hD hI
      obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 3 (.inr (.inr rfl))
      exact ⟨.inl ⟨g, hg.ge, h.2.2.1 g hg.ge⟩, Z, .inl h⟩
    | succ t ht ih =>
      intro hO
      obtain ⟨hH, Z, h⟩ := ih (hO.sub (Nat.le_succ t))
      obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
      obtain ⟨hc, hl, hE⟩ := h1 t ht
      have hc' := (h1 (t + 1) (by omega)).1
      refine ⟨high_next ho hn hle hc hc' h2 w.2.2.2 hl hW hF hq h hH hE, ?_⟩
      rcases h with h | h | h
      · obtain ⟨Z', h⟩ := first_next ho hn hle hc h2 w.2.2.2 hl hW hF hq h hE
        exact ⟨Z', h.imp id .inl⟩
      · exact ⟨Z, .inr (ordered_next ho hn hle hc hc' h2 w.2.2.2 hl hW hF hq h hE)⟩
      · exact ⟨Z, .inr (.inr (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq h hE))⟩
  have late : ∀ t ≥ a, Open r α c s t → a < t ∨ t = a → Open r α c s (a + 1) →
      ∃ Z, Ordered ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨ Away ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht hO _ hOa
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨-, Z, h⟩ := stage a ha hO
      obtain ⟨hc, hl, hE⟩ := h1 a ha
      exact ⟨Z, h.resolve_left fun h => far_not_one ho hn hle hc hl hq hE ha (SevenHeightFinal.quiet_of_open hOa) hC h.1 h.2.2⟩
    | succ t ht ih =>
      obtain ⟨Z, h⟩ := ih (hO.sub (Nat.le_succ t)) (by omega)
      have hst := ha.trans ht
      obtain ⟨hW, hF⟩ := hO t hst (Nat.lt_succ_self t)
      obtain ⟨hc, hl, hE⟩ := h1 t hst
      have hc' := (h1 (t + 1) (by omega)).1
      rcases h with h | h
      · exact ⟨Z, ordered_next ho hn hle hc hc' h2 w.2.2.2 hl hW hF hq h hE⟩
      · exact ⟨Z, .inr (away_next ho hn hle hc hc' hl hW (fun _ => hF) hq h hE)⟩
  obtain ⟨Z, h⟩ := late t hat.le hO (.inl hat) (hO.sub hat)
  obtain ⟨hc, hl, -⟩ := h1 t (ha.trans hat.le)
  exact high_none ho hn hle hc hl h (stage t (ha.trans hat.le) hO).1 i

/-- **The number of epochs**: `N = 40 * epochs δ w` is enough in `resting_view_ends` if the frame is not too wide. -/
theorem resting_enough (hδ : 0 < δ) (hα : 0 < α) (hn : 7 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    3 * ((palette w.1.col).card : ℝ) + 4 ≤ (40 * epochs δ w.1 : ℕ) * min (δ / α) (1 / 10) :=
  pending_enough hδ hα hn hsp

end runs

end SevenRestingView

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
