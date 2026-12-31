module

public import MobilityMatters.Survey.Separation.Async.SevenQuarterOther

@[expose] public section

/-!
# Seventh revision for `separation/async`: an admitted run from idle robots to the loss of two rows (`n = 7`)

Hub task 7309, continues tasks 7266 and 7275.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenLossRun` and `SevenQuarterOther` have chains of events in the compass frame, from a state `begun`, `olds` that was planted.  Here the chain
starts from **idle robots**, and it is a stretch of an **admitted run**: event model, compass frames, fair afterwards.

| source | Lean | status |
|---|---|---|
| ours: rule C sends the leader of the start to the middle | `SevenIdleLoss.first_dest` (with `first_no_frame`) | PROVED for the stated start (`n = 7`) |
| ours: rule W while the leader passes `2/5`: five followers get the old targets `low` | `SevenIdleLoss.wait_look`, `to_begun` | PROVED (`n = 7`, least move `0 <= q <= 1/100`) |
| ours: the last eight events with the side `1` | `SevenIdleLoss.loss_acts` | PROVED for odd `n >= 7` (hypotheses of `SevenHeightLoss.loss_fails`, and the signal point is on the right side) |
| ours: a chain of grid events is a stretch of an event run | `SevenIdleLoss.chain_ext` | PROVED for the world of this file (`0 < δ`, the robots are in the frame at some earlier time) |
| ours: an event run from the idle start reaches `begun`, `olds` | `SevenIdleLoss.reach_begun` | PROVED (`0 < δ <= 1/100`) |
| ours: an admitted run from the idle start in which robot `6` gets a target exactly `2` below its row, after a last view of the resting leader that `Fit` leaves out, with no complete break from `s` to `T` | `SevenIdleLoss.idle_loss` | PROVED (`0 < δ <= 1/100`, spacing `1`) |
| ours: the height holds with a loss `d <= 19/10` while no break is complete | `SevenIdleLoss.LossBound` | REFUTED for runs (`not_lossBound`) |
| ours: `last_view_ends` without `Fit`, as it is stated there (after `N` epochs) | none | NOT DECIDED: the loss here comes within eight grid events of the view, not after `N` epochs |
| ours: which weaker bound holds at all later times | none | NOT STATED, open |

## The run

Robots `0, ..., 6`, colours of ranks `1, 3, 2, 1, 2, 3, 1`, spacing `1`.  All robots are idle on one row, in the columns `-3, ..., 3`, but robot
`3`, the later leader, is at `3/5`.  So the places are in no frame.

* Robot `3` looks: rule C sends it to `(0, 0)`, and it is stopped at `cos 3τ / 3`, `τ = π / 21`.
* When it is at `2/5` the places are a complete break, and all followers but robot `4` look: rule W, destination `-1/10`, stopped at `low`.
* Robot `3` ends its move.  This is `begun`, `olds`.  Then come the events of `SevenQuarterOther.reach_old` and those of `loss_acts`.

**From a chain to a run.**  Between two cycles a robot is idle on its target or on its way to it (`Norm`).  A grid event is then at most three events
of the model: the end of the last cycle, *Look*, *Compute*; the visible places and targets change once.  `step_units` and `gridStep_existsUnique` give
that the program's destination is the one of the grid rules; the frame is kept (`p2_frame`).  Finite parts are glued; at the end every robot is
activated in turn, so the run is fair.

## The search that came first

Exact arithmetic (degree 12, the field of `cos (π/42)`), about 7 CPU-minutes.  **Idle starts**, nothing planted: the leader at one of eight places from
`0.51` to `0.9`; when its stop is at least `1/100` away the events above give `begun`, `olds` exactly.  Random events from there (13353 runs) did
**not** meet the loss, and 4769 of these runs were dropped because a number got too large.  Control: the homecoming of task 7160 (`n = 6`) was found
1001 times.  The proofs do not use the search.

## What is left (a flat list)

1. `last_view_ends` without `Fit` as it is stated: a run in which the loss comes after any number of epochs.
2. Which weaker bound holds at all later times: whether more than `κ - 1` rows (`κ` colours) can be lost, and how often.
3. Other sizes and colourings, and starts that are not level.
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

namespace SevenIdleLoss

open Settle (Cells lead_one)
open SevenOver (WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of onCol_of)
open SevenCalledEnds (inner_ne)
open SevenColumnFirst (sight_ex cells_move obeys_any)
open SevenColumnHeight (row_le FarCall)
open SevenHeightFinal (facts_of Loss LastView)
open SevenHeightLoss (hue False4 breaks_mid mid_rules)
open SevenLossRun (Act leads_of tau low seat begun olds pos_l pos_a pos_in pos_out upd_l upd_o pos_skip cells_pos begun_cells numbers
  half_seven begun_drop seat_far seat_four tau_bds move_full toward_down no_wait)
open SevenQuarterOther (Hush Unfit)

/-! ## The last eight events, with the side `σ = 1` -/

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f a : Fin n} {col : Fin n → Fin m} {Ξ q : ℝ} {Q : GridView m} {s : ℝ × ℝ}

theorem look_act {y₁ : Fin n → ℝ × ℝ} {z : ℝ × ℝ} (hy : y i = x i) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep 1 n (palette col) Q (x i).1 s) (hy' : y₁ = Function.update y i z) (hT : SevenOver.Toward q (x i) z s) :
    Act col q (x, y) (x, y₁) := by
  subst hy'; exact .look x y i z Q s hy hQ hs hT

theorem move_act {x₁ : Fin n → ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hx : x₁ = Function.update x i (partWay (x i) (y i) β)) :
    Act col q (x, y) (x₁, y) := by
  subst hx; exact .move x y i β b0 b1

/-- **The eight events of `SevenHeightLoss.loss_fails`, all of them with the side `σ = 1`**, if the signal point is on the right side
(`hpos`).  There the side is hidden behind an `∃`; a run in compass frames needs it. -/
theorem loss_acts (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hx : x l = (0, Ξ)) (hr : ∀ g, g ≠ l → (x g).2 = rowOf col Ξ g)
    (hal : a ≠ l) (hcol : col a ≠ col l) (hnear : ∀ g, g ≠ l → col g = col a → |(x a).1| ≤ |(x g).1|)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l)
    (hya : y a = ((x a).1, rowOf col Ξ a - 1 / 4)) (hy : ∀ g, g ≠ a → y g = x g)
    (hf : f ≠ l) {k : ℕ} (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card)
    (hot : ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ k)
    (hq : 0 ≤ q ∧ q ≤ Ξ - (sig n (palette col).card 0 Ξ (x f).1 k).2) (hpos : 0 < (sig n (palette col).card 0 Ξ (x f).1 k).1) :
    ∃ x' y', Relation.ReflTransGen (SevenLossRun.Step col q l) (x, y) (x', y') ∧ (∀ g, g ≠ l → x' g = x g) ∧ y' f = ((x f).1, row Ξ k) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have k1 : 1 ≤ k := (rk_pos (mem_palette col f)).trans hk.1.le
  obtain ⟨c1, c2, c3⟩ := SevenRow.sig_circle ho (onCol_of h5 hc (inn f hf)) (foll_of (inn f hf)) k1 hk.2 Ξ
  set p := sig n (palette col).card 0 Ξ (x f).1 k with hp
  have p1 : |p.1| < 1 / 3 := abs_lt_of_sq_lt_sq (by nlinarith [mul_pos (sub_pos.2 c2) (sub_pos.2 c2)]) (by norm_num)
  have p2 : Ξ - 1 / 3 < p.2 := by nlinarith [sq_pos_of_ne_zero c3]
  have p3 : p.1 < 1 / 3 := (abs_lt.1 p1).2
  have xl0 : (x l).1 = 0 := by rw [hx]
  let x₁ := Function.update x a ((x a).1, rowOf col Ξ a - 1 / 4)
  let y₁ := Function.update y l (0, p.2)
  let y₂ := Function.update y₁ a (x a)
  let x₃ := Function.update x l (0, p.2)
  let y₃ := Function.update y₂ l (1 / 2, p.2)
  let x₄ := Function.update x₃ l p
  let y₄ := Function.update y₃ f ((x f).1, row Ξ k)
  have x1a : x₁ a = ((x a).1, rowOf col Ξ a - 1 / 4) := Function.update_self ..
  have x1 : ∀ g, g ≠ a → x₁ g = x g := fun g h => Function.update_of_ne h ..
  have x3l : x₃ l = (0, p.2) := Function.update_self ..
  have x3 : ∀ g, g ≠ l → x₃ g = x g := fun g h => Function.update_of_ne h ..
  have x4l : x₄ l = p := Function.update_self ..
  have x4 : ∀ g, g ≠ l → x₄ g = x g := fun g h => (Function.update_of_ne h ..).trans (x3 g h)
  have hc1 : Cells x₁ e := cells_move h5 hc (.inl rfl)
  have hl1 : Leads x₁ 0 l := ⟨hb, by rw [x1 l hal.symm]; exact hl.2⟩
  have hc3 : Cells x₃ e := cells_move h5 hc (.inr ⟨hl, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩)
  have hl3 : Leads x₃ 0 l := leads_of ho (by rw [x3l]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num)
  have hc4 : Cells x₄ e := cells_move h5 hc3 (.inr ⟨hl3, by linarith⟩)
  have hl4 : Leads x₄ 0 l := leads_of ho (by rw [x4l]; linarith)
  have hS : False4 col x₁ Ξ l a := ⟨hal, by rw [x1 l hal.symm]; exact hx, by rw [x1a], fun g h h' => by rw [x1 g h']; exact hr g h,
    fun g h h' => by
      have e1 : (x₁ a).1 = (x a).1 := by rw [x1a]
      have e2 : (x₁ g).1 = (x g).1 := by
        by_cases hga : g = a
        · rw [hga, x1a]
        · rw [x1 g hga]
      rw [e1, e2]; exact hnear g h h'⟩
  have hra : rowOf col Ξ a ≤ Ξ - 3 / 2 := row_le (rk_pos (mem_palette col a))
  have hal' : l ≠ a := hal.symm
  have w0 : |(x l).1| < 2 / 5 := by rw [hx]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have w1 : |(x₁ l).1| < 2 / 5 := by rw [x1 l hal']; exact w0
  have w3 : |(x₃ l).1| < 2 / 5 := by rw [x3l]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have w4 : |(x₄ l).1| < 2 / 5 := by rw [x4l]; linarith
  have E1 : Act col q (x, y) (x₁, y) := move_act zero_le_one le_rfl (i := a) (by
    show Function.update x a _ = _
    congr 1; rw [hya]; unfold partWay; exact Prod.ext (by simp) (by simp))
  have E2 : Act col q (x₁, y) (x₁, y₁) := by
    obtain ⟨Q, hQ⟩ := sight_ex x₁ col l (x₁ l).2
    obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of h5 hc1 hQ)
    have es := hS.leader ho h5 hc1 hl1 htw hcol h3 hQ hs
    have e1 : x₁ l = (0, Ξ) := by rw [x1 l hal', hx]
    have hD : 0 < Ξ - rowOf col Ξ a := by linarith
    refine look_act (i := l) (z := (0, p.2)) (by rw [hy l hal', x1 l hal']) hQ hs rfl ⟨(Ξ - p.2) / (Ξ - rowOf col Ξ a), ?_, ?_, ?_, .inr ?_⟩
    · exact div_nonneg (by linarith) hD.le
    · rw [div_le_one hD]; linarith
    · rw [es, e1]; unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      have : (Ξ - p.2) / (Ξ - rowOf col Ξ a) * (Ξ - rowOf col Ξ a) = Ξ - p.2 := div_mul_cancel₀ _ hD.ne'
      linear_combination this
    · rw [e1]; unfold Six.Service.sqDist; simp only
      nlinarith [hq.1, hq.2]
  have E3 : Act col q (x₁, y₁) (x₁, y₂) := by
    obtain ⟨Q, hQ⟩ := sight_ex x₁ col a (x₁ a).2
    refine look_act (i := a) (z := x a) ?_ hQ (hS.back ho hn hc1 hl1 htw hcol h3 hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    · show Function.update y l _ a = _
      rw [Function.update_of_ne hal, hya, x1a]
    · rw [x1a]; unfold partWay
      exact Prod.ext (by simp) (by simp only; rw [hr a hal]; ring)
  have E4 : Act col q (x₁, y₂) (x, y₂) := move_act zero_le_one le_rfl (i := a) (by
    have e1 : y₂ a = x a := Function.update_self ..
    rw [e1]
    funext j
    by_cases hj : j = a
    · subst hj; rw [Function.update_self]; unfold partWay; exact Prod.ext (by simp) (by simp)
    · rw [Function.update_of_ne hj, x1 j hj])
  have y2l : y₂ l = (0, p.2) := (Function.update_of_ne hal' ..).trans (Function.update_self ..)
  have E5 : Act col q (x, y₂) (x₃, y₂) := move_act zero_le_one le_rfl (i := l) (by
    show Function.update x l _ = _
    congr 1; rw [y2l]; unfold partWay; exact Prod.ext (by simp) (by simp))
  have hr3 : ∀ g, g ≠ l → (x₃ g).2 = rowOf col Ξ g := fun g h => by rw [x3 g h]; exact hr g h
  have E6 : Act col q (x₃, y₂) (x₃, y₃) := by
    obtain ⟨Q, hQ⟩ := sight_ex x₃ col l (x₃ l).2
    refine look_act (i := l) (z := (1 / 2, p.2)) (by rw [y2l, x3l]) hQ
      (breaks_mid ho hn hle hc3 hl3 htw x3l ⟨p2, c2⟩ hr3 hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    rw [x3l]; unfold partWay; exact Prod.ext (by simp) (by simp)
  have y3l : y₃ l = (1 / 2, p.2) := Function.update_self ..
  have E7 : Act col q (x₃, y₃) (x₄, y₃) := move_act (β := 2 * p.1) (by linarith) (by linarith) (i := l) (by
    show Function.update x₃ l _ = _
    congr 1; rw [y3l, x3l]; unfold partWay
    refine Prod.ext ?_ (by simp)
    simp only
    ring)
  have y3f : y₃ f = x₄ f := by
    rw [x4 f hf]
    show Function.update y₂ l _ f = _
    rw [Function.update_of_ne hf]
    by_cases hfa : f = a
    · rw [hfa]; exact Function.update_self ..
    · show Function.update y₁ a _ f = _
      rw [Function.update_of_ne hfa]
      show Function.update y l _ f = _
      rw [Function.update_of_ne hf]; exact hy f hfa
  have kr : (rk (palette col) (col f) : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
  have rf : (x f).2 = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := hr f hf
  have r0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  have rwk : row Ξ k = Ξ - ((k : ℝ) + 1 / 2) := rfl
  have E8 : Act col q (x₄, y₃) (x₄, y₄) := by
    obtain ⟨Q, hQ⟩ := sight_ex x₄ col f (x₄ f).2
    have e1 := x4 f hf
    refine look_act (i := f) (z := ((x f).1, row Ξ k)) y3f hQ (obeys_any (Ξ := Ξ) (k := k) ho h5 hc4 hl4 hf ⟨k1, hk.2⟩ ?_ ?_
      (fun g h _ => .inl (by rw [x4 g h]; exact hr g h)) hot hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    · rw [x4l, e1]
    · rw [e1, rf, rwk]; constructor <;> linarith
    · rw [e1]; unfold partWay; exact Prod.ext (by simp) (by simp)
  refine ⟨x₄, y₄, ?_, x4, Function.update_self ..⟩
  exact (((((((Relation.ReflTransGen.single (b := (x₁, y)) ⟨E1, w0, w1⟩).tail (c := (x₁, y₁)) ⟨E2, w1, w1⟩).tail (c := (x₁, y₂)) ⟨E3, w1, w1⟩).tail
      (c := (x, y₂)) ⟨E4, w1, w0⟩).tail (c := (x₃, y₂)) ⟨E5, w0, w3⟩).tail (c := (x₃, y₃)) ⟨E6, w3, w3⟩).tail (c := (x₄, y₃))
      ⟨E7, w3, w4⟩).tail ⟨E8, w4, w4⟩

end grid

/-! ## Rule W, while the leader passes `2/5` -/

/-- Places with the leader at `L` and all followers in their columns at the height `0`. -/
def level (L : ℝ × ℝ) : Fin 7 → ℝ × ℝ := SevenLossRun.pos seat 3 4 low L (seat 4, 0) ∅

/-- The targets, if the robots in `T` (but the leader and robot `4`) have the target of rule W, stopped at `low`. -/
def sunk (T : Finset (Fin 7)) : Fin 7 → ℝ × ℝ := SevenLossRun.pos seat 3 4 low (1 * (Real.cos (3 * tau) / 3), 0) (seat 4, 0) T

theorem level_lead (L : ℝ × ℝ) : level L 3 = L := pos_l

theorem level_foll (L : ℝ × ℝ) {j : Fin 7} (h : j ≠ 3) : level L j = (seat j, 0) := by
  unfold level
  by_cases h4 : j = 4
  · rw [h4, pos_a (by decide)]
  · rw [pos_out h h4 (Finset.notMem_empty _)]

theorem begun_leads : Leads begun 0 3 := leads_of (by decide) (by linarith [begun_drop.2.2])

theorem level_cells {L : ℝ × ℝ} (hL : |L.1| ≤ 1 / 2) : Cells (level L) (Equiv.refl _) :=
  cells_pos (L' := L) (A' := (seat 4, 0)) (by norm_num) (by decide) begun_cells begun_leads hL rfl ∅

theorem low_neg : 1 / 100 ≤ -low := by
  obtain ⟨t1, t2⟩ := tau_bds
  have s3 := Real.sin_gt_sub_cube (x := 3 * tau) (by linarith)
  have s2 := Real.sin_lt (x := 2 * tau) (by linarith)
  have q2 : tau ^ 2 < 0.0225 := by nlinarith
  have q3 : tau ^ 3 < 0.003375 := by
    have : tau ^ 3 = tau ^ 2 * tau := by ring
    nlinarith [sq_nonneg tau]
  have e3 : (3 * tau) ^ 3 = 27 * tau ^ 3 := by ring
  rw [e3] at s3
  unfold low; linarith

theorem passing : |((2 / 5 : ℝ), (0 : ℝ)).1| ≤ 1 / 2 := by show |(2 / 5 : ℝ)| ≤ _; rw [abs_of_pos (by norm_num)]; norm_num

/-- **Rule W for one follower**, while the leader passes `(2/5, 0)`: it gets the destination `-1/10` and is stopped at `low`. -/
theorem wait_look {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) {i : Fin 7} (h3 : i ≠ 3) (h4 : i ≠ 4) {T : Finset (Fin 7)} (hT : i ∉ T) :
    Act hue q (level (2 / 5, 0), sunk T) (level (2 / 5, 0), sunk (insert i T)) := by
  have ho : Odd 7 := by decide
  have hc := level_cells passing
  have hl : Leads (level (2 / 5, 0)) 0 3 := leads_of ho (by rw [level_lead]; exact passing)
  have xi := level_foll (2 / 5, 0) h3
  have in0 := inner_ne ho (by norm_num) hc hl (f := 0)
  obtain ⟨Q, hQ⟩ := sight_ex (level (2 / 5, 0)) hue i (level (2 / 5, 0) i).2
  have hv := view_pts hQ
  have hwt : WaitX (level (2 / 5, 0)) (0 + (level (2 / 5, 0) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd ho).1 h.1
      obtain rfl := lead_one (by norm_num) hc h hl
      rw [level_lead, offs_mid]
      exact ⟨abs_of_pos (by norm_num), by norm_num⟩
    · rw [level_foll _ ((inner_ne ho (by norm_num) hc hl).1 hf)]; norm_num
  have hwt := (waitAt_iff hv).2 hwt
  have hs : GridStep 1 7 (palette hue) Q (level (2 / 5, 0) i).1 ((level (2 / 5, 0) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨(inner_ne ho (by norm_num) hc hl).2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hv).1 h
    have a1 := h1 0 (in0.2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_foll _ (by decide)] at a1
    rw [level_lead, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(2 / 5 : ℝ)| / 4 := a2
    rw [abs_of_pos (by norm_num)] at a2
    linarith
  have hy : sunk T i = level (2 / 5, 0) i := by rw [xi]; exact pos_out h3 h4 hT
  refine look_act hy hQ hs (upd_o h3 h4).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := low) (by norm_num) (by linarith [numbers.2.2.2.2.2.2.1]) (by linarith [low_neg]) hq.1
    (by linarith [low_neg])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + low) = (seat i, low) from by rw [zero_add]] at this

/-- **From the leader at `(2/5, 0)` to `begun`, `olds`**, by literal events of the grid rules: five looks by rule W, one move. -/
theorem to_begun {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) : Relation.ReflTransGen (Act hue q) (level (2 / 5, 0), sunk ∅) (begun, olds) := by
  have key : ∀ S : Finset (Fin 7), Relation.ReflTransGen (Act hue q) (level (2 / 5, 0), sunk ∅) (level (2 / 5, 0), sunk S) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact .refl
    | insert i S hi ih =>
      by_cases h : i = 3 ∨ i = 4
      · have e1 : sunk (insert i S) = sunk S := pos_skip h
        rw [e1]; exact ih
      · exact ih.tail (wait_look hq (fun k => h (.inl k)) (fun k => h (.inr k)) hi)
  refine (key Finset.univ).tail ?_
  have := move_full (col := hue) (q := q) (level (2 / 5, 0)) (sunk Finset.univ) 3 pos_l
  unfold level at this
  rw [upd_l] at this
  exact this

/-! ## Event runs: gluing (as in `Async/Order.lean`, there for six robots)

The lemmas are proved for any number of robots; the seven-robot names below apply them at `n = 7`. -/

section generic

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
def join_any (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) : ERun sys alg paths where
  c₀ := r.c₀
  ev k := if k < N then r.ev k else e (k - N)
  adv k := if k < N then r.adv k else a (k - N)

theorem join_state_any (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (join_any r N e a).state k = r.state k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : k < N := h
    have h1 : (join_any r N e a).ev k = r.ev k := ite_eq_left hk
    have h2 : (join_any r N e a).adv k = r.adv k := ite_eq_left hk
    show ((join_any r N e a).state k).run _ _ ((join_any r N e a).adv k) ((join_any r N e a).ev k) =
      (r.state k).run _ _ (r.adv k) (r.ev k)
    rw [join_state_any r N e a k hk.le, h1, h2]

theorem join_ev_any (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) (u : ℕ) : (join_any r N e a).ev (N + u) = e u := by
  have h : (join_any r N e a).ev (N + u) = e (N + u - N) := ite_eq_right (by omega)
  rw [h, Nat.add_sub_cancel_left]

theorem join_adv_any (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) : X ((join_any r N e a).adv k) := by
  by_cases hk : k < N
  · have : (join_any r N e a).adv k = r.adv k := ite_eq_left hk
    rw [this]; exact h k
  · have : (join_any r N e a).adv k = a (k - N) := ite_eq_right hk
    rw [this]; exact h' _

theorem join_succ_any (r : ERun sys alg paths) (N : ℕ) (e : Ev n sys.Pos) (a : sys.Adv) :
    (join_any r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e := by
  have h1 : (join_any r N (fun _ => e) (fun _ => a)).ev N = e := ite_eq_right (lt_irrefl N)
  have h2 : (join_any r N (fun _ => e) (fun _ => a)).adv N = a := ite_eq_right (lt_irrefl N)
  show ((join_any r N _ _).state N).run _ _ ((join_any r N _ _).adv N) ((join_any r N _ _).ev N) = _
  rw [join_state_any r N _ _ N le_rfl, h1, h2]

theorem ev_look_any (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) = { s with phase := Function.update s.phase i (.looked a s.seen) } := by
  simp only [EState.run, h]

theorem ev_compute_any (s : EState sys S) (a a' : sys.Adv) (cf : Fin n → sys.Pos × sys.Light) (i : Fin n) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } := by
  simp only [EState.run, h]

/-- The end of a *Compute* of a robot that has not looked changes nothing. -/
theorem ev_nothing_any (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : ∀ b cf, s.phase i ≠ .looked b cf) : s.run alg paths a (.compute i) = s := by
  cases hp : s.phase i with
  | idle => simp [EState.run, hp]
  | looked b cf => exact absurd hp (h b cf)
  | moving z => simp [EState.run, hp]

theorem ev_progress_any (s : EState sys S) (a : sys.Adv) (i : Fin n) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) = { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } := by
  simp only [EState.run, h, hq, ite_true]

theorem ev_arrive_any (s : EState sys S) (a : sys.Adv) (i : Fin n) (y : sys.Pos) (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } := by
  simp only [EState.run, h]

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
def rest_any {Q : Type*} (h0 : 0 < n) (k : ℕ) : Ev n Q :=
  if k % 4 = 0 then .arrive ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else if k % 4 = 1 then .look ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else if k % 4 = 2 then .compute ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else .arrive ⟨k / 4 % n, Nat.mod_lt _ h0⟩

theorem join_fair_any (h0 : 0 < n) (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) : (join_any r N (rest_any h0) a).Fair := by
  intro i T
  have hev := join_ev_any r N (rest_any h0) a
  generalize join_any r N (rest_any h0) a = g at hev
  have hi : i.val < n := i.isLt
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (n * T + i.val) := ⟨_, rfl⟩
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % n, Nat.mod_lt _ h0⟩ : Fin n) = i := fun u hu =>
    Fin.ext (by
      show (K + u) / 4 % n = i.val
      rw [show (K + u) / 4 = n * T + i.val by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hi])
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
    rw [e2, ev_compute_any _ a _ cf i hp]
    exact ⟨_, Function.update_self ..⟩
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T h0
  exact ⟨N + K + 3, by omega, e3, s3⟩

end generic

section seven

variable {sys : System (Fin 7)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
abbrev join (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 7 sys.Pos) (a : ℕ → sys.Adv) : ERun sys alg paths :=
  join_any r N e a

theorem join_state (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 7 sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (join r N e a).state k = r.state k :=
  join_state_any r N e a

theorem join_ev (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 7 sys.Pos) (a : ℕ → sys.Adv) (u : ℕ) : (join r N e a).ev (N + u) = e u :=
  join_ev_any r N e a u

theorem join_adv (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 7 sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) : X ((join r N e a).adv k) :=
  join_adv_any r N e a X h h' k

theorem join_succ (r : ERun sys alg paths) (N : ℕ) (e : Ev 7 sys.Pos) (a : sys.Adv) :
    (join r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e :=
  join_succ_any r N e a

theorem ev_look (s : EState sys S) (a : sys.Adv) (i : Fin 7) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) = { s with phase := Function.update s.phase i (.looked a s.seen) } :=
  ev_look_any s a i h

theorem ev_compute (s : EState sys S) (a a' : sys.Adv) (cf : Fin 7 → sys.Pos × sys.Light) (i : Fin 7) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } :=
  ev_compute_any s a a' cf i h

/-- The end of a *Compute* of a robot that has not looked changes nothing. -/
theorem ev_nothing (s : EState sys S) (a : sys.Adv) (i : Fin 7) (h : ∀ b cf, s.phase i ≠ .looked b cf) : s.run alg paths a (.compute i) = s :=
  ev_nothing_any s a i h

theorem ev_progress (s : EState sys S) (a : sys.Adv) (i : Fin 7) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) = { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } :=
  ev_progress_any s a i y q h hq

theorem ev_arrive (s : EState sys S) (a : sys.Adv) (i : Fin 7) (y : sys.Pos) (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } :=
  ev_arrive_any s a i y h

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
abbrev rest {Q : Type*} (k : ℕ) : Ev 7 Q :=
  rest_any (by norm_num) k

theorem join_fair (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) : (join r N rest a).Fair :=
  join_fair_any (n := 7) (by norm_num) r N a

end seven

/-! ## The world and its states -/

/-- Grid places as points of the plane, with spacing `1` about the line `x = 0`. -/
def plane (x : Fin 7 → ℝ × ℝ) (i : Fin 7) : P := pt (x i).1 (x i).2

/-- **The start**: a level row, the followers in the columns `-3, -2, -1, 1, 2, 3`, the leader outside the middle at `3/5`. -/
def first : Fin 7 → ℝ × ℝ := level (3 / 5, 0)

theorem first_lead : first 3 = (3 / 5, 0) := level_lead _

theorem first_foll {j : Fin 7} (h : j ≠ 3) : first j = (seat j, 0) := level_foll _ h

theorem first_lt {i j : Fin 7} (h : i < j) : (first i).1 < (first j).1 := by
  have key : ∀ a b : Fin 7, a < b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := fun a b h => by exact_mod_cast h
  have h3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  by_cases hi : i = 3
  · subst hi
    have := key _ _ h
    rw [first_lead, first_foll h.ne']
    show (3 / 5 : ℝ) < ((j : ℕ) : ℝ) - 3
    linarith
  · by_cases hj : j = 3
    · subst hj
      have := key _ _ h
      rw [first_lead, first_foll hi]
      show ((i : ℕ) : ℝ) - 3 < (3 / 5 : ℝ)
      linarith
    · have := key _ _ h
      rw [first_foll hi, first_foll hj]
      show ((i : ℕ) : ℝ) - 3 < ((j : ℕ) : ℝ) - 3
      linarith

theorem first_lt_iff {i j : Fin 7} : (first i).1 < (first j).1 ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
    · exact lt_asymm h (first_lt h')
    · rw [h'] at h; exact lt_irrefl _ h, first_lt⟩

theorem first_inj : Function.Injective (plane first) := fun i j h => by
  have h0 : (first i).1 = (first j).1 := by simpa [plane] using congrArg (fun p : P => p 0) h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h0 (first_lt h').ne
  · exact h'
  · exact absurd h0 (first_lt h').ne'

theorem twice : ∀ i : Fin 7, ∃ j, j ≠ i ∧ hue j = hue i := by decide

/-- The world of the runs. -/
abbrev World : SepWorld := ⟨⟨7, 3, hue, plane first⟩, ⟨by show 0 < 7; norm_num, first_inj, twice⟩⟩

theorem two_hues : ∃ i j, World.1.col i ≠ World.1.col j := ⟨(0 : Fin 7), (1 : Fin 7), by show hue 0 ≠ hue 1; decide⟩

section runs

variable {δ : ℝ}

/-- The event runs of the program on this world. -/
abbrev Run (δ : ℝ) := SepERun (axesAt δ) program World.1 World.junk

/-- Their states. -/
abbrev St (δ : ℝ) := EState (colouredSystem (axesAt δ) 7 3) (Fin 3)

/-- Compass frames; a *Look* leads to a stop at the fraction `τ`. -/
def halt (τ : ℝ) : PlaneAdv 7 := ⟨fun _ => compassFrame, fun _ => τ⟩

theorem halt_ok (δ τ : ℝ) : FramesOk (framesValue (axesAt δ).frames) (halt τ) := fun _ => (framesValue (axesAt δ).frames).frames.one_mem

/-- One event with these choices. -/
def go (s : St δ) (τ : ℝ) (e : Ev 7 P) : St δ := s.run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) (halt τ) e

/-- The place of a robot. -/
def place (s : St δ) (i : Fin 7) : P := (s.conf i).1.1

/-- The places and the targets in a state. -/
def vis (s : St δ) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) :=
  (fun i => (place s i 0, place s i 1), fun i => (Two.aimBy program s i 0, Two.aimBy program s i 1))

theorem places_vis (r : Run δ) (t : ℕ) : placesAt r 1 0 t = (vis (r.state t)).1 := by
  funext i
  show (fold 7 ((r.posAt t i 0 - 0) / 1), (r.posAt t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

theorem aims_vis (r : Run δ) (t : ℕ) : aimsAt r 1 0 t = (vis (r.state t)).2 := by
  funext i
  show (fold 7 ((aimAt r t i 0 - 0) / 1), (aimAt r t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

/-- **Between two cycles**: the places are `x`; every robot is idle with its place for its target, or it is on its way to its target `y`. -/
def Norm (s : St δ) (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  (∀ j, s.conf j = ((plane p.1 j, hue j), hue j)) ∧ ∀ j, (s.phase j = .idle ∧ p.2 j = p.1 j) ∨ s.phase j = .moving (plane p.2 j)

theorem Norm.vis {s : St δ} {p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (h : Norm s p) : vis s = p := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · show (place s j 0, place s j 1) = _
    have e : place s j = plane p.1 j := by unfold place; rw [h.1 j]
    rw [e]; simp [plane]
  · show (Two.aimBy program s j 0, Two.aimBy program s j 1) = _
    have e : Two.aimBy program s j = plane p.2 j := by
      rcases h.2 j with ⟨h1, h2⟩ | h1
      · unfold Two.aimBy; rw [h1]
        show (s.conf j).1.1 = _
        rw [h.1 j]; unfold plane; rw [h2]
      · unfold Two.aimBy; rw [h1]
    rw [e]; simp [plane]

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run δ) : Prop where
  start : r.c₀ = startConf (axesAt δ) World.1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and at each event the places and targets do not change or change by `R`. -/
structure Ext (R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop) (r r' : Run δ) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  step : ∀ k, N ≤ k → k < N' → vis (r'.state (k + 1)) = vis (r'.state k) ∨ R (vis (r'.state k)) (vis (r'.state (k + 1)))

variable {R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop} {r r' r'' : Run δ} {N N' N'' s : ℕ}
  {x y : Fin 7 → ℝ × ℝ} {i : Fin 7}

theorem Ext.refl (r : Run δ) (N : ℕ) : Ext R r r N N := ⟨le_rfl, fun _ _ => rfl, fun _ h h' => absurd h (not_le.2 h')⟩

theorem Ext.trans (h : Ext R r r' N N') (h' : Ext R r' r'' N' N'') : Ext R r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k < N'
  · rw [h'.old k hk.le, h'.old (k + 1) hk]; exact h.step k h1 hk
  · exact h'.step k (not_lt.1 hk) h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev 7 P)
    (h : vis (go (r.state N) τ e) = vis (r.state N) ∨ R (vis (r.state N)) (vis (go (r.state N) τ e))) :
    ∃ r', Good r' ∧ Ext R r r' N (N + 1) ∧ r'.state (N + 1) = go (r.state N) τ e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k h1 h2 => ?_⟩, hs⟩
  obtain rfl : k = N := by omega
  rw [hs, ho k le_rfl]; exact h

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (hG : Good r) (hN : Norm (r.state N) (x, y)) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hR : R (x, y) (Function.update x i (partWay (x i) (y i) β), y)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm (r'.state N') (Function.update x i (partWay (x i) (y i) β), y) := by
  rcases hN.2 i with ⟨h1, h2⟩ | h1
  · refine ⟨r, N, hG, Ext.refl r N, ?_⟩
    have h2 : y i = x i := h2
    have e : Function.update x i (partWay (x i) (y i) β) = x := by
      have : partWay (x i) (y i) β = x i := by rw [h2]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · set x' := Function.update x i (partWay (x i) (y i) β) with hx'
    have x'i : x' i = partWay (x i) (y i) β := Function.update_self ..
    have hq : (colouredPaths (axesAt δ) 7 3).on ((r.state N).conf i).1.1 (plane y i) (plane x' i) := by
      rw [hN.1 i]
      show plane x' i ∈ segment ℝ (plane x i) (plane y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      unfold plane; rw [x'i]
      refine eq_pt ?_ ?_
      · show (pt (x i).1 (x i).2) 0 + β * ((pt (y i).1 (y i).2) 0 - (pt (x i).1 (x i).2) 0) = _
        rw [pt_zero, pt_zero]; rfl
      · show (pt (x i).1 (x i).2) 1 + β * ((pt (y i).1 (y i).2) 1 - (pt (x i).1 (x i).2) 1) = _
        rw [pt_one, pt_one]; rfl
    have e1 : go (r.state N) 1 (.progress i (plane x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((plane x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (plane y i) (plane x' i) h1 hq
    have n1 : Norm (go (r.state N) 1 (.progress i (plane x' i))) (x', y) := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.1 j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.1 j)).trans ?_
          show ((plane x j, hue j), hue j) = ((plane x' j, hue j), hue j)
          unfold plane; rw [hx', Function.update_of_ne hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h1
        · refine (hN.2 j).imp (fun h => ⟨h.1, ?_⟩) id
          show y j = x' j
          rw [hx', Function.update_of_ne hj]; exact h.2
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.progress i (plane x' i)) (.inr (by rw [n1.vis, hN.vis]; exact hR))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (hG : Good r) (hN : Norm (r.state N) (x, y)) (hy : y i = x i) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm (r'.state N') (x, y) ∧ (r'.state N').phase i = .idle := by
  rcases hN.2 i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r N, hN, h1⟩
  · have e1 : go (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((plane y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (plane y i) h1
    have p1 : (go (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm (go (r.state N) 1 (.arrive i)) (x, y) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.1 j]
          show ((plane y j, hue j), hue j) = ((plane x j, hue j), hue j)
          unfold plane; rw [hy]
        · exact (Function.update_of_ne hj _ _).trans (hN.1 j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.2 j
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.arrive i) (.inl (by rw [n1.vis, hN.vis]))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

theorem dist_mul (a b c d : ℝ) : dist (pt a b) (pt c d) * dist (pt a b) (pt c d) = (c - a) ^ 2 + (d - b) ^ 2 := by
  have h := EuclideanSpace.dist_eq (pt a b) (pt c d)
  rw [Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h
  rw [h, Real.mul_self_sqrt (by positivity)]; ring

/-- A stop on the way, in grid units, is a stop of the model. -/
theorem stop_toward {a z d : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay a d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist a z) :
    stopPoint (pt a.1 a.2) (pt d.1 d.2) β δ = pt z.1 z.2 := by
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

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events; the target changes at the *Look*. -/
theorem look_ext (hG : Good r) (hN : Norm (r.state N) (x, y)) (hy : y i = x i) {z d : ℝ × ℝ}
    (hD : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt d.1 d.2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z) (hR : R (x, y) (x, Function.update y i z)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm (r'.state N') (x, Function.update y i z) := by
  obtain ⟨r₁, N₁, g₁, E₁, n₁, hi⟩ := idle_ext (R := R) hG hN hy
  set cfg : Fin 7 → P × Fin 3 := fun j => (plane x j, hue j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = pt z.1 z.2 := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    rw [← stop_toward b0 b1 hz h, ← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.1 j)
  -- the Look
  have e1 : go (r₁.state N₁) β (.look i) = { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : vis (go (r₁.state N₁) β (.look i)) = (x, Function.update y i z) := by
    have hv := n₁.vis
    refine Prod.ext ?_ (funext fun j => ?_)
    · have : (vis (go (r₁.state N₁) β (.look i))).1 = (vis (r₁.state N₁)).1 := by
        have hp : place (go (r₁.state N₁) β (.look i)) = place (r₁.state N₁) := by unfold place; rw [c1]
        show (fun j => (place (go (r₁.state N₁) β (.look i)) j 0, place (go (r₁.state N₁) β (.look i)) j 1)) = _
        rw [hp]; rfl
      rw [this, hv]
    · show (Two.aimBy program (go (r₁.state N₁) β (.look i)) j 0, Two.aimBy program (go (r₁.state N₁) β (.look i)) j 1) = Function.update y i z j
      by_cases hj : j = i
      · subst hj
        have : Two.aimBy program (go (r₁.state N₁) β (.look j)) j = pt z.1 z.2 := by unfold Two.aimBy; rw [p1]; exact hstop
        rw [this, Function.update_self, pt_zero, pt_one]
      · have : Two.aimBy program (go (r₁.state N₁) β (.look i)) j = Two.aimBy program (r₁.state N₁) j := by
          unfold Two.aimBy; rw [o1 j hj, c1]
        rw [this, Function.update_of_ne hj]
        exact congrFun (congrArg Prod.snd hv) j
  obtain ⟨r₂, g₂, E₂, s₂⟩ := one (R := R) g₁ N₁ β (.look i) (.inr (by rw [v1, n₁.vis]; exact hR))
  -- the Compute
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : vis (r₂.state (N₁ + 1)) = (x, Function.update y i z) := by rw [s₂]; exact v1
  have e2 : go (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm (go (r₂.state (N₁ + 1)) β (.compute i)) (x, Function.update y i z) := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.1 j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.1 j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ Function.update y i z j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (plane (Function.update y i z) j)
      by_cases hj : j = i
      · subst hj; refine .inr ((Function.update_self ..).trans ?_)
        unfold plane; rw [Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, o2 j hj]
        have : plane (Function.update y i z) j = plane y j := by unfold plane; rw [Function.update_of_ne hj]
        rw [this]; exact n₁.2 j
  obtain ⟨r₃, g₃, E₃, s₃⟩ := one (R := R) g₂ (N₁ + 1) β (.compute i) (.inl (by rw [n2.vis, v2]))
  exact ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2⟩

/-! ## The grid rules and the program -/

/-- **The destination of the program in a frame** with spacing `1` about `x = 0` is the one of the grid rules. -/
theorem dest_grid {e : Fin 7 ≃ Fin 7} (hc : Cells x e) {Q : GridView 3} {t : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) hue i Q)
    (ht : GridStep 1 7 (palette hue) Q (x i).1 t) :
    worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt t.1 (t.2 + (x i).2) := by
  have ho : Odd 7 := by decide
  have he : ∀ i, FCol World.1.n (e i) (fold World.1.n ((plane x i 0 - 0) / 1)) := fun i => by
    show FCol 7 (e i) (fold 7 ((plane x i 0 - 0) / 1))
    rw [fold_odd ho, sub_zero, div_one]; unfold plane; rw [pt_zero]; exact hc i
  have hFr : Framed 1 0 (plane x) (plane x) := ⟨one_pos, e, fun i => ⟨he i, he i⟩⟩
  have hinj : Function.Injective (plane x) := fun a b h => hFr.inj (by norm_num) (congrArg (fun q : P => q 0) h)
  have hv := Two.viewOf (c := hue) hinj twice i
  have sp := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world World.2 (p := plane x) hinj i)
  obtain ⟨Q', t', hQ', ht', hsp, -⟩ := step_units (w := World) (by show 5 ≤ 7; norm_num) two_hues hFr he hv (.inl rfl) sp
  have hsh : shape 7 1 0 (plane x) = x := funext fun j => by
    show (fold 7 ((plane x j 0 - 0) / 1), (plane x j 1 - 0) / 1) = _
    rw [fold_odd ho, sub_zero, div_one, sub_zero, div_one]; simp [plane]
  have hQ' : Sight (lower (x i).2 x) hue i Q' := by rw [← hsh]; exact hQ'
  have ht' : GridStep 1 7 (palette hue) Q' (x i).1 t' := by rw [← hsh]; exact ht'
  obtain rfl : Q' = Q := by ext q; rw [hQ', hQ]
  obtain rfl := (gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of (by norm_num) hc hQ)).unique ht' ht
  refine eq_pt ?_ ?_
  · have h : fold 7 ((_ - 0) / 1) = _ := congrArg Prod.fst hsp
    rw [fold_odd ho, sub_zero, div_one] at h; exact h
  · have h : (_ - plane x i 1) / 1 = _ := congrArg Prod.snd hsp
    rw [div_one] at h
    have e1 : plane x i 1 = (x i).2 := pt_one _ _
    rw [e1] at h
    exact sub_eq_iff_eq_add.1 h

/-- A state in the frame with spacing `1` about `x = 0`. -/
def Fr (s : St δ) : Prop := Framed 1 0 (fun i => (s.conf i).1.1) (Two.aimBy program s)

/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run δ, EAdmitted (axesAt δ) World.1 r' ∧ ∀ k ≤ N, r'.state k = r.state k :=
  ⟨join r N rest (fun _ => halt 1), ⟨hG.start, join_fair r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩, join_state r N _ _⟩

/-- The frame is kept, so that the places are in cells. -/
theorem cells_at (hδ : 0 < δ) (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) : ∃ e, Cells (vis (r.state N)).1 e := by
  obtain ⟨r₁, h1, h2⟩ := fair_run hG N
  have hF' : Fr (r₁.state s) := by rw [h2 s hs]; exact hF
  obtain ⟨e, h⟩ := cells_run hδ h1 (by show 5 ≤ 7; norm_num) two_hues (s := s) (α := 1) (c := 0) hF'
  refine ⟨e, ?_⟩
  have := h N hs
  rw [places_vis, h2 N le_rfl] at this
  exact this

/-- **Every chain of literal events of the grid rules is a stretch of an event run**, once the robots are in the frame. -/
theorem chain_ext (hδ : 0 < δ) {p p' : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (hS : ∀ p p', R p p' → Act hue δ p p')
    (h : Relation.ReflTransGen R p p') (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) (hN : Norm (r.state N) p) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm (r'.state N') p' := by
  induction h with
  | refl => exact ⟨r, N, hG, Ext.refl r N, hN⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r₁, N₁, g₁, E₁, n₁⟩ := ih
    have hA := hS b c hbc
    have hF₁ : Fr (r₁.state s) := by rw [E₁.old s hs]; exact hF
    obtain ⟨e, hc⟩ := cells_at hδ g₁ (hs.trans E₁.le) hF₁
    rw [n₁.vis] at hc
    suffices H : ∃ r' N', Good r' ∧ Ext R r₁ r' N₁ N' ∧ Norm (r'.state N') c by
      obtain ⟨r₂, N₂, g₂, E₂, n₂⟩ := H
      exact ⟨r₂, N₂, g₂, E₁.trans E₂, n₂⟩
    cases hA with
    | move x y i β b0 b1 => exact move_ext g₁ n₁ b0 b1 hbc
    | look x y i z Q t hy hQ ht hT =>
      obtain ⟨β, b0, b1, hz, h⟩ := hT
      exact look_ext g₁ n₁ hy (d := (t.1, t.2 + (x i).2)) (dest_grid hc hQ ht) b0 b1 hz h hbc

end runs

/-! ## The start: rule C -/

/-- **The start is in no frame**: the leader is farther than `1/2` from the middle. -/
theorem first_no_frame {α c : ℝ} : ¬ IsFrame 7 α c (Finset.univ.image (plane first)) := by
  rintro ⟨hα, h⟩
  have ho : Odd 7 := by decide
  have h' : ∀ i : Fin 7, ∃ j : Fin 7, FCol 7 i (((first j).1 - c) / α) := fun i => by
    obtain ⟨p, hp, hf⟩ := h i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_odd ho] at hf
    unfold plane at hf; rw [pt_zero] at hf
    exact ⟨j, hf⟩
  choose f hf using h'
  have mono : ∀ i j : Fin 7, i < j → (f i : ℕ) < (f j : ℕ) := fun i j hij => by
    have h1 := (hf i).lt (by norm_num) (hf j) hij
    have h2 : (first (f i)).1 < (first (f j)).1 := by
      have := (div_lt_div_iff_of_pos_right hα).1 h1
      linarith
    exact first_lt_iff.1 h2
  have a0 := mono 0 1 (by decide)
  have a1 := mono 1 2 (by decide)
  have a2 := mono 2 3 (by decide)
  have a3 := mono 3 4 (by decide)
  have a4 := mono 4 5 (by decide)
  have a5 := mono 5 6 (by decide)
  have a6 := (f 6).isLt
  have f0 : f 0 = 0 := Fin.ext (by show (f 0 : ℕ) = 0; omega)
  have f3 : f 3 = 3 := Fin.ext (by show (f 3 : ℕ) = 3; omega)
  have f6 : f 6 = 6 := Fin.ext (by show (f 6 : ℕ) = 6; omega)
  have h0 := hf 0
  have h6 := hf 6
  have h3 := (hf 3).abs
  rw [f0, first_foll (by decide)] at h0
  rw [f6, first_foll (by decide)] at h6
  rw [f3, first_lead, half_seven] at h3
  have k0 : (((0 : Fin 7) : ℕ) : ℝ) = 0 := by norm_num
  have k3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  have k6 : (((6 : Fin 7) : ℕ) : ℝ) = 6 := by norm_num
  have e0 : (-3 - c) / α = -3 := by
    rcases h0 with ⟨hb, -⟩ | ⟨-, h0⟩
    · have := (base_odd ho).1 hb
      rw [half_seven, k0] at this; norm_num at this
    · have h0 : ((((0 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h0
      rw [half_seven, k0] at h0
      rw [show (-3 - c : ℝ) = 0 - 3 - c by ring, h0]; norm_num
  have e6 : (3 - c) / α = 3 := by
    rcases h6 with ⟨hb, -⟩ | ⟨-, h6⟩
    · have := (base_odd ho).1 hb
      rw [half_seven, k6] at this; norm_num at this
    · have h6 : ((((6 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h6
      rw [half_seven, k6] at h6
      rw [show (3 - c : ℝ) = 6 - 3 - c by ring, h6]; norm_num
  rw [div_eq_iff hα.ne'] at e0 e6
  have c0 : c = 0 := by linarith
  have α1 : α = 1 := by linarith
  rw [k3, c0, α1] at h3
  have h3 : |((3 : ℝ) / 5 - 0) / 1 - (3 - 3)| ≤ 1 / 2 := h3
  rw [show ((3 : ℝ) / 5 - 0) / 1 - (3 - 3) = 3 / 5 by norm_num, abs_of_pos (by norm_num)] at h3
  norm_num at h3

theorem first_left : leftOf (Finset.univ.image (plane first)) (plane first 3 0) = 3 := by
  unfold leftOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane first j 0 < plane first 3 0) = {0, 1, 2} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first j 0 < plane first 3 0 ↔ j < 3 := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

theorem first_right : rightOf (Finset.univ.image (plane first)) (plane first 3 0) = 3 := by
  unfold rightOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane first 3 0 < plane first j 0) = {4, 5, 6} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first 3 0 < plane first j 0 ↔ 3 < j := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

/-- **Rule C at the start**: the leader has three robots on each side, so its place is the middle; no robot is on its way. -/
theorem first_dest : worldDest 1 (plane first 3) (othersOf (fun j => (plane first j, hue j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := hue) first_inj twice 3
  have hsc := scene_of_world World.2 (p := plane first) first_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 3) (othersOf (fun j => (plane first j, hue j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane first j, hue j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane first j, hue j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨hue 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, hue 1, Finset.mem_image.2 ⟨_, mO 1 (by decide), rfl⟩, by decide⟩
  have hS : pos (plane first 3) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, first_lead]
    · rw [first_foll hj]
  have f0 : (first 0).1 = -3 := by rw [first_foll (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (first 6).1 = 3 := by rw [first_foll (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 3 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, first_foll hj, first_lead] at h
      have h : (seat j - 3 / 5) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

/-! ## The runs -/

section final

variable {δ : ℝ}

/-- **An event run from the idle start reaches `begun`, `olds`** at a time `s`, and the robots are in the frame there. -/
theorem reach_begun (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ (r : Run δ) (s : ℕ), Good r ∧ Fr (r.state s) ∧ Norm (r.state s) (begun, olds) := by
  let any : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ _ => True
  obtain ⟨n1, n2, n3, -⟩ := numbers
  set C := Real.cos (3 * tau) / 3 with hC
  have C3 : C < 1 / 3 := by linarith
  -- time 0
  let r₀ : Run δ := ⟨startConf (axesAt δ) World.1, fun _ => .arrive (0 : Fin 7), fun _ => halt 1⟩
  have g₀ : Good r₀ := ⟨rfl, fun _ => halt_ok δ 1⟩
  have m₀ : Norm (r₀.state 0) (first, first) := ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
  -- the leader looks
  have den : 0 < 3 / 5 - C := by linarith
  have b0 : 0 ≤ 1 - 5 / 3 * C := by linarith
  have ez : ((1 * C, (0 : ℝ)) : ℝ × ℝ) = partWay (first 3) (0, 0) (1 - 5 / 3 * C) := by
    rw [first_lead]; unfold partWay
    exact Prod.ext (by simp only; ring) (by simp)
  obtain ⟨r₁, N₁, g₁, -, m₁⟩ := look_ext (R := any) (i := 3) (d := (0, 0)) (z := (1 * C, 0)) g₀ m₀ rfl first_dest b0 (by linarith) ez
    (.inr (by
      rw [first_lead]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (1 * C - 3 / 5) ^ 2 + (0 - 0) ^ 2
      nlinarith)) trivial
  have e₁ : Function.update first 3 (1 * C, 0) = sunk ∅ := upd_l
  rw [e₁] at m₁
  -- it passes (2/5, 0)
  have s3 : sunk ∅ 3 = (1 * C, 0) := pos_l
  obtain ⟨r₂, N₂, g₂, -, m₂⟩ := move_ext (R := any) (i := 3) (β := 1 / 5 / (3 / 5 - C)) g₁ m₁ (by positivity) ((div_le_one den).2 (by linarith)) trivial
  have e₂ : Function.update first 3 (partWay (first 3) (sunk ∅ 3) (1 / 5 / (3 / 5 - C))) = level (2 / 5, 0) := by
    have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
    have e : partWay (first 3) (sunk ∅ 3) (1 / 5 / (3 / 5 - C)) = (2 / 5, 0) := by
      rw [first_lead, s3]; unfold partWay
      refine Prod.ext ?_ (by simp)
      simp only
      linear_combination -this
    rw [e]; exact upd_l
  rw [e₂] at m₂
  -- now there is a frame
  have ho : Odd 7 := by decide
  have F₂ : Fr (r₂.state N₂) := by
    have c1 := level_cells passing
    have c2 : Cells (sunk ∅) (Equiv.refl _) := level_cells (L := (1 * C, 0)) (by show |1 * C| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)
    have hv := m₂.vis
    have key : ∀ (p : P) (a : ℝ × ℝ) (i : ℕ), (p 0, p 1) = a → FCol 7 i a.1 → FCol 7 i (fold 7 ((p 0 - 0) / 1)) := fun p a i h h' => by
      have h0 : p 0 = a.1 := congrArg Prod.fst h
      rw [fold_odd ho, sub_zero, div_one, h0]; exact h'
    exact ⟨one_pos, Equiv.refl _, fun i => ⟨key (place (r₂.state N₂) i) (level (2 / 5, 0) i) _ (congrFun (congrArg Prod.fst hv) i) (c1 i),
      key (Two.aimBy program (r₂.state N₂) i) (sunk ∅ i) _ (congrFun (congrArg Prod.snd hv) i) (c2 i)⟩⟩
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h0 (fun _ _ h => h) (to_begun ⟨h0.le, h1⟩) g₂ le_rfl F₂ m₂
  obtain ⟨r₄, a₄, st⟩ := fair_run g₃ N₃
  refine ⟨r₃, N₃, g₃, ?_, m₃⟩
  have F₃ : Fr (r₄.state N₂) := by rw [st N₂ E₃.le, E₃.old N₂ le_rfl]; exact F₂
  have := p2_frame δ h0 World r₄ a₄ (by show 5 ≤ 7; norm_num) two_hues 1 0 N₂ F₃ N₃ E₃.le
  have : Fr (r₄.state N₃) := this
  rwa [st N₃ le_rfl] at this

/-- **The loss of two rows in an admitted run from an idle start** (`n = 7`, three colours, least move `δ ≤ 1/100` of the spacing).
At time `s` the row is `Dropped`; before `t` a follower at distance `3` is called, and all is quiet; at `t` the resting leader has a last view that
`Fit` leaves out; no break is complete from `s` to `T` (the run has a complete break before `s`), and then all followers are on their rows under `low`, and robot `6` has a target exactly `2`
below its row.  So the height does not hold at `T` with any loss up to `19/10`. -/
theorem idle_loss (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run δ, EAdmitted (axesAt δ) World.1 r ∧ ∃ s t T, s < t ∧ t ≤ T ∧ Framed 1 0 (r.posAt s) (aimAt r s) ∧
      (placesAt r 1 0 s = begun ∧ aimsAt r 1 0 s = olds) ∧ Dropped r 1 0 0 s ∧ (∃ a, s ≤ a ∧ a < t ∧ FarCall r 1 0 0 a) ∧
      SevenHeightFinal.Quiet r 1 0 s t ∧ Unfit hue (placesAt r 1 0 t) (aimsAt r 1 0 t) low 3 ∧
      (∀ u, s ≤ u → u ≤ T → ¬ ∃ h, WaitX (placesAt r 1 0 u) h) ∧
      (∀ f : Fin 7, f ≠ 3 → placesAt r 1 0 T f = (seat f, rowOf hue low f)) ∧ aimsAt r 1 0 T (6 : Fin 7) = (3, rowOf hue low 6 - 2) ∧
      ∀ Z d, d ≤ 19 / 10 → ¬ Loss r 1 0 0 Z d T := by
  have ho : Odd 7 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  obtain ⟨r₁, s, g₁, F₁, m₁⟩ := reach_begun h0 h1
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have l0 : low ≤ -(1 / 100) := by linarith [low_neg]
  obtain ⟨x, y, H₁, hc, hx, hr, ha, hy⟩ := SevenQuarterOther.reach_old hq
  have x4 : (x 4).1 = seat 4 := by rw [hr 4 (by decide)]
  have x6 : x 6 = (3, rowOf hue low 6) := by rw [hr 6 (by decide), s6]
  have row6 : rowOf hue low 6 = low - 3 / 2 := by unfold rowOf row; rw [r6]; push_cast; ring
  have near4 : ∀ g, g ≠ 3 → |(x 4).1| ≤ |(x g).1| := fun g hg => by rw [x4, hr g hg, seat_four, abs_one]; exact seat_far g hg
  have hl : Leads x 0 3 := leads_of ho (by rw [hx]; norm_num)
  have U : Unfit hue x y low 3 := ⟨hl, hx, hy 3 (by decide),
    SevenQuarterOther.last_view_of (a := 4) ho (by norm_num) hc hl hx (fun f hf => .inl (by rw [hr f hf])) fun g hg _ => near4 g hg,
    SevenQuarterOther.unfit_of (a := 4) (by decide) (by rw [x4, seat_four, abs_one]) (by decide) (by rw [ha]) (.inl (by rw [hr 4 (by decide)]))⟩
  have i6 : Inner 7 (x 6).1 := (inner_ne ho (by norm_num) hc hl).2 (by decide)
  -- the last events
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
  obtain ⟨x', y', H₂, a3, a4⟩ := loss_acts (y := y) (q := δ) (e := Equiv.refl _) (l := 3) (a := 4) (f := 6) (k := 3) ho le_rfl
    (by rw [half_seven]; norm_num) hc hl twice hx (fun g hg => by rw [hr g hg]) (by decide) (by decide) (fun g hg _ => near4 g hg)
    ⟨0, 6, by decide⟩ (by rw [x4]; exact ha) hy (by decide) ⟨by rw [r6]; norm_num, by rw [pK]⟩ ⟨4, by decide, by decide, by rw [r4]; norm_num⟩ ⟨hq.1, hsig⟩ hpos
  have y6 : y' 6 = (3, rowOf hue low 6 - 2) := by
    rw [a4, x6, row6]; unfold row; exact Prod.ext rfl (by push_cast; ring)
  -- the run
  obtain ⟨r₂, a, g₂, E₂, m₂⟩ := chain_ext h0 (fun _ _ h => h.1.1) H₁ g₁ le_rfl F₁ m₁
  have e₂ : go (r₂.state a) 1 (.compute (3 : Fin 7)) = r₂.state a := ev_nothing (r₂.state a) (halt 1) 3 fun b cf h => by
    rcases m₂.2 3 with ⟨h', -⟩ | h' <;> rw [h'] at h <;> cases h
  obtain ⟨r₃, g₃, E₃, st₃⟩ := one (R := Hush hue δ 3) g₂ a 1 (.compute (3 : Fin 7)) (.inl (by rw [e₂]))
  rw [e₂] at st₃
  have E := E₂.trans E₃
  have F₃ : Fr (r₃.state s) := by rw [E.old s le_rfl]; exact F₁
  obtain ⟨r₄, T, g₄, E₄, m₄⟩ := chain_ext h0 (fun _ _ h => h.1) H₂ g₃ E.le F₃ (by rw [st₃]; exact m₂)
  obtain ⟨r, hr', st⟩ := fair_run g₄ T
  have sT : s ≤ T := E.le.trans E₄.le
  have st' : ∀ k ≤ a + 1, r.state k = r₃.state k := fun k hk => (st k (hk.trans E₄.le)).trans (E₄.old k hk)
  have Vs : vis (r.state s) = (begun, olds) := by rw [st' s E.le, E.old s le_rfl, m₁.vis]
  have Va : vis (r.state a) = (x, y) := by rw [st' a (Nat.le_succ a), E₃.old a le_rfl, m₂.vis]
  have Vt : vis (r.state (a + 1)) = (x, y) := by rw [st' _ le_rfl, st₃, m₂.vis]
  have VT : vis (r.state T) = (x', y') := by rw [st T le_rfl, m₄.vis]
  have S₁ : ∀ k, s ≤ k → k < a + 1 → vis (r.state (k + 1)) = vis (r.state k) ∨ Hush hue δ 3 (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st' k h'.le, st' (k + 1) h']; exact E.step k h h'
  have S₂ : ∀ k, a + 1 ≤ k → k < T → vis (r.state (k + 1)) = vis (r.state k) ∨
      SevenLossRun.Step hue δ 3 (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st k h'.le, st (k + 1) h']; exact E₄.step k h h'
  have near : ∀ k, s ≤ k → k ≤ T → |((vis (r.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [Vs]; exact begun_drop.2.2
    | succ k hk ih =>
      intro hT
      have ih := ih (by omega)
      by_cases h : k < a + 1
      · rcases S₁ k hk h with h | h
        · rw [h]; exact ih
        · exact h.1.2.2
      · rcases S₂ k (not_lt.1 h) hT with h | h
        · rw [h]; exact ih
        · exact h.2.2
  have nw : ∀ u, s ≤ u → u ≤ T → ¬ ∃ h, WaitX (placesAt r 1 0 u) h := fun u h h' => by
    rw [places_vis]; exact no_wait ho (near u h h')
  refine ⟨r, hr', s, a + 1, T, by have := E₂.le; omega, E₄.le, ?_, ⟨?_, ?_⟩, ?_, ⟨a, E₂.le, Nat.lt_succ_self a, (6 : Fin 7), ?_, ?_, .inl ?_⟩, fun u h h' => ⟨nw u h (h'.le.trans E₄.le), fun i hi => ?_⟩,
    ?_, nw, fun f hf => ?_, ?_, fun Z d hd h => ?_⟩
  · have : Fr (r.state s) := by rw [st' s E.le]; exact F₃
    exact this
  · rw [places_vis, Vs]
  · rw [aims_vis, Vs]
  · show SevenRowRest.Drop (placesAt r 1 0 s) (aimsAt r 1 0 s) 0 ∧ ∀ l : Fin 7, Leads (placesAt r 1 0 s) 0 l →
      aimsAt r 1 0 s l = placesAt r 1 0 s l ∧ |(placesAt r 1 0 s l).1| < 2 / 5
    rw [places_vis, aims_vis, Vs]
    exact ⟨begun_drop.1, fun l h => by obtain rfl := lead_one (by norm_num) begun_cells h begun_leads; exact begun_drop.2⟩
  · rw [places_vis, Va]; exact i6
  · rw [places_vis, Va]; show 2 < |(x 6).1|; rw [x6]; show (2 : ℝ) < |3|; rw [abs_of_pos (by norm_num)]; norm_num
  · rw [aims_vis, Va]; show (y 6).2 < 0 - 1 / 10; rw [hy 6 (by decide), x6]; show rowOf hue low 6 < _; rw [row6]; linarith
  · rw [aims_vis, aims_vis] at hi
    rw [places_vis]
    rcases S₁ u h h' with h | h
    · exact absurd (by rw [h]) hi
    · exact h.2 i hi
  · rw [places_vis, aims_vis, Vt]; exact U
  · rw [places_vis, VT]; exact (a3 f hf).trans (hr f hf)
  · rw [aims_vis, VT]; exact y6
  · have h1 := h.low
    have h2 := h.row (6 : Fin 7) (by rw [places_vis, VT]; show Inner 7 (x' 6).1; rw [a3 6 (by decide)]; exact i6)
      (by rw [places_vis, VT]; show 1 < |(x' 6).1|; rw [a3 6 (by decide), x6]; show (1 : ℝ) < |3|; rw [abs_of_pos (by norm_num)]; norm_num)
    rw [aims_vis, VT] at h2
    have h2 : rowOf hue Z 6 - d ≤ (y' 6).2 := h2
    have rz : rowOf hue Z 6 = Z - 3 / 2 := by unfold rowOf row; rw [r6]; push_cast; ring
    rw [y6, rz] at h2
    have h2 : Z - 3 / 2 - d ≤ rowOf hue low 6 - 2 := h2
    rw [row6] at h2
    linarith

/-- **The height holds with a loss `d`** as long as no break is complete: what one would want after a last view of the resting leader in the second
phase, with every hypothesis of `SevenAfterFinal.last_view_ends` but `Fit`.  **A refuted statement for `d ≤ 19/10`** (`not_lossBound`), not to be
used as a hypothesis. -/
def LossBound (d : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  Odd w.1.n → 7 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c ρ s t T, Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s →
  (∃ a, s ≤ a ∧ a < t ∧ FarCall r α c ρ a) → SevenHeightFinal.Quiet r α c s t →
  (∃ l, Leads (placesAt r α c t) 0 l ∧ LastView w.1.col (placesAt r α c t) l ∧ aimsAt r α c t l = placesAt r α c t l ∧
    ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l) →
  t ≤ T → (∀ u, s ≤ u → u ≤ T → ¬ ∃ h, WaitX (placesAt r α c u) h) → ∃ Z, Loss r α c ρ Z d T

/-- **Refuted for admitted runs from an idle start**: no loss up to `19/10` is enough. -/
theorem not_lossBound {d : ℝ} (hd : d ≤ 19 / 10) : ¬ LossBound d := fun H => by
  obtain ⟨r, h1, s, t, T, -, h3, h4, -, h5, h6, h7, h8, h9, -, -, h10⟩ := idle_loss (δ := 1 / 100) (by norm_num) le_rfl
  obtain ⟨Z, h⟩ := H _ (by norm_num) World r h1 (by show Odd 7; decide) (by show 7 ≤ 7; norm_num) two_hues 1 0 0 s t T h4 h5 h6 h7
    ⟨(3 : Fin 7), h8.wide, h8.view, h8.rest, (0 : Fin 7), (6 : Fin 7), by decide, by decide, by decide, by show hue 0 = hue 3; decide,
      by show hue 6 = hue 3; decide⟩ h3 h9
  exact h10 Z d hd h

end final

end SevenIdleLoss

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
