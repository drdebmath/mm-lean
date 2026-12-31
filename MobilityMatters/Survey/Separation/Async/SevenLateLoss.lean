module

public import MobilityMatters.Survey.Separation.Async.SevenIdleLoss

@[expose] public section

/-!
# Seventh revision for `separation/async`: the loss of two rows lasts, so a last view without `Fit` does not end the start (`n = 7`)

Hub task 7321, continues task 7309.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenAfterFinal.last_view_ends` says: after a last view of the resting leader for which the nearest followers `Fit`, the start is over
within `N` epochs, `1/4 <= N (δ / α)`, and the height is kept at **all** later times.  `SevenIdleLoss` has a loss of two rows a few events after a view
that `Fit` leaves out.  Here that loss is still there after `M` epochs, for every `M` with `M δ <= 5`; so the statement without `Fit` is false.

| source | Lean | status |
|---|---|---|
| ours: rule C with the leader between `1/2` and `3/5`: only the leader has to move | `SevenLateLoss.slow_dest` | PROVED (`n = 7`, spacing `1`) |
| ours: `N` epochs of rule C pass before the first frame | `SevenLateLoss.slow_turns` | PROVED if `N δ < 1/10` |
| ours: after the loss the leader goes down at the abscissa `1/2`, and all followers rest | `SevenLateLoss.lost_stay`, `lost_down` | PROVED (`0 < δ <= 1/100`) |
| ours: an admitted run from idle robots: `N` epochs before `begun`, `olds`; then the view that `Fit` leaves out; `M` epochs later robot `6` still rests two rows below its row | `SevenLateLoss.late_loss` | PROVED (`0 < δ <= 1/100`, `N δ < 1/10`, `M δ <= 5`) |
| ours: `SevenAfterFinal.last_view_ends` without `Fit` | `SevenLateLoss.ViewEnds` | REFUTED (`not_viewEnds`: `δ = 1/100`, `25` epochs) |
| ours: more than `N δ < 1/10` epochs before `begun`, `olds`, for a fixed `δ` | none | NOT STATED, open |
| ours: a loss of more than two rows for `n = 7` and three colours | none | NOT STATED, open |

## The run

The world is that of `SevenIdleLoss`: columns `-3, ..., 3`, ranks `1, 3, 2, 1, 2, 3, 1`, the leader idle at `3/5`, all on one row.

* **Before the frame.**  The robots take turns and every move is stopped after `δ`.  Rule C sends every robot to its own seat, so only the
  leader moves, `δ` in each epoch.
* Then the events of `SevenIdleLoss`: `begun`, `olds`, the service, the last view, the loss.
* **After the loss.**  The leader ends its move out to `1/2`.  There no colour makes the places sound, so the gate of rule F is closed
  and the followers rest; rule B sends the leader straight down to `8` below the lowest follower.  Again it moves `δ` in each epoch.

**What this does not say.**  The number of epochs is bounded by a distance divided by `δ`: for every `N` there is a run with `N`
epochs, but its `δ` depends on `N`.  Nothing here excludes that the loss is made good after a constant times `1/δ` epochs, or that no loss begins that late.
The program itself is not refuted: only this route to the end of the start falls.

## The search that came first

Exact arithmetic (degree 12, the field of `cos (π/42)`), about 4 CPU-minutes, from a **planted** state (the last view of `SevenIdleLoss`, robot `6` put
down by hand), not from idle robots.  With `δ = 1/100` and the robots in turn all followers rested in each of the 1000 epochs that were tried.  1898 random runs from the same view, up
to the first complete break, lost at most `1/4`; they did not even meet the known loss of two rows, so they say nothing about larger losses.
Control: the homecoming of task 7160 (`n = 6`) was found 1023 times.  The proofs do not use the search.

## What is left (a flat list)

1. Whether `begun`, `olds` (or another view that `Fit` leaves out) can come after more than a constant times `1/δ` epochs.
2. Which weaker bound holds at all later times: whether more than two rows can be lost, and how often.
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

namespace SevenLateLoss

open Settle (Cells lead_one)
open SevenOver (WaitX HomeX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of onCol_of)
open SevenCalledEnds (inner_ne)
open SevenColumnFirst (sight_ex cells_move obeys_any)
open SevenColumnHeight (row_le FarCall FixedAt)
open SevenHeightFinal (facts_of Loss LastView)
open SevenHeightLoss (hue False4 breaks_mid mid_rules Kept)
open SevenLossRun (Act leads_of tau low seat begun olds pos_l pos_a pos_in pos_out upd_l upd_o pos_skip cells_pos begun_cells numbers
  half_seven begun_drop seat_far seat_four tau_bds move_full toward_down no_wait bottom_ex)
open SevenQuarterOther (Hush Unfit)
open SevenIdleLoss

/-! ## The loss, with the leader's way out -/

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f a : Fin n} {col : Fin n → Fin m} {Ξ q : ℝ} {Q : GridView m} {s : ℝ × ℝ}

/-- **The eight events of `SevenIdleLoss.loss_acts`**, with all targets at the end: the leader is on its way out to `(1/2, h)`, the
followers but `f` rest on their rows. -/
theorem loss_chain (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hx : x l = (0, Ξ)) (hr : ∀ g, g ≠ l → (x g).2 = rowOf col Ξ g)
    (hal : a ≠ l) (hcol : col a ≠ col l) (hnear : ∀ g, g ≠ l → col g = col a → |(x a).1| ≤ |(x g).1|)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l)
    (hya : y a = ((x a).1, rowOf col Ξ a - 1 / 4)) (hy : ∀ g, g ≠ a → y g = x g)
    (hf : f ≠ l) {k : ℕ} (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card)
    (hot : ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ k)
    (hq : 0 ≤ q ∧ q ≤ Ξ - (sig n (palette col).card 0 Ξ (x f).1 k).2) (hpos : 0 < (sig n (palette col).card 0 Ξ (x f).1 k).1) :
    ∃ x' y' h, Relation.ReflTransGen (SevenLossRun.Step col q l) (x, y) (x', y') ∧ (∀ g, g ≠ l → x' g = x g) ∧ y' f = ((x f).1, row Ξ k) ∧
      (∀ g, g ≠ l → g ≠ f → y' g = x g) ∧ y' l = (1 / 2, h) ∧ Ξ - 1 / 3 < h ∧ h < Ξ := by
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
  have y3g : ∀ g, g ≠ l → y₃ g = x g := fun g hg => by
    show Function.update y₂ l _ g = _
    rw [Function.update_of_ne hg]
    by_cases hga : g = a
    · rw [hga]; exact Function.update_self ..
    · show Function.update y₁ a _ g = _
      rw [Function.update_of_ne hga]
      show Function.update y l _ g = _
      rw [Function.update_of_ne hg]; exact hy g hga
  have y3f : y₃ f = x₄ f := (y3g f hf).trans (x4 f hf).symm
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
  refine ⟨x₄, y₄, p.2, ?_, x4, Function.update_self .., fun g h h' => (Function.update_of_ne h' ..).trans (y3g g h),
    (Function.update_of_ne hf.symm ..).trans y3l, p2, c2⟩
  exact (((((((Relation.ReflTransGen.single (b := (x₁, y)) ⟨E1, w0, w1⟩).tail (c := (x₁, y₁)) ⟨E2, w1, w1⟩).tail (c := (x₁, y₂)) ⟨E3, w1, w1⟩).tail
      (c := (x, y₂)) ⟨E4, w1, w0⟩).tail (c := (x₃, y₂)) ⟨E5, w0, w3⟩).tail (c := (x₃, y₃)) ⟨E6, w3, w3⟩).tail (c := (x₄, y₃))
      ⟨E7, w3, w4⟩).tail ⟨E8, w4, w4⟩

end grid

/-! ## Rule C with the leader anywhere between `1/2` and `3/5` -/

section slow

variable {u : ℝ}

theorem slow_lead : level (u, 0) 3 = (u, 0) := level_lead _

theorem slow_foll {j : Fin 7} (h : j ≠ 3) : level (u, 0) j = (seat j, 0) := level_foll _ h

theorem slow_lt (hu : 1 / 2 < u ∧ u ≤ 3 / 5) {i j : Fin 7} (h : i < j) : (level (u, 0) i).1 < (level (u, 0) j).1 := by
  have key : ∀ a b : Fin 7, a < b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := fun a b h => by exact_mod_cast h
  have h3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  by_cases hi : i = 3
  · subst hi
    have := key _ _ h
    rw [slow_lead, slow_foll h.ne']
    show u < ((j : ℕ) : ℝ) - 3
    linarith [hu.1, hu.2]
  · by_cases hj : j = 3
    · subst hj
      have := key _ _ h
      rw [slow_lead, slow_foll hi]
      show ((i : ℕ) : ℝ) - 3 < u
      linarith [hu.1, hu.2]
    · have := key _ _ h
      rw [slow_foll hi, slow_foll hj]
      show ((i : ℕ) : ℝ) - 3 < ((j : ℕ) : ℝ) - 3
      linarith

theorem slow_lt_iff (hu : 1 / 2 < u ∧ u ≤ 3 / 5) {i j : Fin 7} : (level (u, 0) i).1 < (level (u, 0) j).1 ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
    · exact lt_asymm h (slow_lt hu h')
    · rw [h'] at h; exact lt_irrefl _ h, slow_lt hu⟩

theorem slow_inj (hu : 1 / 2 < u ∧ u ≤ 3 / 5) : Function.Injective (plane (level (u, 0))) := fun i j h => by
  have h0 : (level (u, 0) i).1 = (level (u, 0) j).1 := by simpa [plane] using congrArg (fun p : P => p 0) h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h0 (slow_lt hu h').ne
  · exact h'
  · exact absurd h0 (slow_lt hu h').ne'

/-- With the leader farther than `1/2` from the middle the places are in no frame. -/
theorem slow_no_frame (hu : 1 / 2 < u ∧ u ≤ 3 / 5) {α c : ℝ} : ¬ IsFrame 7 α c (Finset.univ.image (plane (level (u, 0)))) := by
  rintro ⟨hα, h⟩
  have ho : Odd 7 := by decide
  have h' : ∀ i : Fin 7, ∃ j : Fin 7, FCol 7 i (((level (u, 0) j).1 - c) / α) := fun i => by
    obtain ⟨p, hp, hf⟩ := h i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_odd ho] at hf
    unfold plane at hf; rw [pt_zero] at hf
    exact ⟨j, hf⟩
  choose f hf using h'
  have mono : ∀ i j : Fin 7, i < j → (f i : ℕ) < (f j : ℕ) := fun i j hij => by
    have h1 := (hf i).lt (by norm_num) (hf j) hij
    have h2 : (level (u, 0) (f i)).1 < (level (u, 0) (f j)).1 := by
      have := (div_lt_div_iff_of_pos_right hα).1 h1
      linarith
    exact (slow_lt_iff hu).1 h2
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
  rw [f0, slow_foll (by decide)] at h0
  rw [f6, slow_foll (by decide)] at h6
  rw [f3, slow_lead, half_seven] at h3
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
  have h3 : |(u - 0) / 1 - (3 - 3)| ≤ 1 / 2 := h3
  rw [show (u - 0) / 1 - (3 - 3) = u by ring, abs_of_pos (by linarith [hu.1])] at h3
  linarith [hu.1]

theorem slow_left (hu : 1 / 2 < u ∧ u ≤ 3 / 5) (j : Fin 7) :
    leftOf (Finset.univ.image (plane (level (u, 0)))) (plane (level (u, 0)) j 0) = j := by
  unfold leftOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ (slow_inj hu)]
  have e : (Finset.univ.filter fun a : Fin 7 => plane (level (u, 0)) a 0 < plane (level (u, 0)) j 0) = Finset.Iio j := by
    ext a
    rw [Finset.mem_filter, Finset.mem_Iio]
    have : plane (level (u, 0)) a 0 < plane (level (u, 0)) j 0 ↔ a < j := by unfold plane; rw [pt_zero, pt_zero]; exact slow_lt_iff hu
    rw [this]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e, Fin.card_Iio]

theorem slow_right (hu : 1 / 2 < u ∧ u ≤ 3 / 5) (j : Fin 7) :
    rightOf (Finset.univ.image (plane (level (u, 0)))) (plane (level (u, 0)) j 0) + j = 6 := by
  unfold rightOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ (slow_inj hu)]
  have e : (Finset.univ.filter fun a : Fin 7 => plane (level (u, 0)) j 0 < plane (level (u, 0)) a 0) = Finset.Ioi j := by
    ext a
    rw [Finset.mem_filter, Finset.mem_Ioi]
    have : plane (level (u, 0)) j 0 < plane (level (u, 0)) a 0 ↔ j < a := by unfold plane; rw [pt_zero, pt_zero]; exact slow_lt_iff hu
    rw [this]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e, Fin.card_Ioi]
  have := j.isLt
  omega

/-- No follower is between the leader and the middle. -/
theorem slow_apart (hu : 1 / 2 < u ∧ u ≤ 3 / 5) {j : Fin 7} (hj : j ≠ 3) : 0 < (seat j - u) * (seat j - 0) := by
  rcases le_abs.1 (seat_far j hj) with h1 | h1
  · exact mul_pos (by linarith [hu.2]) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith [hu.1]) (by linarith)

/-- **Rule C on the row of the start**, while the leader is between `1/2` and `3/5`: every robot is sent to its own seat, so all but the
leader stay, and the leader is sent to the middle. -/
theorem slow_dest (hu : 1 / 2 < u ∧ u ≤ 3 / 5) (i : Fin 7) :
    worldDest 1 (plane (level (u, 0)) i) (othersOf (fun j => (plane (level (u, 0)) j, hue j)) i) = pt (seat i) 0 := by
  have hv := Two.viewOf (c := hue) (slow_inj hu) twice i
  have hsc := scene_of_world World.2 (p := plane (level (u, 0))) (slow_inj hu) i
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane (level (u, 0)) i) (othersOf (fun j => (plane (level (u, 0)) j, hue j)) i) (pt (seat i) 0)
  set O := othersOf (fun j => (plane (level (u, 0)) j, hue j)) i
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ i → (plane (level (u, 0)) j, hue j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := by
    have two : ∀ i : Fin 7, ∃ a b : Fin 7, a ≠ i ∧ b ≠ i ∧ hue a ≠ hue b := by decide
    obtain ⟨a, b, ha, hb, hab⟩ := two i
    exact Finset.one_lt_card.2 ⟨hue a, Finset.mem_image.2 ⟨_, mO a ha, rfl⟩, hue b, Finset.mem_image.2 ⟨_, mO b hb, rfl⟩, hab⟩
  have hS : pos (plane (level (u, 0)) i) O = Finset.univ.image (plane (level (u, 0))) := hv.pos_eq
  have p0 : ∀ j, plane (level (u, 0)) j 0 = (level (u, 0) j).1 := fun j => pt_zero _ _
  have p1 : ∀ j, plane (level (u, 0)) j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, slow_lead]
    · rw [slow_foll hj]
  have f0 : (level (u, 0) 0).1 = -3 := by rw [slow_foll (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (level (u, 0) 6).1 = 3 := by rw [slow_foll (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane (level (u, 0)) j ∈ Finset.univ.image (plane (level (u, 0))) := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (slow_lt hu h').ne h
    · exact hne (by rw [h'])
    · exact (slow_lt hu h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 i).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact slow_no_frame hu h
  · refine ⟨by rw [pt_one, p1], plane (level (u, 0)) 0, by rw [hS]; exact mS 0, plane (level (u, 0)) 6, by rw [hS]; exact mS 6,
      fun z hz => ?_, seat i, ?_, ?_⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (slow_lt hu (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (slow_lt hu (lt_of_le_of_ne (Fin.le_last j) h)).le
    · unfold IsSpot
      have r1 := slow_right hu i
      rw [hS, slow_left hu i, p0 0, p0 6, f0, f6]
      have r2 : (rightOf (Finset.univ.image (plane (level (u, 0)))) (plane (level (u, 0)) i 0) : ℝ) = 6 - ((i : ℕ) : ℝ) := by
        have : ((rightOf (Finset.univ.image (plane (level (u, 0)))) (plane (level (u, 0)) i 0) + (i : ℕ) : ℕ) : ℝ) = 6 := by rw [r1]; norm_num
        push_cast at this; linarith
      rw [r2]; unfold seat; ring
    · by_cases hi : i = 3
      · subst hi
        have s3 : seat 3 = 0 := by unfold seat; show ((3 : ℕ) : ℝ) - 3 = 0; norm_num
        refine .inr ⟨?_, pt_zero _ _⟩
        rintro ⟨q, hq, h⟩
        obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
        have h : (plane (level (u, 0)) j 0 - plane (level (u, 0)) 3 0) * (plane (level (u, 0)) j 0 - seat 3) ≤ 0 := h
        rw [p0, p0, slow_foll hj, slow_lead, s3] at h
        have h : (seat j - u) * (seat j - 0) ≤ 0 := h
        exact absurd h (not_le.2 (slow_apart hu hj))
      · have e : pt (seat i) 0 0 = plane (level (u, 0)) i 0 := by rw [p0, slow_foll hi, pt_zero]
        by_cases h : ∃ q ∈ O, (q.1 0 - plane (level (u, 0)) i 0) * (q.1 0 - seat i) ≤ 0
        · exact .inl ⟨h, e⟩
        · exact .inr ⟨h, pt_zero _ _⟩

theorem slow_lead_dest (hu : 1 / 2 < u ∧ u ≤ 3 / 5) :
    worldDest 1 (plane (level (u, 0)) 3) (othersOf (fun j => (plane (level (u, 0)) j, hue j)) 3) = pt 0 0 := by
  have s3 : seat 3 = 0 := by unfold seat; show ((3 : ℕ) : ℝ) - 3 = 0; norm_num
  rw [slow_dest hu 3, s3]

end slow

/-! ## Robot after robot, every move as short as possible -/

section turns

variable {δ : ℝ} {x y X X' : Fin 7 → ℝ × ℝ} {i : Fin 7} {z : ℝ × ℝ} {g : Run δ} {S M : ℕ}

/-- The end of a move. -/
theorem arrive_norm {s : St δ} (a : (colouredSystem (axesAt δ) 7 3).Adv) (hN : Norm s (x, y)) (h : s.phase i = .moving (plane y i)) :
    Norm (s.run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) a (.arrive i)) (Function.update x i (y i), y) ∧
      (s.run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) a (.arrive i)).phase i = .idle := by
  rw [ev_arrive s a i _ h]
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, Function.update_self ..⟩
  · show Function.update s.conf i _ j = ((plane (Function.update x i (y i)) j, hue j), hue j)
    by_cases hj : j = i
    · subst hj
      refine (Function.update_self ..).trans ?_
      rw [hN.1 j]
      unfold plane; rw [Function.update_self]; rfl
    · refine ((Function.update_of_ne hj _ _).trans (hN.1 j)).trans ?_
      show ((plane x j, hue j), hue j) = _
      unfold plane; rw [Function.update_of_ne hj]
  · show (Function.update s.phase i _ j = .idle ∧ y j = Function.update x i (y i) j) ∨ Function.update s.phase i _ j = .moving (plane y j)
    by_cases hj : j = i
    · subst hj; exact .inl ⟨Function.update_self .., by rw [Function.update_self]⟩
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hN.2 j

/-- **Robot `i` looks at the places `x` and is stopped as early as the model allows, at `z`.** -/
def Lands (δ : ℝ) (x : Fin 7 → ℝ × ℝ) (i : Fin 7) (z : ℝ × ℝ) : Prop :=
  ∃ d : ℝ × ℝ, worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt d.1 d.2 ∧
    stopPoint (plane x i) (pt d.1 d.2) 0 δ = pt z.1 z.2

theorem lands_stay (h : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt (x i).1 (x i).2) : Lands δ x i (x i) := by
  refine ⟨x i, h, ?_⟩
  show stopPoint (pt (x i).1 (x i).2) (pt (x i).1 (x i).2) 0 δ = _
  unfold stopPoint
  split_ifs <;> simp

theorem lands_go (hδ : 0 < δ) {d : ℝ × ℝ} (h : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, hue j)) i) = pt d.1 d.2) {D : ℝ}
    (hD : δ ≤ D) (e : (d.1 - (x i).1) ^ 2 + (d.2 - (x i).2) ^ 2 = D ^ 2) (hz : z = partWay (x i) d (δ / D)) : Lands δ x i z := by
  refine ⟨d, h, ?_⟩
  show stopPoint (pt (x i).1 (x i).2) (pt d.1 d.2) 0 δ = _
  have D0 : 0 < D := hδ.trans_le hD
  have hd : dist (pt (x i).1 (x i).2) (pt d.1 d.2) = D :=
    (mul_self_inj dist_nonneg D0.le).1 ((dist_mul _ _ _ _).trans (by rw [e]; ring))
  unfold stopPoint
  rw [dite_eq_right (by norm_num), dite_eq_right (by rw [zero_mul]; exact fun h => absurd h.2 (not_le.2 hδ)),
    dite_eq_left (by rw [hd]; exact ⟨hδ, hD⟩), hd]
  refine eq_pt ?_ ?_
  · show (pt (x i).1 (x i).2) 0 + δ / D * ((pt d.1 d.2) 0 - (pt (x i).1 (x i).2) 0) = _
    rw [pt_zero, pt_zero, hz]; rfl
  · show (pt (x i).1 (x i).2) 1 + δ / D * ((pt d.1 d.2) 1 - (pt (x i).1 (x i).2) 1) = _
    rw [pt_one, pt_one, hz]; rfl

/-- A *Look* and its *Compute*, with the shortest stop. -/
theorem look_norm {s : St δ} (a' : (colouredSystem (axesAt δ) 7 3).Adv) (hN : Norm s (x, y)) (hi : s.phase i = .idle) (hL : Lands δ x i z) :
    Norm ((s.run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) (halt 0) (.look i)).run
        (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) a' (.compute i)) (x, Function.update y i z) ∧
      ((s.run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) (halt 0) (.look i)).run
        (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) a' (.compute i)).phase i = .moving (plane (Function.update y i z) i) := by
  obtain ⟨d, hD, hz⟩ := hL
  set cfg : Fin 7 → P × Fin 3 := fun j => (plane x j, hue j) with hcfg
  have hstop : Two.stopBy program δ (halt 0) cfg i = pt z.1 z.2 := by
    have hl := program_look δ (halt 0) cfg i (halt_ok δ 0)
    have hR : ((halt 0).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    rw [← hz, ← hl]
    rfl
  have hseen : s.seen = cfg := funext fun j => congrArg Prod.fst (hN.1 j)
  have e1 := ev_look (alg := progAlg (axesAt δ) program 7 3 World.junk) (paths := colouredPaths (axesAt δ) 7 3) s (halt 0) i hi
  rw [hseen] at e1
  rw [e1]
  have e2 : ({ s with phase := Function.update s.phase i (.looked (halt 0) cfg) } : St δ).run (progAlg (axesAt δ) program 7 3 World.junk)
      (colouredPaths (axesAt δ) 7 3) a' (.compute i) = {
        conf := Function.update s.conf i (((s.conf i).1.1, (s.conf i).2), (s.conf i).2)
        phase := Function.update (Function.update s.phase i (.looked (halt 0) cfg)) i (.moving (Two.stopBy program δ (halt 0) cfg i)) } :=
    ev_compute ({ s with phase := Function.update s.phase i (.looked (halt 0) cfg) } : St δ) (halt 0) a' cfg i (Function.update_self ..)
  rw [e2, hstop]
  have pz : plane (Function.update y i z) i = pt z.1 z.2 := by unfold plane; rw [Function.update_self]
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, (Function.update_self ..).trans (by rw [pz])⟩
  · show Function.update s.conf i _ j = _
    by_cases hj : j = i
    · subst hj; exact (Function.update_self ..).trans (by rw [hN.1 j]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (hN.1 j)
  · show (Function.update (Function.update s.phase i _) i _ j = _ ∧ Function.update y i z j = x j) ∨
      Function.update (Function.update s.phase i _) i _ j = .moving (plane (Function.update y i z) j)
    by_cases hj : j = i
    · subst hj; exact .inr ((Function.update_self ..).trans (by rw [pz]))
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]
      have : plane (Function.update y i z) j = plane y j := by unfold plane; rw [Function.update_of_ne hj]
      rw [this]; exact hN.2 j

/-- **One full cycle of a robot**, from rest to rest. -/
theorem block (e0 : g.ev M = .arrive i) (e1 : g.ev (M + 1) = .look i) (e2 : g.ev (M + 2) = .compute i) (e3 : g.ev (M + 3) = .arrive i)
    (a1 : g.adv (M + 1) = halt 0) (hN : Norm (g.state M) (x, x)) (hL : Lands δ x i z) :
    Norm (g.state (M + 4)) (Function.update x i z, Function.update x i z) ∧ g.Looks (M + 1) i ∧ g.Completes (M + 3) i := by
  have h1 : Norm (g.state (M + 1)) (x, x) ∧ (g.state (M + 1)).phase i = .idle := by
    show Norm ((g.state M).run _ _ (g.adv M) (g.ev M)) (x, x) ∧ ((g.state M).run _ _ (g.adv M) (g.ev M)).phase i = .idle
    rw [e0]
    rcases hN.2 i with ⟨h, -⟩ | h
    · have : (g.state M).run (progAlg (axesAt δ) program 7 3 World.junk) (colouredPaths (axesAt δ) 7 3) (g.adv M) (.arrive i) = g.state M := by
        simp only [EState.run, h]
      rw [this]; exact ⟨hN, h⟩
    · have := arrive_norm (g.adv M) hN h
      rwa [Function.update_eq_self] at this
  have h3 : Norm (g.state (M + 3)) (x, Function.update x i z) ∧ (g.state (M + 3)).phase i = .moving (plane (Function.update x i z) i) := by
    have := look_norm (g.adv (M + 2)) h1.1 h1.2 hL
    rw [← a1, ← e1, ← e2] at this
    exact this
  have h4 := arrive_norm (g.adv (M + 3)) h3.1 h3.2
  rw [← e3, Function.update_self] at h4
  exact ⟨h4.1, ⟨e1, h1.2⟩, e3, _, h3.2⟩

theorem rest_ev {Q : Type*} (k : ℕ) (j : Fin 7) : (rest (4 * (7 * k + j)) : Ev 7 Q) = .arrive j ∧ (rest (4 * (7 * k + j) + 1) : Ev 7 Q) = .look j ∧
    (rest (4 * (7 * k + j) + 2) : Ev 7 Q) = .compute j ∧ (rest (4 * (7 * k + j) + 3) : Ev 7 Q) = .arrive j := by
  have hj := j.isLt
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (7 * k + j.val) := ⟨_, rfl⟩
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) = j := fun u hu =>
    Fin.ext (by show (K + u) / 4 % 7 = j.val; omega)
  rw [← hK]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hrob 0 (by norm_num)]; exact ite_eq_left (by omega)
  · rw [← hrob 1 (by norm_num)]; exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
  · rw [← hrob 2 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left (by omega)))
  · rw [← hrob 3 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))

/-- **One epoch in which only the leader moves.** -/
theorem turn {k : ℕ} (hev : ∀ u, g.ev (S + u) = rest u) (had : ∀ u, g.adv (S + u) = halt 0) (hN : Norm (g.state (S + 28 * k)) (X, X))
    (h1 : ∀ i, i ≠ 3 → Lands δ X i (X i)) (h2 : ∀ i, i ≠ 3 → X' i = X i) (h3 : Lands δ X 3 (X' 3)) (h4 : ∀ i, i ≠ 3 → Lands δ X' i (X' i)) :
    Norm (g.state (S + 28 * (k + 1))) (X', X') ∧ g.Epoch (S + 28 * k) (S + 28 * (k + 1)) := by
  have key : ∀ j ≤ 7, Norm (g.state (S + 4 * (7 * k + j))) (if j ≤ 3 then X else X', if j ≤ 3 then X else X') ∧
      ∀ i : Fin 7, i.val < j → g.Looks (S + 4 * (7 * k + i) + 1) i ∧ g.Completes (S + 4 * (7 * k + i) + 3) i := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      rw [ite_eq_left (by norm_num), show S + 4 * (7 * k + 0) = S + 28 * k by ring]; exact hN
    | succ j ih =>
      intro hj
      obtain ⟨n1, n2⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin 7, i.val = j := ⟨⟨j, by omega⟩, rfl⟩
      obtain ⟨r0, r1, r2, r3⟩ := rest_ev (Q := P) k i
      rw [hi] at r0 r1 r2 r3
      have L : Lands δ (if j ≤ 3 then X else X') i ((if j + 1 ≤ 3 then X else X') i) := by
        rcases lt_trichotomy j 3 with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          exact h1 i fun h' => by rw [h'] at hi; exact absurd hi (by show ¬ (3 = j); omega)
        · have : i = 3 := Fin.ext (by rw [hi, h]; rfl)
          rw [ite_eq_left (by omega), ite_eq_right (by omega), this]; exact h3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact h4 i fun h' => by rw [h'] at hi; exact absurd hi (by show ¬ (3 = j); omega)
      have B := block (g := g) (M := S + 4 * (7 * k + j)) (i := i) ((hev _).trans r0) (by rw [Nat.add_assoc, hev]; exact r1)
        (by rw [Nat.add_assoc, hev]; exact r2) (by rw [Nat.add_assoc, hev]; exact r3) (by rw [Nat.add_assoc]; exact had _) n1 L
      have eX : Function.update (if j ≤ 3 then X else X') i ((if j + 1 ≤ 3 then X else X') i) = if j + 1 ≤ 3 then X else X' := by
        funext b
        by_cases hb : b = i
        · subst hb; exact Function.update_self ..
        · rw [Function.update_of_ne hb]
          rcases lt_trichotomy j 3 with h | h | h
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
            exact (h2 b fun h' => hb (h'.trans (Fin.ext (by rw [hi, h]; rfl)))).symm
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [eX] at B
      refine ⟨by rw [show S + 4 * (7 * k + (j + 1)) = S + 4 * (7 * k + j) + 4 by ring]; exact B.1, fun b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | h
      · exact n2 b h
      · obtain rfl : b = i := Fin.ext (h.trans hi.symm)
        rw [h]; exact B.2
  obtain ⟨n1, n2⟩ := key 7 le_rfl
  rw [ite_eq_right (by norm_num), show S + 4 * (7 * k + 7) = S + 28 * (k + 1) by ring] at n1
  exact ⟨n1, by omega, fun i => ⟨_, _, by omega, by omega, by have : i.val < 7 := i.isLt; omega, (n2 i i.isLt).1, (n2 i i.isLt).2⟩⟩

theorem epochs_of {N : ℕ} (h : ∀ k < N, g.Epoch (S + 28 * k) (S + 28 * (k + 1))) : ∀ j k, k + j = N → g.EpochsBetween j (S + 28 * k) (S + 28 * N)
  | 0, k, hk => by show S + 28 * k ≤ S + 28 * N; omega
  | j + 1, k, hk => ⟨S + 28 * (k + 1), h k (by omega), epochs_of h j (k + 1) (by omega)⟩

/-- **`N` epochs in which only the leader moves**, through the places `X 0, ..., X N`. -/
theorem turns {N : ℕ} {X : ℕ → Fin 7 → ℝ × ℝ} (hev : ∀ u, g.ev (S + u) = rest u) (had : ∀ u, g.adv (S + u) = halt 0)
    (hN : Norm (g.state S) (X 0, X 0)) (h1 : ∀ k ≤ N, ∀ i, i ≠ 3 → Lands δ (X k) i (X k i)) (h2 : ∀ k < N, ∀ i, i ≠ 3 → X (k + 1) i = X k i)
    (h3 : ∀ k < N, Lands δ (X k) 3 (X (k + 1) 3)) :
    Norm (g.state (S + 28 * N)) (X N, X N) ∧ g.EpochsBetween N S (S + 28 * N) := by
  have key : ∀ k ≤ N, Norm (g.state (S + 28 * k)) (X k, X k) := by
    intro k
    induction k with
    | zero => intro _; exact hN
    | succ k ih => intro hk; exact (turn hev had (ih (by omega)) (h1 k (by omega)) (h2 k hk) (h3 k hk) (h1 (k + 1) hk)).1
  exact ⟨key N le_rfl, epochs_of (fun k hk => (turn hev had (key k hk.le) (h1 k hk.le) (h2 k hk) (h3 k hk) (h1 (k + 1) hk)).2) N 0 (zero_add N)⟩

/-! ## Epochs of glued runs -/

theorem epochs_early : ∀ {N s s' t : ℕ}, s' ≤ s → g.EpochsBetween N s t → g.EpochsBetween N s' t
  | 0, _, _, _, h, h' => le_trans h h'
  | _ + 1, _, _, _, h, ⟨u, ⟨h1, h2⟩, h3⟩ => ⟨u, ⟨h.trans h1, fun i => by
      obtain ⟨a, b, c1, c⟩ := h2 i
      exact ⟨a, b, h.trans c1, c⟩⟩, h3⟩

theorem epochs_late : ∀ {N s t t' : ℕ}, t ≤ t' → g.EpochsBetween N s t → g.EpochsBetween N s t'
  | 0, _, _, _, h, h' => le_trans h' h
  | _ + 1, _, _, _, h, ⟨u, h1, h3⟩ => ⟨u, h1, epochs_late h h3⟩

theorem epochs_same {g' : Run δ} {T : ℕ} (h1 : ∀ k < T, g'.ev k = g.ev k) (h2 : ∀ k ≤ T, g'.state k = g.state k) :
    ∀ {N s : ℕ}, g.EpochsBetween N s T → g'.EpochsBetween N s T
  | 0, _, h => h
  | N + 1, s, ⟨u, ⟨h3, h4⟩, h5⟩ => by
    have hu : u ≤ T := epochs_le h5
    refine ⟨u, ⟨h3, fun i => ?_⟩, epochs_same h1 h2 h5⟩
    obtain ⟨a, b, c1, c2, c3, ⟨c4, c5⟩, c6, c7⟩ := h4 i
    refine ⟨a, b, c1, c2, c3, ⟨(h1 a (by omega)).trans c4, by rw [h2 a (by omega)]; exact c5⟩, (h1 b (by omega)).trans c6, ?_⟩
    rw [h2 b (by omega)]; exact c7

/-- `p` up to time `K` and then `g`, if they have the same state there. -/
theorem splice_state (p g : Run δ) {K : ℕ} (h : g.state K = p.state K) :
    ∀ k, (join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).state (K + k) = g.state (K + k)
  | 0 => (join_state p K _ _ K le_rfl).trans h.symm
  | k + 1 => by
    have h1 := join_ev p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k)) k
    have h2 : (join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).adv (K + k) = g.adv (K + k) := by
      have : (join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).adv (K + k) = g.adv (K + (K + k - K)) := ite_eq_right (by omega)
      rw [this, Nat.add_sub_cancel_left]
    have h3 := splice_state p g h k
    show ((join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).state (K + k)).run _ _
      ((join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).adv (K + k))
      ((join p K (fun k => g.ev (K + k)) (fun k => g.adv (K + k))).ev (K + k)) = (g.state (K + k)).run _ _ (g.adv (K + k)) (g.ev (K + k))
    rw [h1, h2, h3]

/-! ## Before the first frame: the leader comes slowly -/

/-- The run that starts in the world and in which the robots take turns with the shortest moves. -/
def slowRun (δ : ℝ) : Run δ := ⟨startConf (axesAt δ) World.1, rest, fun _ => halt 0⟩

/-- **`N` epochs of rule C** from the idle start: the leader is still beyond `1/2`, all robots rest. -/
theorem slow_turns (hδ : 0 < δ) {N : ℕ} (hN : N * δ < 1 / 10) :
    Norm ((slowRun δ).state (0 + 28 * N)) (level (3 / 5 - N * δ, 0), level (3 / 5 - N * δ, 0)) ∧ (slowRun δ).EpochsBetween N 0 (0 + 28 * N) := by
  have hu : ∀ k ≤ N, 1 / 2 < 3 / 5 - k * δ ∧ 3 / 5 - k * δ ≤ 3 / 5 := fun k hk => by
    have h1 : (k : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ.le
    have h2 : 0 ≤ (k : ℝ) * δ := by positivity
    constructor <;> linarith
  refine turns (g := slowRun δ) (S := 0) (X := fun k => level (3 / 5 - k * δ, 0)) (fun u => by rw [zero_add]; rfl) (fun _ => rfl) ?_
    (fun k hk i hi => ?_) (fun k hk i hi => ?_) fun k hk => ?_
  · have e : level (3 / 5 - ((0 : ℕ) : ℝ) * δ, 0) = first := by rw [Nat.cast_zero, zero_mul, sub_zero]; rfl
    show Norm ((slowRun δ).state 0) (level (3 / 5 - ((0 : ℕ) : ℝ) * δ, 0), level (3 / 5 - ((0 : ℕ) : ℝ) * δ, 0))
    rw [e]
    exact ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
  · exact lands_stay (by rw [slow_dest (hu k hk) i, level_foll _ hi])
  · show level _ i = level _ i
    rw [level_foll _ hi, level_foll _ hi]
  · obtain ⟨u1, u2⟩ := hu k hk.le
    have hD := slow_lead_dest (hu k hk.le)
    have l1 : level (3 / 5 - (k : ℝ) * δ, 0) 3 = (3 / 5 - (k : ℝ) * δ, 0) := level_lead _
    have hs : δ ≤ 3 / 5 - k * δ := by
      have := (hu (k + 1) hk).1
      push_cast at this; linarith
    refine lands_go hδ (d := (0, 0)) hD hs (by rw [l1]; simp only; ring) ?_
    show level (3 / 5 - ((k + 1 : ℕ) : ℝ) * δ, 0) 3 = partWay (level (3 / 5 - (k : ℝ) * δ, 0) 3) (0, 0) _
    rw [level_lead, level_lead]
    have h := div_mul_cancel₀ δ (show (3 / 5 - (k : ℝ) * δ) ≠ 0 by linarith)
    unfold partWay
    refine Prod.ext ?_ (by simp)
    simp only
    push_cast
    linear_combination h

/-- **From there to `begun`, `olds`**, as in `SevenIdleLoss.reach_begun`. -/
theorem begun_from {u : ℝ} (hu : 1 / 2 < u ∧ u ≤ 3 / 5) (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {r₀ : Run δ} {K : ℕ} (g₀ : SevenIdleLoss.Good r₀)
    (m₀ : Norm (r₀.state K) (level (u, 0), level (u, 0))) :
    ∃ (r : Run δ) (s : ℕ), SevenIdleLoss.Good r ∧ Ext (fun _ _ => True) r₀ r K s ∧ Fr (r.state s) ∧ Norm (r.state s) (begun, olds) := by
  let any : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ _ => True
  obtain ⟨n1, n2, n3, -⟩ := numbers
  set C := Real.cos (3 * tau) / 3 with hC
  have C3 : C < 1 / 3 := by linarith
  -- the leader looks
  have den : 0 < u - C := by linarith [hu.1]
  have u0 : 0 < u := by linarith [hu.1]
  have Cu : C / u * u = C := div_mul_cancel₀ _ u0.ne'
  have Cu0 : 0 ≤ C / u := div_nonneg n1.le u0.le
  have Cu1 : C / u ≤ 1 := (div_le_one u0).2 (by linarith [hu.1])
  have u2 : 0 ≤ u - 2 / 5 := by linarith [hu.1]
  have b0 : 0 ≤ 1 - C / u := by linarith
  have ez : ((1 * C, (0 : ℝ)) : ℝ × ℝ) = partWay (level (u, 0) 3) (0, 0) (1 - C / u) := by
    rw [slow_lead]; unfold partWay
    exact Prod.ext (by simp only; linear_combination -Cu) (by simp)
  obtain ⟨r₁, N₁, g₁, X₁, m₁⟩ := look_ext (R := any) (i := 3) (d := (0, 0)) (z := (1 * C, 0)) g₀ m₀ rfl (slow_lead_dest hu) b0 (by linarith) ez
    (.inr (by
      rw [slow_lead]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (1 * C - u) ^ 2 + (0 - 0) ^ 2
      nlinarith [hu.1])) trivial
  have e₁ : Function.update (level (u, 0)) 3 (1 * C, 0) = sunk ∅ := upd_l
  rw [e₁] at m₁
  -- it passes (2/5, 0)
  have s3 : sunk ∅ 3 = (1 * C, 0) := pos_l
  obtain ⟨r₂, N₂, g₂, X₂, m₂⟩ := move_ext (R := any) (i := 3) (β := (u - 2 / 5) / (u - C)) g₁ m₁ (div_nonneg u2 den.le)
    ((div_le_one den).2 (by linarith)) trivial
  have e₂ : Function.update (level (u, 0)) 3 (partWay (level (u, 0) 3) (sunk ∅ 3) ((u - 2 / 5) / (u - C))) = level (2 / 5, 0) := by
    have := div_mul_cancel₀ (u - 2 / 5) den.ne'
    have e : partWay (level (u, 0) 3) (sunk ∅ 3) ((u - 2 / 5) / (u - C)) = (2 / 5, 0) := by
      rw [slow_lead, s3]; unfold partWay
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
      rw [fold_odd ho, sub_zero, div_one]; subst h; exact h'
    exact ⟨one_pos, Equiv.refl _, fun i => ⟨key _ _ _ (congrFun (congrArg Prod.fst hv) i) (c1 i), key _ _ _ (congrFun (congrArg Prod.snd hv) i) (c2 i)⟩⟩
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h0 (fun _ _ h => h) (to_begun ⟨h0.le, h1⟩) g₂ le_rfl F₂ m₂
  obtain ⟨r₄, a₄, st⟩ := fair_run g₃ N₃
  refine ⟨r₃, N₃, g₃, (X₁.trans X₂).trans ⟨E₃.le, E₃.old, fun _ _ _ => .inr trivial⟩, ?_, m₃⟩
  have F₃ : Fr (r₄.state N₂) := by rw [st N₂ E₃.le, E₃.old N₂ le_rfl]; exact F₂
  have := p2_frame δ h0 World r₄ a₄ (by show 5 ≤ 7; norm_num) two_hues 1 0 N₂ F₃ N₃ E₃.le
  have : Fr (r₄.state N₃) := this
  rwa [st N₃ le_rfl] at this

/-! ## After the loss: the leader's way down -/

/-- **The places after the loss**: the leader is at `(1/2, h)`, the followers are on their rows under `low`, but robot `6` is two rows
below its row. -/
def lost (h : ℝ) (j : Fin 7) : ℝ × ℝ :=
  if j = 3 then (1 / 2, h) else if j = 6 then (seat 6, rowOf hue low 6 - 2) else (seat j, rowOf hue low j)

theorem lost_lead (h : ℝ) : lost h 3 = (1 / 2, h) := ite_eq_left rfl

theorem lost_six (h : ℝ) : lost h 6 = (seat 6, rowOf hue low 6 - 2) := (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem lost_foll (h : ℝ) {j : Fin 7} (h3 : j ≠ 3) (h6 : j ≠ 6) : lost h j = (seat j, rowOf hue low j) := (ite_eq_right h3).trans (ite_eq_right h6)

theorem lost_same (h h' : ℝ) {j : Fin 7} (h3 : j ≠ 3) : lost h j = lost h' j := by
  by_cases h6 : j = 6
  · rw [h6, lost_six, lost_six]
  · rw [lost_foll h h3 h6, lost_foll h' h3 h6]

theorem lost_seat (h : ℝ) {j : Fin 7} (h3 : j ≠ 3) : (lost h j).1 = seat j := by
  by_cases h6 : j = 6
  · rw [h6, lost_six]
  · rw [lost_foll h h3 h6]

theorem lost_cells (h : ℝ) : Cells (lost h) (Equiv.refl _) := fun j => by
  have c := level_cells (L := (1 / 2, h)) (by show |(1 / 2 : ℝ)| ≤ _; rw [abs_of_pos (by norm_num)]) j
  have e : (lost h j).1 = (level (1 / 2, h) j).1 := by
    by_cases h3 : j = 3
    · rw [h3, lost_lead, level_lead]
    · rw [lost_seat h h3, level_foll _ h3]
  rw [e]; exact c

theorem lost_leads (h : ℝ) : Leads (lost h) 0 3 := leads_of (by decide) (by rw [lost_lead]; show |(1 / 2 : ℝ)| ≤ _; rw [abs_of_pos (by norm_num)])

theorem lost_offs (h : ℝ) : offs 0 (lost h 3).1 = 1 / 2 := by rw [offs_mid, lost_lead]; exact abs_of_pos (by norm_num)

/-- With the leader at `1/2` there is no homecoming and no complete break. -/
theorem lost_rules (h : ℝ) : (¬ ∃ H, HomeX (lost h) H) ∧ ¬ ∃ k, WaitX (lost h) k := by
  constructor
  · rintro ⟨H, -, h2, -⟩
    have := (h2 0 3 (lost_leads h)).1.2
    rw [lost_offs] at this; norm_num at this
  · rintro ⟨k, h2, -⟩
    have := (h2 0 3 (lost_leads h)).1
    rw [lost_offs] at this; norm_num at this

theorem far_half : ¬ Near (1 / 2) 0 := by unfold Near; rw [sub_zero, abs_of_pos (by norm_num)]; norm_num

/-- **The followers rest while the leader is at `1/2`**: the gate of rule F is closed. -/
theorem lost_stay (h : ℝ) {i : Fin 7} (hi : i ≠ 3) : Lands δ (lost h) i (lost h i) := by
  have ho : Odd 7 := by decide
  have hb : Base 7 0 := (base_odd ho).2 rfl
  obtain ⟨Q, hQ⟩ := sight_ex (lost h) hue i (lost h i).2
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := lost_rules h
  have hG : GridStep 1 7 (palette hue) Q (lost h i).1 ((lost h i).1, 0) := by
    refine .inr ⟨?_, .inr ⟨?_, .inl ⟨(inner_ne ho (by norm_num) (lost_cells h) (lost_leads h)).2 hi, .inr ⟨?_, rfl⟩⟩⟩⟩
    · rintro ⟨H, h⟩; exact m1 ⟨_, (homeAt_iff hv).1 h⟩
    · rintro ⟨H, h⟩; exact m2 ⟨_, (waitAt_iff hv).1 h⟩
    · rintro ⟨c, -, f, -, hS⟩
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin 3 => (q.1, if Inner 7 q.1.1 then q.2 else f q.1))
        (Finset.mem_insert_of_mem (b := (((lost h i).1, (0 : ℝ)), c)) (hQ.mem hi.symm))
      have := (hS.1 0 hb _ hm (lost_leads h).2).1
      have this : Near (lost h 3).1 0 := this
      rw [lost_lead] at this
      exact far_half this
  refine lands_stay ((dest_grid (lost_cells h) hQ hG).trans ?_)
  show pt (lost h i).1 (0 + (lost h i).2) = _
  rw [zero_add]

/-- **The leader goes straight down** to `8` below the lowest follower, and is stopped after `δ`. -/
theorem lost_down (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {h : ℝ} (hh : low - 6 ≤ h) : Lands δ (lost h) 3 (1 / 2, h - δ) := by
  have ho : Odd 7 := by decide
  have hb : Base 7 0 := (base_odd ho).2 rfl
  have hc := lost_cells h
  have hl := lost_leads h
  obtain ⟨Q, hQ⟩ := sight_ex (lost h) hue 3 (lost h 3).2
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := lost_rules h
  have pK : (palette hue).card = 3 := by decide
  obtain ⟨j, hj, hj0, hB⟩ := bottom_ex (f := 0) ho (by norm_num) hc hl (by decide) hQ
  have x0 : (lost h 0).2 ≤ low - 3 / 2 := by
    rw [lost_foll h (by decide) (by decide)]; exact row_le (rk_pos (mem_palette hue 0))
  have xh : (lost h 3).2 = h := by rw [lost_lead]
  have hG : GridStep 1 7 (palette hue) Q (lost h 3).1 ((lost h 3).1, (lost h j).2 - (lost h 3).2 - 2 * ((palette hue).card : ℝ) - 2) := by
    refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun h => h 0 hb hl.2, 0, hb, hl.2, .inr ⟨?_, _, hB, ?_⟩⟩⟩⟩
    · rintro ⟨H, h⟩; exact m1 ⟨_, (homeAt_iff hv).1 h⟩
    · rintro ⟨H, h⟩; exact m2 ⟨_, (waitAt_iff hv).1 h⟩
    · rintro ⟨c, -, hS⟩
      have := (hS.1 0 hb _ (Finset.mem_insert_self _ _) hl.2).1
      have this : Near (lost h 3).1 0 := this
      rw [lost_lead] at this
      exact far_half this
    · unfold BreakAt
      rw [lost_offs, xh, pK]
      refine .inr ⟨by norm_num, .inr ⟨?_, .inr ⟨fun h => by linarith [h.1], rfl⟩⟩⟩
      push_cast
      linarith
  have hD := dest_grid hc hQ hG
  have D0 : 0 < h - (lost h j).2 + 8 := by linarith
  refine lands_go h0 (d := ((lost h 3).1, (lost h j).2 - (lost h 3).2 - 2 * ((palette hue).card : ℝ) - 2 + (lost h 3).2)) hD
    (D := h - (lost h j).2 + 8) (by linarith) ?_ ?_
  · rw [pK, xh]; push_cast; ring
  · have e := div_mul_cancel₀ δ D0.ne'
    rw [pK, xh, lost_lead]; unfold partWay
    refine Prod.ext (by simp) ?_
    simp only
    push_cast
    linear_combination e

/-- **`N` epochs after the loss**: robot `6` is still two rows below its row, only the leader has moved. -/
theorem lost_turns (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {h : ℝ} (hh : low - 1 / 3 ≤ h) {N : ℕ} (hN : N * δ ≤ 5) (hev : ∀ u, g.ev (S + u) = rest u)
    (had : ∀ u, g.adv (S + u) = halt 0) (m : Norm (g.state S) (lost h, lost h)) :
    Norm (g.state (S + 28 * N)) (lost (h - N * δ), lost (h - N * δ)) ∧ g.EpochsBetween N S (S + 28 * N) := by
  refine turns (X := fun k => lost (h - k * δ)) hev had ?_ (fun k _ i hi => lost_stay _ hi) (fun k _ i hi => lost_same _ _ hi) fun k hk => ?_
  · show Norm (g.state S) (lost (h - ((0 : ℕ) : ℝ) * δ), lost (h - ((0 : ℕ) : ℝ) * δ))
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact m
  · have h2 : (k : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h0.le
    have := lost_down h0 h1 (h := h - k * δ) (by linarith)
    show Lands δ (lost (h - (k : ℝ) * δ)) 3 (lost (h - ((k + 1 : ℕ) : ℝ) * δ) 3)
    rw [lost_lead (h - ((k + 1 : ℕ) : ℝ) * δ), show h - ((k + 1 : ℕ) : ℝ) * δ = h - k * δ - δ by push_cast; ring]
    exact this

end turns

/-! ## The runs -/

section final

variable {δ : ℝ}

/-- **The loss of two rows is there after `M` epochs, and what leads to it comes after `N` epochs**, in an admitted run from an idle start
(`n = 7`, three colours, spacing `1`, `0 < δ ≤ 1/100`, `N δ < 1/10`, `M δ ≤ 5`).  At `s` the run is in `begun`, `olds`, and `N` epochs have
passed; at `t` the resting leader has a last view that `Fit` leaves out, with every other hypothesis of `SevenAfterFinal.last_view_ends`; at
`T`, `M` epochs after `t`, no robot has an old target and robot `6` is exactly `2` below its row under `low`. -/
theorem late_loss (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {N M : ℕ} (hN : N * δ < 1 / 10) (hM : M * δ ≤ 5) :
    ∃ r : Run δ, EAdmitted (axesAt δ) World.1 r ∧ ∃ s t T, s < t ∧ r.EpochsBetween N 0 s ∧ Framed 1 0 (r.posAt s) (aimAt r s) ∧
      (placesAt r 1 0 s = begun ∧ aimsAt r 1 0 s = olds) ∧ Dropped r 1 0 0 s ∧ (∃ a, s ≤ a ∧ a < t ∧ FarCall r 1 0 0 a) ∧
      SevenHeightFinal.Quiet r 1 0 s t ∧ Unfit hue (placesAt r 1 0 t) (aimsAt r 1 0 t) low 3 ∧ r.EpochsBetween M t T ∧
      ∃ h, placesAt r 1 0 T = lost h ∧ aimsAt r 1 0 T = lost h := by
  have ho : Odd 7 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  obtain ⟨n₁, n₂⟩ := slow_turns h0 hN
  generalize 0 + 28 * N = K at n₁ n₂
  have Nd : 0 ≤ (N : ℝ) * δ := by positivity
  have hu : 1 / 2 < 3 / 5 - N * δ ∧ 3 / 5 - N * δ ≤ 3 / 5 := ⟨by linarith, by linarith⟩
  obtain ⟨r₁, s, g₁, X₁, F₁, m₁⟩ := begun_from hu h0 h1 (r₀ := slowRun δ) ⟨rfl, fun _ => halt_ok δ 0⟩ n₁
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
  obtain ⟨x', y', h, H₂, a3, a4, a5, a6, a7, a8⟩ := loss_chain (y := y) (q := δ) (e := Equiv.refl _) (l := 3) (a := 4) (f := 6) (k := 3) ho le_rfl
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
  have six : ∀ g : Fin 7, y' g = lost h g := fun g => by
    by_cases g3 : g = 3
    · rw [g3, a6, lost_lead]
    · by_cases g6 : g = 6
      · rw [g6, y6, lost_six, s6]
      · rw [a5 g g3 g6, hr g g3, lost_foll h g3 g6]
  have ey : y' = lost h := funext six
  let any : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ _ => True
  have one' : ∀ a b : ℝ × ℝ, partWay a b 1 = b := fun a b => by unfold partWay; exact Prod.ext (by simp) (by simp)
  obtain ⟨r₅, T₁, g₅, E₅, m₅⟩ := move_ext (R := any) (i := 6) (β := 1) g₄ m₄ zero_le_one le_rfl trivial
  obtain ⟨r₆, T₂, g₆, E₆, m₆⟩ := move_ext (R := any) (i := 3) (β := 1) g₅ m₅ zero_le_one le_rfl trivial
  rw [one', one'] at m₆
  have ex : Function.update (Function.update x' 6 (y' 6)) 3 (y' 3) = lost h := by
    funext g
    by_cases g3 : g = 3
    · subst g3; exact (Function.update_self ..).trans (six 3)
    · rw [Function.update_of_ne g3]
      by_cases g6 : g = 6
      · subst g6; exact (Function.update_self ..).trans (six 6)
      · rw [Function.update_of_ne g6, a3 g g3, ← a5 g g3 g6]; exact six g
  rw [ex, ey] at m₆
  have st₆ : ∀ k ≤ T, r₆.state k = r₄.state k := fun k hk => (E₆.old k (hk.trans E₅.le)).trans (E₅.old k hk)
  have Ks : K ≤ s := X₁.le
  have sT : s ≤ T := E.le.trans E₄.le
  have aT : a + 1 ≤ T₂ := E₄.le.trans (E₅.le.trans E₆.le)
  -- the slow start, then this run, then the leader's way down
  have hK : r₆.state K = (slowRun δ).state K := by
    rw [st₆ K (Ks.trans sT), E₄.old K (Ks.trans E.le), E.old K Ks, X₁.old K le_rfl]
  let p : Run δ := join (slowRun δ) K (fun k => r₆.ev (K + k)) (fun k => r₆.adv (K + k))
  let r : Run δ := join p T₂ rest (fun _ => halt 0)
  have KT : K ≤ T₂ := Ks.trans (E.le.trans aT)
  have sp : ∀ k, K ≤ k → k ≤ T₂ → r.state k = r₆.state k := fun k h h' => by
    have := splice_state (slowRun δ) r₆ hK (k - K)
    rw [Nat.add_sub_cancel' h] at this
    exact (join_state p T₂ _ _ k h').trans this
  have sq : ∀ k ≤ K, r.state k = (slowRun δ).state k := fun k h =>
    (join_state p T₂ _ _ k (h.trans KT)).trans (join_state (slowRun δ) K _ _ k h)
  have eq : ∀ k < K, r.ev k = (slowRun δ).ev k := fun k h => by
    have e1 : r.ev k = p.ev k := ite_eq_left (h.trans_le KT)
    have e2 : p.ev k = (slowRun δ).ev k := ite_eq_left h
    exact e1.trans e2
  have hr' : EAdmitted (axesAt δ) World.1 r := ⟨rfl, join_fair p T₂ _, join_adv p T₂ _ _ _
    (join_adv (slowRun δ) K _ _ _ (fun _ => halt_ok δ 0) fun _ => g₆.fine _) fun _ => halt_ok δ 0⟩
  have ad : ∀ u, r.adv (T₂ + u) = halt 0 := fun u => ite_eq_right (by omega)
  obtain ⟨m₇, ep⟩ := lost_turns (g := r) h0 h1 a7.le hM (join_ev p T₂ rest _) ad (by rw [sp T₂ KT le_rfl]; exact m₆)
  have st' : ∀ k, K ≤ k → k ≤ a + 1 → r.state k = r₃.state k := fun k h hk =>
    (sp k h (hk.trans aT)).trans ((st₆ k (hk.trans E₄.le)).trans (E₄.old k hk))
  have Vs : vis (r.state s) = (begun, olds) := by rw [st' s Ks E.le, E.old s le_rfl, m₁.vis]
  have Va : vis (r.state a) = (x, y) := by rw [st' a (Ks.trans E₂.le) (Nat.le_succ a), E₃.old a le_rfl, m₂.vis]
  have Vt : vis (r.state (a + 1)) = (x, y) := by rw [st' _ (Ks.trans E.le) le_rfl, st₃, m₂.vis]
  have S₁ : ∀ k, s ≤ k → k < a + 1 → vis (r.state (k + 1)) = vis (r.state k) ∨ Hush hue δ 3 (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st' k (Ks.trans h) h'.le, st' (k + 1) (Ks.trans (h.trans (Nat.le_succ k))) h']; exact E.step k h h'
  have near : ∀ k, s ≤ k → k ≤ a + 1 → |((vis (r.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [Vs]; exact begun_drop.2.2
    | succ k hk ih =>
      intro hT
      rcases S₁ k hk hT with h | h
      · rw [h]; exact ih (by omega)
      · exact h.1.2.2
  have nw : ∀ u, s ≤ u → u ≤ a + 1 → ¬ ∃ h, WaitX (placesAt r 1 0 u) h := fun u h h' => by
    rw [places_vis]; exact no_wait ho (near u h h')
  refine ⟨r, hr', s, a + 1, T₂ + 28 * M, Nat.lt_succ_of_le E₂.le, epochs_late Ks (epochs_same eq sq n₂), ?_, ⟨?_, ?_⟩, ?_,
    ⟨a, E₂.le, Nat.lt_succ_self a, (6 : Fin 7), ?_, ?_, .inl ?_⟩, fun u h h' => ⟨nw u h h'.le, fun i hi => ?_⟩, ?_, epochs_early aT ep,
    h - M * δ, ?_, ?_⟩
  · have : Fr (r.state s) := by rw [st' s Ks E.le]; exact F₃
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
  · rw [places_vis, m₇.vis]
  · rw [aims_vis, m₇.vis]

theorem lost_inner (h : ℝ) : Inner 7 (lost h 6).1 := (inner_ne (by decide) (by norm_num) (lost_cells h) (lost_leads h)).2 (by decide)

/-- After the loss the height `low` is not kept: robot `6` is more than `1/4` below its row. -/
theorem lost_not_kept {r : Run δ} {T : ℕ} {h : ℝ} (hx : placesAt r 1 0 T = lost h) : ¬ Kept r 1 0 low T := fun K => by
  have := (K.low (6 : Fin 7) (by rw [hx]; exact lost_inner h)).1
  rw [hx, lost_six] at this
  have this : rowOf hue low 6 - 1 / 4 ≤ rowOf hue low 6 - 2 := this
  linarith

/-- After the loss no height holds with a loss up to `19/10`. -/
theorem lost_not_loss {r : Run δ} {T : ℕ} {h : ℝ} (hx : placesAt r 1 0 T = lost h) (hy : aimsAt r 1 0 T = lost h) {Z d : ℝ} (hd : d ≤ 19 / 10) :
    ¬ Loss r 1 0 0 Z d T := fun L => by
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have h1 := L.low
  have h2 := L.row (6 : Fin 7) (by rw [hx]; exact lost_inner h)
    (by rw [hx, lost_six, s6]; show (1 : ℝ) < |3|; rw [abs_of_pos (by norm_num)]; norm_num)
  rw [hy, lost_six] at h2
  have h2 : rowOf hue Z 6 - d ≤ rowOf hue low 6 - 2 := h2
  have rz : ∀ Z, rowOf hue Z 6 = Z - 3 / 2 := fun Z => by unfold rowOf row; rw [r6]; push_cast; ring
  rw [rz, rz] at h2
  linarith [low_neg]

/-- **`SevenAfterFinal.last_view_ends` without `Fit`**, word by word but for the omitted premise.  **REFUTED** (`not_viewEnds`), not to be
used as a hypothesis. -/
def ViewEnds : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  Odd w.1.n → 7 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ (α c ρ : ℝ) (s a t : ℕ), Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s →
  s ≤ a → FarCall r α c ρ a → a < t → SevenHeightFinal.Quiet r α c s t → ∀ l : Fin w.1.n, Leads (placesAt r α c t) 0 l →
  LastView w.1.col (placesAt r α c t) l → aimsAt r α c t l = placesAt r α c t l →
  (∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l) →
  ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧ ∀ N T : ℕ, 1 / 4 ≤ N * (δ / α) → r.EpochsBetween N t T →
    (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ Six.Service.InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
      ∀ t' ≥ T, Kept r α c Z t'

/-- **Refuted by an admitted run from idle robots**: `δ = 1/100`, and `25` epochs after the view robot `6` is two rows below its row. -/
theorem not_viewEnds : ¬ ViewEnds := fun H => by
  obtain ⟨r, h1, s, t, T, -, -, h4, -, h5, ⟨a, h6, h7, h8⟩, h9, hU, h10, h, hx, -⟩ :=
    late_loss (δ := 1 / 100) (N := 0) (M := 25) (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨Z, -, e, h11⟩ := H _ (by norm_num) World r h1 (by show Odd 7; decide) (by show 7 ≤ 7; norm_num) two_hues 1 0 0 s a t h4 h5 h6 h8 h7 h9
    (3 : Fin 7) hU.wide hU.view hU.rest ⟨(0 : Fin 7), (6 : Fin 7), by decide, by decide, by decide, by show hue 0 = hue 3; decide,
      by show hue 6 = hue 3; decide⟩
  have eZ : Z = low := by
    have := e.symm.trans hU.lead
    exact congrArg Prod.snd this
  subst eZ
  exact lost_not_kept hx ((h11 25 T (by norm_num) h10).2 T le_rfl)

end final

end SevenLateLoss

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
