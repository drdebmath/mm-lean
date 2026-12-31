module

public import MobilityMatters.Survey.Separation.Async.ThreeSmall
public import MobilityMatters.Survey.Separation.Async.ThreeFrame

@[expose] public section

/-!
# Third revision for `separation/async`: from distinct columns to a frame that stays

Hub task 6968.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925; for even `n` the two middle robots lead), never the printed one, and the
statements are ours about it.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| P5-a (ours; p. 187), from distinct columns to a frame that stays | `p5_frame : P5_frame` | PROVED with `C = 3`, no hypothesis |
| rule A moves nobody farther than width + height (ours) | `near_until` | PROVED, before the first row or frame |
| rule B: a row or a frame after `⌈height/δ⌉` epochs (ours) | `row_or_frame` | PROVED, for distinct abscissae from `s` on, `5 ≤ n`, two colours |
| rule C keeps the ends and the places of a row (ours) | `onRow_until` | PROVED, as long as there is no frame |
| rule C: one more rank at its place every `⌈length/δ⌉` epochs (ours) | `ranks_done` | PROVED, as long as there is no frame |

`p5_frame` has only the hypotheses of the named statement `P5_frame`.  It uses `p2_enter` and `p2_frame`.  The
constant does not depend on the minimum move `δ`.

## The argument

Let `H`, `W` be the height and the width of the start.  Suppose that there is no frame up to the time `T`.

1. **Rule A** (`near_until`).  Before the first row every place is at most `W + H` from the starting abscissa.
   So the first row has a length of at most `3 W + 2 H`.
2. **Rule B** (`row_or_frame`).  The greatest height is constant.  The measure is the distance of a robot to
   it.  An epoch lowers it by `δ`, or to `0`.  So the robots are on one row after `⌈H/δ⌉` epochs.
3. **Rule C** (`ranks_done`).  The ends of the row, and so the equidistant places, are constant.  The measure is
   the distance of a robot to its place; it never grows.  A robot that has to go to the right is blocked only
   by a robot on its right that also still has to go to the right, and the same holds for the left.  The rank
   of a robot is the number of robots on the side to which it has to go.  When all smaller ranks are at their
   places, every epoch gains `δ`.  So every `⌈(3 W + 2 H)/δ⌉` epochs one more rank is at its place, and after
   `n` times as many the abscissae are equidistant, which is a frame.
4. `⌈H/δ⌉ + n (3 ⌈W/δ⌉ + 2 ⌈H/δ⌉) ≤ 3 n (⌈H/δ⌉ + ⌈W/δ⌉)`.  The frame is entered with all targets in their
   cells (`p2_enter`) and stays (`p2_frame`).

## Tests: evidence, not a proof

A search in exact rational arithmetic with rules A, B and C, `n = 5, …, 8`: 117907 random asynchronous runs with
stops at the minimum move and outdated *Looks*, both rights.  Frames that are not equidistant were ignored, so the
time is not underestimated.  None needed more than `0.35` times `epochs`.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

section reach

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-! ## A measure that gains the minimum move in every epoch -/

/-- A quantity that no event of `[s, T)` lowers. -/
theorem climb_mono {f : ℕ → ℝ} {s T : ℕ} (h : ∀ t, s ≤ t → t < T → f t ≤ f (t + 1)) {a b : ℕ}
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ T) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) (by omega))

/-- **Progress in epochs.**  The place `x` and the target `y` of a robot never go back; a *Look* gives a target
at `G`, or at least `δ` ahead; a completed cycle ends at the target.  Then `k` epochs gain `k δ`, or reach `G`. -/
theorem climb (hδ : 0 < δ) {i : Fin w.1.n} {x y : ℕ → ℝ} {G : ℝ} {T : ℕ} : ∀ (k : ℕ) {s : ℕ},
    (∀ t, s ≤ t → t < T → x t ≤ x (t + 1)) → (∀ t, s ≤ t → t < T → y t ≤ y (t + 1)) →
    (∀ t, s ≤ t → t < T → r.Completes t i → y t ≤ x (t + 1)) →
    (∀ t, s ≤ t → t < T → r.Looks t i → min G (x t + δ) ≤ y (t + 1)) →
    r.EpochsBetween k s T → min G (x s + k * δ) ≤ x T
  | 0, s, hx, _, _, _, hE => by
    have := climb_mono hx le_rfl (show s ≤ T from hE) le_rfl
    simpa using (min_le_right G (x s)).trans this
  | k + 1, s, hx, hy, hc, hl, ⟨u, he, hE⟩ => by
    have huT := epochs_le hE
    have hsu := he.1
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := he.2 i
    have hne : a ≠ b := by
      rintro rfl
      have := h4.1.symm.trans h5.1
      cases this
    have e1 := climb_mono hx le_rfl h1 (by omega)
    have e2 := hl a h1 (by omega) h4
    have e3 := climb_mono hy (by omega : s ≤ a + 1) (by omega : a + 1 ≤ b) (by omega)
    have e4 := hc b (by omega) (by omega) h5
    have e5 := climb_mono hx (by omega : s ≤ b + 1) (by omega : b + 1 ≤ u) huT
    have ih := climb hδ k (s := u) (fun t ht => hx t (by omega)) (fun t ht => hy t (by omega))
      (fun t ht => hc t (by omega)) (fun t ht => hl t (by omega)) hE
    have hk : 0 ≤ (k : ℝ) * δ := by positivity
    refine le_trans (le_min (min_le_left _ _) ?_) ih
    push_cast
    rcases le_total G (x a + δ) with h | h
    · rw [min_eq_left h] at e2
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at e2
      exact (min_le_right _ _).trans (by linarith)

/-- A non-rigid move along one axis: the coordinates of the stop, and the minimum move. -/
theorem stop_coord {p D z : P} (h : NonRigidMove δ p D z) (k : Fin 2) (hk : ∀ l, l ≠ k → D l = p l) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (∀ l, z l = p l + b * (D l - p l)) ∧ (z = D ∨ δ ≤ |z k - p k|) := by
  obtain ⟨b, h0, h1, hb⟩ := Two.Pre.seg h.1
  refine ⟨b, h0, h1, hb, h.2.imp id fun hd => ?_⟩
  have e : ∀ l, l ≠ k → z l = p l := fun l hl => by rw [hb l, hk l hl]; ring
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
  fin_cases k
  · have := e 1 (by decide)
    rw [this, dist_self, Real.dist_eq, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_sub_comm] at hd
    exact hd
  · have := e 0 (by decide)
    rw [this, dist_self, Real.dist_eq, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_sub_comm] at hd
    exact hd

/-- **One event, seen from robot `j`**: it advances towards its target (or does nothing), or it looks. -/
theorem event_of (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t))
    (j : Fin w.1.n) :
    (∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (∀ l, r.posAt (t + 1) j l = r.posAt t j l + b * (aimAt r t j l - r.posAt t j l)) ∧
      aimAt r (t + 1) j = aimAt r t j) ∨
    ∃ (σ : ℝ) (D : P) (b : ℝ) (O : Seen w.1.m), aimAt r t j = r.posAt t j ∧
      r.posAt (t + 1) j = r.posAt t j ∧ Two.ViewOf (r.posAt t) w.1.col j O ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (∀ l, aimAt r (t + 1) j l = r.posAt t j l + b * (D l - r.posAt t j l)) ∧
      (σ = 1 ∨ σ = -1) ∧ Step σ (r.posAt t j) O D := by
  have same : r.posAt (t + 1) j = r.posAt t j → aimAt r (t + 1) j = aimAt r t j →
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
        (∀ l, r.posAt (t + 1) j l = r.posAt t j l + b * (aimAt r t j l - r.posAt t j l)) ∧
        aimAt r (t + 1) j = aimAt r t j := fun h1 h2 =>
    ⟨0, le_rfl, zero_le_one, fun l => by rw [h1]; ring, h2⟩
  rcases run_event hr hp with ⟨h1, h2⟩ | ⟨i, q, hq, h1, h2⟩ |
    ⟨i, z, σ, D, b, O, hi, h1, h2, hv, -, hσ, b0, b1, hz, hD⟩
  · exact .inl (same (by rw [h1]) (by rw [h2]))
  · left
    by_cases hj : j = i
    · subst hj
      obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
      exact ⟨b, b0, b1, fun l => by rw [h1, Function.update_self]; exact hb l, by rw [h2]⟩
    · exact same (by rw [h1, Function.update_of_ne hj]) (by rw [h2])
  · by_cases hj : j = i
    · subst hj
      exact .inr ⟨σ, D, b, O, hi, by rw [h1], hv, b0, b1,
        fun l => by rw [h2, Function.update_self]; exact hz l, hσ, hD⟩
    · exact .inl (same (by rw [h1]) (by rw [h2, Function.update_of_ne hj]))

/-! ## The first row and the first frame -/

/-- At time `t` the robots are on one row with distinct abscissae. -/
def LevelAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop :=
  (Function.Injective fun i => r.posAt t i 0) ∧ ∀ i j, r.posAt t i 1 = r.posAt t j 1

/-- At time `t` the places are a frame. -/
def SomeFrame (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop :=
  ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))

variable (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hr hn h2

/-- Without a row and without a frame the invariant of rules A and B holds. -/
theorem pre_at {t : ℕ} (hf : ¬ SomeFrame r t) (hl : ¬ LevelAt r t) :
    Two.Pre w.1.start (r.posAt t) (aimAt r t) := by
  cases phase_all hr hn h2 t with
  | framed α c h => exact absurd ⟨α, c, h.isFrame⟩ hf
  | early h _ _ => exact h
  | row L R k h _ => exact absurd ⟨h.inj, h.row⟩ hl

omit hr in
/-- With distinct abscissae, no row and no frame: rule B. -/
theorem rise_at {t : ℕ} (hf : ¬ SomeFrame r t) (hl : ¬ LevelAt r t)
    (hx : Function.Injective fun i => r.posAt t i 0) {i : Fin w.1.n} {O : Seen w.1.m} {σ : ℝ} {D : P}
    (hv : Two.ViewOf (r.posAt t) w.1.col i O) (hD : Step σ (r.posAt t i) O D) :
    D 0 = r.posAt t i 0 ∧ (∃ j, D 1 = r.posAt t j 1) ∧ ∀ j, r.posAt t j 1 ≤ D 1 := by
  rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α, c, hF⟩, -⟩ | ⟨-, d0, ⟨q, hq, d1⟩, hle⟩⟩
  · exact absurd ⟨hx, hu.1⟩ hl
  · exact absurd ⟨α, c, hF.1⟩ hf
  · rw [hv.pos_eq] at hq hle
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨d0, ⟨j, d1⟩, fun j => hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

/-! ## Rule A: nobody goes far -/

/-- **Rule A moves nobody farther than `W + H`**, `W` and `H` the width and the height of the start: before
the first row and the first frame. -/
theorem near_until {W H : ℝ} (hW : ∀ i j, |w.1.start i 0 - w.1.start j 0| ≤ W)
    (hH : ∀ i j, |w.1.start i 1 - w.1.start j 1| ≤ H) : ∀ t,
    (∀ u < t, ¬ SomeFrame r u ∧ ¬ LevelAt r u) → ∀ j, |r.posAt t j 0 - w.1.start j 0| ≤ W + H ∧
      |aimAt r t j 0 - w.1.start j 0| ≤ W + H := by
  have i0 : Fin w.1.n := ⟨0, by omega⟩
  have W0 : 0 ≤ W := (abs_nonneg _).trans (hW i0 i0)
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH i0 i0)
  intro t
  induction t with
  | zero =>
    intro _ j
    obtain ⟨e1, e2⟩ := run_start hr
    rw [e1, e2, sub_self, abs_zero]
    exact ⟨by linarith, by linarith⟩
  | succ t ih =>
    intro hu j
    have ih := ih fun u h => hu u (by omega)
    obtain ⟨hf, hl⟩ := hu t (by omega)
    have h := pre_at hr hn h2 hf hl
    have mid : ∀ {a b s β : ℝ}, 0 ≤ β → β ≤ 1 → |a - s| ≤ W + H → |b - s| ≤ W + H →
        |a + β * (b - a) - s| ≤ W + H := by
      intro a b s β b0 b1 ha hb
      rw [abs_le] at *
      have := mix (lo := s - (W + H)) (hi := s + (W + H)) b0 b1 (a := a) (b := b)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      constructor <;> linarith
    rcases event_of hr (h.injective w.2.2.1) j with ⟨b, b0, b1, hp, hg⟩ |
      ⟨σ, D, b, O, hi, hp, hv, b0, b1, hg, hσ, hD⟩
    · rw [hg, hp 0]
      exact ⟨mid b0 b1 (ih j).1 (ih j).2, (ih j).2⟩
    rw [hp, hg 0]
    refine ⟨(ih j).1, mid b0 b1 (ih j).1 ?_⟩
    by_cases hs : SharedIn (r.posAt t)
    swap
    · rw [(rise_at hn h2 hf hl (inj_of_not_shared hs) hv hD).1]; exact (ih j).1
    have hh := h.shared hs
    rcases hD with ⟨-, e⟩ | ⟨-, ⟨-, hD⟩ | ⟨hsh, -⟩⟩
    · rw [e]; exact (ih j).1
    swap
    · exact absurd (hv.shared.2 hs) hsh
    rcases hD with ⟨⟨⟨q, hq, hq0⟩, -⟩, -, hD⟩ | ⟨-, e⟩
    swap
    · rw [e]; exact (ih j).1
    -- the robot stands on its starting column
    obtain ⟨a, ha, rfl⟩ := (hv.mem _).1 hq
    have hj0 : r.posAt t j 0 = w.1.start j 0 := (loose_home h.loose w.2.2.1 (Ne.symm ha) hq0.symm).2
    rcases hD with ⟨-, q, hq, -, e⟩ | ⟨-, q, hq, -, -, e⟩
    · obtain ⟨c, -, rfl⟩ := (hv.mem _).1 hq
      have e' : D 0 - w.1.start j 0 = σ * (w.1.start c 1 - w.1.start j 1) := by
        rw [← (hh c).1, ← (hh j).1, ← hj0]; exact e
      have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [e', abs_mul, hσ', one_mul]
      linarith [hH c j]
    · obtain ⟨c, -, rfl⟩ := (hv.mem _).1 hq
      have e' : D 0 - w.1.start j 0 =
          ((r.posAt t c 0 - w.1.start c 0) + (w.1.start c 0 - w.1.start j 0)) / 5 := by
        rw [← hj0]; simp only at e; linarith
      have a1 := abs_le.1 (ih c).1
      have a2 := abs_le.1 (hW c j)
      rw [e', abs_le]
      constructor <;> linarith

/-! ## Rule B: a row -/

/-- **A row or a frame after `k` epochs**, if the abscissae are distinct from `s` on and `k δ` is at least the
height of the start. -/
theorem row_or_frame (hδ : 0 < δ) {H : ℝ} (hH : ∀ i j, |w.1.start i 1 - w.1.start j 1| ≤ H) {k s T : ℕ}
    (hk : H ≤ k * δ) (hx : ∀ t ≥ s, Function.Injective fun i => r.posAt t i 0)
    (hE : r.EpochsBetween k s T) : ∃ t ≤ T, SomeFrame r t ∨ LevelAt r t := by
  by_contra hcon
  have no : ∀ t ≤ T, ¬ SomeFrame r t ∧ ¬ LevelAt r t := fun t ht =>
    ⟨fun h => hcon ⟨t, ht, .inl h⟩, fun h => hcon ⟨t, ht, .inr h⟩⟩
  have pre : ∀ t ≤ T, Two.Pre w.1.start (r.posAt t) (aimAt r t) := fun t ht =>
    pre_at hr hn h2 (no t ht).1 (no t ht).2
  have hsT := epochs_le hE
  have : Nonempty (Fin w.1.n) := ⟨⟨0, by omega⟩⟩
  -- the greatest height is constant
  obtain ⟨top, htop⟩ := Finite.exists_max fun i => w.1.start i 1
  set M := w.1.start top 1 with hM
  have cap : ∀ t ≤ T, ∀ i, aimAt r t i 1 ≤ M := fun t ht i => by
    obtain ⟨j, hj⟩ := (pre t ht).cap i
    exact hj.trans (htop j)
  have goal : ∀ t, s ≤ t → t ≤ T → ∀ {i : Fin w.1.n} {O : Seen w.1.m} {σ : ℝ} {D : P},
      Two.ViewOf (r.posAt t) w.1.col i O → Step σ (r.posAt t i) O D →
      D 0 = r.posAt t i 0 ∧ D 1 = M := by
    intro t hs ht i O σ D hv hD
    obtain ⟨d0, ⟨j, d1⟩, d2⟩ := rise_at hn h2 (no t ht).1 (no t ht).2 (hx t hs) hv hD
    refine ⟨d0, le_antisymm ?_ (((pre t ht).low top).trans (d2 top))⟩
    rw [d1]; exact ((pre t ht).up j).trans (cap t ht j)
  have key : ∀ i, r.posAt T i 1 = M := by
    intro i
    have up : ∀ t, s ≤ t → t < T → r.posAt t i 1 ≤ r.posAt (t + 1) i 1 ∧
        aimAt r t i 1 ≤ aimAt r (t + 1) i 1 := by
      intro t hs ht
      have h := pre t ht.le
      rcases event_of hr (h.injective w.2.2.1) i with ⟨b, b0, b1, hp, hg⟩ |
        ⟨σ, D, b, O, hi, hp, hv, b0, b1, hg, -, hD⟩
      · rw [hg, hp 1]
        exact ⟨by linarith [mul_nonneg b0 (sub_nonneg.2 (h.up i))], le_rfl⟩
      · rw [hp, hg 1, (goal t hs ht.le hv hD).2, hi]
        have := (h.up i).trans (cap t ht.le i)
        exact ⟨le_rfl, by linarith [mul_nonneg b0 (sub_nonneg.2 this)]⟩
    have h := climb (r := r) hδ (i := i) (x := fun t => r.posAt t i 1) (y := fun t => aimAt r t i 1) (G := M) k
      (fun t a b => (up t a b).1) (fun t a b => (up t a b).2)
      (fun t _ _ hc => (congrArg (fun q : P => q 1) (pos_of_completes hc)).ge) (fun t hs ht hl => by
        have h := pre t ht.le
        obtain ⟨σ, D, O, -, hm, hv, -, hD⟩ := look_dest hr (h.injective w.2.2.1) hl
        obtain ⟨d0, d1⟩ := goal t hs ht.le hv hD
        obtain ⟨b, b0, b1, hz, e | e⟩ := stop_coord hm 1 (fun l hl => by
          obtain rfl : l = 0 := by omega
          exact d0)
        · show min M _ ≤ aimAt r (t + 1) i 1
          rw [e, d1]; exact min_le_left _ _
        · refine (min_le_right _ _).trans ?_
          have h3 := (h.up i).trans (cap t ht.le i)
          have h4 : 0 ≤ aimAt r (t + 1) i 1 - r.posAt t i 1 := by
            rw [hz 1, d1]; linarith [mul_nonneg b0 (sub_nonneg.2 h3)]
          rw [abs_of_nonneg h4] at e
          show r.posAt t i 1 + δ ≤ aimAt r (t + 1) i 1
          linarith) hE
    have h1 := (pre s hsT).low i
    have h3 := (abs_le.1 (hH top i)).2
    rw [min_eq_left (show M ≤ r.posAt s i 1 + k * δ by linarith)] at h
    exact le_antisymm (((pre T le_rfl).up i).trans (cap T le_rfl i)) h
  exact (no T le_rfl).2 ⟨hx T hsT, fun i j => (key i).trans (key j).symm⟩

/-! ## Rule C: the equidistant places -/

omit hr in
/-- On a row that is not a frame: rule C, to the equidistant place or, if a robot is on the way, nowhere. -/
theorem line_at {t : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n} (hf : ¬ SomeFrame r t)
    (h : Two.OnRow (r.posAt t) (aimAt r t) L R k) {i : Fin w.1.n} {O : Seen w.1.m} {σ : ℝ} {D : P}
    (hv : Two.ViewOf (r.posAt t) w.1.col i O) (hD : Step σ (r.posAt t i) O D) :
    Line (r.posAt t i) O D ∧ D 1 = r.posAt t i 1 ∧ (D 0 = Two.place w.1.n L R (k i) ∨
      D 0 = r.posAt t i 0 ∧ ∃ j, j ≠ i ∧
        (r.posAt t j 0 - r.posAt t i 0) * (r.posAt t j 0 - Two.place w.1.n L R (k i)) ≤ 0) := by
  rcases rule_cases hn hv h2 h.inj hD with ⟨-, hD⟩ | ⟨hu, -⟩
  swap
  · exact absurd ⟨h.row, fun ⟨α, c, he⟩ => hf ⟨α, c, equi_frame hn he⟩⟩ hu
  refine ⟨hD, hD.1, ?_⟩
  obtain ⟨-, a, ha, b, hb, hab, z, hz, hD0⟩ := hD
  rw [hv.pos_eq] at ha hb hab hz
  obtain rfl := h.spot hn hab ha hb hz
  rcases hD0 with ⟨⟨q, hq, hle⟩, e⟩ | ⟨-, e⟩
  · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
    exact .inr ⟨e, j, hj, hle⟩
  · exact .inl e

/-- **The row stays, with the same ends and the same order**, as long as there is no frame. -/
theorem onRow_until {s T : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n} (hf : ∀ t ≤ T, ¬ SomeFrame r t)
    (h : Two.OnRow (r.posAt s) (aimAt r s) L R k) : ∀ t, s ≤ t → t ≤ T →
    Two.OnRow (r.posAt t) (aimAt r t) L R k := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact fun _ => h
  | succ t hst ih =>
    intro ht
    have h := ih (by omega)
    rcases run_event hr (fun a b e => h.inj (congrArg (fun q : P => q 0) e)) with
      ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move hq
    · rw [hp, hg]
      exact h.look hn hv h0 h1 (line_at hn h2 (hf t (by omega)) h hv hD).1 hz

/-- The number of robots on the side `ε` of the robot with index `κ` on a row of `n` robots. -/
def ahead (n : ℕ) (ε : ℝ) (κ : ℕ) : ℕ := if ε = 1 then n - 1 - κ else κ

/-- **One more rank after every `E` epochs.**  On a row without a frame, with `E δ` at least its length, every
robot has a side `ε` to which it has to go, and after `m E` epochs all robots with fewer than `m` robots on this
side are at their places. -/
theorem ranks_done (hδ : 0 < δ) {s T E : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (hf : ∀ t ≤ T, ¬ SomeFrame r t) (hrow : ∀ t, s ≤ t → t ≤ T → Two.OnRow (r.posAt t) (aimAt r t) L R k)
    (hE : R - L ≤ E * δ) : ∃ ε : Fin w.1.n → ℝ, ∀ m v, r.EpochsBetween (m * E) s v → v ≤ T →
      ∀ i, ahead w.1.n (ε i) (k i) < m → r.posAt v i 0 = Two.place w.1.n L R (k i) := by
  by_cases hsT : s ≤ T
  swap
  · exact ⟨fun _ => 1, fun m v h hv => absurd ((epochs_le h).trans hv) hsT⟩
  set π : Fin w.1.n → ℝ := fun i => Two.place w.1.n L R (k i) with hπ
  -- the side of every robot
  have side : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * r.posAt s i 0 ≤ ε * aimAt r s i 0 ∧
      ε * aimAt r s i 0 ≤ ε * π i := fun i => by
    rcases (hrow s le_rfl hsT).way i with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨1, .inl rfl, by linarith, by simp only [hπ]; linarith⟩
    · exact ⟨-1, .inr rfl, by linarith, by simp only [hπ]; linarith⟩
  choose ε hε hs1 hs2 using side
  have inj : ∀ t, s ≤ t → t ≤ T → Function.Injective (r.posAt t) := fun t a b x y e =>
    (hrow t a b).inj (congrArg (fun q : P => q 0) e)
  have mul_mix : ∀ e a b c : ℝ, e * (a + b * (c - a)) = e * a + b * (e * c - e * a) := by intros; ring
  -- one event: places and targets go on to the side, not past the place
  have step : ∀ t, s ≤ t → t < T → ∀ i,
      (ε i * r.posAt t i 0 ≤ ε i * aimAt r t i 0 ∧ ε i * aimAt r t i 0 ≤ ε i * π i) →
      (ε i * r.posAt (t + 1) i 0 ≤ ε i * aimAt r (t + 1) i 0 ∧ ε i * aimAt r (t + 1) i 0 ≤ ε i * π i) ∧
        ε i * r.posAt t i 0 ≤ ε i * r.posAt (t + 1) i 0 ∧ ε i * aimAt r t i 0 ≤ ε i * aimAt r (t + 1) i 0 := by
    intro t a b i ⟨c1, c2⟩
    rcases event_of hr (inj t a b.le) i with ⟨β, b0, b1, hp, hg⟩ |
      ⟨σ, D, β, O, hi, hp, hv, b0, b1, hg, -, hD⟩
    · rw [hg, hp 0, mul_mix]
      have := mix b0 b1 (lo := ε i * r.posAt t i 0) (hi := ε i * aimAt r t i 0) ⟨le_rfl, c1⟩ ⟨c1, le_rfl⟩
      exact ⟨⟨this.2, c2⟩, this.1, le_rfl⟩
    · rw [hp, hg 0, mul_mix, hi]
      have c3 := c1.trans c2
      have hD0 : ε i * r.posAt t i 0 ≤ ε i * D 0 ∧ ε i * D 0 ≤ ε i * π i := by
        rcases (line_at hn h2 (hf t b.le) (hrow t a b.le) hv hD).2.2 with e | ⟨e, -⟩ <;> rw [e]
        · exact ⟨c3, le_rfl⟩
        · exact ⟨le_rfl, c3⟩
      have := mix b0 b1 (lo := ε i * r.posAt t i 0) (hi := ε i * π i) ⟨le_rfl, c3⟩ hD0
      exact ⟨this, le_rfl, this.1⟩
  have stay : ∀ t, s ≤ t → t ≤ T → ∀ i,
      ε i * r.posAt t i 0 ≤ ε i * aimAt r t i 0 ∧ ε i * aimAt r t i 0 ≤ ε i * π i := by
    intro t a
    induction t, a using Nat.le_induction with
    | base => exact fun _ i => ⟨hs1 i, hs2 i⟩
    | succ t a ih => exact fun b i => (step t a (by omega) i (ih (by omega) i)).1
  have at_place : ∀ {i : Fin w.1.n} {x : ℝ}, ε i * x = ε i * π i → x = π i := by
    intro i x e
    rcases hε i with h | h <;> rw [h] at e <;> linarith
  refine ⟨ε, fun m => ?_⟩
  induction m with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro v' hEE hv' i hi
    rw [Nat.succ_mul] at hEE
    obtain ⟨v, e1, e2⟩ := epochs_add _ hEE
    have hsv := epochs_le e1
    have hvv := epochs_le e2
    -- the smaller ranks are at their places from `v` on
    have done : ∀ t, v ≤ t → t ≤ T → ∀ j, ahead w.1.n (ε j) (k j) < m → r.posAt t j 0 = π j := by
      intro t a b j hj
      have h0 := ih v e1 (by omega) j hj
      have h1 := climb_mono (f := fun t => ε j * r.posAt t j 0)
        (fun t a b => (step t a b j (stay t a b.le j)).2.1) hsv a b
      have h3 := stay t (by omega) b j
      simp only [h0] at h1
      exact at_place (le_antisymm (h3.1.trans h3.2) h1)
    -- so nobody is on the way of robot `i`
    have free : ∀ t, v ≤ t → t ≤ T → ∀ j, j ≠ i →
        ¬ (r.posAt t j 0 - r.posAt t i 0) * (r.posAt t j 0 - π i) ≤ 0 := by
      intro t a b j hj hle
      have hO := hrow t (by omega) b
      have hxi := stay t (by omega) b i
      have hxj := stay t (by omega) b j
      have hne : r.posAt t j 0 ≠ r.posAt t i 0 := fun e => hj (hO.inj e)
      have hki := (k i).isLt
      have hkj := (k j).isLt
      unfold ahead at hi
      rcases hε i with h | h
      · rw [h] at hxi hi
        rw [ite_eq_left rfl] at hi
        have h1 : r.posAt t i 0 < r.posAt t j 0 ∧ r.posAt t j 0 ≤ π i := by
          rcases lt_or_gt_of_ne hne with h' | h'
          · nlinarith [mul_pos (sub_pos.2 h') (show 0 < π i - r.posAt t j 0 by linarith)]
          · refine ⟨h', ?_⟩
            by_contra hc
            nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 (not_le.1 hc))]
        have h3 := (hO.lt_iff i j).1 h1.1
        have h4 : π i < π j := Two.place_lt hn hO.lt (Fin.lt_def.1 h3)
        have h5 : ε j = 1 := by
          rcases hε j with h' | h'
          · exact h'
          · rw [h'] at hxj; linarith
        have h6 := done t a b j (by
          unfold ahead
          rw [h5, ite_eq_left rfl]
          have := Fin.lt_def.1 h3
          omega)
        linarith
      · rw [h] at hxi hi
        rw [ite_eq_right (by norm_num)] at hi
        have h1 : r.posAt t j 0 < r.posAt t i 0 ∧ π i ≤ r.posAt t j 0 := by
          rcases lt_or_gt_of_ne hne with h' | h'
          · refine ⟨h', ?_⟩
            by_contra hc
            nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 (not_le.1 hc))]
          · nlinarith [mul_pos (sub_pos.2 h') (show 0 < r.posAt t j 0 - π i by linarith)]
        have h3 := (hO.lt_iff j i).1 h1.1
        have h4 : π j < π i := Two.place_lt hn hO.lt (Fin.lt_def.1 h3)
        have h5 : ε j = -1 := by
          rcases hε j with h' | h'
          · rw [h'] at hxj; linarith
          · exact h'
        have h6 := done t a b j (by
          unfold ahead
          rw [h5, ite_eq_right (by norm_num)]
          have := Fin.lt_def.1 h3
          omega)
        linarith
    -- robot `i` gains the minimum move in every epoch
    have h := climb (r := r) hδ (i := i) (x := fun t => ε i * r.posAt t i 0) (y := fun t => ε i * aimAt r t i 0)
      (G := ε i * π i) (T := v') E (s := v)
      (fun t a b => (step t (by omega) (by omega) i (stay t (by omega) (by omega) i)).2.1)
      (fun t a b => (step t (by omega) (by omega) i (stay t (by omega) (by omega) i)).2.2)
      (fun t _ _ hc => (congrArg (fun q : P => ε i * q 0) (pos_of_completes hc)).ge) (fun t a b hl => by
        have b' : t ≤ T := by omega
        have hO := hrow t (by omega) b'
        obtain ⟨σ, D, O, -, hm, hv, -, hD⟩ := look_dest hr (inj t (by omega) b') hl
        obtain ⟨-, d1, hD0⟩ := line_at hn h2 (hf t b') hO hv hD
        have d0 : D 0 = π i := by
          rcases hD0 with e | ⟨-, j, hj, hle⟩
          · exact e
          · exact absurd hle (free t a b' j hj)
        obtain ⟨c, c0, c1, hz, e | e⟩ := stop_coord hm 0 (fun l hl => by
          obtain rfl : l = 1 := by omega
          exact d1)
        · show min _ _ ≤ ε i * aimAt r (t + 1) i 0
          rw [e, d0]; exact min_le_left _ _
        · refine (min_le_right _ _).trans ?_
          show ε i * r.posAt t i 0 + δ ≤ ε i * aimAt r (t + 1) i 0
          have h3 := stay t (by omega) b' i
          have h4 := mul_nonneg c0 (sub_nonneg.2 (h3.1.trans h3.2))
          have h5 : ε i * aimAt r (t + 1) i 0 = ε i * r.posAt t i 0 +
              c * (ε i * π i - ε i * r.posAt t i 0) := by rw [hz 0, d0, mul_mix]
          rcases hε i with h' | h' <;> rw [h'] at h4 h5 ⊢
          · rw [abs_of_nonneg (by linarith)] at e; linarith
          · rw [abs_of_nonpos (by linarith)] at e; linarith) e2
    have hO := hrow v hsv (by omega)
    have hpl : L ≤ π i ∧ π i ≤ R := by
      have hr' : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
      have hki : ((k i : ℕ) : ℝ) ≤ (w.1.n : ℝ) - 1 := by
        have : (k i : ℕ) + 1 ≤ w.1.n := (k i).isLt
        have : (((k i : ℕ) + 1 : ℕ) : ℝ) ≤ w.1.n := by exact_mod_cast this
        push_cast at this; linarith
      have q0 : 0 ≤ ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
      have q1 : ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hki (by linarith)
      have := mix q0 q1 (lo := L) (hi := R) ⟨le_rfl, hO.lt.le⟩ ⟨hO.lt.le, le_rfl⟩
      simp only [hπ, Two.place]
      rw [mul_comm (R - L)]; exact this
    have hends := hO.ends hn i
    have hG : ε i * π i ≤ ε i * r.posAt v i 0 + E * δ := by
      rcases hε i with h' | h' <;> rw [h'] <;> linarith [hpl.1, hpl.2, hends.1, hends.2]
    rw [min_eq_left hG] at h
    have h3 := stay v' (by omega) hv' i
    exact at_place (le_antisymm (h3.1.trans h3.2) h)

end reach

/-! ## The statement -/

/-- Robots at the equidistant places of a row have equidistant abscissae. -/
theorem equi_of_places {n : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {L R : ℝ} (hLR : L < R) (k : Fin n ≃ Fin n)
    (h : ∀ i, p i 0 = Two.place n L R (k i)) :
    Equi n ((R - L) / ((n : ℝ) - 1)) ((L + R) / 2) (Finset.univ.image p) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : 0 < R - L := sub_pos.2 hLR
  refine ⟨div_pos h2 h1, fun i hi => ⟨p (k.symm ⟨i, hi⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  rw [h, Equiv.apply_symm_apply, div_eq_iff (div_pos h2 h1).ne']
  unfold Two.place half
  field_simp
  ring

/-- **P5-a**: from distinct columns to a frame that stays, within `3` times `epochs` epochs.  The constant does
not depend on the minimum move. -/
theorem p5_frame : P5_frame := by
  refine ⟨3, fun δ hδ w hn h2 r hr s hx T hE => ?_⟩
  suffices hex : ∃ t ≤ T, SomeFrame r t by
    obtain ⟨t, ht, α, c, hF⟩ := hex
    exact ⟨α, c, fun u hu => (p2_frame δ hδ w r hr hn h2 α c t (p2_enter δ hδ w r hr hn h2 α c t hF) u
      (ht.trans hu)).isFrame⟩
  by_contra hcon
  have hf : ∀ t ≤ T, ¬ SomeFrame r t := fun t ht h => hcon ⟨t, ht, h⟩
  -- the width and the height of the start
  have bd : ∀ (l : Fin 2) i j, |w.1.start i l - w.1.start j l| ≤
      (⨆ i, w.1.start i l) - ⨅ i, w.1.start i l := fun l i j => by
    have a : ∀ i, (⨅ i, w.1.start i l) ≤ w.1.start i l := fun i =>
      ciInf_le (Set.finite_range fun i => w.1.start i l).bddBelow i
    have b : ∀ i, w.1.start i l ≤ ⨆ i, w.1.start i l := fun i =>
      le_ciSup (Set.finite_range fun i => w.1.start i l).bddAbove i
    rw [abs_le]
    constructor <;> linarith [a i, a j, b i, b j]
  have hW : ∀ i j, |w.1.start i 0 - w.1.start j 0| ≤ width w.1 := bd 0
  have hH : ∀ i j, |w.1.start i 1 - w.1.start j 1| ≤ height w.1 := bd 1
  have cH : height w.1 ≤ ⌈height w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have cW : width w.1 ≤ ⌈width w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hep : epochs δ w.1 = w.1.n * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) := rfl
  rw [hep] at hE
  generalize ⌈height w.1 / δ⌉₊ = a at *
  generalize ⌈width w.1 / δ⌉₊ = b at *
  have hE' : r.EpochsBetween (a + w.1.n * (3 * b + 2 * a)) s T := by
    refine epochs_fewer hE ?_
    have : a ≤ w.1.n * a := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE'
  have huT := epochs_le e2
  -- the first row
  have hlev : ∃ t, LevelAt r t := by
    obtain ⟨t, ht, h | h⟩ := row_or_frame hr hn h2 hδ hH cH hx e1
    · exact absurd h (hf t (ht.trans huT))
    · exact ⟨t, h⟩
  have hfirst : Nat.find hlev ≤ u := by
    obtain ⟨t, ht, h | h⟩ := row_or_frame hr hn h2 hδ hH cH hx e1
    · exact absurd h (hf t (ht.trans huT))
    · exact (Nat.find_min' hlev h).trans ht
  have hmin : ∀ t < Nat.find hlev, ¬ LevelAt r t := fun t ht => Nat.find_min hlev ht
  have hat := Nat.find_spec hlev
  generalize Nat.find hlev = t0 at *
  have hnear := near_until hr hn h2 hW hH t0 fun t ht => ⟨hf t (by omega), hmin t ht⟩
  obtain ⟨L, R, k, h0⟩ : ∃ L R k, Two.OnRow (r.posAt t0) (aimAt r t0) L R k := by
    cases phase_all hr hn h2 t0 with
    | framed α c h => exact absurd ⟨α, c, h.isFrame⟩ (hf t0 (by omega))
    | early _ _ h => exact absurd hat.2 (h hat.1)
    | row L R k h _ => exact ⟨L, R, k, h⟩
  have hrow := onRow_until hr hn h2 hf h0
  -- its length
  have hlen : R - L ≤ (3 * b + 2 * a : ℕ) * δ := by
    have eL := h0.left (k.symm ⟨0, by omega⟩) (by rw [Equiv.apply_symm_apply])
    have eR := h0.right (k.symm ⟨w.1.n - 1, by omega⟩) (by rw [Equiv.apply_symm_apply])
    have n1 := abs_le.1 (hnear (k.symm ⟨0, by omega⟩)).1
    have n2 := abs_le.1 (hnear (k.symm ⟨w.1.n - 1, by omega⟩)).1
    have n3 := abs_le.1 (hW (k.symm ⟨w.1.n - 1, by omega⟩) (k.symm ⟨0, by omega⟩))
    push_cast
    linarith [n1.1, n2.2, n3.2]
  obtain ⟨ε, hdone⟩ := ranks_done hr hn h2 hδ hf (fun t a b => hrow t (hfirst.trans a) b) hlen
  have hall := hdone w.1.n T e2 le_rfl
  refine hf T le_rfl ⟨_, _, equi_frame hn (equi_of_places hn h0.lt k fun i => hall i ?_)⟩
  have := (k i).isLt
  unfold ahead
  split_ifs <;> omega

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
