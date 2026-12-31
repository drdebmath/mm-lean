module

public import MobilityMatters.Survey.Separation.Async.RevisedThree
public import MobilityMatters.Survey.Separation.Async.FrameTwo
public import MobilityMatters.Survey.Separation.Shared.RuleCases

@[expose] public section

/-!
# Third revision for `separation/async`: order before the frame, and entry into the frame

Hub task 6964.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925; for even `n` the two middle robots lead), never the printed one, and the
statements are ours about it.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| P2-a (ours; p. 187), order of places and targets before the frame | `p2_early : P2_early` | PROVED, no hypothesis |
| P2-c (ours; pp. 187-188), a frame is entered with all targets in their cells | `p2_enter : P2_enter` | PROVED, no hypothesis |
| no frame while robots leave a shared column (ours) | `pre_not_frame` | PROVED, for five or more robots of which two share an abscissa at the start |
| rule C on a frame leads to the centre of the own cell (ours) | `row_places` | PROVED |
| one event keeps the frame invariant (ours) | `framed_succ` | PROVED, for an admitted run, `5 ≤ n`, two colours |
| the phases of a run (ours) | `phase_all` | PROVED, for an admitted run, `5 ≤ n`, two colours |

`P2_frame` (task 6965) is not stated as a result here.  It follows from `framed_succ` by induction on time.

## The argument

With at least five robots and two colours every moment of an admitted run is in one of three phases (`RunPhase`).

1. **Early** (`Two.Pre`): no frame, and no row with distinct abscissae.  Rules A and B apply, as in the second
   revision.  If two robots share an abscissa at the start, the places are never a frame.  For even `n`, in units
   of `α`: if a robot stands at distance `r > 0` from a robot at `x` and some robot is farther, then there is a
   robot at a distance strictly between `r` and `4 r` (`EvenSpots.gap`).  Rule A leaves no such robot: the robots
   of one starting column stay at least four times closer to it than all the others.  If the abscissae are
   distinct at the start, all targets are vertical, so a frame has its targets in the cells.
2. **Row** (`Two.OnRow`), not a frame: rule C, with constant end robots.  If the places become a frame, the
   equidistant places are the centres of the cells, so every pending target of rule C is in the cell of its robot.
3. **Framed**: kept by every event.  The grid rules stay in the cell (`worldDest_cell`), rule C leads to the
   centre of the cell, rule B is vertical.

So `P2_early` does not need `P2_enter` as a separate step: a frame whose invariant fails does not occur.  For at
most four robots, or one colour, only rules A, B and `Four` apply, and `Two.Loose` holds for ever (`loose_all`).

## Test before the proof: evidence only

Random schedules in exact rational arithmetic, `n = 5, 6, 7`, mostly with shared columns that come from a frame,
both rights, moves stopped also at the heights of other robots, up to the first moment with the frame invariant:
no violation in about 60000 runs.  The walks are random, not exhaustive.  With rule A changed to three quarters of
the way instead of a fifth, the same search finds crossing targets.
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

/-! ## The cells of a frame, in units of the spacing -/

section cells

variable {n i : ℕ}

theorem mid_left (hn : 5 ≤ n) (ho : ¬ Odd n) {u : ℝ} (h1 : -1 ≤ u) (h2 : u < -(1 / 6)) :
    FCol n 0 (fold n u) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have e : ((0 : ℕ) : ℝ) - half n = -half n := by push_cast; ring
  have ef : fold n u = u - (n / 2 - 1) := by
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨h1, by linarith⟩), Real.sign_of_neg (by linarith)]
    ring
  refine .inl ⟨(base_even ho).2 (.inr e), ?_⟩
  rw [e, wide_neg_half h0, ef, hh]
  constructor <;> linarith

theorem mid_right (hn : 5 ≤ n) (ho : ¬ Odd n) (hi : i + 1 = n) {u : ℝ} (h1 : 1 / 6 < u) (h2 : u ≤ 1) :
    FCol n i (fold n u) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (i : ℝ) + 1 = n := by exact_mod_cast hi
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have e : (i : ℝ) - half n = half n := by rw [hh]; linarith
  have ef : fold n u = u + (n / 2 - 1) := by
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨by linarith, h2⟩), Real.sign_of_pos (by linarith)]
    ring
  refine .inl ⟨(base_even ho).2 (.inl e), ?_⟩
  rw [e, wide_half h0, ef, hh]
  constructor <;> linarith

/-- Outside `[-1, 1]` a cell is one column. -/
theorem cell_exact (hn : 5 ≤ n) (hi : i < n) {u v : ℝ} (h : FCol n i (fold n u))
    (h' : FCol n i (fold n v)) (hv : 1 < |v|) : u = v := by
  by_cases ho : Odd n
  · rw [fold_odd ho] at h h'
    rcases h' with ⟨hb, hw⟩ | ⟨hb, e'⟩
    · rw [(base_odd ho).1 hb] at hw
      unfold Wide at hw
      rw [ite_eq_left rfl] at hw
      linarith
    · rcases h with ⟨hb', -⟩ | ⟨-, e⟩
      · exact absurd hb' hb
      · exact e.trans e'.symm
  · rcases fcol_even hn ho hi h' with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩
    · exact absurd (abs_le.2 ⟨a1, by linarith⟩) (not_le.2 hv)
    · exact absurd (abs_le.2 ⟨by linarith, a2⟩) (not_le.2 hv)
    all_goals
      rcases fcol_even hn ho hi h with ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;>
        first | omega | linarith

/-- A cell is an interval. -/
theorem cell_between (hn : 5 ≤ n) (hi : i < n) {x y z : ℝ} (hx : FCol n i (fold n x))
    (hy : FCol n i (fold n y)) (h1 : x ≤ z) (h2 : z ≤ y) : FCol n i (fold n z) := by
  by_cases ho : Odd n
  · rw [fold_odd ho] at hx hy ⊢
    rcases hx with ⟨hb, hx⟩ | ⟨hb, hx⟩
    · rcases hy with ⟨-, hy⟩ | ⟨hb', -⟩
      · refine .inl ⟨hb, ?_⟩
        rw [(base_odd ho).1 hb] at hx hy ⊢
        unfold Wide at hx hy ⊢
        rw [ite_eq_left rfl] at hx hy ⊢
        exact abs_le.2 ⟨(abs_le.1 hx).1.trans h1, h2.trans (abs_le.1 hy).2⟩
      · exact absurd hb hb'
    · rcases hy with ⟨hb', -⟩ | ⟨-, hy⟩
      · exact absurd hb' hb
      · exact .inr ⟨hb, by linarith⟩
  · have hx' := fcol_even hn ho hi hx
    have hy' := fcol_even hn ho hi hy
    rcases hx' with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
      rcases hy' with ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;> first | omega | skip
    · subst a; exact mid_left hn ho (by linarith) (by linarith)
    · exact mid_right hn ho a (by linarith) (by linarith)
    · rwa [show z = x by linarith]
    · rwa [show z = x by linarith]

/-- Every cell contains one of the `n` equidistant places. -/
theorem cell_centre (hn : 5 ≤ n) (hi : i < n) {u : ℝ} (h : FCol n i (fold n u)) :
    ∃ j < n, FCol n i (fold n ((j : ℝ) - half n)) := by
  by_cases ho : Odd n
  · refine ⟨i, hi, ?_⟩
    rw [fold_odd ho]
    by_cases hb : Base n ((i : ℝ) - half n)
    · exact .inl ⟨hb, Two.wide_self _⟩
    · exact .inr ⟨hb, rfl⟩
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    have hkr : (n : ℝ) = k + k := by exact_mod_cast hk
    have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    rcases fcol_even hn ho hi h with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      push_cast at hkr
      refine ⟨j, by omega, ?_⟩
      rw [show (j : ℝ) - half n = -(1 / 2) by rw [hh]; linarith]
      subst a; exact mid_left hn ho (by norm_num) (by norm_num)
    · refine ⟨k, by omega, ?_⟩
      rw [show (k : ℝ) - half n = 1 / 2 by rw [hh]; linarith]
      exact mid_right hn ho a (by norm_num) (by norm_num)
    · obtain ⟨j, hj⟩ : ∃ j, j + 1 + i = k := ⟨k - 1 - i, by omega⟩
      have hj' : (j : ℝ) + 1 + i = k := by exact_mod_cast hj
      refine ⟨j, by omega, ?_⟩
      rwa [show (j : ℝ) - half n = u by rw [hh]; linarith]
    · obtain ⟨d, hd⟩ : ∃ d, d + 1 + i = n := ⟨n - 1 - i, by omega⟩
      have hd' : (d : ℝ) + 1 + i = n := by exact_mod_cast hd
      refine ⟨k + d, by omega, ?_⟩
      rwa [show ((k + d : ℕ) : ℝ) - half n = u by rw [hh]; push_cast; linarith]

end cells

/-! ## Frames of `n` robots -/

section frames

variable {n : ℕ} {p g : Fin n → P} {α c : ℝ}

/-- In a frame every robot has a cell of its own. -/
theorem frame_cells (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p)) :
    ∃ e : Fin n ≃ Fin n, ∀ j, FCol n (e j) (fold n ((p j 0 - c) / α)) := by
  have h' : ∀ i : Fin n, ∃ j : Fin n, FCol n i (fold n ((p j 0 - c) / α)) := fun i => by
    obtain ⟨q, hq, hc⟩ := h.2 i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, hc⟩
  choose f hf using h'
  have hi : Function.Injective f := fun a b hab => by
    have h1 := hf a
    rw [hab] at h1
    exact Fin.ext (h1.index hn (hf b))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi)
  refine ⟨e.symm, fun j => ?_⟩
  have := hf (e.symm j)
  rwa [show f (e.symm j) = j from e.apply_symm_apply j] at this

theorem cells_inj (hn : 5 ≤ n) {e : Fin n ≃ Fin n}
    (he : ∀ j, FCol n (e j) (fold n ((p j 0 - c) / α))) : Function.Injective fun i => p i 0 := by
  intro a b hab
  have h1 := he a
  simp only at hab
  rw [hab] at h1
  exact e.injective (Fin.ext (h1.index hn (he b)))

theorem Framed.isFrame (h : Framed α c p g) : IsFrame n α c (Finset.univ.image p) := by
  obtain ⟨hα, e, he⟩ := h
  refine ⟨hα, fun i hi => ⟨p (e.symm ⟨i, hi⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  have := (he (e.symm ⟨i, hi⟩)).1
  rwa [Equiv.apply_symm_apply] at this

theorem Framed.inj (hn : 5 ≤ n) (h : Framed α c p g) : Function.Injective fun i => p i 0 := by
  obtain ⟨-, e, he⟩ := h
  exact cells_inj hn fun j => (he j).1

theorem framed_of_vert (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p))
    (hg : ∀ i, g i 0 = p i 0) : Framed α c p g := by
  obtain ⟨e, he⟩ := frame_cells hn h
  exact ⟨h.1, e, fun i => ⟨he i, by rw [hg i]; exact he i⟩⟩

theorem plane_between (hn : 5 ≤ n) (hα : 0 < α) {i : Fin n} {x y z : ℝ}
    (hx : FCol n i (fold n ((x - c) / α))) (hy : FCol n i (fold n ((y - c) / α)))
    (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) : FCol n i (fold n ((z - c) / α)) := by
  have m : ∀ {a b : ℝ}, a ≤ b → (a - c) / α ≤ (b - c) / α := fun hab =>
    div_le_div_of_nonneg_right (by linarith) hα.le
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cell_between hn i.isLt hx hy (m h1) (m h2)
  · exact cell_between hn i.isLt hy hx (m h1) (m h2)

theorem on_way {a b β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (a ≤ a + β * (b - a) ∧ a + β * (b - a) ≤ b) ∨ (b ≤ a + β * (b - a) ∧ a + β * (b - a) ≤ a) := by
  rcases le_total a b with h | h
  · exact .inl ⟨by nlinarith, by nlinarith⟩
  · exact .inr ⟨by nlinarith, by nlinarith⟩

/-- **On a row that is a frame, the equidistant place of a robot is in its cell.** -/
theorem row_places (hn : 5 ≤ n) (hα : 0 < α) {e : Fin n ≃ Fin n}
    (he : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) {L R : ℝ} {k : Fin n ≃ Fin n}
    (h : Two.OnRow p g L R k) (i : Fin n) :
    FCol n (e i) (fold n ((Two.place n L R (k i) - c) / α)) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  choose j hjn hj using fun i => cell_centre hn (e i).isLt (he i)
  have mono : ∀ a b, k a < k b → j a < j b := by
    intro a b hab
    have hp := (h.ord a b hab).1
    have hne : (e a : ℕ) ≠ e b := fun h' => by
      rw [e.injective (Fin.ext h')] at hab; exact lt_irrefl _ hab
    have := cell_lt hn (e a).isLt (e b).isLt hne (he a) (hj a) (he b) (hj b)
      (div_lt_div_of_pos_right (by linarith) hα)
    have : (j a : ℝ) < j b := by linarith
    exact_mod_cast this
  let f : Fin n → Fin n := fun m => ⟨j (k.symm m), hjn _⟩
  have hm : StrictMono f := fun a b hab => by
    rw [Fin.lt_def]
    exact mono _ _ (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hid : f = id := by
    refine (hm.range_inj_of_wellFoundedLT strictMono_id).1 ?_
    rw [Set.range_id, Set.range_eq_univ]
    exact Finite.surjective_of_injective hm.injective
  have hjk : ∀ a, j a = k a := fun a => by
    have := congrArg Fin.val (congrFun hid (k a))
    simpa [f] using this
  -- the end robots stand exactly on the end columns
  have ends : ∀ a, 1 < |((k a : ℕ) : ℝ) - half n| → p a 0 = c + α * (((k a : ℕ) : ℝ) - half n) := by
    intro a ha
    have h1 := hj a
    rw [hjk a] at h1
    have := cell_exact hn (e a).isLt (he a) h1 ha
    rw [div_eq_iff hα.ne'] at this
    linarith
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
  have c1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have eL := ends _ (by rw [h0, hh, lt_abs]; right; push_cast; linarith)
  have eR := ends _ (by rw [h1, c1, hh, lt_abs]; left; linarith)
  rw [h.left _ h0, h0] at eL
  rw [h.right _ h1, h1, c1] at eR
  have hpl : (Two.place n L R (k i) - c) / α = ((k i : ℕ) : ℝ) - half n := by
    rw [div_eq_iff hα.ne', eL, eR, hh]
    unfold Two.place
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [hpl, ← hjk i]
  exact hj i

/-- **When a row becomes a frame, every target is in the cell of its robot.** -/
theorem row_frame (hn : 5 ≤ n) {L R : ℝ} {k : Fin n ≃ Fin n} (h : Two.OnRow p g L R k)
    (hF : IsFrame n α c (Finset.univ.image p)) : Framed α c p g := by
  obtain ⟨e, he⟩ := frame_cells hn hF
  refine ⟨hF.1, e, fun i => ⟨he i, ?_⟩⟩
  have hw := h.way i
  exact plane_between hn hF.1 (he i) (row_places hn hF.1 he h i)
    (hw.imp id fun h => ⟨h.1, h.2⟩)

theorem frame_same (hn : 5 ≤ n) {α' c' : ℝ} (h : IsFrame n α c (Finset.univ.image p))
    (h' : IsFrame n α' c' (Finset.univ.image p)) : α' = α ∧ c' = c := by
  obtain ⟨e, he⟩ := frame_cells hn h
  have hx := cells_inj hn he
  have hcard : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ fun a b e => hx (congrArg (fun q : P => q 0) e),
      Finset.card_univ, Fintype.card_fin]
  exact frame_unique (S := Finset.univ.image p) (by rw [hcard]; exact hn) (by rw [hcard]; exact h')
    (by rw [hcard]; exact h)

end frames

/-! ## A frame of an even number of robots has no isolated cluster -/

section even

/-- The abscissae of a frame for even `n`, in units of the spacing. -/
structure EvenSpots (n : ℕ) (U : ℝ → Prop) : Prop where
  out : ∀ m : ℕ, 1 ≤ m → 2 * m + 2 ≤ n → U (m + 1 / 2) ∧ U (-(m + 1 / 2))
  right : ∃ a, U a ∧ 1 / 6 < a ∧ a ≤ 1
  left : ∃ a, U a ∧ -1 ≤ a ∧ a < -(1 / 6)
  all : ∀ u, U u → (-1 ≤ u ∧ u < -(1 / 6)) ∨ (1 / 6 < u ∧ u ≤ 1) ∨
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 2 ≤ n ∧ (u = m + 1 / 2 ∨ u = -(m + 1 / 2))
  oneR : ∀ u v, U u → U v → 1 / 6 < u → u ≤ 1 → 1 / 6 < v → v ≤ 1 → u = v
  oneL : ∀ u v, U u → U v → -1 ≤ u → u < -(1 / 6) → -1 ≤ v → v < -(1 / 6) → u = v

namespace EvenSpots

variable {n : ℕ} {U : ℝ → Prop}

theorem neg (h : EvenSpots n U) : EvenSpots n fun u => U (-u) where
  out m h1 h2 := ⟨(h.out m h1 h2).2, by simpa only [neg_neg] using (h.out m h1 h2).1⟩
  right := by
    obtain ⟨a, ha, h1, h2⟩ := h.left
    exact ⟨-a, by simpa only [neg_neg] using ha, by linarith, by linarith⟩
  left := by
    obtain ⟨a, ha, h1, h2⟩ := h.right
    exact ⟨-a, by simpa only [neg_neg] using ha, by linarith, by linarith⟩
  all u hu := by
    rcases h.all _ hu with ⟨a, b⟩ | ⟨a, b⟩ | ⟨m, h1, h2, e | e⟩
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr (.inr ⟨m, h1, h2, .inr (by linarith)⟩)
    · exact .inr (.inr ⟨m, h1, h2, .inl (by linarith)⟩)
  oneR u v hu hv a b a' b' := by
    have := h.oneL _ _ hu hv (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  oneL u v hu hv a b a' b' := by
    have := h.oneR _ _ hu hv (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- To the right of `y`, between two robots, there is a robot at distance at most `2`. -/
theorem next (h : EvenSpots n U) {x y b : ℝ} (hx : U x) (hxy : x ≤ y) (hb : U b) (hyb : y < b) :
    ∃ v, U v ∧ y < v ∧ v ≤ y + 2 := by
  rcases le_or_gt 1 y with h1 | h1
  · -- the next column on the right half
    rcases h.all b hb with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨M, M1, M2, e | e⟩
    · linarith
    · linarith
    · have f1 := Nat.floor_le (show (0 : ℝ) ≤ y + 1 / 2 by linarith)
      have f2 := Nat.lt_floor_add_one (y + 1 / 2)
      have f3 : 1 ≤ ⌊y + 1 / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
      generalize ⌊y + 1 / 2⌋₊ = m at f1 f2 f3
      have hm : m ≤ M := by
        have : (m : ℝ) < M + 1 := by linarith
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      exact ⟨_, (h.out m f3 (by omega)).1, by linarith, by linarith⟩
    · have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
  rcases le_or_gt (-1) y with h2 | h2
  · -- the middle
    obtain ⟨a, ha, a1, a2⟩ := h.right
    by_cases hay : y < a
    · exact ⟨a, ha, hay, by linarith⟩
    · rcases h.all b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨M, M1, M2, -⟩
      · linarith
      · have := h.oneR a b ha hb a1 a2 b1 b2
        linarith
      · have := (h.out 1 le_rfl (by omega)).1
        exact ⟨_, this, by push_cast; linarith, by push_cast; linarith⟩
  · -- the left half
    have hM : ∃ M : ℕ, 1 ≤ M ∧ 2 * M + 2 ≤ n ∧ x = -(M + 1 / 2) := by
      rcases h.all x hx with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨M, M1, M2, e | e⟩
      · linarith
      · linarith
      · have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        linarith
      · exact ⟨M, M1, M2, e⟩
    obtain ⟨M, M1, M2, e⟩ := hM
    rcases le_or_gt (-(3 / 2)) y with h3 | h3
    · obtain ⟨a, ha, a1, a2⟩ := h.left
      exact ⟨a, ha, by linarith, by linarith⟩
    · have f1 := Nat.le_ceil (-y - 1 / 2)
      have f2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ -y - 1 / 2 by linarith)
      have f3 : ⌈-y - 1 / 2⌉₊ ≤ M := Nat.ceil_le.2 (by linarith)
      generalize ⌈-y - 1 / 2⌉₊ = m at f1 f2 f3
      have hm : 2 ≤ m := by
        have : (1 : ℝ) < m := by linarith
        exact_mod_cast this
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      push_cast at f1 f2
      exact ⟨_, (h.out q (by omega) (by omega)).2, by linarith, by linarith⟩

/-- `gap` for a robot on the right half and a close second robot. -/
theorem gap_close (h : EvenSpots n U) (hn : 6 ≤ n) {x y : ℝ} (hx : U x) (hy : U y) (hne : y ≠ x)
    (h0 : 0 < x) (hr : |y - x| ≤ 2 / 3) : ∃ v, U v ∧ |y - x| < |v - x| ∧ |v - x| < 4 * |y - x| := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have s1 : U (3 / 2) := by
    have := (h.out 1 le_rfl (by omega)).1
    norm_num at this; exact this
  have s2 : U (5 / 2) := by
    have := (h.out 2 (by omega) (by omega)).1
    norm_num at this; exact this
  have right : ∀ v, x < v → |v - x| = v - x := fun v hv => abs_of_pos (by linarith)
  rcases h.all x hx with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨m, m1, m2, e | e⟩
  · linarith
  · rcases h.all y hy with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨q, q1, q2, e | e⟩
    · refine ⟨_, s1, ?_⟩
      rw [right (3 / 2) (by linarith), abs_of_neg (by linarith : y - x < 0)]
      constructor <;> linarith
    · exact absurd (h.oneR _ _ hy hx b b' a a') hne
    · have : q = 1 := by
        have : (q : ℝ) < 2 := by linarith
        have : q < 2 := by exact_mod_cast this
        omega
      subst this
      push_cast at e
      refine ⟨_, s2, ?_⟩
      rw [right (5 / 2) (by linarith), abs_of_pos (by linarith : 0 < y - x)]
      constructor <;> linarith
    · have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
  · have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
    rcases h.all y hy with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨q, q1, q2, e' | e'⟩
    · linarith
    · have : m = 1 := by
        have : (m : ℝ) < 2 := by linarith
        have : m < 2 := by exact_mod_cast this
        omega
      subst this
      push_cast at e
      refine ⟨_, s2, ?_⟩
      rw [right (5 / 2) (by linarith), abs_of_neg (by linarith : y - x < 0)]
      constructor <;> linarith
    · exfalso
      have c1 : (q : ℝ) < m + 1 := by linarith
      have c2 : (m : ℝ) < q + 1 := by linarith
      have c1' : q < m + 1 := by exact_mod_cast c1
      have c2' : m < q + 1 := by exact_mod_cast c2
      obtain rfl : q = m := by omega
      exact hne (e'.trans e.symm)
    · have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
  · have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith

/-- **No isolated cluster**: seen from a robot at `x`, if one robot is at distance `r > 0` and one is farther,
then one is at a distance strictly between `r` and `4 r`. -/
theorem gap (h : EvenSpots n U) (hn : 6 ≤ n) {x y b : ℝ} (hx : U x) (hy : U y) (hne : y ≠ x) (hb : U b)
    (hfar : |y - x| < |b - x|) : ∃ v, U v ∧ |y - x| < |v - x| ∧ |v - x| < 4 * |y - x| := by
  rcases le_or_gt |y - x| (2 / 3) with hr | hr
  · rcases lt_trichotomy x 0 with h0 | h0 | h0
    · obtain ⟨v, hv, h1, h2⟩ := h.neg.gap_close hn (x := -x) (y := -y) (by simpa only [neg_neg] using hx)
        (by simpa only [neg_neg] using hy) (fun e => hne (neg_injective e)) (by linarith)
        (by rwa [show -y - -x = -(y - x) by ring, abs_neg])
      rw [show -y - -x = -(y - x) by ring, abs_neg, show v - -x = -(-v - x) by ring, abs_neg] at h1 h2
      exact ⟨-v, hv, h1, h2⟩
    · exfalso
      rcases h.all x hx with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨m, m1, m2, e | e⟩
      · linarith
      · linarith
      · have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        linarith
      · have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        linarith
    · exact h.gap_close hn hx hy hne h0 hr
  · have r0 := abs_nonneg (y - x)
    generalize |y - x| = r at hr hfar r0
    rcases lt_abs.1 hfar with hl | hl
    · obtain ⟨v, hv, h1, h2⟩ := h.next (y := x + r) hx (by linarith) hb (by linarith)
      refine ⟨v, hv, ?_⟩
      rw [abs_of_pos (by linarith : 0 < v - x)]
      constructor <;> linarith
    · obtain ⟨v, hv, h1, h2⟩ := h.neg.next (x := -x) (y := -x + r) (b := -b)
        (by simpa only [neg_neg] using hx) (by linarith) (by simpa only [neg_neg] using hb) (by linarith)
      refine ⟨-v, hv, ?_⟩
      rw [abs_of_neg (by linarith : -v - x < 0)]
      constructor <;> linarith

end EvenSpots

variable {n : ℕ} {p : Fin n → P} {α c : ℝ}

theorem spots_of_frame (hn : 5 ≤ n) (ho : ¬ Odd n) (hF : IsFrame n α c (Finset.univ.image p)) :
    EvenSpots n fun u => ∃ j, (p j 0 - c) / α = u := by
  obtain ⟨e, he⟩ := frame_cells hn hF
  have cs := fun j => fcol_even hn ho (e j).isLt (he j)
  have get : ∀ i < n, ∃ j, (e j : ℕ) = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩
  have same : ∀ a b, (e a : ℕ) = e b → a = b := fun a b h => e.injective (Fin.ext h)
  refine ⟨fun m m1 m2 => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ : ∃ q, q + 1 + m = n := ⟨n - 1 - m, by omega⟩
    have hq' : (q : ℝ) + 1 + m = n := by exact_mod_cast hq
    obtain ⟨j, hj⟩ := get q (by omega)
    have := cs j
    rw [hj] at this
    rcases this with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, a⟩
    · omega
    · omega
    · omega
    · exact ⟨j, by rw [a]; linarith⟩
  · obtain ⟨j, hj⟩ := get m (by omega)
    have := cs j
    rw [hj] at this
    rcases this with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a⟩ | ⟨a, -⟩
    · omega
    · omega
    · exact ⟨j, by rw [a]; ring⟩
    · omega
  · obtain ⟨j, hj⟩ := get (n - 1) (by omega)
    have := cs j
    rw [hj] at this
    rcases this with ⟨a, -⟩ | ⟨-, a⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩
    · omega
    · exact ⟨_, ⟨j, rfl⟩, a⟩
    · omega
    · omega
  · obtain ⟨j, hj⟩ := get 0 (by omega)
    have := cs j
    rw [hj] at this
    rcases this with ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · exact ⟨_, ⟨j, rfl⟩, a⟩
    · omega
    · omega
    · omega
  · rintro _ ⟨j, rfl⟩
    rcases cs j with ⟨-, a⟩ | ⟨-, a⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact .inl a
    · exact .inr (.inl a)
    · have hpar := Nat.not_odd_iff_even.1 ho
      obtain ⟨k, hk⟩ := hpar
      exact .inr (.inr ⟨e j, a, by omega, .inr (by rw [d]; ring)⟩)
    · obtain ⟨q, hq⟩ : ∃ q, q + 1 + (e j : ℕ) = n := ⟨n - 1 - e j, by omega⟩
      have hq' : (q : ℝ) + 1 + ((e j : ℕ) : ℝ) = n := by exact_mod_cast hq
      exact .inr (.inr ⟨q, by omega, by omega, .inl (by rw [d]; linarith)⟩)
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h1 h2 h3 h4
    have last : ∀ j, 1 / 6 < (p j 0 - c) / α → (p j 0 - c) / α ≤ 1 → (e j : ℕ) + 1 = n := by
      intro j k1 k2
      have hi0 : (0 : ℝ) ≤ ((e j : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases cs j with ⟨-, -, d⟩ | ⟨a, -⟩ | ⟨-, -, d⟩ | ⟨-, b, d⟩
      · linarith
      · exact a
      · linarith
      · have : ((e j : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (show (e j : ℕ) + 2 ≤ n by omega)
        linarith
    rw [same a b (by have := last a h1 h2; have := last b h3 h4; omega)]
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h1 h2 h3 h4
    have first : ∀ j, -1 ≤ (p j 0 - c) / α → (p j 0 - c) / α < -(1 / 6) → (e j : ℕ) = 0 := by
      intro j k1 k2
      rcases cs j with ⟨a, -⟩ | ⟨-, d, -⟩ | ⟨a, -, d⟩ | ⟨-, b, d⟩
      · exact a
      · linarith
      · have : (1 : ℝ) ≤ ((e j : ℕ) : ℝ) := by exact_mod_cast a
        linarith
      · have : ((e j : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (show (e j : ℕ) + 2 ≤ n by omega)
        linarith
    rw [same a b (by rw [first a h1 h2, first b h3 h4])]

/-- In a frame of an even number of robots no set of robots is at least four times closer to the robot `k`
than all the others. -/
theorem no_cluster (hn : 5 ≤ n) (ho : ¬ Odd n) (hF : IsFrame n α c (Finset.univ.image p))
    {A : Fin n → Prop} {k i b : Fin n} (hi : A i) (hik : i ≠ k) (hb : ¬ A b)
    (h : ∀ u v, A u → ¬ A v → 4 * |p u 0 - p k 0| ≤ |p v 0 - p k 0|) : False := by
  have hα := hF.1
  have hn6 : 6 ≤ n := by
    rcases Nat.lt_or_ge 5 n with h | h
    · exact h
    · exact absurd (show Odd n from ⟨2, by omega⟩) ho
  obtain ⟨e, he⟩ := frame_cells hn hF
  have hx := cells_inj hn he
  obtain ⟨y, hy, hmax⟩ := (Finset.univ.filter A).exists_max_image (fun j => |p j 0 - p k 0|)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hAy : A y := (Finset.mem_filter.1 hy).2
  have hpos : 0 < |p y 0 - p k 0| := by
    refine lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 fun e => hik (hx e))) (hmax i ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have sc : ∀ a b, |(p a 0 - c) / α - (p b 0 - c) / α| = |p a 0 - p b 0| / α := fun a b => by
    rw [← sub_div, abs_div, abs_of_pos hα]; congr 2; ring
  obtain ⟨_, ⟨j, rfl⟩, h1, h2⟩ := (spots_of_frame hn ho hF).gap hn6 (x := (p k 0 - c) / α)
    (y := (p y 0 - c) / α) (b := (p b 0 - c) / α) ⟨k, rfl⟩ ⟨y, rfl⟩
    (fun e => by
      have := sc y k
      rw [e, sub_self, abs_zero] at this
      exact absurd this (div_pos hpos hα).ne)
    ⟨b, rfl⟩ (by
      rw [sc, sc]
      exact div_lt_div_of_pos_right (by have := h y b hAy hb; linarith) hα)
  rw [sc, sc] at h1 h2
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hα] at h2
  rw [div_lt_div_iff_of_pos_right hα] at h1
  by_cases hj : A j
  · exact absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)) (not_le.2 h1)
  · exact absurd (h y j hAy hj) (not_le.2 h2)

end even

/-! ## Before the first row -/

section pre

variable {n : ℕ} {S p g : Fin n → P}

/-- **No frame while robots leave a shared column.**  If two robots share an abscissa at the start, the places
before the first row are never a frame of the third revision. -/
theorem pre_not_frame (h : Two.Pre S p g) (hn : 5 ≤ n) (hS : Function.Injective S) (hs : SharedIn S)
    (α c : ℝ) : ¬ IsFrame n α c (Finset.univ.image p) := by
  intro hF
  by_cases ho : Odd n
  · refine h.not_frame hn hS hs α c ⟨hF.1, fun i hi => ?_⟩
    obtain ⟨q, hq, hc⟩ := hF.2 i hi
    rw [fold_odd ho] at hc
    exact ⟨q, hq, hc⟩
  obtain ⟨i0, j0, hij, hX⟩ := hs
  obtain ⟨k, hk, hpk, htop⟩ := h.exists_top i0
  obtain ⟨i, hik, hi⟩ : ∃ i, i ≠ k ∧ S i 0 = S i0 0 := by
    by_cases e : i0 = k
    · exact ⟨j0, fun e' => hij (e.trans e'.symm), hX.symm⟩
    · exact ⟨i0, e, rfl⟩
  generalize S i0 0 = X at hk hpk hi htop
  by_cases hall : ∀ j, S j 0 = X
  · -- one starting column: the lowest robot is five times as far as the others
    obtain ⟨a, -, ha⟩ := Finset.univ.exists_min_image (fun j => S j 1) ⟨i, Finset.mem_univ i⟩
    have ha' : ∀ b, b ≠ a → S a 1 < S b 1 := fun b hb =>
      lt_of_le_of_ne (ha b (Finset.mem_univ b)) fun e =>
        hb (hS (Columns.plane_ext ((hall b).trans (hall a).symm) e.symm))
    have h5 : ∀ b, b ≠ a → 5 * |p b 0 - X| ≤ |p a 0 - X| := by
      intro b hb
      have hl := h.le b
      rw [hall b] at hl
      by_cases hg : g b 0 = X
      · rw [hg, sub_self, abs_zero] at hl
        linarith [abs_nonneg (p a 0 - X)]
      · have := h.fifth a b ((hall a).trans (hall b).symm) (ha' b hb) (by rw [hall b]; exact hg)
        rw [hall b] at this
        linarith
    obtain ⟨d, hda, hdk⟩ : ∃ d, d ≠ a ∧ d ≠ k := by
      have : ({a, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact ⟨d, hd.1, hd.2⟩
    refine no_cluster hn ho hF (A := fun j => j ≠ a) hda hdk (b := a) (fun h => h rfl) fun u v hu hv => ?_
    obtain rfl : v = a := not_not.1 hv
    rw [hpk]
    linarith [h5 u hu, abs_nonneg (p u 0 - X)]
  · -- at least two starting columns
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have fifth : ∀ u v, S v 0 ≠ S u 0 → 5 * |p u 0 - S u 0| ≤ |S v 0 - S u 0| := fun u v huv => by
      have h1 := h.inv.inter u v huv
      rw [Two.Pre.fl0] at h1
      linarith [h.le u]
    refine no_cluster hn ho hF (A := fun j => S j 0 = X) hi hik hj fun u v hu hv => ?_
    have h1 := fifth u v (by rw [hu]; exact hv)
    have h2 := fifth v u (by rw [hu]; exact Ne.symm hv)
    rw [hu] at h1 h2
    rw [abs_sub_comm X] at h2
    have h3 := abs_sub_le (S v 0) (p v 0) X
    rw [abs_sub_comm (S v 0) (p v 0)] at h3
    rw [hpk]
    linarith

/-- **A frame before the first row has every target in its cell.** -/
theorem pre_framed (h : Two.Pre S p g) (hn : 5 ≤ n) (hS : Function.Injective S) {α c : ℝ}
    (hF : IsFrame n α c (Finset.univ.image p)) : Framed α c p g := by
  by_cases hs : SharedIn S
  · exact absurd hF (pre_not_frame h hn hS hs α c)
  refine framed_of_vert hn hF fun i => ?_
  have hg : Two.flatten S g i 0 = S i 0 := by
    by_contra hne
    obtain ⟨j, hj, hlt⟩ := h.inv.top i hne
    exact hs ⟨j, i, fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hj⟩
  have hp := h.inv.target_home hg
  rw [Two.Pre.fl0] at hg hp
  rw [hg, hp]

end pre

/-! ## One event of a run -/

section events

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the rules. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  obtain ⟨β, h0, h1, hb⟩ := Two.Pre.seg hmv.1
  exact ⟨_, _, β, hσ, h0, h1, hb, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks and gets a target between its place and the destination of the rules. -/
theorem run_event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t)) :
    (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
        r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
        Two.ViewOf (r.posAt t) w.1.col i O ∧ Scene (r.posAt t i) (w.1.col i) O ∧ (σ = 1 ∨ σ = -1) ∧
        0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
        Step σ (r.posAt t i) O D := by
  have hc := coloured_at hr t
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  rcases hcase with h | h | ⟨i, hph, hpos, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  have hidle : aimAt r t i = r.posAt t i := by
    show Two.aimBy program (r.state t) i = _
    unfold Two.aimBy; rw [hph]; rfl
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  rw [e] at hg
  obtain ⟨σ, D, β, hσ, h0, h1, hz, hD⟩ := stop_dest (hr.2.2.left t) hp i
  exact .inr (.inr ⟨i, _, σ, D, β, _, hidle, hpos, hg, Two.viewOf hp w.2.2.2 i,
    scene_of_world w.2 hp i, hσ, h0, h1, hz, hD⟩)

theorem run_start (hr : EAdmitted (axesAt δ) w.1 r) :
    r.posAt 0 = w.1.start ∧ aimAt r 0 = w.1.start := by
  have hp : r.posAt 0 = w.1.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hr.1]; rfl
  exact ⟨hp, by rw [← hp]; rfl⟩

/-- The rules that apply to five or more robots of two colours with distinct abscissae. -/
theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) :=
  MobilityMatters.Survey.Separation.Shared.rule_cases_of hn hv h2 hx h (fun {_ _ _ _} => Iff.rfl)

/-- Equidistant abscissae are a frame. -/
theorem equi_frame {n : ℕ} (hn : 5 ≤ n) {α c : ℝ} {p : Fin n → P}
    (he : Equi n α c (Finset.univ.image p)) :
    IsFrame n α c (Finset.univ.image p) := by
  refine ⟨he.1, fun i hi => ?_⟩
  -- some equidistant place is in the cell `i`
  obtain ⟨u, hu⟩ : ∃ u, FCol n i (fold n u) := by
    refine ⟨unfold n ((i : ℝ) - half n), ?_⟩
    have hc : FCol n i ((i : ℝ) - half n) := by
      by_cases hb : Base n ((i : ℝ) - half n)
      · exact .inl ⟨hb, Two.wide_self _⟩
      · exact .inr ⟨hb, rfl⟩
    rw [fold_unfold hn hi hc]; exact hc
  obtain ⟨j, hj, hc⟩ := cell_centre hn hi hu
  obtain ⟨q, hq, e⟩ := he.2 j hj
  exact ⟨q, hq, by rw [e]; exact hc⟩

variable (hr : EAdmitted (axesAt δ) w.1 r)

include hr

/-- **At most four robots, or one colour**: rules A, B and `Four` only; the invariant of rule A holds for
ever. -/
theorem loose_all (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b) :
    ∀ t, Two.Loose w.1.start (r.posAt t) (aimAt r t) := by
  intro t
  induction t with
  | zero =>
    obtain ⟨h1, h2⟩ := run_start hr
    rw [h1, h2]
    exact (Two.Pre.start _).loose
  | succ t h =>
    rcases run_event hr (h.injective w.2.2.1) with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move w.2.2.1 hq
    rw [hp, hg]
    have stay : z = r.posAt t i → Two.Loose w.1.start (r.posAt t) (Function.update (aimAt r t) i z) := by
      intro e
      rw [e, ← hi, Function.update_eq_self]; exact h
    rcases hD with ⟨-, e⟩ | ⟨-, ⟨hsh, hD⟩ | ⟨hsh, hD⟩⟩
    · exact stay (Columns.plane_ext (by rw [hz 0, e]; ring) (by rw [hz 1, e]; ring))
    · rcases Two.spread_far hv h0 h1 hD hz with e | ⟨a, b, c⟩
      · exact stay e
      · exact h.look_spread w.2.2.1 (hv.shared.1 hsh) a b c
    · rw [hv.shared] at hsh
      have hd : D 0 = r.posAt t i 0 := by
        rcases hD with ⟨-, hD⟩ | ⟨hK, ⟨-, hD⟩ | ⟨h3, -⟩⟩
        · exact hD.1
        · exact hD.1
        · exfalso
          have := hsc.three_le hK
          have := hv.card
          rcases hs with hs | hs
          · omega
          · exact hK (hv.pal_iff.2 hs)
      exact h.look_vert hsh hi (by rw [hz 0, hd]; ring)

variable (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hn h2

/-- **One event keeps the frame invariant**, with the same `α` and `c`. -/
theorem framed_succ {t : ℕ} {α c : ℝ} (h : Framed α c (r.posAt t) (aimAt r t)) :
    Framed α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  have hF := h.isFrame
  have hx := h.inj hn
  obtain ⟨hα, e, he⟩ := h
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
  · rw [hp, hg]; exact ⟨hα, e, he⟩
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨?_, (he j).2⟩⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨(he j).1, ?_⟩⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact (he j).2
    subst hj
    rw [Function.update_self, hz 0]
    refine plane_between hn hα (he j).1 ?_ (on_way h0 h1)
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨-, hR⟩⟩
    · -- rule C: the centre of the cell, or no move
      obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hu.1
      obtain ⟨-, a, ha, b, hb, hab, s, hs, hD0⟩ := hL
      rw [hv.pos_eq] at ha hb hab hs
      obtain rfl := hk.spot hn hab ha hb hs
      rcases hD0 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e']
      · exact (he j).1
      · exact row_places hn hα (fun i => (he i).1) hk j
    · -- the grid rules
      have hw : worldDest σ (r.posAt t j) O = D := step_unique hσ hsc (worldDest_spec hσ hsc) hD
      have := worldDest_cell hσ hsc (by rw [hv.card]; exact hn) (α := α) (c := c)
        (by rw [hv.card, hv.pos_eq]; exact hF) (by rw [hw]; exact hG) (i := e j)
        (by rw [hv.card]; exact (e j).isLt) (by rw [hv.card]; exact (he j).1)
      rwa [hv.card, hw] at this
    · -- rule B
      rw [hR.1]; exact (he j).1

end events

/-! ## The phases of a run -/

section phases

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The phase of a run at time `t`**, for at least five robots of two colours. -/
inductive RunPhase (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop
  | framed (α c : ℝ) (h : Framed α c (r.posAt t) (aimAt r t))
  | early (h : Two.Pre w.1.start (r.posAt t) (aimAt r t))
      (hf : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt t)))
      (hrow : (Function.Injective fun i => r.posAt t i 0) → ¬ ∀ i j, r.posAt t i 1 = r.posAt t j 1)
  | row (L R : ℝ) (k : Fin w.1.n ≃ Fin w.1.n) (h : Two.OnRow (r.posAt t) (aimAt r t) L R k)
      (hf : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt t)))

theorem phase_of_row (hn : 5 ≤ w.1.n) {t : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (h : Two.OnRow (r.posAt t) (aimAt r t) L R k) : RunPhase r t := by
  by_cases hF : ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))
  · obtain ⟨α, c, hF⟩ := hF
    exact .framed α c (row_frame hn h hF)
  · exact .row L R k h fun α c h => hF ⟨α, c, h⟩

theorem phase_of_pre (hn : 5 ≤ w.1.n) {t : ℕ} (h : Two.Pre w.1.start (r.posAt t) (aimAt r t)) :
    RunPhase r t := by
  by_cases hF : ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))
  · obtain ⟨α, c, hF⟩ := hF
    exact .framed α c (pre_framed h hn w.2.2.1 hF)
  by_cases hx : (Function.Injective fun i => r.posAt t i 0) ∧ ∀ i j, r.posAt t i 1 = r.posAt t j 1
  · obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx.1 hx.2
    refine phase_of_row hn (L := L) (R := R) (k := k) ?_
    rw [show aimAt r t = r.posAt t from funext (h.row_idle hx.2)]
    exact hk
  · exact .early h (fun α c h => hF ⟨α, c, h⟩) fun a b => hx ⟨a, b⟩

variable (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hr hn h2

/-- **One event keeps the run in a phase.** -/
theorem phase_succ {t : ℕ} (h : RunPhase r t) : RunPhase r (t + 1) := by
  cases h with
  | framed α c h => exact .framed α c (framed_succ hr hn h2 h)
  | early h hf hrow =>
    rcases run_event hr (h.injective w.2.2.1) with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · exact phase_of_pre hn (by rw [hp, hg]; exact h)
    · exact phase_of_pre hn (by rw [hp, hg]; exact h.move w.2.2.1 hq)
    refine phase_of_pre hn ?_
    rw [hp, hg]
    have stay : z = r.posAt t i → Two.Pre w.1.start (r.posAt t) (Function.update (aimAt r t) i z) := by
      intro e
      rw [e, ← hi, Function.update_eq_self]; exact h
    by_cases hs : SharedIn (r.posAt t)
    · rcases hD with ⟨-, e⟩ | ⟨-, ⟨-, hD⟩ | ⟨hsh, -⟩⟩
      · exact stay (Columns.plane_ext (by rw [hz 0, e]; ring) (by rw [hz 1, e]; ring))
      · rcases Two.spread_far hv h0 h1 hD hz with e | ⟨a, b, c⟩
        · exact stay e
        · exact h.look_spread w.2.2.1 hs a b c
      · exact absurd (hv.shared.2 hs) hsh
    · have hx : Function.Injective fun i => r.posAt t i 0 := by
        intro a b hab
        by_contra hne
        exact hs ⟨a, b, hne, hab⟩
      rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α, c, hF⟩, -⟩ | ⟨-, d0, ⟨q, hq, d1⟩, hle⟩⟩
      · exact absurd hu.1 (hrow hx)
      · exact absurd hF.1 (hf α c)
      · rw [hv.pos_eq] at hq hle
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        have h3 := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        refine h.look_rise hs hi (by rw [hz 0, d0]; ring) (by rw [hz 1]; nlinarith) ⟨j, ?_⟩
        rw [← d1, hz 1]; nlinarith
  | row L R k h hf =>
    rcases run_event hr (fun a b e => h.inj (congrArg (fun q : P => q 0) e)) with
      ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · exact phase_of_row hn (by rw [hp, hg]; exact h)
    · exact phase_of_row hn (by rw [hp, hg]; exact h.move hq)
    · rcases rule_cases hn hv h2 h.inj hD with ⟨-, hD⟩ | ⟨hu, -⟩
      · exact phase_of_row hn (by rw [hp, hg]; exact h.look hn hv h0 h1 hD hz)
      · exact absurd ⟨h.row, fun ⟨α, c, he⟩ => hf α c (equi_frame hn he)⟩ hu

/-- **Every moment of an admitted run** with at least five robots and two colours is in a phase. -/
theorem phase_all (t : ℕ) : RunPhase r t := by
  induction t with
  | zero =>
    obtain ⟨h1, h3⟩ := run_start hr
    exact phase_of_pre hn (by rw [h1, h3]; exact Two.Pre.start _)
  | succ t ih => exact phase_succ hr hn h2 ih

end phases

/-! ## The two statements -/

theorem lanes_of_apart {n : ℕ} {p g : Fin n → P} (h : Two.Apart p g) : Lanes p g := by
  intro i j hij
  obtain ⟨a, b, c⟩ := h i j hij
  exact max_lt (lt_min hij b) (lt_min a c)

/-- **P2-a**: with distinct abscissae, places and targets are in one order as long as the frame invariant has
not been reached; always for one colour and for at most four robots. -/
theorem p2_early : P2_early := by
  intro δ _ w r hr t _ hno
  by_cases hbig : 5 ≤ w.1.n ∧ ∃ i j, w.1.col i ≠ w.1.col j
  · cases phase_all hr hbig.1 hbig.2 t with
    | framed α c h => exact absurd h (hno hbig.1 hbig.2 t le_rfl α c)
    | early h _ _ => exact lanes_of_apart (h.loose.apart w.2.2.1)
    | row L R k h _ => exact lanes_of_apart h.apart
  · refine lanes_of_apart ((loose_all hr ?_ t).apart w.2.2.1)
    by_cases hn : 5 ≤ w.1.n
    · right
      intro a b
      by_contra hab
      exact hbig ⟨hn, a, b, hab⟩
    · left; omega

/-- **P2-c**: whenever the places are a frame, all targets are in the cells of their robots. -/
theorem p2_enter : P2_enter := by
  intro δ _ w r hr hn h2 α c t hF
  cases phase_all hr hn h2 t with
  | framed α' c' h =>
    obtain ⟨rfl, rfl⟩ := frame_same hn hF h.isFrame
    exact h
  | early _ hf _ => exact absurd hF (hf α c)
  | row _ _ _ _ hf => exact absurd hF (hf α c)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
