module

public import MobilityMatters.Survey.Separation.Async.RevisedThree

@[expose] public section

/-!
# The frame of the third revision for `separation/async` stays: `P2_frame` is true

Hub task 6965.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925; for even `n` the two middle robots lead), never the printed one, and
`P2_frame` is a statement of ours about it, not of the paper.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| p. 187, the cells of the columns are intervals in the plane | `fcol_between` | PROVED |
| p. 187, rule C: the equidistant place of a robot is the middle of its cell | `line_cell` | PROVED |
| p. 187, a *Look* in a frame gives a target in the robot's own cell | `worldDest_framed`, `stopBy_framed` | PROVED |
| P2-b, the frame invariant is kept for ever | `p2_frame : P2_frame` | PROVED |

`p2_frame` has no hypothesis besides those written in the Prop `P2_frame`: `0 < δ`, a run admitted by the model,
at least five robots, two colours, and `Framed α c` for the places and targets at time `s`.  That a run reaches
such a time is not shown here (`P2_enter`, `P5_frame`).

## The proof

One event changes one place or one target.

* **A robot moves**, and may be stopped anywhere on its way.  Place and target are in one cell, and a cell is an
  interval of abscissae (`fcol_between`), so the new place is in the cell.
* **A robot looks.**  Abscissae are distinct, there are two colours and at least five robots, so one of three rules
  applies.  *Rule C* (a row that is not equidistant, for instance after a break): the two extreme robots are
  followers and stand exactly on the end columns; the number of robots to the left of a robot is the rank of its
  cell (`colRank`); so its equidistant place is the middle of its cell.  *The grid rules*: `worldDest_cell`.
  *Rule B*: vertical.

So the targets that can be pending are: for a follower, vertical ones; for a leader, places in its own cell.
Heights play no part, hence neither do rows with vertical moves still pending.

**Test before the proof** (evidence only): 272000 *Looks* of rule C in exact rational arithmetic, `n = 5, …, 12`,
leaders at the ends of their cells and at random places in them, four stop points each: none outside its cell.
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

variable {n m : ℕ}

/-! ## The cells in the plane -/

/-- The cell of the left middle robot, for even `n`. -/
theorem fcol_left (hn : 5 ≤ n) (ho : ¬ Odd n) {u : ℝ} (h1 : -1 ≤ u) (h2 : u < -(1 / 6)) :
    FCol n 0 (fold n u) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have e : ((0 : ℕ) : ℝ) - half n = -half n := by push_cast; ring
  unfold fold
  rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨h1, by linarith⟩), Real.sign_of_neg (by linarith)]
  refine .inl ⟨by rw [e]; exact (base_even ho).2 (.inr rfl), ?_⟩
  rw [e, wide_neg_half h0, hh]
  constructor <;> linarith

/-- The cell of the right middle robot, for even `n`. -/
theorem fcol_right (hn : 5 ≤ n) (ho : ¬ Odd n) {i : ℕ} (hi : i + 1 = n) {u : ℝ} (h1 : 1 / 6 < u)
    (h2 : u ≤ 1) : FCol n i (fold n u) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have hi' : (i : ℝ) + 1 = n := by exact_mod_cast hi
  have e : (i : ℝ) - half n = half n := by rw [hh]; linarith
  unfold fold
  rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨by linarith, h2⟩), Real.sign_of_pos (by linarith)]
  refine .inl ⟨by rw [e]; exact (base_even ho).2 (.inl rfl), ?_⟩
  rw [e, wide_half h0, hh]
  constructor <;> linarith

/-- **A cell is an interval of abscissae.** -/
theorem fcol_between (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u v x : ℝ} (hu : FCol n i (fold n u))
    (hv : FCol n i (fold n v)) (h1 : min u v ≤ x) (h2 : x ≤ max u v) : FCol n i (fold n x) := by
  wlog huv : u ≤ v generalizing u v
  · exact this hv hu (by rwa [min_comm]) (by rwa [max_comm]) (le_of_not_ge huv)
  rw [min_eq_left huv] at h1
  rw [max_eq_right huv] at h2
  by_cases ho : Odd n
  · rw [fold_odd ho] at hu hv ⊢
    rcases hu with ⟨hb, hu⟩ | ⟨hb, hu⟩ <;> rcases hv with ⟨hb', hv⟩ | ⟨hb', hv⟩
    · refine .inl ⟨hb, ?_⟩
      have e := (base_odd ho).1 hb
      rw [e] at hu hv ⊢
      unfold Wide at hu hv ⊢
      rw [ite_eq_left rfl, abs_le] at hu hv ⊢
      constructor <;> linarith [hu.1, hv.2]
    · exact absurd hb hb'
    · exact absurd hb' hb
    · exact .inr ⟨hb, by linarith⟩
  · have hx : u = v → FCol n i (fold n x) := fun e => by
      rwa [show x = u by linarith]
    rcases fcol_even hn ho hi hu with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
      rcases fcol_even hn ho hi hv with ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;>
      first
        | omega
        | exact hx (by linarith)
        | exact fcol_right hn ho a (by linarith) (by linarith)
        | (subst a; exact fcol_left hn ho (by linarith) (by linarith))

/-- Every point of a segment between two points of a cell is in the cell. -/
theorem fcol_segment (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {α c : ℝ} {p g q : P}
    (hp : FCol n i (fold n ((p 0 - c) / α))) (hg : FCol n i (fold n ((g 0 - c) / α)))
    (hq : q ∈ segment ℝ p g) : FCol n i (fold n ((q 0 - c) / α)) := by
  obtain ⟨b, h0, h1, hb⟩ := Two.Pre.seg hq
  have e : (q 0 - c) / α = (p 0 - c) / α + b * ((g 0 - c) / α - (p 0 - c) / α) := by
    rw [hb 0]; ring
  rw [e]
  generalize (p 0 - c) / α = u at hp ⊢
  generalize (g 0 - c) / α = v at hg ⊢
  have m1 := min_le_left u v
  have m2 := min_le_right u v
  have m3 := le_max_left u v
  have m4 := le_max_right u v
  refine fcol_between hn hi hp hg ?_ ?_ <;> nlinarith

/-- The number of columns to the left of column `i`, in the plane. -/
def colRank (n i : ℕ) : ℕ :=
  if Odd n then i
  else if i = 0 then n / 2 - 1
  else if i + 1 = n then n / 2
  else if 2 * i < n then n / 2 - 1 - i
  else n + n / 2 - 1 - i

theorem colRank_lt (hn : 5 ≤ n) {i : ℕ} (hi : i < n) : colRank n i < n := by
  unfold colRank; split_ifs <;> omega

theorem colRank_inj (hn : 5 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : colRank n i = colRank n j) : i = j := by
  by_cases ho : Odd n
  · unfold colRank at h; rwa [ite_eq_left ho, ite_eq_left ho] at h
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    unfold colRank at h
    rw [ite_eq_right ho, ite_eq_right ho] at h
    split_ifs at h <;> omega

/-- The middle of the cell of column `i`. -/
theorem colRank_mem (hn : 5 ≤ n) {i : ℕ} (hi : i < n) :
    FCol n i (fold n ((colRank n i : ℝ) - half n)) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  by_cases ho : Odd n
  · rw [fold_odd ho, show colRank n i = i by unfold colRank; rw [ite_eq_left ho]]
    by_cases hb : Base n ((i : ℝ) - half n)
    · refine .inl ⟨hb, ?_⟩
      rw [(base_odd ho).1 hb]
      unfold Wide
      rw [ite_eq_left rfl, abs_zero]; norm_num
    · exact .inr ⟨hb, rfl⟩
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
  have hkr : (n : ℝ) = k + k := by exact_mod_cast hk
  by_cases h0 : i = 0
  · have e : colRank n i + 1 = k := by
      unfold colRank; rw [ite_eq_right ho, ite_eq_left h0]; omega
    have e' : (colRank n i : ℝ) + 1 = k := by exact_mod_cast e
    rw [h0] at e' ⊢
    exact fcol_left hn ho (by rw [hh]; linarith) (by rw [hh]; linarith)
  by_cases h1 : i + 1 = n
  · have e : colRank n i = k := by
      unfold colRank; rw [ite_eq_right ho, ite_eq_right h0, ite_eq_left h1]; omega
    rw [e]
    exact fcol_right hn ho h1 (by rw [hh]; linarith) (by rw [hh]; linarith)
  have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hi1 : (i : ℝ) + 2 ≤ n := by exact_mod_cast (show i + 2 ≤ n by omega)
  have hb : ¬ Base n ((i : ℝ) - half n) := by
    rw [base_even ho, hh]
    rintro (e | e) <;> linarith
  refine .inr ⟨hb, ?_⟩
  unfold fold
  by_cases h2 : 2 * i < n
  · have e : colRank n i + 1 + i = k := by
      unfold colRank
      rw [ite_eq_right ho, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; omega
    have e' : (colRank n i : ℝ) + 1 + i = k := by exact_mod_cast e
    have hc : (0 : ℝ) ≤ colRank n i := Nat.cast_nonneg _
    have hu : (colRank n i : ℝ) - half n < 0 := by rw [hh]; linarith
    rw [ite_eq_right ho, abs_of_neg hu, Real.sign_of_neg hu,
      ite_eq_right (by rw [hh]; linarith), ite_eq_left (by rw [hh]; linarith), hh]
    linarith
  · have e : colRank n i + 1 + i = n + k := by
      unfold colRank
      rw [ite_eq_right ho, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; omega
    have e' : (colRank n i : ℝ) + 1 + i = n + k := by exact_mod_cast e
    have h2' : (n : ℝ) ≤ 2 * i := by exact_mod_cast not_lt.1 h2
    have hu : 0 < (colRank n i : ℝ) - half n := by rw [hh]; linarith
    rw [ite_eq_right ho, abs_of_pos hu, Real.sign_of_pos hu,
      ite_eq_right (by rw [hh]; linarith), ite_eq_left (by rw [hh]; linarith), hh]
    linarith

/-- The end columns belong to followers: a robot there stands exactly on its column. -/
theorem fcol_end (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u : ℝ} (h : FCol n i (fold n u))
    (he : colRank n i = 0 ∨ colRank n i + 1 = n) : u = (colRank n i : ℝ) - half n := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  by_cases ho : Odd n
  · have e : colRank n i = i := by unfold colRank; rw [ite_eq_left ho]
    rw [e] at he ⊢
    rw [fold_odd ho] at h
    rcases h with ⟨hb, -⟩ | ⟨-, h⟩
    · exfalso
      have hb := (base_odd ho).1 hb
      rw [hh] at hb
      rcases he with he | he
      · have : (i : ℝ) = 0 := by exact_mod_cast he
        linarith
      · have : (i : ℝ) + 1 = n := by exact_mod_cast he
        linarith
    · exact h
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    have hkr : (n : ℝ) = k + k := by exact_mod_cast hk
    rcases fcol_even hn ho hi h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exfalso; unfold colRank at he; rw [ite_eq_right ho, ite_eq_left a] at he; omega
    · exfalso; unfold colRank at he
      rw [ite_eq_right ho, ite_eq_right (by omega), ite_eq_left a] at he; omega
    · have e1 : colRank n i + 1 + i = k := by
        unfold colRank
        rw [ite_eq_right ho, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left b]; omega
      have e2 : (colRank n i : ℝ) + 1 + i = k := by exact_mod_cast e1
      rw [e, hh]; linarith
    · have e1 : colRank n i + 1 + i = n + k := by
        unfold colRank
        rw [ite_eq_right ho, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        omega
      have e2 : (colRank n i : ℝ) + 1 + i = n + k := by exact_mod_cast e1
      rw [e, hh]; linarith

/-- The cells are ordered in the plane by `colRank`. -/
theorem fcol_lt_iff (hn : 5 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n) {u v : ℝ}
    (hu : FCol n i (fold n u)) (hv : FCol n j (fold n v)) (hij : i ≠ j) :
    u < v ↔ colRank n i < colRank n j := by
  have key : ∀ {i j : ℕ} {u v : ℝ}, i < n → j < n → FCol n i (fold n u) → FCol n j (fold n v) →
      i ≠ j → u < v → colRank n i < colRank n j := by
    intro i j u v hi hj hu hv hij h
    have := cell_lt hn hi hj hij hu (colRank_mem hn hi) hv (colRank_mem hn hj) h
    have : (colRank n i : ℝ) < colRank n j := by linarith
    exact_mod_cast this
  refine ⟨key hi hj hu hv hij, fun h => ?_⟩
  rcases lt_trichotomy u v with h' | h' | h'
  · exact h'
  · rw [h'] at hu; exact absurd (hu.index hn hv) hij
  · exact absurd (key hj hi hv hu hij.symm h') (not_lt.2 h.le)

/-! ## Rule C on a row of a frame -/

section row

variable {p : Fin n → P} {α c : ℝ} {e : Fin n ≃ Fin n}

/-- The robots of a frame are ordered by the rank of their cells. -/
theorem framed_lt_iff (hn : 5 ≤ n) (hα : 0 < α)
    (hc : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) (i j : Fin n) :
    p i 0 < p j 0 ↔ colRank n (e i) < colRank n (e j) := by
  by_cases h : i = j
  · rw [h]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · rw [← fcol_lt_iff hn (e i).isLt (e j).isLt (hc i) (hc j)
      fun h' => h (e.injective (Fin.ext h')), div_lt_div_iff_of_pos_right hα, sub_lt_sub_iff_right]

theorem framed_injective (hn : 5 ≤ n) (hc : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) :
    Function.Injective fun i => p i 0 := by
  intro i j h
  have h1 := hc i
  rw [show p i 0 = p j 0 from h] at h1
  exact e.injective (Fin.ext (h1.index hn (hc j)))

/-- The rank of a robot of a frame, as a bijection. -/
def framedRank (hn : 5 ≤ n) (e : Fin n ≃ Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i => ⟨colRank n (e i), colRank_lt hn (e i).isLt⟩)
    (Finite.injective_iff_bijective.1 fun i j h =>
      e.injective (Fin.ext (colRank_inj hn (e i).isLt (e j).isLt (congrArg Fin.val h))))

theorem framedRank_val (hn : 5 ≤ n) (e : Fin n ≃ Fin n) (i : Fin n) :
    (framedRank hn e i : ℕ) = colRank n (e i) := rfl

/-- The number of robots to the left. -/
theorem framed_leftOf (hn : 5 ≤ n) (hα : 0 < α)
    (hc : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) (i : Fin n) :
    leftOf (Finset.univ.image p) (p i 0) = colRank n (e i) := by
  have hp : Function.Injective p := fun a b h =>
    framed_injective hn hc (congrArg (fun q : P => q 0) h)
  have h1 : (Finset.univ.image p).filter (fun q => q 0 < p i 0) =
      (Finset.Iio (framedRank hn e i)).image fun k => p ((framedRank hn e).symm k) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨framedRank hn e j, (framed_lt_iff hn hα hc j i).1 h, by rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨_, rfl⟩, (framed_lt_iff hn hα hc _ i).2 ?_⟩
      rw [← framedRank_val hn, Equiv.apply_symm_apply]; exact hk
  unfold leftOf
  rw [h1, Finset.card_image_of_injective _ fun a b h => (framedRank hn e).symm.injective (hp h),
    Fin.card_Iio]
  rfl

/-- The number of robots to the right. -/
theorem framed_rightOf (hn : 5 ≤ n) (hα : 0 < α)
    (hc : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) (i : Fin n) :
    rightOf (Finset.univ.image p) (p i 0) = n - 1 - colRank n (e i) := by
  have hp : Function.Injective p := fun a b h =>
    framed_injective hn hc (congrArg (fun q : P => q 0) h)
  have h1 : (Finset.univ.image p).filter (fun q => p i 0 < q 0) =
      (Finset.Ioi (framedRank hn e i)).image fun k => p ((framedRank hn e).symm k) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨framedRank hn e j, (framed_lt_iff hn hα hc i j).1 h, by rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨_, rfl⟩, (framed_lt_iff hn hα hc i _).2 ?_⟩
      rw [← framedRank_val hn e (Equiv.symm _ _), Equiv.apply_symm_apply]; exact hk
  unfold rightOf
  rw [h1, Finset.card_image_of_injective _ fun a b h => (framedRank hn e).symm.injective (hp h),
    Fin.card_Ioi]
  rfl

/-- **Rule C on a row of a frame**: the destination is in the cell of the robot. -/
theorem line_cell (hn : 5 ≤ n) (hα : 0 < α)
    (hc : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) {O : Seen m} {i : Fin n} {t : P}
    (hpos : pos (p i) O = Finset.univ.image p) (h : Line (p i) O t) :
    FCol n (e i) (fold n ((t 0 - c) / α)) := by
  obtain ⟨-, a, ha, b, hb, hbd, z, hz, hs⟩ := h
  rcases hs with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]; exact hc i
  rw [hpos] at ha hb hbd
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
  have hm : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have a0 : colRank n (e a) = 0 := by
    by_contra hne
    have h1 := (hbd _ (hm ((framedRank hn e).symm ⟨0, by omega⟩))).1
    refine absurd ((framed_lt_iff hn hα hc _ a).2 ?_) (not_lt.2 h1)
    rw [← framedRank_val hn, Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero hne
  have b0 : colRank n (e b) + 1 = n := by
    by_contra hne
    have h1 := (hbd _ (hm ((framedRank hn e).symm ⟨n - 1, by omega⟩))).2
    refine absurd ((framed_lt_iff hn hα hc b _).2 ?_) (not_lt.2 h1)
    rw [← framedRank_val hn e (Equiv.symm _ _), Equiv.apply_symm_apply]
    have := colRank_lt hn (e b).isLt
    show _ < n - 1
    omega
  have ea := fcol_end hn (e a).isLt (hc a) (.inl a0)
  have eb := fcol_end hn (e b).isLt (hc b) (.inr b0)
  have b1 : (colRank n (e b) : ℝ) + 1 = n := by exact_mod_cast b0
  rw [a0, div_eq_iff hα.ne'] at ea
  rw [div_eq_iff hα.ne'] at eb
  unfold IsSpot at hz
  rw [hpos, framed_leftOf hn hα hc, framed_rightOf hn hα hc] at hz
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hk : ((n - 1 - colRank n (e i) : ℕ) : ℝ) = n - 1 - colRank n (e i) := by
    have h1 := colRank_lt hn (e i).isLt
    have h2 : (n - 1 - colRank n (e i)) + 1 + colRank n (e i) = n := by omega
    have h3 : ((n - 1 - colRank n (e i) : ℕ) : ℝ) + 1 + colRank n (e i) = n := by exact_mod_cast h2
    linarith
  rw [hk] at hz
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hzc : z - c = ((colRank n (e i) : ℝ) - half n) * α := by
    refine mul_left_cancel₀ hn1 ?_
    have pa : p a 0 = c - ((n : ℝ) - 1) / 2 * α := by rw [hh] at ea; push_cast at ea; linarith
    have pb : p b 0 = c + ((n : ℝ) - 1) / 2 * α := by
      rw [hh, show (colRank n (e b) : ℝ) = n - 1 by linarith] at eb; linarith
    rw [pa, pb] at hz
    rw [hh]; linear_combination hz
  rw [h, (div_eq_iff hα.ne').2 hzc]
  exact colRank_mem hn (e i).isLt

end row

/-! ## A *Look* in a frame -/

/-- With two colours in the world, every robot sees two colours. -/
theorem two_colours_seen {p : Fin n → P} {c : Fin n → Fin m} (hc : ∀ i, ∃ j, j ≠ i ∧ c j = c i)
    (h2 : ∃ i j, c i ≠ c j) (i : Fin n) : ¬ (pal (othersOf (fun j => (p j, c j)) i)).card ≤ 1 := by
  intro h
  rw [Finset.card_le_one] at h
  have hm : ∀ k, c k ∈ pal (othersOf (fun j => (p j, c j)) i) := by
    intro k
    unfold pal
    rw [Finset.mem_image]
    by_cases hk : k = i
    · obtain ⟨j, hj, hjc⟩ := hc i
      exact ⟨(p j, c j), Columns.mem_othersOf.2 ⟨j, hj, rfl⟩, by rw [hk]; exact hjc⟩
    · exact ⟨(p k, c k), Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩
  obtain ⟨a, b, hab⟩ := h2
  exact hab (h _ (hm a) _ (hm b))

/-- The positions that a robot sees, with its own, are all positions. -/
theorem pos_othersOf (p : Fin n → P) (c : Fin n → Fin m) (i : Fin n) :
    pos (p i) (othersOf (fun j => (p j, c j)) i) = Finset.univ.image p := by
  ext q
  unfold pos
  rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨q', hq', rfl⟩)
    · exact ⟨i, Finset.mem_univ _, rfl⟩
    · obtain ⟨k, -, rfl⟩ := Columns.mem_othersOf.1 hq'
      exact ⟨k, Finset.mem_univ _, rfl⟩
  · rintro ⟨k, -, rfl⟩
    by_cases hk : k = i
    · exact .inl (by rw [hk])
    · exact .inr ⟨(p k, c k), Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩

/-- **Every destination in a frame is in the cell of the robot**: grid rules, rule C and rule B. -/
theorem worldDest_framed {w : ColouredWorld} (hw : w.WellFormed) (hn : 5 ≤ w.n)
    (h2 : ∃ i j, w.col i ≠ w.col j) {p : Fin w.n → P} {α c : ℝ} {e : Fin w.n ≃ Fin w.n} (hα : 0 < α)
    (hc : ∀ i, FCol w.n (e i) (fold w.n ((p i 0 - c) / α))) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (i : Fin w.n) :
    FCol w.n (e i) (fold w.n
      ((worldDest σ (p i) (othersOf (fun j => (p j, w.col j)) i) 0 - c) / α)) := by
  have hx := framed_injective hn hc
  have hp : Function.Injective p := fun a b h => hx (congrArg (fun q : P => q 0) h)
  have hS := scene_of_world hw hp i
  have hK := two_colours_seen (p := p) hw.2.2 h2 i
  have hpos := pos_othersOf p w.col i
  have hst := worldDest_spec hσ hS
  have hcell := fun h5 hg ht hin hi => worldDest_cell (α := α) (c := c) (i := e i) hσ hS h5 hg ht hin hi
  generalize othersOf (fun j => (p j, w.col j)) i = O at *
  have hcard : O.card + 1 = w.n := by
    rw [← hS.card_pos, hpos, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hsh : ¬ Shared (p i) O := by
    unfold Shared
    rw [hpos]
    rintro ⟨a, ha, b, hb, hab, h⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
    exact hab (by rw [hx h])
  have hrise : ∀ {t : P}, Rise (p i) O t → FCol w.n (e i) (fold w.n ((t 0 - c) / α)) := by
    intro t ht
    rw [ht.1]; exact hc i
  generalize worldDest σ (p i) O = t at *
  rcases hst with ⟨h, -⟩ | ⟨-, hst⟩
  · exact absurd h.1 hK
  rcases hst with ⟨h, -⟩ | ⟨-, hst⟩
  · exact absurd h hsh
  rcases hst with ⟨h, -⟩ | ⟨-, hst⟩
  · exact absurd h hK
  rcases hst with ⟨h, -⟩ | ⟨-, hst⟩
  · omega
  rcases hst with ⟨-, h⟩ | ⟨-, hst⟩
  · exact line_cell hn hα hc hpos h
  rcases hst with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hcard, hpos] at hcell
    refine hcell hn ⟨hα, fun k hk => ?_⟩ h (e i).isLt (hc i)
    refine ⟨p (e.symm ⟨k, hk⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have := hc (e.symm ⟨k, hk⟩)
    rwa [Equiv.apply_symm_apply] at this
  · exact hrise h

/-- **A *Look* in a frame gives a target in the cell of the robot**, also if the move is stopped early. -/
theorem stopBy_framed {δ : ℝ} {w : ColouredWorld} {adv : PlaneAdv w.n}
    (hF : FramesOk (framesValue (axesAt δ).frames) adv) (hw : w.WellFormed) (hn : 5 ≤ w.n)
    (h2 : ∃ i j, w.col i ≠ w.col j) {p : Fin w.n → P} {α c : ℝ} {e : Fin w.n ≃ Fin w.n} (hα : 0 < α)
    (hc : ∀ i, FCol w.n (e i) (fold w.n ((p i 0 - c) / α))) (i : Fin w.n) :
    FCol w.n (e i) (fold w.n
      ((Two.stopBy program δ adv (fun j => (p j, w.col j)) i 0 - c) / α)) := by
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  have hmv : NonRigidMove δ (p i)
      (worldDest ((adv.frames i).R 0 0) (p i) (othersOf (fun j => (p j, w.col j)) i))
      (Two.stopBy program δ adv (fun j => (p j, w.col j)) i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.n w.m rfl adv (fun j => (p j, w.col j)) i
      (program.dest w.m (ColouredView.ofSnapshot
        ((colouredSystem (axesAt δ) w.n w.m).look adv (fun j => (p j, w.col j)) i)))
    exact (congrArg (fun z => NonRigidMove δ (p i) z
      (Two.stopBy program δ adv (fun j => (p j, w.col j)) i))
      (program_look δ adv (fun j => (p j, w.col j)) i hF)).mp h
  exact fcol_segment hn (e i).isLt (hc i) (worldDest_framed hw hn h2 hα hc hσ i) hmv.1

/-! ## The invariant -/

/-- **P2-b: the frame stays**, with the same `α` and `c`, through every event. -/
theorem p2_frame : P2_frame := by
  intro δ hδ w r hr hn h2 α c s hs t ht
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ t _ ih =>
    obtain ⟨hα, e, he⟩ := ih
    have hcol := coloured_at hr t
    have hcase := (Two.run_casesBy program w.junk (r.state t) hcol (r.adv t) (r.ev t)
      (r.state (t + 1)) rfl).2
    change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
        aimAt r (t + 1) = Function.update (aimAt r t) i
          (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
    rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, -, hp, hg⟩
    · rw [hp, hg]; exact ⟨hα, e, he⟩
    · rw [hp, hg]
      refine ⟨hα, e, fun j => ⟨?_, (he j).2⟩⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact fcol_segment hn (e j).isLt (he j).1 (he j).2 hq
      · rw [Function.update_of_ne hj]; exact (he j).1
    · have es : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
        funext j
        exact Prod.ext rfl (hcol j).1
      rw [hp, hg, es]
      refine ⟨hα, e, fun j => ⟨(he j).1, ?_⟩⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact stopBy_framed (hr.2.2.left t) w.2 hn h2 hα (fun k => (he k).1) j
      · rw [Function.update_of_ne hj]; exact (he j).2

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
