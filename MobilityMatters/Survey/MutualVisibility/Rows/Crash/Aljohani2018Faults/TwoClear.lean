module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoBridge

@[expose] public section

/-!
# Mutual visibility, variant `crash`: `Green` robots stay clear and apart in the repaired program

Hub task #6941, obligations O4 and O5 of the design #6921 (`ProgramTwo.ClearStep` and
`ProgramTwo.ApartStep`), after Lemma 5.4 of [Aljohani2018Faults], p. 45.  The program is
`alProgramTwo`, **our own repair** of Algorithms 1 to 3 (pp. 37, 40, 43), and the invariant `Inv` is
ours too; nothing here is about the printed algorithm, and no survey row is booked.

The proof.  A robot that is `Green` after the round was `Green` and did not move, or was `Red` and saw
at most one `Off` robot (`tcl_green`).  What hides an `Off` robot is `Off`, since the other robots
are strict corners, so all `Off` robots lie on the ray from the `Red` robot `p` through the one it
sees, `r` (`tcl_offs`).

* O4: the move of `p` leaves the line `p r` (`tcl_side`), which holds all `Off` robots.
* O5, the two `Green` robots `p`, `q` not in line with `r`: the function `tclHalf r p q` is linear, zero
  on the bisector at `r` of the directions to `p` and away from `q`, positive at `p` and `q`, and not
  positive at the `Off` robots.  It stays positive when `p` moves (`tcl_half_move`): the aim is not
  beyond the line `q r`, and the turn is less than half of the angle.  The same holds for `q`.
* O5, `p`, `r`, `q` in line: both turns go to one side of the line, by the compass or because the line
  is an edge of the hull.

| source | Lean name | status |
|---|---|---|
| own invariant (after Lemma 5.4, p. 45), #6921 O4 `ClearStep` | `clear_step` | PROVED, no added hypothesis (`CornerStep` is not used) |
| own invariant (after Lemma 5.4, p. 45), #6921 O5 `ApartStep` | `apart_step` | PROVED, no added hypothesis (`CornerStep` is not used) |
| own rule (repair of Alg. 2 l. 22-37, p. 40, and Alg. 3, p. 43): the move leaves the line to the `Off` robot, to the compass side or into the hull | `tcl_side` | PROVED under `Inv` |
| own rule (the same lines): the turn stays on its side of the bisector | `tcl_half_move` | PROVED under `Inv` |
| [Aljohani2018Faults], Lemma 5.4, for the printed algorithm | none | NOT STATED here |
| [Aljohani2018Faults], Theorem 1.1, p. 33 | none | NOT STATED here (rests on the other obligations of #6921) |

The hypotheses inside `ClearStep` and `ApartStep`: the invariant `Inv` before the round, and one round
`Step` in which any set of robots acts.
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

/-! ## Plane geometry -/

theorem tcl_crs (a b c d : P) :
    crs (a - b) (c - d) = (a 0 - b 0) * (c 1 - d 1) - (a 1 - b 1) * (c 0 - d 0) := rfl

/-- The coordinates of a point of an open segment. -/
theorem tcl_seg {x p q : P} (h : x ∈ openSegment ℝ p q) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ e, x e = p e + m * (q e - p e) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨m, hm, rfl⟩ := h
  exact ⟨m, hm.1, hm.2, fun e => rfl⟩

theorem tcl_seg_of {x p q : P} {m : ℝ} (h0 : 0 < m) (h1 : m < 1)
    (h : ∀ e, x e = p e + m * (q e - p e)) : x ∈ openSegment ℝ p q := by
  rw [openSegment_eq_image']
  exact ⟨m, ⟨h0, h1⟩, (pt_ext (h 0) (h 1)).symm⟩

/-- Two parallel vectors on which one linear function is positive have the same direction. -/
theorem tcl_par {p x y : P} {α β : ℝ} (hx : 0 < α * (x 0 - p 0) + β * (x 1 - p 1))
    (hy : 0 < α * (y 0 - p 0) + β * (y 1 - p 1)) (h : crs (x - p) (y - p) = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ e, y e - p e = t * (x e - p e) := by
  rw [tcl_crs] at h
  refine ⟨_, div_pos hy hx, fun e => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hx.ne']
  fin_cases e
  · show (y 0 - p 0) * _ = _ * (x 0 - p 0)
    linear_combination (-β) * h
  · show (y 1 - p 1) * _ = _ * (x 1 - p 1)
    linear_combination α * h

/-- A strict corner `q` is not in the triangle of three other points. -/
theorem tcl_tri {q x y z : P} {α β τ : ℝ} (hx : 0 < α * (x 0 - q 0) + β * (x 1 - q 1))
    (hy : 0 < α * (y 0 - q 0) + β * (y 1 - q 1)) (hz : 0 < α * (z 0 - q 0) + β * (z 1 - q 1))
    (h1 : 0 ≤ τ * crs (y - q) (z - q)) (h2 : 0 ≤ τ * crs (z - q) (x - q))
    (h3 : 0 ≤ τ * crs (x - q) (y - q)) : τ * crs (x - q) (y - q) = 0 := by
  by_contra hne
  have h4 := lt_of_le_of_ne h3 (Ne.symm hne)
  have a1 := mul_nonneg h1 hx.le
  have a2 := mul_nonneg h2 hy.le
  have a3 := mul_pos h4 hz
  simp only [tcl_crs] at a1 a2 a3
  have : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 < c → a + b + c ≠ 0 := fun a b c _ _ _ => by positivity
  exact this _ _ _ a1 a2 a3 (by ring)

/-- `|x| + |y|` against the distance. -/
theorem tcl_l1 (x y : P) : dist x y ≤ l1 (x - y) ∧ l1 (x - y) ≤ 2 * dist x y := by
  have hd := br_dist_sq x y
  have h0 : 0 ≤ dist x y := dist_nonneg
  have e : l1 (x - y) = |x 0 - y 0| + |x 1 - y 1| := rfl
  have a0 := abs_nonneg (x 0 - y 0)
  have a1 := abs_nonneg (x 1 - y 1)
  rw [e]
  rw [← sq_abs (x 0 - y 0), ← sq_abs (x 1 - y 1)] at hd
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg a0 a1]
  · by_contra h
    push Not at h
    nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|)]

/-- A linear function that is zero on the bisector at `r` between the direction to `p` and the
direction away from `q`, and positive at `p` and `q` (when `p`, `q`, `r` are not in line). -/
noncomputable def tclHalf (r p q x : P) : ℝ :=
  crs (p - r) (q - r) * (crs (x - r) (q - r) * dist p r + crs (p - r) (x - r) * dist q r)

theorem tcl_half_symm (r p q x : P) : tclHalf r q p x = tclHalf r p q x := by
  simp only [tclHalf, tcl_crs]; ring

theorem tcl_half_lerp {r p q x y z : P} {m : ℝ} (h : ∀ e, x e = y e + m * (z e - y e)) :
    tclHalf r p q x = (1 - m) * tclHalf r p q y + m * tclHalf r p q z := by
  simp only [tclHalf, tcl_crs, h]; ring

theorem tcl_half_left (r p q : P) :
    tclHalf r p q p = crs (p - r) (q - r) ^ 2 * dist p r := by
  simp only [tclHalf, tcl_crs]; ring

/-- The lower bound of `tclHalf` at a point `W` that is not beyond the line `q r`. -/
theorem tcl_half_ge {r p q W : P} (h : 0 ≤ crs (p - r) (q - r) * crs (W - r) (q - r)) :
    -(crs (p - r) (q - r) ^ 2 * dist W r) ≤ tclHalf r p q W := by
  unfold tclHalf
  set K := crs (p - r) (q - r) with hK
  set X := crs (W - r) (q - r) with hX
  set Y := crs (p - r) (W - r) with hY
  have hv : Y • (q - r) = K • (W - r) - X • (p - r) := by
    refine pt_ext ?_ ?_
    · show Y * (q 0 - r 0) = K * (W 0 - r 0) - X * (p 0 - r 0)
      rw [hK, hX, hY, tcl_crs, tcl_crs, tcl_crs]; ring
    · show Y * (q 1 - r 1) = K * (W 1 - r 1) - X * (p 1 - r 1)
      rw [hK, hX, hY, tcl_crs, tcl_crs, tcl_crs]; ring
  have hn := norm_sub_le (K • (W - r)) (X • (p - r))
  rw [← hv, norm_smul, norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hn
  have h1 := mul_le_mul_of_nonneg_left hn (abs_nonneg K)
  have h2 : |K| * |X| = K * X := by rw [← abs_mul, abs_of_nonneg h]
  have h3 : -(|K| * |Y|) ≤ K * Y := by rw [← abs_mul]; exact neg_abs_le _
  have h4 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := q) (y := r))
  have h5 : |K| * |K| = K ^ 2 := by rw [abs_mul_abs_self]; ring
  have h6 : |K| * (|K| * dist W r + |X| * dist p r) = K ^ 2 * dist W r + K * X * dist p r := by
    rw [← h5, ← h2]; ring
  rw [h6] at h1
  linarith

/-- What `turnAim` picks. -/
theorem tcl_aim (p g r : P) (pts : Finset P) :
    (turnAim p g r pts = g ∨ turnAim p g r pts ∈ openSegment ℝ p g) ∧
      dist p (turnAim p g r pts) ≤ dist p g ∧
      ∀ q ∈ pts, q ≠ r → cutPt p g r q ∈ openSegment ℝ p g →
        r ∈ openSegment ℝ q (cutPt p g r q) → dist p (turnAim p g r pts) ≤ dist p (cutPt p g r q) := by
  classical
  obtain ⟨S, hS, hm⟩ : ∃ S : Finset P, turnAim p g r pts = argminOn S (fun w => dist p w) g ∧
      ∀ x, x ∈ S ↔ x = g ∨ ∃ q, (q ∈ pts ∧ q ≠ r ∧ cutPt p g r q ∈ openSegment ℝ p g ∧
        r ∈ openSegment ℝ q (cutPt p g r q)) ∧ cutPt p g r q = x :=
    ⟨_, rfl, fun x => by simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]⟩
  have hg : g ∈ S := (hm g).2 (Or.inl rfl)
  obtain ⟨h1, h2⟩ := br_argmin_spec ⟨g, hg⟩ (fun w => dist p w) g
  rw [hS]
  refine ⟨?_, h2 g hg, fun q hq hqr hc hr => h2 _ ((hm _).2 (Or.inr ⟨q, ⟨hq, hqr, hc, hr⟩, rfl⟩))⟩
  rcases (hm _).1 h1 with h | ⟨q, hq, h⟩
  · exact Or.inl h
  · exact Or.inr (h ▸ hq.2.2.1)

/-! ## Robots under the invariant -/

section Robots

variable {k : ℕ} {c : Cfg k}

theorem tcl_sep {i : Fin k} (h : Corner c i) :
    ∃ α β : ℝ, ∀ j, j ≠ i → 0 < α * (pos c j 0 - pos c i 0) + β * (pos c j 1 - pos c i 1) := by
  classical
  have h1 : pos c i ∉ convexHull ℝ
      (((Finset.univ.filter fun j => j ≠ i).image (pos c) : Finset P) : Set P) := by
    have e : (((Finset.univ.filter fun j => j ≠ i).image (pos c) : Finset P) : Set P) =
        pos c '' {j | j ≠ i} := by ext x; simp
    rw [e]; exact h
  obtain ⟨α, β, hf⟩ := br_sep h1
  exact ⟨α, β, fun j hj => hf _ (Finset.mem_image_of_mem _ (by simp [hj]))⟩

/-- A robot between two robots is no strict corner. -/
theorem tcl_between {i j l : Fin k} (hi : l ≠ i) (hj : l ≠ j)
    (h : pos c l ∈ openSegment ℝ (pos c i) (pos c j)) : ¬ Corner c l := by
  intro hc
  obtain ⟨α, β, hf⟩ := tcl_sep hc
  obtain ⟨m, h0, h1, he⟩ := tcl_seg h
  have a := mul_pos (sub_pos.2 h1) (hf i hi.symm)
  have b := mul_pos h0 (hf j hj.symm)
  rw [he 0, he 1] at a b
  nlinarith

/-- Two robots seen from a strict corner in one direction are equal. -/
theorem tcl_seen_eq {i j l : Fin k} (hi : Corner c i) (hji : j ≠ i) (hli : l ≠ i)
    (hj : SeesOpaque (pos c) i j) (hl : SeesOpaque (pos c) i l)
    (h : crs (pos c j - pos c i) (pos c l - pos c i) = 0) : pos c j = pos c l := by
  obtain ⟨α, β, hf⟩ := tcl_sep hi
  obtain ⟨t, ht, he⟩ := tcl_par (hf j hji) (hf l hli) h
  by_cases hjl : j = l
  · rw [hjl]
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · exact absurd (tcl_seg_of ht h1 fun e => by linarith [he e]) (hj l hli (Ne.symm hjl))
  · exact pt_ext (by have := he 0; rw [h1] at this; linarith)
      (by have := he 1; rw [h1] at this; linarith)
  · refine absurd (tcl_seg_of (inv_pos.2 ht) (inv_lt_one_of_one_lt₀ h1) fun e => ?_) (hl j hji hjl)
    rw [he e, inv_mul_cancel_left₀ ht.ne']; ring

/-- The hull neighbour `g` of robot `i` on the side `τ` (`1`: counterclockwise, `-1`: clockwise). -/
structure TclNb (c : Cfg k) (i : Fin k) (τ : ℝ) (g : P) : Prop where
  rob : ∃ j, j ≠ i ∧ SeesOpaque (pos c) i j ∧ pos c j = g
  side : ∀ j, 0 ≤ τ * crs (g - pos c i) (pos c j - pos c i)

theorem tcl_side_all (h : Inv c) {i : Fin k} {τ : ℝ} {g : P}
    (hs : ∀ z ∈ ptsOf (seen c i), 0 ≤ τ * crs (g - pos c i) (z - pos c i)) (j : Fin k) :
    0 ≤ τ * crs (g - pos c i) (pos c j - pos c i) := by
  by_cases hji : j = i
  · rw [hji, tcl_crs]; simp
  obtain ⟨j', hj', hv, μ, hμ, -, he⟩ := Shared.seen_first_common k (pos c) h.inj i j hji
  have h1 := hs _ ((mem_ptsOf_seen h.inj).2 ⟨j', hj', hv, rfl⟩)
  rw [he] at h1
  have e : τ * crs (g - pos c i) (μ • (pos c j - pos c i)) =
      μ * (τ * crs (g - pos c i) (pos c j - pos c i)) := by
    have e2 : ∀ u v : P, crs u (μ • v) = μ * crs u v := fun u v => by
      show u 0 * (μ * v 1) - u 1 * (μ * v 0) = μ * (u 0 * v 1 - u 1 * v 0); ring
    rw [e2]; ring
  rw [e] at h1
  exact nonneg_of_mul_nonneg_right h1 hμ

theorem tcl_nbs (h : Inv c) {i : Fin k} (hi : Corner c i) (hne : (ptsOf (seen c i)).Nonempty) :
    TclNb c i 1 (ccwNb (pos c i) (ptsOf (seen c i))) ∧
      TclNb c i (-1) (cwNb (pos c i) (ptsOf (seen c i))) := by
  have hp := (corner_iff_seen h.inj i).2 hi
  obtain ⟨a1, a2⟩ := br_ccw_spec hp hne
  obtain ⟨b1, b2⟩ := br_cw_spec hp hne
  exact ⟨⟨(mem_ptsOf_seen h.inj).1 a1, tcl_side_all h fun z hz => by linarith [a2 z hz]⟩,
    ⟨(mem_ptsOf_seen h.inj).1 b1, tcl_side_all h fun z hz => by linarith [b2 z hz]⟩⟩

/-- The two hull neighbours are not in line with the corner. -/
theorem tcl_nb_pos (h : Inv c) {i : Fin k} (hi : Corner c i) {τ : ℝ} (hτ : τ ≠ 0) {g g' : P}
    (hg : TclNb c i τ g) (hg' : TclNb c i (-τ) g') :
    0 < τ * crs (g - pos c i) (g' - pos c i) := by
  obtain ⟨α, β, hf⟩ := tcl_sep hi
  obtain ⟨j, hj, -, rfl⟩ := hg.rob
  obtain ⟨j', hj', -, rfl⟩ := hg'.rob
  refine lt_of_le_of_ne (hg.side j') fun h0 => h.nonflat ?_
  have h1 : crs (pos c j - pos c i) (pos c j' - pos c i) = 0 :=
    (mul_eq_zero.1 h0.symm).resolve_left hτ
  obtain ⟨t, ht, he⟩ := tcl_par (hf j hj) (hf j' hj') h1
  rw [collinear_iff_of_mem (p₀ := pos c i) (Set.mem_range_self i)]
  refine ⟨pos c j - pos c i, ?_⟩
  rintro _ ⟨l, rfl⟩
  by_cases hl : l = i
  · exact ⟨0, by rw [hl]; simp⟩
  have a := hg.side l
  have b := hg'.side l
  rw [tcl_crs, he 0, he 1] at b
  have e : crs (pos c j - pos c i) (pos c l - pos c i) = 0 := by
    have b' : 0 ≤ t * (-(τ * crs (pos c j - pos c i) (pos c l - pos c i))) := by
      rw [tcl_crs]; linarith
    have b2 := nonneg_of_mul_nonneg_right b' ht
    exact (mul_eq_zero.1 (le_antisymm (by linarith) a)).resolve_left hτ
  obtain ⟨s, -, hs⟩ := tcl_par (hf j hj) (hf l hl) e
  refine ⟨s, pt_ext ?_ ?_⟩
  · show pos c l 0 = s * (pos c j 0 - pos c i 0) + pos c i 0
    linarith [hs 0]
  · show pos c l 1 = s * (pos c j 1 - pos c i 1) + pos c i 1
    linarith [hs 1]

/-! ## The move of a `Red` robot that sees one `Off` robot -/

/-- Robot `i` saw exactly one `Off` robot, `o`, and moved to `x`. -/
structure TclMove (c : Cfg k) (i o : Fin k) (x : P) : Prop where
  corner : Corner c i
  ne : o ≠ i
  sees : SeesOpaque (pos c) i o
  dest : x = oneOffDest (pos c i) (ccwNb (pos c i) (ptsOf (seen c i)))
    (cwNb (pos c i) (ptsOf (seen c i))) (pos c o) (ptsOf (seen c i))
  offs : ∀ l, (c l).2 = cOff → ∃ t : ℝ, 1 ≤ t ∧
    ∀ e, pos c l e - pos c i e = t * (pos c o e - pos c i e)
  off : (c o).2 = cOff

/-- The first robot towards an `Off` robot is `Off`. -/
theorem tcl_offs (h : Inv c) {i l : Fin k} (hl : (c l).2 = cOff) (hli : l ≠ i) :
    ∃ o, o ≠ i ∧ SeesOpaque (pos c) i o ∧ (c o).2 = cOff ∧ ∃ t : ℝ, 1 ≤ t ∧
      ∀ e, pos c l e - pos c i e = t * (pos c o e - pos c i e) := by
  obtain ⟨o, ho, hv, μ, hμ, hμ1, he⟩ := Shared.seen_first_common k (pos c) h.inj i l hli
  have he' : ∀ e, pos c o e - pos c i e = μ * (pos c l e - pos c i e) := fun e =>
    congrArg (fun v : P => v e) he
  refine ⟨o, ho, hv, ?_, μ⁻¹, (one_le_inv₀ hμ).2 hμ1, fun e => ?_⟩
  · by_cases hol : o = l
    · rw [hol, hl]
    by_contra h0
    refine tcl_between ho hol (tcl_seg_of hμ (lt_of_le_of_ne hμ1 ?_) fun e => ?_) (h.corner o h0)
    · rintro rfl
      exact hol (h.inj (pt_ext (by linarith [he' 0]) (by linarith [he' 1])))
    · linarith [he' e]
  · rw [he' e, inv_mul_cancel_left₀ hμ.ne']

/-- A `Green` robot after the round did not move, or made the move `TclMove` (when some robot is
`Off`). -/
theorem tcl_green (h : Inv c) {c' : Cfg k} (hs : Step c c') {i l : Fin k}
    (hi : (c' i).2 = cGreen) (hl : (c l).2 = cOff) :
    ((c i).2 = cGreen ∧ pos c' i = pos c i) ∨
      ((c i).2 ≠ cGreen ∧ ∃ o, TclMove c i o (pos c' i)) := by
  classical
  rcases hs i with h1 | h1
  · exact Or.inl ⟨by rw [← h1]; exact hi, by unfold pos; rw [h1]⟩
  by_cases hc : Corner c i
  swap
  · rw [act_inner h hc] at h1
    exact Or.inl ⟨by rw [← h1]; exact hi, by unfold pos; rw [h1]⟩
  have h0 : (c i).2 ≠ cOff := by
    intro h0
    rw [h1, act_off_corner h hc h0] at hi
    exact absurd (show cRed = cGreen from hi) (by decide)
  have hli : l ≠ i := fun e => h0 (e ▸ hl)
  obtain ⟨o, ho, hv, hoff, -⟩ := tcl_offs h hl hli
  have hmem : ∀ o, o ≠ i → SeesOpaque (pos c) i o → (c o).2 = cOff →
      pos c o ∈ offsOf (seen c i) := by
    intro o ho hv hoff
    simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c o, ⟨⟨⟨o, hv, rfl⟩, fun e => ho (h.inj e)⟩, hoff⟩, rfl⟩
  have hcard : (offsOf (seen c i)).card ≠ 0 := Finset.card_ne_zero_of_mem (hmem o ho hv hoff)
  have hr : c' i = ((cornerTwo (pos c i) (c i).2 (seen c i)).2,
      (cornerTwo (pos c i) (c i).2 (seen c i)).1) := by
    rw [h1, act, act_corner h hc]
  unfold cornerTwo at hr
  rw [ite_eq_right h0, ite_eq_right hcard] at hr
  by_cases h2 : (offsOf (seen c i)).card = 1
  swap
  · rw [ite_eq_right h2] at hr
    exfalso
    rw [hr] at hi
    split_ifs at hi <;> exact absurd (show cRed = cGreen from hi) (by decide)
  rw [ite_eq_left h2] at hr
  by_cases h3 : (c i).2 = cGreen
  · rw [ite_eq_left h3] at hr
    exact Or.inl ⟨h3, by unfold pos; rw [hr]; rfl⟩
  rw [ite_eq_right h3] at hr
  refine Or.inr ⟨h3, o, hc, ho, hv, ?_, ?_, hoff⟩
  · have e : offsOf (seen c i) = {pos c o} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h2
      have := hmem o ho hv hoff
      rw [hx, Finset.mem_singleton] at this
      rw [hx, this]
    rw [e, argminOn_singleton] at hr
    show (c' i).1 = _
    rw [hr]
  · intro l' hl'
    obtain ⟨o', ho', hv', hoff', ht⟩ := tcl_offs h hl' (fun (e : l' = i) => h0 (by rw [← e]; exact hl'))
    rwa [Finset.card_le_one.1 h2.le _ (hmem o' ho' hv' hoff') _ (hmem o ho hv hoff)] at ht

/-- The aim and the length of a turn. -/
theorem tcl_turn (h : Inv c) {i o : Fin k} (ho : o ≠ i) (g W : P)
    (hW : W = turnAim (pos c i) g (pos c o) (ptsOf (seen c i))) :
    ∃ s ν : ℝ, 0 < s ∧ s ≤ 1 ∧ (∀ e, W e = pos c i e + s * (g e - pos c i e)) ∧
      0 < ν ∧ ν ≤ 1 / 4 ∧
      ν * (dist (pos c i) (pos c o) + dist W (pos c o)) < dist (pos c i) (pos c o) ∧
      ∀ e, turnDest (pos c i) g (pos c o) (ptsOf (seen c i)) e =
        pos c i e + ν * (W e - pos c i e) := by
  have hA : 0 < dist (pos c i) (pos c o) := dist_pos.2 fun e => ho (h.inj e).symm
  obtain ⟨a1, a2⟩ := tcl_l1 (pos c i) (pos c o)
  obtain ⟨b1, -⟩ := tcl_l1 W (pos c o)
  have hw : 0 ≤ dist W (pos c o) := dist_nonneg
  have hs : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ e, W e = pos c i e + s * (g e - pos c i e) := by
    rcases (tcl_aim (pos c i) g (pos c o) (ptsOf (seen c i))).1 with h1 | h1
    · exact ⟨1, one_pos, le_rfl, fun e => by rw [hW, h1]; ring⟩
    · obtain ⟨s, h2, h3, h4⟩ := tcl_seg h1
      exact ⟨s, h2, h3.le, fun e => by rw [hW, h4 e]⟩
  obtain ⟨s, hs0, hs1, hse⟩ := hs
  have hd : 0 < 4 * (l1 (pos c i - pos c o) + l1 (W - pos c o)) := by linarith
  refine ⟨s, l1 (pos c i - pos c o) / (4 * (l1 (pos c i - pos c o) + l1 (W - pos c o))),
    hs0, hs1, hse, div_pos (by linarith) hd, ?_, ?_, fun e => by rw [hW]; rfl⟩
  · rw [div_le_div_iff₀ hd (by norm_num)]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    have c1 : l1 (pos c i - pos c o) * dist W (pos c o) ≤
        2 * dist (pos c i) (pos c o) * l1 (W - pos c o) :=
      mul_le_mul a2 b1 hw (by linarith)
    have c2 : 0 < l1 (pos c i - pos c o) * dist (pos c i) (pos c o) :=
      mul_pos (by linarith) hA
    have c3 : 0 ≤ dist (pos c i) (pos c o) * l1 (W - pos c o) :=
      mul_nonneg hA.le (by linarith)
    nlinarith

/-- The coordinates of the move next to an `Off` neighbour. -/
theorem tcl_tls (p a b : P) (e : Fin 2) :
    midpoint ℝ (midpoint ℝ p a) (midpoint ℝ p b) e =
      p e + ((a e - p e) / 4 + (b e - p e) / 4) := by
  have hm : ∀ x y : P, midpoint ℝ x y e = (x e + y e) / 2 := by
    intro x y
    rw [midpoint_eq_smul_add]
    show (⅟2 : ℝ) * (x e + y e) = _
    rw [invOf_eq_inv]; ring
  rw [hm, hm, hm]; ring

/-- A property of the move from its three forms: next to an `Off` neighbour (on the side `τ`), a turn
to the counterclockwise side, a turn to the clockwise side. -/
theorem tcl_forms (h : Inv c) {i o : Fin k} {x : P} (hm : TclMove c i o x) :
    (∃ τ g', (τ = 1 ∨ τ = -1) ∧ TclNb c i τ (pos c o) ∧ TclNb c i (-τ) g' ∧
      ∀ e, x e = pos c i e + ((pos c o e - pos c i e) / 4 + (g' e - pos c i e) / 4)) ∨
    (∃ τ g, ((τ = 1 ∧ LexLt (pos c o) (pos c i)) ∨ (τ = -1 ∧ ¬ LexLt (pos c o) (pos c i))) ∧
      TclNb c i τ g ∧ pos c o ≠ g ∧ x = turnDest (pos c i) g (pos c o) (ptsOf (seen c i))) := by
  classical
  have hne : (ptsOf (seen c i)).Nonempty :=
    ⟨_, (mem_ptsOf_seen h.inj).2 ⟨o, hm.ne, hm.sees, rfl⟩⟩
  obtain ⟨ha, hb⟩ := tcl_nbs h hm.corner hne
  have hx := hm.dest
  unfold oneOffDest at hx
  by_cases h1 : pos c o = ccwNb (pos c i) (ptsOf (seen c i)) ∨
      pos c o = cwNb (pos c i) (ptsOf (seen c i))
  · rw [ite_eq_left h1] at hx
    left
    rcases h1 with h1 | h1
    · refine ⟨1, _, Or.inl rfl, h1 ▸ ha, hb, fun e => ?_⟩
      rw [hx, tcl_tls, ← h1]
    · refine ⟨-1, _, Or.inr rfl, h1 ▸ hb, by rw [neg_neg]; exact ha, fun e => ?_⟩
      rw [hx, tcl_tls, ← h1]; ring
  · rw [ite_eq_right h1] at hx
    push Not at h1
    right
    by_cases h2 : LexLt (pos c o) (pos c i)
    · rw [ite_eq_left h2] at hx
      exact ⟨1, _, Or.inl ⟨rfl, h2⟩, ha, h1.1, hx⟩
    · rw [ite_eq_right h2] at hx
      exact ⟨-1, _, Or.inr ⟨rfl, h2⟩, hb, h1.2, hx⟩

/-- The `Off` robot of a turn is strictly inside the hull edge. -/
theorem tcl_inside {i o : Fin k} {τ : ℝ} {g : P} (hτ : τ ≠ 0) (hi : Corner c i) (ho : o ≠ i)
    (hv : SeesOpaque (pos c) i o) (hg : TclNb c i τ g) (hne : pos c o ≠ g) :
    0 < τ * crs (g - pos c i) (pos c o - pos c i) := by
  obtain ⟨j, hj, hvj, rfl⟩ := hg.rob
  exact lt_of_le_of_ne (hg.side o) fun h0 => hne (tcl_seen_eq hi hj ho hvj hv
    ((mul_eq_zero.1 h0.symm).resolve_left hτ)).symm

/-- **The side of the move** with respect to the line from `p` to the `Off` robot `r`: the line is an
edge of the hull and the move goes inside, or the compass gives the side. -/
theorem tcl_side (h : Inv c) {i o : Fin k} {x : P} (hm : TclMove c i o x) :
    ∃ σ : ℝ, 0 < σ * crs (pos c o - pos c i) (x - pos c i) ∧
      ((∀ j, 0 ≤ σ * crs (pos c o - pos c i) (pos c j - pos c i)) ∨
        (σ = -1 ∧ LexLt (pos c o) (pos c i)) ∨ (σ = 1 ∧ ¬ LexLt (pos c o) (pos c i))) := by
  rcases tcl_forms h hm with ⟨τ, g', hτ, hg, hg', hx⟩ | ⟨τ, g, hτ, hg, hne, hx⟩
  · have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    refine ⟨τ, ?_, Or.inl hg.side⟩
    have h1 := tcl_nb_pos h hm.corner hτ0 hg hg'
    rw [tcl_crs] at h1 ⊢
    rw [hx 0, hx 1]
    linarith
  · have hτ0 : τ ≠ 0 := by rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    have h1 := tcl_inside hτ0 hm.corner hm.ne hm.sees hg hne
    obtain ⟨s, ν, hs, -, hW, hν, -, -, hd⟩ := tcl_turn h hm.ne g _ rfl
    refine ⟨-τ, ?_, ?_⟩
    · have h2 := mul_pos (mul_pos hν hs) h1
      rw [hx, tcl_crs, hd 0, hd 1, hW 0, hW 1]
      rw [tcl_crs] at h2
      linarith
    · rcases hτ with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
      · exact Or.inr (Or.inl ⟨rfl, hl⟩)
      · exact Or.inr (Or.inr ⟨by norm_num, hl⟩)

/-- The move stays in every closed half plane that holds all robots. -/
theorem tcl_hull (h : Inv c) {i o : Fin k} {x : P} (hm : TclMove c i o x) {u v : P} {σ : ℝ}
    (hs : ∀ j, 0 ≤ σ * crs u (pos c j - v)) : 0 ≤ σ * crs u (x - v) := by
  have e : ∀ y : P, σ * crs u (y - v) = σ * (u 0 * (y 1 - v 1) - u 1 * (y 0 - v 0)) := fun _ => rfl
  have hi := hs i
  rcases tcl_forms h hm with ⟨τ, g', -, -, hg', hx⟩ | ⟨τ, g, -, hg, -, hx⟩
  · obtain ⟨j, -, -, rfl⟩ := hg'.rob
    have h1 := hs o
    have h2 := hs j
    rw [e] at hi h1 h2 ⊢
    rw [hx 0, hx 1]
    linarith
  · obtain ⟨s, ν, hs0, hs1, hW, hν, hν1, -, hd⟩ := tcl_turn h hm.ne g _ rfl
    obtain ⟨j, -, -, rfl⟩ := hg.rob
    have h2 := mul_nonneg (mul_nonneg hν.le hs0.le) (hs j)
    have h3 : 0 ≤ (1 - ν * s) * (σ * crs u (pos c i - v)) :=
      mul_nonneg (by nlinarith) hi
    rw [e] at h2 h3 ⊢
    rw [hx, hd 0, hd 1, hW 0, hW 1]
    linarith

/-- **The move stays on its side of the bisector** at `r`, for every other strict corner `q` that is
not in line with `p` and `r`. -/
theorem tcl_half_move (h : Inv c) {i o j : Fin k} {x : P} (hm : TclMove c i o x) (hji : j ≠ i)
    (hjo : j ≠ o) (hj : Corner c j)
    (hK : crs (pos c i - pos c o) (pos c j - pos c o) ≠ 0) :
    0 < tclHalf (pos c o) (pos c i) (pos c j) x := by
  have hA : 0 < dist (pos c i) (pos c o) := dist_pos.2 fun e => hm.ne (h.inj e).symm
  have hK2 : 0 < crs (pos c i - pos c o) (pos c j - pos c o) ^ 2 := by positivity
  obtain ⟨α, β, hf⟩ := tcl_sep hj
  rcases tcl_forms h hm with ⟨τ, g', hτ, hg, hg', hx⟩ | ⟨τ, g, hτ, hg, hne, hx⟩
  · have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    obtain ⟨b, hb, -, rfl⟩ := hg'.rob
    have k1 := hg.side j
    have k2 := hg'.side j
    have k3 := hg.side b
    -- the other neighbour is not beyond the line `q r`
    have hα : 0 ≤ crs (pos c i - pos c o) (pos c j - pos c o) *
        crs (pos c b - pos c o) (pos c j - pos c o) := by
      by_contra hneg
      push Not at hneg
      have hKτ : 0 < -(τ * crs (pos c i - pos c o) (pos c j - pos c o)) := by
        refine lt_of_le_of_ne (by rw [tcl_crs] at k1 ⊢; linarith) fun e => hK ?_
        have : τ * (τ * crs (pos c i - pos c o) (pos c j - pos c o)) = 0 := by
          rw [neg_eq_zero.1 e.symm, mul_zero]
        rwa [← mul_assoc, hττ, one_mul] at this
      have hbj : b ≠ j := by
        rintro rfl
        have e : crs (pos c b - pos c o) (pos c b - pos c o) = 0 := by rw [tcl_crs]; ring
        rw [e, mul_zero] at hneg
        exact lt_irrefl _ hneg
      have hX : 0 ≤ τ * crs (pos c o - pos c j) (pos c b - pos c j) := by
        have e : τ * crs (pos c o - pos c j) (pos c b - pos c j) =
            τ * crs (pos c b - pos c o) (pos c j - pos c o) := by
          rw [tcl_crs, tcl_crs]; ring
        rw [e]
        by_contra hX
        push Not at hX
        have := mul_pos hKτ (neg_pos.2 hX)
        have e2 : -(τ * crs (pos c i - pos c o) (pos c j - pos c o)) *
            -(τ * crs (pos c b - pos c o) (pos c j - pos c o)) =
            (τ * τ) * (crs (pos c i - pos c o) (pos c j - pos c o) *
              crs (pos c b - pos c o) (pos c j - pos c o)) := by ring
        rw [e2, hττ, one_mul] at this
        linarith
      have := tcl_tri (τ := τ) (hf i hji.symm) (hf o hjo.symm) (hf b hbj) hX
        (by rw [tcl_crs] at k2 ⊢; linarith) (by rw [tcl_crs] at hKτ ⊢; linarith)
      rw [tcl_crs] at this hKτ
      linarith
    have hγ : 0 ≤ crs (pos c i - pos c o) (pos c j - pos c o) *
        crs (pos c i - pos c o) (pos c b - pos c o) := by
      have h1 := mul_nonneg k1 k3
      have e : τ * crs (pos c o - pos c i) (pos c j - pos c i) *
          (τ * crs (pos c o - pos c i) (pos c b - pos c i)) =
          (τ * τ) * (crs (pos c i - pos c o) (pos c j - pos c o) *
            crs (pos c i - pos c o) (pos c b - pos c o)) := by
        simp only [tcl_crs]; ring
      rwa [e, hττ, one_mul] at h1
    have hb0 : 0 ≤ tclHalf (pos c o) (pos c i) (pos c j) (pos c b) := by
      have h1 := mul_nonneg hα hA.le
      have h2 := mul_nonneg hγ (dist_nonneg (x := pos c j) (y := pos c o))
      unfold tclHalf
      linarith
    have hp := tcl_half_left (pos c o) (pos c i) (pos c j)
    have e : tclHalf (pos c o) (pos c i) (pos c j) x =
        1 / 2 * tclHalf (pos c o) (pos c i) (pos c j) (pos c i) +
          1 / 4 * tclHalf (pos c o) (pos c i) (pos c j) (pos c b) := by
      simp only [tclHalf, tcl_crs, hx]; ring
    rw [e, hp]
    have := mul_pos hK2 hA
    linarith
  · have hττ : τ * τ = 1 := by rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at hττ
    have hin := tcl_inside hτ0 hm.corner hm.ne hm.sees hg hne
    obtain ⟨s, ν, hs0, hs1, hW, hν, hν1, hνd, hd⟩ := tcl_turn h hm.ne g _ rfl
    have haim := (tcl_aim (pos c i) g (pos c o) (ptsOf (seen c i))).2.2 (pos c j)
    set W := turnAim (pos c i) g (pos c o) (ptsOf (seen c i)) with hWdef
    have hside := hg.side j
    obtain ⟨b, hb, -, hbg⟩ := hg.rob
    -- the aim is not beyond the line `q r`
    have hα : 0 ≤ crs (pos c i - pos c o) (pos c j - pos c o) *
        crs (W - pos c o) (pos c j - pos c o) := by
      by_contra hneg
      push Not at hneg
      set K := crs (pos c i - pos c o) (pos c j - pos c o) with hKdef
      set M := crs (g - pos c i) (pos c j - pos c o) with hMdef
      have eW : crs (W - pos c o) (pos c j - pos c o) = K + s * M := by
        rw [hKdef, hMdef, tcl_crs, tcl_crs, tcl_crs, hW 0, hW 1]; ring
      rw [eW] at hneg
      have hKK : 0 < K * K := mul_self_pos.2 hK
      have hKM : K * M < 0 := by
        by_contra hc
        push Not at hc
        have := mul_nonneg hs0.le hc
        linarith
      have hM0 : M ≠ 0 := by rintro h0; rw [h0, mul_zero] at hKM; exact lt_irrefl _ hKM
      -- the parameter of the cut point
      have hcut : ∀ e, cutPt (pos c i) g (pos c o) (pos c j) e =
          pos c i e + (-K / M) * (g e - pos c i e) := by
        intro e
        have e1 : crs (pos c o - pos c j) (pos c o - pos c i) = -K := by
          rw [hKdef, tcl_crs, tcl_crs]; ring
        have e2 : crs (pos c o - pos c j) (g - pos c i) = M := by
          rw [hMdef, tcl_crs, tcl_crs]; ring
        unfold cutPt
        rw [e1, e2]; rfl
      set s₀ := -K / M with hs₀
      have hs₀M : s₀ * M = -K := div_mul_cancel₀ _ hM0
      have hs₀0 : 0 < s₀ := by
        have : s₀ * (K * M) = -(K * K) := by linear_combination K * hs₀M
        by_contra hc
        push Not at hc
        have := mul_nonneg_of_nonpos_of_nonpos hc hKM.le
        linarith
      have hs₀s : s₀ < s := by
        by_contra hc
        push Not at hc
        have h1 : (s₀ - s) * (K * M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hKM.le
        have h2 : (s₀ - s) * (K * M) = -(K * (K + s * M)) := by linear_combination K * hs₀M
        linarith
      rcases lt_or_ge 0 (τ * K) with hτK | hτK
      · -- `q` would lie in the triangle `r p g`
        have hX1 : K * (K + M) < 0 := by
          have := mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hKM.le)
          linarith
        have hg1 : crs (g - pos c j) (pos c o - pos c j) = -(K + M) := by
          rw [hKdef, hMdef, tcl_crs, tcl_crs, tcl_crs]; ring
        have hbj : b ≠ j := by
          rintro rfl
          have : K + M = 0 := by
            rw [hKdef, hMdef, ← hbg, tcl_crs, tcl_crs]; ring
          rw [this, mul_zero] at hX1
          exact lt_irrefl _ hX1
        have h2 : 0 ≤ τ * crs (g - pos c j) (pos c o - pos c j) := by
          rw [hg1]
          by_contra hc
          push Not at hc
          have h3 := mul_neg_of_pos_of_neg hτK hc
          have e : τ * K * (τ * -(K + M)) = (τ * τ) * -(K * (K + M)) := by ring
          rw [e, hττ, one_mul] at h3
          linarith
        have h3 : τ * crs (pos c o - pos c j) (pos c i - pos c j) = τ * K := by
          rw [hKdef, tcl_crs, tcl_crs]; ring
        have := tcl_tri (τ := τ) (x := pos c o) (y := pos c i) (z := g) (hf o hjo.symm)
          (hf i hji.symm) (hbg ▸ hf b hbj) (by rw [tcl_crs] at hside ⊢; linarith) h2
          (by rw [h3]; exact hτK.le)
        rw [h3] at this
        linarith
      · -- the cut point is a candidate for the aim, nearer than the aim
        have hτK' : τ * K < 0 := lt_of_le_of_ne hτK (mul_ne_zero hτ0 hK)
        have hseen : SeesOpaque (pos c) i j := by
          intro l hli hlj hseg
          have hoff : (c l).2 = cOff := by
            by_contra h0
            exact tcl_between hli hlj hseg (h.corner l h0)
          obtain ⟨t, ht, he⟩ := hm.offs l hoff
          obtain ⟨m, hm0, -, hme⟩ := tcl_seg hseg
          refine hK ?_
          have h0 : m * K = 0 := by
            rw [hKdef, tcl_crs]
            have a0 : m * (pos c j 0 - pos c i 0) = t * (pos c o 0 - pos c i 0) := by
              rw [← he 0, hme 0]; ring
            have a1 : m * (pos c j 1 - pos c i 1) = t * (pos c o 1 - pos c i 1) := by
              rw [← he 1, hme 1]; ring
            linear_combination (pos c i 0 - pos c o 0) * a1 - (pos c i 1 - pos c o 1) * a0
          exact (mul_eq_zero.1 h0).resolve_left hm0.ne'
        -- `N` measures the `Off` robot against the edge
        set N := crs (g - pos c i) (pos c o - pos c i) with hN
        have hKN : K * N < 0 := by
          have h1 := mul_neg_of_neg_of_pos hτK' hin
          have e : τ * K * (τ * N) = (τ * τ) * (K * N) := by ring
          rwa [e, hττ, one_mul] at h1
        have hD : K - s₀ * N ≠ 0 := by
          intro h0
          have : K * K = s₀ * (K * N) := by linear_combination K * h0
          have := mul_neg_of_pos_of_neg hs₀0 hKN
          linarith
        have hD' : 0 < K * (K - s₀ * N) := by
          have := mul_neg_of_pos_of_neg hs₀0 hKN
          linarith
        have hrel : ∀ e, K * (cutPt (pos c i) g (pos c o) (pos c j) e - pos c o e) =
            s₀ * N * (pos c j e - pos c o e) := by
          intro e
          rw [hcut e]
          rw [hKdef, hMdef, tcl_crs, tcl_crs] at hs₀M
          rw [hKdef, hN, tcl_crs, tcl_crs]
          fin_cases e
          · show _ * (pos c i 0 + s₀ * (g 0 - pos c i 0) - pos c o 0) = _ * (pos c j 0 - pos c o 0)
            linear_combination (pos c i 0 - pos c o 0) * hs₀M
          · show _ * (pos c i 1 + s₀ * (g 1 - pos c i 1) - pos c o 1) = _ * (pos c j 1 - pos c o 1)
            linear_combination (pos c i 1 - pos c o 1) * hs₀M
        have hr : pos c o ∈ openSegment ℝ (pos c j) (cutPt (pos c i) g (pos c o) (pos c j)) := by
          refine tcl_seg_of (m := K * K / (K * (K - s₀ * N))) (div_pos hKK hD') ?_ fun e => ?_
          · rw [div_lt_one hD']
            have := mul_neg_of_pos_of_neg hs₀0 hKN
            linarith
          · have := hrel e
            have hKD : K * (K - s₀ * N) ≠ 0 := hD'.ne'
            rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hKD]
            linear_combination (-K) * this
        have hle := haim ((mem_ptsOf_seen h.inj).2 ⟨j, hji, hseen, rfl⟩) (fun e => hjo (h.inj e))
          (tcl_seg_of hs₀0 (by linarith) hcut) hr
        have hG : 0 < (pos c i 0 - g 0) ^ 2 + (pos c i 1 - g 1) ^ 2 := by
          rw [← br_dist_sq]
          have : 0 < dist (pos c i) g := dist_pos.2 fun e => hb (h.inj (hbg.trans e.symm))
          positivity
        have h1 := pow_le_pow_left₀ dist_nonneg hle 2
        rw [br_dist_sq, br_dist_sq, hcut 0, hcut 1, hW 0, hW 1] at h1
        have h2 : s ^ 2 * ((pos c i 0 - g 0) ^ 2 + (pos c i 1 - g 1) ^ 2) ≤
            s₀ ^ 2 * ((pos c i 0 - g 0) ^ 2 + (pos c i 1 - g 1) ^ 2) := by linarith
        have h3 := le_of_mul_le_mul_right h2 hG
        nlinarith
    have hge := tcl_half_ge hα
    have hl := tcl_half_lerp (r := pos c o) (p := pos c i) (q := pos c j) hd
    rw [hx, hl, tcl_half_left]
    have h1 := mul_le_mul_of_nonneg_left hge hν.le
    have h2 := mul_lt_mul_of_pos_left hνd hK2
    linarith

/-! ## The two obligations -/

/-- An `Off` robot after the round was `Off` and did not move. -/
theorem tcl_off (h : Inv c) {c' : Cfg k} (hs : Step c c') {l : Fin k} (hl : (c' l).2 = cOff) :
    (c l).2 = cOff ∧ pos c' l = pos c l := by
  rcases hs l with h1 | h1
  · exact ⟨by rw [← h1]; exact hl, by unfold pos; rw [h1]⟩
  · by_cases hc : Corner c l
    · by_cases h0 : (c l).2 = cOff
      · rw [h1, act_off_corner h hc h0] at hl
        exact absurd (show cRed = cOff from hl) (by decide)
      · exact absurd (h1 ▸ hl) (act_ne_off h h0)
    · rw [act_inner h hc] at h1
      exact ⟨by rw [← h1]; exact hl, by unfold pos; rw [h1]⟩

/-- At the `Off` robots `tclHalf` is not positive. -/
theorem tcl_half_off {i o : Fin k} {x : P} (hm : TclMove c i o x) (q : P) {l : Fin k}
    (hl : (c l).2 = cOff) : tclHalf (pos c o) (pos c i) q (pos c l) ≤ 0 := by
  obtain ⟨t, ht, he⟩ := hm.offs l hl
  have e0 : pos c l 0 = pos c i 0 + t * (pos c o 0 - pos c i 0) := by linarith [he 0]
  have e1 : pos c l 1 = pos c i 1 + t * (pos c o 1 - pos c i 1) := by linarith [he 1]
  have e : tclHalf (pos c o) (pos c i) q (pos c l) = -((t - 1) *
      (crs (pos c i - pos c o) (q - pos c o) ^ 2 * dist (pos c i) (pos c o))) := by
    simp only [tclHalf, tcl_crs, e0, e1]; ring
  rw [e]
  have : 0 ≤ (t - 1) * (crs (pos c i - pos c o) (q - pos c o) ^ 2 * dist (pos c i) (pos c o)) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- One `Green` robot moved, the other did not. -/
theorem tcl_apart_one (h : Inv c) {i j o l : Fin k} {x : P} (hm : TclMove c i o x)
    (hji : j ≠ i) (hj : (c j).2 = cGreen) (hl : (c l).2 = cOff) :
    pos c l ∉ openSegment ℝ x (pos c j) := by
  intro hseg
  obtain ⟨m, h0, h1, he⟩ := tcl_seg hseg
  have hcj : Corner c j := h.corner j (by rw [hj]; decide)
  have hjo : j ≠ o := by rintro rfl; rw [hm.off] at hj; exact absurd hj (by decide)
  by_cases hK : crs (pos c i - pos c o) (pos c j - pos c o) = 0
  · obtain ⟨σ, hσ, -⟩ := tcl_side h hm
    obtain ⟨t, -, ht⟩ := hm.offs l hl
    have a0 := ht 0
    have a1 := ht 1
    rw [he 0] at a0
    rw [he 1] at a1
    rw [tcl_crs] at hK
    have h2 : (1 - m) * (σ * crs (pos c o - pos c i) (x - pos c i)) = 0 := by
      rw [tcl_crs]
      linear_combination σ * (pos c o 0 - pos c i 0) * a1 - σ * (pos c o 1 - pos c i 1) * a0
        + σ * m * hK
    exact absurd h2 (mul_pos (by linarith) hσ).ne'
  · have a := mul_pos (sub_pos.2 h1) (tcl_half_move h hm hji hjo hcj hK)
    have hB : 0 < dist (pos c j) (pos c o) := dist_pos.2 fun e => hjo (h.inj e)
    have b : 0 < tclHalf (pos c o) (pos c i) (pos c j) (pos c j) := by
      rw [← tcl_half_symm, tcl_half_left]
      have : crs (pos c j - pos c o) (pos c i - pos c o) ≠ 0 := by
        rw [br_crs_swap]; exact neg_ne_zero.2 hK
      positivity
    have := tcl_half_off hm (pos c j) hl
    rw [tcl_half_lerp he] at this
    linarith [mul_pos h0 b]

/-- Both `Green` robots moved. -/
theorem tcl_apart_two (h : Inv c) {i j o o' l : Fin k} {x y : P} (hm : TclMove c i o x)
    (hm' : TclMove c j o' y) (hji : j ≠ i) (hci : (c i).2 ≠ cOff) (hcj : (c j).2 ≠ cOff)
    (hl : (c l).2 = cOff) : pos c l ∉ openSegment ℝ x y := by
  intro hseg
  obtain ⟨m, h0, h1, he⟩ := tcl_seg hseg
  have hjo : j ≠ o := fun e => hcj (e ▸ hm.off)
  have hio' : i ≠ o' := fun e => hci (e ▸ hm'.off)
  by_cases hb : o = o' ∧ crs (pos c i - pos c o) (pos c j - pos c o) ≠ 0
  · obtain ⟨rfl, hK⟩ := hb
    have a := mul_pos (sub_pos.2 h1) (tcl_half_move h hm hji hjo hm'.corner hK)
    have b := tcl_half_move h hm' hji.symm hio' hm.corner
      (by rw [br_crs_swap]; exact neg_ne_zero.2 hK)
    rw [tcl_half_symm] at b
    have := tcl_half_off hm (pos c j) hl
    rw [tcl_half_lerp he] at this
    linarith [mul_pos h0 b]
  -- all in line, with the `Off` robots between the two
  obtain ⟨ρ, hρ, κ, hr, hq⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ,
      (∀ e, pos c o' e - pos c j e = -ρ * (pos c o e - pos c i e)) ∧
      ∀ e, pos c j e - pos c i e = κ * (pos c o e - pos c i e) := by
    by_cases hoo : o = o'
    · subst hoo
      have hK : crs (pos c i - pos c o) (pos c j - pos c o) = 0 := by
        by_contra hK; exact hb ⟨rfl, hK⟩
      obtain ⟨α, β, hf⟩ := tcl_sep hm.corner
      obtain ⟨α', β', hf'⟩ := tcl_sep hm'.corner
      have hpar : crs (pos c o - pos c i) (pos c j - pos c i) = 0 := by
        rw [tcl_crs] at hK ⊢; linarith
      obtain ⟨t, ht, hte⟩ := tcl_par (hf o hm.ne) (hf j hji) hpar
      have ht1 : 1 < t := by
        by_contra hc
        push Not at hc
        have a1 := hf' o hm'.ne
        have a2 := hf' i hji.symm
        have e0 := hte 0
        have e1 := hte 1
        have a3 : 0 ≤ (1 - t) * (α' * (pos c i 0 - pos c j 0) + β' * (pos c i 1 - pos c j 1)) :=
          mul_nonneg (by linarith) a2.le
        have a4 := mul_pos ht a1
        have : t * (α' * (pos c o 0 - pos c j 0) + β' * (pos c o 1 - pos c j 1)) =
            -((1 - t) * (α' * (pos c i 0 - pos c j 0) + β' * (pos c i 1 - pos c j 1))) := by
          linear_combination (-α') * e0 - β' * e1
        linarith
      exact ⟨t - 1, by linarith, t, fun e => by linear_combination -(hte e), hte⟩
    · obtain ⟨t, ht, hte⟩ := hm.offs o' hm'.off
      obtain ⟨t', ht', hte'⟩ := hm'.offs o hm.off
      have n1 : 1 < t := lt_of_le_of_ne ht fun e => hoo (h.inj (pt_ext
        (by have := hte 0; rw [← e] at this; linarith)
        (by have := hte 1; rw [← e] at this; linarith)))
      have n2 : 1 < t' := lt_of_le_of_ne ht' fun e => hoo (h.inj (pt_ext
        (by have := hte' 0; rw [← e] at this; linarith)
        (by have := hte' 1; rw [← e] at this; linarith)))
      have p2 : 0 < t' - 1 := by linarith
      have hr : ∀ e, pos c o' e - pos c j e =
          -((t - 1) / (t' - 1)) * (pos c o e - pos c i e) := by
        intro e
        rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff p2.ne']
        linear_combination (-1 : ℝ) * hte' e - hte e
      exact ⟨_, div_pos (by linarith) p2, t + (t - 1) / (t' - 1), hr, fun e => by
        linear_combination hte e - hr e⟩
  obtain ⟨t, -, ht⟩ := hm.offs l hl
  -- the side of `x`, `y` with respect to the line
  have hyq : crs (pos c o' - pos c j) (y - pos c j) =
      -ρ * crs (pos c o - pos c i) (y - pos c i) := by
    rw [tcl_crs, tcl_crs, hr 0, hr 1]
    linear_combination (ρ * (pos c o 0 - pos c i 0)) * hq 1 - (ρ * (pos c o 1 - pos c i 1)) * hq 0
  have hzq : ∀ z : P, crs (pos c o' - pos c j) (z - pos c j) =
      -ρ * crs (pos c o - pos c i) (z - pos c i) := by
    intro z
    rw [tcl_crs, tcl_crs, hr 0, hr 1]
    linear_combination (ρ * (pos c o 0 - pos c i 0)) * hq 1 - (ρ * (pos c o 1 - pos c i 1)) * hq 0
  have hsum : (1 - m) * crs (pos c o - pos c i) (x - pos c i) +
      m * crs (pos c o - pos c i) (y - pos c i) = 0 := by
    have a0 := ht 0
    have a1 := ht 1
    rw [he 0] at a0
    rw [he 1] at a1
    rw [tcl_crs, tcl_crs]
    linear_combination (pos c o 0 - pos c i 0) * a1 - (pos c o 1 - pos c i 1) * a0
  set gx := crs (pos c o - pos c i) (x - pos c i) with hgx
  set gy := crs (pos c o - pos c i) (y - pos c i) with hgy
  have h1' : 0 < 1 - m := by linarith
  obtain ⟨σ, hσ, hσ'⟩ := tcl_side h hm
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := tcl_side h hm'
  rw [← hgx] at hσ
  rw [hyq] at hσ₂
  -- one side for both: the sum cannot vanish
  have key : ∀ θ : ℝ, 0 ≤ θ * gx → 0 ≤ θ * gy → (0 < θ * gx ∨ 0 < θ * gy) → False := by
    intro θ a b hab
    have e : (1 - m) * (θ * gx) + m * (θ * gy) = 0 := by linear_combination θ * hsum
    rcases hab with hab | hab
    · linarith [mul_pos h1' hab, mul_nonneg h0.le b]
    · linarith [mul_nonneg h1'.le a, mul_pos h0 hab]
  rcases hσ' with hh | hlex
  · exact key σ hσ.le (tcl_hull h hm' hh) (Or.inl hσ)
  rcases hσ₂' with hh | hlex₂
  · have h2 := tcl_hull h hm (u := pos c o' - pos c j) (v := pos c j) hh
    rw [hzq x] at h2
    refine key (-σ₂) ?_ ?_ (Or.inr ?_)
    · refine nonneg_of_mul_nonneg_right (a := ρ) ?_ hρ
      linarith
    · refine nonneg_of_mul_nonneg_right (a := ρ) ?_ hρ
      linarith
    · refine (mul_pos_iff_of_pos_left hρ).1 ?_
      linarith
  have r0 := hr 0
  have r1 := hr 1
  have hne : ¬ (pos c o 0 = pos c i 0 ∧ pos c o 1 = pos c i 1) := fun e =>
    hm.ne (h.inj (pt_ext e.1 e.2))
  have hgy' : 0 < ρ * -(σ₂ * gy) := by linarith
  have hgy2 := (mul_pos_iff_of_pos_left hρ).1 hgy'
  rcases hlex with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hlex₂ with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
  · rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
    · nlinarith
    · nlinarith
    · rw [hx] at r0; linarith
    · nlinarith
  · exact key (-1) hσ.le (by linarith) (Or.inl hσ)
  · exact key 1 hσ.le (by linarith) (Or.inl hσ)
  · unfold LexLt at hx hy
    push Not at hx hy
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    have z0 : pos c o 0 = pos c i 0 := by
      by_contra hc
      have : 0 < pos c o 0 - pos c i 0 := sub_pos.2 (lt_of_le_of_ne x1 (Ne.symm hc))
      nlinarith [mul_pos hρ this]
    rw [z0, sub_self, mul_zero] at r0
    have a := x2 z0
    have b := y2 (by linarith)
    refine hne ⟨z0, ?_⟩
    by_contra hc
    have : 0 < pos c o 1 - pos c i 1 := sub_pos.2 (lt_of_le_of_ne a (Ne.symm hc))
    nlinarith [mul_pos hρ this]

end Robots

/-- **O4 of #6921**: `Green` robots stay clear of the lines through two `Off` robots. -/
theorem clear_step : ClearStep := by
  intro k c c' h hs i a b hi ha hb hab
  obtain ⟨ha0, hap⟩ := tcl_off h hs ha
  obtain ⟨hb0, hbp⟩ := tcl_off h hs hb
  rw [hap, hbp]
  rcases tcl_green h hs hi ha0 with ⟨hg, hp⟩ | ⟨-, o, hm⟩
  · rw [hp]
    exact h.clear i a b hg ha0 hb0 hab
  · obtain ⟨σ, hσ, -⟩ := tcl_side h hm
    obtain ⟨t, -, ht⟩ := hm.offs a ha0
    obtain ⟨t', -, ht'⟩ := hm.offs b hb0
    intro h0
    have hne : t' - t ≠ 0 := by
      intro e
      have e' : t' = t := by linarith
      rw [e'] at ht'
      exact hab (h.inj (pt_ext (by linarith [ht 0, ht' 0]) (by linarith [ht 1, ht' 1])))
    have a0 : pos c a 0 = pos c i 0 + t * (pos c o 0 - pos c i 0) := by linarith [ht 0]
    have a1 : pos c a 1 = pos c i 1 + t * (pos c o 1 - pos c i 1) := by linarith [ht 1]
    have b0 : pos c b 0 = pos c i 0 + t' * (pos c o 0 - pos c i 0) := by linarith [ht' 0]
    have b1 : pos c b 1 = pos c i 1 + t' * (pos c o 1 - pos c i 1) := by linarith [ht' 1]
    have h2 : (t' - t) * crs (pos c o - pos c i) (pos c' i - pos c i) = 0 := by
      rw [tcl_crs, a0, a1, b0, b1] at h0
      rw [tcl_crs]
      linear_combination h0
    rw [(mul_eq_zero.1 h2).resolve_left hne, mul_zero] at hσ
    exact lt_irrefl _ hσ

/-- **O5 of #6921** (after Lemma 5.4, p. 45): no `Off` robot gets between two `Green` robots. -/
theorem apart_step : ApartStep := by
  intro k c c' h hs i j l hi hj hl
  obtain ⟨hl0, hlp⟩ := tcl_off h hs hl
  rw [hlp]
  have hcol : ∀ {i o : Fin k} {x : P}, TclMove c i o x → (c' i).2 = cGreen → (c i).2 ≠ cOff := by
    intro i o x hm hg h0
    rcases hs i with h1 | h1
    · rw [h1, h0] at hg; exact absurd hg (by decide)
    · rw [h1, act_off_corner h hm.corner h0] at hg
      exact absurd (show cRed = cGreen from hg) (by decide)
  rcases tcl_green h hs hi hl0 with ⟨gi, pi⟩ | ⟨ni, o, hm⟩ <;>
    rcases tcl_green h hs hj hl0 with ⟨gj, pj⟩ | ⟨nj, o', hm'⟩
  · rw [pi, pj]
    exact h.apart i j l gi gj hl0
  · rw [pi, openSegment_symm]
    exact tcl_apart_one h hm' (fun e => nj (e ▸ gi)) gi hl0
  · rw [pj]
    exact tcl_apart_one h hm (fun e => ni (e ▸ gj)) gj hl0
  · by_cases hij : j = i
    · subst hij
      intro hseg
      rw [openSegment_same, Set.mem_singleton_iff] at hseg
      obtain ⟨σ, hσ, -⟩ := tcl_side h hm
      obtain ⟨t, -, ht⟩ := hm.offs l hl0
      rw [← hseg, tcl_crs, ht 0, ht 1] at hσ
      have : σ * ((pos c o 0 - pos c j 0) * (t * (pos c o 1 - pos c j 1)) -
        (pos c o 1 - pos c j 1) * (t * (pos c o 0 - pos c j 0))) = 0 := by ring
      rw [this] at hσ
      exact lt_irrefl _ hσ
    · exact tcl_apart_two h hm hm' hij (hcol hm hi) (hcol hm' hj) hl0

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
