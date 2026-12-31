module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.ProgramTwo
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# Mutual visibility, variant `crash`: corners stay corners under the repaired program (O3)

Hub task #6940, obligation O3 of the design #6921.  This is about **our own repaired program**
`alProgramTwo` and **our own invariant** `Inv` (`ProgramTwo.lean`), not about the program printed in
[Aljohani2018Faults].  The statement plays the part of Lemma 5.3 (p. 44), which fails for the printed
tie rule (finding F3 in the notes of #6921, exact arithmetic, not Lean).  No survey row is booked.

**The argument.**  Let `p` be a corner with hull neighbours `a` and `b`, `D` the area of `a - p` and
`b - p`, and `X`, `Y` the coordinates of a point in the frame `p, a, b`, scaled by `D`.  Every robot
has `X, Y >= 0`.  Every move of the rule ends at `p + α (a - p) + β (b - p)` with `0 <= α <= 1/4`,
`0 <= β < 1/2` and `α + β <= 1/2`.  Any other corner has `X + Y >= D`, so after its own move, whatever
its neighbours are, it has `X + Y > D/2`.  A robot that is no corner stays.
* A turn ends on the edge `p a` (or `p b`).  Every other robot is afterwards strictly inside the line
  of that edge, or on it and beyond the new point.
* After any other move the new point is the unique first point in the order `(X + Y, X)`.  For the
  move onto the corner line segment this uses that ties go to the robot nearest to `z`.
So the new point is not in the hull of the others.  Hence the old corners, at least three, are corners
after the round, and three strict corners are not on a line.

| source | Lean name | status |
|---|---|---|
| hull neighbours of a corner (ours) | `TwoCorner.exists_nb` | PROVED (hypotheses: `Inv c`, `Corner c i`) |
| the form of every move of a corner (ours) | `TwoCorner.act_form` | PROVED (hypotheses: `Inv c`, `Corner c i`) |
| a corner stays a corner, any set of robots acting (after Lemma 5.3, p. 44) | `TwoCorner.corner_keeps` | PROVED (hypotheses: `Inv c`, `Step c c'`, `Corner c i`) |
| the robots do not become collinear (ours) | `TwoCorner.nonflat_keeps` | PROVED (hypotheses: `Inv c`, `Step c c'`) |
| O3 of #6921, our program and invariant | `corner_step : CornerStep` | PROVED (no hypothesis besides those in `CornerStep`: `Inv c`, `Step c c'`) |
| Lemma 5.3, p. 44, for the printed algorithm | — | NOT STATED (see finding F3 of #6921) |
| Theorem 1.1, p. 33 (the survey row) | — | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

namespace TwoCorner

variable {k : ℕ} {c c' : Cfg k}

/-- `argminOn` over a nonempty set is a member with the least value. -/
theorem argminOn_spec {α : Type} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (d : α) :
    argminOn s f d ∈ s ∧ ∀ z ∈ s, f (argminOn s f d) ≤ f z := by
  unfold argminOn
  rw [dite_eq_left hs]
  exact Classical.choose_spec (Finset.exists_min_image s f hs)

/-- A strict corner has a line through it with all other robots strictly on one side. -/
theorem corner_functional {i : Fin k} (hi : Corner c i) :
    ∃ s t : ℝ, ∀ j, j ≠ i → s * (pos c j 0 - pos c i 0) + t * (pos c j 1 - pos c i 1) < 0 := by
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (pos c '' {j | j ≠ i}))
    (((Set.toFinite _).image _).isCompact_convexHull (𝕜 := ℝ)).isClosed hi
  have hf : ∀ v : P, f v = f (pt 1 0) * v 0 + f (pt 0 1) * v 1 := by
    intro v
    have hv : v = v 0 • pt 1 0 + v 1 • pt 0 1 := by apply pt_ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨f (pt 1 0), f (pt 0 1), fun j hj => ?_⟩
  have h1 := hfu _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  have h2 := h1.trans hux
  rw [hf, hf (pos c i)] at h2
  linarith

/-- The robots `a` (counterclockwise) and `b` (clockwise) are the hull neighbours of `i`: in the
frame `p, a, b` all coordinates are nonnegative, and the edges `p a`, `p b` hold no other robot. -/
structure Nb (c : Cfg k) (i a b : Fin k) : Prop where
  area : 0 < crs (pos c a - pos c i) (pos c b - pos c i)
  left : ∀ j, 0 ≤ crs (pos c a - pos c i) (pos c j - pos c i)
  right : ∀ j, 0 ≤ crs (pos c j - pos c i) (pos c b - pos c i)
  nearL : ∀ j, j ≠ i → crs (pos c a - pos c i) (pos c j - pos c i) = 0 →
    crs (pos c a - pos c i) (pos c b - pos c i) ≤ crs (pos c j - pos c i) (pos c b - pos c i)
  nearR : ∀ j, j ≠ i → crs (pos c j - pos c i) (pos c b - pos c i) = 0 →
    crs (pos c a - pos c i) (pos c b - pos c i) ≤ crs (pos c a - pos c i) (pos c j - pos c i)

theorem crs_smul_left (r : ℝ) (u v : P) : crs (r • u) v = r * crs u v := by
  simp [crs]; ring

theorem crs_smul_right (r : ℝ) (u v : P) : crs u (r • v) = r * crs u v := by
  simp [crs]; ring

theorem crs_swap (u v : P) : crs u v = -crs v u := by
  simp [crs]; ring

/-- Two parallel vectors on the same side of a line are positive multiples of each other. -/
theorem parallel {s t : ℝ} {u v : P} (hu : s * u 0 + t * u 1 < 0) (hv : s * v 0 + t * v 1 < 0)
    (h : crs u v = 0) : ∃ ν : ℝ, 0 < ν ∧ v = ν • u := by
  refine ⟨(s * v 0 + t * v 1) / (s * u 0 + t * u 1), div_pos_of_neg_of_neg hv hu, ?_⟩
  unfold crs at h
  apply pt_ext
  · rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu.ne]
    linear_combination (-t) * h
  · rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu.ne]
    linear_combination s * h

/-- One hull neighbour of a corner, for the orientation `σ = 1` (counterclockwise) or `σ = -1`
(clockwise). -/
theorem side_nb (h : Inv c) {i : Fin k} (hi : Corner c i) {o : Fin k} (ho : o ≠ i) (σ : ℝ)
    (s : Finset P) (hs : ∀ q, q ∈ s ↔ q ∈ ptsOf (seen c i) ∧
      ∀ z ∈ ptsOf (seen c i), 0 ≤ σ * crs (q - pos c i) (z - pos c i)) :
    ∃ a, a ≠ i ∧ argminOn s (fun q => dist (pos c i) q) (pos c i) = pos c a ∧
      (∀ j, 0 ≤ σ * crs (pos c a - pos c i) (pos c j - pos c i)) ∧
      ∀ j, j ≠ i → crs (pos c a - pos c i) (pos c j - pos c i) = 0 →
        ∃ ν : ℝ, 1 ≤ ν ∧ pos c j - pos c i = ν • (pos c a - pos c i) := by
  classical
  obtain ⟨x, y, hf⟩ := corner_functional hi
  set p := pos c i with hp
  have hfs : ∀ z ∈ ptsOf (seen c i), x * (z - p) 0 + y * (z - p) 1 < 0 := by
    intro z hz
    obtain ⟨j, hj, -, rfl⟩ := (mem_ptsOf_seen h.inj).1 hz
    simpa using hf j hj
  have hK : 0 < x * x + y * y := by
    have h1 := hf o ho
    by_contra h2
    have h3 : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have h4 : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    rw [h3, h4] at h1
    simp at h1
  have hne : (ptsOf (seen c i)).Nonempty := by
    obtain ⟨j', hj', hsj, -⟩ := Shared.seen_first_common k (pos c) h.inj i o ho
    exact ⟨_, (mem_ptsOf_seen h.inj).2 ⟨j', hj', hsj, rfl⟩⟩
  -- the extreme slope
  have hsne : s.Nonempty := by
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (ptsOf (seen c i))
      (fun z => σ * ((x * (z - p) 1 - y * (z - p) 0) / (x * (z - p) 0 + y * (z - p) 1))) hne
    refine ⟨q, (hs q).2 ⟨hq, fun z hz => ?_⟩⟩
    have h1 := hmin z hz
    have hq0 := hfs q hq
    have hz0 := hfs z hz
    simp only at h1
    have e : σ * crs (q - p) (z - p) * (x * x + y * y) =
        (σ * ((x * (z - p) 1 - y * (z - p) 0) / (x * (z - p) 0 + y * (z - p) 1)) -
          σ * ((x * (q - p) 1 - y * (q - p) 0) / (x * (q - p) 0 + y * (q - p) 1))) *
        ((x * (q - p) 0 + y * (q - p) 1) * (x * (z - p) 0 + y * (z - p) 1)) := by
      have gen : ∀ A B u v : ℝ, u ≠ 0 → v ≠ 0 →
          (σ * (B / v) - σ * (A / u)) * (u * v) = σ * (B * u - A * v) := by
        intro A B u v hu hv
        field_simp
      rw [gen _ _ _ _ hq0.ne hz0.ne]
      unfold crs
      ring
    have h2 : 0 ≤ σ * crs (q - p) (z - p) * (x * x + y * y) := by
      rw [e]
      exact mul_nonneg (sub_nonneg.2 h1) (mul_pos_of_neg_of_neg hq0 hz0).le
    exact nonneg_of_mul_nonneg_left h2 hK
  obtain ⟨hm, hle⟩ := argminOn_spec hsne (fun q => dist p q) p
  obtain ⟨hm1, hm2⟩ := (hs _).1 hm
  obtain ⟨a, hai, -, hae⟩ := (mem_ptsOf_seen h.inj).1 hm1
  rw [← hae] at hle hm2
  have hall : ∀ j, 0 ≤ σ * crs (pos c a - p) (pos c j - p) := by
    intro j
    by_cases hj : j = i
    · rw [hj, ← hp, sub_self]; simp [crs]
    · obtain ⟨j', hj', hsj, μ, hμ, -, he⟩ := Shared.seen_first_common k (pos c) h.inj i j hj
      have h1 := hm2 _ ((mem_ptsOf_seen h.inj).2 ⟨j', hj', hsj, rfl⟩)
      rw [← hp] at he
      rw [he, crs_smul_right] at h1
      exact nonneg_of_mul_nonneg_right (show 0 ≤ μ * (σ * crs (pos c a - p) (pos c j - p)) by
        linarith) hμ
  refine ⟨a, hai, hae.symm, hall, fun j hj h0 => ?_⟩
  obtain ⟨j', hj', hsj, μ, hμ, hμ1, he⟩ := Shared.seen_first_common k (pos c) h.inj i j hj
  rw [← hp] at he
  have fa : x * (pos c a - p) 0 + y * (pos c a - p) 1 < 0 := by simpa using hf a hai
  have fj : x * (pos c j - p) 0 + y * (pos c j - p) 1 < 0 := by simpa using hf j hj
  obtain ⟨ν, hν, hνe⟩ := parallel fa fj h0
  refine ⟨ν, ?_, hνe⟩
  have hj's : pos c j' ∈ s := by
    refine (hs _).2 ⟨(mem_ptsOf_seen h.inj).2 ⟨j', hj', hsj, rfl⟩, fun z hz => ?_⟩
    rw [he, hνe, smul_smul, crs_smul_left]
    have := hm2 z hz
    have h3 := mul_nonneg (mul_pos hμ hν).le this
    linarith
  have h2 := hle _ hj's
  simp only [dist_eq_norm] at h2
  rw [← norm_neg (p - pos c j'), neg_sub, he, hνe, smul_smul, norm_smul,
    ← norm_neg (p - pos c a), neg_sub, Real.norm_of_nonneg (mul_pos hμ hν).le] at h2
  have h3 : 0 < ‖pos c a - p‖ := norm_pos_iff.2 fun e => by rw [e] at fa; simp at fa
  have h4 : 1 ≤ μ * ν := by
    by_contra h5
    push Not at h5
    nlinarith
  nlinarith

/-- **The hull neighbours of a corner**, as the rule computes them. -/
theorem exists_nb (h : Inv c) {i : Fin k} (hi : Corner c i) :
    ∃ a b, ccwNb (pos c i) (ptsOf (seen c i)) = pos c a ∧
      cwNb (pos c i) (ptsOf (seen c i)) = pos c b ∧ Nb c i a b := by
  classical
  have hex : ∃ o, o ≠ i := by
    by_contra hall
    push Not at hall
    refine h.nonflat ((collinear_singleton ℝ (pos c i)).subset ?_)
    rintro _ ⟨j, rfl⟩
    rw [hall j]; rfl
  obtain ⟨o, ho⟩ := hex
  obtain ⟨a, hai, hae, ha, ha'⟩ := side_nb h hi ho 1
    ((ptsOf (seen c i)).filter fun q => ∀ z ∈ ptsOf (seen c i),
      0 ≤ crs (q - pos c i) (z - pos c i)) (fun q => by simp only [Finset.mem_filter, one_mul])
  obtain ⟨b, hbi, hbe, hb, hb'⟩ := side_nb h hi ho (-1)
    ((ptsOf (seen c i)).filter fun q => ∀ z ∈ ptsOf (seen c i),
      crs (q - pos c i) (z - pos c i) ≤ 0) (fun q => by
        simp only [Finset.mem_filter, neg_mul, one_mul, Left.nonneg_neg_iff])
  have hL : ∀ j, 0 ≤ crs (pos c a - pos c i) (pos c j - pos c i) := fun j => by
    have := ha j; linarith
  have hR : ∀ j, 0 ≤ crs (pos c j - pos c i) (pos c b - pos c i) := fun j => by
    have := hb j; rw [crs_swap]; linarith
  have hD : 0 < crs (pos c a - pos c i) (pos c b - pos c i) := by
    refine lt_of_le_of_ne (hL b) fun h0 => h.nonflat ?_
    obtain ⟨ν, hν, he⟩ := ha' b hbi h0.symm
    rw [collinear_iff_of_mem (p₀ := pos c i) (Set.mem_range_self i)]
    refine ⟨pos c a - pos c i, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · exact ⟨0, by rw [hj]; simp⟩
    · have h1 := hR j
      rw [he, crs_smul_right] at h1
      have h2 := hL j
      rw [crs_swap] at h2
      obtain ⟨r, -, hr⟩ := ha' j hj (by
        rw [crs_swap]
        have : 0 ≤ crs (pos c j - pos c i) (pos c a - pos c i) :=
          nonneg_of_mul_nonneg_right h1 (by linarith)
        linarith)
      exact ⟨r, by rw [← hr]; simp⟩
  refine ⟨a, b, ?_, ?_, hD, hL, hR, fun j hj h0 => ?_, fun j hj h0 => ?_⟩
  · rw [← hae]; unfold ccwNb; congr!
  · rw [← hbe]; unfold cwNb; congr!
  · obtain ⟨ν, hν, he⟩ := ha' j hj h0
    rw [he, crs_smul_left]
    nlinarith
  · obtain ⟨ν, hν, he⟩ := hb' j hj (by rw [crs_swap, h0, neg_zero])
    rw [he, crs_smul_right]
    nlinarith

/-- The coordinates in the frame `p, a, b` (Cramer's rule). -/
theorem frame_eq (p a b q : P) :
    crs (a - p) (b - p) • (q - p) =
      crs (q - p) (b - p) • (a - p) + crs (a - p) (q - p) • (b - p) := by
  apply pt_ext <;> simp [crs] <;> ring

/-- A robot other than the corner has a positive coordinate sum. -/
theorem Nb.sum_pos {i a b : Fin k} (n : Nb c i a b) (h : Inv c) {j : Fin k} (hj : j ≠ i) :
    0 < crs (pos c j - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (pos c j - pos c i) := by
  have hX := n.right j
  have hY := n.left j
  refine lt_of_le_of_ne (by linarith) fun h0 => hj (h.inj ?_)
  have e := frame_eq (pos c i) (pos c a) (pos c b) (pos c j)
  rw [show crs (pos c j - pos c i) (pos c b - pos c i) = 0 by linarith,
    show crs (pos c a - pos c i) (pos c j - pos c i) = 0 by linarith, zero_smul, zero_smul,
    add_zero] at e
  exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left n.area.ne')

/-- Another strict corner is not in the triangle of a corner and its neighbours. -/
theorem Nb.corner_far {i a b : Fin k} (n : Nb c i a b) {j : Fin k} (hj : j ≠ i)
    (hc : Corner c j) :
    crs (pos c a - pos c i) (pos c b - pos c i) ≤
      crs (pos c j - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (pos c j - pos c i) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, y, hf⟩ := corner_functional hc
  have hX := n.right j
  have hY := n.left j
  have hself : ∀ u : P, crs u u = 0 := fun u => by unfold crs; ring
  have haj : a ≠ j := by
    rintro rfl
    rw [hself] at hlt; linarith
  have hbj : b ≠ j := by
    rintro rfl
    rw [hself] at hlt; linarith
  have h1 := hf i hj.symm
  have h2 := hf a haj
  have h3 := hf b hbj
  have e := frame_eq (pos c i) (pos c a) (pos c b) (pos c j)
  have e0 := congrArg (fun v : P => v 0) e
  have e1 := congrArg (fun v : P => v 1) e
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
  set D := crs (pos c a - pos c i) (pos c b - pos c i)
  set X := crs (pos c j - pos c i) (pos c b - pos c i)
  set Y := crs (pos c a - pos c i) (pos c j - pos c i)
  have k1 := mul_neg_of_pos_of_neg (show 0 < D - X - Y by linarith) h1
  have k2 := mul_nonpos_of_nonneg_of_nonpos hX h2.le
  have k3 := mul_nonpos_of_nonneg_of_nonpos hY h3.le
  have k4 : (D - X - Y) * (x * (pos c i 0 - pos c j 0) + y * (pos c i 1 - pos c j 1)) +
      X * (x * (pos c a 0 - pos c j 0) + y * (pos c a 1 - pos c j 1)) +
      Y * (x * (pos c b 0 - pos c j 0) + y * (pos c b 1 - pos c j 1)) = 0 := by
    linear_combination (-x) * e0 - y * e1
  linarith

/-- On the ray to a robot that is no corner the corner sees an `Off` robot, not farther away. -/
theorem first_off (h : Inv c) {i j : Fin k} (hj : j ≠ i) (hn : ¬ Corner c j) :
    ∃ r, r ≠ i ∧ pos c r ∈ offsOf (seen c i) ∧
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ pos c r - pos c i = μ • (pos c j - pos c i) := by
  classical
  obtain ⟨r, hr, hs, μ, hμ, hμ1, he⟩ := Shared.seen_first_common k (pos c) h.inj i j hj
  refine ⟨r, hr, ?_, μ, hμ, hμ1, he⟩
  have hoff : (c r).2 = cOff := by
    by_contra h0
    have hc := h.corner r h0
    have hrj : j ≠ r := fun e => hn (e ▸ hc)
    refine hc (segment_subset_convexHull (𝕜 := ℝ) (Set.mem_image_of_mem _ hr.symm)
      (Set.mem_image_of_mem _ hrj) ⟨1 - μ, μ, by linarith, hμ.le, by ring, ?_⟩)
    rw [← sub_add_cancel (pos c r) (pos c i), he]
    module
  simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c r, ⟨⟨⟨r, hs, rfl⟩, fun e => hr (h.inj e)⟩, hoff⟩, rfl⟩

/-- The three kinds of a move of `i` to `p + α (a - p) + β (b - p)`: first in the order
`(X + Y, X)` before the robots that are no corners; on the edge `p a`; on the edge `p b`. -/
def Kind (c : Cfg k) (i a b : Fin k) (α β : ℝ) : Prop :=
  (∀ j, j ≠ i → ¬ Corner c j →
    (α + β) * crs (pos c a - pos c i) (pos c b - pos c i) <
        crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i) ∨
      (α + β) * crs (pos c a - pos c i) (pos c b - pos c i) =
        crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i) ∧
      α * crs (pos c a - pos c i) (pos c b - pos c i) <
        crs (pos c j - pos c i) (pos c b - pos c i)) ∨
  β = 0 ∨ (α = 0 ∧ β ≤ 1 / 4)

/-- The point `q` is where a corner may go. -/
def Goes (c : Cfg k) (i : Fin k) (q : P) : Prop :=
  ∃ a b, ∃ α β : ℝ, Nb c i a b ∧ 0 ≤ α ∧ α ≤ 1 / 4 ∧ 0 ≤ β ∧ β < 1 / 2 ∧ α + β ≤ 1 / 2 ∧
    q = pos c i + α • (pos c a - pos c i) + β • (pos c b - pos c i) ∧ Kind c i a b α β

theorem goes_stay (h : Inv c) {i : Fin k} (hi : Corner c i) : Goes c i (pos c i) := by
  obtain ⟨a, b, -, -, n⟩ := exists_nb h hi
  refine ⟨a, b, 0, 0, n, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, by simp,
    Or.inl fun j hj _ => Or.inl ?_⟩
  rw [add_zero, zero_mul]
  exact n.sum_pos h hj

/-- The aim of a turn is on the edge. -/
theorem turnAim_mem (p e r : P) (pts : Finset P) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ turnAim p e r pts = p + t • (e - p) := by
  classical
  have hm := (argminOn_spec (s := insert e ((pts.filter fun q => q ≠ r ∧
    cutPt p e r q ∈ openSegment ℝ p e ∧ r ∈ openSegment ℝ q (cutPt p e r q)).image
      (cutPt p e r))) ⟨e, Finset.mem_insert_self _ _⟩ (fun w => dist p w) e).1
  have hT : turnAim p e r pts ∈ insert e ((pts.filter fun q => q ≠ r ∧
      cutPt p e r q ∈ openSegment ℝ p e ∧ r ∈ openSegment ℝ q (cutPt p e r q)).image
        (cutPt p e r)) := by
    unfold turnAim; convert hm
  rcases Finset.mem_insert.1 hT with h1 | h1
  · exact ⟨1, zero_le_one, le_rfl, by rw [h1]; simp⟩
  · obtain ⟨q, hq, he⟩ := Finset.mem_image.1 h1
    obtain ⟨u, v, hu, hv, huv, hw⟩ := (Finset.mem_filter.1 hq).2.2.1
    refine ⟨v, hv.le, by linarith, ?_⟩
    rw [← he, ← hw, show u = 1 - v by linarith]
    module

/-- A turn is at most a quarter of the edge. -/
theorem turnDest_mem (p e r : P) (pts : Finset P) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 4 ∧ turnDest p e r pts = p + t • (e - p) := by
  obtain ⟨t, ht0, ht1, he⟩ := turnAim_mem p e r pts
  have hl : ∀ v : P, 0 ≤ l1 v := fun v => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 := hl (p - r)
  have h2 := hl (turnAim p e r pts - r)
  set w := l1 (p - r) / (4 * (l1 (p - r) + l1 (turnAim p e r pts - r))) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 4 := by
    rw [hw]
    refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
    linarith
  refine ⟨w * t, mul_nonneg hw0 ht0, by nlinarith, ?_⟩
  unfold turnDest
  rw [← hw, he]
  module

/-- The height of a robot below the corner is its coordinate sum. -/
theorem Nb.ht_eq {i a b : Fin k} (n : Nb c i a b) (j : Fin k) :
    ht (pos c i) (pos c a) (pos c b) (pos c j) =
      crs (pos c j - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (pos c j - pos c i) := by
  have e : crs (pos c b - pos c a) (pos c j - pos c i) =
      -(crs (pos c j - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (pos c j - pos c i)) := by
    simp [crs]; ring
  unfold ht
  rw [e, abs_neg, abs_of_nonneg (add_nonneg (n.right j) (n.left j))]

theorem mem_offs_index {i : Fin k} {x : P} (hx : x ∈ offsOf (seen c i)) :
    ∃ j, j ≠ i ∧ pos c j = x := by
  classical
  simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨q, ⟨⟨⟨j, -, rfl⟩, hne⟩, -⟩, rfl⟩ := hx
  exact ⟨j, fun e => hne (by rw [e]; rfl), rfl⟩

/-- **The move onto the corner line segment.** -/
theorem goes_cls (h : Inv c) {i a b : Fin k} (n : Nb c i a b)
    (hne : (offsOf (seen c i)).Nonempty)
    (hcl : ClsCase (pos c i) (pos c a) (pos c b) (offsOf (seen c i))) :
    Goes c i (clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i))) := by
  classical
  have hself : ∀ u : P, crs u u = 0 := fun u => by unfold crs; ring
  have hb := n.ht_eq b
  rw [hself, zero_add] at hb
  obtain ⟨hq0, hmin⟩ := argminOn_spec hne (ht (pos c i) (pos c a) (pos c b)) (pos c i)
  change ∀ z ∈ _, offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) ≤ _ at hmin
  unfold ClsCase at hcl
  rw [hb] at hcl
  have hD := n.area
  have hfne : ((offsOf (seen c i)).filter fun q => ht (pos c i) (pos c a) (pos c b) q =
      offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i))).Nonempty :=
    ⟨_, Finset.mem_filter.2 ⟨hq0, rfl⟩⟩
  obtain ⟨hm, hle⟩ := argminOn_spec hfne
    (fun q => dist q (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))) (pos c i)
  have hdest : clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) =
      midpoint ℝ (argminOn ((offsOf (seen c i)).filter fun q =>
        ht (pos c i) (pos c a) (pos c b) q =
          offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))
        (fun q => dist q (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))) (pos c i))
        (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i))) := by
    unfold clsDest; congr!
  rw [hdest]
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  obtain ⟨q, hqi, hqe⟩ := mem_offs_index hm1
  rw [← hqe] at hle hm2 ⊢
  set H := offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) with hH
  have hz : clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) =
      pos c i + (H / crs (pos c a - pos c i) (pos c b - pos c i)) • (pos c b - pos c i) := by
    unfold clsEnd; rw [hb]
  rw [hz] at hle ⊢
  rw [n.ht_eq q] at hm2
  have hfr := fun j => frame_eq (pos c i) (pos c a) (pos c b) (pos c j)
  have hXq := n.right q
  have hYq := n.left q
  have hR := n.nearR q hqi
  set D := crs (pos c a - pos c i) (pos c b - pos c i) with hDdef
  -- a robot at height `H`, relative to the end `z` of the segment
  have hrel : ∀ j, crs (pos c j - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (pos c j - pos c i) = H →
      pos c j - (pos c i + (H / D) • (pos c b - pos c i)) =
        (crs (pos c j - pos c i) (pos c b - pos c i) / D) • (pos c a - pos c b) := by
    intro j hj
    have e1 : pos c j - pos c i = (crs (pos c j - pos c i) (pos c b - pos c i) / D) •
        (pos c a - pos c i) + (crs (pos c a - pos c i) (pos c j - pos c i) / D) •
        (pos c b - pos c i) := by
      have e2 := congrArg (fun v => D⁻¹ • v) (hfr j)
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hD.ne', one_smul] at e2
      rw [div_eq_inv_mul, div_eq_inv_mul]
      exact e2
    generalize crs (pos c j - pos c i) (pos c b - pos c i) = x at hj e1 ⊢
    generalize crs (pos c a - pos c i) (pos c j - pos c i) = y at hj e1
    rw [← sub_sub, e1, ← hj, add_div]
    module
  set X := crs (pos c q - pos c i) (pos c b - pos c i) with hXdef
  have hXpos : 0 < X := by
    refine lt_of_le_of_ne hXq fun h0 => ?_
    have := hR h0.symm
    linarith
  have hab : 0 < ‖pos c a - pos c b‖ := norm_pos_iff.2 fun e => by
    rw [sub_eq_zero.1 e, hself] at hDdef
    linarith
  have hqz := hrel q hm2
  refine ⟨a, b, X / (2 * D), H / D - X / (2 * D), n, by positivity, ?_, ?_, ?_, ?_, ?_,
    Or.inl fun j hj hn => ?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]; nlinarith
  · have h1 : H / D ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith
    have h2 : 0 < X / (2 * D) := by positivity
    linarith
  · have h1 : H / D ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith
    linarith
  · have e3 : pos c q = pos c i + (H / D) • (pos c b - pos c i) +
        (X / D) • (pos c a - pos c b) := by rw [← hqz]; abel
    rw [e3, midpoint_eq_smul_add, show X / (2 * D) = X / D / 2 by field_simp]
    simp only [invOf_eq_inv]
    module
  · have e4 : (X / (2 * D) + (H / D - X / (2 * D))) * D = H := by field_simp; ring
    have e5 : X / (2 * D) * D = X / 2 := by field_simp
    rw [e4, e5]
    obtain ⟨r, hri, hro, μ, hμ, hμ1, he⟩ := first_off h hj hn
    have h1 := hmin _ hro
    rw [n.ht_eq r] at h1
    have h2 := n.sum_pos h hj
    have h3 : crs (pos c r - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c r - pos c i) =
        μ * (crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i)) := by
      rw [he, crs_smul_left, crs_smul_right]; ring
    set Sj := crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i) with hSj
    have h4 : μ * Sj ≤ Sj := by nlinarith
    rcases (show H ≤ Sj by linarith).lt_or_eq with h5 | h5
    · exact Or.inl h5
    refine Or.inr ⟨h5, ?_⟩
    have h6 : μ = 1 := by
      by_contra h7
      have : μ < 1 := lt_of_le_of_ne hμ1 h7
      nlinarith
    rw [h6, one_smul, sub_left_inj] at he
    have h8 := hle (pos c r) (Finset.mem_filter.2 ⟨hro, by
      rw [n.ht_eq r, h3, h6, one_mul]; exact h5.symm⟩)
    simp only [dist_eq_norm] at h8
    rw [he, hqz, hrel j h5.symm, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (div_nonneg (n.right j) hD.le)] at h8
    have h9 := (div_le_div_iff_of_pos_right hD).1 (le_of_mul_le_mul_right h8 hab)
    linarith

/-- **The form of every move of a corner** under the invariant. -/
theorem act_form (h : Inv c) {i : Fin k} (hi : Corner c i) : Goes c i (act c i).1 := by
  classical
  show Goes c i (ruleTwo (pos c i) (c i).2 (seen c i)).2
  rw [act_corner h hi]
  obtain ⟨a, b, ha, hb, n⟩ := exists_nb h hi
  have hself : ∀ u : P, crs u u = 0 := fun u => by unfold crs; ring
  have hD := n.area
  unfold cornerTwo
  rw [ha, hb]
  by_cases h0 : (c i).2 = cOff
  · rw [ite_eq_left h0]; exact goes_stay h hi
  rw [ite_eq_right h0]
  by_cases h1 : (offsOf (seen c i)).card = 0
  · rw [ite_eq_left h1]; exact goes_stay h hi
  rw [ite_eq_right h1]
  have hne : (offsOf (seen c i)).Nonempty := Finset.card_ne_zero.1 h1
  by_cases h2 : (offsOf (seen c i)).card = 1
  · rw [ite_eq_left h2]
    by_cases h3 : (c i).2 = cGreen
    · rw [ite_eq_left h3]; exact goes_stay h hi
    rw [ite_eq_right h3]
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h2
    rw [hr, argminOn_singleton]
    show Goes c i (oneOffDest _ _ _ _ _)
    unfold oneOffDest
    by_cases h4 : r = pos c a ∨ r = pos c b
    · rw [ite_eq_left h4]
      refine ⟨a, b, 1 / 4, 1 / 4, n, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
        ?_, Or.inl fun j hj hn => Or.inl ?_⟩
      · simp only [midpoint_eq_smul_add, invOf_eq_inv]
        module
      · obtain ⟨r', -, hro, μ, hμ, hμ1, he⟩ := first_off h hj hn
        rw [hr, Finset.mem_singleton] at hro
        have h5 : crs (pos c r' - pos c i) (pos c b - pos c i) +
            crs (pos c a - pos c i) (pos c r' - pos c i) =
            crs (pos c a - pos c i) (pos c b - pos c i) := by
          rw [hro]
          rcases h4 with h4 | h4 <;> rw [h4, hself] <;> ring
        rw [he, crs_smul_left, crs_smul_right] at h5
        have h6 := n.sum_pos h hj
        nlinarith
    · rw [ite_eq_right h4]
      by_cases h5 : LexLt r (pos c i)
      · rw [ite_eq_left h5]
        obtain ⟨t, ht0, ht1, he⟩ := turnDest_mem (pos c i) (pos c a) r (ptsOf (seen c i))
        exact ⟨a, b, t, 0, n, ht0, ht1, le_rfl, by norm_num, by linarith, by rw [he]; simp,
          Or.inr (Or.inl rfl)⟩
      · rw [ite_eq_right h5]
        obtain ⟨t, ht0, ht1, he⟩ := turnDest_mem (pos c i) (pos c b) r (ptsOf (seen c i))
        exact ⟨a, b, 0, t, n, le_rfl, by norm_num, ht0, by linarith, by linarith,
          by rw [he]; simp, Or.inr (Or.inr ⟨rfl, ht1⟩)⟩
  rw [ite_eq_right h2]
  by_cases h3 : ClsCase (pos c i) (pos c a) (pos c b) (offsOf (seen c i))
  · rw [ite_eq_left h3]; exact goes_cls h n hne h3
  rw [ite_eq_right h3]
  show Goes c i (shrinkDest₂ _ _ _ _)
  unfold shrinkDest₂ shrinkPt
  generalize (sInf _ : ℕ) = m
  have hs0 : 0 ≤ shrinkPart m := by unfold shrinkPart; positivity
  have hs1 : shrinkPart m ≤ 1 / 2 := by
    unfold shrinkPart
    have : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    linarith
  refine ⟨a, b, shrinkPart m / 2, shrinkPart m / 2, n, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_, Or.inl fun j hj hn => Or.inl ?_⟩
  · simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  · obtain ⟨r, -, hro, μ, hμ, hμ1, he⟩ := first_off h hj hn
    have h4 := (argminOn_spec hne (ht (pos c i) (pos c a) (pos c b)) (pos c i)).2 _ hro
    unfold ClsCase offHt at h3
    push Not at h3
    have hb' := n.ht_eq b
    rw [hself, zero_add] at hb'
    rw [hb'] at h3
    rw [n.ht_eq r, he, crs_smul_left, crs_smul_right] at h4
    have h6 := n.sum_pos h hj
    nlinarith

/-- The linear map `v ↦ crs u v`. -/
noncomputable def crsL (u : P) : P →ₗ[ℝ] ℝ := u 0 • coord 1 - u 1 • coord 0

@[simp] theorem crsL_apply (u v : P) : crsL u v = crs u v := by
  simp [crsL, crs]

/-- A point that is strictly first in the order `(F, G)` is not in the hull of the others. -/
theorem not_mem_hull_of_lex {S : Set P} {p : P} (F G : P →ₗ[ℝ] ℝ)
    (h : ∀ q ∈ S, F p < F q ∨ (F p = F q ∧ G p < G q)) : p ∉ convexHull ℝ S := by
  have hconv : Convex ℝ {q | F p < F q ∨ (F p = F q ∧ G p < G q)} := by
    intro x hx y hy s t hs ht hst
    rcases hs.eq_or_lt with h0 | hs0
    · rw [← h0, zero_add] at hst
      rw [← h0, hst, zero_smul, one_smul, zero_add]; exact hy
    rcases ht.eq_or_lt with h0 | ht0
    · rw [← h0, add_zero] at hst
      rw [← h0, hst, zero_smul, one_smul, add_zero]; exact hx
    have hs' : s = 1 - t := by linarith
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have eF : s * F x + t * F y - F p = s * (F x - F p) + t * (F y - F p) := by
      rw [hs']; ring
    have eG : s * G x + t * G y - G p = s * (G x - G p) + t * (G y - G p) := by
      rw [hs']; ring
    rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
    · left
      linarith [mul_pos hs0 (sub_pos.2 hx), mul_pos ht0 (sub_pos.2 hy)]
    · left
      rw [← hy, sub_self, mul_zero, add_zero] at eF
      rw [← hy]
      linarith [mul_pos hs0 (sub_pos.2 hx)]
    · left
      rw [← hx, sub_self, mul_zero, zero_add] at eF
      rw [← hx]
      linarith [mul_pos ht0 (sub_pos.2 hy)]
    · right
      refine ⟨by rw [← hx, ← hy, ← add_mul, hst, one_mul], ?_⟩
      linarith [mul_pos hs0 (sub_pos.2 hx'), mul_pos ht0 (sub_pos.2 hy')]
  intro hp
  rcases convexHull_min (t := {q | F p < F q ∨ (F p = F q ∧ G p < G q)}) h hconv hp with
    h1 | ⟨-, h1⟩ <;> exact lt_irrefl _ h1

/-- In a round a robot that is no corner stays, and a corner goes to a point of `Goes`. -/
theorem step_goes (h : Inv c) (hs : Step c c') (j : Fin k) :
    (¬ Corner c j → pos c' j = pos c j) ∧ (Corner c j → Goes c j (pos c' j)) := by
  constructor
  · intro hj
    rcases hs j with h1 | h1
    · exact congrArg Prod.fst h1
    · rw [act_inner h hj] at h1; exact congrArg Prod.fst h1
  · intro hj
    rcases hs j with h1 | h1
    · rw [show pos c' j = pos c j from congrArg Prod.fst h1]; exact goes_stay h hj
    · rw [show pos c' j = (act c j).1 from congrArg Prod.fst h1]; exact act_form h hj

/-- **A corner stays a corner in one round** of the repaired program (ours; after Lemma 5.3,
p. 44), whatever set of robots acts. -/
theorem corner_keeps (h : Inv c) (hs : Step c c') {i : Fin k} (hi : Corner c i) :
    Corner c' i := by
  obtain ⟨a, b, α, β, n, hα, hα1, hβ, hβ1, hαβ, he, hkind⟩ := (step_goes h hs i).2 hi
  have hD := n.area
  -- the new coordinates of a corner that moves
  have hmove : ∀ j, Corner c j → ∃ m l, ∃ γ δ : ℝ, m ≠ l ∧ 0 ≤ γ ∧ γ ≤ 1 / 4 ∧ 0 ≤ δ ∧
      δ < 1 / 2 ∧ γ + δ ≤ 1 / 2 ∧
      crs (pos c' j - pos c i) (pos c b - pos c i) =
        (1 - γ - δ) * crs (pos c j - pos c i) (pos c b - pos c i) +
        γ * crs (pos c m - pos c i) (pos c b - pos c i) +
        δ * crs (pos c l - pos c i) (pos c b - pos c i) ∧
      crs (pos c a - pos c i) (pos c' j - pos c i) =
        (1 - γ - δ) * crs (pos c a - pos c i) (pos c j - pos c i) +
        γ * crs (pos c a - pos c i) (pos c m - pos c i) +
        δ * crs (pos c a - pos c i) (pos c l - pos c i) := by
    intro j hj
    obtain ⟨m, l, γ, δ, n', hγ, hγ1, hδ, hδ1, hγδ, he', -⟩ := (step_goes h hs j).2 hj
    refine ⟨m, l, γ, δ, ?_, hγ, hγ1, hδ, hδ1, hγδ, ?_, ?_⟩
    · rintro rfl
      have := n'.area
      unfold crs at this
      linarith
    · rw [he']; simp [crs]; ring
    · rw [he']; simp [crs]; ring
  have eX : crs (pos c' i - pos c i) (pos c b - pos c i) =
      α * crs (pos c a - pos c i) (pos c b - pos c i) := by
    rw [he]; simp [crs]; ring
  have eY : crs (pos c a - pos c i) (pos c' i - pos c i) =
      β * crs (pos c a - pos c i) (pos c b - pos c i) := by
    rw [he]; simp [crs]; ring
  -- the three linear maps, relative to `p`
  have lX : ∀ q : P, crsL (pos c i - pos c b) q =
      crs (q - pos c i) (pos c b - pos c i) + crs (pos c i - pos c b) (pos c i) := by
    intro q; simp [crs]; ring
  have lY : ∀ q : P, crsL (pos c a - pos c i) q =
      crs (pos c a - pos c i) (q - pos c i) + crs (pos c a - pos c i) (pos c i) := by
    intro q; simp [crs]; ring
  have lS : ∀ q : P, crsL (pos c a - pos c b) q =
      crs (q - pos c i) (pos c b - pos c i) + crs (pos c a - pos c i) (q - pos c i) +
        crs (pos c a - pos c b) (pos c i) := by
    intro q; simp [crs]; ring
  unfold Corner
  rcases hkind with hk | hk | ⟨hk, hk'⟩
  · -- first in the order `(X + Y, X)`
    refine not_mem_hull_of_lex (crsL (pos c a - pos c b)) (crsL (pos c i - pos c b)) ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [lS, lS, lX, lX, eX, eY]
    by_cases hc : Corner c j
    · left
      obtain ⟨m, l, γ, δ, hml, hγ, hγ1, hδ, hδ1, hγδ, e1, e2⟩ := hmove j hc
      rw [e1, e2]
      have hfar := n.corner_far hj hc
      have hm := add_nonneg (n.right m) (n.left m)
      have hl := add_nonneg (n.right l) (n.left l)
      have hml' : m ≠ i ∨ l ≠ i := by
        by_contra hcon
        push Not at hcon
        exact hml (hcon.1.trans hcon.2.symm)
      have hpm := fun hmi : m ≠ i => n.sum_pos h hmi
      have hpl := fun hli : l ≠ i => n.sum_pos h hli
      set D := crs (pos c a - pos c i) (pos c b - pos c i)
      set Xj := crs (pos c j - pos c i) (pos c b - pos c i)
      set Yj := crs (pos c a - pos c i) (pos c j - pos c i)
      set Xm := crs (pos c m - pos c i) (pos c b - pos c i)
      set Ym := crs (pos c a - pos c i) (pos c m - pos c i)
      set Xl := crs (pos c l - pos c i) (pos c b - pos c i)
      set Yl := crs (pos c a - pos c i) (pos c l - pos c i)
      have k0 : (α + β) * D ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hαβ hD.le
      have k1 : (1 - γ - δ) * D ≤ (1 - γ - δ) * (Xj + Yj) :=
        mul_le_mul_of_nonneg_left hfar (by linarith)
      have k2 := mul_nonneg hγ hm
      have k3 := mul_nonneg hδ hl
      have key : 1 / 2 * D < (1 - γ - δ) * (Xj + Yj) + γ * (Xm + Ym) + δ * (Xl + Yl) := by
        rcases hγδ.lt_or_eq with h1 | h1
        · have : 1 / 2 * D < (1 - γ - δ) * D := mul_lt_mul_of_pos_right (by linarith) hD
          linarith
        · have h2 : 1 / 2 * D = (1 - γ - δ) * D := by
            rw [show 1 - γ - δ = 1 / 2 by linarith]
          rcases hml' with h3 | h3
          · have := mul_pos (show 0 < γ by linarith) (hpm h3)
            linarith
          · have := mul_pos (show 0 < δ by linarith) (hpl h3)
            linarith
      linarith
    · rw [(step_goes h hs j).1 hc]
      rcases hk j hj hc with h1 | ⟨h1, h2⟩
      · left; linarith
      · right; exact ⟨by linarith, by linarith⟩
  · -- on the edge `p a`
    refine not_mem_hull_of_lex (crsL (pos c a - pos c i)) (crsL (pos c i - pos c b)) ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [lY, lY, lX, lX, eX, eY, hk, zero_mul]
    have hYj := n.left j
    have hnear := n.nearL j hj
    have hα' := mul_le_mul_of_nonneg_right hα1 hD.le
    by_cases hc : Corner c j
    · obtain ⟨m, l, γ, δ, -, hγ, hγ1, hδ, hδ1, hγδ, e1, e2⟩ := hmove j hc
      rw [e1, e2]
      have k1 := mul_nonneg hγ (n.left m)
      have k2 := mul_nonneg hδ (n.left l)
      have k3 := mul_nonneg hγ (n.right m)
      have k4 := mul_nonneg hδ (n.right l)
      rcases hYj.lt_or_eq with h1 | h1
      · left
        have := mul_pos (show 0 < 1 - γ - δ by linarith) h1
        linarith
      · have h2 := hnear h1.symm
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - γ - δ by linarith)
        have h4 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - γ - δ by linarith) hD.le
        rw [← h1, mul_zero, zero_add]
        rcases (add_nonneg k1 k2).lt_or_eq with h5 | h5
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    · rw [(step_goes h hs j).1 hc]
      rcases hYj.lt_or_eq with h1 | h1
      · left; linarith
      · have h2 := hnear h1.symm
        right; exact ⟨by linarith, by linarith⟩
  · -- on the edge `p b`
    refine not_mem_hull_of_lex (crsL (pos c i - pos c b)) (crsL (pos c a - pos c i)) ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [lY, lY, lX, lX, eX, eY, hk, zero_mul]
    have hXj := n.right j
    have hnear := n.nearR j hj
    have hβ' := mul_le_mul_of_nonneg_right hk' hD.le
    by_cases hc : Corner c j
    · obtain ⟨m, l, γ, δ, -, hγ, hγ1, hδ, hδ1, hγδ, e1, e2⟩ := hmove j hc
      rw [e1, e2]
      have k1 := mul_nonneg hγ (n.left m)
      have k2 := mul_nonneg hδ (n.left l)
      have k3 := mul_nonneg hγ (n.right m)
      have k4 := mul_nonneg hδ (n.right l)
      rcases hXj.lt_or_eq with h1 | h1
      · left
        have := mul_pos (show 0 < 1 - γ - δ by linarith) h1
        linarith
      · have h2 := hnear h1.symm
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - γ - δ by linarith)
        have h4 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - γ - δ by linarith) hD.le
        rw [← h1, mul_zero, zero_add]
        rcases (add_nonneg k3 k4).lt_or_eq with h5 | h5
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    · rw [(step_goes h hs j).1 hc]
      rcases hXj.lt_or_eq with h1 | h1
      · left; linarith
      · have h2 := hnear h1.symm
        right; exact ⟨by linarith, by linarith⟩

/-- Three different strict corners are not on a line. -/
theorem three_corners (hcol : Collinear ℝ (Set.range (pos c))) {x y z : Fin k} (hx : Corner c x)
    (hy : Corner c y) (hz : Corner c z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : False := by
  have key : ∀ {u v w : Fin k}, Corner c v → u ≠ v → w ≠ v →
      ¬ Wbtw ℝ (pos c u) (pos c v) (pos c w) := by
    intro u v w hv hu hw hb
    refine hv (segment_subset_convexHull (𝕜 := ℝ) (Set.mem_image_of_mem _ hu)
      (Set.mem_image_of_mem _ hw) ?_)
    rw [← affineSegment_eq_segment]
    exact hb
  have hs : Collinear ℝ ({pos c x, pos c y, pos c z} : Set P) := by
    refine hcol.subset ?_
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  rcases hs.wbtw_or_wbtw_or_wbtw with h1 | h1 | h1
  · exact key hy hxy hyz.symm h1
  · exact key hz hyz hxz h1
  · exact key hx hxz.symm hxy.symm h1

/-- Every robot is in the hull of the strict corners. -/
theorem mem_hull_corners (hinj : Function.Injective (pos c)) (j : Fin k) :
    pos c j ∈ convexHull ℝ (pos c '' {i | Corner c i}) := by
  have hfin : (Set.range (pos c)).Finite := Set.finite_range _
  have hkm := closure_convexHull_extremePoints (hfin.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (Set.range (pos c)))
  have hsub : (convexHull ℝ (Set.range (pos c))).extremePoints ℝ ⊆ pos c '' {i | Corner c i} := by
    intro x hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    refine ⟨i, fun hi => ?_, rfl⟩
    have h1 := ((convex_convexHull ℝ
      (Set.range (pos c))).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1 hx
    refine h1.2 (convexHull_mono ?_ hi)
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨subset_convexHull ℝ _ (Set.mem_range_self l), fun e => hl (hinj e)⟩
  have hcl : IsClosed (convexHull ℝ (pos c '' {i | Corner c i})) :=
    (((Set.toFinite _).image _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have h2 : pos c j ∈
      closure (convexHull ℝ ((convexHull ℝ (Set.range (pos c))).extremePoints ℝ)) := by
    rw [hkm]; exact subset_convexHull ℝ _ (Set.mem_range_self j)
  exact closure_minimal (convexHull_mono hsub) hcl h2

/-- **The robots do not become collinear in one round.** -/
theorem nonflat_keeps (h : Inv c) (hs : Step c c') : ¬ Collinear ℝ (Set.range (pos c')) := by
  intro hcol
  apply h.nonflat
  have hthree : ∀ x y z, Corner c x → Corner c y → Corner c z → x ≠ y → y ≠ z → x ≠ z → False :=
    fun x y z hx hy hz => three_corners hcol (corner_keeps h hs hx) (corner_keeps h hs hy)
      (corner_keeps h hs hz)
  -- all robots are between two corners
  have hpair : ∃ u v : P, pos c '' {i | Corner c i} ⊆ {u, v} := by
    by_cases h1 : ∃ x y, Corner c x ∧ Corner c y ∧ x ≠ y
    · obtain ⟨x, y, hx, hy, hxy⟩ := h1
      refine ⟨pos c x, pos c y, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzx : z = x
      · rw [hzx]; exact Or.inl rfl
      by_cases hzy : z = y
      · rw [hzy]; exact Or.inr rfl
      exact (hthree x y z hx hy hz hxy (Ne.symm hzy) (Ne.symm hzx)).elim
    · push Not at h1
      by_cases h2 : ∃ x, Corner c x
      · obtain ⟨x, hx⟩ := h2
        refine ⟨pos c x, pos c x, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [h1 z x hz hx]; exact Or.inl rfl
      · refine ⟨0, 0, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (h2 ⟨z, hz⟩).elim
  obtain ⟨u, v, huv⟩ := hpair
  refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).2 ⟨u, v - u, ?_⟩
  rintro _ ⟨j, rfl⟩
  have h1 := convexHull_mono huv (mem_hull_corners h.inj j)
  rw [convexHull_pair] at h1
  obtain ⟨s, t, -, -, hst, he⟩ := h1
  refine ⟨t, ?_⟩
  rw [← he, show s = 1 - t by linarith, vadd_eq_add]
  module

end TwoCorner

/-- **O3, corners stay corners in one round, and the robots do not become collinear**, for the
repaired program and its invariant (both ours; after Lemma 5.3, p. 44, which fails for the printed
tie rule).  Any set of robots may act in the round. -/
theorem corner_step : CornerStep := fun _ _ _ h hs =>
  ⟨fun _ hi => TwoCorner.corner_keeps h hs hi, TwoCorner.nonflat_keeps h hs⟩

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
