module

public import MobilityMatters.Variants.Gathering.TwoColourAwareProgram
public import MobilityMatters.Plane.FairTargetCapture
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Geometry of the LDS and of the measure under local awareness

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and Lemmas 9--14 (PDF
pp. 17--20).  This file collects the geometric facts about points on a
segment, non-rigid moves (`stopPoint`), longest pairs of a finite set inside a
segment, the midpoint and the floor-of-quotient steps of the termination
measure, and their consequences for the LDS `ends cfg`, its length
`ldsLength cfg` and its midpoint `mid cfg` of a configuration.  No phase or
convergence lemma is proved here; the phase modules build on these statements.

| Source item | Lean declaration | Status |
|---|---|---|
| convexity of the LDS (Lemmas 9--13, "robots stay on the LDS") | `segment_subset_of_mem`, `stopPoint_mem_segment_of_mem` | PROVED |
| non-rigid move: at least `δ` travelled or destination reached | `stopPoint_progress`, `dist_stopPoint_le` | PROVED |
| the LDS of an onLDS set is spanned by any longest pair | `isLongestPair_spans`, `end_mem_longestPair` | PROVED |
| Lemma 10 (2), Lemma 13 (4): `dis` shrinks by `2δ` | `dist_le_sub_two_delta`, `ldsLength_le_of_far` | PROVED |
| the midpoint of the LDS | `midpoint_mem_segment`, `dist_midpoint_left`, `dist_midpoint_right` | PROVED |
| the `⌊dis/δ⌋` component of the measure | `floor_div_le_floor_div`, `floor_div_lt_floor_div` | PROVED |
| the LDS of a configuration | `seenSet_nonempty`, `ends_mem`, `ends_isLongestPair`, `ldsLength_nonneg` | PROVED |
| gathered iff `dis(C) = 0` | `gathered_iff_ends_eq`, `gathered_iff_ldsLength` | PROVED |
| every longest pair is the LDS | `longestPair_ends_eq`, `longestPair_of_ends_eq` | PROVED |
| the LDS never grows (Lemmas 9--13) | `ends_of_subset`, `end_of_subset_mem`, `ends_of_subset_both` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ}

/-! ## Points of a segment and non-rigid moves -/

/-- A segment with ends in a segment lies in it (convexity). -/
theorem segment_subset_of_mem {p q x y : P} (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) :
    segment ℝ x y ⊆ segment ℝ p q :=
  (convex_segment p q).segment_subset hx hy

/-- A non-rigid move toward a point of the segment stays in the segment. -/
theorem stopPoint_mem_segment_of_mem {p q x D : P} (hx : x ∈ segment ℝ p q)
    (hD : D ∈ segment ℝ p q) (τ δ : ℝ) : stopPoint x D τ δ ∈ segment ℝ p q :=
  segment_subset_of_mem hx hD (stopPoint_mem_segment x D τ δ)

set_option linter.unusedVariables false in
/-- A move that does not reach its destination travelled at least `δ` and
left at most `dist x D - δ` to go.  (The hypothesis `hδ` is part of the fixed
statement; the proof does not need it.) -/
theorem stopPoint_progress {x D : P} {τ δ : ℝ} (hδ : 0 < δ) (h : stopPoint x D τ δ ≠ D) :
    δ ≤ dist x (stopPoint x D τ δ) ∧ dist (stopPoint x D τ δ) D ≤ dist x D - δ := by
  have hfar : δ ≤ dist x (stopPoint x D τ δ) :=
    (stopPoint_reaches_or_far x D τ δ).resolve_left h
  have hsum := dist_add_dist_of_mem_segment (stopPoint_mem_segment x D τ δ)
  exact ⟨hfar, by linarith⟩

/-- A non-rigid move never moves away from its destination. -/
theorem dist_stopPoint_le {x D : P} {τ δ : ℝ} (hδ : 0 < δ) :
    dist (stopPoint x D τ δ) D ≤ dist x D := by
  have h := stopPoint_remaining_distance (p := x) (g := D) (τ := τ) hδ
  have h0 : max (dist x D - δ) 0 ≤ dist x D :=
    max_le (by linarith) dist_nonneg
  exact h.trans h0

/-! ## Longest pairs of a set inside a segment -/

/-- A real parameter whose distances to two parameters are at most their distance
lies between them: the sum of the two distances is the distance of the ends. -/
theorem abs_add_abs_eq_of_le {a b t : ℝ} (ha : |t - a| ≤ |a - b|) (hb : |t - b| ≤ |a - b|) :
    |a - t| + |t - b| = |a - b| := by
  rcases abs_cases (a - t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (t - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (a - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (t - a) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    linarith

/-- Every longest pair of a finite set inside a segment spans the set. -/
theorem isLongestPair_spans {s : Finset P} {p q : P} (hs : ∀ x ∈ s, x ∈ segment ℝ p q)
    {l : P × P} (hl : IsLongestPair s l) : ∀ x ∈ s, x ∈ segment ℝ l.1 l.2 := by
  intro x hx
  obtain ⟨l1, l2⟩ := l
  obtain ⟨h1, h2, hmax⟩ := hl
  dsimp only at h1 h2 hmax ⊢
  by_cases hpq : p = q
  · subst hpq
    rw [segment_same] at hs
    rw [Set.mem_singleton_iff.mp (hs _ h1), Set.mem_singleton_iff.mp (hs _ h2),
      Set.mem_singleton_iff.mp (hs _ hx)]
    exact left_mem_segment ℝ _ _
  · have hd : 0 < dist p q := dist_pos.mpr hpq
    rw [segment_eq_image_lineMap] at hs
    have hxa := hmax x hx l1 h1
    have hxb := hmax x hx l2 h2
    obtain ⟨a, _, rfl⟩ := hs _ h1
    obtain ⟨b, _, rfl⟩ := hs _ h2
    obtain ⟨t, _, rfl⟩ := hs _ hx
    rw [dist_lineMap_lineMap, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq] at hxa hxb
    have hxa' : |t - a| ≤ |a - b| := le_of_mul_le_mul_right hxa hd
    have hxb' : |t - b| ≤ |a - b| := le_of_mul_le_mul_right hxb hd
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, dist_lineMap_lineMap,
      dist_lineMap_lineMap, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      ← add_mul, abs_add_abs_eq_of_le hxa' hxb']

/-- An end of the containing segment that belongs to the set is an end of
every longest pair. -/
theorem end_mem_longestPair {s : Finset P} {p q : P} (hs : ∀ x ∈ s, x ∈ segment ℝ p q)
    (hp : p ∈ s) {l : P × P} (hl : IsLongestPair s l) : p = l.1 ∨ p = l.2 := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨h1, h2, hmax⟩ := hl
  dsimp only at h1 h2 hmax ⊢
  by_cases hpq : p = q
  · subst hpq
    rw [segment_same] at hs
    exact Or.inl (Set.mem_singleton_iff.mp (hs _ h1)).symm
  · have hd : 0 < dist p q := dist_pos.mpr hpq
    rw [segment_eq_image_lineMap] at hs
    have hpa := hmax p hp l1 h1
    have hpb := hmax p hp l2 h2
    obtain ⟨a, ⟨ha0, _⟩, rfl⟩ := hs _ h1
    obtain ⟨b, ⟨hb0, _⟩, rfl⟩ := hs _ h2
    rw [dist_left_lineMap, dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq,
      abs_of_nonneg ha0] at hpa
    rw [dist_left_lineMap, dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq,
      abs_of_nonneg hb0] at hpb
    have hpa' : a ≤ |a - b| := le_of_mul_le_mul_right hpa hd
    have hpb' : b ≤ |a - b| := le_of_mul_le_mul_right hpb hd
    rcases le_total a b with hab | hab
    · left
      rw [abs_of_nonpos (by linarith)] at hpb'
      have ha : a = 0 := by linarith
      rw [ha, AffineMap.lineMap_apply_zero]
    · right
      rw [abs_of_nonneg (by linarith)] at hpa'
      have hb : b = 0 := by linarith
      rw [hb, AffineMap.lineMap_apply_zero]

/-- The `-2δ` bound (Lemma 10 (2), Lemma 13 (4)): two points of the segment at
distance at least `δ` from both ends are at most `dist p q - 2δ` apart. -/
theorem dist_le_sub_two_delta {p q x y : P} {δ : ℝ} (hx : x ∈ segment ℝ p q)
    (hy : y ∈ segment ℝ p q) (hxp : δ ≤ dist x p) (hxq : δ ≤ dist x q)
    (hyp : δ ≤ dist y p) (hyq : δ ≤ dist y q) : dist x y ≤ dist p q - 2 * δ := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs0] at hxp
  rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hxq
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht0] at hyp
  rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hyq
  rw [dist_lineMap_lineMap, Real.dist_eq]
  have e1 : (s - t) * dist p q = dist p q - (1 - s) * dist p q - t * dist p q := by ring
  have e2 : (t - s) * dist p q = dist p q - (1 - t) * dist p q - s * dist p q := by ring
  rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith
  · rw [h, neg_sub]; linarith

/-! ## The midpoint -/

/-- The midpoint of a segment lies on it. -/
theorem midpoint_mem_segment (p q : P) : Plane.midpoint p q ∈ segment ℝ p q :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [Plane.midpoint, smul_add]⟩

/-- The midpoint is at half the length from the first end. -/
theorem dist_midpoint_left (p q : P) : dist p (Plane.midpoint p q) = dist p q / 2 := by
  have h : p - Plane.midpoint p q = (1 / 2 : ℝ) • (p - q) := by
    simp only [Plane.midpoint]
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← dist_eq_norm]
  ring

/-- The midpoint is at half the length from the second end. -/
theorem dist_midpoint_right (p q : P) : dist q (Plane.midpoint p q) = dist p q / 2 := by
  rw [Plane.midpoint_comm, dist_midpoint_left, dist_comm]

/-! ## Floor-of-quotient facts for the measure -/

set_option linter.unusedVariables false in
/-- Floor-of-quotient facts for the measure: monotonicity.  (The hypothesis
`hd` is part of the fixed statement; `Nat.floor` is monotone without it.) -/
theorem floor_div_le_floor_div {d d' δ : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d') (h : d' ≤ d) :
    ⌊d' / δ⌋₊ ≤ ⌊d / δ⌋₊ :=
  Nat.floor_le_floor (div_le_div_of_nonneg_right h hδ.le)

/-- Floor-of-quotient facts for the measure: a loss of `δ` lowers the floor. -/
theorem floor_div_lt_floor_div {d d' δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) (h : d' ≤ d - δ) :
    ⌊d' / δ⌋₊ < ⌊d / δ⌋₊ := by
  have hone : 1 ≤ d / δ := (one_le_div hδ).mpr hd
  have hle : d' / δ ≤ d / δ - 1 := by
    have := div_le_div_of_nonneg_right h hδ.le
    rwa [sub_div, div_self hδ.ne'] at this
  by_cases hd' : 0 ≤ d'
  · have h1 : (⌊d' / δ⌋₊ : ℝ) ≤ d' / δ := Nat.floor_le (div_nonneg hd' hδ.le)
    have h2 : d / δ < ⌊d / δ⌋₊ + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show (⌊d' / δ⌋₊ : ℝ) < ⌊d / δ⌋₊ by linarith)
  · have h0 : ⌊d' / δ⌋₊ = 0 :=
      Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd') hδ.le)
    rw [h0]
    exact Nat.floor_pos.mpr hone

/-! ## Consequences for configurations (`ends`, `ldsLength`, `mid`) -/

/-- A configuration with at least one robot occupies some point. -/
theorem seenSet_nonempty [NeZero n] (cfg : Config n) : (seenSet cfg).Nonempty :=
  ⟨_, own_mem_seenSet cfg 0⟩

/-- The classical longest pair of the occupied positions is a longest pair. -/
theorem ends_isLongestPair [NeZero n] (cfg : Config n) : IsLongestPair (seenSet cfg) (ends cfg) :=
  longestPair_spec _ (seenSet_nonempty cfg)

/-- Both ends of the LDS are occupied. -/
theorem ends_mem [NeZero n] (cfg : Config n) :
    (ends cfg).1 ∈ seenSet cfg ∧ (ends cfg).2 ∈ seenSet cfg :=
  ⟨(ends_isLongestPair cfg).1, (ends_isLongestPair cfg).2.1⟩

/-- The length of the LDS is nonnegative. -/
theorem ldsLength_nonneg (cfg : Config n) : 0 ≤ ldsLength cfg := dist_nonneg

/-- Under the first half of `Inv`, the configuration is gathered exactly when the LDS is a point. -/
theorem gathered_iff_ends_eq [NeZero n] {cfg : Config n}
    (h : ∀ x ∈ seenSet cfg, x ∈ segment ℝ (ends cfg).1 (ends cfg).2) :
    Gathered cfg ↔ (ends cfg).1 = (ends cfg).2 := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := (mem_seenSet_iff cfg _).mp (ends_mem cfg).1
    obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg _).mp (ends_mem cfg).2
    rw [← hi, ← hj, hg i, hg j]
  · intro heq
    refine ⟨(ends cfg).1, fun i => ?_⟩
    have hi := h _ (own_mem_seenSet cfg i)
    rw [← heq, segment_same] at hi
    exact Set.mem_singleton_iff.mp hi

/-- Under the first half of `Inv`, the configuration is gathered exactly when `dis(C) = 0`. -/
theorem gathered_iff_ldsLength [NeZero n] {cfg : Config n}
    (h : ∀ x ∈ seenSet cfg, x ∈ segment ℝ (ends cfg).1 (ends cfg).2) :
    Gathered cfg ↔ ldsLength cfg = 0 := by
  rw [gathered_iff_ends_eq h, ldsLength, dist_eq_zero]

/-- Every longest pair of the occupied positions is the LDS, as a set, when the LDS is not a point. -/
theorem longestPair_ends_eq [NeZero n] {cfg : Config n}
    (h : ∀ x ∈ seenSet cfg, x ∈ segment ℝ (ends cfg).1 (ends cfg).2)
    (hne : (ends cfg).1 ≠ (ends cfg).2) {lp : P × P} (hlp : IsLongestPair (seenSet cfg) lp) :
    (lp.1 = (ends cfg).1 ∧ lp.2 = (ends cfg).2) ∨ (lp.1 = (ends cfg).2 ∧ lp.2 = (ends cfg).1) :=
  isLongestPair_endpoints (ends_mem cfg).1 (ends_mem cfg).2 hne h hlp

/-- When the LDS is a point, so is every longest pair. -/
theorem longestPair_of_ends_eq [NeZero n] {cfg : Config n}
    (h : ∀ x ∈ seenSet cfg, x ∈ segment ℝ (ends cfg).1 (ends cfg).2)
    (heq : (ends cfg).1 = (ends cfg).2) {lp : P × P} (hlp : IsLongestPair (seenSet cfg) lp) :
    lp.1 = (ends cfg).1 ∧ lp.2 = (ends cfg).1 := by
  have h1 := h _ hlp.1
  have h2 := h _ hlp.2.1
  rw [← heq, segment_same] at h1 h2
  exact ⟨Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2⟩

/-- If the new occupied positions lie in the old LDS, they lie in the new LDS and the LDS did not grow. -/
theorem ends_of_subset [NeZero n] {cfg cfg' : Config n}
    (h : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2) :
    (∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg').1 (ends cfg').2) ∧
      ldsLength cfg' ≤ ldsLength cfg :=
  ⟨isLongestPair_spans h (ends_isLongestPair cfg'),
    (segment_dist_le (h _ (ends_mem cfg').1) (h _ (ends_mem cfg').2)).1⟩

/-- An old end still occupied is a new end. -/
theorem end_of_subset_mem [NeZero n] {cfg cfg' : Config n}
    (h : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2) {e : P}
    (he : e = (ends cfg).1 ∨ e = (ends cfg).2) (hmem : e ∈ seenSet cfg') :
    e = (ends cfg').1 ∨ e = (ends cfg').2 := by
  rcases he with rfl | rfl
  · exact end_mem_longestPair h hmem (ends_isLongestPair cfg')
  · have h' : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).2 (ends cfg).1 := by
      intro x hx
      rw [segment_symm]
      exact h x hx
    exact end_mem_longestPair h' hmem (ends_isLongestPair cfg')

/-- Both old ends still occupied: same LDS as a set, same midpoint, same length. -/
theorem ends_of_subset_both [NeZero n] {cfg cfg' : Config n}
    (h : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2)
    (hne : (ends cfg).1 ≠ (ends cfg).2)
    (hp : (ends cfg).1 ∈ seenSet cfg') (hq : (ends cfg).2 ∈ seenSet cfg') :
    ({(ends cfg').1, (ends cfg').2} : Finset P) = {(ends cfg).1, (ends cfg).2} ∧
      mid cfg' = mid cfg ∧ ldsLength cfg' = ldsLength cfg := by
  rcases isLongestPair_endpoints hp hq hne h (ends_isLongestPair cfg') with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [h1, h2], by rw [mid, mid, h1, h2], by rw [ldsLength, ldsLength, h1, h2]⟩
  · exact ⟨by rw [h1, h2, Finset.pair_comm], by rw [mid, mid, h1, h2, Plane.midpoint_comm],
      by rw [ldsLength, ldsLength, h1, h2, dist_comm]⟩

/-- All new positions at distance at least `δ` from both old ends: the LDS shrank by `2δ`. -/
theorem ldsLength_le_of_far [NeZero n] {cfg cfg' : Config n} {δ : ℝ}
    (h : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2)
    (hfar : ∀ x ∈ seenSet cfg', δ ≤ dist x (ends cfg).1 ∧ δ ≤ dist x (ends cfg).2) :
    ldsLength cfg' ≤ ldsLength cfg - 2 * δ :=
  dist_le_sub_two_delta (h _ (ends_mem cfg').1) (h _ (ends_mem cfg').2)
    (hfar _ (ends_mem cfg').1).1 (hfar _ (ends_mem cfg').1).2
    (hfar _ (ends_mem cfg').2).1 (hfar _ (ends_mem cfg').2).2

end MobilityMatters.Variants.Gathering.TwoColourProgram
