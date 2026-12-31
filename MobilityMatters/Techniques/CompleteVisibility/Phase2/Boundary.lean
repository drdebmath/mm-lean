module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.BoundarySupport
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.BoundaryFace
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.BoundaryCorner
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.BoundaryScale

@[expose] public section

/-!
# Phase 2 of complete visibility: construct the finite hull layout

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_layout` | PROVED (finite hull layout for every `OnBoundary` input) |

Proof (hub task #1958, assembling #2067–#2070).  The corners are the robots outside the hull of
the others.  The edges are enumerated by the ordered corner pairs `a < b` that carry a supporting
edge whose corner zero set is `{a, b}` (`b2Spec`, `b2_enum`), so no edge is listed twice.  A
corner has two supporting lines (`phase2_corner_supports`), each giving such an edge
(`phase2_supporting_face`); the two are different because one line meets a robot the other
leaves strictly inside.  A noncorner has a supporting line through another robot
(`phase2_noncorner_support`), whose face contains it strictly between the two corner ends.
The scale fields come from `phase2_scale_bounds`, with the corner of least height (then least
`along`) as the witness of a negative depth; it exists because the robots are not collinear.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- A hull edge between two corners `a < b`, which are its only corners on its line. -/
abbrev b2Spec {k : ℕ} (p : Fin k → P) (e : Phase2Edge p) : Prop :=
  e.a < e.b ∧ (p e.a ∉ convexHull ℝ (p '' {l | l ≠ e.a})) ∧
    (p e.b ∉ convexHull ℝ (p '' {l | l ≠ e.b})) ∧
    ∀ l, (p l ∉ convexHull ℝ (p '' {r | r ≠ l})) → (e.height (p l) = 0 ↔ l = e.a ∨ l = e.b)

/-- The ordered corner pairs that carry a hull edge. -/
def b2Pairs {k : ℕ} (p : Fin k → P) : Set (Fin k × Fin k) :=
  {q | ∃ e : Phase2Edge p, e.a = q.1 ∧ e.b = q.2 ∧ b2Spec p e}

/-- **Enumerate the hull edges without repetition.** -/
theorem b2_enum {k : ℕ} (p : Fin k → P) :
    ∃ (m : ℕ) (edges : Fin m → Phase2Edge p), (∀ x, b2Spec p (edges x)) ∧
      (∀ x y, (edges x).a = (edges y).a → (edges x).b = (edges y).b → x = y) ∧
      ∀ e, b2Spec p e → ∃ x, (edges x).a = e.a ∧ (edges x).b = e.b := by
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ↥(b2Pairs p)
  have hmem : ∀ y : ↥(b2Pairs p), ∃ e : Phase2Edge p, e.a = y.1.1 ∧ e.b = y.1.2 ∧ b2Spec p e :=
    fun y => y.2
  have key : ∀ y : ↥(b2Pairs p), (Classical.choose (hmem y)).a = y.1.1 ∧
      (Classical.choose (hmem y)).b = y.1.2 ∧ b2Spec p (Classical.choose (hmem y)) :=
    fun y => Classical.choose_spec (hmem y)
  refine ⟨m, fun x => Classical.choose (hmem (eqv.symm x)), fun x => (key _).2.2, ?_, ?_⟩
  · intro x y ha hb
    apply eqv.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · rw [← (key (eqv.symm x)).1, ← (key (eqv.symm y)).1]
      exact ha
    · rw [← (key (eqv.symm x)).2.1, ← (key (eqv.symm y)).2.1]
      exact hb
  · intro e he
    refine ⟨eqv ⟨(e.a, e.b), e, rfl, rfl, he⟩, ?_⟩
    show (Classical.choose (hmem (eqv.symm (eqv ⟨(e.a, e.b), e, rfl, rfl, he⟩)))).a = e.a ∧
      (Classical.choose (hmem (eqv.symm (eqv ⟨(e.a, e.b), e, rfl, rfl, he⟩)))).b = e.b
    rw [Equiv.symm_apply_apply]
    exact ⟨(key _).1, (key _).2.1⟩

/-- A point of an edge's segment, parametrised along the tangent. -/
theorem b2_seg {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P)
    (hz : z ∈ segment ℝ (p e.a) (p e.b)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = p e.a + (t * e.length) • e.u := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine ⟨t, ht, by linarith, ?_⟩
  rw [e.stop]
  have : s = 1 - t := by linarith
  subst this
  module

/-- Every point `p e.a + c • e.u` of the edge's line, for any real `c`, has height `0`, because the tangent `e.u` is orthogonal to the normal. -/
theorem b2_height_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (c : ℝ) :
    e.height (p e.a + c • e.u) = 0 := by
  unfold Phase2Edge.height
  rw [add_sub_cancel_left, inner_smul_right, real_inner_comm, e.orthogonal, mul_zero]

/-- The `along` coordinate of the point `p e.a + c • e.u` is `c`, since the tangent `e.u` has unit length. -/
theorem b2_along_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (c : ℝ) :
    e.along (p e.a + c • e.u) = c := by
  unfold Phase2Edge.along
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
  ring

/-- Every point of the segment from `p e.a` to `p e.b` has height `0` for the edge `e`. -/
theorem b2_height_seg {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P)
    (hz : z ∈ segment ℝ (p e.a) (p e.b)) : e.height z = 0 := by
  obtain ⟨t, -, -, rfl⟩ := b2_seg e z hz
  exact b2_height_line e _

/-- **Finite hull layout.** For every `OnBoundary k p` configuration there is a `Phase2Layout p`: the corners (robots outside the hull of the others), the enumerated hull edges, each corner on two different edges, each noncorner strictly inside an edge, and the scale bounds (diameter, clearance, depth). -/
theorem phase2_layout {k : ℕ} (p : Fin k → P) (h : OnBoundary k p) :
    Nonempty (Phase2Layout p) := by
  classical
  have hp : Function.Injective p := h.1.1.1
  have hk : 3 ≤ k := h.1.1.2
  obtain ⟨m, edges, hspec, huniq, hsurj⟩ := b2_enum p
  let corners : Finset (Fin k) :=
    Finset.univ.filter (fun i => p i ∉ convexHull ℝ (p '' {j | j ≠ i}))
  have hcorner : ∀ i, i ∈ corners ↔ p i ∉ convexHull ℝ (p '' {j | j ≠ i}) := fun i =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  -- two different edges at each corner
  have hinc : ∀ i ∈ corners, ∃ x y : Fin m, x ≠ y ∧
      (edges x).height (p i) = 0 ∧ (edges y).height (p i) = 0 := by
    intro i hi
    have hic := (hcorner i).1 hi
    obtain ⟨n₁, n₂, j₁, j₂, hn₁, hn₂, hs₁, hs₂, hz₁, hz₂, hneg₁, hneg₂⟩ :=
      phase2_corner_supports p h i hic
    have hj₁ : j₁ ≠ i := by
      rintro rfl
      rw [sub_self, inner_zero_right] at hneg₁
      exact lt_irrefl _ hneg₁
    have hj₂ : j₂ ≠ i := by
      rintro rfl
      rw [sub_self, inner_zero_right] at hneg₂
      exact lt_irrefl _ hneg₂
    obtain ⟨e₁, hab₁, ca₁, cb₁, hh₁, hzz₁⟩ := phase2_supporting_face p hp i j₁ hj₁ n₁ hn₁ hs₁ hz₁
    obtain ⟨e₂, hab₂, ca₂, cb₂, hh₂, hzz₂⟩ := phase2_supporting_face p hp i j₂ hj₂ n₂ hn₂ hs₂ hz₂
    obtain ⟨x, hxa, hxb⟩ := hsurj e₁ ⟨hab₁, ca₁, cb₁, hzz₁⟩
    obtain ⟨y, hya, hyb⟩ := hsurj e₂ ⟨hab₂, ca₂, cb₂, hzz₂⟩
    have hend₁ : i = e₁.a ∨ i = e₁.b :=
      (hzz₁ i hic).1 (by rw [hh₁, sub_self, inner_zero_right])
    have hend₂ : i = e₂.a ∨ i = e₂.b :=
      (hzz₂ i hic).1 (by rw [hh₂, sub_self, inner_zero_right])
    refine ⟨x, y, ?_, ((hspec x).2.2.2 i hic).2 (by rw [hxa, hxb]; exact hend₁),
      ((hspec y).2.2.2 i hic).2 (by rw [hya, hyb]; exact hend₂)⟩
    rintro rfl
    have hseg : p j₁ ∈ segment ℝ (p e₂.a) (p e₂.b) := by
      rw [← hya, ← hyb, hxa, hxb]
      exact e₁.face j₁ (show e₁.height (p j₁) = 0 by rw [hh₁]; exact hz₁)
    have h0 := b2_height_seg e₂ _ hseg
    rw [hh₂] at h0
    linarith
  -- a noncorner lies strictly inside an edge
  have hside : ∀ i, i ∉ corners → ∃ x : Fin m, (edges x).height (p i) = 0 ∧
      0 < (edges x).along (p i) ∧ (edges x).along (p i) < (edges x).length := by
    intro i hi
    have hic : p i ∈ convexHull ℝ (p '' {j | j ≠ i}) := by
      by_contra hc
      exact hi ((hcorner i).2 hc)
    obtain ⟨n, j, hn, hji, hs, hz⟩ := phase2_noncorner_support p h i hic
    obtain ⟨e, hab, ca, cb, hh, hzz⟩ := phase2_supporting_face p hp i j hji n hn hs hz
    obtain ⟨x, hxa, hxb⟩ := hsurj e ⟨hab, ca, cb, hzz⟩
    have hseg : p i ∈ segment ℝ (p (edges x).a) (p (edges x).b) := by
      rw [hxa, hxb]
      exact e.face i (show e.height (p i) = 0 by rw [hh, sub_self, inner_zero_right])
    obtain ⟨t, ht0, ht1, hpt⟩ := b2_seg (edges x) (p i) hseg
    have hL := (edges x).length_pos
    have htne0 : t ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_smul, add_zero] at hpt
      exact hi (hp hpt ▸ (hcorner _).2 (hspec x).2.1)
    have htne1 : t ≠ 1 := by
      rintro rfl
      rw [one_mul, ← (edges x).stop] at hpt
      exact hi (hp hpt ▸ (hcorner _).2 (hspec x).2.2.1)
    have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne0)
    have htl : t < 1 := lt_of_le_of_ne ht1 htne1
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [hpt]
      exact b2_height_line _ _
    · rw [hpt, b2_along_line]
      exact mul_pos htp hL
    · rw [hpt, b2_along_line]
      nlinarith
  -- some edge
  have hk0 : 0 < k := by omega
  obtain ⟨x0⟩ : Nonempty (Fin m) := by
    by_cases hi0 : (⟨0, hk0⟩ : Fin k) ∈ corners
    · obtain ⟨x, -, -, -, -⟩ := hinc _ hi0
      exact ⟨x⟩
    · obtain ⟨x, -⟩ := hside _ hi0
      exact ⟨x⟩
  have hall : ∀ i, ∃ x : Fin m, i ∉ corners → (edges x).height (p i) = 0 ∧
      0 < (edges x).along (p i) ∧ (edges x).along (p i) < (edges x).length := by
    intro i
    by_cases hi : i ∈ corners
    · exact ⟨x0, fun h' => absurd hi h'⟩
    · obtain ⟨x, hx⟩ := hside i hi
      exact ⟨x, fun _ => hx⟩
  choose edgeAt hedgeAt using hall
  -- no two listed edges share their corner pair
  have huniqE : ∀ x y : Fin m, x ≠ y →
      (edges y).height (p (edges x).a) < 0 ∨ (edges y).height (p (edges x).b) < 0 := by
    intro x y hxy
    by_contra hcon
    have ha0 : (edges y).height (p (edges x).a) = 0 :=
      le_antisymm ((edges y).supports _) (not_lt.1 fun hh => hcon (Or.inl hh))
    have hb0 : (edges y).height (p (edges x).b) = 0 :=
      le_antisymm ((edges y).supports _) (not_lt.1 fun hh => hcon (Or.inr hh))
    obtain ⟨hlt, ca, cb, -⟩ := hspec x
    obtain ⟨hlt', -, -, hz'⟩ := hspec y
    rcases (hz' _ ca).1 ha0 with h1 | h1 <;> rcases (hz' _ cb).1 hb0 with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
    · exact hxy (huniq x y h1 h2)
    · rw [h1, h2] at hlt
      exact lt_irrefl _ (hlt.trans hlt')
    · exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
  -- a corner strictly below the edge `x0`
  have hneg : ∃ c, c ∈ corners ∧ (edges x0).height (p c) < 0 := by
    set e := edges x0 with he
    obtain ⟨l, -, hlmin⟩ := (Finset.univ : Finset (Fin k)).exists_min_image (fun l => e.height (p l))
      ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    have hlneg : e.height (p l) < 0 := by
      refine lt_of_le_of_ne (e.supports l) (fun hl0 => h.1.2 ?_)
      have hall0 : ∀ r, e.height (p r) = 0 := fun r =>
        le_antisymm (e.supports r) (hl0 ▸ hlmin r (Finset.mem_univ _))
      rw [collinear_iff_of_mem (p₀ := p e.a) (Set.mem_range_self e.a)]
      refine ⟨e.u, ?_⟩
      rintro _ ⟨r, rfl⟩
      obtain ⟨t, -, -, ht⟩ := b2_seg e (p r) (e.face r (hall0 r))
      exact ⟨t * e.length, by rw [ht, vadd_eq_add, add_comm]⟩
    obtain ⟨c, hcM, hcmin⟩ := (Finset.univ.filter (fun r => e.height (p r) = e.height (p l))).exists_min_image
      (fun r => e.along (p r)) ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hcl : e.height (p c) = e.height (p l) := (Finset.mem_filter.1 hcM).2
    have hdiff : ∀ r, inner ℝ (-e.n) (p r - p c) = e.height (p c) - e.height (p r) := by
      intro r
      rw [inner_neg_left, bf_sub3 e.n (p r) (p c) (p e.a)]
      show -(e.height (p r) - e.height (p c)) = _
      ring
    refine ⟨c, (hcorner c).2 ?_, hcl ▸ hlneg⟩
    refine bf_lex_not_mem p c (-e.n) e.u (p c) (p c) ?_ ?_
    · simp
    · intro r hrc
      rw [hdiff r]
      have hmin := hlmin r (Finset.mem_univ _)
      rcases lt_or_eq_of_le (hcl ▸ hmin : e.height (p c) ≤ e.height (p r)) with hlt | heq
      · left
        linarith
      · right
        refine ⟨by rw [heq]; ring, ?_⟩
        have hrM : r ∈ Finset.univ.filter (fun r => e.height (p r) = e.height (p l)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ hcl⟩
        have hle := hcmin r hrM
        rcases lt_or_eq_of_le hle with hlt | heq'
        · rw [bf_sub3 e.u (p r) (p c) (p e.a)]
          show 0 < e.along (p r) - e.along (p c)
          linarith
        · exfalso
          have hn0 : inner ℝ e.n (p r - p c) = 0 := by
            rw [bf_sub3 e.n (p r) (p c) (p e.a)]
            show e.height (p r) - e.height (p c) = 0
            rw [heq]
            ring
          have hu0 : inner ℝ e.u (p r - p c) = 0 := by
            rw [bf_sub3 e.u (p r) (p c) (p e.a)]
            show e.along (p r) - e.along (p c) = 0
            rw [heq']
            ring
          have hw := bf_perp e.n e.u (p r - p c) e.unit_n e.unit_u
            (by rw [real_inner_comm]; exact e.orthogonal) hn0
          rw [hu0, zero_smul, sub_eq_zero] at hw
          exact hrc (hp hw)
  obtain ⟨c, hc, hcneg⟩ := hneg
  have hA : ∀ x, p (edges x).a ∈ p '' (↑corners : Set (Fin k)) := fun x =>
    ⟨_, Finset.mem_coe.2 ((hcorner _).2 (hspec x).2.1), rfl⟩
  have hB : ∀ x, p (edges x).b ∈ p '' (↑corners : Set (Fin k)) := fun x =>
    ⟨_, Finset.mem_coe.2 ((hcorner _).2 (hspec x).2.2.1), rfl⟩
  have hsc := phase2_scale_bounds (p '' (↑corners : Set (Fin k))) (corners.finite_toSet.image p)
    ⟨edges x0, c, hA x0, hB x0, ⟨c, Finset.mem_coe.2 hc, rfl⟩, hcneg⟩
  exact ⟨{
    boundary := h
    corners := corners
    corner_iff := hcorner
    m := m
    edges := edges
    edgeAt := edgeAt
    ends := fun x => ⟨(hcorner _).2 (hspec x).2.1, (hcorner _).2 (hspec x).2.2.1⟩
    corner_on_edge := fun x i hi => (hspec x).2.2.2 i ((hcorner i).1 hi)
    unique_edge := huniqE
    incident := hinc
    side := fun i hi => hedgeAt i hi
    diameter_pos := hsc.1
    clearance_pos := hsc.2.1
    clearance_le_diameter := hsc.2.2.1
    dist_le_diameter := fun i hi j hj =>
      hsc.2.2.2.1 _ ⟨i, Finset.mem_coe.2 hi, rfl⟩ _ ⟨j, Finset.mem_coe.2 hj, rfl⟩
    clearance_le_depth := fun x i hi hh =>
      hsc.2.2.2.2 (edges x) i (hA x) (hB x) ⟨i, Finset.mem_coe.2 hi, rfl⟩ hh }⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
