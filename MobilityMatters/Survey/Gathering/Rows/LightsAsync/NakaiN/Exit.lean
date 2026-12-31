module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.Rule
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Nakai et al., every team: the switch to the line phase (hub task 1970, piece Exit)

[Nakai2021Asynchronous] Lemma 14 and Corollary 1, pp.21-22, for every team: during one simulated
round of ElectOneLDS on a configuration `p` that is not collinear, robot `i` travels from `p i`
towards its stop point `s i` (on the segment to an allowed destination, or `s i = p i`), and a
snapshot shows it at some `y i` on the way.  If the snapshot is collinear, every stop point is on
its line, so the robots still moving land on the line the line phase starts from.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Plane

/-! ## Lines as level sets of a cross product -/

theorem exit_cross_sub (u a b : P) : Nakai.cross u (a - b) = Nakai.cross u a - Nakai.cross u b := by
  unfold Nakai.cross; simp only [PiLp.sub_apply]; ring

/-- The cross product with `u` is affine along a segment. -/
theorem exit_cross_seg (u : P) {p q z : P} (hz : z ∈ segment ℝ p q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      Nakai.cross u z = a * Nakai.cross u p + b * Nakai.cross u q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, ?_⟩
  unfold Nakai.cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- A collinear set lies on a line `cross u · = k` with `u ≠ 0`. -/
theorem exit_col_line {B : Finset P} (hB : Col B) :
    ∃ u : P, u ≠ 0 ∧ ∃ k : ℝ, ∀ z ∈ B, Nakai.cross u z = k := by
  by_cases h : ∃ a ∈ B, ∃ b ∈ B, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    refine ⟨b - a, sub_ne_zero.2 (Ne.symm hab), Nakai.cross (b - a) a, fun z hz => ?_⟩
    have h0 := hB a ha b hb z hz
    unfold Nakai.orient at h0
    rw [exit_cross_sub] at h0
    linarith
  · push_neg at h
    refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h1
      have := congrArg (fun v : P => v 0) h1
      simp at this
    · by_cases hne : B.Nonempty
      · refine ⟨Nakai.cross (EuclideanSpace.single 0 1) hne.choose, fun z hz => ?_⟩
        rw [h z hz hne.choose hne.choose_spec]
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩

/-- A set on a line `cross u · = k` with `u ≠ 0` is collinear. -/
theorem exit_line_col {B : Finset P} {u : P} (hu : u ≠ 0) {k : ℝ}
    (h : ∀ z ∈ B, Nakai.cross u z = k) : Col B := by
  intro a ha b hb c hc
  have h1 := h a ha
  have h2 := h b hb
  have h3 := h c hc
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hu
    ext i
    fin_cases i
    · simpa using hh.1
    · simpa using hh.2
  unfold Nakai.cross at h1 h2 h3
  have e0 : u 0 * Nakai.orient a b c = 0 := by
    unfold Nakai.orient Nakai.cross
    simp only [PiLp.sub_apply]
    linear_combination (b 0 - a 0) * (h3 - h1) - (c 0 - a 0) * (h2 - h1)
  have e1 : u 1 * Nakai.orient a b c = 0 := by
    unfold Nakai.orient Nakai.cross
    simp only [PiLp.sub_apply]
    linear_combination (b 1 - a 1) * (h3 - h1) - (c 1 - a 1) * (h2 - h1)
  rcases hu' with h0 | h0
  · exact (mul_eq_zero.1 e0).resolve_left h0
  · exact (mul_eq_zero.1 e1).resolve_left h0

/-! ## Hull vertices -/

/-- The occupied points lie in the hull of the vertices (finite Krein-Milman). -/
theorem exit_subset_hull_verts (A : Finset P) :
    (A : Set P) ⊆ convexHull ℝ (↑(verts A) : Set P) := by
  have hK : IsCompact (convexHull ℝ (A : Set P)) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) A.finite_toSet
  have hext : Set.extremePoints ℝ (convexHull ℝ (A : Set P)) ⊆ (↑(verts A) : Set P) := by
    intro x hx
    have hxA : x ∈ A := extremePoints_convexHull_subset hx
    have h2 := (Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      (convex_convexHull ℝ (A : Set P))).1 hx
    simp only [verts, Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨hxA, fun hin => h2.2 ?_⟩
    refine convexHull_mono ?_ hin
    intro z hz
    simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff] at hz ⊢
    exact ⟨subset_convexHull ℝ _ hz.1, hz.2⟩
  have hkm := closure_convexHull_extremePoints hK (convex_convexHull ℝ (A : Set P))
  intro x hx
  have hx' : x ∈ convexHull ℝ (A : Set P) := subset_convexHull ℝ _ hx
  rw [← hkm] at hx'
  have hcl : IsClosed (convexHull ℝ (↑(verts A) : Set P)) :=
    Set.Finite.isClosed_convexHull (𝕜 := ℝ) (verts A).finite_toSet
  exact (closure_minimal (convexHull_mono hext) hcl) hx'

theorem exit_verts_subset (A : Finset P) : verts A ⊆ A := Finset.filter_subset _ _

theorem exit_verts_nonempty {A : Finset P} (hA : A.Nonempty) : (verts A).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨x, hx⟩ := hA
  have := exit_subset_hull_verts A hx
  rw [h] at this
  simp at this

/-- The successor of a vertex is a point of the set. -/
theorem exit_succV_mem {A : Finset P} {v : P} (hv : v ∈ A) : succV A v ∈ A := by
  unfold succV
  split_ifs with h
  · exact exit_verts_subset A h.choose_spec.1
  · exact hv

/-- A vertex that is the successor of another one has it as its predecessor. -/
theorem exit_predV_succV {A : Finset P} {v' : P} (hv' : v' ∈ verts A) (hne : succV A v' ≠ v') :
    predV A (succV A v') = v' := by
  set v := succV A v' with hvdef
  have hspec : ∀ u, succV A u = v → v ≠ u →
      ∀ y ∈ verts A, y ≠ u → y ≠ v → 0 < Nakai.orient u v y := by
    intro u hu hvu
    unfold succV at hu
    split_ifs at hu with hh
    · rw [← hu]; exact hh.choose_spec.2.2
    · exact absurd hu.symm hvu
  have hex : ∃ u ∈ verts A, u ≠ v ∧ succV A u = v := ⟨v', hv', Ne.symm hne, rfl⟩
  unfold predV
  rw [dif_pos hex]
  obtain ⟨hu1, hu2, hu3⟩ := hex.choose_spec
  by_contra hcu
  have a1 := hspec _ hu3 (Ne.symm hu2) v' hv' (Ne.symm hcu) (Ne.symm hne)
  have a2 := hspec v' rfl hne _ hu1 hcu hu2
  have : Nakai.orient v' v hex.choose = - Nakai.orient hex.choose v v' := by
    unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
  linarith

/-- In an asymmetric contractible round, a robot at the right end of a chosen edge stays. -/
theorem exit_chosen_stays {A : Finset P} {v d : P} (hS : ¬ Sym A) (hC : Contr A)
    (hv : ChosenE A v) (hd : ElectDest A v d) : d = v := by
  unfold ElectDest at hd
  rw [if_neg hS, if_pos hC] at hd
  split_ifs at hd with hex
  · exfalso
    obtain ⟨v', hv', hseg, hne⟩ := hex
    have hvA : v ∈ verts A := hv.1
    have hv'A : v' ∈ A := exit_verts_subset A hv'.1
    by_cases hw : succV A v' = v
    · have hp := exit_predV_succV hv'.1 (by rw [hw]; exact hne)
      rw [hw] at hp
      exact hv.2.2 (hp ▸ hv'.2.1)
    · have hvx : v ∉ convexHull ℝ (↑(A.erase v) : Set P) := (Finset.mem_filter.1 hvA).2
      apply hvx
      refine segment_subset_convexHull ?_ ?_ hseg
      · simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨hv'A, Ne.symm hne⟩
      · simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨exit_succV_mem hv'A, hw⟩
  · exact hd

/-! ## The algebra of one traveller -/

/-- A traveller from `p` towards a point `c` of the line, stopping at `s` and seen at `y` on the
line, stops on the line. -/
theorem exit_on_line (u : P) (k : ℝ) {p c s y : P} (hc : Nakai.cross u c = k)
    (hs : s ∈ segment ℝ p c) (hy : y ∈ segment ℝ p s) (hyl : Nakai.cross u y = k) :
    Nakai.cross u s = k := by
  obtain ⟨a, b, ha, hb, hab, hs'⟩ := exit_cross_seg u hs
  obtain ⟨g, e, hg, he, hge, hy'⟩ := exit_cross_seg u hy
  rw [hc] at hs'
  rw [hs'] at hy'
  have key : (g + e * a) * (Nakai.cross u p - k) = 0 := by
    have h1 : g + e * a + e * b = 1 := by linear_combination hge + e * hab
    have E := hy'.symm.trans hyl
    linear_combination E - k * h1
  rcases mul_eq_zero.1 key with h | h
  · have hg0 : g = 0 := by nlinarith [mul_nonneg he ha]
    have hea : e * a = 0 := by linarith
    have he1 : e = 1 := by linarith
    have ha0 : a = 0 := by rw [he1] at hea; linarith
    have hb1 : b = 1 := by linarith
    rw [hs', ha0, hb1]; ring
  · rw [hs']
    have : Nakai.cross u p = k := by linarith
    rw [this]; linear_combination k * hab

/-- A traveller from `p` towards `c` seen on a line that misses `c` started on the far side. -/
theorem exit_far_side (u : P) (k : ℝ) {p c s y : P} (hc : Nakai.cross u c ≠ k)
    (hs : s ∈ segment ℝ p c) (hy : y ∈ segment ℝ p s) (hyl : Nakai.cross u y = k) :
    (Nakai.cross u p - k) * (Nakai.cross u c - k) ≤ 0 := by
  obtain ⟨a, b, ha, hb, hab, hs'⟩ := exit_cross_seg u hs
  obtain ⟨g, e, hg, he, hge, hy'⟩ := exit_cross_seg u hy
  rw [hs'] at hy'
  have hc' : Nakai.cross u c - k ≠ 0 := sub_ne_zero.2 hc
  have key : (g + e * a) * (Nakai.cross u p - k) + e * b * (Nakai.cross u c - k) = 0 := by
    have h1 : g + e * a + e * b = 1 := by linear_combination hge + e * hab
    have E := hy'.symm.trans hyl
    linear_combination E - k * h1
  have hpos : 0 ≤ e * b := mul_nonneg he hb
  by_cases hz : g + e * a = 0
  · exfalso
    have hg0 : g = 0 := by nlinarith [mul_nonneg he ha]
    have he1 : e = 1 := by linarith
    have ha0 : a = 0 := by rw [he1] at hz; linarith
    have hb1 : b = 1 := by linarith
    rw [hz, he1, hb1] at key
    apply hc'; linarith
  · have hgpos : 0 < g + e * a := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have : (g + e * a) * ((Nakai.cross u p - k) * (Nakai.cross u c - k)) =
        - (e * b) * (Nakai.cross u c - k) ^ 2 := by linear_combination (Nakai.cross u c - k) * key
    have h2 : - (e * b) * (Nakai.cross u c - k) ^ 2 ≤ 0 := by
      have := sq_nonneg (Nakai.cross u c - k); nlinarith
    by_contra hneg
    push_neg at hneg
    nlinarith

/-- **Corollary 1 (p.22), every team**: a collinear snapshot taken during an ElectOneLDS round
lies on one line with all the stop points of the round. -/
theorem exit_line {n : ℕ} {p s y : Fin n → P} (hp : ¬ Col (Finset.univ.image p))
    (hs : ∀ i, s i = p i ∨
      ∃ d, ElectDest (Finset.univ.image p) (p i) d ∧ s i ∈ segment ℝ (p i) d)
    (hy : ∀ i, y i ∈ segment ℝ (p i) (s i)) (hcol : Col (Finset.univ.image y)) :
    Col (Finset.univ.image y ∪ Finset.univ.image s) := by
  set A := Finset.univ.image p with hA
  obtain ⟨u, hu, k, hk⟩ := exit_col_line hcol
  have hyk : ∀ i, Nakai.cross u (y i) = k := fun i =>
    hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- robots that stay
  have hstay : ∀ i, s i = p i → Nakai.cross u (s i) = k := by
    intro i hi
    have h1 := hy i
    rw [hi, segment_same, Set.mem_singleton_iff] at h1
    rw [hi, ← h1]; exact hyk i
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hp; rw [h]; intro a ha; simp at ha
  have hrobot : ∀ x ∈ A, ∃ i, p i = x := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    exact ⟨i, hi⟩
  -- every stop point is on the line
  have hsk : ∀ i, Nakai.cross u (s i) = k := by
    by_cases hS : Sym A
    · -- symmetric: every traveller goes along a radius to the centre `hc A`
      have hrad : ∀ i, s i ∈ segment ℝ (p i) (hc A) := by
        intro i
        rcases hs i with h | ⟨d, hd, hsd⟩
        · rw [h]; exact left_mem_segment ℝ _ _
        · unfold ElectDest at hd
          rw [if_pos hS] at hd
          split_ifs at hd
          · rw [← hd]; exact hsd
          · rw [hd, segment_same, Set.mem_singleton_iff] at hsd
            rw [hsd]; exact left_mem_segment ℝ _ _
      by_cases hck : Nakai.cross u (hc A) = k
      · exact fun i => exit_on_line u k hck (hrad i) (hy i) (hyk i)
      · exfalso
        have hside : ∀ x ∈ A, (Nakai.cross u x - k) * (Nakai.cross u (hc A) - k) ≤ 0 := by
          intro x hx
          obtain ⟨i, rfl⟩ := hrobot x hx
          exact exit_far_side u k hck (hrad i) (hy i) (hyk i)
        have hconv : Convex ℝ {z : P | (Nakai.cross u z - k) * (Nakai.cross u (hc A) - k) ≤ 0} := by
          intro x hx z hz a b ha hb hab
          simp only [Set.mem_setOf_eq] at hx hz ⊢
          have e : Nakai.cross u (a • x + b • z) - k =
              a * (Nakai.cross u x - k) + b * (Nakai.cross u z - k) := by
            have hk' : k = a * k + b * k := by rw [← add_mul, hab, one_mul]
            unfold Nakai.cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (-1 : ℝ) * hk'
          rw [e, add_mul, mul_assoc, mul_assoc]
          nlinarith [mul_nonneg ha (neg_nonneg.2 hx), mul_nonneg hb (neg_nonneg.2 hz)]
        have hsub : (↑(verts A) : Set P) ⊆
            {z : P | (Nakai.cross u z - k) * (Nakai.cross u (hc A) - k) ≤ 0} := by
          intro z hz
          exact hside z (exit_verts_subset A hz)
        have hcen : hc A ∈ convexHull ℝ (↑(verts A) : Set P) :=
          ThreeColourGeometry.centre_mem_hull (exit_verts_nonempty hAne)
        have h2 := convexHull_min hsub hconv hcen
        simp only [Set.mem_setOf_eq] at h2
        have : Nakai.cross u (hc A) - k = 0 := by nlinarith [sq_nonneg (Nakai.cross u (hc A) - k)]
        exact hck (by linarith)
    · by_cases hC : Contr A
      · -- asymmetric contractible: travellers go along chosen edges to their right ends
        intro i
        rcases hs i with h | ⟨d, hd, hsd⟩
        · exact hstay i h
        · have hd' := hd
          unfold ElectDest at hd
          rw [if_neg hS, if_pos hC] at hd
          split_ifs at hd with hex
          · obtain ⟨v, hv, -, -, hdv⟩ := hd
            rw [hdv] at hsd
            obtain ⟨j, hj⟩ := hrobot v (exit_verts_subset A hv.1)
            have hvk : Nakai.cross u v = k := by
              rcases hs j with h | ⟨d', hd'', hsd'⟩
              · rw [← hj, ← h]; exact hstay j h
              · rw [hj] at hd'' hsd'
                have := exit_chosen_stays hS hC hv hd''
                rw [this, segment_same, Set.mem_singleton_iff] at hsd'
                have h2 : s j = p j := by rw [hsd', hj]
                rw [← hj, ← h2]; exact hstay j h2
            exact exit_on_line u k hvk hsd (hy i) (hyk i)
          · rw [hd, segment_same, Set.mem_singleton_iff] at hsd
            exact hstay i hsd
      · -- asymmetric non-contractible: the vertices do not move, so the snapshot is not collinear
        exfalso
        have hvk : ∀ v ∈ verts A, Nakai.cross u v = k := by
          intro v hv
          obtain ⟨j, hj⟩ := hrobot v (exit_verts_subset A hv)
          rcases hs j with h | ⟨d, hd, hsd⟩
          · rw [← hj, ← h]; exact hstay j h
          · unfold ElectDest at hd
            rw [if_neg hS, if_neg hC, hj, if_pos hv] at hd
            rw [hj, hd, segment_same, Set.mem_singleton_iff] at hsd
            have h2 : s j = p j := by rw [hsd, hj]
            rw [← hj, ← h2]; exact hstay j h2
        have hconv : Convex ℝ {z : P | Nakai.cross u z = k} := by
          intro x hx z hz a b ha hb hab
          simp only [Set.mem_setOf_eq] at hx hz ⊢
          unfold Nakai.cross at hx hz ⊢
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show k = (a + b) * k by rw [hab]; ring]
          linear_combination a * hx + b * hz
        have hall : ∀ x ∈ A, Nakai.cross u x = k := fun x hx =>
          convexHull_min (fun z hz => hvk z hz) hconv (exit_subset_hull_verts A hx)
        exact hp (exit_line_col hu hall)
  refine exit_line_col hu (k := k) fun z hz => ?_
  rcases Finset.mem_union.1 hz with h | h
  · exact hk z h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact hsk i

end MobilityMatters.Survey.Gathering.NakaiN
