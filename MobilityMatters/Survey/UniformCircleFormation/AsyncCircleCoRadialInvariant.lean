module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCoradialSedOfExt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCoradialCosLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CoradialRegularOnsecCommon

@[expose] public section

/-!
# configuration classes and the invariant interface

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 19–20 (smallest enclosing disk,
Half-disk, Co-radial), §5.2 Theorem 5.2.4 pp. 41–42, Lemma 5.3.5 pp. 59–61. Subtask of #986.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 and Lemma 5.3.5 | `coRadial_theta_self` | PROVED |
| §4.1 and Lemma 5.3.5 | `coRadial_minGap_nonneg` | PROVED |
| §4.1 and Lemma 5.3.5 | `coRadial_fixed_disk` | PROVED |
| §4.1 and Lemma 5.3.5 | `coRadial_regular_onSEC` | PROVED |
| Theorem 5.2.4 | `coRadial_preRegular_not_coRadial` | PROVED |

`coRadial_fixed_disk`: the robots on `SEC` keep their positions (`exterior`), every path stays
in the old disk (`bounds`), so the disk is fixed (`coRadial_sed_of_ext`, a thin application of the shared
`dupCoradial_sed_of_ext`). For
Half-disk, the outermost robot of each original ray stays on that ray (`anchors`); a positive
multiple keeps the sign of `cross`, so a principal line of the new set is one of the old set.

`coRadial_regular_onSEC` uses `acc_poly_center` (the SED of a regular polygon).

`coRadial_preRegular_not_coRadial` (Theorem 5.2.4): the marked edges of the supporting polygon
cover `S` and every point of `S` lies in the polygon (`coRadial_preRegular_polygon`, the edge
argument of `preRegular_not_inSED3`). The centre `c` of `SED(S)` lies strictly inside every edge
line, since otherwise that line would be a principal line (Half-disk, excluded by hypothesis).
A ray from a strictly interior point leaves the convex polygon only once, so two points of `S`
on one ray from `c` coincide. Not Central keeps the two points away from `c`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Two points on the same ray from the reference centre. -/
abbrev CoRadialRay (S : Finset P) (a b : P) : Prop :=
  SameRay ℝ (a - center S) (b - center S)

/-- An outermost robot on its original ray. -/
def CoRadialRayAnchor {n : ℕ} (S : Finset P) (x₀ : Fin n → P) (i : Fin n) : Prop :=
  ∀ j, CoRadialRay S (x₀ i) (x₀ j) → dist (x₀ j) (center S) ≤ dist (x₀ i) (center S)

/-- The path invariant for a frozen Co-radial start. The reference set and positions stay fixed.
The only rays that can be shared are original rays, on which radial order is preserved. -/
structure CoRadialPathInvariant {n : ℕ} (S : Finset P) (x₀ x : Fin n → P)
    (p : Fin n → Set P) : Prop where
  away : ∀ i q, q ∈ p i → q ≠ center S
  bounds : ∀ i q, q ∈ p i → dist q (center S) ≤ radius S
  exterior : ∀ i, OnSEC S (x₀ i) → p i = {x₀ i}
  anchors : ∀ i, CoRadialRayAnchor S x₀ i → ∀ q ∈ p i, CoRadialRay S (x₀ i) q
  angle_bound : ∀ i q, q ∈ p i → theta S (x₀ i) q ≤ minGap S / 3
  overlap : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j, CoRadialRay S q q' →
    CoRadialRay S (x₀ i) q ∧ CoRadialRay S (x₀ j) q'
  order : ∀ i j, CoRadialRay S (x₀ i) (x₀ j) →
    dist (x₀ i) (center S) < dist (x₀ j) (center S) →
    ∀ q ∈ p i, CoRadialRay S (x₀ i) q →
    ∀ q' ∈ p j, CoRadialRay S (x₀ j) q' → dist q (center S) < dist q' (center S)
  root_endpoint : ∀ i, ∀ q ∈ p i, ¬ CoRadialRay S (x₀ i) q →
    ∀ q' ∈ p i, CoRadialRay S (x₀ i) q' → q' = x i
  turn_closest : ∀ i, ∀ q ∈ p i, ¬ CoRadialRay S (x₀ i) q →
    CoRadialRay S (x₀ i) (x i) → ∀ j, j ≠ i → CoRadialRay S (x i) (x j) →
    dist (x i) (center S) < dist (x j) (center S)
  active : ∀ i, p i = {x i} ∨
    ((InInt3 S (x i) ∨ (CoRadialRay S (x₀ i) (x i) ∧ ¬ CoRadialRayAnchor S x₀ i)) ∧
      p i ⊆ {q | InSED3 S q}) ∨
    (¬ CoRadialRayAnchor S x₀ i ∧
      ∀ q ∈ p i, CoRadialRay S (x₀ i) q ∧ radius S / 3 ≤ dist q (center S))

/-- At a point away from the centre, the angle to itself is zero. -/
theorem coRadial_theta_self (S : Finset P) {q : P} (hq : q ≠ center S) :
    theta S q q = 0 := by
  unfold theta
  exact EuclideanGeometry.angle_self_of_ne hq

/-- The minimum positive gap (or the empty-family default) is nonnegative. -/
theorem coRadial_minGap_nonneg (S : Finset P) : 0 ≤ minGap S := by
  unfold minGap
  dsimp only
  split
  · rename_i h
    exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.le
  · exact le_rfl

/-- The points of `S` on `SEC(S)` fix the smallest enclosing disk: a set inside
`SED(S)` that contains them has the same smallest enclosing disk. Thin application of
`dupCoradial_sed_of_ext` (Shared/DupCoradialSedOfExt). -/
theorem coRadial_sed_of_ext {S T : Finset P} (hS : S.Nonempty) (hT : T.Nonempty)
    (hcov : ∀ x ∈ T, dist x (center S) ≤ radius S) (hE : extPts S ⊆ T) :
    center T = center S ∧ radius T = radius S := dupCoradial_sed_of_ext hS hT hcov hE

/-- Two nonzero vectors on one ray lie on the same side of every line through the origin. -/
theorem coRadial_cross_sameRay {v a b : P} (h : SameRay ℝ a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hle : cross v b ≤ 0) : cross v a ≤ 0 := by
  obtain ⟨r₁, r₂, h₁, h₂, e⟩ := h.exists_pos ha hb
  have he := congrArg (cross v) e
  rw [ucf_cross_smul_right, ucf_cross_smul_right] at he
  by_contra hc
  have h3 := mul_pos h₁ (not_le.1 hc)
  have h4 := mul_nonpos_of_nonneg_of_nonpos h₂.le hle
  linarith

/-- Retaining the old SEC points keeps the disk fixed. Retaining every old ray also
keeps a configuration that was not Half-disk outside the Half-disk class. -/
theorem coRadial_fixed_disk {n : ℕ} {x₀ x : Fin n → P} {p : Fin n → Set P}
    (hn : 5 ≤ n) (h₀ : ¬ IsHalfDisk (Finset.univ.image x₀))
    (h₀away : ∀ i, x₀ i ≠ center (Finset.univ.image x₀))
    (hm : ∀ i, x i ∈ p i) (h : CoRadialPathInvariant (Finset.univ.image x₀) x₀ x p) :
    center (Finset.univ.image x) = center (Finset.univ.image x₀) ∧
    radius (Finset.univ.image x) = radius (Finset.univ.image x₀) ∧
    ¬ IsHalfDisk (Finset.univ.image x) := by
  classical
  set S₀ := Finset.univ.image x₀ with hS₀
  have hS₀ne : S₀.Nonempty :=
    ⟨x₀ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hSne : (Finset.univ.image x).Nonempty :=
    ⟨x ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcov : ∀ y ∈ Finset.univ.image x, dist y (center S₀) ≤ radius S₀ := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact h.bounds i (x i) (hm i)
  have hE : extPts S₀ ⊆ Finset.univ.image x := by
    intro y hy
    obtain ⟨hyS, hon⟩ := Finset.mem_filter.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hyS
    have hx := hm i
    rw [h.exterior i hon] at hx
    have hx' : x i = x₀ i := hx
    rw [← hx']
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hc, hr⟩ := coRadial_sed_of_ext hS₀ne hSne hcov hE
  refine ⟨hc, hr, ?_⟩
  rintro ⟨v, hv0, hv⟩
  apply h₀
  refine ⟨v, hv0, ?_⟩
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  have hne : ∀ j, x₀ j - center S₀ ≠ 0 := fun j => sub_ne_zero.2 (h₀away j)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => CoRadialRay S₀ (x₀ i) (x₀ j))
    (fun j => dist (x₀ j) (center S₀))
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, SameRay.refl (x₀ i - center S₀)⟩⟩
  have hia : CoRadialRay S₀ (x₀ i) (x₀ a) := (Finset.mem_filter.1 ha).2
  have hanchor : CoRadialRayAnchor S₀ x₀ a := by
    intro j hj
    exact hmax j (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hia.trans hj (fun h0 => absurd h0 (hne a))⟩)
  have hxa : CoRadialRay S₀ (x₀ a) (x a) := h.anchors a hanchor (x a) (hm a)
  have hxa0 : x a - center S₀ ≠ 0 := sub_ne_zero.2 (h.away a (x a) (hm a))
  have h1 : cross v (x a - center S₀) ≤ 0 := by
    have := hv (x a) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rwa [hc] at this
  have h2 := coRadial_cross_sameRay hxa (hne a) hxa0 h1
  exact coRadial_cross_sameRay hia (hne i) (hne a) h2

/-- Every vertex of a Regular configuration is on its SEC. -/
theorem coRadial_regular_onSEC {S : Finset P} (hn : 5 ≤ S.card) (h : IsRegular S) :
    ∀ q ∈ S, OnSEC S q := by
  exact dupCoradial_regular_onSEC hn h

open Real in
/-- The coordinate of `y - o` along the unit vector of angle `α`. -/
def coRadialPrj (o : P) (α : ℝ) (y : P) : ℝ :=
  (y.ofLp 0 - o.ofLp 0) * cos α + (y.ofLp 1 - o.ofLp 1) * sin α

open Real in
theorem coRadialPrj_vertex (o : P) (ρ φ : ℝ) (n i : ℕ) (α : ℝ) :
    coRadialPrj o α (polyVertex o ρ φ n i) = ρ * cos (φ + 2 * π * i / n - α) := by
  simp [coRadialPrj, polyVertex, cos_sub]; ring

theorem coRadialPrj_segment {o a b y : P} {α : ℝ} (hy : y ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      coRadialPrj o α y = s * coRadialPrj o α a + t * coRadialPrj o α b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  refine ⟨s, t, hs, ht, hst, ?_⟩
  simp only [coRadialPrj, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (o.ofLp 0 * Real.cos α + o.ofLp 1 * Real.sin α) * hst

open Real in
/-- `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2n - 3`. -/
theorem coRadial_cos_lt {n u : ℝ} (hn : 0 < n) (h1 : 3 ≤ |u|) (h2 : |u| ≤ 2 * n - 3) :
    cos (u * π / n) < cos (π / n) :=
  dupCoradial_cos_lt hn h1 h2

open Real in
/-- The supporting polygon of a Pre-regular set (edge argument of `preRegular_not_inSED3`):
along the outward normals `α j` (`j < m`) of the marked edges, every point of `S` is at most
`H` from the polygon centre `o`, and every point attains `H` on some marked edge. -/
theorem coRadial_preRegular_polygon {S : Finset P} (hS : 5 ≤ S.card) (hP : IsPreRegular S) :
    ∃ (o : P) (m : ℕ) (α : ℕ → ℝ) (H : ℝ),
      (∀ x ∈ S, ∃ j < m, coRadialPrj o (α j) x = H) ∧
      (∀ x ∈ S, ∀ j < m, coRadialPrj o (α j) x ≤ H) := by
  classical
  obtain ⟨-, o, ρ, φ, p, hρ, hev, hE⟩ := hP
  obtain ⟨m, hm⟩ := hev
  have hm3 : 3 ≤ m := by omega
  set n := S.card with hn
  have hpi := pi_pos
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hn0 : (0 : ℝ) < n := by rw [hnR]; linarith
  set C1 := cos (π / n) with hC1
  let V : ℕ → P := polyVertex o ρ φ n
  let α : ℕ → ℝ := fun j => φ + 2 * π * ((2 * j + p : ℕ) : ℝ) / n + π / n
  let seg : ℕ → Set P := fun j => segment ℝ (V (2 * j + p)) (V (2 * j + p + 1))
  have hv1 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) - 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hv2 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p + 1 : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) + 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hprj : ∀ j, ∀ y ∈ seg j, coRadialPrj o (α j) y = ρ * C1 := by
    intro j y hy
    obtain ⟨s, t, -, -, hst, h⟩ := coRadialPrj_segment (o := o) (α := α j) hy
    rw [h, coRadialPrj_vertex, coRadialPrj_vertex, hv1, hv2]
    have e1 : (4 * ((j : ℝ) - j) - 1) * π / n = -(π / n) := by ring
    have e2 : (4 * ((j : ℝ) - j) + 1) * π / n = π / n := by ring
    rw [e1, e2, cos_neg]
    linear_combination (ρ * C1) * hst
  have hlt : ∀ j k, j < m → k < m → j ≠ k → ∀ y ∈ seg k, coRadialPrj o (α j) y < ρ * C1 := by
    intro j k hj hk hjk y hy
    obtain ⟨s, t, hs, ht, hst, h⟩ := coRadialPrj_segment (o := o) (α := α j) hy
    rw [h, coRadialPrj_vertex, coRadialPrj_vertex, hv1, hv2]
    have hjR : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have hkR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hb : ∀ e : ℝ, (e = 1 ∨ e = -1) →
        3 ≤ |4 * ((k : ℝ) - j) + e| ∧ |4 * ((k : ℝ) - j) + e| ≤ 2 * n - 3 := by
      intro e he
      rcases lt_or_gt_of_ne hjk with h' | h'
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
        rw [abs_of_pos (by rcases he with rfl | rfl <;> linarith)]
        constructor <;> rcases he with rfl | rfl <;> linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [abs_of_neg (by rcases he with rfl | rfl <;> linarith)]
        constructor <;> rcases he with rfl | rfl <;> linarith
    obtain ⟨a1, a2⟩ := hb (-1) (Or.inr rfl)
    obtain ⟨b1, b2⟩ := hb 1 (Or.inl rfl)
    have A := coRadial_cos_lt hn0 a1 a2
    have B := coRadial_cos_lt hn0 b1 b2
    rw [← sub_eq_add_neg] at A
    have hA : ρ * cos ((4 * ((k : ℝ) - j) - 1) * π / n) < ρ * C1 := mul_lt_mul_of_pos_left A hρ
    have hB : ρ * cos ((4 * ((k : ℝ) - j) + 1) * π / n) < ρ * C1 := mul_lt_mul_of_pos_left B hρ
    set X := ρ * C1
    set a := ρ * cos ((4 * ((k : ℝ) - j) - 1) * π / n)
    set b := ρ * cos ((4 * ((k : ℝ) - j) + 1) * π / n)
    have hd : 0 < min (X - a) (X - b) := lt_min (by linarith) (by linarith)
    have h1 : min (X - a) (X - b) * s ≤ (X - a) * s :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs
    have h2 : min (X - a) (X - b) * t ≤ (X - b) * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    have hm' : min (X - a) (X - b) * s + min (X - a) (X - b) * t = min (X - a) (X - b) := by
      rw [← mul_add, hst, mul_one]
    have hX : X * s + X * t = X := by rw [← mul_add, hst, mul_one]
    nlinarith [h1, h2, hd, hm', hX]
  let A : ℕ → Finset P := fun j => S.filter fun x => x ∈ seg j
  have hAc : ∀ j, (A j).card = 2 := fun j => (hE j).1
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint A := by
    intro j hj k hk hjk
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    refine Finset.disjoint_left.2 fun y hyj hyk => ?_
    have h1 := hprj j y (Finset.mem_filter.1 hyj).2
    have h2 := hlt j k hj hk hjk y (Finset.mem_filter.1 hyk).2
    linarith
  have hsub : (Finset.range m).biUnion A ⊆ S :=
    Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _
  have hcard : ((Finset.range m).biUnion A).card = n := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun j _ => hAc j)]
    simp; omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  refine ⟨o, m, α, ρ * C1, fun x hx => ?_, fun x hx j hj => ?_⟩
  · rw [← heq] at hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
    exact ⟨j, Finset.mem_range.1 hj, hprj j x (Finset.mem_filter.1 hxj).2⟩
  · rw [← heq] at hx
    obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.1 hx
    by_cases hjk : j = k
    · subst hjk
      exact (hprj j x (Finset.mem_filter.1 hxk).2).le
    · exact (hlt j k hj (Finset.mem_range.1 hk) hjk x (Finset.mem_filter.1 hxk).2).le

/-- Flocchini et al., Theorem 5.2.4, from the supporting polygon and the centre of the SED. -/
theorem coRadial_preRegular_not_coRadial {S : Finset P} (hn : 5 ≤ S.card)
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) (h : IsPreRegular S) : ¬ IsCoRadial S := by
  classical
  obtain ⟨o, m, α, H, hon, hin⟩ := coRadial_preRegular_polygon hn h
  set c := center S with hcdef
  have L : ∀ (β : ℝ) (y : P), coRadialPrj o β y - coRadialPrj o β c =
      (y - c).ofLp 0 * Real.cos β + (y - c).ofLp 1 * Real.sin β := by
    intro β y
    simp only [coRadialPrj, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hcin : ∀ j < m, coRadialPrj o (α j) c < H := by
    intro j hj
    by_contra hge
    have hge' := not_lt.1 hge
    apply hh
    refine ⟨!₂[Real.sin (α j), -Real.cos (α j)], ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun w : P => w.ofLp 0) h0
      have h2 := congrArg (fun w : P => w.ofLp 1) h0
      simp at h1 h2
      have := Real.sin_sq_add_cos_sq (α j)
      nlinarith [h1, h2]
    · intro y hy
      have e : cross !₂[Real.sin (α j), -Real.cos (α j)] (y - c) =
          coRadialPrj o (α j) y - coRadialPrj o (α j) c := by
        rw [L]
        simp only [cross]
        simp
        ring
      rw [e]
      linarith [hin y hy j hj]
  rintro ⟨x, hx, y, hy, hxy, hray⟩
  obtain ⟨j, hj, hxj⟩ := hon x hx
  obtain ⟨k, hk, hyk⟩ := hon y hy
  have hjc := hcin j hj
  have hkc := hcin k hk
  have hx0 : x - c ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hc (show c ∈ S from h0 ▸ hx)
  have hy0 : y - c ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hc (show c ∈ S from h0 ▸ hy)
  obtain ⟨r₁, r₂, h₁, h₂, e⟩ := hray.exists_pos hx0 hy0
  have E : ∀ β, r₁ * (coRadialPrj o β x - coRadialPrj o β c) =
      r₂ * (coRadialPrj o β y - coRadialPrj o β c) := by
    intro β
    rw [L, L]
    have e0 := congrArg (fun w : P => w.ofLp 0) e
    have e1 := congrArg (fun w : P => w.ofLp 1) e
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at e0 e1
    linear_combination Real.cos β * e0 + Real.sin β * e1
  have Ej := E (α j)
  have Ek := E (α k)
  have hyj := hin y hy j hj
  have hxk := hin x hx k hk
  rw [hxj] at Ej
  rw [hyk] at Ek
  have hle1 : r₁ ≤ r₂ := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 hjc), mul_nonneg h₂.le (sub_nonneg.2 hyj)]
  have hle2 : r₂ ≤ r₁ := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 hkc), mul_nonneg h₁.le (sub_nonneg.2 hxk)]
  apply hxy
  rw [le_antisymm hle1 hle2] at e
  exact sub_left_inj.1 (smul_right_injective P h₂.ne' e)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
