module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidStruct

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c), shape of the configuration

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46, Lemmas 5.2.7, 5.2.15
pp. 42-44; supporting polygon / Pre-regular §4.1 p. 19. Subtask of #1289 (#1128, #1108).

In case (c) of Thm 5.2.19 the points on `SEC` form a regular `m`-gon `A_j` (one strong class) and the
other class has one internal point on each ray at angle `θ0 + α + 2πj/m`, `0 < α < 2π/m`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c), shape of `S` | `bcs_shape` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Coordinates of a polygon vertex relative to its centre: `polyVertex c r φ m j - c` has first coordinate `r cos(φ + 2πj/m)` and second coordinate `r sin(φ + 2πj/m)`. Used to compute distances and compare vertices in the case (c) shape. -/
theorem bcs_shape_vertex_coords (c : P) (r φ : ℝ) (m j : ℕ) :
    (polyVertex c r φ m j - c).ofLp 0 = r * Real.cos (φ + 2 * Real.pi * j / m) ∧
    (polyVertex c r φ m j - c).ofLp 1 = r * Real.sin (φ + 2 * Real.pi * j / m) := by
  rw [polyVertex, add_sub_cancel_left]
  constructor <;> first | rfl | simp

/-- For `0 ≤ r`, every vertex `polyVertex c r φ m j` lies at distance exactly `r` from the centre `c`. Follows from `bcs_shape_vertex_coords` and `sin² + cos² = 1`; it separates the `SEC` polygon from the strictly smaller internal rays in `bcs_shape`. -/
theorem bcs_shape_vertex_dist (c : P) (r φ : ℝ) (m j : ℕ) (hr : 0 ≤ r) :
    dist (polyVertex c r φ m j) c = r := by
  have hnorm (x : P) : ‖x‖ = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    first
    | simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_eq x)
    | simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using (PiLp.norm_eq_of_L2 x)
  obtain ⟨hcos, hsin⟩ := bcs_shape_vertex_coords c r φ m j
  rw [dist_eq_norm, hnorm, hcos, hsin]
  let t : ℝ := φ + 2 * Real.pi * j / m
  change Real.sqrt ((r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) = r
  have hsum : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsum, Real.sqrt_sq hr]

/-- For `0 < t < 2π`, `cos t ≠ 1`. In `bcs_shape_vertex_index` it is applied to `t = |u - v|`, where
`u` and `v` are the angles of the two vertices: there `cos |u - v| = 1` and `|u - v| < 2π`, so
`u = v`. -/
theorem bcs_shape_cos_ne_one {t : ℝ} (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    Real.cos t ≠ 1 := by
  intro h
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show t = t / 2 + t / 2 by ring, Real.cos_add] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (t / 2), pow_pos hsin 2]

/-- Vertices with the same centre `c` and the same angle offset `φ` determine their index: for
`i, j < m` and positive radii `r, s`, if `polyVertex c r φ m i = polyVertex c s φ m j` then `i = j`.
The radii may differ, so in `bcs_shape` it applies both to the polygon on `SEC` and to the internal
points at distances `d j`: each of these two sets has exactly `m` points, which gives the card count
for `S = A ∪ B`. -/
theorem bcs_shape_vertex_index {c : P} {r s φ : ℝ} {m i j : ℕ}
    (hi : i < m) (hj : j < m) (hr : 0 < r) (hs : 0 < s)
    (h : polyVertex c r φ m i = polyVertex c s φ m j) : i = j := by
  have hrs : r = s := by
    calc
      r = dist (polyVertex c r φ m i) c := (bcs_shape_vertex_dist c r φ m i hr.le).symm
      _ = dist (polyVertex c s φ m j) c := congrArg (fun x : P => dist x c) h
      _ = s := bcs_shape_vertex_dist c s φ m j hs.le
  subst s
  let u : ℝ := φ + 2 * Real.pi * i / m
  let v : ℝ := φ + 2 * Real.pi * j / m
  obtain ⟨hic, his⟩ := bcs_shape_vertex_coords c r φ m i
  obtain ⟨hjc, hjs⟩ := bcs_shape_vertex_coords c r φ m j
  have hcos : Real.cos u = Real.cos v := by
    apply mul_left_cancel₀ hr.ne'
    change r * Real.cos (φ + 2 * Real.pi * i / m) =
      r * Real.cos (φ + 2 * Real.pi * j / m)
    rw [← hic, ← hjc, h]
  have hsin : Real.sin u = Real.sin v := by
    apply mul_left_cancel₀ hr.ne'
    change r * Real.sin (φ + 2 * Real.pi * i / m) =
      r * Real.sin (φ + 2 * Real.pi * j / m)
    rw [← his, ← hjs, h]
  have hcos_sub : Real.cos (u - v) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith only [Real.sin_sq_add_cos_sq v]
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hspan (k : ℕ) (hk : k < m) :
      0 ≤ 2 * Real.pi * (k : ℝ) / m ∧ 2 * Real.pi * (k : ℝ) / m < 2 * Real.pi := by
    refine ⟨by positivity, (div_lt_iff₀ hm).2 ?_⟩
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) Real.two_pi_pos
  obtain ⟨hi₀, hi₂⟩ := hspan i hi
  obtain ⟨hj₀, hj₂⟩ := hspan j hj
  have habs : |u - v| < 2 * Real.pi := by
    apply abs_lt.2
    dsimp only [u, v]
    constructor <;> linarith only [hi₀, hi₂, hj₀, hj₂]
  have hcos_abs : Real.cos (|u - v|) = 1 := by
    by_cases hn : 0 ≤ u - v
    · rw [abs_of_nonneg hn, hcos_sub]
    · rw [abs_of_neg (lt_of_not_ge hn), Real.cos_neg, hcos_sub]
  have huv : u = v := by
    by_contra hn
    exact bcs_shape_cos_ne_one (abs_pos.mpr (sub_ne_zero.mpr hn)) habs hcos_abs
  change φ + 2 * Real.pi * (i : ℝ) / m = φ + 2 * Real.pi * (j : ℝ) / m at huv
  have hdiv : 2 * Real.pi * (i : ℝ) / m = 2 * Real.pi * (j : ℝ) / m :=
    add_left_cancel huv
  have hmul := congrArg (fun a : ℝ => a * (m : ℝ)) hdiv
  simp only [div_mul_cancel₀ _ hm.ne'] at hmul
  have hcast : (i : ℝ) = (j : ℝ) := mul_left_cancel₀ Real.two_pi_pos.ne' hmul
  exact_mod_cast hcast

/-- Case (c) shape: `S` is the regular `m`-gon `A_j` on `SEC` together with one internal point on
each ray at angle `θ0 + α + 2πj/m`. -/
theorem bcs_shape {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) {e : P} (he : e ∈ S)
    (heS : OnSEC S e) (hE : extPts S = strongClass S e) :
    ∃ (m : ℕ) (θ0 α : ℝ) (d : ℕ → ℝ), 3 ≤ m ∧ 0 < α ∧ α < 2 * Real.pi / m ∧
      (∀ j < m, 0 < d j ∧ d j < radius S) ∧
      S = (Finset.range m).image (fun j => polyVertex (center S) (radius S) θ0 m j) ∪
        (Finset.range m).image (fun j => polyVertex (center S) (d j) (θ0 + α) m j) := by
  classical
  obtain ⟨m, θ0, α, hcard, hαpos, hαlt, hA, hB, -⟩ :=
    bce_struct h5 hC h1 hH hc he heS hE
  have hm : 3 ≤ m := by omega
  have hR : 0 < radius S := pcd_radius_pos ⟨e, he⟩ hc
  let d (j : ℕ) : ℝ := if hj : j < m then (hB j hj).choose else 0
  have hd (j : ℕ) (hj : j < m) :
      0 < d j ∧ d j < radius S ∧ polyVertex (center S) (d j) (θ0 + α) m j ∈ S := by
    simpa only [d, dif_pos hj] using (hB j hj).choose_spec
  refine ⟨m, θ0, α, d, hm, hαpos, hαlt, fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩, ?_⟩
  let A := (Finset.range m).image (fun j => polyVertex (center S) (radius S) θ0 m j)
  let B := (Finset.range m).image (fun j => polyVertex (center S) (d j) (θ0 + α) m j)
  change S = A ∪ B
  have himage (r : ℕ → ℝ) (φ : ℝ) (hr : ∀ j < m, 0 < r j) :
      ((Finset.range m).image (fun j => polyVertex (center S) (r j) φ m j)).card = m := by
    calc
      _ = (Finset.range m).card := Finset.card_image_of_injOn (by
        intro i hi j hj hij
        have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        exact bcs_shape_vertex_index hi' hj' (hr i hi') (hr j hj') hij)
      _ = m := Finset.card_range m
  have hAc : A.card = m := himage (fun _ => radius S) θ0 (fun _ _ => hR)
  have hBc : B.card = m := himage d (θ0 + α) (fun j hj => (hd j hj).1)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.2 ?_
    intro x hxA hxB
    obtain ⟨i, _, hix⟩ := Finset.mem_image.1 hxA
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hxB
    have hj' := Finset.mem_range.1 hj
    have hdi := bcs_shape_vertex_dist (center S) (radius S) θ0 m i hR.le
    have hdj := bcs_shape_vertex_dist (center S) (d j) (θ0 + α) m j (hd j hj').1.le
    rw [hix] at hdi
    rw [hjx] at hdj
    exact (ne_of_lt (hd j hj').2.1) (hdj.symm.trans hdi)
  have hsub : A ∪ B ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hA j (Finset.mem_range.1 hj)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (hd j (Finset.mem_range.1 hj)).2.2
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_union_of_disjoint hdisj, hAc, hBc, hcard] <;> omega

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
