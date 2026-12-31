module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Regular hexagon edges as linear constraints (n = 6 companion continuum, #1204 piece G)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 p. 19 (supporting polygon), Lemma 5.2.30
pp. 53-54. Subtask of #1204 (#1185 G2). Class-neutral elementary geometry of the regular hexagon
`polyVertex o ρ φ 6`: with `φ` fixed, "`x` lies on edge `k`" is a system of linear (in)equalities
in `(x, o, ρ)`, so the feasible `(o, ρ, mover points)` form a convex set.

Proof of `hex_edge_of_ineq`: with `α` the normal angle of edge `k`, the neighbouring normals are at
`α ± π/3` and the endpoints at `α ∓ π/6`; writing `x - o = u n_k + w τ_k`, the edge line gives
`u = ρ √3/2` and the neighbour half-planes give `|w| ≤ ρ/2`, so
`x = s V_k + t V_{k+1}` with `s = (ρ - 2w)/(2ρ)`, `t = (ρ + 2w)/(2ρ)`.

| Source | Lean name | Status |
| --- | --- | --- |
| edge `k` = its line and the two neighbouring half-planes | `hex_edge_of_ineq` (converse of `supUnique_sv_eq`, `supUnique_sv_le`) | PROVED |
| a closed marked edge misses every open unmarked edge | `hex_edge_not_open` | PROVED |
| vertices are affine in `(o, ρ)` | `hex_vertex_affine` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- Vertex `j` of the regular hexagon `(o, ρ, φ)` is the point of the circle `(o, ρ)` at any
angle `β` given as equal to its angle `φ + 2πj/6`. Used in `hex_edge_of_ineq` to rewrite the
endpoints `V_k`, `V_{k+1}` of edge `k` at the angles `α ∓ π/6` before expanding `cos`, `sin`. -/
theorem hex_vtx_eq (o : P) (ρ φ : ℝ) (j : ℕ) (β : ℝ)
    (h : φ + 2 * Real.pi * (j : ℝ) / ((6 : ℕ) : ℝ) = β) :
    polyVertex o ρ φ 6 j = o + !₂[ρ * Real.cos β, ρ * Real.sin β] := by
  rw [← h]; rfl

/-- The unit normal of edge `j` of the regular hexagon with phase `φ` is the unit vector at any
angle `β` given as equal to its middle angle `φ + π(2j+1)/6`. Used in `hex_edge_of_ineq` to write
the normals of edges `k`, `k + 1`, `k + 5` at the angles `α`, `α + π/3`, `α - π/3 + 2π`. -/
theorem hex_nrm_eq (φ : ℝ) (j : ℕ) (β : ℝ)
    (h : φ + Real.pi * (2 * (j : ℝ) + 1) / ((6 : ℕ) : ℝ) = β) :
    polyEdgesNormal φ 6 j = !₂[Real.cos β, Real.sin β] := by
  rw [← h]; rfl

/-- Converse of `supUnique_sv_eq` and `supUnique_sv_le` for the regular hexagon (`ρ > 0`): a
point `x` on the line of edge `k` (inner product with its normal equal to the apothem
`ρ cos(π/6)`) and in the closed inner half-planes of the two neighbouring edges `k + 1`, `k + 5`
lies on the closed edge `k`. The convex weights are `s = (ρ - 2w)/(2ρ)`, `t = (ρ + 2w)/(2ρ)`,
with `w` the coordinate of `x - o` along the edge. So membership in an edge is a system of
linear (in)equalities in `(x, o, ρ)` for fixed `φ`. -/
theorem hex_edge_of_ineq (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (k : ℕ) {x : P}
    (h0 : inner ℝ (x - o) (polyEdgesNormal φ 6 k) = ρ * Real.cos (Real.pi / (6 : ℕ)))
    (h1 : inner ℝ (x - o) (polyEdgesNormal φ 6 (k + 1)) ≤ ρ * Real.cos (Real.pi / (6 : ℕ)))
    (h2 : inner ℝ (x - o) (polyEdgesNormal φ 6 (k + 5)) ≤ ρ * Real.cos (Real.pi / (6 : ℕ))) :
    x ∈ supEdge o ρ φ 6 k := by
  have hc : Real.cos (Real.pi / ((6 : ℕ) : ℝ)) = √3 / 2 := by
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.cos_pi_div_six]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = φ + Real.pi * (2 * (k : ℝ) + 1) / 6 := ⟨_, rfl⟩
  have hN0 := hex_nrm_eq φ k α (by rw [hα]; push_cast; ring)
  have hN1 : polyEdgesNormal φ 6 (k + 1) =
      !₂[Real.cos α * (1 / 2) - Real.sin α * (√3 / 2),
        Real.sin α * (1 / 2) + Real.cos α * (√3 / 2)] := by
    rw [hex_nrm_eq φ (k + 1) (α + Real.pi / 3) (by rw [hα]; push_cast; ring), Real.cos_add,
      Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hN5 : polyEdgesNormal φ 6 (k + 5) =
      !₂[Real.cos α * (1 / 2) + Real.sin α * (√3 / 2),
        Real.sin α * (1 / 2) - Real.cos α * (√3 / 2)] := by
    rw [hex_nrm_eq φ (k + 5) (α - Real.pi / 3 + 2 * Real.pi) (by rw [hα]; push_cast; ring),
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hV0 : polyVertex o ρ φ 6 k =
      o + !₂[ρ * (Real.cos α * (√3 / 2) + Real.sin α * (1 / 2)),
        ρ * (Real.sin α * (√3 / 2) - Real.cos α * (1 / 2))] := by
    rw [hex_vtx_eq o ρ φ k (α - Real.pi / 6) (by rw [hα]; push_cast; ring), Real.cos_sub,
      Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hV1 : polyVertex o ρ φ 6 (k + 1) =
      o + !₂[ρ * (Real.cos α * (√3 / 2) - Real.sin α * (1 / 2)),
        ρ * (Real.sin α * (√3 / 2) + Real.cos α * (1 / 2))] := by
    rw [hex_vtx_eq o ρ φ (k + 1) (α + Real.pi / 6) (by rw [hα]; push_cast; ring), Real.cos_add,
      Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
  rw [hc, hN0] at h0
  rw [hc, hN1] at h1
  rw [hc, hN5] at h2
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial] at h0 h1 h2
  simp at h0 h1 h2
  have pyth := Real.sin_sq_add_cos_sq α
  have hr : 0 < √3 := by positivity
  set C := Real.cos α
  set S := Real.sin α
  set w := -(x 0 - o 0) * S + (x 1 - o 1) * C with hw
  have k1 : √3 * (2 * w - ρ) ≤ 0 := by nlinarith
  have k2 : √3 * (-2 * w - ρ) ≤ 0 := by nlinarith
  have hw1 : 2 * w - ρ ≤ 0 := by nlinarith
  have hw2 : -2 * w - ρ ≤ 0 := by nlinarith
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set s := (ρ - 2 * w) / (2 * ρ) with hsdef
  set t := (ρ + 2 * w) / (2 * ρ) with htdef
  have hs : s * (2 * ρ) = ρ - 2 * w := by rw [hsdef]; field_simp
  have ht : t * (2 * ρ) = ρ + 2 * w := by rw [htdef]; field_simp
  have hst : s + t = 1 := by rw [hsdef, htdef]; field_simp; ring
  refine ⟨s, t, div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
    hst, ?_⟩
  rw [hV0, hV1]
  ext i
  fin_cases i
  · simp
    linear_combination (o 0 + ρ * C * √3 / 2) * hst + (S / 4) * hs - (S / 4) * ht - C * h0 +
      (x 0 - o 0) * pyth
  · simp
    linear_combination (o 1 + ρ * S * √3 / 2) * hst - (C / 4) * hs + (C / 4) * ht - S * h0 +
      (x 1 - o 1) * pyth

/-- For the regular hexagon (`ρ > 0`), a point of the closed edge `k` is not in the open edge
`e` when `k` and `e` have different parities: two edges meet at most in a shared vertex
(`polyEdge_inter`), and the open edge excludes its endpoints. Thus a point on a marked edge
cannot lie inside an unmarked edge, as `EdgeEmpty` requires. -/
theorem hex_edge_not_open (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {k e : ℕ}
    (hpar : k % 2 ≠ e % 2) {x : P} (hx : x ∈ supEdge o ρ φ 6 k) :
    x ∉ openSegment ℝ (polyVertex o ρ φ 6 e) (polyVertex o ρ φ 6 (e + 1)) := by
  intro hxe
  have h6 : 0 < 6 := by norm_num
  have hv : ∀ i j : ℕ, i % 6 = j % 6 → polyVertex o ρ φ 6 i = polyVertex o ρ φ 6 j := by
    intro i j h
    rw [polyVertex_mod o ρ φ h6 i, h, ← polyVertex_mod o ρ φ h6 j]
  have hxk : x ∈ segment ℝ (polyVertex o ρ φ 6 (k % 6)) (polyVertex o ρ φ 6 (k % 6 + 1)) := by
    rwa [hv (k % 6) k (by omega), hv (k % 6 + 1) (k + 1) (by omega)]
  have hxe' : x ∈ openSegment ℝ (polyVertex o ρ φ 6 (e % 6))
      (polyVertex o ρ φ 6 (e % 6 + 1)) := by
    rwa [hv (e % 6) e (by omega), hv (e % 6 + 1) (e + 1) (by omega)]
  have hne := polyVertex_succ_ne o φ (by norm_num : 3 ≤ 6) hρ (e % 6)
  have hL : x ≠ polyVertex o ρ φ 6 (e % 6) := by
    rintro rfl; exact hne (left_mem_openSegment_iff.1 hxe')
  have hR : x ≠ polyVertex o ρ φ 6 (e % 6 + 1) := by
    rintro rfl; exact hne (right_mem_openSegment_iff.1 hxe')
  rcases polyEdge_inter o φ (by norm_num) hρ (Nat.mod_lt k h6) (Nat.mod_lt e h6) hxk
      (openSegment_subset_segment _ _ _ hxe') with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩
  · omega
  · exact hL h2
  · exact hR (h2.trans (hv _ _ (by omega)))
  · exact hR (h2.trans (hv _ _ (by omega)))
  · exact hL h2

/-- With the phase `φ` fixed, each hexagon vertex is affine in the centre and radius: the
vertex of the polygon with centre `t • o₁ + (1 - t) • o₂` and radius `t ρ₁ + (1 - t) ρ₂` is the
same combination of the two vertices. Together with `hex_edge_of_ineq` this makes the edge
constraints linear in `(o, ρ)`. -/
theorem hex_vertex_affine (o₁ o₂ : P) (ρ₁ ρ₂ φ t : ℝ) (i : ℕ) :
    polyVertex (t • o₁ + (1 - t) • o₂) (t * ρ₁ + (1 - t) * ρ₂) φ 6 i =
      t • polyVertex o₁ ρ₁ φ 6 i + (1 - t) • polyVertex o₂ ρ₂ φ 6 i := by
  unfold polyVertex
  ext j
  fin_cases j <;> simp <;> ring

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
