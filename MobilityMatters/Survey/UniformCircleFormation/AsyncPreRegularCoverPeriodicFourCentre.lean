module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4cExt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4cDet

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 completions, polygon centre equals SED centre

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.24 p. 50 (Obs. 5.2.27 p. 51, Lemma 5.2.7). Subtask of #1148 (`pt4_core`, Lemma 5.2.28).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.24 p. 50 (Obs. 5.2.27 p. 51, Lemma 5.2.7) | `pt4_centre` | PROVED |
| Obs. 5.2.27 p. 51 (non-movers form a regular `n/2`-gon, a point of `T` in every gap) | `pt4c_struct` | PROVED |
| Lemma 5.2.24 p. 50 with Lemma 5.2.7, Obs. 5.2.6 (geometric core) | `pt4c_geom` | PROVED |

Proof notes. *Obs. 5.2.27* (`pt4c_struct`): with `y` a non-mover and `t` the gap sequence read
from `y` (period 4), the class of `y` is its residue class (`hF`), and `M` (one analogy class of
size `n/2`) holds two residues; equal `μ` of two residues forces a reflection symmetry of
`(t₀, t₁, t₂, t₃)` (`p4c_key`, `p4c_conv`), and the only one compatible with the class of `y` is
`t₁ = t₂, t₀ = t₃` (`p4c_pattern`). So the points `cwSeq S y (2i)` are the non-movers, on
`SEC(S)`, fixed by `g`, at clockwise angles `i · 2π/m` (`m = n/2`), and `g` of each point
`cwSeq S y (2i+1)` lies on its own ray strictly inside the next gap. *Lemma 5.2.24*
(`pt4c_geom`): each point of `T` lies on a marked edge (`supUnique_cover`); the centre `c` of the
regular `m`-gon is strictly inside every edge line (`p4c_int`); the marked edge of vertex `k`
has its normal within `π/m` of the vertex direction (`p4c_band`), so its index minus `k` is an
integer offset `s_k` taking at most two consecutive values; two consecutive vertices on one
marked edge would put the point of `T` of their gap on that edge as a third point
(`p4c_tri`), so `s` never increases and, cyclically, is constant; antipodal vertices then lie on
opposite marked edges, giving `⟨c - o, u⟩ = 0` for two non-parallel normals, so `o = c`.
Imports `AsyncPreRegularCoverPeriodicFourSED` (the `p4s_*` helpers; the gap-equals-angle block
of `p4s_gap` is copied as `p4c_wt`) and `AsyncCircleSupportingUnique` (`supUnique_cover`,
`supUnique_sv_eq`, `supUnique_sv_le`, `supUnique_two`, `supUnique_edge_mod`). Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Lemma 5.2.24, geometric core (`pt4c_geom`) -/


/-- Coordinate form of the inner product in the plane: `⟪z - o, N⟫ = (z₀ - o₀) N₀ + (z₁ - o₁) N₁`. -/
theorem p4c_in (z o N : P) :
    inner ℝ (z - o) N = (z.ofLp 0 - o.ofLp 0) * N.ofLp 0 + (z.ofLp 1 - o.ofLp 1) * N.ofLp 1 := by
  rw [ucf_inner_coords]; simp

/-- Coordinates of the polar point `c + (r cos t, r sin t)`: they are `c₀ + r cos t` and `c₁ + r sin t`. -/
theorem p4c_pt (c : P) (r t : ℝ) :
    (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 0 = c.ofLp 0 + r * Real.cos t ∧
    (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 1 = c.ofLp 1 + r * Real.sin t := by
  simp

/-- Unfolding of `polyVertex` (by `rfl`): vertex `k` of the regular `m`-gon with centre `c`, radius `R` and phase `θ` is `c + R (cos, sin)(θ + 2πk/m)`. -/
theorem p4c_pv (c : P) (R θ : ℝ) (m k : ℕ) :
    polyVertex c R θ m k = c + !₂[R * Real.cos (θ + 2 * Real.pi * k / m),
      R * Real.sin (θ + 2 * Real.pi * k / m)] := rfl

/-- Coordinates of the edge normal `polyEdgesNormal φ n l`: the unit vector at angle `φ + π(2l + 1)/n`. -/
theorem p4c_nrm (φ : ℝ) (n l : ℕ) :
    (polyEdgesNormal φ n l).ofLp 0 = Real.cos (φ + Real.pi * (2 * l + 1) / n) ∧
    (polyEdgesNormal φ n l).ofLp 1 = Real.sin (φ + Real.pi * (2 * l + 1) / n) := by
  simp [polyEdgesNormal]

/-- Trigonometric identity `sin(X - u) cos v = sin(X - v) cos u + sin(v - u) cos X`, used to write a point inside an angular sector as a combination of the two boundary directions. -/
theorem p4c_idc (X u v : ℝ) :
    Real.sin (X - u) * Real.cos v = Real.sin (X - v) * Real.cos u + Real.sin (v - u) * Real.cos X := by
  simp only [Real.sin_sub]; ring

/-- Trigonometric identity `sin(X - u) sin v = sin(X - v) sin u + sin(v - u) sin X`, the sine companion of `p4c_idc`. -/
theorem p4c_ids (X u v : ℝ) :
    Real.sin (X - u) * Real.sin v = Real.sin (X - v) * Real.sin u + Real.sin (v - u) * Real.sin X := by
  simp only [Real.sin_sub]; ring

/-- Shifting both angles by `π` and the second by an integer multiple `z` of `2π` leaves the cosine of their difference unchanged: `cos(A + π - (g + π - 2πz)) = cos(A - g)`. -/
theorem p4c_c2 (A g : ℝ) (z : ℤ) :
    Real.cos (A + Real.pi - (g + Real.pi - z * (2 * Real.pi))) = Real.cos (A - g) := by
  rw [show A + Real.pi - (g + Real.pi - z * (2 * Real.pi)) = (A - g) + z * (2 * Real.pi) by ring]
  exact Real.cos_add_int_mul_two_pi _ _

/-- `cos(g + π - 2πz) = -cos g` for every integer `z`. -/
theorem p4c_shc (g : ℝ) (z : ℤ) : Real.cos (g + Real.pi - z * (2 * Real.pi)) = -Real.cos g := by
  rw [Real.cos_sub_int_mul_two_pi, Real.cos_add_pi]

/-- `sin(g + π - 2πz) = -sin g` for every integer `z`. -/
theorem p4c_shs (g : ℝ) (z : ℤ) : Real.sin (g + Real.pi - z * (2 * Real.pi)) = -Real.sin g := by
  rw [Real.sin_sub_int_mul_two_pi, Real.sin_add_pi]

/-- A vector `(w₀, w₁)` orthogonal to the unit directions at angles `a` and `b`, with `sin(b - a) ≠ 0` (the directions are not parallel), is zero. -/
theorem p4c_det {w0 w1 a b : ℝ} (h1 : w0 * Real.cos a + w1 * Real.sin a = 0)
    (h2 : w0 * Real.cos b + w1 * Real.sin b = 0) (hs : Real.sin (b - a) ≠ 0) :
    w0 = 0 ∧ w1 = 0 := by
  exact dup4c_det h1 h2 hs
/-- Cancellation in a convex combination: if `α + β = 1`, `0 < β` and `u = α u + β v`, then `u = v`. -/
theorem p4c_cancel {α β u v : ℝ} (hαβ : α + β = 1) (hβ : 0 < β) (h : u = α * u + β * v) :
    u = v := by
  have e : β * (v - u) = 0 := by linear_combination -h - u * hαβ
  have := (mul_eq_zero.1 e).resolve_left hβ.ne'
  linarith

/-- Normal cone at a vertex of a regular polygon: the supporting normal is within `δ/2` of the
vertex direction. -/
theorem p4c_band {R A g δ W h : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ : δ < Real.pi)
    (h0 : W + R * Real.cos (A - g) = h) (h1 : W + R * Real.cos (A + δ - g) ≤ h)
    (h2 : W + R * Real.cos (A - δ - g) ≤ h) :
    ∃ q : ℤ, |A - g - q * (2 * Real.pi)| ≤ δ / 2 := by
  exact dup4c_band hR hδ0 hδ h0 h1 h2
/-- The centre of the regular polygon lies strictly inside every edge line. -/
theorem p4c_int {W h R X g δ : ℝ} (hR : 0 < R) (hs : Real.sin δ ≠ 0)
    (e0 : W + R * Real.cos (X - g) ≤ h) (e1 : W + R * Real.cos (X + Real.pi - g) ≤ h)
    (e2 : W + R * Real.cos (X + δ - g) ≤ h) (e3 : W + R * Real.cos (X + δ + Real.pi - g) ≤ h) :
    W < h := by
  exact dup4c_int hR hs e0 e1 e2 e3
/-- Two consecutive vertices of the regular polygon on one marked edge, with a third point of `T`
strictly inside the angular sector between them, are impossible. -/
theorem p4c_tri {T : Finset P} {o c x x' y : P} {ρ φ R r A B t h : ℝ} {l l' : ℕ}
    (hR : 0 < R) (hr : 0 < r) (hAt : A < t) (htB : t < B) (hBA : B - A < Real.pi)
    (hxx : x ≠ x') (hx : x = c + !₂[R * Real.cos A, R * Real.sin A])
    (hx' : x' = c + !₂[R * Real.cos B, R * Real.sin B]) (hxT : x ∈ T) (hx'T : x' ∈ T)
    (hy : y = c + !₂[r * Real.cos t, r * Real.sin t]) (hyT : y ∈ T)
    (hxe : x ∈ supEdge o ρ φ T.card l) (hx'e : x' ∈ supEdge o ρ φ T.card l)
    (hpair : (T.filter fun z => z ∈ supEdge o ρ φ T.card l).card = 2)
    (hye : y ∈ supEdge o ρ φ T.card l')
    (heq : ∀ z k, z ∈ supEdge o ρ φ T.card k →
      inner ℝ (z - o) (polyEdgesNormal φ T.card k) = h)
    (hle : ∀ z ∈ T, ∀ k, inner ℝ (z - o) (polyEdgesNormal φ T.card k) ≤ h)
    (hint : ∀ k, inner ℝ (c - o) (polyEdgesNormal φ T.card k) < h) : False := by
  have sD : 0 < Real.sin (B - A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hBA
  have sa : 0 < Real.sin (B - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sb : 0 < Real.sin (t - A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ic := p4c_idc B A t
  have is := p4c_ids B A t
  have x0 : x.ofLp 0 = c.ofLp 0 + R * Real.cos A := by rw [hx]; exact (p4c_pt c R A).1
  have x1 : x.ofLp 1 = c.ofLp 1 + R * Real.sin A := by rw [hx]; exact (p4c_pt c R A).2
  have x'0 : x'.ofLp 0 = c.ofLp 0 + R * Real.cos B := by rw [hx']; exact (p4c_pt c R B).1
  have x'1 : x'.ofLp 1 = c.ofLp 1 + R * Real.sin B := by rw [hx']; exact (p4c_pt c R B).2
  have y0 : y.ofLp 0 = c.ofLp 0 + r * Real.cos t := by rw [hy]; exact (p4c_pt c r t).1
  have y1 : y.ofLp 1 = c.ofLp 1 + r * Real.sin t := by rw [hy]; exact (p4c_pt c r t).2
  have fN : ∀ N : P, inner ℝ (y - o) N * (R * Real.sin (B - A)) =
      inner ℝ (c - o) N * (R * Real.sin (B - A)) +
        r * (Real.sin (B - t) * (inner ℝ (x - o) N - inner ℝ (c - o) N) +
          Real.sin (t - A) * (inner ℝ (x' - o) N - inner ℝ (c - o) N)) := by
    intro N
    rw [p4c_in y, p4c_in c, p4c_in x, p4c_in x', y0, y1, x0, x1, x'0, x'1]
    linear_combination (r * R * N.ofLp 0) * ic + (r * R * N.ofLp 1) * is
  have f1 := fN (polyEdgesNormal φ T.card l)
  have f2 := fN (polyEdgesNormal φ T.card l')
  rw [heq x l hxe, heq x' l hx'e] at f1
  rw [heq y l' hye] at f2
  have ly := hle y hyT l
  have lx := hle x hxT l'
  have lx' := hle x' hx'T l'
  have w1 := hint l
  have w2 := hint l'
  have hRs : 0 < R * Real.sin (B - A) := mul_pos hR sD
  have k1 : r * (Real.sin (B - t) + Real.sin (t - A)) ≤ R * Real.sin (B - A) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc (sub_pos.2 w1), mul_nonneg (sub_nonneg.2 ly) hRs.le]
  have k2 : R * Real.sin (B - A) ≤ r * (Real.sin (B - t) + Real.sin (t - A)) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc (sub_pos.2 w2),
      mul_nonneg (mul_nonneg hr.le sa.le) (sub_nonneg.2 lx),
      mul_nonneg (mul_nonneg hr.le sb.le) (sub_nonneg.2 lx')]
  have heqR : R * Real.sin (B - A) = r * (Real.sin (B - t) + Real.sin (t - A)) :=
    le_antisymm k2 k1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = r * Real.sin (B - t) / (R * Real.sin (B - A)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = r * Real.sin (t - A) / (R * Real.sin (B - A)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact div_pos (mul_pos hr sa) hRs
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (mul_pos hr sb) hRs
  have hαm : α * (R * Real.sin (B - A)) = r * Real.sin (B - t) := by
    rw [hα]; exact div_mul_cancel₀ _ hRs.ne'
  have hβm : β * (R * Real.sin (B - A)) = r * Real.sin (t - A) := by
    rw [hβ]; exact div_mul_cancel₀ _ hRs.ne'
  have hαβ : α + β = 1 := by
    have : (α + β) * (R * Real.sin (B - A)) = 1 * (R * Real.sin (B - A)) := by
      linear_combination hαm + hβm - heqR
    exact mul_right_cancel₀ hRs.ne' this
  have hyc0 : y.ofLp 0 = α * x.ofLp 0 + β * x'.ofLp 0 := by
    apply mul_right_cancel₀ hRs.ne'
    rw [y0, x0, x'0]
    linear_combination (-(c.ofLp 0 + R * Real.cos A)) * hαm - (c.ofLp 0 + R * Real.cos B) * hβm +
      c.ofLp 0 * heqR + (r * R) * ic
  have hyc1 : y.ofLp 1 = α * x.ofLp 1 + β * x'.ofLp 1 := by
    apply mul_right_cancel₀ hRs.ne'
    rw [y1, x1, x'1]
    linear_combination (-(c.ofLp 1 + R * Real.sin A)) * hαm - (c.ofLp 1 + R * Real.sin B) * hβm +
      c.ofLp 1 * heqR + (r * R) * is
  have hyseg : y ∈ segment ℝ x x' :=
    ⟨α, β, hα0.le, hβ0.le, hαβ, p4c_ext (by simp [hyc0]) (by simp [hyc1])⟩
  have hye2 : y ∈ supEdge o ρ φ T.card l := (convex_segment _ _).segment_subset hxe hx'e hyseg
  have mem : ∀ z ∈ T, z ∈ supEdge o ρ φ T.card l →
      z ∈ T.filter fun z => z ∈ supEdge o ρ φ T.card l :=
    fun z hz hze => Finset.mem_filter.2 ⟨hz, hze⟩
  rcases supUnique_two hpair (mem x hxT hxe) (mem x' hx'T hx'e) hxx (mem y hyT hye2) with he | he
  · apply hxx
    rw [he] at hyc0 hyc1
    exact p4c_ext (p4c_cancel hαβ hβ0 hyc0) (p4c_cancel hαβ hβ0 hyc1)
  · apply hxx
    rw [he] at hyc0 hyc1
    have hβα : β + α = 1 := by linarith
    exact (p4c_ext (p4c_cancel hβα hα0 (by linarith)) (p4c_cancel hβα hα0 (by linarith))).symm

/-- **Lemma 5.2.24** (geometric core). -/
theorem pt4c_geom {T : Finset P} {c o : P} {R ρ φ θ : ℝ} {m p : ℕ} (hm : 4 ≤ m) (hme : Even m)
    (hTc : T.card = 2 * m) (hR : 0 < R)
    (hV : ∀ k < m, polyVertex c R θ m k ∈ T)
    (hY : ∀ k < m, ∃ y ∈ T, ∃ r t : ℝ, 0 < r ∧ θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧
      t < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t])
    (hsup : IsMarkedSupporting T o ρ φ p) :
    o = c := by
  obtain ⟨j, hj⟩ := hme
  have hρ : 0 < ρ := hsup.1
  have hm0 : 0 < m := by omega
  have hn6 : 6 ≤ T.card := by omega
  have hn0 : 0 < T.card := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (T.card : ℝ) = 2 * m := by rw [hTc]; push_cast; ring
  have hjR : (m : ℝ) = 2 * j := by rw [hj]; push_cast; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * Real.pi / m := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos Real.two_pi_pos hmR
  have hδm : δ * m = 2 * Real.pi := by rw [hδ]; exact div_mul_cancel₀ _ hmne
  have hδj : δ * j = Real.pi := by
    have : δ * m = δ * (2 * j) := by rw [hjR]
    linear_combination hδm / 2 - this / 2
  have hδπ : δ < Real.pi := by
    nlinarith [Real.pi_pos, mul_nonneg hδ0.le (sub_nonneg.2 hm4)]
  have hsδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).ne'
  have hang1 : ∀ k : ℕ, θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m = θ + 2 * Real.pi * k / m + δ := by
    intro k; rw [hδ]; push_cast; ring
  have hangm : ∀ k : ℕ, 1 ≤ k → θ + 2 * Real.pi * ((k - 1 : ℕ) : ℝ) / m =
      θ + 2 * Real.pi * k / m - δ := by
    intro k hk; rw [Nat.cast_sub hk, hδ]; push_cast; ring
  have hangj : ∀ k : ℕ, θ + 2 * Real.pi * ((k + j : ℕ) : ℝ) / m =
      θ + 2 * Real.pi * k / m + Real.pi := by
    intro k
    have e : 2 * Real.pi * ((k + j : ℕ) : ℝ) / m = 2 * Real.pi * k / m + δ * j := by
      rw [hδ]; push_cast; ring
    rw [e, hδj]; ring
  have hVk : ∀ k : ℕ, polyVertex c R θ m k ∈ T := by
    intro k; rw [polyVertex_mod c R θ hm0 k]; exact hV _ (Nat.mod_lt _ hm0)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ρ * Real.cos (Real.pi / T.card) := ⟨_, rfl⟩
  have hcov : ∀ z ∈ T, ∃ a, z ∈ supEdge o ρ φ T.card (2 * a + p) :=
    fun z hz => supUnique_cover hn6 hsup hz
  have hle : ∀ z ∈ T, ∀ l, inner ℝ (z - o) (polyEdgesNormal φ T.card l) ≤ h := by
    intro z hz l
    obtain ⟨a, ha⟩ := hcov z hz
    rw [hh]; exact supUnique_sv_le o φ hn0 hρ l (2 * a + p) ha
  have heq : ∀ z l, z ∈ supEdge o ρ φ T.card l →
      inner ℝ (z - o) (polyEdgesNormal φ T.card l) = h := by
    intro z l hz; rw [hh]; exact supUnique_sv_eq o ρ φ T.card l hz
  have hvin : ∀ k l : ℕ, inner ℝ (polyVertex c R θ m k - o) (polyEdgesNormal φ T.card l) =
      inner ℝ (c - o) (polyEdgesNormal φ T.card l) +
        R * Real.cos (θ + 2 * Real.pi * k / m - (φ + Real.pi * (2 * l + 1) / T.card)) := by
    intro k l
    rw [p4c_in, p4c_in, p4c_pv, (p4c_pt c R (θ + 2 * Real.pi * k / m)).1,
      (p4c_pt c R (θ + 2 * Real.pi * k / m)).2, (p4c_nrm φ T.card l).1, (p4c_nrm φ T.card l).2,
      Real.cos_sub]
    ring
  have hWc : ∀ l : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card l) =
      (c.ofLp 0 - o.ofLp 0) * Real.cos (φ + Real.pi * (2 * l + 1) / T.card) +
        (c.ofLp 1 - o.ofLp 1) * Real.sin (φ + Real.pi * (2 * l + 1) / T.card) := by
    intro l; rw [p4c_in, (p4c_nrm φ T.card l).1, (p4c_nrm φ T.card l).2]
  -- the centre `c` is strictly inside the polygon
  have hint : ∀ l, inner ℝ (c - o) (polyEdgesNormal φ T.card l) < h := by
    intro l
    have e0 := hle _ (hVk 0) l
    have e1 := hle _ (hVk (0 + j)) l
    have e2 := hle _ (hVk (0 + 1)) l
    have e3 := hle _ (hVk ((0 + 1) + j)) l
    rw [hvin] at e0 e1 e2 e3
    rw [hangj] at e1 e3
    rw [hang1] at e2 e3
    exact p4c_int hR hsδ e0 e1 e2 e3
  -- marked edge of every vertex
  have hA : ∀ k : ℕ, ∃ a : ℕ, polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * a + p) :=
    fun k => hcov _ (hVk k)
  choose a0 ha0 using hA
  obtain ⟨b, hb, hbm⟩ : ∃ b : ℕ → ℕ,
      (∀ k, polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * b k + p)) ∧ b (m + 1) = b 1 := by
    refine ⟨fun k => a0 (k % m), fun k => ?_, ?_⟩
    · show polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * a0 (k % m) + p)
      rw [polyVertex_mod c R θ hm0 k]; exact ha0 _
    · show a0 ((m + 1) % m) = a0 (1 % m)
      rw [Nat.add_mod_left]
  obtain ⟨ψ0, hψ0⟩ : ∃ ψ : ℝ, ψ = φ + Real.pi * (2 * (p : ℝ) + 1) / (2 * m) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = θ - ψ0 := ⟨_, rfl⟩
  have hγ : ∀ a : ℕ, φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / T.card = ψ0 + δ * a := by
    intro a; rw [hψ0, hδ, hcard]; push_cast; ring
  -- normal cone: the offset of the marked edge of vertex `k`
  have hband : ∀ k : ℕ, ∃ q : ℤ, 1 ≤ k →
      |D + δ * (((k : ℤ) - b k - m * q : ℤ) : ℝ)| ≤ δ / 2 := by
    intro k
    by_cases hk : 1 ≤ k
    · have e0 := heq _ _ (hb k)
      have e1 := hle _ (hVk (k + 1)) (2 * b k + p)
      have e2 := hle _ (hVk (k - 1)) (2 * b k + p)
      rw [hvin, hγ] at e0 e1 e2
      rw [hang1] at e1
      rw [hangm k hk] at e2
      obtain ⟨q, hq⟩ := p4c_band hR hδ0 hδπ e0 e1 e2
      refine ⟨q, fun _ => ?_⟩
      have e : θ + 2 * Real.pi * k / m - (ψ0 + δ * b k) - q * (2 * Real.pi) =
          D + δ * (((k : ℤ) - b k - m * q : ℤ) : ℝ) := by
        rw [hD]; push_cast; linear_combination (q : ℝ) * hδm - (k : ℝ) * hδ
      rw [← e]; exact hq
    · exact ⟨0, fun h1 => absurd h1 hk⟩
  choose q hq using hband
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ, ∀ k, s k = (k : ℤ) - b k - m * q k := ⟨_, fun _ => rfl⟩
  have hq' : ∀ k, 1 ≤ k → |D + δ * (s k : ℝ)| ≤ δ / 2 := fun k hk => by rw [hs]; exact hq k hk
  have hpw : ∀ k k', 1 ≤ k → 1 ≤ k' → s k - s k' ≤ 1 := by
    intro k k' hk hk'
    have a1 := abs_le.1 (hq' k hk)
    have a2 := abs_le.1 (hq' k' hk')
    have : ((s k : ℝ) - s k') ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hδ0]
    exact_mod_cast this
  have hYk : ∀ k, 1 ≤ k → k ≤ m → ∃ y ∈ T, ∃ r t : ℝ, 0 < r ∧
      θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧
      t < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] := by
    intro k hk1 hkm
    rcases Nat.lt_or_ge k m with hk | hk
    · exact hY k hk
    · have hkm' : k = m := le_antisymm hkm hk
      rw [hkm']
      obtain ⟨y, hy, r, t, hr, h1, h2, hyq⟩ := hY 0 hm0
      have e1 : θ + 2 * Real.pi * ((0 : ℕ) : ℝ) / m = θ := by simp
      have e2 : θ + 2 * Real.pi * (m : ℝ) / m = θ + 2 * Real.pi := by
        rw [mul_div_assoc, div_self hmne, mul_one]
      refine ⟨y, hy, r, t + 2 * Real.pi, hr, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at h1; linarith
      · rw [hang1, e2]; rw [hang1, e1] at h2; linarith
      · rw [hyq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- no two consecutive vertices on one marked edge
  have hna : ∀ k, 1 ≤ k → k ≤ m → s (k + 1) ≠ s k + 1 := by
    intro k hk1 hkm hc
    have hrel : ((b (k + 1) : ℕ) : ℤ) - b k = -(m * (q (k + 1) - q k)) := by
      rw [hs, hs] at hc; push_cast at hc; linear_combination -hc
    have hmod : (2 * b (k + 1) + p) % T.card = (2 * b k + p) % T.card :=
      (Nat.modEq_iff_dvd (n := T.card) (a := 2 * b (k + 1) + p) (b := 2 * b k + p)).2
        ⟨q (k + 1) - q k, by rw [hTc]; push_cast; linear_combination -2 * hrel⟩
    have hx' := hb (k + 1)
    rw [supUnique_edge_mod o ρ φ hn0 hmod] at hx'
    obtain ⟨y, hyT, r, t, hr, ht1, ht2, hyeq⟩ := hYk k hk1 hkm
    obtain ⟨a', hya⟩ := hcov y hyT
    exact p4c_tri hR hr ht1 ht2 (by rw [hang1]; linarith)
      (polyVertex_succ_ne c θ (n := m) (by omega) hR k) rfl rfl (hVk k) (hVk (k + 1)) hyeq hyT
      (hb k) hx' (hsup.2.2 (b k)).1 hya heq hle hint
  have hstep : ∀ k, 1 ≤ k → k ≤ m → s (k + 1) ≤ s k := by
    intro k h1 h2
    have u := hpw (k + 1) k (by omega) h1
    have v := hna k h1 h2
    omega
  have hwrap : s (m + 1) = s 1 := by
    have e : s (m + 1) - s 1 = m * (1 - q (m + 1) + q 1) := by
      rw [hs, hs, hbm]; push_cast; ring
    have u1 := hpw (m + 1) 1 (by omega) le_rfl
    have u2 := hpw 1 (m + 1) le_rfl (by omega)
    rcases lt_trichotomy (1 - q (m + 1) + q 1) 0 with hz | hz | hz
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ -1 - (1 - q (m + 1) + q 1))]
    · rw [hz, mul_zero] at e; omega
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ (1 - q (m + 1) + q 1) - 1)]
  have hanti : ∀ d k, 1 ≤ k → k + d ≤ m + 1 → s (k + d) ≤ s k := by
    intro d
    induction d with
    | zero => intro k _ _; simp
    | succ d ih =>
      intro k h1 h2
      have a := ih k h1 (by omega)
      have b' := hstep (k + d) (by omega) (by omega)
      rw [← add_assoc]; omega
  have hconst : ∀ k, 1 ≤ k → k ≤ m + 1 → s k = s 1 := by
    intro k h1 h2
    have a := hanti (k - 1) 1 le_rfl (by omega)
    have b' := hanti (m + 1 - k) k h1 (by omega)
    rw [show 1 + (k - 1) = k by omega] at a
    rw [show k + (m + 1 - k) = m + 1 by omega, hwrap] at b'
    omega
  -- antipodal vertices lie on opposite marked edges
  have horth : ∀ k, s (k + j) = s k →
      (c.ofLp 0 - o.ofLp 0) * Real.cos (ψ0 + δ * b k) +
        (c.ofLp 1 - o.ofLp 1) * Real.sin (ψ0 + δ * b k) = 0 := by
    intro k hsk
    have e0 := heq _ _ (hb k)
    have e1 := heq _ _ (hb (k + j))
    rw [hvin, hWc] at e0 e1
    rw [hangj] at e1
    rw [hγ] at e0 e1
    have hrel : ((b (k + j) : ℕ) : ℤ) - b k = j - m * (q (k + j) - q k) := by
      rw [hs, hs] at hsk; push_cast at hsk; linear_combination -hsk
    have hr : ((b (k + j) : ℕ) : ℝ) = b k + j - m * (((q (k + j) - q k : ℤ)) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hrel
      push_cast at this ⊢; linarith
    have hg' : ψ0 + δ * b (k + j) =
        (ψ0 + δ * b k) + Real.pi - (((q (k + j) - q k : ℤ)) : ℝ) * (2 * Real.pi) := by
      rw [hr]; linear_combination hδj - (((q (k + j) - q k : ℤ)) : ℝ) * hδm
    rw [hg', p4c_c2, p4c_shc, p4c_shs] at e1
    linear_combination (e0 - e1) / 2
  have hs1 : s (1 + j) = s 1 := hconst _ (by omega) (by omega)
  have h21 : s 2 = s 1 := hconst 2 (by omega) (by omega)
  have hs2 : s (2 + j) = s 2 := by rw [hconst (2 + j) (by omega) (by omega), h21]
  have o1 := horth 1 hs1
  have o2 := horth 2 hs2
  have hrel : ((b 2 : ℕ) : ℤ) - b 1 = 1 - m * (q 2 - q 1) := by
    rw [hs, hs] at h21; push_cast at h21; linear_combination -h21
  have hr : ((b 2 : ℕ) : ℝ) = b 1 + 1 - m * (((q 2 - q 1 : ℤ)) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hrel
    push_cast at this ⊢; linarith
  have hdiff : (ψ0 + δ * b 2) - (ψ0 + δ * b 1) =
      δ - (((q 2 - q 1 : ℤ)) : ℝ) * (2 * Real.pi) := by
    rw [hr]; linear_combination -(((q 2 - q 1 : ℤ)) : ℝ) * hδm
  have hsin : Real.sin ((ψ0 + δ * b 2) - (ψ0 + δ * b 1)) ≠ 0 := by
    rw [hdiff, Real.sin_sub_int_mul_two_pi]; exact hsδ
  obtain ⟨w0, w1⟩ := p4c_det o1 o2 hsin
  exact p4c_ext (by linarith) (by linarith)

/-! ## Obs. 5.2.27 (`pt4c_struct`) -/

/-- The angle list read from position `a` of a gap sequence `t` (length `n`). -/
def p4cL (t : ℕ → ℝ) (n a : ℕ) : List ℝ := List.ofFn fun i : Fin n => t (i + a)

/-- Its `μ`: the smaller of the list and its reverse. -/
def p4cMu (t : ℕ → ℝ) (n a : ℕ) : List ℝ := min (p4cL t n a) (p4cL t n a).reverse

/-- If the angle list read from position `a` equals the reverse of the list read from position `b` (both of length `n`), then `t (i + a) = t (n - 1 - i + b)` for every `i < n`. -/
theorem p4c_rev_idx {t : ℕ → ℝ} {n a b : ℕ} (h : p4cL t n a = (p4cL t n b).reverse) :
    ∀ i < n, t (i + a) = t (n - 1 - i + b) := by
  intro i hi
  have e := List.getElem_of_eq h (by simpa [p4cL] using hi)
  simp only [p4cL, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn] at e
  exact e

/-- Converse of `p4c_rev_idx`: if `t (i + a) = t (n - 1 - i + b)` for every `i < n`, then the list read from `a` is the reverse of the list read from `b`. -/
theorem p4c_rev_of {t : ℕ → ℝ} {n a b : ℕ} (h : ∀ i < n, t (i + a) = t (n - 1 - i + b)) :
    p4cL t n a = (p4cL t n b).reverse := by
  apply List.ext_getElem (by simp [p4cL])
  intro i h1 h2
  simp only [p4cL, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  exact h i (by simpa [p4cL] using h1)

/-- For a period-4 sequence `t` (`t k = t (k % 4)`) and a length `n ≥ 4` divisible by 4, the index reversal `t (i + a) = t (n - 1 - i + b)` (all `i < n`) reduces to the four residues: `t ((i + a) % 4) = t ((b + 3 - i) % 4)` for `i < 4`. -/
theorem p4c_E {t : ℕ → ℝ} {n a b : ℕ} (tm : ∀ k, t k = t (k % 4)) (hn : n % 4 = 0)
    (h4 : 4 ≤ n) (h : ∀ i < n, t (i + a) = t (n - 1 - i + b)) :
    ∀ i < 4, t ((i + a) % 4) = t ((b + 3 - i) % 4) := by
  intro i hi
  rw [← tm, ← tm, h i (by omega), tm (n - 1 - i + b), tm (b + 3 - i)]
  congr 1
  omega

/-- Converse of `p4c_E`: for a period-4 sequence and `n` divisible by 4, the residue reflection `t ((i + a) % 4) = t ((b + 3 - i) % 4)` (`i < 4`) gives `t (i + a) = t (n - 1 - i + b)` for every `i < n`. -/
theorem p4c_Econv {t : ℕ → ℝ} {n a b : ℕ} (tm : ∀ k, t k = t (k % 4)) (hn : n % 4 = 0)
    (h : ∀ i < 4, t ((i + a) % 4) = t ((b + 3 - i) % 4)) :
    ∀ i < n, t (i + a) = t (n - 1 - i + b) := by
  intro i hi
  have e := h (i % 4) (Nat.mod_lt _ (by norm_num))
  rw [tm (i + a), tm (n - 1 - i + b), show (i + a) % 4 = (i % 4 + a) % 4 by omega,
    show (n - 1 - i + b) % 4 = (b + 3 - i % 4) % 4 by omega]
  exact e

/-- Two different lists with the same `μ` (the smaller of a list and its reverse) are reverses of each other: `L1 = L2.reverse` or `L2 = L1.reverse`. -/
theorem p4c_mu_sym {L1 L2 : List ℝ} (h : min L1 L1.reverse = min L2 L2.reverse) (hne : L1 ≠ L2) :
    L1 = L2.reverse ∨ L2 = L1.reverse := by
  rcases min_choice L1 L1.reverse with h1 | h1 <;> rcases min_choice L2 L2.reverse with h2 | h2 <;>
    rw [h1, h2] at h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact absurd (List.reverse_injective h) hne

/-- Equal `μ` at two positions `a`, `b` of a period-4 gap sequence (`n ≥ 4`, `4 ∣ n`) whose angle lists differ forces a reflection of the residues: `t ((i + a) % 4) = t ((b + 3 - i) % 4)` for all `i < 4`, or the same with `a` and `b` exchanged. -/
theorem p4c_key {t : ℕ → ℝ} {n a b : ℕ} (tm : ∀ k, t k = t (k % 4)) (hn : n % 4 = 0)
    (h4 : 4 ≤ n) (hmu : p4cMu t n a = p4cMu t n b) (hne : p4cL t n a ≠ p4cL t n b) :
    (∀ i < 4, t ((i + a) % 4) = t ((b + 3 - i) % 4)) ∨
      (∀ i < 4, t ((i + b) % 4) = t ((a + 3 - i) % 4)) := by
  unfold p4cMu at hmu
  rcases p4c_mu_sym hmu hne with h | h
  · exact Or.inl (p4c_E tm hn h4 (p4c_rev_idx h))
  · exact Or.inr (p4c_E tm hn h4 (p4c_rev_idx h))

/-- Converse of `p4c_key`: for a period-4 sequence and `4 ∣ n`, the residue reflection `t ((i + a) % 4) = t ((b + 3 - i) % 4)` (`i < 4`) gives equal `μ` at positions `a` and `b`. -/
theorem p4c_conv {t : ℕ → ℝ} {n a b : ℕ} (tm : ∀ k, t k = t (k % 4)) (hn : n % 4 = 0)
    (h : ∀ i < 4, t ((i + a) % 4) = t ((b + 3 - i) % 4)) : p4cMu t n a = p4cMu t n b := by
  have e := p4c_rev_of (p4c_Econv tm hn h)
  unfold p4cMu
  rw [e, List.reverse_reverse, min_comm]

/-- The gap pattern of a period-4 sequence whose class at position 0 is a single residue and
which has an analogy class made of two residues: `(a, b, b, a)`, positions `1, 3` analogous. -/
theorem p4c_pattern {t : ℕ → ℝ} {n : ℕ} (tm : ∀ k, t k = t (k % 4)) (hn : n % 4 = 0)
    (h4 : 4 ≤ n) (hne : ∀ a b, a < b → b < 4 → p4cL t n a ≠ p4cL t n b)
    (hF1 : ∀ r, 1 ≤ r → r < 4 → p4cMu t n 0 ≠ p4cMu t n r)
    (hM : ∃ r1 r2, 1 ≤ r1 ∧ r1 < r2 ∧ r2 < 4 ∧ p4cMu t n r1 = p4cMu t n r2) :
    t 1 = t 2 ∧ t 0 = t 3 ∧ p4cMu t n 1 ≠ p4cMu t n 2 ∧ p4cMu t n 2 ≠ p4cMu t n 3 := by
  have no12 : p4cMu t n 1 ≠ p4cMu t n 2 := by
    intro hmu
    have h02 : t 0 = t 2 := by
      rcases p4c_key tm hn h4 hmu (hne 1 2 (by norm_num) (by norm_num)) with D | D
      · have := D 1 (by norm_num); norm_num at this; linarith
      · have := D 2 (by norm_num); norm_num at this; linarith
    apply hF1 3 (by norm_num) (by norm_num)
    apply p4c_conv tm hn
    intro i hi
    interval_cases i <;> norm_num <;> linarith
  have no23 : p4cMu t n 2 ≠ p4cMu t n 3 := by
    intro hmu
    have h13 : t 1 = t 3 := by
      rcases p4c_key tm hn h4 hmu (hne 2 3 (by norm_num) (by norm_num)) with D | D
      · have := D 3 (by norm_num); norm_num at this; linarith
      · have := D 2 (by norm_num); norm_num at this; linarith
    apply hF1 1 (by norm_num) (by norm_num)
    apply p4c_conv tm hn
    intro i hi
    interval_cases i <;> norm_num <;> linarith
  obtain ⟨r1, r2, h1, h12, h2, hmu⟩ := hM
  have hcase : r1 = 1 ∧ r2 = 3 := by
    have hr1u : r1 < 3 := by omega
    interval_cases r1 <;> interval_cases r2
    all_goals first | exact ⟨rfl, rfl⟩ | exact absurd hmu no12 | exact absurd hmu no23
  obtain ⟨rfl, rfl⟩ := hcase
  rcases p4c_key tm hn h4 hmu (hne 1 3 (by norm_num) (by norm_num)) with D | D
  · have e0 := D 0 (by norm_num)
    have e2 := D 2 (by norm_num)
    norm_num at e0 e2
    exact ⟨by linarith, by linarith, no12, no23⟩
  · have e0 := D 0 (by norm_num)
    have e2 := D 2 (by norm_num)
    norm_num at e0 e2
    exact ⟨by linarith, by linarith, no12, no23⟩

/-- For a configuration `S` of more than 5 robots that is not co-radial and a robot `y ∈ S`, every clockwise gap at `center S` between consecutive robots `cwSeq S y l` and `cwSeq S y (l + 1)` is strictly positive. -/
theorem p4c_wpos {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S)
    (l : ℕ) : 0 < cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : cwSeq S y (l + 1) ≠ cwSeq S y l := by
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext ?_)
  exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm

/-- No clockwise gap exceeds `π` (copied from the proof of `p4s_gap`): gaps equal angles. -/
theorem p4c_wt {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S)
    (hB4 : (alphaSeq S y).rotate 4 = alphaSeq S y) (l : ℕ) :
    cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      theta S (cwSeq S y l) (cwSeq S y (l + 1)) := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have hwlt : ∀ l, w l < 2 * Real.pi := fun l => by rw [hw]; exact (fc_cw_mem _ _ _).2
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (p4s_cos_cw (hzc l) (hzc (l + 1))).symm
  have hper : ∀ l, cwSeq S y (l + S.card) = cwSeq S y l := by
    intro l
    rw [← ucf_seq_mod hC hy (l + S.card), Nat.add_mod_right, ucf_seq_mod hC hy l]
  have hrot : ∀ l, (alphaSeq S y).rotate (l + 4) = (alphaSeq S y).rotate l := by
    intro l
    rw [show l + 4 = 4 + l by omega, ← List.rotate_rotate, hB4]
  have hpos : 0 < S.card := by omega
  have ht4 : ∀ l, t (l + 4) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 4), fc_seq_succ S y l]
    apply p4s_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot]
  have htN : ∀ l, t (l + S.card) = t l := by
    intro l
    rw [ht, ht, show l + S.card + 1 = l + 1 + S.card by omega, hper, hper]
  have hwt : ∀ l, w l ≤ Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  have hsumN : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
    rw [← p4s_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hle : ∀ l < S.card, w l ≤ Real.pi := by
    intro l hl
    by_contra hgt
    push Not at hgt
    have hc2 : t l = 2 * Real.pi - w l := by
      apply Real.injOn_cos ⟨ht0 l, htpi l⟩ ⟨by linarith [hwlt l], by linarith⟩
      rw [Real.cos_two_pi_sub, hcos]
    obtain ⟨l', hl'N, hl'ne, htl'⟩ : ∃ l', l' < S.card ∧ l' ≠ l ∧ t l' = t l := by
      by_cases h4 : l + 4 < S.card
      · exact ⟨l + 4, h4, by omega, ht4 l⟩
      · refine ⟨l + 4 - S.card, by omega, by omega, ?_⟩
        rw [← htN (l + 4 - S.card), show l + 4 - S.card + S.card = l + 4 by omega, ht4]
    have hpair : 2 * Real.pi ≤ w l + w l' := by
      by_cases hw' : w l' ≤ Real.pi
      · rw [hwt l' hw', htl', hc2]; linarith
      · push Not at hw'; linarith
    have hlm : l ∈ Finset.range S.card := Finset.mem_range.2 hl
    have hl'm : l' ∈ (Finset.range S.card).erase l :=
      Finset.mem_erase.2 ⟨hl'ne, Finset.mem_range.2 hl'N⟩
    have hne : (((Finset.range S.card).erase l).erase l').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hl'm, Finset.card_erase_of_mem hlm,
        Finset.card_range]; omega
    have hrest : 0 < ∑ i ∈ ((Finset.range S.card).erase l).erase l', w i :=
      Finset.sum_pos (fun i _ => hwpos i) hne
    rw [← Finset.add_sum_erase (Finset.range S.card) w hlm,
      ← Finset.add_sum_erase ((Finset.range S.card).erase l) w hl'm] at hsumN
    linarith
  have hwall : ∀ l, w l = t l := by
    intro l
    have hmod : w l = w (l % S.card) := by
      rw [hw, hw, fc_seq_succ S y l, fc_seq_succ S y (l % S.card), ucf_seq_mod hC hy l]
    apply hwt
    rw [hmod]
    exact hle _ (Nat.mod_lt _ hpos)
  have hw4 : ∀ l, w (l + 4) = w l := fun l => by rw [hwall, hwall, ht4]
  have := hwall l
  rw [hw, ht] at this
  exact this

/-- Polar form of a point about `C`, measured clockwise from a reference point `y`: `x = C + ‖x - C‖ (cos, sin)(argAt C y - cw C y x)`. -/
theorem p4c_polar (C x y : P) :
    x = C + !₂[‖x - C‖ * Real.cos (argAt C y - cw C y x),
      ‖x - C‖ * Real.sin (argAt C y - cw C y x)] := by
  have hcw : argAt C y - cw C y x = argAt C x +
      (toIcoDiv Real.two_pi_pos 0 (argAt C y - argAt C x) : ℝ) * (2 * Real.pi) := by
    unfold cw; rw [toIcoMod, zsmul_eq_mul]; ring
  rw [hcw, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have e0 := Complex.norm_mul_cos_arg (⟨(x - C).ofLp 0, (x - C).ofLp 1⟩ : ℂ)
  have e1 := Complex.norm_mul_sin_arg (⟨(x - C).ofLp 0, (x - C).ofLp 1⟩ : ℂ)
  rw [ucf_cplx_norm] at e0 e1
  unfold argAt
  apply p4c_ext
  · rw [(p4c_pt C _ _).1, e0]; simp
  · rw [(p4c_pt C _ _).2, e1]; simp

/-- Scaling along a ray: if `x = C + ρx (cos φ, sin φ)` and `x' - C = κ • (x - C)`, then `x' = C + κ ρx (cos φ, sin φ)`. -/
theorem p4c_ray {C x x' : P} {κ ρx φ : ℝ} (hx : x = C + !₂[ρx * Real.cos φ, ρx * Real.sin φ])
    (h : x' - C = κ • (x - C)) :
    x' = C + !₂[κ * ρx * Real.cos φ, κ * ρx * Real.sin φ] := by
  have h0 : x'.ofLp 0 - C.ofLp 0 = κ * (x.ofLp 0 - C.ofLp 0) := by
    have := congrArg (fun v : P => v.ofLp 0) h; simpa using this
  have h1 : x'.ofLp 1 - C.ofLp 1 = κ * (x.ofLp 1 - C.ofLp 1) := by
    have := congrArg (fun v : P => v.ofLp 1) h; simpa using this
  have x0 : x.ofLp 0 = C.ofLp 0 + ρx * Real.cos φ := by rw [hx]; exact (p4c_pt C ρx φ).1
  have x1 : x.ofLp 1 = C.ofLp 1 + ρx * Real.sin φ := by rw [hx]; exact (p4c_pt C ρx φ).2
  rw [x0] at h0
  rw [x1] at h1
  apply p4c_ext
  · rw [(p4c_pt C _ _).1]; linear_combination h0
  · rw [(p4c_pt C _ _).2]; linear_combination h1

/-- **Obs. 5.2.27**: the non-movers form a regular `n/2`-gon on `SEC(S)`, kept in `T`, with a
point of `T` strictly inside each angular gap. -/
theorem pt4c_struct {S M T : Finset P} {g : P → P} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (hp : period S = 4)
    (hM : 2 * M.card = S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card)
    (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) :
    ∃ (m : ℕ) (θ : ℝ), 4 ≤ m ∧ Even m ∧ T.card = 2 * m ∧ 0 < radius S ∧
      (∀ k < m, polyVertex (center S) (radius S) θ m k ∈ T) ∧
      ∀ k < m, ∃ y ∈ T, ∃ r t : ℝ, 0 < r ∧ θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧
        t < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
        y = center S + !₂[r * Real.cos t, r * Real.sin t] := by
  obtain ⟨hn4, hrot⟩ := p4s_per h5 hC hp
  obtain ⟨m', hm'⟩ : ∃ m', S.card = 4 * m' := ⟨S.card / 4, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * m' := ⟨_, rfl⟩
  have hmR : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  obtain ⟨y, hy, hyM⟩ : ∃ y ∈ S, y ∉ M := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show S ⊆ M from fun x hx => h x hx)
    omega
  have hB4 := hrot y hy
  obtain ⟨z, -, hMz⟩ := hMc
  have hpos : 0 < S.card := by omega
  obtain ⟨-, d1, d2, d3⟩ := p4s_rot4 (A := alphaSeq S y) (I := S.image (alphaSeq S)) hp
    (fun i => by
      rw [← ucf_alpha_rot hC hy i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hy i))
    (fun L hL => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hy hw
      exact ⟨i, ucf_alpha_rot hC hy i⟩)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = theta S (cwSeq S y k) (cwSeq S y (k + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hL : ∀ a, alphaSeq S (cwSeq S y a) = p4cL t S.card a := by
    intro a
    unfold alphaSeq p4cL
    congr 1
    funext i
    rw [ht, ucf_seq_add, ucf_seq_add, show (i : ℕ) + 1 + a = (i : ℕ) + a + 1 by omega]
  have hrot' : ∀ l, (alphaSeq S y).rotate (l + 4) = (alphaSeq S y).rotate l := by
    intro l; rw [show l + 4 = 4 + l by omega, ← List.rotate_rotate, hB4]
  have ht4 : ∀ l, t (l + 4) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 4), fc_seq_succ S y l]
    apply p4s_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot']
  have tm : ∀ k, t k = t (k % 4) := by
    have key : ∀ q r, t (r + 4 * q) = t r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih => rw [show r + 4 * (q + 1) = (r + 4 * q) + 4 by ring, ht4, ih]
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 4]
    exact key _ _
  have hmuL : ∀ a, mu S (cwSeq S y a) = p4cMu t S.card a := by
    intro a; unfold mu betaSeq p4cMu; rw [hL]
  have hinjp : ∀ i j, i < S.card → j < S.card → cwSeq S y i = cwSeq S y j → i = j := by
    intro i j hi hj hij
    have hi' := fc_seq_rank hC hy i hi
    have hj' := fc_seq_rank hC hy j hj
    rw [hij] at hi'
    omega
  have hmumod : ∀ a, mu S (cwSeq S y a) = mu S (cwSeq S y (a % 4)) := by
    intro a
    unfold mu betaSeq
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, p4s_rot_mod hB4 a]
  have hMmem : ∀ x, x ∈ M ↔ x ∈ S ∧ mu S x = mu S z := by
    intro x; rw [hMz, analogyClass, Finset.mem_filter]
  -- the class of `y` is the residue class of `0`
  have hF1 : ∀ r, 1 ≤ r → r < 4 → p4cMu t S.card 0 ≠ p4cMu t S.card r := by
    intro r hr1 hr4 heq
    rw [← hmuL, ← hmuL] at heq
    have hcl := (hF y hy hyM).2
    have hU : ((Finset.range m').image fun i => cwSeq S y (4 * i)) ⊆
        S.filter fun w => mu S w = mu S y := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_filter.2 ⟨fc_seq_mem hy _, ?_⟩
      rw [hmumod, show 4 * i % 4 = 0 by omega]
      rfl
    have hr : cwSeq S y r ∈ S.filter fun w => mu S w = mu S y :=
      Finset.mem_filter.2 ⟨fc_seq_mem hy r, heq.symm⟩
    have hrU : cwSeq S y r ∉ (Finset.range m').image fun i => cwSeq S y (4 * i) := by
      intro h
      obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 h
      have hi' := Finset.mem_range.1 hi
      have := hinjp _ _ (by omega) (by omega) hie
      omega
    have hcardU : ((Finset.range m').image fun i => cwSeq S y (4 * i)).card = m' := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have := hinjp _ _ (by omega) (by omega) hij
      omega
    have := Finset.card_le_card (Finset.insert_subset hr hU)
    rw [Finset.card_insert_of_notMem hrU, hcardU] at this
    omega
  -- `M` holds two residues
  have hMex : ∀ x ∈ M, ∃ l, l < S.card ∧ cwSeq S y l = x := fun x hx => by
    obtain ⟨l, hl, e⟩ := ucf_seq_surj hC hy (hMS hx)
    exact ⟨l, hl, e⟩
  have hres : ∀ l, cwSeq S y l ∈ M → cwSeq S y (l % 4) ∈ M := by
    intro l h
    rw [hMmem] at h ⊢
    exact ⟨fc_seq_mem hy _, by rw [← hmumod]; exact h.2⟩
  have h0M : ∀ l, cwSeq S y l ∈ M → l % 4 ≠ 0 := by
    intro l h h0
    have := hres l h
    rw [h0] at this
    exact hyM this
  have hM2 : ∃ r1 r2, 1 ≤ r1 ∧ r1 < r2 ∧ r2 < 4 ∧ cwSeq S y r1 ∈ M ∧ cwSeq S y r2 ∈ M := by
    by_contra hno
    push Not at hno
    obtain ⟨x0, hx0⟩ : M.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨l0, hl0, rfl⟩ := hMex x0 hx0
    have hsub : M ⊆ (Finset.range m').image fun i => cwSeq S y (4 * i + l0 % 4) := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := hMex x hx
      have hsame : l % 4 = l0 % 4 := by
        by_contra hd
        have a1 := hres l hx
        have a2 := hres l0 hx0
        have b1 := h0M l hx
        have b2 := h0M l0 hx0
        rcases Nat.lt_or_gt_of_ne hd with hlt | hlt
        · exact hno (l % 4) (l0 % 4) (by omega) hlt (by omega) a1 a2
        · exact hno (l0 % 4) (l % 4) (by omega) hlt (by omega) a2 a1
      refine Finset.mem_image.2 ⟨l / 4, Finset.mem_range.2 (by omega), ?_⟩
      rw [← hsame]
      congr 1
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have hne : ∀ a b, a < b → b < 4 → p4cL t S.card a ≠ p4cL t S.card b := by
    intro a b hab hb heq
    rw [← hL, ← hL, ucf_alpha_rot hC hy, ucf_alpha_rot hC hy] at heq
    have hc := p4s_rot_cancel hab.le heq
    rcases (by omega : b - a = 1 ∨ b - a = 2 ∨ b - a = 3) with h | h | h <;> rw [h] at hc
    · exact d1 hc
    · exact d2 hc
    · exact d3 hc
  obtain ⟨r1, r2, hr1, hr12, hr2, hm1, hm2⟩ := hM2
  have hmu12 : p4cMu t S.card r1 = p4cMu t S.card r2 := by
    rw [← hmuL, ← hmuL, ((hMmem _).1 hm1).2, ((hMmem _).1 hm2).2]
  obtain ⟨t12, t03, n12, n23⟩ :=
    p4c_pattern tm hn4 (by omega) hne hF1 ⟨r1, r2, hr1, hr12, hr2, hmu12⟩
  have h2M : cwSeq S y 2 ∉ M := by
    intro h2
    have e2 := ((hMmem _).1 h2).2
    have e1 := ((hMmem _).1 hm1).2
    have e3 := ((hMmem _).1 hm2).2
    rw [hmuL] at e1 e2 e3
    have hr1u : r1 < 3 := by omega
    interval_cases r1 <;> interval_cases r2
    all_goals first | exact n12 (e1.trans e2.symm) | exact n23 (e2.trans e3.symm)
  have hnM : ∀ i, cwSeq S y (2 * i) ∉ M := by
    intro i h
    have hr := hres _ h
    rcases (by omega : 2 * i % 4 = 0 ∨ 2 * i % 4 = 2) with h0 | h0
    · exact h0M _ h h0
    · rw [h0] at hr; exact h2M hr
  -- gaps
  have hwt : ∀ l, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) = t l := by
    intro l; rw [ht]; exact p4c_wt h5 hC hy hB4 l
  have hpair : ∀ i, t (2 * i) + t (2 * i + 1) = t 0 + t 1 := by
    intro i
    rw [tm (2 * i), tm (2 * i + 1)]
    rcases (by omega : 2 * i % 4 = 0 ∨ 2 * i % 4 = 2) with h0 | h0
    · rw [h0, show (2 * i + 1) % 4 = 1 by omega]
    · rw [h0, show (2 * i + 1) % 4 = 3 by omega]; linarith
  have hsum : ∀ i, ∑ l ∈ Finset.range (2 * i), cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      i * (t 0 + t 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, hwt, hwt]
      push_cast
      linear_combination hpair i
  have htot : (m : ℝ) * (t 0 + t 1) = 2 * Real.pi := by
    rw [← hsum m, show 2 * m = S.card by omega]
    exact p4s_sum hC hy (by omega)
  have hgap : t 0 + t 1 = 2 * Real.pi / m := by
    rw [eq_div_iff hmne]; linear_combination htot
  have htpos : ∀ l, 0 < t l := fun l => by rw [← hwt]; exact p4c_wpos h5 hC hy l
  have hw2 : ∀ i, 0 < t (2 * i) ∧ t (2 * i) < 2 * Real.pi / m := by
    intro i
    have := hpair i
    have := htpos (2 * i)
    have := htpos (2 * i + 1)
    constructor <;> linarith
  have hcw2 : ∀ i, i < m → cw (center S) y (cwSeq S y (2 * i)) = i * (2 * Real.pi / m) := by
    intro i hi
    rw [p4s_partial hC hy (2 * i) (by omega), hsum, hgap]
  have hcw2' : ∀ i, i < m → cw (center S) y (cwSeq S y (2 * i + 1)) =
      i * (2 * Real.pi / m) + t (2 * i) := by
    intro i hi
    rw [p4s_partial hC hy (2 * i + 1) (by omega), Finset.sum_range_succ, hsum, hgap, hwt]
  -- positions
  have hyc : y ≠ center S := fc_ne_center hC hy (fc_seq_mem hy 1)
    (fun h => by have := hinjp 0 1 (by omega) (by omega) h; omega)
  have hRpos : 0 < radius S := by
    rw [← (hF y hy hyM).1]; exact dist_pos.2 hyc
  have hnorm : ∀ i, ‖cwSeq S y (2 * i) - center S‖ = radius S := fun i => by
    rw [← dist_eq_norm]; exact (hF _ (fc_seq_mem hy _) (hnM i)).1
  have hTS : ∀ x ∈ S, g x ∈ T := fun x hx => by rw [hT]; exact Finset.mem_image_of_mem _ hx
  have hpT : ∀ i, cwSeq S y (2 * i) ∈ T := fun i => by
    rw [← hfix _ (fc_seq_mem hy _) (hnM i)]; exact hTS _ (fc_seq_mem hy _)
  have hray' : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) := by
    intro x hx
    by_cases hxM : x ∈ M
    · obtain ⟨k, hk, he, -, -⟩ := hray x hxM
      exact ⟨k, hk, he⟩
    · exact ⟨1, one_pos, by rw [hfix x hx hxM, one_smul]⟩
  have hTcard : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  refine ⟨m, argAt (center S) y, by omega, ⟨m', by omega⟩, by rw [hTcard]; omega, hRpos, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i, i < m ∧ ((k = 0 ∧ i = 0) ∨ k + i = m) := by
      by_cases k0 : k = 0
      · exact ⟨0, by omega, Or.inl ⟨k0, rfl⟩⟩
      · exact ⟨m - k, by omega, Or.inr (by omega)⟩
    have hx := p4c_polar (center S) (cwSeq S y (2 * i)) y
    rw [hcw2 i hi, hnorm i] at hx
    have e : polyVertex (center S) (radius S) (argAt (center S) y) m k = cwSeq S y (2 * i) := by
      rw [p4c_pv, hx]
      rcases hki with ⟨rfl, rfl⟩ | hki
      · simp
      · have hkr : (k : ℝ) + i = m := by exact_mod_cast hki
        have ha : argAt (center S) y + 2 * Real.pi * k / m =
            argAt (center S) y - i * (2 * Real.pi / m) + 2 * Real.pi := by
          rw [show (k : ℝ) = m - i by linarith]; field_simp; ring
        rw [ha, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [e]; exact hpT i
  · intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i, i < m ∧ k + 1 + i = m := ⟨m - 1 - k, by omega, by omega⟩
    have hxS : cwSeq S y (2 * i + 1) ∈ S := fc_seq_mem hy _
    obtain ⟨κ, hκ, hgx⟩ := hray' _ hxS
    have hxc : cwSeq S y (2 * i + 1) ≠ center S := fc_ne_center hC hxS hy
      (fun h => by have := hinjp _ 0 (by omega) (by omega) h; omega)
    have hρx : 0 < ‖cwSeq S y (2 * i + 1) - center S‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    have hx := p4c_polar (center S) (cwSeq S y (2 * i + 1)) y
    rw [hcw2' i hi] at hx
    have ha : argAt (center S) y - (i * (2 * Real.pi / m) + t (2 * i)) =
        (argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - t (2 * i)) - 2 * Real.pi := by
      have hkr : ((k + 1 : ℕ) : ℝ) + i = m := by exact_mod_cast hki
      rw [show ((k + 1 : ℕ) : ℝ) = m - i by linarith]; field_simp; ring
    rw [ha, Real.cos_sub_two_pi, Real.sin_sub_two_pi] at hx
    obtain ⟨hw0, hw1⟩ := hw2 i
    refine ⟨g (cwSeq S y (2 * i + 1)), hTS _ hxS, κ * ‖cwSeq S y (2 * i + 1) - center S‖,
      argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - t (2 * i),
      mul_pos hκ hρx, ?_, ?_, p4c_ray hx hgx⟩
    · have : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m = 2 * Real.pi * k / m + 2 * Real.pi / m := by
        push_cast; ring
      linarith
    · linarith

/-- **Lemma 5.2.24** (period-4 completions). Let `S` (more than 5 robots, not co-radial, period 4) have a set `M` of half the robots, one analogy class, every other robot on `SEC(S)` with a class of size `n/4`; let `g` be injective on `S`, fix the robots outside `M` and move each robot of `M` along its own ray from `center S` (a positive multiple) to a distance in `[radius S / 3, radius S]`, and let `T = g(S)`. Then the centre `o` of any marked supporting polygon `IsMarkedSupporting T o ρ φ p` is `center S`. Proved from `pt4c_struct` (Obs. 5.2.27) and `pt4c_geom`; the hypotheses `h3`, `hB`, `hcT`, `hrT`, `hCT` and `hα` are part of the interface used by `pt4_core` and are not needed in the proof. -/
theorem pt4_centre {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 4)
    (hM : 2 * M.card = S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card)
    (hB : IsBiPeriodic S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    o = center S := by
  have _h1 := h3
  have _h2 := hB
  have _h3 := hcT
  have _h4 := hrT
  have _h5 := hCT
  have _h6 := hα
  obtain ⟨m, θ, hm, hme, hTc, hR, hV, hY⟩ :=
    pt4c_struct h5 hC hp hM hMS hF hMc hinj hT hfix hray
  exact pt4c_geom hm hme hTc hR hV hY hsup

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
