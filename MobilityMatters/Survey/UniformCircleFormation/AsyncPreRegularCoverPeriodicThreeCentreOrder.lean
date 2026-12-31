module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.7, local form (angular order around an interior point)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.7 (as used in Lemma 5.2.24 p. 50). Subtask of #1171 (`pt3_centre`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.7 (points between two points around an interior point lie on the marked edges between theirs) | `p3c_local` | PROVED |

Proof of `p3c_local`. Write `or a b c = det (b - a, c - a)` (`p3o_or`). Seen from the interior
point `c`, `y - c = (P (x - c) + Q (x' - c)) / D` with `D = R R' sin (B - A)`,
`P = r R' sin (B - t)`, `Q = R r sin (t - A)` all positive; since `y` lies on an edge line and
`c`, `x`, `x'` lie (strictly, resp. weakly) inside it, `P + Q ≥ D`, i.e. `or x x' y ≤ 0`
(`y` lies beyond the chord `x x'`). Lift the marked edge of `y` to `2b + p` with
`a ≤ b < a + n/2`. If `b > a'`, the vertex indices of the three edges are in strict cyclic
order and the triangle orientation of three regular-polygon vertices `i < j < l < i + n` is
`4 ρ² sin u sin w sin (u + w) > 0` (`p3o_vert`); orientation is affine in each argument, so
`or x x' y > 0` (`p3o_segs`), a contradiction. When `a = a'`, `x' - x` is a positive multiple of
the edge direction (`or c x x' = D > 0` and `or c V V' = 2 ρ sin (π/n) (h - ⟪c - o, N⟫) > 0`,
`p3o_edge`), and again `or x x' y > 0`.

Imports only the stub's imports (`AsyncPreRegularCoverDefs`, `AsyncCircleSupportingUnique`).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Orientation of the triangle `a b c`: `det (b - a, c - a)`. -/
def p3o_or (a b c : P) : ℝ :=
  (b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) - (b.ofLp 1 - a.ofLp 1) * (c.ofLp 0 - a.ofLp 0)


/-- The inner product `⟪z - o, N⟫` written in coordinates: `(z₀ - o₀) * N₀ + (z₁ - o₁) * N₁`, for points `z o` and a vector `N` of the plane. -/
theorem p3o_in (z o N : P) :
    inner ℝ (z - o) N = (z.ofLp 0 - o.ofLp 0) * N.ofLp 0 + (z.ofLp 1 - o.ofLp 1) * N.ofLp 1 := by
  rw [ucf_inner_coords]; simp

/-- The first coordinate of `c + !₂[u, v]` is `c₀ + u`. -/
theorem p3o_pt0 (c : P) (u v : ℝ) : (c + !₂[u, v]).ofLp 0 = c.ofLp 0 + u := by simp

/-- The second coordinate of `c + !₂[u, v]` is `c₁ + v`. -/
theorem p3o_pt1 (c : P) (u v : ℝ) : (c + !₂[u, v]).ofLp 1 = c.ofLp 1 + v := by simp

/-- Coordinates of a linear combination of two points: both coordinates of `s • a + t • b` are `s * a_i + t * b_i`, for `i = 0, 1`. -/
theorem p3o_sc (a b : P) (s t : ℝ) :
    (s • a + t • b).ofLp 0 = s * a.ofLp 0 + t * b.ofLp 0 ∧
    (s • a + t • b).ofLp 1 = s * a.ofLp 1 + t * b.ofLp 1 := by
  simp

/-- Unfolding of `polyVertex c R θ m k`, vertex `k` of the regular `m`-gon with centre `c`, radius `R` and phase `θ`: it equals `c + !₂[R cos (θ + 2πk/m), R sin (θ + 2πk/m)]` (true by `rfl`). -/
theorem p3o_pv (c : P) (R θ : ℝ) (m k : ℕ) :
    polyVertex c R θ m k = c + !₂[R * Real.cos (θ + 2 * Real.pi * k / m),
      R * Real.sin (θ + 2 * Real.pi * k / m)] := rfl

/-- First coordinate of the unit normal `polyEdgesNormal φ n l` of edge `l` of the regular `n`-gon: `cos (φ + π (2l + 1) / n)`. -/
theorem p3o_nrm0 (φ : ℝ) (n l : ℕ) :
    (polyEdgesNormal φ n l).ofLp 0 = Real.cos (φ + Real.pi * (2 * l + 1) / n) := by
  simp [polyEdgesNormal]

/-- Second coordinate of the unit normal `polyEdgesNormal φ n l` of edge `l` of the regular `n`-gon: `sin (φ + π (2l + 1) / n)`. -/
theorem p3o_nrm1 (φ : ℝ) (n l : ℕ) :
    (polyEdgesNormal φ n l).ofLp 1 = Real.sin (φ + Real.pi * (2 * l + 1) / n) := by
  simp [polyEdgesNormal]

/-- Orientation is invariant under cyclic rotation of its arguments: `p3o_or a b c = p3o_or b c a`. -/
theorem p3o_cyc (a b c : P) : p3o_or a b c = p3o_or b c a := by
  unfold p3o_or; ring

/-- Orientation is affine in its first argument: positive at both ends of a segment, positive
along it. -/
theorem p3o_seg {a b x q r : P} (hx : x ∈ segment ℝ a b) (ha : 0 < p3o_or a q r)
    (hb : 0 < p3o_or b q r) : 0 < p3o_or x q r := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have e : p3o_or (s • a + t • b) q r = s * p3o_or a q r + t * p3o_or b q r := by
    obtain rfl : s = 1 - t := by linarith
    unfold p3o_or
    rw [(p3o_sc a b (1 - t) t).1, (p3o_sc a b (1 - t) t).2]
    ring
  rw [e]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_pos hs' ha, mul_nonneg ht hb.le]
  · have ht' : 0 < t := by linarith
    nlinarith [mul_pos ht' hb, mul_nonneg hs ha.le]

/-- Orientation positive at the eight corners of three segments is positive on them. -/
theorem p3o_segs {a1 b1 a2 b2 a3 b3 x y z : P} (hx : x ∈ segment ℝ a1 b1)
    (hy : y ∈ segment ℝ a2 b2) (hz : z ∈ segment ℝ a3 b3)
    (h : ∀ p q r : P, (p = a1 ∨ p = b1) → (q = a2 ∨ q = b2) → (r = a3 ∨ r = b3) →
      0 < p3o_or p q r) : 0 < p3o_or x y z := by
  have k : ∀ p, (p = a1 ∨ p = b1) → 0 < p3o_or p y z := by
    intro p hp
    rw [p3o_cyc]
    have k2 : ∀ q, (q = a2 ∨ q = b2) → 0 < p3o_or q z p := by
      intro q hq
      rw [p3o_cyc]
      have k3 : ∀ r, (r = a3 ∨ r = b3) → 0 < p3o_or r p q := by
        intro r hr
        rw [p3o_cyc]
        exact h p q r hp hq hr
      exact p3o_seg hz (k3 _ (Or.inl rfl)) (k3 _ (Or.inr rfl))
    exact p3o_seg hy (k2 _ (Or.inl rfl)) (k2 _ (Or.inr rfl))
  exact p3o_seg hx (k _ (Or.inl rfl)) (k _ (Or.inr rfl))

theorem p3o_circ (o : P) (ρ α β γ : ℝ) :
    p3o_or (o + !₂[ρ * Real.cos α, ρ * Real.sin α]) (o + !₂[ρ * Real.cos β, ρ * Real.sin β])
      (o + !₂[ρ * Real.cos γ, ρ * Real.sin γ]) =
      ρ ^ 2 * (Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α)) := by
  unfold p3o_or
  simp only [p3o_pt0, p3o_pt1, Real.sin_sub]
  ring

theorem p3o_trig (u w : ℝ) :
    Real.sin (2 * u) + Real.sin (2 * w) - Real.sin (2 * u + 2 * w) =
      4 * Real.sin u * Real.sin w * Real.sin (u + w) := by
  simp only [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-4 * Real.sin w * Real.cos w) * Real.sin_sq_add_cos_sq u +
    (-4 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq w

/-- Three vertices `i < j < l < i + n` of a regular polygon are in counterclockwise order. -/
theorem p3o_vert (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ) {i j l : ℕ}
    (hij : i < j) (hjl : j < l) (hli : l < i + n) :
    0 < p3o_or (polyVertex o ρ φ n i) (polyVertex o ρ φ n j) (polyVertex o ρ φ n l) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [p3o_pv, p3o_pv, p3o_pv, p3o_circ]
  have e1 : φ + 2 * Real.pi * (j : ℝ) / n - (φ + 2 * Real.pi * (i : ℝ) / n) =
      2 * (Real.pi * ((j : ℝ) - i) / n) := by ring
  have e2 : φ + 2 * Real.pi * (l : ℝ) / n - (φ + 2 * Real.pi * (j : ℝ) / n) =
      2 * (Real.pi * ((l : ℝ) - j) / n) := by ring
  have e3 : φ + 2 * Real.pi * (l : ℝ) / n - (φ + 2 * Real.pi * (i : ℝ) / n) =
      2 * (Real.pi * ((j : ℝ) - i) / n) + 2 * (Real.pi * ((l : ℝ) - j) / n) := by ring
  rw [e1, e2, e3, p3o_trig]
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjl' : (j : ℝ) < l := by exact_mod_cast hjl
  have hli' : (l : ℝ) < i + n := by exact_mod_cast hli
  have hu : 0 < Real.pi * ((j : ℝ) - i) / n :=
    div_pos (mul_pos Real.pi_pos (sub_pos.2 hij')) hn'
  have hw : 0 < Real.pi * ((l : ℝ) - j) / n :=
    div_pos (mul_pos Real.pi_pos (sub_pos.2 hjl')) hn'
  have huw : Real.pi * ((j : ℝ) - i) / n + Real.pi * ((l : ℝ) - j) / n < Real.pi := by
    rw [← add_div, div_lt_iff₀ hn']
    nlinarith [Real.pi_pos]
  have s1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have s2 := Real.sin_pos_of_pos_of_lt_pi hw (by linarith)
  have s3 := Real.sin_pos_of_pos_of_lt_pi (add_pos hu hw) huw
  have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) s1) s2) s3
  positivity

theorem p3o_edge0 (o z : P) (ρ μ δ : ℝ) :
    p3o_or z (o + !₂[ρ * Real.cos (μ - δ), ρ * Real.sin (μ - δ)])
      (o + !₂[ρ * Real.cos (μ + δ), ρ * Real.sin (μ + δ)]) =
      2 * ρ * Real.sin δ * (ρ * Real.cos δ -
        ((z.ofLp 0 - o.ofLp 0) * Real.cos μ + (z.ofLp 1 - o.ofLp 1) * Real.sin μ)) := by
  unfold p3o_or
  simp only [p3o_pt0, p3o_pt1, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  linear_combination (2 * ρ ^ 2 * Real.sin δ * Real.cos δ) * Real.sin_sq_add_cos_sq μ

/-- Orientation of a point against an edge: proportional to its distance inside the edge line. -/
theorem p3o_edge (o z : P) (ρ φ : ℝ) (n K : ℕ) :
    p3o_or z (polyVertex o ρ φ n K) (polyVertex o ρ φ n (K + 1)) =
      2 * ρ * Real.sin (Real.pi / n) *
        (ρ * Real.cos (Real.pi / n) - inner ℝ (z - o) (polyEdgesNormal φ n K)) := by
  have e1 : φ + 2 * Real.pi * (K : ℝ) / n =
      (φ + Real.pi * (2 * (K : ℝ) + 1) / n) - Real.pi / n := by ring
  have e2 : φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n =
      (φ + Real.pi * (2 * (K : ℝ) + 1) / n) + Real.pi / n := by push_cast; ring
  rw [p3o_pv, p3o_pv, e1, e2, p3o_edge0, p3o_in, p3o_nrm0, p3o_nrm1]

theorem p3c_local {T : Finset P} {o c x x' y : P} {ρ φ R R' r A B t : ℝ} {p a a' : ℕ}
    (hn : 6 ≤ T.card) (hsup : IsMarkedSupporting T o ρ φ p)
    (hint : ∀ k : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card k) <
      ρ * Real.cos (Real.pi / T.card))
    (hR : 0 < R) (hR' : 0 < R') (hr : 0 < r)
    (hAt : A < t) (htB : t < B) (hBA : B - A < Real.pi)
    (hx : x = c + !₂[R * Real.cos A, R * Real.sin A])
    (hx' : x' = c + !₂[R' * Real.cos B, R' * Real.sin B])
    (hy : y = c + !₂[r * Real.cos t, r * Real.sin t]) (hyT : y ∈ T)
    (hxe : x ∈ supEdge o ρ φ T.card (2 * a + p)) (hx'e : x' ∈ supEdge o ρ φ T.card (2 * a' + p))
    (haa : a ≤ a') (ha' : 2 * a' < 2 * a + T.card) :
    ∃ b : ℕ, a ≤ b ∧ b ≤ a' ∧ y ∈ supEdge o ρ φ T.card (2 * b + p) := by
  obtain ⟨b0, hb0⟩ := supUnique_cover hn hsup hyT
  obtain ⟨hρ, hev, -⟩ := hsup
  have hn0 : 0 < T.card := by omega
  obtain ⟨m, hm⟩ := hev
  have hm0 : 0 < m := by omega
  -- lift the marked edge of `y` to `2 (a + d) + p` with `d < m`
  obtain ⟨d, hd⟩ : ∃ d, d = (b0 + m * a - a) % m := ⟨_, rfl⟩
  have hdm : d < m := hd ▸ Nat.mod_lt _ hm0
  have hdiv := Nat.div_add_mod (b0 + m * a - a) m
  rw [← hd] at hdiv
  obtain ⟨q, hq⟩ : ∃ q, q = (b0 + m * a - a) / m := ⟨_, rfl⟩
  rw [← hq] at hdiv
  have hma : a ≤ m * a := Nat.le_mul_of_pos_left a hm0
  obtain ⟨M, hM⟩ : ∃ M, M = m * a := ⟨_, rfl⟩
  rw [← hM] at hdiv hma
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * q := ⟨_, rfl⟩
  rw [← hQ] at hdiv
  have hmod : (2 * (a + d) + p) % T.card = (2 * b0 + p) % T.card := by
    have e1 : 2 * (a + d) + p + T.card * q = 2 * b0 + p + T.card * a := by
      have h1 : (m + m) * q = Q + Q := by rw [hQ]; ring
      have h2 : (m + m) * a = M + M := by rw [hM]; ring
      rw [hm, h1, h2]
      omega
    have := congrArg (· % T.card) e1
    simpa [Nat.add_mul_mod_self_left] using this
  have hyL : y ∈ supEdge o ρ φ T.card (2 * (a + d) + p) := by
    rw [supUnique_edge_mod o ρ φ hn0 hmod]; exact hb0
  by_cases hb : a + d ≤ a'
  · exact ⟨a + d, by omega, hb, hyL⟩
  exfalso
  push Not at hb
  -- seen from `c`: `y` lies beyond the chord `x x'`
  have sD : 0 < Real.sin (B - A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hBA
  have sa : 0 < Real.sin (B - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sb : 0 < Real.sin (t - A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have x0 : x.ofLp 0 = c.ofLp 0 + R * Real.cos A := by rw [hx, p3o_pt0]
  have x1 : x.ofLp 1 = c.ofLp 1 + R * Real.sin A := by rw [hx, p3o_pt1]
  have x'0 : x'.ofLp 0 = c.ofLp 0 + R' * Real.cos B := by rw [hx', p3o_pt0]
  have x'1 : x'.ofLp 1 = c.ofLp 1 + R' * Real.sin B := by rw [hx', p3o_pt1]
  have y0 : y.ofLp 0 = c.ofLp 0 + r * Real.cos t := by rw [hy, p3o_pt0]
  have y1 : y.ofLp 1 = c.ofLp 1 + r * Real.sin t := by rw [hy, p3o_pt1]
  have fN : ∀ N : P, (inner ℝ (y - o) N - inner ℝ (c - o) N) * (R * R' * Real.sin (B - A)) =
      r * R' * Real.sin (B - t) * (inner ℝ (x - o) N - inner ℝ (c - o) N) +
        R * r * Real.sin (t - A) * (inner ℝ (x' - o) N - inner ℝ (c - o) N) := by
    intro N
    rw [p3o_in y, p3o_in c, p3o_in x, p3o_in x', y0, y1, x0, x1, x'0, x'1]
    simp only [Real.sin_sub]
    ring
  have f1 := fN (polyEdgesNormal φ T.card (2 * (a + d) + p))
  rw [supUnique_sv_eq o ρ φ T.card _ hyL] at f1
  have lx := supUnique_sv_le o φ hn0 hρ (2 * (a + d) + p) (2 * a + p) hxe
  have lx' := supUnique_sv_le o φ hn0 hρ (2 * (a + d) + p) (2 * a' + p) hx'e
  have lc := hint (2 * (a + d) + p)
  have hP : 0 < r * R' * Real.sin (B - t) := mul_pos (mul_pos hr hR') sa
  have hQ' : 0 < R * r * Real.sin (t - A) := mul_pos (mul_pos hR hr) sb
  have hD : 0 < R * R' * Real.sin (B - A) := mul_pos (mul_pos hR hR') sD
  have key : R * R' * Real.sin (B - A) ≤ r * R' * Real.sin (B - t) + R * r * Real.sin (t - A) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (sub_pos.2 lc), mul_le_mul_of_nonneg_left lx hP.le,
      mul_le_mul_of_nonneg_left lx' hQ'.le]
  have horE : p3o_or x x' y =
      R * R' * Real.sin (B - A) - r * R' * Real.sin (B - t) - R * r * Real.sin (t - A) := by
    unfold p3o_or
    rw [x0, x1, x'0, x'1, y0, y1]
    simp only [Real.sin_sub]
    ring
  have hor : p3o_or x x' y ≤ 0 := by rw [horE]; linarith
  rcases Nat.lt_or_ge a a' with hlt | hge
  · -- the three edges are in strict cyclic order
    have : 0 < p3o_or x x' y := by
      apply p3o_segs hxe hx'e hyL
      intro q1 q2 q3 h1 h2 h3
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        exact p3o_vert o φ hn0 hρ (by omega) (by omega) (by omega)
    linarith
  · -- `x`, `x'` on the same edge, `x'` ahead of `x`
    have haa' : a' = a := le_antisymm hge haa
    rw [haa'] at hx'e
    obtain ⟨s1, t1, hs1, ht1, hst1, hx1⟩ := hxe
    obtain ⟨s2, t2, hs2, ht2, hst2, hx2⟩ := hx'e
    obtain rfl : s1 = 1 - t1 := by linarith
    obtain rfl : s2 = 1 - t2 := by linarith
    have xs0 := (p3o_sc (polyVertex o ρ φ T.card (2 * a + p))
      (polyVertex o ρ φ T.card (2 * a + p + 1)) (1 - t1) t1).1
    have xs1 := (p3o_sc (polyVertex o ρ φ T.card (2 * a + p))
      (polyVertex o ρ φ T.card (2 * a + p + 1)) (1 - t1) t1).2
    have x's0 := (p3o_sc (polyVertex o ρ φ T.card (2 * a + p))
      (polyVertex o ρ φ T.card (2 * a + p + 1)) (1 - t2) t2).1
    have x's1 := (p3o_sc (polyVertex o ρ φ T.card (2 * a + p))
      (polyVertex o ρ φ T.card (2 * a + p + 1)) (1 - t2) t2).2
    rw [hx1] at xs0 xs1
    rw [hx2] at x's0 x's1
    have I1 : p3o_or x x' y = (t2 - t1) * p3o_or (polyVertex o ρ φ T.card (2 * a + p))
        (polyVertex o ρ φ T.card (2 * a + p + 1)) y := by
      unfold p3o_or
      rw [xs0, xs1, x's0, x's1]
      ring
    have I2 : p3o_or c x x' = (t2 - t1) * p3o_or c (polyVertex o ρ φ T.card (2 * a + p))
        (polyVertex o ρ φ T.card (2 * a + p + 1)) := by
      unfold p3o_or
      rw [xs0, xs1, x's0, x's1]
      ring
    have hDc : p3o_or c x x' = R * R' * Real.sin (B - A) := by
      unfold p3o_or
      rw [x0, x1, x'0, x'1]
      simp only [Real.sin_sub]
      ring
    have hn' : (0 : ℝ) < T.card := by exact_mod_cast hn0
    have sδ : 0 < Real.sin (Real.pi / T.card) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn')
        (div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < T.card by omega)))
    have hE : 0 < p3o_or c (polyVertex o ρ φ T.card (2 * a + p))
        (polyVertex o ρ φ T.card (2 * a + p + 1)) := by
      rw [p3o_edge]
      exact mul_pos (mul_pos (mul_pos two_pos hρ) sδ) (sub_pos.2 (hint (2 * a + p)))
    have ht : 0 < t2 - t1 := by
      have e := I2.symm.trans hDc
      exact lt_of_mul_lt_mul_right (by rw [zero_mul, e]; exact hD) hE.le
    have hF : 0 < p3o_or (polyVertex o ρ φ T.card (2 * a + p))
        (polyVertex o ρ φ T.card (2 * a + p + 1)) y := by
      rw [p3o_cyc, p3o_cyc]
      apply p3o_seg hyL <;> rw [p3o_cyc] <;>
        exact p3o_vert o φ hn0 hρ (by omega) (by omega) (by omega)
    have h3 : 0 < p3o_or x x' y := by rw [I1]; exact mul_pos ht hF
    exact (not_le.2 h3) hor

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
