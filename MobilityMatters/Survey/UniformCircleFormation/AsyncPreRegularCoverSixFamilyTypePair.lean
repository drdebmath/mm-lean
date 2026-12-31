module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyTypeNorm

@[expose] public section

/-!
# n = 6 companion continuum: one pairing and orientation of the still points (#1240 piece U2)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54, Lemma 5.2.31 pp. 54-55.
Subtask of #1240 (#1204 piece U: `sixFamily_type`).

| Source | Lean name | Status |
| --- | --- | --- |
| the still pair on edge 0 (ccw after the movers' edge 4) is the same for every companion completion | `sixType_pair` | PROVED |
| (helper) seen from a point strictly inside every edge line, points of edges 4, 0, 2 of a regular hexagon are in counterclockwise order: at least two of the three cross products are positive | `tp_major` (polynomial core `tp_core`) | PROVED |
| (helper) a still point moving from edge 0 to edge 2 while another moves from edge 2 to edge 0 reverses that order | `tp_orient` | PROVED |
| (helper) counting: two still points on each of edges 0, 2 | `tp_dir` | PROVED |

Proof. Let `z = center S`. For a normalised hexagon (marking 0, movers on edge 4) with `z`
strictly inside every edge line (`apf_inside`), and `q` on edge 4, `c` on edge 0, `e` on edge 2,
at least two of `cross (q - z) (c - z)`, `cross (c - z) (e - z)`, `cross (e - z) (q - z)` are
positive (`tp_major`): in coordinates (vertex `i` at angle `φ + iπ/3`), with `q, c, e` at the
parameters `l, m, n ∈ [0, 1]` of their edges, the identity
`(1 + n) F₁ + (2 - l) F₂ = ρ Δ (ρ cos(π/6) - ⟪z - o, n₀⟫)` holds with
`Δ = 2 + (1 - l)(1 - m)(1 - n) + lmn > 0` (and its two rotations, edges 2 and 4), so two
non-positive cross products would put `z` outside an edge line (`tp_core`, a
`linear_combination` certificate modulo `cos² φ + sin² φ = 1`). Take a mover `a` (`sixFamily_pair`);
its images in two companion completions `T`, `T'` are `z + k (a - z)`, `z + k' (a - z)`,
`k, k' > 0`, on edge 4 of each, and the still points are fixed. If a still point `c` were on
edge 0 of `T` and edge 2 of `T'` and a still point `e` on edge 2 of `T` and edge 0 of `T'`, the
majority statement for `T` (order `a, c, e`) and for `T'` (order `a, e, c`) would give two
positive and two negative signs among the three cross products of the rays of `a, c, e`
(`tp_orient`, `tp_contra`). Each still point lies on exactly one of edges 0, 2 and each holds two
(`stn_count`); so if `x` were on edge 0 of `T` but not of `T'`, the two still points of edge 0 of
`T'` would both be on edge 0 of `T`, three points there (`tp_dir`). This replaces the cone /
cyclic-order argument of the brief by sign conditions; the pairing uniqueness `sixPair_unique` is
not needed. The hypothesis `hinf` is used only for `M = {a, b}` (`sixFamily_pair`), `hC`, `h4`
for `M ⊆ S`. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- At least two of three reals are positive. -/
def tpMaj (a b c : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ (0 < b ∧ 0 < c) ∨ (0 < c ∧ 0 < a)

/-- Two non-positive reals `F`, `G` cannot satisfy `a * F + b * G = K` with `a, b ≥ 0` and `K > 0`. -/
theorem tp_two {F G a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 < K) (h : a * F + b * G = K)
    (hF : F ≤ 0) (hG : G ≤ 0) : False := by
  have h1 := mul_le_mul_of_nonneg_left hF ha
  have h2 := mul_le_mul_of_nonneg_left hG hb
  rw [mul_zero] at h1 h2
  linarith

/-- The polynomial core: a regular hexagon (phase cosine `C`, sine `S`, radius `r`, centre at the
origin), `q` on edge 4, `c` on edge 0, `e` on edge 2, `Z` strictly inside the lines of edges
0, 2, 4. Then at least two of the three cross products `(q, c)`, `(c, e)`, `(e, q)` seen from `Z`
are positive. -/
theorem tp_core {C S s3 r l m n Z0 Z1 q0 q1 c0 c1 e0 e1 : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (hr : 0 < r) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hn0 : 0 ≤ n)
    (hn1 : n ≤ 1)
    (hq0 : q0 = r * ((1 - l) * (C * (-1 / 2) - S * (-s3 / 2)) + l * (C * (1 / 2) - S * (-s3 / 2))))
    (hq1 : q1 = r * ((1 - l) * (S * (-1 / 2) + C * (-s3 / 2)) + l * (S * (1 / 2) + C * (-s3 / 2))))
    (hc0 : c0 = r * ((1 - m) * (C * 1 - S * 0) + m * (C * (1 / 2) - S * (s3 / 2))))
    (hc1 : c1 = r * ((1 - m) * (S * 1 + C * 0) + m * (S * (1 / 2) + C * (s3 / 2))))
    (he0 : e0 = r * ((1 - n) * (C * (-1 / 2) - S * (s3 / 2)) + n * (C * (-1) - S * 0)))
    (he1 : e1 = r * ((1 - n) * (S * (-1 / 2) + C * (s3 / 2)) + n * (S * (-1) + C * 0)))
    (h0 : Z0 * (C * (s3 / 2) - S * (1 / 2)) + Z1 * (S * (s3 / 2) + C * (1 / 2)) < r * (s3 / 2))
    (h2 : Z0 * (C * (-s3 / 2) - S * (1 / 2)) + Z1 * (S * (-s3 / 2) + C * (1 / 2)) <
      r * (s3 / 2))
    (h4 : Z0 * (C * 0 - S * (-1)) + Z1 * (S * 0 + C * (-1)) < r * (s3 / 2)) :
    tpMaj ((q0 - Z0) * (c1 - Z1) - (q1 - Z1) * (c0 - Z0))
      ((c0 - Z0) * (e1 - Z1) - (c1 - Z1) * (e0 - Z0))
      ((e0 - Z0) * (q1 - Z1) - (e1 - Z1) * (q0 - Z0)) := by
  set Δ := 3 - l - m - n + l * m + l * n + m * n with hΔ
  have hΔp : 0 < Δ := by
    have e : Δ = 2 + (1 - l) * (1 - m) * (1 - n) + l * m * n := by rw [hΔ]; ring
    have p1 : 0 ≤ (1 - l) * (1 - m) * (1 - n) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have p2 : 0 ≤ l * m * n := mul_nonneg (mul_nonneg hl0 hm0) hn0
    linarith
  have hrΔ : 0 < r * Δ := mul_pos hr hΔp
  have k0 : (1 + n) * ((q0 - Z0) * (c1 - Z1) - (q1 - Z1) * (c0 - Z0)) +
      (2 - l) * ((c0 - Z0) * (e1 - Z1) - (c1 - Z1) * (e0 - Z0)) =
      r * Δ * (r * (s3 / 2) - (Z0 * (C * (s3 / 2) - S * (1 / 2)) +
        Z1 * (S * (s3 / 2) + C * (1 / 2)))) := by
    subst hq0 hq1 hc0 hc1 he0 he1
    rw [hΔ]
    linear_combination (r ^ 2 * s3 * (3 - l - m - n + l * m + l * n + m * n) / 2) * hCS
  have k2 : (1 + l) * ((c0 - Z0) * (e1 - Z1) - (c1 - Z1) * (e0 - Z0)) +
      (2 - m) * ((e0 - Z0) * (q1 - Z1) - (e1 - Z1) * (q0 - Z0)) =
      r * Δ * (r * (s3 / 2) - (Z0 * (C * (-s3 / 2) - S * (1 / 2)) +
        Z1 * (S * (-s3 / 2) + C * (1 / 2)))) := by
    subst hq0 hq1 hc0 hc1 he0 he1
    rw [hΔ]
    linear_combination (r ^ 2 * s3 * (3 - l - m - n + l * m + l * n + m * n) / 2) * hCS
  have k4 : (1 + m) * ((e0 - Z0) * (q1 - Z1) - (e1 - Z1) * (q0 - Z0)) +
      (2 - n) * ((q0 - Z0) * (c1 - Z1) - (q1 - Z1) * (c0 - Z0)) =
      r * Δ * (r * (s3 / 2) - (Z0 * (C * 0 - S * (-1)) + Z1 * (S * 0 + C * (-1)))) := by
    subst hq0 hq1 hc0 hc1 he0 he1
    rw [hΔ]
    linear_combination (r ^ 2 * s3 * (3 - l - m - n + l * m + l * n + m * n) / 2) * hCS
  generalize (q0 - Z0) * (c1 - Z1) - (q1 - Z1) * (c0 - Z0) = F1 at k0 k4 ⊢
  generalize (c0 - Z0) * (e1 - Z1) - (c1 - Z1) * (e0 - Z0) = F2 at k0 k2 ⊢
  generalize (e0 - Z0) * (q1 - Z1) - (e1 - Z1) * (q0 - Z0) = F3 at k2 k4 ⊢
  have A0 := tp_two (F := F1) (G := F2) (by linarith) (by linarith)
    (mul_pos hrΔ (by linarith)) k0
  have A2 := tp_two (F := F2) (G := F3) (by linarith) (by linarith)
    (mul_pos hrΔ (by linarith)) k2
  have A4 := tp_two (F := F3) (G := F1) (by linarith) (by linarith)
    (mul_pos hrΔ (by linarith)) k4
  unfold tpMaj
  rcases lt_or_ge 0 F1 with p1 | p1 <;> rcases lt_or_ge 0 F2 with p2 | p2 <;>
    rcases lt_or_ge 0 F3 with p3 | p3 <;>
    first
    | exact Or.inl ⟨p1, p2⟩
    | exact Or.inr (Or.inl ⟨p2, p3⟩)
    | exact Or.inr (Or.inr ⟨p3, p1⟩)
    | exact (A0 p1 p2).elim
    | exact (A2 p2 p3).elim
    | exact (A4 p3 p1).elim

/-- Coordinates of vertex `i` of the regular hexagon `polyVertex o ρ φ 6 i`: if the angle `2πi/6` is `k` with `cos k = a`, `sin k = b`, the vertex is `o + ρ (cos φ · a − sin φ · b, sin φ · a + cos φ · b)`. -/
theorem tp_v (o : P) (ρ φ k a b : ℝ) (i : ℕ)
    (hk : 2 * Real.pi * (i : ℝ) / ((6 : ℕ) : ℝ) = k) (ha : Real.cos k = a)
    (hb : Real.sin k = b) :
    (polyVertex o ρ φ 6 i).ofLp 0 = o.ofLp 0 + ρ * (Real.cos φ * a - Real.sin φ * b) ∧
      (polyVertex o ρ φ 6 i).ofLp 1 = o.ofLp 1 + ρ * (Real.sin φ * a + Real.cos φ * b) := by
  unfold polyVertex
  rw [hk]
  refine ⟨?_, ?_⟩ <;> simp [Real.cos_add, Real.sin_add, ha, hb]

/-- Pairing of `v - w` with the normal of edge `k` of a regular hexagon of phase `φ`: if the normal angle `π(2k+1)/6` is `κ` with `cos κ = a`, `sin κ = b`, the inner product is given by the rotated coordinates in terms of `a` and `b`. -/
theorem tp_n (v w : P) (φ κ a b : ℝ) (k : ℕ)
    (hk : Real.pi * (2 * (k : ℝ) + 1) / ((6 : ℕ) : ℝ) = κ) (ha : Real.cos κ = a)
    (hb : Real.sin κ = b) :
    inner ℝ (v - w) (polyEdgesNormal φ 6 k) =
      (v.ofLp 0 - w.ofLp 0) * (Real.cos φ * a - Real.sin φ * b) +
        (v.ofLp 1 - w.ofLp 1) * (Real.sin φ * a + Real.cos φ * b) := by
  rw [apf_nrm, hk, Real.cos_add, Real.sin_add, ha, hb]


/-- A point of the segment from `A` to `B` has coordinates `(1 - t) A + t B` for some parameter `t ∈ [0, 1]`. -/
theorem tp_seg {A B x : P} (h : x ∈ segment ℝ A B) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    x.ofLp 0 = (1 - t) * A.ofLp 0 + t * B.ofLp 0 ∧ x.ofLp 1 = (1 - t) * A.ofLp 1 + t * B.ofLp 1 := by
  obtain ⟨a, t, ha, ht, hat, rfl⟩ := h
  obtain rfl : a = 1 - t := by linarith
  exact ⟨t, ht, by linarith, by simp, by simp⟩

/-- A regular hexagon with the point `z` strictly inside every edge line, `q` on edge 4, `c` on
edge 0, `e` on edge 2: at least two of the cross products `(q, c)`, `(c, e)`, `(e, q)` seen from
`z` are positive (the three points are in counterclockwise order around `z`). -/
theorem tp_major {o z q c e : P} {ρ φ : ℝ} (hρ : 0 < ρ) (hq : q ∈ supEdge o ρ φ 6 4)
    (hc : c ∈ supEdge o ρ φ 6 0) (he : e ∈ supEdge o ρ φ 6 2)
    (hin : ∀ k : ℕ, inner ℝ (z - o) (polyEdgesNormal φ 6 k) < ρ * Real.cos (Real.pi / 6)) :
    tpMaj (cross (q - z) (c - z)) (cross (c - z) (e - z)) (cross (e - z) (q - z)) := by
  have s3a : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have c3a : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have v0 := tp_v o ρ φ 0 1 0 0 (by simp) Real.cos_zero Real.sin_zero
  have v1 := tp_v o ρ φ (Real.pi / 3) (1 / 2) (Real.sqrt 3 / 2) (0 + 1) (by push_cast; ring) c3a s3a
  have v2 := tp_v o ρ φ (Real.pi - Real.pi / 3) (-1 / 2) (Real.sqrt 3 / 2) 2 (by push_cast; ring)
    (by rw [Real.cos_pi_sub, c3a]; ring) (by rw [Real.sin_pi_sub, s3a])
  have v3 := tp_v o ρ φ Real.pi (-1) 0 (2 + 1) (by push_cast; ring) Real.cos_pi Real.sin_pi
  have v4 := tp_v o ρ φ (Real.pi / 3 + Real.pi) (-1 / 2) (-Real.sqrt 3 / 2) 4 (by push_cast; ring)
    (by rw [Real.cos_add_pi, c3a]; ring) (by rw [Real.sin_add_pi, s3a]; ring)
  have v5 := tp_v o ρ φ ((Real.pi - Real.pi / 3) + Real.pi) (1 / 2) (-Real.sqrt 3 / 2) (4 + 1)
    (by push_cast; ring) (by rw [Real.cos_add_pi, Real.cos_pi_sub, c3a]; ring)
    (by rw [Real.sin_add_pi, Real.sin_pi_sub, s3a]; ring)
  have n0 := tp_n z o φ (Real.pi / 6) (Real.sqrt 3 / 2) (1 / 2) 0 (by push_cast; ring)
    Real.cos_pi_div_six Real.sin_pi_div_six
  have n2 := tp_n z o φ (Real.pi - Real.pi / 6) (-Real.sqrt 3 / 2) (1 / 2) 2 (by push_cast; ring)
    (by rw [Real.cos_pi_sub, Real.cos_pi_div_six]; ring)
    (by rw [Real.sin_pi_sub, Real.sin_pi_div_six])
  have n4 := tp_n z o φ (Real.pi / 2 + Real.pi) 0 (-1) 4 (by push_cast; ring)
    (by rw [Real.cos_add_pi, Real.cos_pi_div_two]; ring)
    (by rw [Real.sin_add_pi, Real.sin_pi_div_two])
  have i0 := hin 0
  have i2 := hin 2
  have i4 := hin 4
  rw [Real.cos_pi_div_six] at i0 i2 i4
  rw [n0] at i0
  rw [n2] at i2
  rw [n4] at i4
  obtain ⟨l, hl0, hl1, hq0, hq1⟩ := tp_seg hq
  obtain ⟨m, hm0, hm1, hc0, hc1⟩ := tp_seg hc
  obtain ⟨n, hn0, hn1, he0, he1⟩ := tp_seg he
  have key := tp_core (C := Real.cos φ) (S := Real.sin φ) (s3 := Real.sqrt 3) (r := ρ)
    (Z0 := z.ofLp 0 - o.ofLp 0) (Z1 := z.ofLp 1 - o.ofLp 1)
    (q0 := q.ofLp 0 - o.ofLp 0) (q1 := q.ofLp 1 - o.ofLp 1)
    (c0 := c.ofLp 0 - o.ofLp 0) (c1 := c.ofLp 1 - o.ofLp 1)
    (e0 := e.ofLp 0 - o.ofLp 0) (e1 := e.ofLp 1 - o.ofLp 1)
    (by rw [Real.cos_sq_add_sin_sq]) hρ hl0 hl1 hm0 hm1 hn0 hn1
    (by rw [hq0, v4.1, v5.1]; ring) (by rw [hq1, v4.2, v5.2]; ring)
    (by rw [hc0, v0.1, v1.1]; ring) (by rw [hc1, v0.2, v1.2]; ring)
    (by rw [he0, v2.1, v3.1]; ring) (by rw [he1, v2.2, v3.2]; ring)
    (by linarith) (by linarith) (by linarith)
  have ex : ∀ u v : P, cross (u - z) (v - z) = ((u.ofLp 0 - o.ofLp 0) - (z.ofLp 0 - o.ofLp 0)) *
      ((v.ofLp 1 - o.ofLp 1) - (z.ofLp 1 - o.ofLp 1)) - ((u.ofLp 1 - o.ofLp 1) -
      (z.ofLp 1 - o.ofLp 1)) * ((v.ofLp 0 - o.ofLp 0) - (z.ofLp 0 - o.ofLp 0)) := by
    intro u v
    simp only [cross, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [ex, ex, ex]
  exact key

/-- The cross product is homogeneous in its first argument: `cross (k • u) v = k * cross u v`. -/
theorem tp_crl (k : ℝ) (u v : P) : cross (k • u) v = k * cross u v := by
  simp only [cross, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The cross product is homogeneous in its second argument: `cross v (k • u) = k * cross v u`. -/
theorem tp_crr (k : ℝ) (u v : P) : cross v (k • u) = k * cross v u := by
  simp only [cross, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The cross product is antisymmetric: `cross v u = -cross u v`. -/
theorem tp_anti (u v : P) : cross v u = -cross u v := by unfold cross; ring

/-- Contradiction of two majority-positive sign patterns: for `ka, kb > 0`, `tpMaj (ka * G1) G2 (ka * G3)` and the reversed pattern `tpMaj (kb * -G3) (-G2) (kb * -G1)` cannot both hold. -/
theorem tp_contra {ka kb G1 G2 G3 : ℝ} (hka : 0 < ka) (hkb : 0 < kb)
    (h : tpMaj (ka * G1) G2 (ka * G3)) (h' : tpMaj (kb * -G3) (-G2) (kb * -G1)) : False := by
  unfold tpMaj at h h'
  simp only [mul_pos_iff_of_pos_left hka, mul_pos_iff_of_pos_left hkb, neg_pos] at h h'
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> linarith

/-- The orientation obstruction: a still point on edge 0 of `T` and edge 2 of `T'`, and another
on edge 2 of `T` and edge 0 of `T'`, would reverse the counterclockwise order around the centre
of the mover's ray and the two still rays. -/
theorem tp_orient {S M T T' : Finset P} (h6 : S.card = 6) (hH : ¬ IsHalfDisk S)
    (hT : T ∈ radialCompletions S M) (hT' : T' ∈ radialCompletions S M) {o o' : P}
    {ρ ρ' φ φ' : ℝ} (hM : IsMarkedSupporting T o ρ φ 0) (hM' : IsMarkedSupporting T' o' ρ' φ' 0)
    (hm : ∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ 6 4)
    (hm' : ∀ x ∈ T' \ (S \ M), x ∈ supEdge o' ρ' φ' 6 4) {a : P} (haM : a ∈ M) (haS : a ∈ S)
    {c e : P} (c0 : c ∈ supEdge o ρ φ 6 0) (e2 : e ∈ supEdge o ρ φ 6 2)
    (c2' : c ∈ supEdge o' ρ' φ' 6 2) (e0' : e ∈ supEdge o' ρ' φ' 6 0) : False := by
  have side : ∀ {T : Finset P} {o : P} {ρ φ : ℝ}, T ∈ radialCompletions S M →
      IsMarkedSupporting T o ρ φ 0 → (∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ 6 4) →
      ∃ k : ℝ, 0 < k ∧ center S + k • (a - center S) ∈ supEdge o ρ φ 6 4 ∧
        ∀ j : ℕ, inner ℝ (center S - o) (polyEdgesNormal φ 6 j) <
          ρ * Real.cos (Real.pi / 6) := by
    intro T o ρ φ hT hM hm
    have hTc : T.card = 6 := (apf_card hT).trans h6
    obtain ⟨g, hinj, hTe, hfix, hk⟩ := apf_mem hT
    obtain ⟨k, hk0, hka⟩ := hk a haS
    have hgT : g a ∈ T \ (S \ M) := by
      refine Finset.mem_sdiff.2 ⟨by rw [hTe]; exact Finset.mem_image_of_mem g haS, fun hs => ?_⟩
      obtain ⟨hsS, hsM⟩ := Finset.mem_sdiff.1 hs
      have e1 : g (g a) = g a := hfix _ hsS hsM
      have e2 : g a = a := hinj hsS haS e1
      exact hsM (by rw [e2]; exact haM)
    refine ⟨k, hk0, ?_, fun j => ?_⟩
    · have := hm _ hgT
      rwa [show g a = center S + k • (a - center S) by rw [← hka]; abel] at this
    · have h := apf_inside (by omega) hH hT hM j
      rw [hTc] at h
      exact_mod_cast h
  obtain ⟨k, hk, hq, hin⟩ := side hT hM hm
  obtain ⟨k', hk', hq', hin'⟩ := side hT' hM' hm'
  have A := tp_major hM.1 hq c0 e2 hin
  have B := tp_major hM'.1 hq' e0' c2' hin'
  simp only [add_sub_cancel_left, tp_crl, tp_crr] at A B
  rw [tp_anti (e - center S) (a - center S), tp_anti (c - center S) (e - center S),
    tp_anti (a - center S) (c - center S)] at B
  exact tp_contra hk hk' A B

/-- Counting step: two still points per edge; if no still point goes from edge 0 to edge 2 while
another goes from edge 2 to edge 0, edge 0 keeps its still points. -/
theorem tp_dir {B : Finset P} {E0 E2 F0 F2 : Set P} (h1 : ∀ x ∈ B, (x ∈ E0 ↔ x ∉ E2))
    (h1' : ∀ x ∈ B, (x ∈ F0 ↔ x ∉ F2)) (hc : (B.filter (fun x => x ∈ E0)).card = 2)
    (hc' : (B.filter (fun x => x ∈ F0)).card = 2)
    (hor : ∀ c ∈ B, ∀ e ∈ B, c ∈ E0 → e ∈ E2 → c ∈ F2 → e ∈ F0 → False) {x : P} (hx : x ∈ B)
    (h0 : x ∈ E0) : x ∈ F0 := by
  by_contra hxF
  have hx2 : x ∈ F2 := by
    by_contra h
    exact hxF ((h1' x hx).2 h)
  have hsub : B.filter (fun x => x ∈ F0) ⊆ B.filter (fun x => x ∈ E0) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    by_contra hyE
    have hy2 : y ∈ E2 := by
      by_contra h
      exact hyE ((h1 y hy.1).2 h)
    exact hor x hx y hy.1 h0 hy2 hx2 hy.2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hc'])
  have hxm : x ∈ B.filter (fun x => x ∈ E0) := Finset.mem_filter.2 ⟨hx, h0⟩
  rw [← heq] at hxm
  exact hxF (Finset.mem_filter.1 hxm).2

/-- n = 6 companion continuum: for two companion completions with normalised hexagons (marking 0,
moved points on edge 4), a still point lies on edge 0 of the one iff it lies on edge 0 of the
other (the pairing of the still points and the orientation are the same for every completion). -/
theorem sixType_pair {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {T T' : Finset P} (hT : T ∈ sixCompanion S M)
    (hT' : T' ∈ sixCompanion S M) {o o' : P} {ρ ρ' φ φ' : ℝ}
    (hM : IsMarkedSupporting T o ρ φ 0) (hM' : IsMarkedSupporting T' o' ρ' φ' 0)
    (hm : ∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ 6 4)
    (hm' : ∀ x ∈ T' \ (S \ M), x ∈ supEdge o' ρ' φ' 6 4) {x : P} (hx : x ∈ S \ M) :
    x ∈ supEdge o ρ φ 6 0 ↔ x ∈ supEdge o' ρ' φ' 6 0 := by
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hMS : M ⊆ S := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).1
    · exact (apf_walker hSne hC hcen hinjα).1
  obtain ⟨a, haM, b, -, hab, hMe⟩ := sixFamily_pair h6 hC h4 hjob hinf
  have hM2 : M.card = 2 := by
    rw [hMe]
    exact Finset.card_pair hab
  have hBc : (S \ M).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hMS
    omega
  have data : ∀ {T : Finset P} {o : P} {ρ φ : ℝ}, T ∈ radialCompletions S M →
      IsMarkedSupporting T o ρ φ 0 → (∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ 6 4) →
      (∀ x ∈ S \ M, (x ∈ supEdge o ρ φ 6 0 ↔ x ∉ supEdge o ρ φ 6 2)) ∧
      ((S \ M).filter (fun x => x ∈ supEdge o ρ φ 6 0)).card = 2 := by
    intro T o ρ φ hrc hM hm
    have hc : T.card = 6 := (apf_card hrc).trans h6
    obtain ⟨g, -, hTe, hfix, -⟩ := apf_mem hrc
    have hB : S \ M ⊆ T := by
      intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_sdiff.1 hx
      rw [hTe]
      exact Finset.mem_image.2 ⟨x, hxS, hfix x hxS hxM⟩
    have hE : ∀ a, (T.filter fun x => x ∈ supEdge o ρ φ 6 (2 * a)).card = 2 := by
      intro a
      have h := (hM.2.2 a).1
      unfold EdgePair at h
      rw [hc, add_zero] at h
      exact h
    obtain ⟨h1, h2, -⟩ := stn_count hc hM.1 hE hB hBc hm
    exact ⟨h1, h2⟩
  obtain ⟨d1, c1⟩ := data hT.1 hM hm
  obtain ⟨d2, c2⟩ := data hT'.1 hM' hm'
  have haS := hMS haM
  constructor
  · intro h0
    exact tp_dir d1 d2 c1 c2 (fun c _ e _ h1 h2 h3 h4 =>
      tp_orient h6 hH hT.1 hT'.1 hM hM' hm hm' haM haS h1 h2 h3 h4) hx h0
  · intro h0
    exact tp_dir d2 d1 c2 c1 (fun c _ e _ h1 h2 h3 h4 =>
      tp_orient h6 hH hT'.1 hT.1 hM' hM hm' hm haM haS h1 h2 h3 h4) hx h0


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
