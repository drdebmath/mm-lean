module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.EqcCosSum

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Pre-regular sets formed from Equiangular starts (Thm 5.2.11)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemma 5.2.10 and Thm 5.2.11 p. 44, §4.2.1
pp. 33-34. Subtask of #1089 (#1068 B). Used by `AsyncPreRegularCoverBi` with the class rule
`footSet`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.10 + Thm 5.2.11 | `equiangular_cover_feet` | PROVED |

Proof. Positions after the prefix lie on the radial tracks of the frozen start (`icv_*` event
facts of `AsyncPreRegularIntercept`). An Equiangular start has consecutive rays `2π/n` apart
(`eqc_gap`, from `period = 1` and the clockwise angles summing to `2π`, `eqc_sum`), so any two
robots are seen from the centre at angle at least `2π/n` (`eqc_pair`). Lemma 5.2.10 is proved
in the form `eqc_regular`, by a route different from the paper's (Lemmas 5.2.6-5.2.9 are not
used): two points of a marked edge of the supporting polygon seen at angle `≥ 2π/n` force the
edge line within the apothem of the centre (`eqc_chord`); the unit normals of the marked edges
sum to zero (`eqc_cos_sum`, `eqc_sin_sum`), so every marked edge is at exactly the apothem, the
polygon is centred at the centre of `SED`, and the points are its vertices. A robot on `SEC`
does not move inward, so all positions are on `SEC`, at the footprints. `dir = false` cannot
occur: an Equiangular set has one analogy class, its footprint set too (`eqc_foot_sed`,
`eqc_walker_empty`), so `stdWalker` is empty and nothing moves, while the start is not
Pre-regular. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The squared norm of a plane vector `v` is the sum of the squares of its two coordinates, `v.ofLp 0` and `v.ofLp 1`. -/
theorem eqc_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- Alias of `ucf_inner_coords`, kept for the files that still use this name. -/
alias eqc_inner := ucf_inner_coords

/-- The first coordinate of the displacement from the centre `o` to vertex `i` of the polygon `(o, ρ, φ)` with `N` vertices is `ρ * Real.cos (φ + 2 * Real.pi * i / N)`. -/
theorem eqc_pv0 (o : P) (ρ φ : ℝ) (N i : ℕ) :
    (polyVertex o ρ φ N i - o).ofLp 0 = ρ * Real.cos (φ + 2 * Real.pi * i / N) := by
  simp [polyVertex]

/-- The second coordinate of the displacement from the centre `o` to vertex `i` of the polygon `(o, ρ, φ)` with `N` vertices is `ρ * Real.sin (φ + 2 * Real.pi * i / N)`. -/
theorem eqc_pv1 (o : P) (ρ φ : ℝ) (N i : ℕ) :
    (polyVertex o ρ φ N i - o).ofLp 1 = ρ * Real.sin (φ + 2 * Real.pi * i / N) := by
  simp [polyVertex]

/-- The outward unit normal of edge `e` of the polygon `(o, ρ, φ)` with `N` vertices. -/
def eqcNu (φ : ℝ) (N e : ℕ) : P :=
  !₂[Real.cos (φ + (2 * e + 1) * Real.pi / N), Real.sin (φ + (2 * e + 1) * Real.pi / N)]

/-- The unit normal `eqcNu φ N e` of edge `e` of the polygon with angle `φ` and `N` vertices has norm `1`. -/
theorem eqc_nu_norm (φ : ℝ) (N e : ℕ) : ‖eqcNu φ N e‖ = 1 := by
  have h := eqc_normsq (eqcNu φ N e)
  have h0 : (eqcNu φ N e).ofLp 0 = Real.cos (φ + (2 * e + 1) * Real.pi / N) := by simp [eqcNu]
  have h1 : (eqcNu φ N e).ofLp 1 = Real.sin (φ + (2 * e + 1) * Real.pi / N) := by simp [eqcNu]
  rw [h0, h1, Real.cos_sq_add_sin_sq] at h
  have := norm_nonneg (eqcNu φ N e)
  nlinarith

/-- The squared distance between vertices `a` and `b` of the polygon `(o, ρ, φ)` with `N` vertices depends only on their angular separation: it is `2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * b / N - 2 * Real.pi * a / N))`. The centre `o` and the starting angle `φ` cancel. -/
theorem eqc_dist_sq (o : P) (ρ φ : ℝ) (N a b : ℕ) :
    ‖polyVertex o ρ φ N a - polyVertex o ρ φ N b‖ ^ 2 =
      2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * b / N - 2 * Real.pi * a / N)) := by
  have e : polyVertex o ρ φ N a - polyVertex o ρ φ N b =
      (polyVertex o ρ φ N a - o) - (polyVertex o ρ φ N b - o) := by abel
  have q0 : ((polyVertex o ρ φ N a - o) - (polyVertex o ρ φ N b - o)).ofLp 0 =
      (polyVertex o ρ φ N a - o).ofLp 0 - (polyVertex o ρ φ N b - o).ofLp 0 := PiLp.sub_apply _ _ _ _
  have q1 : ((polyVertex o ρ φ N a - o) - (polyVertex o ρ φ N b - o)).ofLp 1 =
      (polyVertex o ρ φ N a - o).ofLp 1 - (polyVertex o ρ φ N b - o).ofLp 1 := PiLp.sub_apply _ _ _ _
  rw [e, eqc_normsq, q0, q1, eqc_pv0, eqc_pv0, eqc_pv1, eqc_pv1]
  have hc : 2 * Real.pi * b / N - 2 * Real.pi * a / N =
      (φ + 2 * Real.pi * b / N) - (φ + 2 * Real.pi * a / N) := by ring
  rw [hc, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * a / N)
  have h2 := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * b / N)
  linear_combination ρ ^ 2 * h1 + ρ ^ 2 * h2

/-- Every point `x` on the segment from vertex `e` to vertex `e + 1` of the polygon `(o, ρ, φ)` with `N` vertices (`hN` says `0 < N`) has the same inner product with the unit normal `eqcNu φ N e`, namely `ρ * Real.cos (Real.pi / N)`: the edge line is at distance `ρ * Real.cos (Real.pi / N)` from the centre `o` in the direction of `eqcNu φ N e`. -/
theorem eqc_proj (o : P) (ρ φ : ℝ) {N : ℕ} (hN : 0 < N) (e : ℕ) {x : P}
    (hx : x ∈ segment ℝ (polyVertex o ρ φ N e) (polyVertex o ρ φ N (e + 1))) :
    inner ℝ (x - o) (eqcNu φ N e) = ρ * Real.cos (Real.pi / N) := by
  have hv : ∀ i : ℕ, (i = e ∨ i = e + 1) →
      inner ℝ (polyVertex o ρ φ N i - o) (eqcNu φ N e) = ρ * Real.cos (Real.pi / N) := by
    intro i hi
    rw [ucf_inner_coords, eqc_pv0, eqc_pv1]
    simp only [eqcNu, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have key : ρ * Real.cos (φ + 2 * Real.pi * i / N) * Real.cos (φ + (2 * e + 1) * Real.pi / N) +
        ρ * Real.sin (φ + 2 * Real.pi * i / N) * Real.sin (φ + (2 * e + 1) * Real.pi / N) =
        ρ * Real.cos ((φ + 2 * Real.pi * i / N) - (φ + (2 * e + 1) * Real.pi / N)) := by
      rw [Real.cos_sub]; ring
    rw [key]
    rcases hi with rfl | rfl
    · rw [show (φ + 2 * Real.pi * (i : ℕ) / N) - (φ + (2 * i + 1) * Real.pi / N) =
        -(Real.pi / N) by field_simp; ring, Real.cos_neg]
    · rw [show (φ + 2 * Real.pi * ((e + 1 : ℕ) : ℝ) / N) - (φ + (2 * e + 1) * Real.pi / N) =
        Real.pi / N by push_cast; field_simp; ring]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have e1 : a • polyVertex o ρ φ N e + b • polyVertex o ρ φ N (e + 1) - o =
      a • (polyVertex o ρ φ N e - o) + b • (polyVertex o ρ φ N (e + 1) - o) := by
    calc a • polyVertex o ρ φ N e + b • polyVertex o ρ φ N (e + 1) - o
        = a • polyVertex o ρ φ N e + b • polyVertex o ρ φ N (e + 1) - (a + b) • o := by
          rw [hab, one_smul]
      _ = _ := by module
  rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv e (Or.inl rfl),
    hv (e + 1) (Or.inr rfl)]
  linear_combination (ρ * Real.cos (Real.pi / N)) * hab

/-- A point `p` on the segment from `x` to `y` can be written as `x + t • (y - x)` for some real `t` with `0 ≤ t ≤ 1`, where `t` is the fraction of the way from `x` towards `y`. -/
theorem eqc_seg_param {x y p : P} (hp : p ∈ segment ℝ x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = x + t • (y - x) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  refine ⟨b, hb, by linarith, ?_⟩
  rw [show a = 1 - b by linarith]
  module

/-- Two points `p` and `q` on the segment from `x` to `y` are no farther apart than the endpoints: `‖p - q‖ ^ 2 ≤ ‖x - y‖ ^ 2`. Moreover, if `x ≠ y` and `‖x - y‖ ^ 2 ≤ ‖p - q‖ ^ 2`, then `p` and `q` are the endpoints in some order: `(p = x ∧ q = y) ∨ (p = y ∧ q = x)`. -/
theorem eqc_seg_len {x y p q : P} (hp : p ∈ segment ℝ x y) (hq : q ∈ segment ℝ x y) :
    ‖p - q‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧ (x ≠ y → ‖x - y‖ ^ 2 ≤ ‖p - q‖ ^ 2 →
      (p = x ∧ q = y) ∨ (p = y ∧ q = x)) := by
  obtain ⟨s, hs0, hs1, rfl⟩ := eqc_seg_param hp
  obtain ⟨t, ht0, ht1, rfl⟩ := eqc_seg_param hq
  have e : x + s • (y - x) - (x + t • (y - x)) = (s - t) • (y - x) := by module
  have hn : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
  rw [e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn]
  have hst : (s - t) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg ‖y - x‖], fun hxy hle => ?_⟩
  have hpos : 0 < ‖y - x‖ ^ 2 := by
    have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
    positivity
  have h1 : 1 ≤ (s - t) ^ 2 := by
    by_contra h; push Not at h; nlinarith
  have hcases : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    by_cases hst' : s ≤ t
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; constructor <;> module
  · right; constructor <;> module

/-- A scalar form of the chord estimate. Given `0 < k < 1`, with `A ^ 2 = d ^ 2 + s ^ 2`, `B ^ 2 = d ^ 2 + s' ^ 2`, and `d ^ 2 + s * s' ≤ k * (A * B)`, the transverse coordinates `s` and `s'` must be far apart relative to `d` (a lower bound on `(s - s') ^ 2`): `4 * d ^ 2 * (1 - k) ≤ (s - s') ^ 2 * (1 + k)`. -/
theorem eqc_chord_sc {d s s' k A B : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hA : A ^ 2 = d ^ 2 + s ^ 2) (hB : B ^ 2 = d ^ 2 + s' ^ 2) (h : d ^ 2 + s * s' ≤ k * (A * B)) :
    4 * d ^ 2 * (1 - k) ≤ (s - s') ^ 2 * (1 + k) := by
  by_contra H
  push Not at H
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (s - s') ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = d ^ 2 := ⟨_, rfl⟩
  rw [← hY, ← hD] at H
  have hY0 : 0 ≤ Y := hY ▸ sq_nonneg _
  have hDpos : 0 < D := by nlinarith
  have hZ : 4 * D - Y ≤ 4 * (D + s * s') := by
    have : 4 * (s * s') = (s + s') ^ 2 - Y := by rw [hY]; ring
    nlinarith [sq_nonneg (s + s')]
  have h4 : 0 < 4 * D - Y := by nlinarith
  have hZpos : 0 < D + s * s' := by linarith
  have hsq : (D + s * s') ^ 2 ≤ k ^ 2 * (A ^ 2 * B ^ 2) := by
    have h' : D + s * s' ≤ k * (A * B) := by rw [hD]; exact h
    have := pow_le_pow_left₀ hZpos.le h' 2
    calc (D + s * s') ^ 2 ≤ (k * (A * B)) ^ 2 := this
      _ = k ^ 2 * (A ^ 2 * B ^ 2) := by ring
  rw [hA, hB] at hsq
  have hid : (d ^ 2 + s ^ 2) * (d ^ 2 + s' ^ 2) = (D + s * s') ^ 2 + D * Y := by
    rw [hD, hY]; ring
  rw [hid] at hsq
  have hZ2 : ((4 * D - Y) / 4) ^ 2 ≤ (D + s * s') ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  have key : (1 - k ^ 2) * (4 * D - Y) ^ 2 ≤ 16 * k ^ 2 * D * Y := by nlinarith
  have e1 : 8 * k * D < (1 + k) * (4 * D - Y) := by nlinarith
  have e2 : 2 * k * Y < (1 - k) * (4 * D - Y) := by nlinarith
  have p1 : 0 < (1 - k) * (4 * D - Y) := mul_pos (by linarith) h4
  have f1 := mul_lt_mul_of_pos_left e1 p1
  have f2 := mul_lt_mul_of_pos_left e2 (show 0 < 8 * k * D by positivity)
  have g1 : (1 - k) * (4 * D - Y) * ((1 + k) * (4 * D - Y)) = (1 - k ^ 2) * (4 * D - Y) ^ 2 := by
    ring
  have g2 : (1 - k) * (4 * D - Y) * (8 * k * D) = 8 * k * D * ((1 - k) * (4 * D - Y)) := by ring
  have g3 : 8 * k * D * (2 * k * Y) = 16 * k ^ 2 * D * Y := by ring
  linarith

/-- A geometric chord estimate for two points `a` and `b` seen along a unit normal `ν` (`hν : ‖ν‖ = 1`). If both have the same projection `d` onto `ν` (`inner ℝ a ν = d` and `inner ℝ b ν = d`), with `0 < k < 1` and `inner ℝ a b ≤ k * (‖a‖ * ‖b‖)`, then `4 * d ^ 2 * (1 - k) ≤ ‖a - b‖ ^ 2 * (1 + k)`: points at a common depth `d` whose angle is bounded away from `0` must be far apart. -/
theorem eqc_chord {a b ν : P} (hν : ‖ν‖ = 1) {d k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : inner ℝ a ν = d) (hb : inner ℝ b ν = d) (hab : inner ℝ a b ≤ k * (‖a‖ * ‖b‖)) :
    4 * d ^ 2 * (1 - k) ≤ ‖a - b‖ ^ 2 * (1 + k) := by
  have hn := eqc_normsq ν
  rw [hν] at hn
  rw [ucf_inner_coords] at ha hb hab
  set C := ν.ofLp 0
  set S := ν.ofLp 1
  have hA := eqc_normsq a
  have hB := eqc_normsq b
  have hY := eqc_normsq (a - b)
  simp only [PiLp.sub_apply] at hY
  have hA' : ‖a‖ ^ 2 = d ^ 2 + (-(a.ofLp 0) * S + a.ofLp 1 * C) ^ 2 := by
    rw [hA, ← ha]; linear_combination (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * hn
  have hB' : ‖b‖ ^ 2 = d ^ 2 + (-(b.ofLp 0) * S + b.ofLp 1 * C) ^ 2 := by
    rw [hB, ← hb]; linear_combination (b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2) * hn
  have hI : d ^ 2 + (-(a.ofLp 0) * S + a.ofLp 1 * C) * (-(b.ofLp 0) * S + b.ofLp 1 * C) =
      a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
    have : d ^ 2 = (a.ofLp 0 * C + a.ofLp 1 * S) * (b.ofLp 0 * C + b.ofLp 1 * S) := by
      rw [ha, hb]; ring
    rw [this]; linear_combination (-(a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1)) * hn
  have hY' : ‖a - b‖ ^ 2 = ((-(a.ofLp 0) * S + a.ofLp 1 * C) - (-(b.ofLp 0) * S + b.ofLp 1 * C)) ^ 2 := by
    have h0 : (a.ofLp 0 - b.ofLp 0) * C + (a.ofLp 1 - b.ofLp 1) * S = 0 := by
      linear_combination ha - hb
    rw [hY]
    linear_combination ((a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2) * hn +
      ((a.ofLp 0 - b.ofLp 0) * C + (a.ofLp 1 - b.ofLp 1) * S) * h0
  rw [hY']
  exact eqc_chord_sc hk0 hk1 hA' hB' (by rw [hI]; exact hab)

/-- The cosines of the `m` equally spaced angles `β + 2 * Real.pi * j / m`, for `j` ranging over `Finset.range m`, sum to zero, provided `m ≥ 2`. -/
theorem eqc_cos_sum (β : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Real.cos (β + 2 * Real.pi * j / m) = 0 := by
  exact ucf_cos_sum β hm

/-- The sines of the `m` equally spaced angles `β + 2 * Real.pi * j / m`, for `j` ranging over `Finset.range m`, sum to zero, provided `m ≥ 2`. -/
theorem eqc_sin_sum (β : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Real.sin (β + 2 * Real.pi * j / m) = 0 := by
  rw [← eqc_cos_sum (β - Real.pi / 2) hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.cos_sub_pi_div_two]
  ring_nf

theorem eqc_pv_ne (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {N : ℕ} (hN : 0 < N) {a b : ℕ}
    (hab : a < b) (hbN : b < a + N) : polyVertex o ρ φ N a ≠ polyVertex o ρ φ N b := by
  intro h
  have hd := eqc_dist_sq o ρ φ N a b
  rw [h, sub_self, norm_zero] at hd
  have hcos : Real.cos (2 * Real.pi * b / N - 2 * Real.pi * a / N) = 1 := by
    have : 0 < 2 * ρ ^ 2 := by positivity
    nlinarith
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 hcos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hzN : (z : ℝ) * N = (b : ℝ) - a := by
    field_simp at hz
    nlinarith
  have hb1 : (a : ℝ) < b := by exact_mod_cast hab
  have hb2 : (b : ℝ) < a + N := by exact_mod_cast hbN
  rcases (show z ≤ 0 ∨ 1 ≤ z by omega) with hz0 | hz1
  · have : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
    nlinarith
  · have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    nlinarith

theorem eqc_nu0 (φ : ℝ) (N e : ℕ) :
    (eqcNu φ N e).ofLp 0 = Real.cos (φ + (2 * e + 1) * Real.pi / N) := by simp [eqcNu]

theorem eqc_nu1 (φ : ℝ) (N e : ℕ) :
    (eqcNu φ N e).ofLp 1 = Real.sin (φ + (2 * e + 1) * Real.pi / N) := by simp [eqcNu]

/-- Lemma 5.2.10, in the form used here: a Pre-regular set whose points are seen from `c` at
pairwise angles at least `2π/|T|` is a regular polygon centred at `c`. -/
theorem eqc_regular {T : Finset P} (h6 : 6 ≤ T.card) (hpre : IsPreRegular T) {c : P}
    (hpair : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → inner ℝ (p - c) (q - c) ≤
      Real.cos (2 * Real.pi / T.card) * (‖p - c‖ * ‖q - c‖)) :
    ∃ ρ : ℝ, ∀ p ∈ T, dist p c = ρ := by
  obtain ⟨-, o, ρ, φ, p0, hρ, ⟨m, hm⟩, hE⟩ := hpre
  set N := T.card with hNdef
  have hm3 : 3 ≤ m := by omega
  have hN0 : 0 < N := by omega
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast h6
  have hN2 : (N : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hpi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by linarith
  set V : ℕ → P := fun i => polyVertex o ρ φ N i with hV
  set k := Real.cos (2 * Real.pi / N) with hk
  have hk0 : 0 < k := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < 2 * Real.pi / N := by positivity
      linarith
    · rw [div_lt_iff₀ hNpos]; nlinarith
  have hk1 : k < 1 := by
    rw [← Real.cos_zero]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · rw [div_le_iff₀ hNpos]; nlinarith
    · positivity
  set h := ρ * Real.cos (Real.pi / N) with hhdef
  have hcos1 : 0 < Real.cos (Real.pi / N) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / N := by positivity
      linarith
    · rw [div_lt_iff₀ hNpos]; nlinarith
  have hhpos : 0 < h := mul_pos hρ hcos1
  have hcosq : Real.cos (Real.pi / N) ^ 2 = (1 + k) / 2 := by
    rw [Real.cos_sq, hk, show 2 * (Real.pi / N) = 2 * Real.pi / N by ring]; ring
  have hh2 : 4 * h ^ 2 = 2 * ρ ^ 2 * (1 + k) := by rw [hhdef, mul_pow, hcosq]; ring
  have hlen : ∀ e : ℕ, ‖V e - V (e + 1)‖ ^ 2 = 2 * ρ ^ 2 * (1 - k) := by
    intro e
    simp only [hV]
    rw [eqc_dist_sq, hk]
    congr 3
    push_cast; ring
  have hVne : ∀ e : ℕ, V e ≠ V (e + 1) := fun e =>
    eqc_pv_ne o hρ φ hN0 (Nat.lt_succ_self e) (by omega)
  -- the two points of each marked edge
  have hedge : ∀ j : ℕ, ∃ p q : P, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧
      p ∈ segment ℝ (V (2 * j + p0)) (V (2 * j + p0 + 1)) ∧
      q ∈ segment ℝ (V (2 * j + p0)) (V (2 * j + p0 + 1)) := by
    intro j
    have h2 := (hE j).1
    unfold EdgePair at h2
    obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.1 h2
    have hp : p ∈ T.filter fun x => x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * j + p0))
        (polyVertex o ρ φ T.card (2 * j + p0 + 1)) := by rw [hset]; simp
    have hq : q ∈ T.filter fun x => x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * j + p0))
        (polyVertex o ρ φ T.card (2 * j + p0 + 1)) := by rw [hset]; simp
    rw [Finset.mem_filter] at hp hq
    exact ⟨p, q, hpq, hp.1, hq.1, hp.2, hq.2⟩
  choose Pt Qt hPQ using hedge
  set w := c - o with hw
  set nu : ℕ → P := fun j => eqcNu φ N (2 * j + p0) with hnu
  have hd : ∀ j, inner ℝ (Pt j - c) (nu j) = h - inner ℝ w (nu j) ∧
      inner ℝ (Qt j - c) (nu j) = h - inner ℝ w (nu j) := by
    intro j
    obtain ⟨-, -, -, hp, hq⟩ := hPQ j
    have e1 : ∀ x : P, x - c = (x - o) - w := fun x => by rw [hw]; abel
    have hp' : inner ℝ (Pt j - o) (nu j) = h := eqc_proj o ρ φ hN0 _ hp
    have hq' : inner ℝ (Qt j - o) (nu j) = h := eqc_proj o ρ φ hN0 _ hq
    rw [e1 (Pt j), e1 (Qt j), inner_sub_left (Pt j - o), inner_sub_left (Qt j - o), hp', hq']
    exact ⟨rfl, rfl⟩
  have hchord : ∀ j, 4 * (h - inner ℝ w (nu j)) ^ 2 * (1 - k) ≤ ‖Pt j - Qt j‖ ^ 2 * (1 + k) := by
    intro j
    obtain ⟨hne, hpT, hqT, -, -⟩ := hPQ j
    have := eqc_chord (eqc_nu_norm φ N _) hk0 hk1 (hd j).1 (hd j).2 (hpair _ hpT _ hqT hne)
    rwa [sub_sub_sub_cancel_right] at this
  have hseg : ∀ j, ‖Pt j - Qt j‖ ^ 2 ≤ 2 * ρ ^ 2 * (1 - k) := by
    intro j
    obtain ⟨-, -, -, hp, hq⟩ := hPQ j
    rw [← hlen]
    exact (eqc_seg_len hp hq).1
  have hnn : ∀ j, 0 ≤ inner ℝ w (nu j) := by
    intro j
    have h1 := hchord j
    have h2 := hseg j
    have h3 : 4 * (h - inner ℝ w (nu j)) ^ 2 * (1 - k) ≤ 4 * h ^ 2 * (1 - k) := by
      rw [hh2]; nlinarith
    have h4 : (h - inner ℝ w (nu j)) ^ 2 ≤ h ^ 2 := by
      have : 0 < 4 * (1 - k) := by linarith
      nlinarith
    nlinarith
  -- the normals of the marked edges sum to zero
  have hγ : ∀ j : ℕ, φ + (2 * ((2 * j + p0 : ℕ) : ℝ) + 1) * Real.pi / N =
      (φ + (2 * p0 + 1) * Real.pi / N) + 2 * Real.pi * j / m := by
    intro j
    rw [hN2]
    have : (m : ℝ) ≠ 0 := by linarith
    push_cast; field_simp; ring
  have hinner : ∀ j, inner ℝ w (nu j) =
      w.ofLp 0 * Real.cos ((φ + (2 * p0 + 1) * Real.pi / N) + 2 * Real.pi * j / m) +
      w.ofLp 1 * Real.sin ((φ + (2 * p0 + 1) * Real.pi / N) + 2 * Real.pi * j / m) := by
    intro j
    rw [ucf_inner_coords, hnu]
    simp only
    rw [eqc_nu0, eqc_nu1, hγ]
  have hsum : ∑ j ∈ Finset.range m, inner ℝ w (nu j) = 0 := by
    rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, eqc_cos_sum _ (by omega), eqc_sin_sum _ (by omega)]
    ring
  have hzero : ∀ j < m, inner ℝ w (nu j) = 0 := by
    intro j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hsum j (Finset.mem_range.2 hj)
  have hw0 : w = 0 := by
    have e0 := hzero 0 (by omega)
    have e1 := hzero 1 (by omega)
    rw [hinner] at e0 e1
    set g := φ + (2 * p0 + 1) * Real.pi / N
    have hs : 0 < Real.sin (2 * Real.pi / m) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hsub : Real.sin (g + 2 * Real.pi * ((1 : ℕ) : ℝ) / m) * Real.cos (g + 2 * Real.pi * ((0 : ℕ) : ℝ) / m) -
        Real.cos (g + 2 * Real.pi * ((1 : ℕ) : ℝ) / m) * Real.sin (g + 2 * Real.pi * ((0 : ℕ) : ℝ) / m) =
        Real.sin (2 * Real.pi / m) := by
      rw [← Real.sin_sub]; congr 1; push_cast; ring
    have hx : w.ofLp 0 * Real.sin (2 * Real.pi / m) = 0 := by
      rw [← hsub]
      linear_combination Real.sin (g + 2 * Real.pi * ((1 : ℕ) : ℝ) / m) * e0 -
        Real.sin (g + 2 * Real.pi * ((0 : ℕ) : ℝ) / m) * e1
    have hy : w.ofLp 1 * Real.sin (2 * Real.pi / m) = 0 := by
      rw [← hsub]
      linear_combination Real.cos (g + 2 * Real.pi * ((0 : ℕ) : ℝ) / m) * e1 -
        Real.cos (g + 2 * Real.pi * ((1 : ℕ) : ℝ) / m) * e0
    have hx0 := (mul_eq_zero.1 hx).resolve_right hs.ne'
    have hy0 := (mul_eq_zero.1 hy).resolve_right hs.ne'
    have hn := eqc_normsq w
    rw [hx0, hy0] at hn
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    exact norm_eq_zero.1 this
  have hco : c = o := sub_eq_zero.1 (hw ▸ hw0)
  -- every marked edge holds its two vertices
  have hverts : ∀ j < m, V (2 * j + p0) ∈ T ∧ V (2 * j + p0 + 1) ∈ T := by
    intro j hj
    obtain ⟨hne, hpT, hqT, hp, hq⟩ := hPQ j
    have h1 := hchord j
    rw [hzero j hj, sub_zero] at h1
    have h2 : ‖V (2 * j + p0) - V (2 * j + p0 + 1)‖ ^ 2 ≤ ‖Pt j - Qt j‖ ^ 2 := by
      rw [hlen]
      have h3 : 2 * ρ ^ 2 * (1 - k) * (1 + k) ≤ ‖Pt j - Qt j‖ ^ 2 * (1 + k) := by
        nlinarith
      exact le_of_mul_le_mul_right h3 (by linarith)
    rcases (eqc_seg_len hp hq).2 (hVne _) h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ hpT, e2 ▸ hqT⟩
    · exact ⟨e2 ▸ hqT, e1 ▸ hpT⟩
  have hallv : ∀ i < N, V (p0 + i) ∈ T := by
    intro i hi
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
    · have := (hverts j (by omega)).1
      rwa [show 2 * j + p0 = p0 + i by omega] at this
    · have := (hverts j (by omega)).2
      rwa [show 2 * j + p0 + 1 = p0 + i by omega] at this
  have himg : (Finset.range N).image (fun i => V (p0 + i)) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hallv i (Finset.mem_range.1 hi)
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi i' hi' hii
      simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact eqc_pv_ne o hρ φ hN0 (show p0 + i < p0 + i' by omega) (by omega) hii
      · exact eqc_pv_ne o hρ φ hN0 (show p0 + i' < p0 + i by omega) (by omega) hii.symm
  refine ⟨ρ, fun p hp => ?_⟩
  rw [← himg] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  rw [hco, dist_eq_norm]
  have hn := eqc_normsq (V (p0 + i) - o)
  simp only [hV] at hn
  rw [eqc_pv0, eqc_pv1] at hn
  have h1 := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * ((p0 + i : ℕ) : ℝ) / N)
  have h2 : ‖polyVertex o ρ φ N (p0 + i) - o‖ ^ 2 = ρ ^ 2 := by
    rw [hn]; linear_combination ρ ^ 2 * h1
  exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 h2

/-- Alias of `ucf_cplx_norm`, kept for the files that still use this name. -/
alias eqc_cnorm := ucf_cplx_norm

/-- The cosine of `∠ a c b` equals the cosine of the clockwise angle `cw c a b` (`a, b ≠ c`). Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem eqc_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- Reversing a nonzero clockwise angle: `cw c b a = 2π - cw c a b`. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem eqc_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

theorem eqc_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- For `i < S.card`, the clockwise angle from `y` to `cwSeq S y i` is the sum of the first `i`
consecutive clockwise gaps. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem eqc_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

theorem eqc_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2

theorem eqc_theta_eq {S : Finset P} (hE : IsEquiangular S) {y z : P} (hy : y ∈ S) (hz : z ∈ S) :
    theta S z (cwNext S z) = theta S y (cwNext S y) := by
  have hal : alphaSeq S z = alphaSeq S y := by
    obtain ⟨L, hL⟩ := Finset.card_eq_one.1 hE
    have h1 : alphaSeq S z ∈ ({L} : Finset (List ℝ)) := hL ▸ Finset.mem_image_of_mem _ hz
    have h2 : alphaSeq S y ∈ ({L} : Finset (List ℝ)) := hL ▸ Finset.mem_image_of_mem _ hy
    rw [Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨y, hy⟩
  have e := congrArg (fun l : List ℝ => l[0]?) hal
  simp only [alphaSeq, List.getElem?_ofFn] at e
  simpa [hpos, cwSeq] using e

theorem eqc_gap {S : Finset P} (hC : ¬ IsCoRadial S) (hc : center S ∉ S) (hE : IsEquiangular S)
    (h3 : 3 ≤ S.card) {y : P} (hy : y ∈ S) :
    cw (center S) y (cwNext S y) = 2 * Real.pi / S.card := by
  set N := S.card with hN
  set c := center S with hcdef
  set x : ℕ → P := fun i => cwSeq S y i with hx
  set w : ℕ → ℝ := fun i => cw c (x i) (x (i + 1)) with hw
  set t := theta S y (cwNext S y) with ht
  have hxS : ∀ i, x i ∈ S := fun i => fc_seq_mem hy i
  have hxn : ∀ i, x (i + 1) = cwNext S (x i) := fun i => fc_seq_succ S y i
  have hxc : ∀ i, x i ≠ c := fun i h => hc (h ▸ hxS i)
  have hwpos : ∀ i, 0 < w i := by
    intro i
    have he : (S.erase (x i)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hxS i)]; omega
    have hne := Finset.ne_of_mem_erase (fc_next_spec he).1
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hne ?_)
    have := fc_inj hC (hxS i) (hxS (i + 1)) h0.symm
    rw [← hxn]; exact this.symm
  have hcos : ∀ i, Real.cos t = Real.cos (w i) := by
    intro i
    have h1 : theta S (x i) (x (i + 1)) = t := by rw [hxn]; exact eqc_theta_eq hE hy (hxS i)
    rw [← h1]
    exact eqc_cos_cw (hxc i) (hxc (i + 1))
  have ht0 : 0 ≤ t := EuclideanGeometry.angle_nonneg _ _ _
  have htpi : t ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hsum : ∑ i ∈ Finset.range N, w i = 2 * Real.pi := eqc_sum hC hy (by omega)
  have hwt : ∀ i, w i ≤ Real.pi → w i = t := fun i hi =>
    Real.injOn_cos ⟨(hwpos i).le, hi⟩ ⟨ht0, htpi⟩ (hcos i).symm
  have hle : ∀ i < N, w i ≤ Real.pi := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj, hwj⟩ := hcon
    have hjm : j ∈ Finset.range N := Finset.mem_range.2 hj
    have hsplit := Finset.add_sum_erase (Finset.range N) w hjm
    have hother : ∀ i ∈ (Finset.range N).erase j, w i = t := by
      intro i hi
      apply hwt
      have h1 : w i ≤ ∑ l ∈ (Finset.range N).erase j, w l :=
        Finset.single_le_sum (f := w) (fun l _ => (hwpos l).le) hi
      linarith
    rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem hjm,
      Finset.card_range, nsmul_eq_mul] at hsplit
    have hwj2 : w j < 2 * Real.pi := (fc_cw_mem _ _ _).2
    have hj2 : t = 2 * Real.pi - w j := by
      apply Real.injOn_cos ⟨ht0, htpi⟩ ⟨by linarith, by linarith⟩
      rw [Real.cos_two_pi_sub, hcos j]
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hsplit
    have ht00 : t = 0 := by nlinarith
    obtain ⟨i, hi⟩ : ∃ i, i ∈ (Finset.range N).erase j :=
      ⟨if j = 0 then 1 else 0, Finset.mem_erase.2 ⟨by split_ifs <;> omega,
        Finset.mem_range.2 (by split_ifs <;> omega)⟩⟩
    have := hother i hi
    have := hwpos i
    linarith
  have hall : ∀ i ∈ Finset.range N, w i = t := fun i hi =>
    hwt i (hle i (Finset.mem_range.1 hi))
  rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h0 : w 0 = t := hall 0 (Finset.mem_range.2 (by omega))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : cw c y (cwNext S y) = w 0 := by simp [hw, hx, cwSeq]
  rw [this, h0, eq_div_iff hN0]
  linarith

theorem eqc_pair {S : Finset P} (hC : ¬ IsCoRadial S) (hc : center S ∉ S) (hE : IsEquiangular S)
    (h3 : 3 ≤ S.card) {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    inner ℝ (a - center S) (b - center S) ≤
      Real.cos (2 * Real.pi / S.card) * (‖a - center S‖ * ‖b - center S‖) := by
  set N := S.card
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have hpi := Real.pi_pos
  have hg0 : 0 < 2 * Real.pi / N := by positivity
  have hg1 : 2 * Real.pi / N ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlow : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * Real.pi / N ≤ cw (center S) u v := by
    intro u hu v hv huv
    have he : (S.erase u).Nonempty := ⟨v, Finset.mem_erase.2 ⟨huv.symm, hv⟩⟩
    rw [← eqc_gap hC hc hE h3 hu]
    exact (fc_next_spec he).2 v (Finset.mem_erase.2 ⟨huv.symm, hv⟩)
  have h1 := hlow a ha b hb hab
  have h2 := hlow b hb a ha hab.symm
  have hne : cw (center S) a b ≠ 0 := by intro h; linarith
  rw [eqc_cw_add hne] at h2
  have hcosle : Real.cos (cw (center S) a b) ≤ Real.cos (2 * Real.pi / N) := by
    by_cases hp : cw (center S) a b ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hg0.le hp h1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hg0.le (by linarith) (by linarith)
  have hac : a ≠ center S := fun h => hc (h ▸ ha)
  have hbc : b ≠ center S := fun h => hc (h ▸ hb)
  have key := InnerProductGeometry.cos_angle_mul_norm_mul_norm (a - center S) (b - center S)
  have hang : Real.cos (InnerProductGeometry.angle (a - center S) (b - center S)) =
      Real.cos (cw (center S) a b) := eqc_cos_cw hac hbc
  rw [hang] at key
  rw [← key]
  exact mul_le_mul_of_nonneg_right hcosle (by positivity)

theorem eqc_halfplane {S : Finset P} (hS : S.Nonempty) (v : P) :
    ∃ x ∈ S, 0 ≤ inner ℝ (x - center S) v := by
  by_contra hcon
  push Not at hcon
  set c := center S
  set R := radius S
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S (fun x => inner ℝ (x - c) v) hS
  set δ := inner ℝ (x0 - c) v with hδ
  have hδneg : δ < 0 := hcon x0 hx0
  have hv : v ≠ 0 := by rintro rfl; rw [hδ, inner_zero_right] at hδneg; exact lt_irrefl _ hδneg
  have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  set ε := -δ / ‖v‖ ^ 2 with hε
  have hεpos : 0 < ε := div_pos (by linarith) hv2
  have hSED := isSED_center hS
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hSED.1 x0 hx0)
  have hbound : ∀ x ∈ S, ‖x - (c - ε • v)‖ ^ 2 ≤ R ^ 2 - δ ^ 2 / ‖v‖ ^ 2 := by
    intro x hx
    have e : x - (c - ε • v) = (x - c) + ε • v := by abel
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : ‖x - c‖ ≤ R := by rw [← dist_eq_norm]; exact hSED.1 x hx
    have h2 : ‖x - c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : inner ℝ (x - c) v ≤ δ := hmax x hx
    have h4 : ε * ‖v‖ ^ 2 = -δ := by rw [hε]; exact div_mul_cancel₀ _ hv2.ne'
    have h5 : 2 * (ε * inner ℝ (x - c) v) ≤ 2 * (ε * δ) := by nlinarith
    have h6 : δ ^ 2 / ‖v‖ ^ 2 = -(ε * δ) := by rw [hε]; field_simp
    nlinarith
  have hnn : 0 ≤ R ^ 2 - δ ^ 2 / ‖v‖ ^ 2 := le_trans (sq_nonneg _) (hbound x0 hx0)
  have hcov : ∀ x ∈ S, dist x (c - ε • v) ≤ Real.sqrt (R ^ 2 - δ ^ 2 / ‖v‖ ^ 2) := by
    intro x hx
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hbound x hx)
  have hle := hSED.2 _ _ hcov
  have hlt : Real.sqrt (R ^ 2 - δ ^ 2 / ‖v‖ ^ 2) < R := by
    have : 0 < δ ^ 2 / ‖v‖ ^ 2 := div_pos (by nlinarith) hv2
    calc Real.sqrt (R ^ 2 - δ ^ 2 / ‖v‖ ^ 2) < Real.sqrt (R ^ 2) :=
          Real.sqrt_lt_sqrt hnn (by linarith)
      _ = R := Real.sqrt_sq hR0
  linarith

theorem eqc_foot_dist {S : Finset P} {x : P} (hx : x ≠ center S) (hR : 0 ≤ radius S) :
    dist (foot S x) (center S) = radius S := by
  unfold foot
  rw [pcd_dist_c, abs_of_nonneg (div_nonneg hR dist_nonneg),
    div_mul_cancel₀ _ (dist_pos.2 hx).ne']

theorem eqc_foot_sed {S : Finset P} (hS : S.Nonempty) (hc : center S ∉ S) :
    center (footSet S) = center S ∧ radius (footSet S) = radius S := by
  set c := center S
  set R := radius S
  have hSED := isSED_center hS
  obtain ⟨x0, hx0⟩ := hS
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hSED.1 x0 hx0)
  have hne : ∀ x ∈ S, x ≠ c := fun x hx h => hc (h ▸ hx)
  have hF : IsSED (footSet S) c R := by
    constructor
    · intro f hf
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
      exact (eqc_foot_dist (hne x hx) hR0).le
    · intro c' ρ' hcov
      obtain ⟨x, hx, hin⟩ := eqc_halfplane ⟨x0, hx0⟩ (c - c')
      have hf := hcov (foot S x) (Finset.mem_image_of_mem _ hx)
      have hd := eqc_foot_dist (hne x hx) hR0
      have hpos : 0 < dist x c := dist_pos.2 (hne x hx)
      have e1 : foot S x - c' = (foot S x - c) + (c - c') := by abel
      have e2 : foot S x - c = (R / dist x c) • (x - c) := by
        unfold foot; rw [add_sub_cancel_left]
      have hsq : R ^ 2 ≤ dist (foot S x) c' ^ 2 := by
        rw [dist_eq_norm, e1, norm_add_sq_real, ← dist_eq_norm, hd, e2, real_inner_smul_left]
        have : 0 ≤ R / dist x c * inner ℝ (x - c) (c - c') :=
          mul_nonneg (div_nonneg hR0 hpos.le) hin
        nlinarith [sq_nonneg ‖c - c'‖]
      have h0 : 0 ≤ dist (foot S x) c' := dist_nonneg
      nlinarith
  have hFn : (footSet S).Nonempty := ⟨_, Finset.mem_image_of_mem _ hx0⟩
  obtain ⟨h1, h2⟩ := isSED_unique (isSED_center hFn) hF
  exact ⟨h1, h2⟩

theorem eqc_num_le (S : Finset P) : numClasses S ≤ period S := by
  unfold numClasses period
  have : S.image (mu S) = (S.image (alphaSeq S)).image (fun l => min l l.reverse) := by
    rw [Finset.image_image]; rfl
  rw [this]
  exact Finset.card_image_le

theorem eqc_walker_empty {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hc : center S ∉ S) (hE : IsEquiangular S) : stdWalker S = ∅ := by
  set c := center S
  set R := radius S
  obtain ⟨hcT, hRT⟩ := eqc_foot_sed hS hc
  have hRpos : 0 < R := pcd_radius_pos hS hc
  have hne : ∀ x ∈ S, x ≠ c := fun x hx h => hc (h ▸ hx)
  have hray : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ foot S x - c = k • (x - c) := by
    intro x hx
    exact ⟨R / dist x c, div_pos hRpos (dist_pos.2 (hne x hx)), by unfold foot; rw [add_sub_cancel_left]⟩
  have hinj : Set.InjOn (foot S) S := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨k, hk, hkx⟩ := hray x hx
    obtain ⟨l, hl, hly⟩ := hray y hy
    have hkl : k • (x - c) = l • (y - c) := by rw [← hkx, ← hly, hxy]
    have e : x - c = (l / k) • (y - c) := by
      calc x - c = k⁻¹ • (k • (x - c)) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        _ = (l / k) • (y - c) := by rw [hkl, smul_smul, div_eq_inv_mul]
    exact hC ⟨x, hx, y, hy, hne', by rw [e]; exact SameRay.sameRay_pos_smul_left _ (div_pos hl hk)⟩
  have hCT : ¬ IsCoRadial (footSet S) := by
    rintro ⟨x', hx', y', hy', hne'', hsr⟩
    rw [hcT] at hsr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hn : ‖foot S x - c‖ = ‖foot S y - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, eqc_foot_dist (hne x hx) hRpos.le,
        eqc_foot_dist (hne y hy) hRpos.le]
    exact hne'' (sub_left_inj.1 (hsr.eq_of_norm_eq hn))
  have halpha : ∀ x ∈ S, alphaSeq (footSet S) (foot S x) = alphaSeq S x := fun x hx =>
    pcd_alpha rfl hinj hcT hCT hray hx
  have hper : period (footSet S) = 1 := by
    have himg : (footSet S).image (alphaSeq (footSet S)) = S.image (alphaSeq S) := by
      ext L
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
        exact ⟨x, hx, (halpha x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨foot S x, Finset.mem_image_of_mem _ hx, halpha x hx⟩
    unfold period
    rw [himg]
    exact hE
  have hnum : numClasses (footSet S) ≤ 1 := hper ▸ eqc_num_le _
  unfold stdWalker walkersOnSEC
  rw [ite_eq_left hnum]
  simp

theorem eqc_job_false {W : WalkerRule} {Fs : FinishRule} {S M : Finset P}
    (h : cautiousJob W Fs S = some (false, M)) : M = W S := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> simp_all

theorem eqc_sec_pt {S : Finset P} (hS : S.Nonempty) : ∃ x ∈ S, dist x (center S) = radius S := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S (fun y => dist y (center S)) hS
  exact ⟨x, hx, le_antisymm ((isSED_center hS).1 x hx) ((isSED_center hS).2 _ _ hmax)⟩

/-- Thm 5.2.11 (with Lemma 5.2.10): a Pre-regular configuration formed by a cautious move from a
frozen Equiangular start lies on the footprints of the start (all its points are on `SEC`). -/
theorem equiangular_cover_feet {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 0)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s))
    (hpre : IsPreRegular (cfgAt r (t + 1))) :
    cfgAt r (t + 1) ⊆ footSet (cfgAt r start) := by
  obtain ⟨hst, hpfx⟩ := hP
  have hmemc : ∀ u i, r.posAt u i ∈ cfgAt r u := fun u i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpfx start le_rfl hst
  obtain ⟨hcen0, hcor0⟩ := pcd_job hjob0
  have hEq : IsEquiangular (cfgAt r start) := by
    by_contra h
    unfold ucfClass at hk
    rw [ite_eq_right h] at hk
    split_ifs at hk
  have hcardu : ∀ u ≤ t + 1, (cfgAt r u).card = n := fun u hu => by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI u hu), Finset.card_univ, Fintype.card_fin]
  have hc0 : center (cfgAt r start) ∉ cfgAt r start := hcen0
  set c := center (cfgAt r start) with hc
  set R := radius (cfgAt r start) with hR
  have ha : ∀ i, r.posAt start i ≠ c := fun i h => hc0 (by rw [← h]; exact hmemc start i)
  have hSED : ∀ i, dist (r.posAt start i) c ≤ R := fun i =>
    (isSED_center ⟨_, hmemc start i⟩).1 _ (hmemc start i)
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hSED ⟨0, by omega⟩)
  -- the tracks
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i)
      else r.posAt start i := ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = icvEndpoint (cfgAt r start) dir (r.posAt start i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt start i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ i D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u i) →
      D ∈ segment ℝ (r.posAt u i) (E i) := by
    intro u h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hpfx u h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u i
    · rw [hDx]; exact left_mem_segment ℝ _ _
    obtain ⟨hxM, -⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u (by omega) hji ▸ hj
    have hEi : icvEndpoint (cfgAt r u) dir (r.posAt u i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, hfa⟩ := hfeet i hi
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rwa [hEi] at hseg
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (E i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (E i) := by
    intro u h1 h2 i h
    by_cases hL : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hG r u i hL.2 hL.1
      have hDseg := F1 u h1 h2 i D hD
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r u i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  have hinvk : ∀ k, start + k ≤ t + 1 → ∀ i,
      r.posAt (start + k) i ∈ segment ℝ (r.posAt start i) (E i) ∧
        icvPend r (start + k) i ∈ segment ℝ (r.posAt (start + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [Nat.add_zero, (icv_frozen_iff r start).1 hF i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk' i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) (by omega) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  have hfin : ∀ i, r.posAt (t + 1) i ∈ segment ℝ (r.posAt start i) (E i) := by
    intro i
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le (show start ≤ t + 1 by omega)
    rw [hk']
    exact (hinvk k (by omega) i).1
  cases dir with
  | false =>
    exfalso
    have hM : movers.image (r.posAt start) = stdWalker (cfgAt r start) := eqc_job_false hjob0
    rw [eqc_walker_empty ⟨_, hmemc start ⟨0, by omega⟩⟩ hcor0 hc0 hEq,
      Finset.image_eq_empty] at hM
    have hsame : ∀ i, r.posAt (t + 1) i = r.posAt start i := by
      intro i
      have := hfin i
      rw [hEn i (by rw [hM]; simp), segment_same, Set.mem_singleton_iff] at this
      exact this
    have hcfg : cfgAt r (t + 1) = cfgAt r start := by
      unfold cfgAt
      exact Finset.image_congr (fun i _ => hsame i)
    rw [hcfg] at hpre
    have hnone : cautiousJob stdWalker stdFinish (cfgAt r start) = none := by
      unfold cautiousJob
      simp [hpre]
    rw [hnone] at hjob0
    exact absurd hjob0 (by simp)
  | true =>
    have hEip : ∀ i ∈ movers, E i = icvRay c (r.posAt start i) R := by
      intro i hi
      rw [hEm i hi]
      rfl
    have hrep : ∀ i, ∃ L : ℝ, r.posAt (t + 1) i = icvRay c (r.posAt start i) L ∧
        dist (r.posAt start i) c ≤ L ∧ L ≤ R := by
      intro i
      by_cases hi : i ∈ movers
      · obtain ⟨L, hL, -, h1, h2⟩ := icv_seg_H (s := 1) (Or.inl rfl)
          (icv_ray_self (ha i)).symm (hEip i hi) dist_nonneg hR0
          (by rw [one_mul, one_mul]; exact hSED i) (hfin i)
        exact ⟨L, hL, by linarith, by linarith⟩
      · have := hfin i
        rw [hEn i hi, segment_same, Set.mem_singleton_iff] at this
        exact ⟨dist (r.posAt start i) c, by rw [this, icv_ray_self (ha i)], le_rfl, hSED i⟩
    choose L hL using hrep
    have hdistL : ∀ i, dist (r.posAt (t + 1) i) c = L i := fun i => by
      rw [(hL i).1]; exact icv_ray_dist_c (ha i) (le_trans dist_nonneg (hL i).2.1)
    have hpos : ∀ l, 0 < L l / dist (r.posAt start l) c := fun l =>
      div_pos (lt_of_lt_of_le (dist_pos.2 (ha l)) (hL l).2.1) (dist_pos.2 (ha l))
    have hv : ∀ l, r.posAt (t + 1) l - c =
        (L l / dist (r.posAt start l) c) • (r.posAt start l - c) := fun l => by
      rw [(hL l).1]; unfold icvRay; rw [add_sub_cancel_left]
    have hpair : ∀ p ∈ cfgAt r (t + 1), ∀ q ∈ cfgAt r (t + 1), p ≠ q →
        inner ℝ (p - c) (q - c) ≤
          Real.cos (2 * Real.pi / (cfgAt r (t + 1)).card) * (‖p - c‖ * ‖q - c‖) := by
      intro p hp q hq hpq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hij : i ≠ j := fun h => hpq (by rw [h])
      have hab : r.posAt start i ≠ r.posAt start j := fun h => hij (hI start (by omega) h)
      have base := eqc_pair hcor0 hc0 hEq (by rw [hcardu start (by omega)]; omega)
        (hmemc start i) (hmemc start j) hab
      rw [hcardu start (by omega)] at base
      rw [hcardu (t + 1) le_rfl, hv i, hv j, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos i),
        abs_of_pos (hpos j)]
      have hm := mul_le_mul_of_nonneg_left base (mul_pos (hpos i) (hpos j)).le
      calc L i / dist (r.posAt start i) c * (L j / dist (r.posAt start j) c *
            inner ℝ (r.posAt start i - c) (r.posAt start j - c))
          = (L i / dist (r.posAt start i) c * (L j / dist (r.posAt start j) c)) *
            inner ℝ (r.posAt start i - c) (r.posAt start j - c) := by ring
        _ ≤ _ := hm
        _ = _ := by ring
    obtain ⟨ρ', hρ'⟩ := eqc_regular (by rw [hcardu (t + 1) le_rfl]; omega) hpre hpair
    obtain ⟨x0, hx0, hx0R⟩ := eqc_sec_pt ⟨_, hmemc start ⟨0, by omega⟩⟩
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.1 hx0
    have hx0R' : dist (r.posAt start i0) c = R := hx0R
    have hL0 : L i0 = R := le_antisymm (hL i0).2.2 (by rw [← hx0R']; exact (hL i0).2.1)
    have hρR : ρ' = R := by rw [← hρ' _ (hmemc (t + 1) i0), hdistL i0, hL0]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hLi : L i = R := by rw [← hdistL i, hρ' _ (hmemc (t + 1) i), hρR]
    refine Finset.mem_image.2 ⟨r.posAt start i, hmemc start i, ?_⟩
    rw [(hL i).1, hLi]
    rfl

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

