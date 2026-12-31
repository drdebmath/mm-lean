module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillRot

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, the rotation by `8π/n` shifts still points by two marked edges

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47. Subtask of #1803.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (labelling: the rotation by `8π/n` moves the still point of marked edge `j` to marked edge `j + 2`) | `dbc_shift` | PROVED |
| the boundary of the supporting polygon, seen from an interior point, is ordered by edges | `dss_chain` | PROVED |
| a rotation by `δ = 2π/q` that permutes a `2π`-periodic increasing sequence of period `2q` shifts it by two | `dss_comb` | PROVED |

Proof. Let `c = center S`, `n = |T|`. By `pfs_inside`, `c` lies strictly inside every edge line of
the polygon (`DssIn`). For a point `x` on edge `K` (normal angle `ψ_K = φ + π(2K+1)/n`) the vector
`x - c` makes an angle less than `π/2` with the normal, so it has a polar angle
`dssLift c x ψ_K ∈ (ψ_K - π/2, ψ_K + π/2)` (an explicit `arctan` lift, `dss_polar`); the same for
the vertex `K` with the angle `β_K = φ + 2πK/n` (`dss_vtx_pos`). The cross products of the vertices
and edge points seen from `c` are nonnegative (`dss_vtx_cross`, `dss_seg`), and the lifts differ by
more than `-π`, so the lifts increase along the boundary (`dss_e1`, `dss_e2`, `dss_e3`): a point of
edge `K` has a smaller lift than a point of edge `K + 2` (`dss_chain`). Let `s_k` be the still point
of marked edge `2k + pm` (`dbc_one_still`, #1804; unique by `hnc`) and `θ k` its lift: `θ` is
strictly increasing and `θ (k + n/2) = θ k + 2π`. The rotation by `δ = 8π/n` maps still points to
still points (`dbc_rot_still`, #1805), and a rotated point has a lift `θ m = θ a + δ` for some `m`
(`dss_rot`, lifts agree modulo `2π`; `m ≥ 0` because `θ` increases). Then `a ↦ m` is increasing and
commutes with the shift by `n/2`, hence a translation by `d`, and `q = n/4` applications give
`d q = 2 q`, so `d = 2` (`dss_comb`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Polar angles near a given direction -/

/-- The polar angle of `(u, v)` chosen in `(β - π/2, β + π/2)` (when `(u, v)` makes an acute angle
with the direction `β`). -/
def dssArg (u v β : ℝ) : ℝ :=
  β + Real.arctan ((-u * Real.sin β + v * Real.cos β) / (u * Real.cos β + v * Real.sin β))

/-- The polar angle of `x - c` near the direction `β`. -/
def dssLift (c x : P) (β : ℝ) : ℝ :=
  dssArg (x.ofLp 0 - c.ofLp 0) (x.ofLp 1 - c.ofLp 1) β

/-- If the dot product `u * Real.cos β + v * Real.sin β` is positive, then the vector `(u, v)` has a polar representation with radius `r > 0` and angle `dssArg u v β`, and that angle lies strictly within `Real.pi / 2` of `β`. -/
theorem dss_polar {u v β : ℝ} (ha : 0 < u * Real.cos β + v * Real.sin β) :
    ∃ r, 0 < r ∧ u = r * Real.cos (dssArg u v β) ∧ v = r * Real.sin (dssArg u v β) ∧
      β - Real.pi / 2 < dssArg u v β ∧ dssArg u v β < β + Real.pi / 2 := by
  set a := u * Real.cos β + v * Real.sin β with hA
  set b := -u * Real.sin β + v * Real.cos β with hB
  have hs : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs' := hs.ne'
  have ha' := ha.ne'
  have hrc : a * Real.sqrt (1 + (b / a) ^ 2) * Real.cos (Real.arctan (b / a)) = a := by
    rw [Real.cos_arctan]; field_simp
  have hrs : a * Real.sqrt (1 + (b / a) ^ 2) * Real.sin (Real.arctan (b / a)) = b := by
    rw [Real.sin_arctan]; field_simp
  have hpy := Real.sin_sq_add_cos_sq β
  have hd : dssArg u v β = β + Real.arctan (b / a) := rfl
  refine ⟨a * Real.sqrt (1 + (b / a) ^ 2), mul_pos ha hs, ?_, ?_, ?_, ?_⟩
  · rw [hd, Real.cos_add]
    have e : a * Real.sqrt (1 + (b / a) ^ 2) * (Real.cos β * Real.cos (Real.arctan (b / a)) -
        Real.sin β * Real.sin (Real.arctan (b / a))) =
        Real.cos β * (a * Real.sqrt (1 + (b / a) ^ 2) * Real.cos (Real.arctan (b / a))) -
          Real.sin β * (a * Real.sqrt (1 + (b / a) ^ 2) * Real.sin (Real.arctan (b / a))) := by
      ring
    rw [e, hrc, hrs, hA, hB]
    linear_combination (-u) * hpy
  · rw [hd, Real.sin_add]
    have e : a * Real.sqrt (1 + (b / a) ^ 2) * (Real.sin β * Real.cos (Real.arctan (b / a)) +
        Real.cos β * Real.sin (Real.arctan (b / a))) =
        Real.sin β * (a * Real.sqrt (1 + (b / a) ^ 2) * Real.cos (Real.arctan (b / a))) +
          Real.cos β * (a * Real.sqrt (1 + (b / a) ^ 2) * Real.sin (Real.arctan (b / a))) := by
      ring
    rw [e, hrc, hrs, hA, hB]
    linear_combination (-v) * hpy
  · rw [hd]; linarith [Real.neg_pi_div_two_lt_arctan (b / a)]
  · rw [hd]; linarith [Real.arctan_lt_pi_div_two (b / a)]

/-- If the displacement `x - c` has positive dot product with the direction `β`, then it has a polar representation with radius `r > 0` and angle `dssLift c x β`, and that angle lies strictly within `Real.pi / 2` of `β`. -/
theorem dss_lift {c x : P} {β : ℝ}
    (ha : 0 < (x.ofLp 0 - c.ofLp 0) * Real.cos β + (x.ofLp 1 - c.ofLp 1) * Real.sin β) :
    ∃ r, 0 < r ∧ x.ofLp 0 - c.ofLp 0 = r * Real.cos (dssLift c x β) ∧
      x.ofLp 1 - c.ofLp 1 = r * Real.sin (dssLift c x β) ∧
      β - Real.pi / 2 < dssLift c x β ∧ dssLift c x β < β + Real.pi / 2 :=
  dss_polar ha

/-- Shifting the reference direction `β` by `2 * Real.pi` shifts `dssLift c x β` by the same amount. -/
theorem dss_lift_period (c x : P) (β : ℝ) :
    dssLift c x (β + 2 * Real.pi) = dssLift c x β + 2 * Real.pi := by
  simp only [dssLift, dssArg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  ring

/-- Nonnegative cross product and angle difference above `-π` give the order of the angles. -/
theorem dss_cross_le {u1 v1 u2 v2 r1 r2 A B : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1u : u1 = r1 * Real.cos A) (h1v : v1 = r1 * Real.sin A)
    (h2u : u2 = r2 * Real.cos B) (h2v : v2 = r2 * Real.sin B)
    (hcr : 0 ≤ u1 * v2 - v1 * u2) (hlb : -Real.pi < B - A) : A ≤ B := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hs : Real.sin (B - A) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hlb
  have e : u1 * v2 - v1 * u2 = r1 * r2 * Real.sin (B - A) := by
    rw [h1u, h1v, h2u, h2v, Real.sin_sub]; ring
  have := mul_neg_of_pos_of_neg (mul_pos hr1 hr2) hs
  linarith

/-- The strict form of `dss_cross_le`: if `r1` and `r2` are positive, `(u1, v1)` and `(u2, v2)` have polar representations with angles `A` and `B`, the cross product `u1 * v2 - v1 * u2` is positive, and `B - A > -Real.pi`, then `A < B`. -/
theorem dss_cross_lt {u1 v1 u2 v2 r1 r2 A B : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1u : u1 = r1 * Real.cos A) (h1v : v1 = r1 * Real.sin A)
    (h2u : u2 = r2 * Real.cos B) (h2v : v2 = r2 * Real.sin B)
    (hcr : 0 < u1 * v2 - v1 * u2) (hlb : -Real.pi < B - A) : A < B := by
  by_contra hle
  have hle := not_lt.1 hle
  have hs : Real.sin (B - A) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hlb.le
  have e : u1 * v2 - v1 * u2 = r1 * r2 * Real.sin (B - A) := by
    rw [h1u, h1v, h2u, h2v, Real.sin_sub]; ring
  nlinarith [mul_pos hr1 hr2]

/-- Two polar forms of a vector and of its image by the rotation by `δ`: the angles agree modulo
`2π`. -/
theorem dss_rot {u v u' v' r r' A B δ : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hu : u = r * Real.cos A) (hv : v = r * Real.sin A)
    (hu' : u' = r' * Real.cos B) (hv' : v' = r' * Real.sin B)
    (h0 : u' = Real.cos δ * u - Real.sin δ * v) (h1 : v' = Real.sin δ * u + Real.cos δ * v) :
    ∃ t : ℤ, B = A + δ + t * (2 * Real.pi) := by
  have e1 : u' = r * Real.cos (A + δ) := by rw [h0, hu, hv, Real.cos_add]; ring
  have e2 : v' = r * Real.sin (A + δ) := by rw [h1, hu, hv, Real.sin_add]; ring
  have q1 : r ^ 2 = u' ^ 2 + v' ^ 2 := by
    rw [e1, e2]; linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq (A + δ)
  have q2 : r' ^ 2 = u' ^ 2 + v' ^ 2 := by
    rw [hu', hv']; linear_combination (-r' ^ 2) * Real.sin_sq_add_cos_sq B
  have hrr : r = r' := by
    have h := q1.trans q2.symm
    have : (r - r') * (r + r') = 0 := by ring_nf; linarith [h]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have key : r * r' * Real.cos (A + δ - B) = r' ^ 2 := by
    rw [Real.cos_sub]
    calc r * r' * (Real.cos (A + δ) * Real.cos B + Real.sin (A + δ) * Real.sin B)
        = (r * Real.cos (A + δ)) * (r' * Real.cos B) + (r * Real.sin (A + δ)) * (r' * Real.sin B) := by
          ring
      _ = u' * u' + v' * v' := by rw [← e1, ← e2, ← hu', ← hv']
      _ = r' ^ 2 := by rw [q2]; ring
  rw [hrr] at key
  have h3 : r' ^ 2 * (Real.cos (A + δ - B) - 1) = 0 := by linarith [key]
  have hcos : Real.cos (A + δ - B) = 1 := by
    rcases mul_eq_zero.1 h3 with h | h
    · nlinarith
    · linarith
  obtain ⟨t, ht⟩ := (Real.cos_eq_one_iff _).1 hcos
  exact ⟨-t, by push_cast; linarith⟩

/-! ## The boundary of the supporting polygon seen from an interior point -/

/-- `c` lies strictly inside every edge line of the regular polygon `(o, ρ, φ)` with `n` vertices. -/
def DssIn (c o : P) (ρ φ : ℝ) (n : ℕ) : Prop :=
  ∀ E : ℕ, (c.ofLp 0 - o.ofLp 0) * Real.cos (φ + Real.pi * (2 * (E : ℝ) + 1) / n) +
    (c.ofLp 1 - o.ofLp 1) * Real.sin (φ + Real.pi * (2 * (E : ℝ) + 1) / n) <
      ρ * Real.cos (Real.pi / n)

/-- The first coordinate of the vertex `polyVertex o ρ φ n i` is the first coordinate of the centre `o` plus `ρ * Real.cos (φ + 2 * Real.pi * (i : ℝ) / n)`. -/
theorem dss_pv0 (o : P) (ρ φ : ℝ) (n i : ℕ) :
    (polyVertex o ρ φ n i).ofLp 0 = o.ofLp 0 + ρ * Real.cos (φ + 2 * Real.pi * (i : ℝ) / n) := by
  simp [polyVertex]

/-- The second coordinate of the vertex `polyVertex o ρ φ n i` is the second coordinate of the centre `o` plus `ρ * Real.sin (φ + 2 * Real.pi * (i : ℝ) / n)`. -/
theorem dss_pv1 (o : P) (ρ φ : ℝ) (n i : ℕ) :
    (polyVertex o ρ φ n i).ofLp 1 = o.ofLp 1 + ρ * Real.sin (φ + 2 * Real.pi * (i : ℝ) / n) := by
  simp [polyVertex]

/-- A point `x` on the segment from `V` to `W` is a convex combination of `V` and `W`: there is a `b` with `0 ≤ b ≤ 1` such that each coordinate of `x` is `(1 - b)` times the corresponding coordinate of `V` plus `b` times that of `W`. -/
theorem dss_seg {V W x : P} (hx : x ∈ segment ℝ V W) : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    x.ofLp 0 = (1 - b) * V.ofLp 0 + b * W.ofLp 0 ∧
      x.ofLp 1 = (1 - b) * V.ofLp 1 + b * W.ofLp 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  obtain rfl : a = 1 - b := by linarith
  exact ⟨b, hb, by linarith, by simp, by simp⟩

/-- If `c` lies strictly on the interior side of the line of edge `K` (the hypothesis `hin`, as in `DssIn c o ρ φ n` at `K`), and `x` lies on `supEdge o ρ φ n K`, then the displacement `x - c` has positive dot product with the edge normal direction `φ + Real.pi * (2 * (K : ℝ) + 1) / n`. -/
theorem dss_edge_pos {c o x : P} {ρ φ : ℝ} {n K : ℕ}
    (hin : (c.ofLp 0 - o.ofLp 0) * Real.cos (φ + Real.pi * (2 * (K : ℝ) + 1) / n) +
      (c.ofLp 1 - o.ofLp 1) * Real.sin (φ + Real.pi * (2 * (K : ℝ) + 1) / n) <
        ρ * Real.cos (Real.pi / n))
    (hx : x ∈ supEdge o ρ φ n K) :
    0 < (x.ofLp 0 - c.ofLp 0) * Real.cos (φ + Real.pi * (2 * (K : ℝ) + 1) / n) +
      (x.ofLp 1 - c.ofLp 1) * Real.sin (φ + Real.pi * (2 * (K : ℝ) + 1) / n) := by
  have e := supUnique_sv_eq o ρ φ n K hx
  rw [pfs_nrm] at e
  linarith

/-- For `n ≥ 3` and `c` strictly inside every edge line (`hin : DssIn c o ρ φ n`), the displacement from `c` to the vertex `polyVertex o ρ φ n K` has positive dot product with the vertex direction `φ + 2 * Real.pi * (K : ℝ) / n`. -/
theorem dss_vtx_pos {c o : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hin : DssIn c o ρ φ n) (K : ℕ) :
    0 < ((polyVertex o ρ φ n K).ofLp 0 - c.ofLp 0) * Real.cos (φ + 2 * Real.pi * (K : ℝ) / n) +
      ((polyVertex o ρ φ n K).ofLp 1 - c.ofLp 1) * Real.sin (φ + 2 * Real.pi * (K : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
  have h1 := hin K
  have h2 := hin (K + n - 1)
  have e1 : φ + Real.pi * (2 * (K : ℝ) + 1) / n =
      (φ + 2 * Real.pi * (K : ℝ) / n) + Real.pi / n := by ring
  have e2 : φ + Real.pi * (2 * ((K + n - 1 : ℕ) : ℝ) + 1) / n =
      ((φ + 2 * Real.pi * (K : ℝ) / n) - Real.pi / n) + 2 * Real.pi := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [e1] at h1
  rw [e2, Real.cos_add_two_pi, Real.sin_add_two_pi] at h2
  simp only [dss_pv0, dss_pv1]
  set β := φ + 2 * Real.pi * (K : ℝ) / n
  set e := Real.pi / n with he
  have he0 : 0 < e := div_pos Real.pi_pos hn0
  have he1 : e < Real.pi / 2 := by
    rw [he, div_lt_div_iff₀ hn0 two_pos]; nlinarith [Real.pi_pos]
  have hce : 0 < Real.cos e := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], he1⟩
  rw [Real.cos_add β e, Real.sin_add β e] at h1
  rw [Real.cos_sub β e, Real.sin_sub β e] at h2
  have key : Real.cos e * ((c.ofLp 0 - o.ofLp 0) * Real.cos β + (c.ofLp 1 - o.ofLp 1) * Real.sin β) <
      Real.cos e * ρ := by linarith
  have key2 := lt_of_mul_lt_mul_left key hce.le
  have hid : (o.ofLp 0 + ρ * Real.cos β - c.ofLp 0) * Real.cos β +
      (o.ofLp 1 + ρ * Real.sin β - c.ofLp 1) * Real.sin β =
      ρ - ((c.ofLp 0 - o.ofLp 0) * Real.cos β + (c.ofLp 1 - o.ofLp 1) * Real.sin β) := by
    linear_combination ρ * Real.sin_sq_add_cos_sq β
  linarith [hid, key2]

/-- For `n ≥ 3`, `ρ > 0`, and `c` strictly inside every edge line (`hin : DssIn c o ρ φ n`), the cross product of the displacements from `c` to the successive vertices `polyVertex o ρ φ n K` and `polyVertex o ρ φ n (K + 1)` is positive, so the vertices occur in counterclockwise order around `c`. -/
theorem dss_vtx_cross {c o : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ)
    (hin : DssIn c o ρ φ n) (K : ℕ) :
    0 < ((polyVertex o ρ φ n K).ofLp 0 - c.ofLp 0) *
        ((polyVertex o ρ φ n (K + 1)).ofLp 1 - c.ofLp 1) -
      ((polyVertex o ρ φ n K).ofLp 1 - c.ofLp 1) *
        ((polyVertex o ρ φ n (K + 1)).ofLp 0 - c.ofLp 0) := by
  have hpos := dss_edge_pos (hin K)
    (left_mem_segment ℝ (polyVertex o ρ φ n K) (polyVertex o ρ φ n (K + 1)))
  simp only [dss_pv0, dss_pv1] at hpos ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he0 : 0 < Real.pi / n := div_pos Real.pi_pos hn0
  have he1 : Real.pi / n < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hse : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi he0 he1
  set ψ := φ + Real.pi * (2 * (K : ℝ) + 1) / n with hψ
  set e := Real.pi / n with he
  have h1 : φ + 2 * Real.pi * (K : ℝ) / n = ψ - e := by rw [hψ, he]; ring
  have h2 : φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n = ψ + e := by rw [hψ, he]; push_cast; ring
  rw [h1] at hpos ⊢
  rw [h2]
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add] at hpos ⊢
  nlinarith [mul_pos (mul_pos hρ hse) hpos]

/-- For `n ≥ 3`, `ρ > 0`, and `c` strictly inside every edge line (`hin : DssIn c o ρ φ n`), the lift of the vertex `polyVertex o ρ φ n K` at its vertex angle is at most the lift of a point `x` on edge `K` at the edge normal angle. -/
theorem dss_e1 {c o x : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ) (hin : DssIn c o ρ φ n)
    {K : ℕ} (hx : x ∈ supEdge o ρ φ n K) :
    dssLift c (polyVertex o ρ φ n K) (φ + 2 * Real.pi * (K : ℝ) / n) ≤
      dssLift c x (φ + Real.pi * (2 * (K : ℝ) + 1) / n) := by
  obtain ⟨r1, hr1, h1u, h1v, l1, u1⟩ := dss_lift (dss_vtx_pos hn hin K)
  obtain ⟨r2, hr2, h2u, h2v, l2, u2⟩ := dss_lift (dss_edge_pos (hin K) hx)
  obtain ⟨b, hb0, hb1, hx0, hx1⟩ := dss_seg hx
  have hcr := dss_vtx_cross hn hρ hin K
  have he : (0 : ℝ) < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  refine dss_cross_le hr1 hr2 h1u h1v h2u h2v ?_ ?_
  · rw [hx0, hx1]; nlinarith [mul_nonneg hb0 hcr.le]
  · have : φ + Real.pi * (2 * (K : ℝ) + 1) / n = φ + 2 * Real.pi * K / n + Real.pi / n := by ring
    linarith [Real.pi_pos]

/-- For `n ≥ 3`, `ρ > 0`, and `c` strictly inside every edge line (`hin : DssIn c o ρ φ n`), the lift of a point `x` on edge `K` at the edge normal angle is at most the lift of the next vertex `polyVertex o ρ φ n (K + 1)` at its vertex angle. -/
theorem dss_e2 {c o x : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ) (hin : DssIn c o ρ φ n)
    {K : ℕ} (hx : x ∈ supEdge o ρ φ n K) :
    dssLift c x (φ + Real.pi * (2 * (K : ℝ) + 1) / n) ≤
      dssLift c (polyVertex o ρ φ n (K + 1)) (φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n) := by
  obtain ⟨r1, hr1, h1u, h1v, l1, u1⟩ := dss_lift (dss_edge_pos (hin K) hx)
  obtain ⟨r2, hr2, h2u, h2v, l2, u2⟩ := dss_lift (dss_vtx_pos hn hin (K + 1))
  obtain ⟨b, hb0, hb1, hx0, hx1⟩ := dss_seg hx
  have hcr := dss_vtx_cross hn hρ hin K
  have he : (0 : ℝ) < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  refine dss_cross_le hr1 hr2 h1u h1v h2u h2v ?_ ?_
  · rw [hx0, hx1]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - b) hcr.le]
  · have : φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n =
        φ + Real.pi * (2 * (K : ℝ) + 1) / n + Real.pi / n := by push_cast; ring
    linarith [Real.pi_pos]

theorem dss_e3 {c o : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ) (hin : DssIn c o ρ φ n)
    (K : ℕ) :
    dssLift c (polyVertex o ρ φ n K) (φ + 2 * Real.pi * (K : ℝ) / n) <
      dssLift c (polyVertex o ρ φ n (K + 1)) (φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n) := by
  obtain ⟨r1, hr1, h1u, h1v, l1, u1⟩ := dss_lift (dss_vtx_pos hn hin K)
  obtain ⟨r2, hr2, h2u, h2v, l2, u2⟩ := dss_lift (dss_vtx_pos hn hin (K + 1))
  have he : (0 : ℝ) < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  refine dss_cross_lt hr1 hr2 h1u h1v h2u h2v (dss_vtx_cross hn hρ hin K) ?_
  have : φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n =
      φ + 2 * Real.pi * K / n + 2 * (Real.pi / n) := by push_cast; ring
  linarith [Real.pi_pos]

/-- Seen from an interior point, a point of edge `K` comes before a point of edge `K + 2`. -/
theorem dss_chain {c o x x' : P} {ρ φ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ)
    (hin : DssIn c o ρ φ n) {K : ℕ} (hx : x ∈ supEdge o ρ φ n K)
    (hx' : x' ∈ supEdge o ρ φ n (K + 2)) :
    dssLift c x (φ + Real.pi * (2 * (K : ℝ) + 1) / n) <
      dssLift c x' (φ + Real.pi * (2 * ((K + 2 : ℕ) : ℝ) + 1) / n) := by
  have a1 := dss_e2 hn hρ hin hx
  have a2 : dssLift c (polyVertex o ρ φ n (K + 1)) (φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n) <
      dssLift c (polyVertex o ρ φ n (K + 2)) (φ + 2 * Real.pi * ((K + 2 : ℕ) : ℝ) / n) :=
    dss_e3 hn hρ hin (K + 1)
  have a3 := dss_e1 hn hρ hin hx'
  linarith

/-! ## Counting: an order-preserving rotation of a periodic increasing sequence -/

theorem dss_comb (Θ : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (δ : ℝ) (hδ : δ * q = 2 * Real.pi)
    (hmono : StrictMono Θ) (hper : ∀ a, Θ (a + 2 * q) = Θ a + 2 * Real.pi)
    (hex : ∀ a, ∃ m, Θ m = Θ a + δ) : ∀ a, Θ (a + 2) = Θ a + δ := by
  choose f hf using hex
  have fmono : StrictMono f := by
    intro a b hab
    apply hmono.lt_iff_lt.1
    rw [hf, hf]
    linarith [hmono hab]
  have fper : ∀ a, f (a + 2 * q) = f a + 2 * q := by
    intro a
    apply hmono.injective
    rw [hf, hper, hper, hf]
    ring
  have fstep : ∀ a c, f a + c ≤ f (a + c) := by
    intro a c
    induction c with
    | zero => simp
    | succ c ih =>
      have := fmono (by omega : a + c < a + c + 1)
      show f a + (c + 1) ≤ f (a + c + 1)
      omega
  have fk : ∀ k, f (2 * q * k) = f 0 + 2 * q * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [show 2 * q * (k + 1) = 2 * q * k + 2 * q by ring, fper, ih]; ring
  have hfa : ∀ a, f a = f 0 + a := by
    intro a
    have h1 := fstep 0 a
    have hN : a ≤ 2 * q * a := by nlinarith
    have h2 := fstep a (2 * q * a - a)
    have h3 : a + (2 * q * a - a) = 2 * q * a := by omega
    rw [h3, fk] at h2
    rw [zero_add] at h1
    generalize 2 * q * a = N at h2 hN
    omega
  set d := f 0 with hd
  have hit : ∀ k a, Θ (a + d * k) = Θ a + k * δ := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [show a + d * (k + 1) = d + (a + d * k) by ring, ← hfa, hf, ih]
      push_cast; ring
  have hd2 : d = 2 := by
    have e1 := hit q 0
    have e2 := hper 0
    have h : Θ (0 + d * q) = Θ (0 + 2 * q) := by rw [e1, e2]; linarith [hδ]
    have h' := hmono.injective h
    have h'' : d * q = 2 * q := by simpa using h'
    exact Nat.eq_of_mul_eq_mul_right hq h''
  intro a
  rw [show a + 2 = f a by rw [hfa, hd2]; omega]
  exact hf a

/-- Lemma 5.2.20, labelling: in a non-companion Pre-regular completion of a Double-biangular set,
the still point `y` obtained from the still point `p` of marked edge `2j + pm` by the
counterclockwise rotation by `8π/n` about `center S` lies on marked edge `2(j + 2) + pm`. -/
theorem dbc_shift {S M T : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x)
    (hT : T ∈ pfsComp S M) (hcT : center T = center S) (hrT : radius T = radius S)
    {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (hnc : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q)
    (j : ℕ) (p y : P) (hpS : p ∈ S) (hpM : p ∉ M) (hpE : p ∈ supEdge o ρ φ T.card (2 * j + pm))
    (hyS : y ∈ S) (hyM : y ∉ M)
    (hy0 : y.ofLp 0 - (center S).ofLp 0 =
      Real.cos (8 * Real.pi / T.card) * (p.ofLp 0 - (center S).ofLp 0) -
        Real.sin (8 * Real.pi / T.card) * (p.ofLp 1 - (center S).ofLp 1))
    (hy1 : y.ofLp 1 - (center S).ofLp 1 =
      Real.sin (8 * Real.pi / T.card) * (p.ofLp 0 - (center S).ofLp 0) +
        Real.cos (8 * Real.pi / T.card) * (p.ofLp 1 - (center S).ofLp 1)) :
    y ∈ supEdge o ρ φ T.card (2 * (j + 2) + pm) := by
  have hTS : T.card = S.card := pfs_card hT
  have hrot := dbc_rot_still h5 hC h2 hMS hMc hF
  rw [← hTS] at hrot
  obtain ⟨⟨q, hq⟩, hrot⟩ := hrot
  have hone := dbc_one_still h5 hC h2 hH hMS hMc hF hT hcT hrT hms hnc
  have hρ : 0 < ρ := hms.1
  have hn3 : 3 ≤ T.card := by omega
  have hq0 : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hTR : (T.card : ℝ) = 4 * q := by exact_mod_cast hq
  have hin : DssIn (center S) o ρ φ T.card := fun E => by
    have := pfs_inside (by omega) hH hT hms E
    rw [pfs_nrm] at this
    exact this
  have hem : ∀ a : ℕ, supEdge o ρ φ T.card (2 * a + pm) =
      supEdge o ρ φ T.card (2 * (a % (2 * q)) + pm) := fun a =>
    dbs_edge_mod o ρ φ (by omega : T.card = 2 * (2 * q)) (by omega) a pm
  choose sp hspS hspM hspE using hone
  have hspE' : ∀ k, sp (k % (2 * q)) ∈ supEdge o ρ φ T.card (2 * k + pm) := fun k => by
    rw [hem k]; exact hspE (k % (2 * q))
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ k, θ k = dssLift (center S) (sp (k % (2 * q)))
      (φ + Real.pi * (2 * ((2 * k + pm : ℕ) : ℝ) + 1) / T.card) := ⟨_, fun _ => rfl⟩
  have hpol : ∀ k, ∃ r, 0 < r ∧
      (sp (k % (2 * q))).ofLp 0 - (center S).ofLp 0 = r * Real.cos (θ k) ∧
      (sp (k % (2 * q))).ofLp 1 - (center S).ofLp 1 = r * Real.sin (θ k) := by
    intro k
    obtain ⟨r, hr, h0, h1, -, -⟩ := dss_lift (dss_edge_pos (hin (2 * k + pm)) (hspE' k))
    exact ⟨r, hr, by rw [hθ]; exact h0, by rw [hθ]; exact h1⟩
  have hmono : StrictMono θ := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hθ, hθ]
    have hx' : sp ((k + 1) % (2 * q)) ∈ supEdge o ρ φ T.card (2 * k + pm + 2) := by
      have := hspE' (k + 1)
      rwa [show 2 * (k + 1) + pm = 2 * k + pm + 2 by ring] at this
    have := dss_chain hn3 hρ hin (hspE' k) hx'
    rwa [show 2 * (k + 1) + pm = 2 * k + pm + 2 by ring]
  have hper : ∀ k, θ (k + 2 * q) = θ k + 2 * Real.pi := by
    intro k
    have hψ : φ + Real.pi * (2 * ((2 * (k + 2 * q) + pm : ℕ) : ℝ) + 1) / T.card =
        φ + Real.pi * (2 * ((2 * k + pm : ℕ) : ℝ) + 1) / T.card + 2 * Real.pi := by
      rw [hTR]; push_cast; field_simp; ring
    rw [hθ, hθ, Nat.add_mod_right, hψ, dss_lift_period]
  have hδ0 : 0 < 8 * Real.pi / T.card := by
    have h4q : (0 : ℝ) < T.card := by rw [hTR]; exact mul_pos (by norm_num) (by exact_mod_cast hq0)
    exact div_pos (mul_pos (by norm_num) Real.pi_pos) h4q
  have hex : ∀ a : ℕ, ∀ x' : P, x' ∈ S → x' ∉ M →
      x'.ofLp 0 - (center S).ofLp 0 =
        Real.cos (8 * Real.pi / T.card) * ((sp (a % (2 * q))).ofLp 0 - (center S).ofLp 0) -
          Real.sin (8 * Real.pi / T.card) * ((sp (a % (2 * q))).ofLp 1 - (center S).ofLp 1) →
      x'.ofLp 1 - (center S).ofLp 1 =
        Real.sin (8 * Real.pi / T.card) * ((sp (a % (2 * q))).ofLp 0 - (center S).ofLp 0) +
          Real.cos (8 * Real.pi / T.card) * ((sp (a % (2 * q))).ofLp 1 - (center S).ofLp 1) →
      ∃ m, x' = sp (m % (2 * q)) ∧ θ m = θ a + 8 * Real.pi / T.card := by
    intro a x' hx'S hx'M hR0 hR1
    obtain ⟨g, -, hTe, hfix, -⟩ := pfs_mem hT
    have hx'T : x' ∈ T := by
      rw [hTe, ← hfix x' hx'S hx'M]; exact Finset.mem_image_of_mem g hx'S
    obtain ⟨b0, hb0⟩ := supUnique_cover (by omega) hms hx'T
    obtain ⟨b, hbdef⟩ : ∃ b, b = b0 % (2 * q) := ⟨_, rfl⟩
    have hbmod : b % (2 * q) = b := by rw [hbdef, Nat.mod_mod]
    have hbl : b < 2 * q := by rw [hbdef]; exact Nat.mod_lt _ (by omega)
    have hxb : x' = sp b := hnc b x' (sp b) hx'S (hspS b) hx'M (hspM b)
      (by rw [hbdef, ← hem b0]; exact hb0) (hspE b)
    obtain ⟨r1, hr1, h1u, h1v⟩ := hpol a
    obtain ⟨r2, hr2, h2u, h2v⟩ := hpol b
    rw [hbmod, ← hxb] at h2u h2v
    obtain ⟨t, ht⟩ := dss_rot hr1 hr2 h1u h1v h2u h2v hR0 hR1
    have ht0 : t ≤ 0 := by
      by_contra ht0
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : (1 : ℤ) ≤ t)
      have hb2 : θ b < θ (2 * q) := hmono hbl
      have hp0 := hper 0
      rw [zero_add] at hp0
      have h0a : θ 0 ≤ θ a := hmono.monotone (Nat.zero_le a)
      have := mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = -t := ⟨(-t).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hsR : (s : ℝ) = -(t : ℝ) := by
      have : ((s : ℤ) : ℝ) = ((-t : ℤ) : ℝ) := by rw [hs]
      push_cast at this; exact this
    have hθs : ∀ s : ℕ, θ (b + 2 * q * s) = θ b + s * (2 * Real.pi) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show b + 2 * q * (s + 1) = b + 2 * q * s + 2 * q by ring, hper, ih]
        push_cast; ring
    refine ⟨b + 2 * q * s, ?_, ?_⟩
    · rw [hxb, Nat.add_mul_mod_self_left, hbmod]
    · rw [hθs, ht, hsR]; ring
  have hall := dss_comb θ q hq0 (8 * Real.pi / T.card)
    (by rw [hTR]; field_simp; ring) hmono hper (fun a => by
      obtain ⟨x', hx'S, hx'M, h0, h1⟩ := hrot _ (hspS (a % (2 * q))) (hspM _)
      obtain ⟨m, -, hm⟩ := hex a x' hx'S hx'M h0 h1
      exact ⟨m, hm⟩)
  have hpj : p = sp (j % (2 * q)) :=
    hnc j p (sp (j % (2 * q))) hpS (hspS _) hpM (hspM _) hpE (hspE' j)
  rw [hpj] at hy0 hy1
  obtain ⟨m, hym, hm⟩ := hex j y hyS hyM hy0 hy1
  have hm2 : m = j + 2 := hmono.injective (by rw [hm, hall j])
  rw [hym, hm2]
  exact hspE' (j + 2)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
