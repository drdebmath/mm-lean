module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the six-point circle argument for large gaps

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 p. 51 (n = 6). Subtask of #1173 (`pt3_six`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 p. 51 (n = 6, α > 60°) | `p6_large` | PROVED |
| (helper) unit-vector inequalities, no solution for `α > π/3` | `p6l_alg`, `p6l_core` | PROVED |
| (helper) levels of edge points against edge normals | `p6l_segEq`, `p6l_segLe`, `p6l_vle`, `p6l_val` | PROVED |

Proof route (equivalent to the paper's circle argument, written with support levels instead of
circles through `X`): let `n_k` be the outward unit normal of edge `k` and `h = ρ cos (π/6)` its
level. Pairing `(a,b),(c',d),(e,f)`: `a, b` on edge `K` give `R cos x = r₄ cos (x - α)` where `x`
is the angle of `b` against `n_K`, and `e` (on edge `K+4`) below the level of `n_K` gives
`cos x ≥ 0`; hence `cos (x - α) ≥ cos x` (as `r₄ ≤ R`). Likewise `e, f` on edge `K+4` (normal
turned by `4π/3`) give `cos (z + α) ≥ cos z ≥ 0` for `z = x - π/3`. The two say `x ≥ α/2` and
`z ≤ -α/2`, i.e. `α ≤ π/3` (`p6l_alg`), against `α > π/3`. The pairing `(b,c'),(d,e),(f,a)` is
the mirror image (angle `-x`, edges `K`, `K+2`). The points `c', d` (resp. `f, a`) are not used.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Algebraic core: `(C, S)` a unit vector, `α = atan2 (sa, ca)` with `sa > √3 ca`; the
two inequalities `cos (x - α) ≥ cos x ≥ 0` and `cos (z + α) ≥ cos z` (`z = x - π/3`, written
out) have no common solution. -/
theorem p6l_alg {C S ca sa r : ℝ} (hr : 0 < r) (hCS : C ^ 2 + S ^ 2 = 1)
    (hsc : sa ^ 2 + ca ^ 2 = 1) (hsa : 0 < sa) (hd : 0 < sa * (1 / 2) - ca * (r / 2))
    (hAx : 0 ≤ C) (hXC : C ≤ C * ca + S * sa)
    (hZC : C * (1 / 2) + S * (r / 2) ≤
      (C * (1 / 2) + S * (r / 2)) * ca - (S * (1 / 2) - C * (r / 2)) * sa) : False := by
  have hca : ca < 1 := by nlinarith
  have ht : 0 < 1 - ca := by linarith
  have h1 : S * sa ≥ C * (1 - ca) := by linarith
  have h3 : C * (r * sa - (1 - ca)) ≥ S * (sa + r * (1 - ca)) := by linarith
  have hS : 0 ≤ S := by
    by_contra h
    have h' : S < 0 := lt_of_not_ge h
    have := mul_neg_of_neg_of_pos h' hsa
    have := mul_nonneg hAx ht.le
    linarith
  have hpos : 0 < sa + r * (1 - ca) := by positivity
  have hk1 := mul_le_mul_of_nonneg_left h3.le hsa.le
  have hk2 := mul_le_mul_of_nonneg_right h1.le hpos.le
  have hbr : sa * (r * sa - (1 - ca)) - (1 - ca) * (sa + r * (1 - ca)) =
      2 * (1 - ca) * (r * ca - sa) := by linear_combination r * hsc
  have hneg : 2 * (1 - ca) * (r * ca - sa) < 0 := by
    have : r * ca - sa < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos two_pos ht) this
  have hkey : C * (2 * (1 - ca) * (r * ca - sa)) ≥ 0 := by
    rw [← hbr]
    linear_combination hk1 + hk2
  have hC0 : C = 0 := by
    rcases hAx.lt_or_eq with h | h
    · have := mul_neg_of_pos_of_neg h hneg
      linarith
    · exact h.symm
  rw [hC0] at h3 hCS
  have hS0 : S ≤ 0 := by
    by_contra h
    have := mul_pos (lt_of_not_ge h) hpos
    linarith
  have : S = 0 := le_antisymm hS0 hS
  rw [this] at hCS
  norm_num at hCS

/-- `R u = r v` with `0 ≤ u` and `0 < r ≤ R` give `u ≤ v`. -/
theorem p6l_le {R r u v : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hu : 0 ≤ u) (h : R * u = r * v) :
    u ≤ v := by
  have hv : 0 ≤ v := by
    by_contra hv
    have := mul_neg_of_pos_of_neg hr (lt_of_not_ge hv)
    have := mul_nonneg (hr.le.trans hrR) hu
    linarith
  have h2 : r * v ≤ R * v := mul_le_mul_of_nonneg_right hrR hv
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  by_contra huv
  have := mul_lt_mul_of_pos_left (lt_of_not_ge huv) hR
  linarith

/-- Trigonometric core (pairing `(a,b),(c',d),(e,f)`, rotated to the edge normal): with
`x` the angle of `b` against the normal of edge `AB`, `b, a` on edge `AB` and `e` not beyond it,
`e, f` on edge `EF` (normal turned by `4π/3`) and `b` not beyond it, `α > π/3` is impossible. -/
theorem p6l_core {R r3 r4 α x : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hgt : Real.pi / 3 < α) (hr3 : 0 < r3) (hr3' : r3 ≤ R) (hr4 : 0 < r4) (hr4' : r4 ≤ R)
    (hA : R * Real.cos x = r4 * Real.cos (x - α)) (hAx : 0 ≤ Real.cos x)
    (hB : R * Real.cos (x - Real.pi / 3) = r3 * Real.cos (x - Real.pi / 3 + α))
    (hBx : 0 ≤ Real.cos (x - Real.pi / 3)) : False := by
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hd : 0 < Real.sin (α - Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hXC := p6l_le hr4 hr4' hAx hA
  have hZC := p6l_le hr3 hr3' hBx hB
  rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at hd
  rw [Real.cos_sub] at hXC
  rw [Real.cos_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at hZC
  exact p6l_alg (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq x) (Real.sin_sq_add_cos_sq α) hsa hd hAx
    hXC hZC

/-- `R (-u) ≤ R u` with `0 < R` gives `0 ≤ u`. -/
theorem p6l_nn {R u : ℝ} (hR : 0 < R) (h : R * -u ≤ R * u) : 0 ≤ u := by
  by_contra hu
  have := mul_pos hR (neg_pos.mpr (lt_of_not_ge hu))
  have := mul_neg_of_pos_of_neg hR (lt_of_not_ge hu)
  linarith

/-- A point of a closed segment, with both endpoints on one level of a linear functional. -/
theorem p6l_segEq {o a b x u : P} {L : ℝ} (hx : x ∈ segment ℝ a b)
    (ha : inner ℝ (a - o) u = L) (hb : inner ℝ (b - o) u = L) : inner ℝ (x - o) u = L := by
  obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o u hx
  rw [he, ha, hb]
  linear_combination L * hst

/-- A point of a closed segment, with both endpoints below one level of a linear functional. -/
theorem p6l_segLe {o a b x u : P} {L : ℝ} (hx : x ∈ segment ℝ a b)
    (ha : inner ℝ (a - o) u ≤ L) (hb : inner ℝ (b - o) u ≤ L) : inner ℝ (x - o) u ≤ L := by
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o u hx
  rw [he]
  have hL : s * L + t * L = L := by linear_combination L * hst
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

/-- A vertex lies below the level of a non-adjacent edge (the cases used for the hexagon). -/
theorem p6l_vle (o : P) {ρ : ℝ} (φ : ℝ) (hρ : 0 ≤ ρ) (i k : ℕ) {m : ℝ}
    (hm : ((2 * (i : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℝ) = m)
    (hm' : m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = -3 ∨ m = -5 ∨ m = -7 ∨ m = -9) :
    inner ℝ (polyVertex o ρ φ 6 i - o) (polyEdgesNormal φ 6 k) ≤
      ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) := by
  rw [polyEdges_value, hm]
  apply mul_le_mul_of_nonneg_left _ hρ
  have h6 : Real.cos (Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num]; exact Real.cos_pi_div_six
  have hr : 0 < Real.sqrt 3 / 2 := by positivity
  rw [h6, show ((6 : ℕ) : ℝ) = 6 by norm_num]
  have c3 : Real.cos (Real.pi * 3 / 6) = 0 := by
    rw [show Real.pi * 3 / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have c5 : Real.cos (Real.pi * 5 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 5 / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have c7 : Real.cos (Real.pi * 7 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 7 / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_six]
  have c9 : Real.cos (Real.pi * 9 / 6) = 0 := by
    rw [show Real.pi * 9 / 6 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hn : ∀ m : ℝ, Real.cos (Real.pi * -m / 6) = Real.cos (Real.pi * m / 6) := fun m => by
    rw [show Real.pi * -m / 6 = -(Real.pi * m / 6) by ring, Real.cos_neg]
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c3]; linarith
  · rw [c5]; linarith
  · rw [c7]; linarith
  · rw [c9]; linarith
  · rw [hn, c3]; linarith
  · rw [hn, c5]; linarith
  · rw [hn, c7]; linarith
  · rw [hn, c9]; linarith

/-- The level of a point `c + r (cos u, sin u)` against the normal of edge `k`. -/
theorem p6l_val (c o : P) (r u φ y : ℝ) (k : ℕ)
    (h : u - (φ + Real.pi * (2 * (k : ℝ) + 1) / ((6 : ℕ) : ℝ)) = y) :
    inner ℝ (c + !₂[r * Real.cos u, r * Real.sin u] - o) (polyEdgesNormal φ 6 k) =
      inner ℝ (c - o) (polyEdgesNormal φ 6 k) + r * Real.cos y := by
  rw [show c + !₂[r * Real.cos u, r * Real.sin u] - o =
      (c - o) + !₂[r * Real.cos u, r * Real.sin u] by abel, inner_add_left, ← h, Real.cos_sub]
  simp [polyEdgesNormal, PiLp.inner_apply, Fin.sum_univ_two]
  ring


theorem p6_large {T : Finset P} {c o xa xb xc xd xe xf : P} {R θ α r1 r2 r3 r4 ρ φ : ℝ} {p : ℕ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α < Real.pi / 2) (hgt : Real.pi / 3 < α)
    (hr1 : R / 3 ≤ r1) (hr1' : r1 ≤ R) (hr2 : R / 3 ≤ r2) (hr2' : r2 ≤ R)
    (hr3 : R / 3 ≤ r3) (hr3' : r3 ≤ R) (hr4 : R / 3 ≤ r4) (hr4' : r4 ≤ R)
    (hxa : xa = c + !₂[r4 * Real.cos (θ - α), r4 * Real.sin (θ - α)])
    (hxb : xb = c + !₂[R * Real.cos θ, R * Real.sin θ])
    (hxc : xc = c + !₂[r1 * Real.cos (θ + α), r1 * Real.sin (θ + α)])
    (hxd : xd = c + !₂[r2 * Real.cos (θ + Real.pi - α), r2 * Real.sin (θ + Real.pi - α)])
    (hxe : xe = c + !₂[R * Real.cos (θ + Real.pi), R * Real.sin (θ + Real.pi)])
    (hxf : xf = c + !₂[r3 * Real.cos (θ + Real.pi + α), r3 * Real.sin (θ + Real.pi + α)])
    (hT : T = {xa, xb, xc, xd, xe, xf}) (hTc : T.card = 6)
    (hsup : IsMarkedSupporting T o ρ φ p)
    (hpair : ∃ j : ℕ,
        (xa ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xb ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xc ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xd ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xe ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)) ∧
          xf ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1))) ∨
        (xb ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xc ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xd ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xe ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xf ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)) ∧
          xa ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)))) :
    False := by
  obtain ⟨hρ, -, -⟩ := hsup
  obtain ⟨j, hj⟩ := hpair
  set K := 2 * j + p with hK
  set h := ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) with hh
  have hr3 : 0 < r3 := by linarith
  have hr4 : 0 < r4 := by linarith
  have hr1 : 0 < r1 := by linarith
  have hr2 : 0 < r2 := by linarith
  -- the angle of `b` against the normal of edge `K`
  obtain ⟨x, hx⟩ : ∃ x, x = θ - (φ + Real.pi * (2 * ((K : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have eK : ∀ y : P, y ∈ segment ℝ (polyVertex o ρ φ 6 K) (polyVertex o ρ φ 6 (K + 1)) →
      inner ℝ (y - o) (polyEdgesNormal φ 6 K) = h := fun y hy =>
    p6l_segEq hy (polyEdges_left o ρ φ 6 K) (polyEdges_right o ρ φ 6 K)
  have eK2 : ∀ y : P, y ∈ segment ℝ (polyVertex o ρ φ 6 (K + 2)) (polyVertex o ρ φ 6 (K + 2 + 1)) →
      inner ℝ (y - o) (polyEdgesNormal φ 6 (K + 2)) = h := fun y hy =>
    p6l_segEq hy (polyEdges_left o ρ φ 6 (K + 2)) (polyEdges_right o ρ φ 6 (K + 2))
  have eK4 : ∀ y : P, y ∈ segment ℝ (polyVertex o ρ φ 6 (K + 4)) (polyVertex o ρ φ 6 (K + 4 + 1)) →
      inner ℝ (y - o) (polyEdgesNormal φ 6 (K + 4)) = h := fun y hy =>
    p6l_segEq hy (polyEdges_left o ρ φ 6 (K + 4)) (polyEdges_right o ρ φ 6 (K + 4))
  rcases hj with ⟨ha, hb, -, -, he, hf⟩ | ⟨hb, hc, hd, he, -, -⟩
  · -- pairing `(a,b),(c',d),(e,f)`
    have le0 : inner ℝ (xe - o) (polyEdgesNormal φ 6 K) ≤ h :=
      p6l_segLe he (p6l_vle o φ hρ.le _ _ (m := 7) (by push_cast; ring) (by norm_num))
        (p6l_vle o φ hρ.le _ _ (m := 9) (by push_cast; ring) (by norm_num))
    have le4 : inner ℝ (xb - o) (polyEdgesNormal φ 6 (K + 4)) ≤ h :=
      p6l_segLe hb (p6l_vle o φ hρ.le _ _ (m := -9) (by push_cast; ring) (by norm_num))
        (p6l_vle o φ hρ.le _ _ (m := -7) (by push_cast; ring) (by norm_num))
    have Ha := eK _ ha
    have Hb := eK _ hb
    have He := eK4 _ he
    have Hf := eK4 _ hf
    subst hxa hxb hxe hxf
    rw [p6l_val c o r4 _ φ (x - α) K (by rw [hx]; ring)] at Ha
    rw [p6l_val c o R _ φ x K (by rw [hx])] at Hb
    rw [p6l_val c o R _ φ (x + Real.pi) K (by rw [hx]; ring), Real.cos_add_pi] at le0
    rw [p6l_val c o R _ φ (x - Real.pi / 3) (K + 4) (by rw [hx]; push_cast; ring)] at He
    rw [p6l_val c o r3 _ φ (x - Real.pi / 3 + α) (K + 4) (by rw [hx]; push_cast; ring)] at Hf
    rw [p6l_val c o R _ φ (x - Real.pi / 3 - Real.pi) (K + 4) (by rw [hx]; push_cast; ring),
      Real.cos_sub_pi] at le4
    exact p6l_core (x := x) hα0 hα1 hgt hr3 hr3' hr4 hr4' (by linarith)
      (p6l_nn hR (by linarith)) (by linarith) (p6l_nn hR (by linarith))
  · -- pairing `(b,c'),(d,e),(f,a)`: the mirror image, angle `-x`
    have le0 : inner ℝ (xe - o) (polyEdgesNormal φ 6 K) ≤ h :=
      p6l_segLe he (p6l_vle o φ hρ.le _ _ (m := 3) (by push_cast; ring) (by norm_num))
        (p6l_vle o φ hρ.le _ _ (m := 5) (by push_cast; ring) (by norm_num))
    have le2 : inner ℝ (xb - o) (polyEdgesNormal φ 6 (K + 2)) ≤ h :=
      p6l_segLe hb (p6l_vle o φ hρ.le _ _ (m := -5) (by push_cast; ring) (by norm_num))
        (p6l_vle o φ hρ.le _ _ (m := -3) (by push_cast; ring) (by norm_num))
    have Hb := eK _ hb
    have Hc := eK _ hc
    have Hd := eK2 _ hd
    have He := eK2 _ he
    subst hxb hxc hxd hxe
    rw [p6l_val c o R _ φ x K (by rw [hx])] at Hb
    rw [p6l_val c o r1 _ φ (-(-x - α)) K (by rw [hx]; ring), Real.cos_neg] at Hc
    rw [p6l_val c o R _ φ (x + Real.pi) K (by rw [hx]; ring), Real.cos_add_pi] at le0
    rw [p6l_val c o R _ φ (-(-x - Real.pi / 3)) (K + 2) (by rw [hx]; push_cast; ring),
      Real.cos_neg] at He
    rw [p6l_val c o r2 _ φ (-(-x - Real.pi / 3 + α)) (K + 2) (by rw [hx]; push_cast; ring),
      Real.cos_neg] at Hd
    rw [p6l_val c o R _ φ (-(-x - Real.pi / 3) - Real.pi) (K + 2)
      (by rw [hx]; push_cast; ring), Real.cos_sub_pi, Real.cos_neg] at le2
    have hx0 : Real.cos (-x) = Real.cos x := Real.cos_neg x
    exact p6l_core (x := -x) hα0 hα1 hgt hr2 hr2' hr1 hr1' (by rw [hx0]; linarith)
      (by rw [hx0]; exact p6l_nn hR (by linarith)) (by linarith) (p6l_nn hR (by linarith))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
