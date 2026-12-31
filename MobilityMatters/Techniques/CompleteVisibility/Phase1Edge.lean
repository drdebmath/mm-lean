module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules

@[expose] public section

/-!
# A directed edge and its centroid coordinates exist

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Edge | Proof obligations for the construction |
| same | `p1_edge_exists` | PROVED: a finite noncollinear set of exposed corners has a strictly supporting directed edge |
| same | `p1_land_exists` | PROVED: for any directed edge and any point `x`, some output satisfies `P1Land` |

The edge is found by fixing a corner `a` with its supporting functional `L_a` and a rotated
functional `M`, and taking `b` with the least slope `M(y-a) / L_a(y-a)`. Equal least slopes would
put one point between `a` and the other, which exposure excludes. For any edge the centroid lies
strictly on the interior side of the supporting functional (an average with one positive term),
so `b - a` and `centroid - a` are independent and give affine coordinates of the plane.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- A linear functional on the plane from its two coordinates. -/
def p1Fn (c d : ℝ) : P →ₗ[ℝ] ℝ where
  toFun v := c * v 0 + d * v 1
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation of `p1Fn c d`: it sends `v` to `c * v 0 + d * v 1` (true by `rfl`). -/
theorem p1Fn_apply (c d : ℝ) (v : P) : p1Fn c d v = c * v 0 + d * v 1 := rfl

/-- Two plane points with equal coordinates `0` and `1` are equal. -/
theorem p1Edge_ext (v w : P) (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A linear functional `L` on the plane is determined by its values on the two basis vectors: `L v = L e₀ * v 0 + L e₁ * v 1`. -/
theorem p1Edge_lin (L : P →ₗ[ℝ] ℝ) (v : P) :
    L v = L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * v 0 +
      L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * v 1 := by
  have h : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply p1Edge_ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- The coordinate formula of `p1Edge_lin` for a difference: `L (y - a) = L e₀ * (y 0 - a 0) + L e₁ * (y 1 - a 1)`. -/
theorem p1Edge_lin_sub (L : P →ₗ[ℝ] ℝ) (y a : P) :
    L (y - a) = L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * (y 0 - a 0) +
      L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * (y 1 - a 1) := by
  rw [p1Edge_lin L (y - a)]
  simp only [PiLp.sub_apply]

/-- If `1 ≤ α * d0 + β * d1` for some `d0, d1`, then `(α, β)` is not the zero vector: `0 < α ^ 2 + β ^ 2`. -/
theorem p1Edge_sumsq (α β d0 d1 : ℝ) (h : 1 ≤ α * d0 + β * d1) : 0 < α ^ 2 + β ^ 2 := by
  by_contra hh
  push Not at hh
  have h1 : α ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
  have h2 : β ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
  have h1' : α = 0 := by simpa using h1
  have h2' : β = 0 := by simpa using h2
  rw [h1', h2'] at h
  norm_num at h

/-- Proportionality from a common rotated slope. Assume `0 < α^2 + β^2` and that `u` and `d` have the same slope `σ`, that is `-β*u0 + α*u1 = σ*(α*u0 + β*u1)` and likewise for `d`. Then `u` is proportional to `d` in the sense `u0 * (α*d0 + β*d1) = (α*u0 + β*u1) * d0` and the same for the second coordinate. -/
theorem p1Edge_prop (α β σ u0 u1 d0 d1 : ℝ) (hα2 : 0 < α ^ 2 + β ^ 2)
    (hu : -β * u0 + α * u1 = σ * (α * u0 + β * u1))
    (hd : -β * d0 + α * d1 = σ * (α * d0 + β * d1)) :
    u0 * (α * d0 + β * d1) = (α * u0 + β * u1) * d0 ∧
      u1 * (α * d0 + β * d1) = (α * u0 + β * u1) * d1 := by
  constructor
  · have h : (α ^ 2 + β ^ 2) * (u0 * (α * d0 + β * d1) - (α * u0 + β * u1) * d0) = 0 := by
      linear_combination (-β * (α * d0 + β * d1)) * hu + (β * (α * u0 + β * u1)) * hd
    have h' := (mul_eq_zero.1 h).resolve_left hα2.ne'
    linarith
  · have h : (α ^ 2 + β ^ 2) * (u1 * (α * d0 + β * d1) - (α * u0 + β * u1) * d1) = 0 := by
      linear_combination (α * (α * d0 + β * d1)) * hu + (-α * (α * u0 + β * u1)) * hd
    have h' := (mul_eq_zero.1 h).resolve_left hα2.ne'
    linarith

/-- Arithmetic contradiction used when a third point `y = a + t • (b - a)`, `t > 0`, lies on the line through `a` and `b`. The four strict-support inequalities `1 ≤ -t*k1`, `1 ≤ (1-t)*k1`, `1 ≤ -k2`, `1 ≤ (t-1)*k2` cannot hold together. -/
theorem p1Edge_contra (t k1 k2 : ℝ) (ht : 0 < t) (h1 : 1 ≤ -t * k1) (h2 : 1 ≤ (1 - t) * k1)
    (h3 : 1 ≤ -k2) (h4 : 1 ≤ (t - 1) * k2) : False := by
  rcases le_or_gt 1 t with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ -k2 - 1)]
  · have hk1 : 0 < k1 := by
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith : (0 : ℝ) ≤ -k1)]
    nlinarith [mul_pos ht hk1]

/-- If `(p, q)` annihilates `d`, is positive on `e`, and `d ≠ 0`, then the determinant `d0 * e1 - d1 * e0` is nonzero, so `d` and `e` are independent. -/
theorem p1Edge_det (p q d0 d1 e0 e1 : ℝ) (h0 : p * d0 + q * d1 = 0) (hl : 0 < p * e0 + q * e1)
    (hd : d0 ≠ 0 ∨ d1 ≠ 0) : d0 * e1 - d1 * e0 ≠ 0 := by
  intro hdet
  have k0 : (p * e0 + q * e1) * d0 = 0 := by linear_combination q * hdet + e0 * h0
  have k1 : (p * e0 + q * e1) * d1 = 0 := by linear_combination (-p) * hdet + e1 * h0
  rcases hd with hd | hd
  · exact hd ((mul_eq_zero.1 k0).resolve_left hl.ne')
  · exact hd ((mul_eq_zero.1 k1).resolve_left hl.ne')

/-- Vector form of `p1Edge_det`: for a linear functional `L` with `L d = 0`, `0 < L e` and `d ≠ 0`, the determinant `d 0 * e 1 - d 1 * e 0` is nonzero. -/
theorem p1Edge_det_ne (L : P →ₗ[ℝ] ℝ) (d e : P) (hd : d ≠ 0) (hL0 : L d = 0) (hLe : 0 < L e) :
    d 0 * e 1 - d 1 * e 0 ≠ 0 := by
  rw [p1Edge_lin L d] at hL0
  rw [p1Edge_lin L e] at hLe
  apply p1Edge_det _ _ _ _ _ _ hL0 hLe
  by_contra h
  push Not at h
  exact hd (p1Edge_ext d 0 (by simpa using h.1) (by simpa using h.2))

/-- Cramer's rule in coordinates: if `d0 * e1 - d1 * e0 ≠ 0`, the point `x` equals `a + u • d + v • e` coordinatewise, with `u` and `v` the explicit quotients of determinants. -/
theorem p1Edge_cramer (a0 a1 x0 x1 d0 d1 e0 e1 : ℝ) (h : d0 * e1 - d1 * e0 ≠ 0) :
    x0 = a0 + ((x0 - a0) * e1 - (x1 - a1) * e0) / (d0 * e1 - d1 * e0) * d0 +
      (d0 * (x1 - a1) - d1 * (x0 - a0)) / (d0 * e1 - d1 * e0) * e0 ∧
    x1 = a1 + ((x0 - a0) * e1 - (x1 - a1) * e0) / (d0 * e1 - d1 * e0) * d1 +
      (d0 * (x1 - a1) - d1 * (x0 - a0)) / (d0 * e1 - d1 * e0) * e1 := by
  constructor
  · have k : ((x0 - a0) * e1 - (x1 - a1) * e0) / (d0 * e1 - d1 * e0) * d0 +
        (d0 * (x1 - a1) - d1 * (x0 - a0)) / (d0 * e1 - d1 * e0) * e0 = x0 - a0 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
      ring
    linarith
  · have k : ((x0 - a0) * e1 - (x1 - a1) * e0) / (d0 * e1 - d1 * e0) * d1 +
        (d0 * (x1 - a1) - d1 * (x0 - a0)) / (d0 * e1 - d1 * e0) * e1 = x1 - a1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
      ring
    linarith

/-- If `d` and `e` have nonzero determinant, every plane point `x` is `a + u • d + v • e` for some reals `u, v` (affine coordinates). -/
theorem p1Edge_solve (a x d e : P) (hdet : d 0 * e 1 - d 1 * e 0 ≠ 0) :
    ∃ u v : ℝ, x = a + u • d + v • e := by
  have h := p1Edge_cramer (a 0) (a 1) (x 0) (x 1) (d 0) (d 1) (e 0) (e 1) hdet
  refine ⟨((x 0 - a 0) * e 1 - (x 1 - a 1) * e 0) / (d 0 * e 1 - d 1 * e 0),
    (d 0 * (x 1 - a 1) - d 1 * (x 0 - a 0)) / (d 0 * e 1 - d 1 * e 0), ?_⟩
  apply p1Edge_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact h.1
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact h.2

/-- Let `a ∈ C` and `L` be a linear functional with `L (y - a) ≥ 0` on all of `C` and `> 0` for some `y ∈ C`. Then the centroid of `C` lies strictly on the positive side: `0 < L (centroid - a)`, since it is an average with one positive term. -/
theorem p1Edge_centroid_pos (C : Finset P) (a : P) (ha : a ∈ C) (L : P →ₗ[ℝ] ℝ)
    (hnn : ∀ y ∈ C, 0 ≤ L (y - a)) (hpos : ∃ y ∈ C, 0 < L (y - a)) :
    0 < L (C.centroid ℝ id - a) := by
  have hne : C.Nonempty := ⟨a, ha⟩
  have hw : ∑ i ∈ C, C.centroidWeights ℝ i = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ C hne
  have hc : C.centroid ℝ id = ∑ i ∈ C, C.centroidWeights ℝ i • i := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    rfl
  have h1 : ∑ i ∈ C, C.centroidWeights ℝ i • (i - a) =
      ∑ i ∈ C, C.centroidWeights ℝ i • i - (∑ i ∈ C, C.centroidWeights ℝ i) • a := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have h2 : C.centroid ℝ id - a = ∑ i ∈ C, C.centroidWeights ℝ i • (i - a) := by
    rw [h1, hw, one_smul, hc]
  rw [h2, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.centroidWeights_apply]
  rw [← Finset.mul_sum]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 hne))) (Finset.sum_pos' hnn hpos)

/-- Existence of a supporting directed edge. If the finite set `C` is not collinear and every point of `C` is `P1Exposed`, then there are `a, b` with `P1Edge C a b`. Fix a corner `a` with its functional and choose `b` of least rotated slope; a tie with a third point would put one point between `a` and another, which exposure excludes. -/
theorem p1_edge_exists (C : Finset P) (hnc : ¬ Collinear ℝ (C : Set P))
    (he : ∀ z ∈ (C : Set P), P1Exposed (C : Set P) z) :
    ∃ a b, P1Edge C a b := by
  classical
  have hCne : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnc
    rw [h, Finset.coe_empty]
    exact collinear_empty ℝ P
  obtain ⟨a, ha⟩ := hCne
  have hne2 : (C.erase a).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnc
    refine Collinear.subset ?_ (collinear_singleton ℝ a)
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hza
    have hz' : z ∈ C.erase a := Finset.mem_erase.2 ⟨hza, Finset.mem_coe.1 hz⟩
    rw [h] at hz'
    simp at hz'
  obtain ⟨La, hLa⟩ := he a (Finset.mem_coe.2 ha)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = La (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = La (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := ⟨_, rfl⟩
  have hl : ∀ y : P, La (y - a) = α * (y 0 - a 0) + β * (y 1 - a 1) := by
    intro y
    rw [p1Edge_lin_sub, hα, hβ]
  have hlpos : ∀ y ∈ C, y ≠ a → 1 ≤ α * (y 0 - a 0) + β * (y 1 - a 1) := by
    intro y hy hya
    rw [← hl]
    exact hLa y (Finset.mem_coe.2 hy) hya
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (C.erase a)
    (fun y : P => (-β * (y 0 - a 0) + α * (y 1 - a 1)) / (α * (y 0 - a 0) + β * (y 1 - a 1)))
    hne2
  have hbC : b ∈ C := (Finset.mem_erase.1 hb).2
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (-β * (b 0 - a 0) + α * (b 1 - a 1)) /
      (α * (b 0 - a 0) + β * (b 1 - a 1)) := ⟨_, rfl⟩
  have hlb : 1 ≤ α * (b 0 - a 0) + β * (b 1 - a 1) := hlpos b hbC hba
  have hlbne : α * (b 0 - a 0) + β * (b 1 - a 1) ≠ 0 := ne_of_gt (by linarith)
  have hσb : σ * (α * (b 0 - a 0) + β * (b 1 - a 1)) =
      -β * (b 0 - a 0) + α * (b 1 - a 1) := by
    rw [hσ]
    exact div_mul_cancel₀ _ hlbne
  have hmin' : ∀ y ∈ C.erase a, σ * (α * (y 0 - a 0) + β * (y 1 - a 1)) ≤
      -β * (y 0 - a 0) + α * (y 1 - a 1) := by
    intro y hy
    have hy' := Finset.mem_erase.1 hy
    have h1 : (-β * (b 0 - a 0) + α * (b 1 - a 1)) / (α * (b 0 - a 0) + β * (b 1 - a 1)) ≤
        (-β * (y 0 - a 0) + α * (y 1 - a 1)) / (α * (y 0 - a 0) + β * (y 1 - a 1)) :=
      hmin y hy
    rw [← hσ] at h1
    have hp : 0 < α * (y 0 - a 0) + β * (y 1 - a 1) := by linarith [hlpos y hy'.2 hy'.1]
    exact (le_div_iff₀ hp).1 h1
  refine ⟨a, b, ha, hbC, hba.symm, p1Fn (-β - σ * α) (α - σ * β), ?_, ?_⟩
  · simp only [p1Fn_apply, PiLp.sub_apply]
    linear_combination (-1 : ℝ) * hσb
  · intro y hy hya hyb
    have hy' : y ∈ C.erase a := Finset.mem_erase.2 ⟨hya, hy⟩
    have hge := hmin' y hy'
    simp only [p1Fn_apply, PiLp.sub_apply]
    rcases lt_or_eq_of_le hge with hlt | heq
    · linarith
    · exfalso
      have hα2 : 0 < α ^ 2 + β ^ 2 := p1Edge_sumsq α β _ _ hlb
      obtain ⟨e0, e1⟩ := p1Edge_prop α β σ (y 0 - a 0) (y 1 - a 1) (b 0 - a 0) (b 1 - a 1)
        hα2 heq.symm hσb.symm
      have hlypos : 1 ≤ α * (y 0 - a 0) + β * (y 1 - a 1) := hlpos y hy hya
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (α * (y 0 - a 0) + β * (y 1 - a 1)) /
          (α * (b 0 - a 0) + β * (b 1 - a 1)) := ⟨_, rfl⟩
      have htpos : 0 < t := by
        rw [ht]
        exact div_pos (by linarith) (by linarith)
      have hyd : y - a = t • (b - a) := by
        apply p1Edge_ext
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [ht, div_mul_eq_mul_div, eq_div_iff hlbne]
          linarith
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [ht, div_mul_eq_mul_div, eq_div_iff hlbne]
          linarith
      obtain ⟨Ly, hLy⟩ := he y (Finset.mem_coe.2 hy)
      obtain ⟨Lb, hLb⟩ := he b (Finset.mem_coe.2 hbC)
      have h1 := hLy a (Finset.mem_coe.2 ha) hya.symm
      have h2 := hLy b (Finset.mem_coe.2 hbC) hyb.symm
      have h3 := hLb a (Finset.mem_coe.2 ha) hba.symm
      have h4 := hLb y (Finset.mem_coe.2 hy) hyb
      have ea0 : a - y = -(y - a) := by abel
      have ea : a - y = (-t) • (b - a) := by rw [ea0, hyd, neg_smul]
      have eb0 : b - y = (b - a) - (y - a) := by abel
      have eb : b - y = (1 - t) • (b - a) := by rw [eb0, hyd, sub_smul, one_smul]
      have ec : a - b = (-1 : ℝ) • (b - a) := by rw [neg_one_smul]; abel
      have ed0 : y - b = (y - a) - (b - a) := by abel
      have ed : y - b = (t - 1) • (b - a) := by rw [ed0, hyd, sub_smul, one_smul]
      rw [ea, map_smul, smul_eq_mul] at h1
      rw [eb, map_smul, smul_eq_mul] at h2
      rw [ec, map_smul, smul_eq_mul] at h3
      rw [ed, map_smul, smul_eq_mul] at h4
      exact p1Edge_contra t (Ly (b - a)) (Lb (b - a)) htpos h1 h2 (by linarith) h4

/-- For a non-collinear finite set `C`, any directed edge `P1Edge C a b`, any code `E` and any point `x`, some `q` satisfies `P1Land E C x q`. The centroid lies strictly inside the edge's supporting functional, so `b - a` and `centroid - a` give affine coordinates `(u, v)` of `x`, and `q = a + E.encode (u, v) • (b - a)`. -/
theorem p1_land_exists (E : P1Code) (C : Finset P)
    (hnc : ¬ Collinear ℝ (C : Set P)) (a b : P) (he : P1Edge C a b)
    (x : P) : ∃ q, P1Land E C x q := by
  classical
  obtain ⟨haC, hbC, hab, L, hL0, hL⟩ := he
  have hthird : ∃ y ∈ C, y ≠ a ∧ y ≠ b := by
    by_contra h
    push Not at h
    apply hnc
    refine Collinear.subset ?_ (collinear_pair ℝ a b)
    intro z hz
    have hzC := Finset.mem_coe.1 hz
    by_cases hza : z = a
    · simp [hza]
    · have hzb := h z hzC hza
      simp [hzb]
  obtain ⟨y₀, hy₀C, hy₀a, hy₀b⟩ := hthird
  have hnn : ∀ y ∈ C, 0 ≤ L (y - a) := by
    intro y hy
    by_cases hya : y = a
    · simp [hya]
    by_cases hyb : y = b
    · simp [hyb, hL0]
    exact le_of_lt (hL y hy hya hyb)
  have hpos : ∃ y ∈ C, 0 < L (y - a) := ⟨y₀, hy₀C, hL y₀ hy₀C hy₀a hy₀b⟩
  have hc := p1Edge_centroid_pos C a haC L hnn hpos
  have hdet := p1Edge_det_ne L (b - a) (C.centroid ℝ id - a) (sub_ne_zero.2 hab.symm) hL0 hc
  obtain ⟨u, v, huv⟩ := p1Edge_solve a x (b - a) (C.centroid ℝ id - a) hdet
  exact ⟨a + E.encode (u, v) • (b - a), a, b, u, v, ⟨haC, hbC, hab, L, hL0, hL⟩, huv, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
