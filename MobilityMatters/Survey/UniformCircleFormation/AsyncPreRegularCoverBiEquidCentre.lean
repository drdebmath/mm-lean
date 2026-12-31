module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c): the supporting polygon is centred at `c`

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46, Lemmas 5.2.7, 5.2.15
pp. 42-44. Subtask of #1288 (#1128, #1108).

`T` (`|T| = 2m`, `m ≥ 3`) contains the regular `m`-gon `A_j = polyVertex c R θ0 m j` and, on each
ray at angle `θ0 + α + 2πj/m` (`0 < α < 2π/m`), a point `B_j`. If `T` has a marked supporting
polygon centred at `o`, then `o = c`. The edge facts are hypotheses (they are `bce_edge`).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c), Lemmas 5.2.7/5.2.15 | `bce_centre` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Projection of vertex `j` of the regular `m`-gon `polyVertex c r θ m` on the unit vector at
angle `β`: `⟨A_j - c, (cos β, sin β)⟩ = r cos(θ + 2πj/m - β)`. In `bce_centre` it turns the reading
of a polygon vertex `A_j` (and of a ray point `B_j`) against an edge normal into a cosine. -/
theorem bce1358_vertex_projection (c : P) (r θ : ℝ) (m j : ℕ) (β : ℝ) :
    inner ℝ (polyVertex c r θ m j - c) (!₂[Real.cos β, Real.sin β] : P) =
      r * Real.cos (θ + (j : ℝ) * (2 * Real.pi / m) - β) := by
  have e : θ + (j : ℝ) * (2 * Real.pi / m) = θ + 2 * Real.pi * j / m := by ring
  rw [e, eqc_inner, eqc_pv0, eqc_pv1]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
  ring

/-- Points seen from `c` at angles `a` and `b` (their projections on every unit vector at angle `t`
are `r cos(a - t)` and `d cos(b - t)`) are distinct when `d > 0` and `sin(b - a) ≠ 0`: the direction
`a + π/2` gives `0` for `x` and `d sin(b - a) ≠ 0` for `y`. In `bce_centre` it shows that the ray
point `B_j` differs from `A_j` and from `A_{j+1}`. -/
theorem bce1358_radial_ne {x y c : P} {r d a b : ℝ}
    (hx : ∀ t : ℝ, inner ℝ (x - c) (!₂[Real.cos t, Real.sin t] : P) =
      r * Real.cos (a - t))
    (hy : ∀ t : ℝ, inner ℝ (y - c) (!₂[Real.cos t, Real.sin t] : P) =
      d * Real.cos (b - t))
    (hd : 0 < d) (hs : Real.sin (b - a) ≠ 0) : y ≠ x := by
  intro he
  have h : d * Real.cos (b - (a + Real.pi / 2)) =
      r * Real.cos (a - (a + Real.pi / 2)) := by
    rw [← hy (a + Real.pi / 2), he, hx (a + Real.pi / 2)]
  rw [show b - (a + Real.pi / 2) = (b - a) - Real.pi / 2 by ring,
    show a - (a + Real.pi / 2) = 0 - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_zero, mul_zero] at h
  exact (mul_ne_zero hd.ne' hs) h

/-- Trigonometric identity: for `r ≠ 0` and `sin g ≠ 0`, `d cos(t + a)` equals
`(d sin(g - a) / (r sin g)) · r cos t + (d sin a / (r sin g)) · r cos(t + g)`. With `g = 2π/m` and
`a = α` it writes the reading of `B_j` against any edge normal as a combination, with positive
coefficients, of the readings of `A_j` and `A_{j+1}` (step `hcomb` of `bce_centre`). -/
theorem bce1358_cos_wedge (r d t a g : ℝ) (hr : r ≠ 0) (hg : Real.sin g ≠ 0) :
    d * Real.cos (t + a) =
      (d * Real.sin (g - a) / (r * Real.sin g)) * (r * Real.cos t) +
      (d * Real.sin a / (r * Real.sin g)) * (r * Real.cos (t + g)) := by
  rw [Real.sin_sub, Real.cos_add t a, Real.cos_add t g]
  field_simp [hr, hg] <;> ring

/-- Thm 5.2.19 case (c) with Lemmas 5.2.7 and 5.2.15: if `T` (`|T| = 2m`, `m ≥ 3`) has the marked
supporting polygon `(o, ρ, φ, p)` with the edge facts `hle`, `hon`, `hseg`, contains the regular
`m`-gon `A_j = polyVertex c R θ0 m j` and a point `B_j` on each ray at angle `θ0 + α + 2πj/m`
(`0 < α < 2π/m`), then `o = c`. Proof: measured from `c`, every marked edge line is at a positive
distance `D k` (the readings of the `A_j` sum to `0`); no marked edge holds `A_j, A_{j+1}` (`B_j`
would be a third point on it) or `A_0, A_2`; the `A_j` touch their edges at one common level, so
`c - o` has the same inner product with three different normals and vanishes (`pfs_three`). -/
theorem bce_centre {T : Finset P} {o c : P} {ρ φ R θ0 α : ℝ} {p m : ℕ} (hm : 3 ≤ m)
    (hN : T.card = 2 * m) (hT : IsMarkedSupporting T o ρ φ p)
    (hle : ∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card))
    (hon : ∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card))
    (hseg : ∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card) →
      x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * k + p))
        (polyVertex o ρ φ T.card (2 * k + p + 1)))
    (hR : 0 < R) (hα0 : 0 < α) (hα : α < 2 * Real.pi / m)
    (hA : ∀ j < m, polyVertex c R θ0 m j ∈ T)
    (hB : ∀ j < m, ∃ d : ℝ, 0 < d ∧ polyVertex c d (θ0 + α) m j ∈ T) :
    o = c := by
  let γ : ℝ := 2 * Real.pi / m
  let θ : ℕ → ℝ := fun j => θ0 + (j : ℝ) * γ
  let ψ : ℕ → ℝ := fun k => φ + Real.pi * (2 * ((2 * k + p : ℕ) : ℝ) + 1) / T.card
  let A : ℕ → P := fun j => polyVertex c R θ0 m j
  let N : ℕ → P := fun k => polyEdgesNormal φ T.card (2 * k + p)
  let H : ℝ := ρ * Real.cos (Real.pi / T.card)
  let I : P → ℕ → ℝ := fun x k => inner ℝ (x - c) (N k)
  let D : ℕ → ℝ := fun k => H - inner ℝ (c - o) (N k)
  have hm0 : 0 < m := by omega
  have hmR0 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmR3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hγ0 : 0 < γ := div_pos (mul_pos two_pos hpi) hmR0
  have hγπ : γ < Real.pi := by
    dsimp only [γ]
    rw [div_lt_iff₀ hmR0]
    have hm2 : (2 : ℝ) < m := by linarith only [hmR3]
    exact (mul_lt_mul_of_pos_right hm2 hpi).trans_eq (mul_comm _ _)
  have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα0 (hα.trans hγπ)
  have hsGap : 0 < Real.sin (γ - α) := by
    apply Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hα)
    linarith only [hγπ, hα0]
  have hnext (j : ℕ) : θ (j + 1) = θ j + γ := by
    dsimp only [θ]
    push_cast <;> ring
  have hperiod (j l : ℕ) : A (j + m * l) = A j := by
    have e : θ0 + 2 * Real.pi * ((j + m * l : ℕ) : ℝ) / m =
        (θ0 + 2 * Real.pi * j / m) + (l : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp [hmR0.ne'] <;> ring
    change polyVertex c R θ0 m (j + m * l) = polyVertex c R θ0 m j
    unfold polyVertex
    rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hAT (j : ℕ) : A j ∈ T := by
    have e : A j = A (j % m) :=
      (congrArg A (Nat.mod_add_div j m)).symm.trans (hperiod (j % m) (j / m))
    rw [e]
    exact hA _ (Nat.mod_lt _ hm0)
  have hAne (i j : ℕ) (hij : i < j) (hj : j < i + m) : A i ≠ A j :=
    eqc_pv_ne c hR θ0 hm0 hij hj
  have hAangle (j : ℕ) (v : ℝ) :
      inner ℝ (A j - c) (!₂[Real.cos v, Real.sin v] : P) =
        R * Real.cos (θ j - v) :=
    bce1358_vertex_projection c R θ0 m j v
  have hAproj (j k : ℕ) : I (A j) k = R * Real.cos (θ j - ψ k) :=
    hAangle j (ψ k)
  have hsplit (x : P) (k : ℕ) :
      inner ℝ (x - o) (N k) = I x k + inner ℝ (c - o) (N k) := by
    have e : x - o = (x - c) + (c - o) := by abel
    change inner ℝ (x - o) (N k) = inner ℝ (x - c) (N k) + inner ℝ (c - o) (N k)
    rw [e, inner_add_left]
  have hbound (x : P) (hx : x ∈ T) (k : ℕ) : I x k ≤ D k := by
    have hh : inner ℝ (x - o) (N k) ≤ H := hle x hx k
    rw [hsplit x k] at hh
    exact le_sub_iff_add_le.mpr hh
  have hon' (x : P) (hx : x ∈ T) : ∃ k, I x k = D k := by
    obtain ⟨k, hk⟩ := hon x hx
    have hh : inner ℝ (x - o) (N k) = H := hk
    rw [hsplit x k] at hh
    exact ⟨k, eq_sub_iff_add_eq.mpr hh⟩
  have hthree (k : ℕ) {x y z : P} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
      (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
      (ex : I x k = D k) (ey : I y k = D k) (ez : I z k = D k) : False := by
    let E := T.filter fun v => v ∈ supEdge o ρ φ T.card (2 * k + p)
    have hcard : E.card = 2 := (hT.2.2 k).1
    have hmem (v : P) (hv : v ∈ T) (he : I v k = D k) : v ∈ E := by
      have he' : I v k = H - inner ℝ (c - o) (N k) := he
      have hh := (hsplit v k).trans (eq_sub_iff_add_eq.mp he')
      exact Finset.mem_filter.2 ⟨hv, hseg v hv k hh⟩
    rcases supUnique_two hcard (hmem x hx ex) (hmem y hy ey) hxy (hmem z hz ez) with h | h
    · exact hzx h
    · exact hzy h
  have hinterior (k : ℕ) : 0 < D k := by
    by_contra hh
    have hD : D k ≤ 0 := le_of_not_gt hh
    have hterm (j : ℕ) : I (A j) k =
        R * Real.cos ((θ0 - ψ k) + 2 * Real.pi * j / m) := by
      have e : θ j - ψ k = (θ0 - ψ k) + 2 * Real.pi * j / m := by
        dsimp only [θ, γ]
        ring
      rw [hAproj j k, e]
    have hsum : ∑ j ∈ Finset.range m, I (A j) k = 0 := by
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
        eqc_cos_sum _ (by omega), mul_zero]
    have hsum' : ∑ j ∈ Finset.range m, -(I (A j) k) = 0 := by
      rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hnonneg (j : ℕ) (_ : j ∈ Finset.range m) : 0 ≤ -(I (A j) k) :=
      neg_nonneg.mpr ((hbound _ (hAT j) k).trans hD)
    have he (j : ℕ) (hj : j < m) : I (A j) k = D k := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum' j (Finset.mem_range.2 hj)
      linarith only [hz, hbound _ (hAT j) k, hD]
    exact hthree k (hAT 0) (hAT 1) (hAT 2) (hAne 0 1 (by omega) (by omega))
      (hAne 0 2 (by omega) (by omega)).symm (hAne 1 2 (by omega) (by omega)).symm
      (he 0 (by omega)) (he 1 (by omega)) (he 2 (by omega))
  have hadjacent (j : ℕ) (hj : j < m) (k : ℕ)
      (e0 : I (A j) k = D k) (e1 : I (A (j + 1)) k = D k) : False := by
    obtain ⟨d, hd, hdT⟩ := hB j hj
    let B := polyVertex c d (θ0 + α) m j
    have hBT : B ∈ T := hdT
    let a := d * Real.sin (γ - α) / (R * Real.sin γ)
    let b := d * Real.sin α / (R * Real.sin γ)
    have ha : 0 < a := div_pos (mul_pos hd hsGap) (mul_pos hR hsγ)
    have hb : 0 < b := div_pos (mul_pos hd hsα) (mul_pos hR hsγ)
    have hBangle (v : ℝ) :
        inner ℝ (B - c) (!₂[Real.cos v, Real.sin v] : P) =
          d * Real.cos (θ j + α - v) := by
      have e : θ0 + α + (j : ℝ) * (2 * Real.pi / m) - v = θ j + α - v := by
        dsimp only [θ, γ]
        ring
      change inner ℝ (polyVertex c d (θ0 + α) m j - c)
        (!₂[Real.cos v, Real.sin v] : P) = _
      rw [bce1358_vertex_projection, e]
    have hcomb (l : ℕ) : I B l = a * I (A j) l + b * I (A (j + 1)) l := by
      change inner ℝ (B - c) (!₂[Real.cos (ψ l), Real.sin (ψ l)] : P) = _
      rw [hBangle (ψ l), hAproj j l, hAproj (j + 1) l, hnext j,
        show θ j + α - ψ l = θ j - ψ l + α by ring,
        show θ j + γ - ψ l = θ j - ψ l + γ by ring]
      exact bce1358_cos_wedge R d (θ j - ψ l) α γ hR.ne' hsγ.ne'
    have hBk : I B k = (a + b) * D k := by rw [hcomb k, e0, e1, add_mul]
    have hmass_le : a + b ≤ 1 := by
      have h : (a + b) * D k ≤ 1 * D k := by
        rw [one_mul, ← hBk]
        exact hbound B hBT k
      exact le_of_mul_le_mul_right h (hinterior k)
    obtain ⟨l, hl⟩ := hon' B hBT
    have hmass_ge : 1 ≤ a + b := by
      have h : 1 * D l ≤ (a + b) * D l := calc
        1 * D l = I B l := by rw [one_mul, hl]
        _ = a * I (A j) l + b * I (A (j + 1)) l := hcomb l
        _ ≤ a * D l + b * D l := add_le_add
          (mul_le_mul_of_nonneg_left (hbound _ (hAT j) l) ha.le)
          (mul_le_mul_of_nonneg_left (hbound _ (hAT (j + 1)) l) hb.le)
        _ = (a + b) * D l := (add_mul _ _ _).symm
      exact le_of_mul_le_mul_right h (hinterior l)
    have hBe : I B k = D k := by
      rw [hBk, le_antisymm hmass_le hmass_ge, one_mul]
    have hBne0 : B ≠ A j := by
      apply bce1358_radial_ne (hAangle j) hBangle hd
      rw [show θ j + α - θ j = α by ring]
      exact hsα.ne'
    have hBne1 : B ≠ A (j + 1) := by
      apply bce1358_radial_ne (hAangle (j + 1)) hBangle hd
      rw [hnext j, show θ j + α - (θ j + γ) = -(γ - α) by ring, Real.sin_neg]
      intro hz
      linarith only [hz, hsGap]
    exact hthree k (hAT j) (hAT (j + 1)) hBT
      (hAne j (j + 1) (by omega) (by omega)) hBne0 hBne1 e0 e1 hBe
  have hseparated (k : ℕ) (e0 : I (A 0) k = D k) (e2 : I (A 2) k = D k) : False := by
    by_cases hm3 : m = 3
    · have hwrap : A (2 + 1) = A 0 := by
        rw [show 2 + 1 = m by omega]
        simpa using hperiod 0 1
      exact hadjacent 2 (by omega) k e2 (by rw [hwrap]; exact e0)
    · have hmR4 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
      have hγhalf : γ ≤ Real.pi / 2 := by
        dsimp only [γ]
        rw [div_le_iff₀ hmR0]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hmR4) hpi.le]
      have hcos0 : 0 ≤ Real.cos γ := by
        rw [← Real.cos_pi_div_two]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hγ0.le (by linarith only [hpi]) hγhalf
      have hcos1 : Real.cos γ < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hγπ.le hγ0
      have ht01 : θ 1 = θ 0 + γ := hnext 0
      have ht12 : θ 2 = θ 1 + γ := hnext 1
      have hmid : I (A 0) k + I (A 2) k = 2 * Real.cos γ * I (A 1) k := by
        have h0 : θ 0 - ψ k = (θ 1 - ψ k) - γ := by rw [ht01]; ring
        have h2 : θ 2 - ψ k = (θ 1 - ψ k) + γ := by rw [ht12]; ring
        rw [hAproj 0 k, hAproj 2 k, hAproj 1 k, h0, h2,
          Real.cos_sub (θ 1 - ψ k) γ, Real.cos_add (θ 1 - ψ k) γ]
        ring
      have hle' := mul_le_mul_of_nonneg_left (hbound _ (hAT 1) k)
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hcos0)
      have hlt' : 2 * Real.cos γ * D k < 2 * D k :=
        mul_lt_mul_of_pos_right (by linarith only [hcos1]) (hinterior k)
      rw [e0, e2] at hmid
      linarith only [hmid, hle', hlt']
  have hNR : (T.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hN
  have hψ (k : ℕ) : ψ k = ψ 0 + (k : ℝ) * γ := by
    dsimp only [ψ, γ]
    rw [hNR]
    push_cast
    field_simp [hmR0.ne'] <;> ring
  have hrelative (j k : ℕ) : I (A j) k =
      R * Real.cos (θ0 - ψ 0 + ((j : ℝ) - (k : ℝ)) * γ) := by
    have e : θ j - ψ k = θ0 - ψ 0 + ((j : ℝ) - (k : ℝ)) * γ := by
      rw [hψ k]
      dsimp only [θ]
      ring
    rw [hAproj j k, e]
  have hmγ : (m : ℝ) * γ = 2 * Real.pi := by
    calc
      (m : ℝ) * γ = γ * m := mul_comm _ _
      _ = 2 * Real.pi := div_mul_cancel₀ _ hmR0.ne'
  have htransfer (j k l : ℕ) : I (A j) k ≤ D l := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega)] <;> simp
    have e : θ0 - ψ 0 + (((j + l + (m - 1) * k : ℕ) : ℝ) - (l : ℝ)) * γ =
        (θ0 - ψ 0 + ((j : ℝ) - (k : ℝ)) * γ) + (k : ℝ) * (2 * Real.pi) := by
      simp only [Nat.cast_add, Nat.cast_mul, hm1]
      linear_combination (k : ℝ) * hmγ
    have eq : I (A (j + l + (m - 1) * k)) l = I (A j) k := by
      rw [hrelative (j + l + (m - 1) * k) l, hrelative j k, e, Real.cos_add_nat_mul_two_pi]
    rw [← eq]
    exact hbound _ (hAT _) l
  have hlevels (i j k l : ℕ) (hi : I (A i) k = D k) (hj : I (A j) l = D l) :
      D k = D l := by
    apply le_antisymm
    · simpa only [hi] using htransfer i k l
    · simpa only [hj] using htransfer j l k
  obtain ⟨k0, e0⟩ := hon' (A 0) (hAT 0)
  obtain ⟨k1, e1⟩ := hon' (A 1) (hAT 1)
  obtain ⟨k2, e2⟩ := hon' (A 2) (hAT 2)
  have hsame_normal (k l : ℕ)
      (e : Real.cos (ψ k) = Real.cos (ψ l) ∧ Real.sin (ψ k) = Real.sin (ψ l))
      (x : P) (hx : I x l = D l) : I x k = D k := by
    have hn : N k = N l := by
      change (!₂[Real.cos (ψ k), Real.sin (ψ k)] : P) =
        (!₂[Real.cos (ψ l), Real.sin (ψ l)] : P)
      rw [e.1, e.2]
    change inner ℝ (x - c) (N k) = H - inner ℝ (c - o) (N k)
    rw [hn]
    exact hx
  have hcoords (k : ℕ) (hk : D k = D k0) :
      (c.ofLp 0 - o.ofLp 0) * Real.cos (ψ k) +
        (c.ofLp 1 - o.ofLp 1) * Real.sin (ψ k) = H - D k0 := by
    calc
      _ = inner ℝ (c - o) (N k) := (pfs_inner c o (ψ k)).symm
      _ = H - D k0 := by
        rw [← hk]
        change inner ℝ (c - o) (N k) = H - (H - inner ℝ (c - o) (N k))
        ring
  have hz := pfs_three (hcoords k0 rfl)
    (hcoords k1 (hlevels 1 0 k1 k0 e1 e0)) (hcoords k2 (hlevels 2 0 k2 k0 e2 e0))
    (fun h => hadjacent 0 (by omega) k0 e0 (hsame_normal k0 k1 h (A 1) e1))
    (fun h => hseparated k0 e0 (hsame_normal k0 k2 h (A 2) e2))
    (fun h => hadjacent 1 (by omega) k1 e1 (hsame_normal k1 k2 h (A 2) e2))
  have hc : c = o := pfs_ext (by linarith only [hz.1]) (by linarith only [hz.2])
  exact hc.symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
