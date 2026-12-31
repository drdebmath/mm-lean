module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite

@[expose] public section

/-!
# Uniform circle formation in ASYNC, supporting hexagon: the cone over a marked pair is empty

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (the four still points pair
consecutively around the centre). Subtask of #1203 (`sixFamily_ratio`, pairing step).

If a point `c` lies strictly inside a supporting hexagon of the six-point set `T` (as the centre of
`SED(S)` does, `apf_inside`), the two points `s ≠ t` of `T` on one marked edge are not collinear
with `c`, and the closed cone from `c` spanned by `s - c` and `t - c` holds no other point of `T`
(written with signs of `cross`: `x - c = α (s - c) + β (t - c)` with `α, β ≥ 0` iff both products
below are `≥ 0`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30: a marked pair is consecutive around the centre | `sixPair_adj` | PROVED |

Proof. With `h = ρ cos(π/6)`, points of edge `E` have value `h` against its normal and every point
of the hexagon has value `≤ h` (`supUnique_sv_eq`, `supUnique_sv_le`); `c` has value `< h`.
(1) `cross(s-c, t-c) = 0` would put `c` on the line of the edge (`spa_ncol`). (2) If `x` is in the
cone, `x - c = α (s-c) + β (t-c)` with `α, β ≥ 0` (Cramer). The edge line of `s, t` gives
`α + β ≤ 1`, the edge line of the marked edge holding `x` (`supUnique_cover`) gives `α + β ≥ 1`
(`spa_cone`); so `x ∈ [s, t]`, on the marked edge, which holds only `s, t` (`EdgePair`).

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-- Two vectors with the same positive value against `N` and a zero cross product are equal. -/
theorem spa_ncol {u0 u1 v0 v1 n0 n1 d : ℝ} (hu : u0 * n0 + u1 * n1 = d)
    (hv : v0 * n0 + v1 * n1 = d) (hd : 0 < d) (hne : ¬ (u0 = v0 ∧ u1 = v1)) :
    u0 * v1 - u1 * v0 ≠ 0 := by
  intro hk
  have hw : (u0 - v0) * n0 + (u1 - v1) * n1 = 0 := by linarith
  have e0 : d * (u0 - v0) = 0 := by
    linear_combination (-(u0 - v0)) * hv + v0 * hw + n1 * hk
  have e1 : d * (u1 - v1) = 0 := by
    linear_combination (-(u1 - v1)) * hv + v1 * hw - n0 * hk
  exact hne ⟨by linarith [(mul_eq_zero.1 e0).resolve_left hd.ne'],
    by linarith [(mul_eq_zero.1 e1).resolve_left hd.ne']⟩

/-- Cone coefficients: a point of the cone spanned by `u, v` lying inside the line of `u, v`
(value `aN` against `N`) and on a line `M` that `u, v` do not cross has coefficients summing to 1. -/
theorem spa_cone {u0 u1 v0 v1 y0 y1 n0 n1 m0 m1 aN aM : ℝ} (haN : 0 < aN) (haM : 0 < aM)
    (huN : u0 * n0 + u1 * n1 = aN) (hvN : v0 * n0 + v1 * n1 = aN)
    (hyN : y0 * n0 + y1 * n1 ≤ aN) (hyM : y0 * m0 + y1 * m1 = aM)
    (huM : u0 * m0 + u1 * m1 ≤ aM) (hvM : v0 * m0 + v1 * m1 ≤ aM)
    (hA : 0 ≤ (u0 * v1 - u1 * v0) * (y0 * v1 - y1 * v0))
    (hB : 0 ≤ (u0 * v1 - u1 * v0) * (u0 * y1 - u1 * y0)) :
    (u0 * v1 - u1 * v0) * (y0 * v1 - y1 * v0) + (u0 * v1 - u1 * v0) * (u0 * y1 - u1 * y0) =
      (u0 * v1 - u1 * v0) ^ 2 := by
  set K := u0 * v1 - u1 * v0
  set A := y0 * v1 - y1 * v0
  set B := u0 * y1 - u1 * y0
  have iN : K * (y0 * n0 + y1 * n1) = A * (u0 * n0 + u1 * n1) + B * (v0 * n0 + v1 * n1) := by
    simp only [K, A, B]; ring
  have iM : K * (y0 * m0 + y1 * m1) = A * (u0 * m0 + u1 * m1) + B * (v0 * m0 + v1 * m1) := by
    simp only [K, A, B]; ring
  rw [huN, hvN] at iN
  rw [hyM] at iM
  have le1 : (K * A + K * B) * aN ≤ K ^ 2 * aN := by
    have h1 : K ^ 2 * (y0 * n0 + y1 * n1) ≤ K ^ 2 * aN :=
      mul_le_mul_of_nonneg_left hyN (sq_nonneg K)
    have h2 : K ^ 2 * (y0 * n0 + y1 * n1) = (K * A + K * B) * aN := by
      linear_combination K * iN
    linarith
  have ge1 : K ^ 2 * aM ≤ (K * A + K * B) * aM := by
    have h1 : K * A * (u0 * m0 + u1 * m1) ≤ K * A * aM := mul_le_mul_of_nonneg_left huM hA
    have h2 : K * B * (v0 * m0 + v1 * m1) ≤ K * B * aM := mul_le_mul_of_nonneg_left hvM hB
    have h3 : K ^ 2 * aM = K * A * (u0 * m0 + u1 * m1) + K * B * (v0 * m0 + v1 * m1) := by
      linear_combination K * iM
    linarith
  have a := le_of_mul_le_mul_right le1 haN
  have b := le_of_mul_le_mul_right ge1 haM
  linarith

/-- The two points `s ≠ t` of the six-point set `T` on one marked edge of a supporting hexagon,
seen from a point `c` strictly inside the hexagon: `c, s, t` are not collinear and no other point
of `T` lies in the closed cone from `c` spanned by `s` and `t`. -/
theorem sixPair_adj {T : Finset P} {o c : P} {ρ φ : ℝ} {p j : ℕ} (hT6 : T.card = 6)
    (hms : IsMarkedSupporting T o ρ φ p)
    (hin : ∀ E : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card E) < ρ * Real.cos (Real.pi / T.card))
    {s t : P} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t)
    (hse : s ∈ supEdge o ρ φ T.card (2 * j + p)) (hte : t ∈ supEdge o ρ φ T.card (2 * j + p)) :
    cross (s - c) (t - c) ≠ 0 ∧ ∀ x ∈ T, x ≠ s → x ≠ t →
      ¬ (0 ≤ cross (s - c) (t - c) * cross (s - c) (x - c) ∧
        0 ≤ cross (s - c) (t - c) * cross (x - c) (t - c)) := by
  have hρ : 0 < ρ := hms.1
  have hn0 : 0 < T.card := by omega
  have hsF := supUnique_sv_eq o ρ φ T.card (2 * j + p) hse
  have htF := supUnique_sv_eq o ρ φ T.card (2 * j + p) hte
  have hcF := hin (2 * j + p)
  have hne : ¬ (s.ofLp 0 - c.ofLp 0 = t.ofLp 0 - c.ofLp 0 ∧
      s.ofLp 1 - c.ofLp 1 = t.ofLp 1 - c.ofLp 1) := by
    rintro ⟨h0, h1⟩
    exact hst (apf_ext (by linarith) (by linarith))
  simp only [eqc_inner, WithLp.ofLp_sub, Pi.sub_apply] at hsF htF hcF
  have hK : cross (s - c) (t - c) ≠ 0 := by
    unfold cross
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    exact spa_ncol (n0 := (polyEdgesNormal φ T.card (2 * j + p)).ofLp 0)
      (n1 := (polyEdgesNormal φ T.card (2 * j + p)).ofLp 1)
      (d := ρ * Real.cos (Real.pi / T.card) -
        ((c.ofLp 0 - o.ofLp 0) * (polyEdgesNormal φ T.card (2 * j + p)).ofLp 0 +
          (c.ofLp 1 - o.ofLp 1) * (polyEdgesNormal φ T.card (2 * j + p)).ofLp 1))
      (by linarith) (by linarith) (by linarith) hne
  refine ⟨hK, ?_⟩
  intro x hx hxs hxt ⟨hB, hA⟩
  obtain ⟨a, hxa⟩ := supUnique_cover (by omega) hms hx
  have hxE := supUnique_sv_eq o ρ φ T.card (2 * a + p) hxa
  have hsE := supUnique_sv_le o φ hn0 hρ (2 * a + p) (2 * j + p) hse
  have htE := supUnique_sv_le o φ hn0 hρ (2 * a + p) (2 * j + p) hte
  have hxF := supUnique_sv_le o φ hn0 hρ (2 * j + p) (2 * a + p) hxa
  have hcE := hin (2 * a + p)
  simp only [eqc_inner, WithLp.ofLp_sub, Pi.sub_apply] at hxE hsE htE hxF hcE
  unfold cross at hK hA hB
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at hK hA hB
  have hsum := spa_cone (n0 := (polyEdgesNormal φ T.card (2 * j + p)).ofLp 0)
    (n1 := (polyEdgesNormal φ T.card (2 * j + p)).ofLp 1)
    (m0 := (polyEdgesNormal φ T.card (2 * a + p)).ofLp 0)
    (m1 := (polyEdgesNormal φ T.card (2 * a + p)).ofLp 1)
    (sub_pos.2 hcF) (sub_pos.2 hcE) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hA hB
  set K := (s.ofLp 0 - c.ofLp 0) * (t.ofLp 1 - c.ofLp 1) -
    (s.ofLp 1 - c.ofLp 1) * (t.ofLp 0 - c.ofLp 0) with hKdef
  set A := (x.ofLp 0 - c.ofLp 0) * (t.ofLp 1 - c.ofLp 1) -
    (x.ofLp 1 - c.ofLp 1) * (t.ofLp 0 - c.ofLp 0) with hAdef
  set B := (s.ofLp 0 - c.ofLp 0) * (x.ofLp 1 - c.ofLp 1) -
    (s.ofLp 1 - c.ofLp 1) * (x.ofLp 0 - c.ofLp 0) with hBdef
  have hAB : A + B = K := by
    have : K * (A + B - K) = 0 := by linear_combination hsum
    linarith [(mul_eq_zero.1 this).resolve_left hK]
  have hK2 : 0 < K ^ 2 := by positivity
  have hAK : 0 ≤ A / K := by
    have : A / K = K * A / K ^ 2 := by field_simp
    rw [this]; exact div_nonneg hA hK2.le
  have hBK : 0 ≤ B / K := by
    have : B / K = K * B / K ^ 2 := by field_simp
    rw [this]; exact div_nonneg hB hK2.le
  have hxseg : x ∈ segment ℝ s t := by
    refine ⟨A / K, B / K, hAK, hBK, by rw [← add_div, hAB, div_self hK], ?_⟩
    have e0 : K * x.ofLp 0 = A * s.ofLp 0 + B * t.ofLp 0 := by
      have : K * (x.ofLp 0 - c.ofLp 0) =
          A * (s.ofLp 0 - c.ofLp 0) + B * (t.ofLp 0 - c.ofLp 0) := by
        simp only [hKdef, hAdef, hBdef]; ring
      linear_combination this - c.ofLp 0 * hAB
    have e1 : K * x.ofLp 1 = A * s.ofLp 1 + B * t.ofLp 1 := by
      have : K * (x.ofLp 1 - c.ofLp 1) =
          A * (s.ofLp 1 - c.ofLp 1) + B * (t.ofLp 1 - c.ofLp 1) := by
        simp only [hKdef, hAdef, hBdef]; ring
      linear_combination this - c.ofLp 1 * hAB
    apply apf_ext
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
  have hxF' : x ∈ supEdge o ρ φ T.card (2 * j + p) :=
    (convex_segment _ _).segment_subset hse hte hxseg
  have hpair := ((hms.2.2 j).1 : EdgePair T o ρ φ (2 * j + p))
  unfold EdgePair at hpair
  rcases supUnique_two hpair (Finset.mem_filter.2 ⟨hs, hse⟩) (Finset.mem_filter.2 ⟨ht, hte⟩) hst
    (Finset.mem_filter.2 ⟨hx, hxF'⟩) with h | h
  · exact hxs h
  · exact hxt h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
