module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Edges of a regular polygon

Elementary geometry of the regular `n`-gon `polyVertex o ρ φ n` used by the Pre-regular phase
(Flocchini2017Uniform arXiv §4.1 p. 19, Lemma 5.3.2 p. 57): its vertex indices are periodic
modulo `n`, consecutive vertices are distinct, and two closed edges meet only when they are
equal or adjacent, and then only at their shared vertex (the polygon is convex).

Proof of `polyEdge_inter`: with `u_k` the unit vector at angle `φ + π(2k+1)/n`, every vertex `j`
satisfies `⟪V_j - o, u_k⟫ = ρ cos(π(2j-2k-1)/n) ≤ ρ cos(π/n)`, with equality only for the two
endpoints of edge `k`; a point of edge `k` attains the bound, so a point of edge `l` attaining it
is an endpoint of edge `l` lying on edge `k`'s line, or edge `l` has both endpoints there.

| Source | Lean name | Status |
| --- | --- | --- |
| regular polygon, periodic indices | `polyVertex_mod` | PROVED |
| regular polygon, nondegenerate edges | `polyVertex_succ_ne` | PROVED |
| convex polygon, edges meet at shared vertices | `polyEdge_inter` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- Vertex indices are periodic modulo `n`. -/
theorem polyVertex_mod (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    polyVertex o ρ φ n i = polyVertex o ρ φ n (i % n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'
  have hi : (i : ℝ) = (n : ℝ) * ((i / n : ℕ) : ℝ) + ((i % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod i n).symm
  have harg : φ + 2 * Real.pi * (i : ℝ) / n =
      (φ + 2 * Real.pi * ((i % n : ℕ) : ℝ) / n) + ((i / n : ℕ) : ℝ) * (2 * Real.pi) := by
    linear_combination (2 * Real.pi / n) * hi + (2 * Real.pi * ((i / n : ℕ) : ℝ)) * hnn
  unfold polyVertex
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The inner product of a vertex, seen from the centre, with the unit vector at angle `α`. -/
theorem polyEdges_vertex_inner (o : P) (ρ φ α : ℝ) (n j : ℕ) :
    inner ℝ (polyVertex o ρ φ n j - o) (!₂[Real.cos α, Real.sin α] : P) =
      ρ * Real.cos (φ + 2 * Real.pi * j / n - α) := by
  rw [Real.cos_sub]
  simp [polyVertex, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Consecutive vertices of a regular polygon with at least three vertices are distinct. -/
theorem polyVertex_succ_ne (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ) (k : ℕ) :
    polyVertex o ρ φ n k ≠ polyVertex o ρ φ n (k + 1) := by
  intro h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key := congrArg (fun v => inner ℝ (v - o)
    (!₂[Real.cos (φ + 2 * Real.pi * k / n), Real.sin (φ + 2 * Real.pi * k / n)] : P)) h
  simp only [polyEdges_vertex_inner] at key
  have e : φ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n - (φ + 2 * Real.pi * k / n) =
      2 * Real.pi / n := by
    push_cast; ring
  rw [sub_self, Real.cos_zero, e] at key
  have h1 : 1 = Real.cos (2 * Real.pi / n) := mul_left_cancel₀ hρ.ne' key
  have hpos : 0 < 2 * Real.pi / n := div_pos (by positivity) hn'
  have hlt : 2 * Real.pi / n < 2 * Real.pi :=
    div_lt_self (by positivity) (by exact_mod_cast (show 1 < n by omega))
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hlt).mp h1.symm
  linarith

/-- The unit normal of edge `k`: the unit vector at the middle angle `φ + π(2k+1)/n`. -/
def polyEdgesNormal (φ : ℝ) (n k : ℕ) : P :=
  !₂[Real.cos (φ + Real.pi * (2 * k + 1) / n), Real.sin (φ + Real.pi * (2 * k + 1) / n)]

theorem polyEdges_value (o : P) (ρ φ : ℝ) (n j k : ℕ) :
    inner ℝ (polyVertex o ρ φ n j - o) (polyEdgesNormal φ n k) =
      ρ * Real.cos (Real.pi * ((2 * j - 2 * k - 1 : ℤ) : ℝ) / n) := by
  rw [polyEdgesNormal, polyEdges_vertex_inner]
  congr 2
  push_cast
  ring

/-- `cos (π m / n) ≤ cos (π / n)` for `1 ≤ m ≤ n`, with equality only at `m = 1`. -/
theorem polyEdges_cos_le {n : ℕ} (hn : 0 < n) (m : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    Real.cos (Real.pi * m / n) ≤ Real.cos (Real.pi / n) ∧
      (Real.cos (Real.pi * m / n) = Real.cos (Real.pi / n) → m = 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hm2 : (m : ℝ) ≤ n := by exact_mod_cast h2
  have h0 : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn'.le
  have hle : Real.pi / n ≤ Real.pi * m / n := by
    rw [div_le_div_iff_of_pos_right hn']
    nlinarith [Real.pi_pos]
  have hpi : Real.pi * m / n ≤ Real.pi := by
    rw [div_le_iff₀ hn']
    nlinarith [Real.pi_pos]
  refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi h0 hpi hle, fun heq => ?_⟩
  by_contra hne
  have h2' : (2 : ℝ) ≤ m := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
  have hlt : Real.pi / n < Real.pi * m / n := by
    rw [div_lt_div_iff_of_pos_right hn']
    nlinarith [Real.pi_pos]
  exact (ne_of_lt (Real.cos_lt_cos_of_nonneg_of_le_pi h0 hpi hlt)) heq

/-- The angle of vertex `j ≤ n` against the normal of edge `k < n`. -/
theorem polyEdges_cos_edge {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j ≤ n) (hk : k < n) :
    Real.cos (Real.pi * ((2 * j - 2 * k - 1 : ℤ) : ℝ) / n) ≤ Real.cos (Real.pi / n) ∧
      (Real.cos (Real.pi * ((2 * j - 2 * k - 1 : ℤ) : ℝ) / n) = Real.cos (Real.pi / n) →
        j = k ∨ j = k + 1 ∨ (j = 0 ∧ k + 1 = n) ∨ (j = n ∧ k = 0)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'
  set s : ℤ := 2 * j - 2 * k - 1 with hs
  rcases le_or_gt s 0 with hs0 | hs0
  · rcases le_or_gt (-s) n with hsn | hsn
    · rw [show Real.pi * (s : ℝ) / n = -(Real.pi * ((-s : ℤ) : ℝ) / n) by push_cast; ring,
        Real.cos_neg]
      obtain ⟨h1, h2⟩ := polyEdges_cos_le hn (-s) (by omega) hsn
      exact ⟨h1, fun h => by have := h2 h; omega⟩
    · rw [show Real.pi * (s : ℝ) / n = Real.pi * ((s + 2 * n : ℤ) : ℝ) / n - 2 * Real.pi by
          push_cast
          linear_combination (-2 * Real.pi) * hnn,
        Real.cos_sub_two_pi]
      obtain ⟨h1, h2⟩ := polyEdges_cos_le hn (s + 2 * n) (by omega) (by omega)
      exact ⟨h1, fun h => by have := h2 h; omega⟩
  · rcases le_or_gt s n with hsn | hsn
    · obtain ⟨h1, h2⟩ := polyEdges_cos_le hn s (by omega) hsn
      exact ⟨h1, fun h => by have := h2 h; omega⟩
    · rw [show Real.pi * (s : ℝ) / n = 2 * Real.pi - Real.pi * ((2 * n - s : ℤ) : ℝ) / n by
          push_cast
          linear_combination (2 * Real.pi) * hnn,
        Real.cos_two_pi_sub]
      obtain ⟨h1, h2⟩ := polyEdges_cos_le hn (2 * n - s) (by omega) (by omega)
      exact ⟨h1, fun h => by have := h2 h; omega⟩

/-- Every vertex lies in the closed half-plane of edge `k`, on its line only if it is an
endpoint of edge `k`. -/
theorem polyEdges_le (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ) {j k : ℕ}
    (hj : j ≤ n) (hk : k < n) :
    inner ℝ (polyVertex o ρ φ n j - o) (polyEdgesNormal φ n k) ≤ ρ * Real.cos (Real.pi / n) ∧
      (inner ℝ (polyVertex o ρ φ n j - o) (polyEdgesNormal φ n k) =
          ρ * Real.cos (Real.pi / n) →
        j = k ∨ j = k + 1 ∨ (j = 0 ∧ k + 1 = n) ∨ (j = n ∧ k = 0)) := by
  rw [polyEdges_value]
  obtain ⟨h1, h2⟩ := polyEdges_cos_edge hn hj hk
  exact ⟨mul_le_mul_of_nonneg_left h1 hρ.le, fun h => h2 (mul_left_cancel₀ hρ.ne' h)⟩

theorem polyEdges_left (o : P) (ρ φ : ℝ) (n k : ℕ) :
    inner ℝ (polyVertex o ρ φ n k - o) (polyEdgesNormal φ n k) = ρ * Real.cos (Real.pi / n) := by
  rw [polyEdges_value, ← Real.cos_neg (Real.pi / n)]
  congr 2
  push_cast
  ring

theorem polyEdges_right (o : P) (ρ φ : ℝ) (n k : ℕ) :
    inner ℝ (polyVertex o ρ φ n (k + 1) - o) (polyEdgesNormal φ n k) =
      ρ * Real.cos (Real.pi / n) := by
  rw [polyEdges_value]
  congr 2
  push_cast
  ring

/-- A point of a closed segment, and its inner product with a fixed vector. -/
theorem polyEdges_segment {a b x : P} (o u : P) (hx : x ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ x = s • a + t • b ∧
      inner ℝ (x - o) u = s * inner ℝ (a - o) u + t * inner ℝ (b - o) u := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  refine ⟨s, t, hs, ht, hst, rfl, ?_⟩
  have ho : o = s • o + t • o := by rw [← add_smul, hst, one_smul]
  have e : s • a + t • b - o = s • (a - o) + t • (b - o) := by
    calc s • a + t • b - o = s • a + t • b - (s • o + t • o) := by rw [← ho]
      _ = s • (a - o) + t • (b - o) := by rw [smul_sub, smul_sub]; abel
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Two closed edges `k, l < n` of a regular polygon meet only if they are the same edge, or
adjacent edges (cyclically) meeting at their shared vertex. -/
theorem polyEdge_inter (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (hρ : 0 < ρ) {k l : ℕ}
    (hk : k < n) (hl : l < n) {x : P}
    (hxk : x ∈ segment ℝ (polyVertex o ρ φ n k) (polyVertex o ρ φ n (k + 1)))
    (hxl : x ∈ segment ℝ (polyVertex o ρ φ n l) (polyVertex o ρ φ n (l + 1))) :
    k = l ∨ (l = k + 1 ∧ x = polyVertex o ρ φ n l) ∨ (k = l + 1 ∧ x = polyVertex o ρ φ n k) ∨
      (k = 0 ∧ l + 1 = n ∧ x = polyVertex o ρ φ n k) ∨
      (l = 0 ∧ k + 1 = n ∧ x = polyVertex o ρ φ n l) := by
  have hn0 : 0 < n := by omega
  have hxC : inner ℝ (x - o) (polyEdgesNormal φ n k) = ρ * Real.cos (Real.pi / n) := by
    obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n k) hxk
    rw [he, polyEdges_left, polyEdges_right, ← add_mul, hst, one_mul]
  obtain ⟨s, t, hs, ht, hst, hx, he⟩ := polyEdges_segment o (polyEdgesNormal φ n k) hxl
  obtain ⟨hA, hAe⟩ := polyEdges_le o φ hn0 hρ (j := l) hl.le hk
  obtain ⟨hB, hBe⟩ := polyEdges_le o φ hn0 hρ (j := l + 1) (by omega) hk
  rw [hxC] at he
  have hsum : s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) =
      ρ * Real.cos (Real.pi / n) := by
    rw [← add_mul, hst, one_mul]
  have hVn : polyVertex o ρ φ n n = polyVertex o ρ φ n 0 := by
    rw [polyVertex_mod o ρ φ hn0 n, Nat.mod_self]
  rcases hs.lt_or_eq with hs' | hs'
  · rcases ht.lt_or_eq with ht' | ht'
    · -- both endpoints of edge `l` lie on the line of edge `k`
      have h1 := hAe (by
        by_contra hne
        have hlt := lt_of_le_of_ne hA hne
        nlinarith [mul_pos hs' (sub_pos.mpr hlt), mul_nonneg ht (sub_nonneg.mpr hB)])
      have h2 := hBe (by
        by_contra hne
        have hlt := lt_of_le_of_ne hB hne
        nlinarith [mul_pos ht' (sub_pos.mpr hlt), mul_nonneg hs (sub_nonneg.mpr hA)])
      left
      omega
    · -- `x` is the vertex `l`
      have hs1 : s = 1 := by linarith
      have hxv : x = polyVertex o ρ φ n l := by
        rw [hx, hs1, ← ht', one_smul, zero_smul, add_zero]
      have h1 := hAe (by rw [hs1, ← ht'] at he; linarith)
      rcases h1 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨h, hxv⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hxv⟩)))
      · omega
  · -- `x` is the vertex `l + 1`
    have ht1 : t = 1 := by linarith
    have hxv : x = polyVertex o ρ φ n (l + 1) := by
      rw [hx, ht1, ← hs', one_smul, zero_smul, zero_add]
    have h1 := hBe (by rw [ht1, ← hs'] at he; linarith)
    rcases h1 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, by rw [hxv, h]⟩))
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, by rw [hxv, h1, hVn, h2]⟩)))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
