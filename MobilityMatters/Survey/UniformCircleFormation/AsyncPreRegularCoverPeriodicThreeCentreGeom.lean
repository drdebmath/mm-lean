module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4cExt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4cDet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreCount

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions, geometric core of Lemma 5.2.24 (12 | n)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.24 p. 50 (with Lemma 5.2.7). Subtask of #1171 (`pt3_centre`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.24 p. 50 with Lemma 5.2.7 (geometric core, period 3) | `pt3c_geom` | PROVED |

Proof of `pt3c_geom` (`n = 3m`, `N = n/2` marked edges, marked normals `ψ₀ + e S`, `e = 4π/n`,
vertex spacing `δ = 2π/m = 3e/2`). Marked edges are indexed by integers `S` (`p3g_E`, index taken
mod `N`); `p3g_W z o a` is the support value of `z` in direction `a`. (1) `c` is strictly inside
every edge line (`p3g_int`, from `dup4c_int`; antipodal vertices, `m` even). (2) The marked edge
of vertex `k` lifts to `S k` with `|θ_k - ψ₀ - e S k| ≤ δ/2` (`p3g_band`, from `dup4c_band`, with
the neighbours `k + 1`, `k + m - 1`), chosen for `k < m` and extended by `S (k + m) = S k + N`; so
`0 ≤ S (k+1) - S k ≤ 3`. (3) In every sector, Lemma 5.2.7 (`p3c_local`, wrapped for integer
indices as `p3g_loc`) puts the two sector points on marked edges `S k ≤ Y ≤ Y' ≤ S (k+1)`; three
distinct points of `T` on one marked edge are impossible (`p3g_three`, EdgePair; distinctness by
`p3g_ne`), so `S k < Y'`, `Y < S (k+1)`, and across two sectors `S (k+2) - S k ≥ 3`.
(4) `p3c_count` gives `S (k+2) = S k + 3` and `S (k + m/2) = S k + N/2`: antipodal vertices lie on
opposite parallel marked edges, so `p3g_W c o (ψ₀ + e S k) = 0` (`p3g_anti`). With
`1 ≤ S 1 - S 0 ≤ 2` the two directions differ by `e` or `2e` in `(0, π)`, and `p3g_det` gives `o = c`.

Imports the stub's imports (`AsyncPreRegularCoverDefs`, `AsyncCircleSupportingUnique`,
`...PeriodicThreeCentreOrder`, `...PeriodicThreeCentreCount`) and `Shared.P4cExt`, `Shared.DupP4cDet`
(helpers common with the period-4 file). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The marked edge with integer index `S` (taken mod `N`, the number of marked edges). -/
abbrev p3g_E (o : P) (ρ φ : ℝ) (n N p : ℕ) (S : ℤ) : Set P :=
  supEdge o ρ φ n (2 * (S % (N : ℤ)).toNat + p)

/-- The support value of `z` in direction `a`, measured from `o`. -/
def p3g_W (z o : P) (a : ℝ) : ℝ :=
  (z.ofLp 0 - o.ofLp 0) * Real.cos a + (z.ofLp 1 - o.ofLp 1) * Real.sin a

/-- For a natural index `b`, the integer-indexed marked edge `p3g_E ... (b : ℤ)` is the plain marked edge `supEdge ... (2 * b + p)`, when `n = 2 * N` and `0 < N`; the reduction mod `N` is invisible because `supEdge` is periodic mod `n`. -/
theorem p3g_E_nat {o : P} {ρ φ : ℝ} {n N p : ℕ} (hn : n = 2 * N) (hN : 0 < N) (b : ℕ) :
    p3g_E o ρ φ n N p (b : ℤ) = supEdge o ρ φ n (2 * b + p) := by
  unfold p3g_E
  apply supUnique_edge_mod o ρ φ (by omega)
  rw [show ((b : ℤ) % (N : ℤ)).toNat = b % N by rw [← Int.natCast_mod]; rfl]
  have e : 2 * b + p = (2 * (b % N) + p) + (2 * N) * (b / N) := by
    have h := Nat.div_add_mod b N
    rw [mul_assoc]
    generalize N * (b / N) = Z at h ⊢
    omega
  rw [hn, e, Nat.add_mul_mod_self_left]

/-- The integer-indexed marked edge depends only on the index mod `N`: shifting `S` by a multiple `N * q` gives the same edge. -/
theorem p3g_E_add {o : P} {ρ φ : ℝ} {n N p : ℕ} (S q : ℤ) :
    p3g_E o ρ φ n N p (S + N * q) = p3g_E o ρ φ n N p S := by
  unfold p3g_E
  rw [Int.add_mul_emod_self_left]

/-- Angle bookkeeping for marked normals: if `a = S - N * q` with `n = 2 * N`, the normal angle of edge `2 * a + p` equals the base angle `ψ₀ = φ + π (2p + 1)/n` plus `(4π/n) * S`, up to the full turns `q * 2π`. -/
theorem p3g_ang (φ : ℝ) {n N a p : ℕ} {S q : ℤ} (hn : (n : ℝ) = 2 * N) (hN : (N : ℝ) ≠ 0)
    (ha : (a : ℤ) = S - N * q) :
    φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / n =
      φ + Real.pi * (2 * (p : ℝ) + 1) / n + 4 * Real.pi / n * S - (q : ℝ) * (2 * Real.pi) := by
  have ha' : (a : ℝ) = S - N * q := by exact_mod_cast ha
  push_cast
  rw [ha', hn]
  field_simp
  ring

/-- Support value of a point `c + r (cos a, sin a)` in direction `g` is that of `c` plus `r * cos (a - g)`. -/
theorem p3g_Wp (c o : P) (r a g : ℝ) :
    p3g_W (c + !₂[r * Real.cos a, r * Real.sin a]) o g = p3g_W c o g + r * Real.cos (a - g) := by
  unfold p3g_W
  rw [p3o_pt0, p3o_pt1, Real.cos_sub]
  ring

/-- Extensionality for points of the plane: two points with equal coordinates `0` and `1` are equal. -/
theorem p3g_ext {u v : P} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v :=
  p4c_ext h0 h1

/-- A vector `(w0, w1)` orthogonal to two directions `a`, `b` with `sin (b - a) ≠ 0` (non-parallel) is zero; used at the end of `pt3c_geom` to conclude `o = c`. -/
theorem p3g_det {w0 w1 a b : ℝ} (h1 : w0 * Real.cos a + w1 * Real.sin a = 0)
    (h2 : w0 * Real.cos b + w1 * Real.sin b = 0) (hs : Real.sin (b - a) ≠ 0) :
    w0 = 0 ∧ w1 = 0 := by
  exact dup4c_det h1 h2 hs
/-- Normal cone at a vertex of a regular polygon (thin application of `dup4c_band`). -/
theorem p3g_band {R A g δ W h : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ : δ < Real.pi)
    (h0 : W + R * Real.cos (A - g) = h) (h1 : W + R * Real.cos (A + δ - g) ≤ h)
    (h2 : W + R * Real.cos (A - δ - g) ≤ h) :
    ∃ q : ℤ, |A - g - q * (2 * Real.pi)| ≤ δ / 2 := by
  exact dup4c_band hR hδ0 hδ h0 h1 h2
/-- The centre of the regular polygon lies strictly inside every edge line (thin application of `dup4c_int`). -/
theorem p3g_int {W h R X g δ : ℝ} (hR : 0 < R) (hs : Real.sin δ ≠ 0)
    (e0 : W + R * Real.cos (X - g) ≤ h) (e1 : W + R * Real.cos (X + Real.pi - g) ≤ h)
    (e2 : W + R * Real.cos (X + δ - g) ≤ h) (e3 : W + R * Real.cos (X + δ + Real.pi - g) ≤ h) :
    W < h := by
  exact dup4c_int hR hs e0 e1 e2 e3
/-- Two points seen from `c` at angles `a < b < a + π` are distinct. -/
theorem p3g_ne (c : P) {r r' a b : ℝ} (_hr : 0 < r) (hr' : 0 < r') (hab : a < b)
    (hba : b < a + Real.pi) :
    c + !₂[r * Real.cos a, r * Real.sin a] ≠ c + !₂[r' * Real.cos b, r' * Real.sin b] := by
  intro hq
  have h0 : (c + !₂[r * Real.cos a, r * Real.sin a]).ofLp 0 =
      (c + !₂[r' * Real.cos b, r' * Real.sin b]).ofLp 0 := by rw [hq]
  have h1 : (c + !₂[r * Real.cos a, r * Real.sin a]).ofLp 1 =
      (c + !₂[r' * Real.cos b, r' * Real.sin b]).ofLp 1 := by rw [hq]
  rw [p3o_pt0, p3o_pt0] at h0
  rw [p3o_pt1, p3o_pt1] at h1
  have s : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have k : r' * Real.sin (b - a) = 0 := by
    rw [Real.sin_sub]; linear_combination (-Real.cos a) * h1 + Real.sin a * h0
  have := mul_pos hr' s
  linarith

/-- Three distinct points of `T` on one marked edge are impossible. -/
theorem p3g_three {T : Finset P} {o : P} {ρ φ : ℝ} {p N : ℕ} {S : ℤ}
    (hsup : IsMarkedSupporting T o ρ φ p) {z1 z2 z3 : P} (h1 : z1 ∈ T) (h2 : z2 ∈ T)
    (h3 : z3 ∈ T) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (e1 : z1 ∈ p3g_E o ρ φ T.card N p S) (e2 : z2 ∈ p3g_E o ρ φ T.card N p S)
    (e3 : z3 ∈ p3g_E o ρ φ T.card N p S) : False := by
  have hpair : (T.filter fun z => z ∈ supEdge o ρ φ T.card (2 * (S % (N : ℤ)).toNat + p)).card
      = 2 := (hsup.2.2 _).1
  rcases supUnique_two hpair (Finset.mem_filter.2 ⟨h1, e1⟩) (Finset.mem_filter.2 ⟨h2, e2⟩) h12
    (Finset.mem_filter.2 ⟨h3, e3⟩) with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-- Lemma 5.2.7 (`p3c_local`) with integer marked-edge indices. -/
theorem p3g_loc {T : Finset P} {o c x x' y : P} {ρ φ R R' r A B t : ℝ} {p N : ℕ} {S S' : ℤ}
    (hn : 6 ≤ T.card) (hTN : T.card = 2 * N) (hsup : IsMarkedSupporting T o ρ φ p)
    (hint : ∀ k : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card k) <
      ρ * Real.cos (Real.pi / T.card))
    (hR : 0 < R) (hR' : 0 < R') (hr : 0 < r) (hAt : A < t) (htB : t < B) (hBA : B - A < Real.pi)
    (hx : x = c + !₂[R * Real.cos A, R * Real.sin A])
    (hx' : x' = c + !₂[R' * Real.cos B, R' * Real.sin B])
    (hy : y = c + !₂[r * Real.cos t, r * Real.sin t]) (hyT : y ∈ T)
    (hxe : x ∈ p3g_E o ρ φ T.card N p S) (hx'e : x' ∈ p3g_E o ρ φ T.card N p S')
    (hSS : S ≤ S') (hS' : S' < S + N) :
    ∃ S'' : ℤ, S ≤ S'' ∧ S'' ≤ S' ∧ y ∈ p3g_E o ρ φ T.card N p S'' := by
  have hN0 : 0 < N := by omega
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (S % (N : ℤ)).toNat := ⟨_, rfl⟩
  have haz : (a : ℤ) = S - N * (S / N) := by
    rw [ha, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz), Int.emod_def]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = S' - S := ⟨(S' - S).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hEa : ∀ b : ℕ, p3g_E o ρ φ T.card N p b = p3g_E o ρ φ T.card N p (b + (S - a)) := by
    intro b
    rw [show (b : ℤ) + (S - a) = b + N * (S / N) by rw [haz]; ring, p3g_E_add]
  have hxe' : x ∈ supEdge o ρ φ T.card (2 * a + p) := by
    rw [← p3g_E_nat hTN hN0, hEa, show (a : ℤ) + (S - a) = S by ring]; exact hxe
  have hx'e' : x' ∈ supEdge o ρ φ T.card (2 * (a + d) + p) := by
    rw [← p3g_E_nat hTN hN0, hEa, show ((a + d : ℕ) : ℤ) + (S - a) = S' by push_cast; omega]
    exact hx'e
  obtain ⟨b, hab, hba, hyb⟩ := p3c_local hn hsup hint hR hR' hr hAt htB hBA hx hx' hy hyT hxe'
    hx'e' (by omega) (by omega)
  refine ⟨b + (S - a), by omega, by omega, ?_⟩
  rw [← hEa, p3g_E_nat hTN hN0]; exact hyb

/-- Antipodal points on opposite parallel marked edges: the support value of `c` vanishes. -/
theorem p3g_anti {c o : P} {R A g h : ℝ} (h1 : p3g_W c o g + R * Real.cos (A - g) = h)
    (h2 : p3g_W c o (g + Real.pi) + R * Real.cos (A + Real.pi - (g + Real.pi)) = h) :
    p3g_W c o g = 0 := by
  rw [show A + Real.pi - (g + Real.pi) = A - g by ring] at h2
  unfold p3g_W at h1 h2 ⊢
  rw [Real.cos_add_pi, Real.sin_add_pi] at h2
  linarith

/-- Geometric core of Lemma 5.2.24 (with Lemma 5.2.7) for period 3, `T.card = 3m`, `4 ∣ m`: if the `m` vertices of a regular `m`-gon centred at `c` lie in `T`, each sector between consecutive vertices holds two further points of `T`, and `T` is marked-supporting for `o`, then `o = c`. The proof lifts marked edges to integer indices, counts three per two sectors, and shows `c` has zero support value in two non-parallel marked normals. -/
theorem pt3c_geom {T : Finset P} {c o : P} {R ρ φ θ : ℝ} {m p : ℕ} (hm : 4 ≤ m) (hm4 : 4 ∣ m)
    (hTc : T.card = 3 * m) (hR : 0 < R)
    (hV : ∀ k < m, polyVertex c R θ m k ∈ T)
    (hY : ∀ k < m, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
      θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧ t < t' ∧
      t' < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] ∧
      y' = c + !₂[r' * Real.cos t', r' * Real.sin t'])
    (hsup : IsMarkedSupporting T o ρ φ p) :
    o = c := by
  obtain ⟨q4, hq4⟩ : ∃ q, m = 4 * q := hm4
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 6 * q4 := ⟨_, rfl⟩
  have hN : 2 * N = 3 * m := by omega
  have hTN : T.card = 2 * N := by omega
  have hN6 : 6 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hρ : 0 < ρ := hsup.1
  have hm0 : 0 < m := by omega
  have hn6 : 6 ≤ T.card := by omega
  have hn0 : 0 < T.card := by omega
  have hπ := Real.pi_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hmm : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hmne
  have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hq4R : (q4 : ℝ) ≠ 0 := by
    have : 0 < q4 := by omega
    exact_mod_cast this.ne'
  have hmq : (m : ℝ) = 4 * q4 := by rw [hq4]; push_cast; ring
  have hNR : (N : ℝ) = 6 * q4 := by rw [hNdef]; push_cast; ring
  have hNR0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hcardR : (T.card : ℝ) = 2 * N := by rw [hTN]; push_cast; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * Real.pi / m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 4 * Real.pi / T.card := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos Real.two_pi_pos hmR
  have he0 : 0 < e := by rw [he]; exact div_pos (by positivity) (by exact_mod_cast hn0)
  have hδm : δ * m = 2 * Real.pi := by rw [hδ]; exact div_mul_cancel₀ _ hmne
  have heN : e * N = 2 * Real.pi := by
    rw [he, hcardR]; field_simp; ring
  have hδe : δ = 3 / 2 * e := by
    rw [hδ, he, hcardR, hNR, hmq]; field_simp; ring
  have he3 : e * (3 * q4) = Real.pi := by rw [hNR] at heN; linarith
  have hδπ2 : δ ≤ Real.pi / 2 := by nlinarith [mul_le_mul_of_nonneg_left hm4R hδ0.le]
  have hsδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)).ne'
  have hang1 : ∀ k : ℕ, θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m = θ + 2 * Real.pi * k / m + δ := by
    intro k; rw [hδ]; push_cast; ring
  have hangm : ∀ k : ℕ, θ + 2 * Real.pi * ((k + m - 1 : ℕ) : ℝ) / m =
      θ + 2 * Real.pi * k / m - δ + 2 * Real.pi := by
    intro k
    rw [Nat.cast_sub (by omega), hδ]
    push_cast
    linear_combination (2 * Real.pi) * hmm
  have hangj : ∀ k : ℕ, θ + 2 * Real.pi * ((k + 2 * q4 : ℕ) : ℝ) / m =
      θ + 2 * Real.pi * k / m + Real.pi := by
    intro k
    rw [hmq]
    push_cast
    field_simp
    ring
  have hkk : ∀ k : ℕ, θ + 2 * Real.pi * k / m =
      θ + 2 * Real.pi * ((k % m : ℕ) : ℝ) / m + ((k / m : ℕ) : ℝ) * (2 * Real.pi) := by
    intro k
    have hk : (k : ℝ) = ((k % m : ℕ) : ℝ) + m * ((k / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k m).symm
    rw [hk]
    linear_combination (2 * Real.pi * ((k / m : ℕ) : ℝ)) * hmm
  have hVk : ∀ k : ℕ, polyVertex c R θ m k ∈ T := by
    intro k; rw [polyVertex_mod c R θ hm0 k]; exact hV _ (Nat.mod_lt _ hm0)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ρ * Real.cos (Real.pi / T.card) := ⟨_, rfl⟩
  obtain ⟨ψ0, hψ0⟩ : ∃ ψ : ℝ, ψ = φ + Real.pi * (2 * (p : ℝ) + 1) / T.card := ⟨_, rfl⟩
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
    rw [p3o_in, p3o_in, p3o_pv, p3o_pt0, p3o_pt1, p3o_nrm0, p3o_nrm1, Real.cos_sub]
    ring
  -- the centre `c` is strictly inside the polygon
  have hint : ∀ l, inner ℝ (c - o) (polyEdgesNormal φ T.card l) < h := by
    intro l
    have e0 := hle _ (hVk 0) l
    have e1 := hle _ (hVk (0 + 2 * q4)) l
    have e2 := hle _ (hVk (0 + 1)) l
    have e3 := hle _ (hVk ((0 + 1) + 2 * q4)) l
    rw [hvin] at e0 e1 e2 e3
    rw [hangj] at e1 e3
    rw [hang1] at e2 e3
    exact p3g_int hR hsδ e0 e1 e2 e3
  have hint' : ∀ k : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card k) <
      ρ * Real.cos (Real.pi / T.card) := by
    intro k; rw [← hh]; exact hint k
  -- support values along integer-indexed marked edges
  have hWn : ∀ (z : P) (S : ℤ),
      inner ℝ (z - o) (polyEdgesNormal φ T.card (2 * (S % (N : ℤ)).toNat + p)) =
        p3g_W z o (ψ0 + e * S) := by
    intro z S
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (S % (N : ℤ)).toNat := ⟨_, rfl⟩
    have haz : (a : ℤ) = S - N * (S / N) := by
      rw [ha, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz), Int.emod_def]
    rw [← ha, p3o_in, p3o_nrm0, p3o_nrm1, p3g_ang φ hcardR hNR0 haz,
      Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, ← hψ0, ← he]
    rfl
  have hWE : ∀ (z : P) (S : ℤ), z ∈ p3g_E o ρ φ T.card N p S → p3g_W z o (ψ0 + e * S) = h := by
    intro z S hz; rw [← hWn]; exact heq z _ hz
  have hWle : ∀ z ∈ T, ∀ S : ℤ, p3g_W z o (ψ0 + e * S) ≤ h := by
    intro z hz S; rw [← hWn]; exact hle z hz _
  -- normal cone: lift of the marked edge of each vertex
  have hband : ∀ k : ℕ, ∃ S : ℤ, polyVertex c R θ m k ∈ p3g_E o ρ φ T.card N p S ∧
      |θ + 2 * Real.pi * k / m - (ψ0 + e * S)| ≤ δ / 2 := by
    intro k
    obtain ⟨b, hb⟩ := hcov _ (hVk k)
    have hbE : polyVertex c R θ m k ∈ p3g_E o ρ φ T.card N p (b : ℤ) := by
      rw [p3g_E_nat hTN hN0]; exact hb
    have e0 := hWE _ _ hbE
    have e1 := hWle _ (hVk (k + 1)) (b : ℤ)
    have e2 := hWle _ (hVk (k + m - 1)) (b : ℤ)
    rw [p3o_pv, p3g_Wp] at e0 e1 e2
    rw [hang1] at e1
    rw [hangm, show θ + 2 * Real.pi * k / m - δ + 2 * Real.pi - (ψ0 + e * ((b : ℤ) : ℝ)) =
      (θ + 2 * Real.pi * k / m - δ - (ψ0 + e * ((b : ℤ) : ℝ))) + 2 * Real.pi by ring,
      Real.cos_add_two_pi] at e2
    obtain ⟨q, hq⟩ := p3g_band hR hδ0 (by linarith) e0 e1 e2
    refine ⟨b + N * q, ?_, ?_⟩
    · rw [p3g_E_add]; exact hbE
    · have ek : θ + 2 * Real.pi * k / m - (ψ0 + e * (((b : ℤ) + N * q : ℤ) : ℝ)) =
          θ + 2 * Real.pi * k / m - (ψ0 + e * ((b : ℤ) : ℝ)) - q * (2 * Real.pi) := by
        push_cast; linear_combination (-(q : ℝ)) * heN
      rw [ek]; exact hq
  choose S0 hS0 using hband
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ k, S k = S0 (k % m) + N * ((k / m : ℕ) : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hSE : ∀ k, polyVertex c R θ m k ∈ p3g_E o ρ φ T.card N p (S k) := by
    intro k; rw [hS, p3g_E_add, polyVertex_mod c R θ hm0 k]; exact (hS0 (k % m)).1
  have hSb : ∀ k, |θ + 2 * Real.pi * k / m - (ψ0 + e * S k)| ≤ δ / 2 := by
    intro k
    have h1 := (hS0 (k % m)).2
    have ek : θ + 2 * Real.pi * k / m - (ψ0 + e * (S k : ℝ)) =
        θ + 2 * Real.pi * ((k % m : ℕ) : ℝ) / m - (ψ0 + e * (S0 (k % m) : ℝ)) := by
      rw [hkk k, hS]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      linear_combination (-((k / m : ℕ) : ℝ)) * heN
    rw [ek]; exact h1
  have hSwrap : ∀ k, S (k + m) = S k + N := by
    intro k; rw [hS, hS, Nat.add_mod_right, Nat.add_div_right k hm0]; push_cast; ring
  have hstep : ∀ k, S k ≤ S (k + 1) ∧ S (k + 1) ≤ S k + 3 := by
    intro k
    obtain ⟨a1, b1⟩ := abs_le.1 (hSb k)
    obtain ⟨a2, b2⟩ := abs_le.1 (hSb (k + 1))
    rw [hang1] at a2 b2
    have l1 : (0 : ℝ) ≤ e * ((S (k + 1) : ℝ) - S k) := by linarith
    have l2 : e * ((S (k + 1) : ℝ) - S k) ≤ e * 3 := by linarith
    constructor
    · have : (0 : ℝ) ≤ (S (k + 1) : ℝ) - S k := by
        by_contra hc
        push Not at hc
        nlinarith [mul_neg_of_pos_of_neg he0 hc]
      have : (S k : ℝ) ≤ S (k + 1) := by linarith
      exact_mod_cast this
    · have : (S (k + 1) : ℝ) - S k ≤ 3 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc he0]
      have : (S (k + 1) : ℝ) ≤ S k + 3 := by linarith
      exact_mod_cast this
  have hYall : ∀ k : ℕ, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
      θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧ t < t' ∧
      t' < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] ∧
      y' = c + !₂[r' * Real.cos t', r' * Real.sin t'] := by
    intro k
    obtain ⟨y, hy, y', hy', r, r', t, t', hr, hr', h1, h2, h3, hyq, hyq'⟩ :=
      hY (k % m) (Nat.mod_lt _ hm0)
    refine ⟨y, hy, y', hy', r, r', t + ((k / m : ℕ) : ℝ) * (2 * Real.pi),
      t' + ((k / m : ℕ) : ℝ) * (2 * Real.pi), hr, hr', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkk k]; linarith
    · linarith
    · rw [hang1, hkk k]; rw [hang1] at h3; linarith
    · rw [hyq, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · rw [hyq', Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hV1 : ∀ k : ℕ, polyVertex c R θ m (k + 1) =
      c + !₂[R * Real.cos (θ + 2 * Real.pi * k / m + δ),
        R * Real.sin (θ + 2 * Real.pi * k / m + δ)] := by
    intro k; rw [p3o_pv, hang1]
  -- each sector: its two points lie on marked edges between those of its vertices (Lemma 5.2.7)
  have hsec : ∀ k : ℕ, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, ∃ Y Y' : ℤ, 0 < r ∧ 0 < r' ∧
      θ + 2 * Real.pi * k / m < t ∧ t < t' ∧ t' < θ + 2 * Real.pi * k / m + δ ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] ∧
      y' = c + !₂[r' * Real.cos t', r' * Real.sin t'] ∧
      y ∈ p3g_E o ρ φ T.card N p Y ∧ y' ∈ p3g_E o ρ φ T.card N p Y' ∧
      S k ≤ Y ∧ Y ≤ Y' ∧ Y' ≤ S (k + 1) ∧ S k < Y' ∧ Y < S (k + 1) := by
    intro k
    obtain ⟨y, hy, y', hy', r, r', t, t', hr, hr', h1, h2, h3, hyq, hyq'⟩ := hYall k
    rw [hang1] at h3
    obtain ⟨hs1, hs2⟩ := hstep k
    obtain ⟨Y, hY1, hY2, hYe⟩ := p3g_loc hn6 hTN hsup hint' hR hR hr h1 (by linarith)
      (by linarith) (p3o_pv c R θ m k) (hV1 k) hyq hy (hSE k) (hSE (k + 1)) hs1 (by omega)
    obtain ⟨Y', hY1', hY2', hYe'⟩ := p3g_loc hn6 hTN hsup hint' hr hR hr' h2 (by linarith)
      (by linarith) hyq (hV1 k) hyq' hy' hYe (hSE (k + 1)) hY2 (by omega)
    refine ⟨y, hy, y', hy', r, r', t, t', Y, Y', hr, hr', h1, h2, h3, hyq, hyq', hYe, hYe',
      hY1, hY1', hY2', ?_, ?_⟩
    · by_contra hc
      have eY : Y = S k := by omega
      have eY' : Y' = S k := by omega
      rw [eY] at hYe
      rw [eY'] at hYe'
      exact p3g_three hsup (hVk k) hy hy'
        (by rw [p3o_pv, hyq]; exact p3g_ne c hR hr h1 (by linarith))
        (by rw [p3o_pv, hyq']; exact p3g_ne c hR hr' (by linarith) (by linarith))
        (by rw [hyq, hyq']; exact p3g_ne c hr hr' h2 (by linarith))
        (hSE k) hYe hYe'
    · by_contra hc
      have eY : Y = S (k + 1) := by omega
      have eY' : Y' = S (k + 1) := by omega
      rw [eY] at hYe
      rw [eY'] at hYe'
      exact p3g_three hsup hy hy' (hVk (k + 1))
        (by rw [hyq, hyq']; exact p3g_ne c hr hr' h2 (by linarith))
        (by rw [hyq, hV1 k]; exact p3g_ne c hr hR (by linarith) (by linarith))
        (by rw [hyq', hV1 k]; exact p3g_ne c hr' hR h3 (by linarith))
        hYe hYe' (hSE (k + 1))
  -- two consecutive sectors span at least three more marked edges
  have h3c : ∀ k, 3 ≤ S (k + 2) - S k := by
    intro k
    obtain ⟨y, hy, y', hy', r, r', t, t', Y, Y', hr, hr', h1, h2, h3, hyq, hyq', hYe, hYe',
      a1, a2, a3, a4, a5⟩ := hsec k
    obtain ⟨z, hz, z', hz', u, u', s, s', Z, Z', hu, hu', g1, g2, g3, hzq, hzq', hZe, hZe',
      b1, b2, b3, b4, b5⟩ := hsec (k + 1)
    rw [hang1] at g1 g3
    rw [show k + 1 + 1 = k + 2 by omega] at b3 b5
    by_contra hc
    have eY' : Y' = S (k + 1) := by omega
    have eZ : Z = S (k + 1) := by omega
    rw [eY'] at hYe'
    rw [eZ] at hZe
    exact p3g_three hsup hy' (hVk (k + 1)) hz
      (by rw [hyq', hV1 k]; exact p3g_ne c hr' hR h3 (by linarith))
      (by rw [hyq', hzq]; exact p3g_ne c hr' hu (by linarith) (by linarith))
      (by rw [hV1 k, hzq]; exact p3g_ne c hR hu g1 (by linarith))
      hYe' (hSE (k + 1)) hZe
  have hpos : ∀ k, S k < S (k + 1) := by
    intro k
    obtain ⟨y, hy, y', hy', r, r', t, t', Y, Y', hr, hr', h1, h2, h3, hyq, hyq', hYe, hYe',
      a1, a2, a3, a4, a5⟩ := hsec k
    omega
  have hcnt := p3c_count hm0 ⟨q4, hq4⟩ hN S hSwrap h3c
  have hSj : ∀ k, S (k + 2 * q4) = S k + 3 * (q4 : ℤ) := by
    intro k
    have := (hcnt k).2
    rw [show m / 2 = 2 * q4 by omega] at this
    omega
  -- antipodal vertices lie on opposite marked edges
  have horth : ∀ k, p3g_W c o (ψ0 + e * S k) = 0 := by
    intro k
    have e0 := hWE _ _ (hSE k)
    have e1 := hWE _ _ (hSE (k + 2 * q4))
    rw [p3o_pv, p3g_Wp] at e0 e1
    rw [hangj, hSj] at e1
    have hg : ψ0 + e * ((S k + 3 * (q4 : ℤ) : ℤ) : ℝ) = (ψ0 + e * (S k : ℝ)) + Real.pi := by
      push_cast; linear_combination he3
    rw [hg] at e1
    exact p3g_anti e0 e1
  have o0' := horth 0
  have o1' := horth 1
  unfold p3g_W at o0' o1'
  have p0 : S 0 < S 1 := hpos 0
  have p1 : S 1 < S 2 := hpos 1
  have c0 : S 2 = S 0 + 3 := (hcnt 0).1
  have hd1 : (0 : ℝ) < ((S 1 - S 0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < S 1 - S 0)
  have hd2 : ((S 1 - S 0 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : S 1 - S 0 ≤ 2)
  have hsin : Real.sin ((ψ0 + e * (S 1 : ℝ)) - (ψ0 + e * (S 0 : ℝ))) ≠ 0 := by
    have hD : (ψ0 + e * (S 1 : ℝ)) - (ψ0 + e * (S 0 : ℝ)) = e * ((S 1 - S 0 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hD]
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos he0 hd1)
    nlinarith [mul_le_mul_of_nonneg_left hd2 he0.le]
  obtain ⟨w0, w1⟩ := p3g_det o0' o1' hsin
  exact p3g_ext (by linarith) (by linarith)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
