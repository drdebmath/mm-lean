module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniquePartner
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueNormalMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueTwo

@[expose] public section

/-!
# Uniqueness of the supporting polygon

Flocchini2017Uniform arXiv Lemma 5.2.34 pp. 56–57 (with Lemma 5.2.1, Observations 5.2.6 and
5.2.13): a Pre-regular set of `n > 4` points has a unique supporting polygon. A set that is not
Regular also has a unique marking (if both markings of one polygon supported `S`, every edge would
hold two points of `S` and no point would lie inside an edge, so `S` would be the vertex set).
Stated edgewise: every marked edge of one marked supporting polygon of `S` is, as a pair of
endpoints, a marked edge of any other.

Proof. `n` is even, so `n ≥ 6`. *Counting* (`supUnique_cover`): the `n/2` marked edges are
pairwise disjoint and hold two points each, so every point of `S` lies on exactly one marked edge,
together with its companion. *Observation 5.2.6* (`supUnique_dist`): for `x, y` on a marked edge
and `z` on another marked edge, `|xy| ≤ |xz|`, with equality only if `x, y` are the endpoints and
`z` is the vertex next to `x` (projection on the adjacent edge; `supUnique_g0`, `supUnique_gr`,
`supUnique_cos_gap`). *Companions agree* (`supUnique_stepA`): if the companion `y` of `x` in the
second polygon is not its companion `x₁` in the first, the two inequalities force `|xx₁| = |xy|`,
hence `x, x₁, y` are vertices; the same then holds for the next edge, and by induction every vertex
of the first polygon is in `S`, so `S` is Regular. *Observation 5.2.13*: shared companions put each
marked edge of the second polygon on the line of a marked edge of the first, with the same outward
normal (`supUnique_normal_eq`); three consecutive marked edges at normal angles `β, β + θ, β + 2θ`
(`θ = 4π/n`) give equal centres and apothems (`supUnique_three`), and then equal normals give
equal endpoints (`supUnique_vertex_of_normal`). The conclusion holds in the ordered form.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.2.34 pp. 56–57 | `markedSupporting_edge_unique` | PROVED |
| Observation 5.2.6 p. 42 (companion is nearest, equality case) | `supUnique_dist` | PROVED |
| Observation 5.2.13 p. 44 (three edge lines fix the polygon) | `supUnique_three`, `supUnique_vertex_of_normal` | PROVED |
| counting of companions (§4.1 p. 19, §5.2 p. 40) | `supUnique_cover` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The closed edge `k` of the regular polygon `(o, ρ, φ)` with `n` vertices. -/
abbrev supEdge (o : P) (ρ φ : ℝ) (n k : ℕ) : Set P :=
  segment ℝ (polyVertex o ρ φ n k) (polyVertex o ρ φ n (k + 1))

/-- The point of the circle `(o, ρ)` at angle `t`. -/
abbrev supPt (o : P) (ρ t : ℝ) : P := o + !₂[ρ * Real.cos t, ρ * Real.sin t]

/-- Edge indices are read modulo `n`: if `l % n = k % n` (with `hn : 0 < n`), then `supEdge o ρ φ n l` and `supEdge o ρ φ n k` are the same closed edge of the polygon with centre `o`, radius `ρ` and initial angle `φ`, since both endpoints `polyVertex o ρ φ n l`, `polyVertex o ρ φ n (l + 1)` and `polyVertex o ρ φ n k`, `polyVertex o ρ φ n (k + 1)` coincide by `polyVertex_mod`, as `l % n = k % n` and `(l + 1) % n = (k + 1) % n`. -/
theorem supUnique_edge_mod (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) {k l : ℕ}
    (h : l % n = k % n) : supEdge o ρ φ n l = supEdge o ρ φ n k := by
  have h1 : (l + 1) % n = (k + 1) % n := by rw [Nat.add_mod, h, ← Nat.add_mod]
  simp only [supEdge]
  rw [polyVertex_mod o ρ φ hn l, h, ← polyVertex_mod o ρ φ hn k,
    polyVertex_mod o ρ φ hn (l + 1), h1, ← polyVertex_mod o ρ φ hn (k + 1)]

/-- The outward normal depends only on the edge index modulo `n`: with `hn : 0 < n`, `polyEdgesNormal φ n k` equals `polyEdgesNormal φ n (k % n)` for the polygon of angle `φ` and `n` vertices. -/
theorem supUnique_normal_mod (φ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    polyEdgesNormal φ n k = polyEdgesNormal φ n (k % n) :=
  polyEdgesNormal_mod φ hn k

/-- Every point of edge `k` lies on the line of edge `k`. -/
theorem supUnique_sv_eq (o : P) (ρ φ : ℝ) (n k : ℕ) {p : P} (hp : p ∈ supEdge o ρ φ n k) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) = ρ * Real.cos (Real.pi / n) := by
  obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n k) hp
  rw [he, polyEdges_left, polyEdges_right, ← add_mul, hst, one_mul]

/-- The polygon lies on the inner side of the line of each edge. -/
theorem supUnique_sv_le (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ) (k l : ℕ)
    {p : P} (hp : p ∈ supEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) ≤ ρ * Real.cos (Real.pi / n) := by
  have hp' : p ∈ supEdge o ρ φ n (l % n) := by
    rwa [supUnique_edge_mod o ρ φ hn (Nat.mod_mod l n)]
  rw [supUnique_normal_mod φ hn k]
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n (k % n)) hp'
  have hA := (polyEdges_le o φ hn hρ (j := l % n) (Nat.mod_lt l hn).le (Nat.mod_lt k hn)).1
  have hB := (polyEdges_le o φ hn hρ (j := l % n + 1) (Nat.mod_lt l hn) (Nat.mod_lt k hn)).1
  rw [he]
  calc _ ≤ s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht)
    _ = ρ * Real.cos (Real.pi / n) := by rw [← add_mul, hst, one_mul]

/-- A point of an edge of the same parity, other than edge `k`, lies strictly inside the line
of edge `k` (`n` even). -/
theorem supUnique_sv_lt (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hkl : l % n ≠ k % n) (hpar : l % 2 = k % 2) {p : P}
    (hp : p ∈ supEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) < ρ * Real.cos (Real.pi / n) := by
  have hn0 : 0 < n := by omega
  have hp' : p ∈ supEdge o ρ φ n (l % n) := by
    rwa [supUnique_edge_mod o ρ φ hn0 (Nat.mod_mod l n)]
  rw [supUnique_normal_mod φ hn0 k]
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n (k % n)) hp'
  have hl2 : l % n % 2 = l % 2 := Nat.mod_mod_of_dvd l he2
  have hk2 : k % n % 2 = k % 2 := Nat.mod_mod_of_dvd k he2
  have hkn := Nat.mod_lt k hn0
  have hln := Nat.mod_lt l hn0
  obtain ⟨hA, hAe⟩ := polyEdges_le o φ hn0 hρ (j := l % n) hln.le hkn
  obtain ⟨hB, hBe⟩ := polyEdges_le o φ hn0 hρ (j := l % n + 1) hln hkn
  have hA' := lt_of_le_of_ne hA (fun h => by
    rcases hAe h with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  have hB' := lt_of_le_of_ne hB (fun h => by
    rcases hBe h with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  have hh : ρ * Real.cos (Real.pi / n) =
      s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) := by
    rw [← add_mul, hst, one_mul]
  rw [he]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_pos hs' (sub_pos.2 hA'), mul_nonneg ht (sub_pos.2 hB').le]
  · have ht' : 0 < t := by linarith
    nlinarith [mul_pos ht' (sub_pos.2 hB'), mul_nonneg hs (sub_pos.2 hA').le]

/-- Two marked edges (same parity, `n` even) sharing a point are the same edge. -/
theorem supUnique_idx (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hpar : l % 2 = k % 2) {p : P} (hk : p ∈ supEdge o ρ φ n k)
    (hl : p ∈ supEdge o ρ φ n l) : l % n = k % n := by
  by_contra hne
  have h1 := supUnique_sv_eq o ρ φ n k hk
  have h2 := supUnique_sv_lt o φ hn he2 hρ hne hpar hl
  linarith

/-- In a two-point set containing distinct `u` and `v`, every member is `u` or `v`. Thin
application of `ucf_two` (Shared/SupuniqueTwo.lean, cleanup #5142). -/
theorem supUnique_two {s : Finset P} (hs : s.card = 2) {u v w : P} (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hw : w ∈ s) : w = u ∨ w = v := by
  exact ucf_two hs hu hv huv hw

/-- In a two-element finset `s` (`hs : s.card = 2`), every member `x` has a partner: some `y ∈ s` with `y ≠ x`. This is the existence form of `supUnique_two`, obtained from `ucf_two_partner`. -/
theorem supUnique_partner {s : Finset P} (hs : s.card = 2) {x : P} (hx : x ∈ s) :
    ∃ y ∈ s, y ≠ x :=
  ucf_two_partner hs hx

/-- Counting: every point of `S` lies on a marked edge (`n/2` disjoint edges, two points each). -/
theorem supUnique_cover {S : Finset P} {o : P} {ρ φ : ℝ} {m : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) {x : P} (hx : x ∈ S) :
    ∃ a, x ∈ supEdge o ρ φ S.card (2 * a + m) := by
  classical
  obtain ⟨hρ, hev, hE⟩ := h
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp hev
  have hsub : (Finset.range (S.card / 2)).biUnion
      (fun a => S.filter fun p => p ∈ supEdge o ρ φ S.card (2 * a + m)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      obtain ⟨_, _, hp, _⟩ := hp
      exact hp
    · rw [Finset.card_biUnion]
      · have h2 : ∀ a ∈ Finset.range (S.card / 2),
            (S.filter fun p => p ∈ supEdge o ρ φ S.card (2 * a + m)).card = 2 := by
          intro a _
          exact (hE a).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        refine Finset.disjoint_left.2 fun p hpa hpb => ?_
        simp only [Finset.mem_filter] at hpa hpb
        have e := supUnique_idx o φ (by omega) he2 hρ (k := 2 * a + m) (l := 2 * b + m)
          (by omega) hpa.2 hpb.2
        rcases Nat.lt_or_gt_of_ne hab with h' | h'
        · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * a + m ≤ 2 * b + m)).1 e.symm
          have := Nat.le_of_dvd (by omega) hd
          omega
        · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * b + m ≤ 2 * a + m)).1 e
          have := Nat.le_of_dvd (by omega) hd
          omega
  rw [← hsub] at hx
  simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
  obtain ⟨a, -, -, ha⟩ := hx
  exact ⟨a, ha⟩

/-- `cos((i-1)δ) - cos(iδ) ≥ 1 - cos δ` for `δ = π/N` and `1 ≤ i ≤ N`. -/
theorem supUnique_cos_gap {N δ i : ℝ} (hN : 0 < N) (hδ : δ = Real.pi / N) (hi1 : 1 ≤ i)
    (hiN : i ≤ N) : 1 - Real.cos δ ≤ Real.cos ((i - 1) * δ) - Real.cos (i * δ) := by
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos Real.pi_pos hN
  have hNδ : N * δ = Real.pi := by rw [hδ]; field_simp
  have hδπ : δ ≤ Real.pi := by nlinarith
  have e1 : Real.cos ((i - 1) * δ) - Real.cos (i * δ) =
      2 * Real.sin ((i - 1 / 2) * δ) * Real.sin (δ / 2) := by
    rw [Real.cos_sub_cos, show ((i - 1) * δ + i * δ) / 2 = (i - 1 / 2) * δ by ring,
      show ((i - 1) * δ - i * δ) / 2 = -(δ / 2) by ring, Real.sin_neg]
    ring
  have e2 : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at h2
    linear_combination -h2 - 2 * Real.sin_sq_add_cos_sq (δ / 2)
  have hs0 : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hlo : δ / 2 ≤ (i - 1 / 2) * δ := by nlinarith
  have hhi : (i - 1 / 2) * δ ≤ Real.pi - δ / 2 := by nlinarith
  have key : Real.sin (δ / 2) ≤ Real.sin ((i - 1 / 2) * δ) := by
    by_cases hx : (i - 1 / 2) * δ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hlo
    · have hx' := not_le.1 hx
      rw [← Real.sin_pi_sub ((i - 1 / 2) * δ)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left key hs0]

/-- The inner product of two chords from the circle point `supPt o ρ C` to the circle points `supPt o ρ A` and `supPt o ρ B`, all on the circle with centre `o` and radius `ρ`, is `ρ ^ 2 * (Real.cos (A - B) - Real.cos (A - C) - Real.cos (B - C) + 1)`. No hypothesis on `A`, `B` or `C` is needed; the formula is pure trigonometry. -/
theorem supUnique_inner_cpt (o : P) (ρ A B C : ℝ) :
    inner ℝ (supPt o ρ A - supPt o ρ C) (supPt o ρ B - supPt o ρ C) =
      ρ ^ 2 * (Real.cos (A - B) - Real.cos (A - C) - Real.cos (B - C) + 1) := by
  rw [Real.cos_sub A B, Real.cos_sub A C, Real.cos_sub B C]
  simp [supPt, PiLp.inner_apply, Fin.sum_univ_two]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq C

/-- Vector form of Observation 5.2.6: `x, y` on the segment `AB`, `z` on a segment beyond the
vertex `C` adjacent to `B`; then `|xy| ≤ |xz|`, with equality only for `x = B, y = A, z = C`. -/
theorem supUnique_g0 {A B C X Y x y z : P} (hAB : ‖A - B‖ = ‖C - B‖) (hBC : 0 < ‖C - B‖)
    (hpos : 0 < inner ℝ (B - A) (C - B))
    (hX : ‖C - B‖ ^ 2 ≤ inner ℝ (X - B) (C - B)) (hY : ‖C - B‖ ^ 2 ≤ inner ℝ (Y - B) (C - B))
    (hx : x ∈ segment ℝ A B) (hy : y ∈ segment ℝ A B) (hz : z ∈ segment ℝ X Y) :
    dist x y ≤ dist x z ∧ (dist x y = dist x z → x = B ∧ y = A ∧ z = C) := by
  obtain ⟨a1, b1, ha1, hb1, hab1, rfl⟩ := hx
  obtain ⟨a2, b2, ha2, hb2, hab2, rfl⟩ := hy
  obtain ⟨a3, b3, ha3, hb3, hab3, rfl⟩ := hz
  obtain rfl : b1 = 1 - a1 := by linarith
  obtain rfl : b2 = 1 - a2 := by linarith
  obtain rfl : b3 = 1 - a3 := by linarith
  have exy : a1 • A + (1 - a1) • B - (a2 • A + (1 - a2) • B) = (a1 - a2) • (A - B) := by
    module
  have ezx : a3 • X + (1 - a3) • Y - (a1 • A + (1 - a1) • B) =
      a3 • (X - B) + (1 - a3) • (Y - B) + a1 • (B - A) := by
    module
  have hdxy : dist (a1 • A + (1 - a1) • B) (a2 • A + (1 - a2) • B) = |a1 - a2| * ‖C - B‖ := by
    rw [dist_eq_norm, exy, norm_smul, Real.norm_eq_abs, hAB]
  have hdxz : dist (a1 • A + (1 - a1) • B) (a3 • X + (1 - a3) • Y) =
      ‖a3 • X + (1 - a3) • Y - (a1 • A + (1 - a1) • B)‖ := by
    rw [dist_comm, dist_eq_norm]
  have hin : inner ℝ (a3 • X + (1 - a3) • Y - (a1 • A + (1 - a1) • B)) (C - B) =
      a3 * inner ℝ (X - B) (C - B) + (1 - a3) * inner ℝ (Y - B) (C - B) +
        a1 * inner ℝ (B - A) (C - B) := by
    rw [ezx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  set Z := a3 • X + (1 - a3) • Y - (a1 • A + (1 - a1) • B) with hZ
  set s := ‖C - B‖ with hs
  have hlow : s ^ 2 + a1 * inner ℝ (B - A) (C - B) ≤ inner ℝ Z (C - B) := by
    rw [hin]
    nlinarith [mul_le_mul_of_nonneg_left hX ha3, mul_le_mul_of_nonneg_left hY hb3]
  have hup : inner ℝ Z (C - B) ≤ ‖Z‖ * s := real_inner_le_norm Z (C - B)
  have hk : 0 ≤ a1 * inner ℝ (B - A) (C - B) := mul_nonneg ha1 hpos.le
  have hZs : s ≤ ‖Z‖ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hBC]
  have habs : |a1 - a2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine ⟨?_, fun heq => ?_⟩
  · rw [hdxy, hdxz]
    nlinarith [mul_le_mul_of_nonneg_right habs hBC.le]
  · rw [hdxy, hdxz] at heq
    have hZ1 : ‖Z‖ = s := by nlinarith [mul_le_mul_of_nonneg_right habs hBC.le]
    have ha10 : a1 = 0 := by
      rw [hZ1] at hup
      have h3 : a1 * inner ℝ (B - A) (C - B) ≤ 0 := by nlinarith
      have h4 : a1 ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos hc hpos]
      linarith
    have habs1 : |a1 - a2| = 1 := by
      have : |a1 - a2| * s = 1 * s := by rw [heq, hZ1, one_mul]
      exact mul_right_cancel₀ hBC.ne' this
    have ha21 : a2 = 1 := by
      rw [ha10, zero_sub, abs_neg, abs_of_nonneg ha2] at habs1
      exact habs1
    have hinner : inner ℝ Z (C - B) = s ^ 2 := by
      rw [hZ1, ha10] at *
      nlinarith
    have hZw : Z = C - B := by
      have h0 : ‖Z - (C - B)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hZ1, hinner, ← hs]
        ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
    refine ⟨by rw [ha10]; simp, by rw [ha21]; simp, ?_⟩
    calc a3 • X + (1 - a3) • Y = Z + (a1 • A + (1 - a1) • B) := by rw [hZ]; abel
      _ = C := by rw [hZw, ha10]; simp

/-- Observation 5.2.6 in angle form on a circle. -/
theorem supUnique_gr (o : P) {ρ : ℝ} (hρ : 0 < ρ) {tA tB tC tP tQ c : ℝ}
    (h1 : Real.cos (tA - tB) = c) (h2 : Real.cos (tC - tB) = c)
    (h3 : Real.cos (tA - tC) = 2 * c ^ 2 - 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hP : 1 - c ≤ Real.cos (tP - tC) - Real.cos (tP - tB))
    (hQ : 1 - c ≤ Real.cos (tQ - tC) - Real.cos (tQ - tB)) {x y z : P}
    (hx : x ∈ segment ℝ (supPt o ρ tA) (supPt o ρ tB))
    (hy : y ∈ segment ℝ (supPt o ρ tA) (supPt o ρ tB))
    (hz : z ∈ segment ℝ (supPt o ρ tP) (supPt o ρ tQ)) :
    dist x y ≤ dist x z ∧
      (dist x y = dist x z → x = supPt o ρ tB ∧ y = supPt o ρ tA ∧ z = supPt o ρ tC) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have iC : ‖supPt o ρ tC - supPt o ρ tB‖ ^ 2 = ρ ^ 2 * (2 - 2 * c) := by
    rw [← real_inner_self_eq_norm_sq, supUnique_inner_cpt, sub_self, Real.cos_zero, h2]; ring
  have iA : ‖supPt o ρ tA - supPt o ρ tB‖ ^ 2 = ρ ^ 2 * (2 - 2 * c) := by
    rw [← real_inner_self_eq_norm_sq, supUnique_inner_cpt, sub_self, Real.cos_zero, h1]; ring
  have hpos2 : 0 < ρ ^ 2 * (2 - 2 * c) := mul_pos hρ2 (by linarith)
  refine supUnique_g0 ?_ ?_ ?_ ?_ ?_ hx hy hz
  · exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (iA.trans iC.symm)
  · rcases (norm_nonneg (supPt o ρ tC - supPt o ρ tB)).lt_or_eq with h | h
    · exact h
    · rw [← h] at iC; nlinarith
  · have e : supPt o ρ tB - supPt o ρ tA = -(supPt o ρ tA - supPt o ρ tB) := (neg_sub _ _).symm
    rw [e, inner_neg_left, supUnique_inner_cpt, h3, h1, h2]
    nlinarith [mul_pos hρ2 (mul_pos hc0 (sub_pos.2 hc1))]
  · rw [iC, supUnique_inner_cpt, h2]; nlinarith [mul_le_mul_of_nonneg_left hP hρ2.le]
  · rw [iC, supUnique_inner_cpt, h2]; nlinarith [mul_le_mul_of_nonneg_left hQ hρ2.le]

/-- Angle subtraction for vertices of the regular `n`-gon: the vertex angles `φ + 2 * Real.pi * (a : ℝ) / n` and `φ + 2 * Real.pi * (b : ℝ) / n` differ by `((a : ℝ) - b) * (2 * Real.pi / n)`, one central angle `2 * Real.pi / n` per step in the index. -/
theorem supUnique_ang (φ : ℝ) (n a b : ℕ) :
    (φ + 2 * Real.pi * (a : ℝ) / n) - (φ + 2 * Real.pi * (b : ℝ) / n) =
      ((a : ℝ) - b) * (2 * Real.pi / n) := by ring

/-- Observation 5.2.6 for a regular polygon with an even number `n ≥ 6` of vertices: two points
`x, y` of edge `k` and a point `z` of another edge of the same parity satisfy `|xy| ≤ |xz|`;
equality forces `x, y` to be the endpoints of edge `k` and `z` the next vertex after `x`. -/
theorem supUnique_dist (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 6 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hkl : l % n ≠ k % n) (hpar : l % 2 = k % 2) {x y z : P}
    (hx : x ∈ supEdge o ρ φ n k) (hy : y ∈ supEdge o ρ φ n k) (hz : z ∈ supEdge o ρ φ n l) :
    dist x y ≤ dist x z ∧ (dist x y = dist x z →
      (x = polyVertex o ρ φ n (k + 1) ∧ y = polyVertex o ρ φ n k ∧
          z = polyVertex o ρ φ n (k + 2)) ∨
        (x = polyVertex o ρ φ n k ∧ y = polyVertex o ρ φ n (k + 1) ∧
          z = polyVertex o ρ φ n (k + n - 1))) := by
  have hn0 : 0 < n := by omega
  have hkn := Nat.mod_lt k hn0
  have hln := Nat.mod_lt l hn0
  have hl2 : l % n % 2 = l % 2 := Nat.mod_mod_of_dvd l he2
  have hk2 : k % n % 2 = k % 2 := Nat.mod_mod_of_dvd k he2
  obtain ⟨d, hd2, hdn, hdl⟩ : ∃ d, 2 ≤ d ∧ d + 2 ≤ n ∧ (k + d) % n = l % n := by
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    · refine ⟨n + l % n - k % n, by omega, by omega, ?_⟩
      rw [← Nat.mod_add_mod, show k % n + (n + l % n - k % n) = n + l % n by omega,
        Nat.add_mod_left, Nat.mod_mod]
    · refine ⟨l % n - k % n, by omega, by omega, ?_⟩
      rw [← Nat.mod_add_mod, show k % n + (l % n - k % n) = l % n by omega, Nat.mod_mod]
  have hz' : z ∈ supEdge o ρ φ n (k + d) := by rwa [supUnique_edge_mod o ρ φ hn0 hdl]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hdnR : (d : ℝ) + 2 ≤ n := by exact_mod_cast hdn
  have hδ0 : 0 < 2 * Real.pi / n := by positivity
  have hδ3 : 2 * Real.pi / n ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hnR (by norm_num)]; nlinarith [Real.pi_pos]
  have hc0 : 0 < Real.cos (2 * Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc1 : Real.cos (2 * Real.pi / n) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hδ0
    rwa [Real.cos_zero] at this
  have hR : ∀ i : ℝ, 1 ≤ i → 2 * i ≤ n →
      1 - Real.cos (2 * Real.pi / n) ≤
        Real.cos ((i - 1) * (2 * Real.pi / n)) - Real.cos (i * (2 * Real.pi / n)) := by
    intro i hi1 hi2
    exact supUnique_cos_gap (N := (n : ℝ) / 2) (by positivity) (by field_simp) hi1 (by linarith)
  rcases le_or_gt (2 * d) n with hdr | hdr
  · have hdrR : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdr
    obtain ⟨hle, heq⟩ := supUnique_gr o hρ (c := Real.cos (2 * Real.pi / n))
      (tA := φ + 2 * Real.pi * (k : ℝ) / n) (tB := φ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n)
      (tC := φ + 2 * Real.pi * ((k + 2 : ℕ) : ℝ) / n)
      (tP := φ + 2 * Real.pi * ((k + d : ℕ) : ℝ) / n)
      (tQ := φ + 2 * Real.pi * ((k + d + 1 : ℕ) : ℝ) / n)
      (by rw [supUnique_ang, show ((k : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = -1 by push_cast; ring,
            neg_one_mul, Real.cos_neg])
      (by rw [supUnique_ang, show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
            one_mul])
      (by rw [supUnique_ang, show ((k : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) = -2 by push_cast; ring,
            neg_mul, Real.cos_neg, Real.cos_two_mul])
      hc0 hc1
      (by rw [supUnique_ang, supUnique_ang,
            show ((k + d : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) = ((d : ℝ) - 1) - 1 by push_cast; ring,
            show ((k + d : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 by push_cast; ring]
          exact hR _ (by linarith) (by linarith))
      (by rw [supUnique_ang, supUnique_ang,
            show ((k + d + 1 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) = (d : ℝ) - 1 by push_cast; ring,
            show ((k + d + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring]
          exact hR _ (by linarith) (by linarith))
      hx hy hz'
    exact ⟨hle, fun h => Or.inl (heq h)⟩
  · have hdrR : (n : ℝ) < 2 * d := by exact_mod_cast hdr
    have hcs : ((k + n - 1 : ℕ) : ℝ) = (k : ℝ) + n - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hVkn : polyVertex o ρ φ n (k + n) = polyVertex o ρ φ n k := by
      rw [polyVertex_mod o ρ φ hn0 (k + n), Nat.add_mod_right, ← polyVertex_mod o ρ φ hn0 k]
    have hx2 : x ∈ segment ℝ (polyVertex o ρ φ n (k + 1)) (polyVertex o ρ φ n (k + n)) := by
      rw [hVkn, segment_symm]; exact hx
    have hy2 : y ∈ segment ℝ (polyVertex o ρ φ n (k + 1)) (polyVertex o ρ φ n (k + n)) := by
      rw [hVkn, segment_symm]; exact hy
    obtain ⟨hle, heq⟩ := supUnique_gr o hρ (c := Real.cos (2 * Real.pi / n))
      (tA := φ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n)
      (tB := φ + 2 * Real.pi * ((k + n : ℕ) : ℝ) / n)
      (tC := φ + 2 * Real.pi * ((k + n - 1 : ℕ) : ℝ) / n)
      (tP := φ + 2 * Real.pi * ((k + d : ℕ) : ℝ) / n)
      (tQ := φ + 2 * Real.pi * ((k + d + 1 : ℕ) : ℝ) / n)
      (by rw [supUnique_ang, show (((k + 1 : ℕ) : ℝ) - ((k + n : ℕ) : ℝ)) * (2 * Real.pi / n) =
              2 * Real.pi / n - 2 * Real.pi by push_cast; field_simp; ring,
            Real.cos_sub_two_pi])
      (by rw [supUnique_ang, show (((k + n - 1 : ℕ) : ℝ) - ((k + n : ℕ) : ℝ)) =
              -1 by rw [hcs]; push_cast; ring, neg_one_mul, Real.cos_neg])
      (by rw [supUnique_ang, show (((k + 1 : ℕ) : ℝ) - ((k + n - 1 : ℕ) : ℝ)) * (2 * Real.pi / n) =
              2 * (2 * Real.pi / n) - 2 * Real.pi by rw [hcs]; push_cast; field_simp; ring,
            Real.cos_sub_two_pi, Real.cos_two_mul])
      hc0 hc1
      (by rw [supUnique_ang, supUnique_ang,
            show (((k + d : ℕ) : ℝ) - ((k + n - 1 : ℕ) : ℝ)) * (2 * Real.pi / n) =
              -((((n : ℝ) - d) - 1) * (2 * Real.pi / n)) by rw [hcs]; push_cast; ring,
            show (((k + d : ℕ) : ℝ) - ((k + n : ℕ) : ℝ)) * (2 * Real.pi / n) =
              -(((n : ℝ) - d) * (2 * Real.pi / n)) by push_cast; ring,
            Real.cos_neg, Real.cos_neg]
          exact hR _ (by linarith) (by linarith))
      (by rw [supUnique_ang, supUnique_ang,
            show (((k + d + 1 : ℕ) : ℝ) - ((k + n - 1 : ℕ) : ℝ)) * (2 * Real.pi / n) =
              -((((n : ℝ) - d - 1) - 1) * (2 * Real.pi / n)) by rw [hcs]; push_cast; ring,
            show (((k + d + 1 : ℕ) : ℝ) - ((k + n : ℕ) : ℝ)) * (2 * Real.pi / n) =
              -(((n : ℝ) - d - 1) * (2 * Real.pi / n)) by push_cast; ring,
            Real.cos_neg, Real.cos_neg]
          exact hR _ (by linarith) (by linarith))
      hx2 hy2 hz'
    refine ⟨hle, fun h => Or.inr ?_⟩
    obtain ⟨e1, e2, e3⟩ := heq h
    exact ⟨e1.trans hVkn, e2, e3⟩

/-- `x` has a companion `y` in the second polygon that is not on its edge of the first. -/
abbrev SupBad (S : Finset P) (o : P) (ρ φ : ℝ) (m : ℕ) (o' : P) (ρ' φ' : ℝ) (m' : ℕ)
    (x : P) : Prop :=
  x ∈ S ∧ ∃ y ∈ S, y ≠ x ∧ ∃ j', x ∈ supEdge o' ρ' φ' S.card (2 * j' + m') ∧
    y ∈ supEdge o' ρ' φ' S.card (2 * j' + m') ∧
    ∀ a, x ∈ supEdge o ρ φ S.card (2 * a + m) → y ∉ supEdge o ρ φ S.card (2 * a + m)

/-- First step of the companion-disagreement argument. `h` and `h'` say `S` is marked-supporting for the polygons `(o, ρ, φ, m)` and `(o', ρ', φ', m')` with `6 ≤ S.card`; `x` and `y` are distinct points of `S` lying together on the `j'`-th marked edge `2 * j' + m'` of the second polygon, while `x` lies on the `a`-th marked edge `2 * a + m` of the first and `y` does not (`hya`). Then the nearest-companion estimates in both polygons force one of two configurations: either `x` is the second vertex of that first-polygon edge, `y` is the next vertex, and the first vertex lies in `S`; or `x` is the first vertex and the second vertex lies in `S`. -/
theorem supUnique_a1 {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) (h' : IsMarkedSupporting S o' ρ' φ' m')
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hxy : y ≠ x) {j' a : ℕ}
    (hx' : x ∈ supEdge o' ρ' φ' S.card (2 * j' + m'))
    (hy' : y ∈ supEdge o' ρ' φ' S.card (2 * j' + m'))
    (hxa : x ∈ supEdge o ρ φ S.card (2 * a + m)) (hya : y ∉ supEdge o ρ φ S.card (2 * a + m)) :
    (x = polyVertex o ρ φ S.card (2 * a + m + 1) ∧ y = polyVertex o ρ φ S.card (2 * a + m + 2) ∧
        polyVertex o ρ φ S.card (2 * a + m) ∈ S) ∨
      (x = polyVertex o ρ φ S.card (2 * a + m) ∧ polyVertex o ρ φ S.card (2 * a + m + 1) ∈ S) := by
  classical
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp h.2.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨x1, hx1, hx1x⟩ := supUnique_partner (h.2.2 a).1 (Finset.mem_filter.2 ⟨hx, hxa⟩)
  rw [Finset.mem_filter] at hx1
  obtain ⟨b, hb⟩ := supUnique_cover hn h hy
  have hba : (2 * b + m) % S.card ≠ (2 * a + m) % S.card := by
    intro e
    apply hya
    rw [← supUnique_edge_mod o ρ φ hn0 e]
    exact hb
  obtain ⟨d1, d1eq⟩ := supUnique_dist o φ hn he2 h.1 hba (by omega) hxa hx1.2 hb
  obtain ⟨c, hc⟩ := supUnique_cover hn h' hx1.1
  have hcj : (2 * c + m') % S.card ≠ (2 * j' + m') % S.card := by
    intro e
    have hx1' : x1 ∈ supEdge o' ρ' φ' S.card (2 * j' + m') := by
      rw [← supUnique_edge_mod o' ρ' φ' hn0 e]; exact hc
    rcases supUnique_two (h'.2.2 j').1 (Finset.mem_filter.2 ⟨hx, hx'⟩)
        (Finset.mem_filter.2 ⟨hy, hy'⟩) hxy.symm (Finset.mem_filter.2 ⟨hx1.1, hx1'⟩) with e' | e'
    · exact hx1x e'
    · exact hya (e' ▸ hx1.2)
  obtain ⟨d2, -⟩ := supUnique_dist o' φ' hn he2 h'.1 hcj (by omega) hx' hy' hc
  rcases d1eq (le_antisymm d1 d2) with ⟨e1, e2, e3⟩ | ⟨e1, e2, -⟩
  · exact Or.inl ⟨e1, e3, e2 ▸ hx1.1⟩
  · exact Or.inr ⟨e1, e2 ▸ hx1.1⟩

/-- `SupBad` propagates to the companion `x1` of `x` on the same first-polygon edge. If `hbad` says `x` is `SupBad` (its second-polygon companion is not on `x`'s first-polygon edge), `h` and `h'` are the marked-supporting hypotheses for the two polygons with `6 ≤ S.card`, `x ∈` the `a`-th marked edge `2 * a + m` of the first polygon, `x1 ∈ S` lies on the same edge, and `x1 ≠ x`, then `x1` is also `SupBad`. -/
theorem supUnique_a3 {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) (h' : IsMarkedSupporting S o' ρ' φ' m') {x x1 : P}
    (hbad : SupBad S o ρ φ m o' ρ' φ' m' x) {a : ℕ}
    (hxa : x ∈ supEdge o ρ φ S.card (2 * a + m)) (hx1 : x1 ∈ S)
    (hx1a : x1 ∈ supEdge o ρ φ S.card (2 * a + m)) (hx1x : x1 ≠ x) :
    SupBad S o ρ φ m o' ρ' φ' m' x1 := by
  classical
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp h.2.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨hx, y, hy, hyx, j', hx', hy', hall⟩ := hbad
  have hya := hall a hxa
  obtain ⟨c, hc⟩ := supUnique_cover hn h' hx1
  obtain ⟨z, hz, hzx1⟩ := supUnique_partner (h'.2.2 c).1 (Finset.mem_filter.2 ⟨hx1, hc⟩)
  rw [Finset.mem_filter] at hz
  refine ⟨hx1, z, hz.1, hzx1, c, hc, hz.2, fun a' hx1a' hza' => ?_⟩
  have e1 := supUnique_idx o φ (by omega) he2 h.1 (k := 2 * a + m) (l := 2 * a' + m) (by omega)
    hx1a hx1a'
  have hzK : z ∈ supEdge o ρ φ S.card (2 * a + m) := by
    rw [← supUnique_edge_mod o ρ φ hn0 e1]; exact hza'
  rcases supUnique_two (h.2.2 a).1 (Finset.mem_filter.2 ⟨hx, hxa⟩)
      (Finset.mem_filter.2 ⟨hx1, hx1a⟩) hx1x.symm (Finset.mem_filter.2 ⟨hz.1, hzK⟩) with e | e
  · have hxc : x ∈ supEdge o' ρ' φ' S.card (2 * c + m') := e ▸ hz.2
    have e2 := supUnique_idx o' φ' (by omega) he2 h'.1 (k := 2 * j' + m') (l := 2 * c + m')
      (by omega) hx' hxc
    have hx1j : x1 ∈ supEdge o' ρ' φ' S.card (2 * j' + m') := by
      rw [← supUnique_edge_mod o' ρ' φ' hn0 e2]; exact hc
    rcases supUnique_two (h'.2.2 j').1 (Finset.mem_filter.2 ⟨hx, hx'⟩)
        (Finset.mem_filter.2 ⟨hy, hy'⟩) hyx.symm (Finset.mem_filter.2 ⟨hx1, hx1j⟩) with e' | e'
    · exact hx1x e'
    · exact hya (e' ▸ hx1a)
  · exact hzx1 e

/-- One induction step for a `SupBad` point. Given `6 ≤ S.card`, marked-supporting hypotheses `h` and `h'` for the polygons `(o, ρ, φ, m)` and `(o', ρ', φ', m')`, `hbad : SupBad … x`, and `x ∈ supEdge o ρ φ S.card (2 * a + m)`, both endpoints `polyVertex o ρ φ S.card (2 * a + m)` and `polyVertex o ρ φ S.card (2 * a + m + 1)` of that edge lie in `S`, and `SupBad` holds for the starting vertex of the next marked edge, `polyVertex o ρ φ S.card (2 * (a + 1) + m)`. -/
theorem supUnique_step {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) (h' : IsMarkedSupporting S o' ρ' φ' m') {x : P}
    (hbad : SupBad S o ρ φ m o' ρ' φ' m' x) {a : ℕ}
    (hxa : x ∈ supEdge o ρ φ S.card (2 * a + m)) :
    polyVertex o ρ φ S.card (2 * a + m) ∈ S ∧ polyVertex o ρ φ S.card (2 * a + m + 1) ∈ S ∧
      SupBad S o ρ φ m o' ρ' φ' m' (polyVertex o ρ φ S.card (2 * (a + 1) + m)) := by
  have hV1 : polyVertex o ρ φ S.card (2 * a + m + 1) ∈ supEdge o ρ φ S.card (2 * a + m) :=
    right_mem_segment ℝ _ _
  have hne : polyVertex o ρ φ S.card (2 * a + m) ≠ polyVertex o ρ φ S.card (2 * a + m + 1) :=
    polyVertex_succ_ne o φ (by omega) h.1 _
  obtain ⟨hx, y, hy, hyx, j', hx', hy', hall⟩ := hbad
  have key : polyVertex o ρ φ S.card (2 * a + m) ∈ S ∧
      SupBad S o ρ φ m o' ρ' φ' m' (polyVertex o ρ φ S.card (2 * a + m + 1)) := by
    rcases supUnique_a1 hn h h' hx hy hyx hx' hy' hxa (hall a hxa) with ⟨e1, -, e3⟩ | ⟨e1, e2⟩
    · refine ⟨e3, ?_⟩
      rw [← e1]
      exact ⟨hx, y, hy, hyx, j', hx', hy', hall⟩
    · refine ⟨e1 ▸ hx, supUnique_a3 hn h h' ⟨hx, y, hy, hyx, j', hx', hy', hall⟩ hxa e2 hV1 ?_⟩
      rw [e1]
      exact hne.symm
  obtain ⟨hV0S, hbad1⟩ := key
  obtain ⟨hx1S, y2, hy2, hy2x, j2, hx2', hy2', hall2⟩ := hbad1
  rcases supUnique_a1 hn h h' hx1S hy2 hy2x hx2' hy2' hV1 (hall2 a hV1) with ⟨-, e2, -⟩ | ⟨e1, -⟩
  · refine ⟨hV0S, hx1S, ?_⟩
    rw [show 2 * (a + 1) + m = 2 * a + m + 2 by ring, ← e2]
    exact ⟨hy2, _, hx1S, hy2x.symm, j2, hy2', hx2', fun a' h1 h2 => hall2 a' h2 h1⟩
  · exact absurd e1.symm hne

/-- If every vertex of the polygon `(o, ρ, φ)` with `S.card` vertices lies in `S` (`hall`), and `S` is marked-supporting for it (`h`) with `6 ≤ S.card`, then `S` is exactly the vertex set: `IsRegular S`. The counting lemma `supUnique_cover` puts each point of `S` on a marked edge, and each such edge holds exactly its two endpoints. -/
theorem supUnique_regular {S : Finset P} {o : P} {ρ φ : ℝ} {m : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) (hall : ∀ i, polyVertex o ρ φ S.card i ∈ S) :
    IsRegular S := by
  classical
  have hn0 : 0 < S.card := by omega
  refine ⟨o, ρ, φ, h.1, ?_⟩
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := supUnique_cover hn h hx
    rcases supUnique_two (h.2.2 a).1
        (Finset.mem_filter.2 ⟨hall (2 * a + m), left_mem_segment ℝ _ _⟩)
        (Finset.mem_filter.2 ⟨hall (2 * a + m + 1), right_mem_segment ℝ _ _⟩)
        (polyVertex_succ_ne o φ (by omega) h.1 _) (Finset.mem_filter.2 ⟨hx, ha⟩) with e | e
    · exact ⟨(2 * a + m) % S.card, Finset.mem_range.2 (Nat.mod_lt _ hn0),
        by rw [← polyVertex_mod o ρ φ hn0, e]⟩
    · exact ⟨(2 * a + m + 1) % S.card, Finset.mem_range.2 (Nat.mod_lt _ hn0),
        by rw [← polyVertex_mod o ρ φ hn0, e]⟩
  · rintro ⟨i, -, rfl⟩
    exact hall i

/-- A single `SupBad` vertex propagates to all vertices. If `h` and `h'` are marked-supporting hypotheses for the two polygons with `6 ≤ S.card` and `SupBad` holds at `polyVertex o ρ φ S.card (2 * a + m)`, then, stepping forward with `supUnique_step` and shifting indices by a multiple of `S.card`, every `polyVertex o ρ φ S.card i` lies in `S`. -/
theorem supUnique_allv {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) (h' : IsMarkedSupporting S o' ρ' φ' m') {a : ℕ}
    (hbad : SupBad S o ρ φ m o' ρ' φ' m' (polyVertex o ρ φ S.card (2 * a + m))) :
    ∀ i, polyVertex o ρ φ S.card i ∈ S := by
  have hn0 : 0 < S.card := by omega
  have hb : ∀ t, SupBad S o ρ φ m o' ρ' φ' m' (polyVertex o ρ φ S.card (2 * (a + t) + m)) := by
    intro t
    induction t with
    | zero => rw [Nat.add_zero]; exact hbad
    | succ t ih =>
      have := (supUnique_step hn h h' ih (left_mem_segment ℝ _ _)).2.2
      rw [show a + (t + 1) = a + t + 1 by omega]
      exact this
  intro i
  obtain ⟨N, hN⟩ : ∃ N, N = S.card * (2 * a + m + 1) := ⟨_, rfl⟩
  have hNge : 2 * a + m + 1 ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hn0
  have hi : polyVertex o ρ φ S.card i = polyVertex o ρ φ S.card (i + N) := by
    rw [polyVertex_mod o ρ φ hn0 i, polyVertex_mod o ρ φ hn0 (i + N), hN,
      Nat.add_mul_mod_self_left]
  rw [hi]
  obtain ⟨t, r, hr, hit⟩ : ∃ t r, r < 2 ∧ i + N = 2 * (a + t) + m + r :=
    ⟨(i + N - (2 * a + m)) / 2, (i + N - (2 * a + m)) % 2, by omega, by omega⟩
  rw [hit]
  obtain ⟨h1, h2, -⟩ := supUnique_step hn h h' (hb t) (left_mem_segment ℝ _ _)
  interval_cases r
  · simpa using h1
  · exact h2

/-- Companions in the second polygon are companions in the first, unless `S` is Regular. -/
theorem supUnique_stepA {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (hn : 6 ≤ S.card)
    (hreg : ¬ IsRegular S) (h : IsMarkedSupporting S o ρ φ m)
    (h' : IsMarkedSupporting S o' ρ' φ' m') (j' : ℕ) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ supEdge o' ρ' φ' S.card (2 * j' + m') ∧
      y ∈ supEdge o' ρ' φ' S.card (2 * j' + m') ∧
      ∃ a, x ∈ supEdge o ρ φ S.card (2 * a + m) ∧ y ∈ supEdge o ρ φ S.card (2 * a + m) := by
  classical
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp h.2.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.1 (h'.2.2 j').1
  have hx : x ∈ ({x, y} : Finset P) := by simp
  have hy : y ∈ ({x, y} : Finset P) := by simp
  rw [← hxyeq, Finset.mem_filter] at hx hy
  obtain ⟨a, ha⟩ := supUnique_cover hn h hx.1
  by_cases hya : y ∈ supEdge o ρ φ S.card (2 * a + m)
  · exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2, a, ha, hya⟩
  · exfalso
    apply hreg
    have hbad : SupBad S o ρ φ m o' ρ' φ' m' x :=
      ⟨hx.1, y, hy.1, hxy.symm, j', hx.2, hy.2, fun a' hxa' hya' => hya (by
        have e := supUnique_idx o φ (by omega) he2 h.1 (k := 2 * a + m) (l := 2 * a' + m)
          (by omega) ha hxa'
        rw [← supUnique_edge_mod o ρ φ hn0 e]; exact hya')⟩
    exact supUnique_regular hn h (supUnique_allv hn h h' (supUnique_step hn h h' hbad ha).2.2)

/-- Two unit vectors orthogonal to the same nonzero vector are equal or opposite. -/
theorem supUnique_par {α α' : ℝ} {v : P} (hv0 : v ≠ 0)
    (hv : inner ℝ v (!₂[Real.cos α, Real.sin α] : P) = 0)
    (hv' : inner ℝ v (!₂[Real.cos α', Real.sin α'] : P) = 0) :
    (!₂[Real.cos α', Real.sin α'] : P) = !₂[Real.cos α, Real.sin α] ∨
      (!₂[Real.cos α', Real.sin α'] : P) = -!₂[Real.cos α, Real.sin α] := by
  simp [PiLp.inner_apply, Fin.sum_univ_two] at hv hv'
  have hvc : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv0
    ext i
    fin_cases i <;> simp [hc.1, hc.2]
  have hu := Real.cos_sq_add_sin_sq α
  have hu' := Real.cos_sq_add_sin_sq α'
  have hcr : Real.cos α * Real.sin α' - Real.sin α * Real.cos α' = 0 := by
    have e1 : v.ofLp 0 * (Real.cos α * Real.sin α' - Real.sin α * Real.cos α') = 0 := by
      linear_combination Real.sin α' * hv - Real.sin α * hv'
    have e2 : v.ofLp 1 * (Real.cos α * Real.sin α' - Real.sin α * Real.cos α') = 0 := by
      linear_combination Real.cos α * hv' - Real.cos α' * hv
    rcases hvc with h0 | h0
    · exact (mul_eq_zero.1 e1).resolve_left h0
    · exact (mul_eq_zero.1 e2).resolve_left h0
  have hc' : Real.cos α' = (Real.cos α * Real.cos α' + Real.sin α * Real.sin α') * Real.cos α := by
    linear_combination (-Real.cos α') * hu - Real.sin α * hcr
  have hs' : Real.sin α' = (Real.cos α * Real.cos α' + Real.sin α * Real.sin α') * Real.sin α := by
    linear_combination (-Real.sin α') * hu + Real.cos α * hcr
  have ht : ((Real.cos α * Real.cos α' + Real.sin α * Real.sin α') - 1) *
      ((Real.cos α * Real.cos α' + Real.sin α * Real.sin α') + 1) = 0 := by
    linear_combination hu' - (Real.cos α' + (Real.cos α * Real.cos α' + Real.sin α * Real.sin α') *
      Real.cos α) * hc' - (Real.sin α' + (Real.cos α * Real.cos α' + Real.sin α * Real.sin α') *
      Real.sin α) * hs' - (Real.cos α * Real.cos α' + Real.sin α * Real.sin α') ^ 2 * hu
  rcases mul_eq_zero.1 ht with h1 | h1
  · left
    have e1 : Real.cos α' = Real.cos α := by linear_combination hc' + Real.cos α * h1
    have e2 : Real.sin α' = Real.sin α := by linear_combination hs' + Real.sin α * h1
    rw [e1, e2]
  · right
    have e1 : Real.cos α' = -Real.cos α := by linear_combination hc' + Real.cos α * h1
    have e2 : Real.sin α' = -Real.sin α := by linear_combination hs' + Real.sin α * h1
    rw [e1, e2]
    ext i
    fin_cases i <;> simp

/-- Observation 5.2.13: three edge lines at successive angles `β, β + θ, β + 2θ` determine the
centre and the apothem. -/
theorem supUnique_three {D : P} {cc β θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (h0 : inner ℝ D (!₂[Real.cos β, Real.sin β] : P) = cc)
    (h1 : inner ℝ D (!₂[Real.cos (β + θ), Real.sin (β + θ)] : P) = cc)
    (h2 : inner ℝ D (!₂[Real.cos (β + 2 * θ), Real.sin (β + 2 * θ)] : P) = cc) :
    D = 0 ∧ cc = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, β = x - θ := ⟨β + θ, by ring⟩
  rw [show x - θ + 2 * θ = x + θ by ring] at h2
  rw [show x - θ + θ = x by ring] at h1
  simp [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub, Real.cos_add,
    Real.sin_add] at h0 h1 h2
  have hcθ : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.le hθ0
    rwa [Real.cos_zero] at this
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  have hpy := Real.cos_sq_add_sin_sq x
  have hA : Real.cos x * D.ofLp 0 + Real.sin x * D.ofLp 1 = cc := by linear_combination h1
  have hsum : Real.cos θ * (Real.cos x * D.ofLp 0 + Real.sin x * D.ofLp 1) +
      Real.sin θ * (-Real.sin x * D.ofLp 0 + Real.cos x * D.ofLp 1) = cc := by
    linear_combination h2
  have hdif : Real.cos θ * (Real.cos x * D.ofLp 0 + Real.sin x * D.ofLp 1) -
      Real.sin θ * (-Real.sin x * D.ofLp 0 + Real.cos x * D.ofLp 1) = cc := by
    linear_combination h0
  have hcc0 : cc * (1 - Real.cos θ) = 0 := by
    linear_combination (-1 / 2 : ℝ) * hsum + (-1 / 2 : ℝ) * hdif + Real.cos θ * hA
  have hcc : cc = 0 := (mul_eq_zero.1 hcc0).resolve_right (by linarith)
  have hB0 : Real.sin θ * (-Real.sin x * D.ofLp 0 + Real.cos x * D.ofLp 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * hsum - (1 / 2 : ℝ) * hdif
  have hB : -Real.sin x * D.ofLp 0 + Real.cos x * D.ofLp 1 = 0 :=
    (mul_eq_zero.1 hB0).resolve_left hsθ.ne'
  have hA' : Real.cos x * D.ofLp 0 + Real.sin x * D.ofLp 1 = 0 := by rw [hA, hcc]
  have hD0 : D.ofLp 0 = 0 := by
    linear_combination Real.cos x * hA' - Real.sin x * hB - D.ofLp 0 * hpy
  have hD1 : D.ofLp 1 = 0 := by
    linear_combination Real.sin x * hA' + Real.cos x * hB - D.ofLp 1 * hpy
  refine ⟨?_, hcc⟩
  ext i
  fin_cases i <;> simp [hD0, hD1]

/-- Equal outward normals determine the endpoints. If `polyEdgesNormal φ' n k' = polyEdgesNormal φ n k` for polygons with the same centre `o` and radius `ρ` but angles `φ'` and `φ`, then the corresponding vertices agree: `polyVertex o ρ φ' n k' = polyVertex o ρ φ n k` and `polyVertex o ρ φ' n (k' + 1) = polyVertex o ρ φ n (k + 1)`. This is Observation 5.2.13 in vertex form. -/
theorem supUnique_vertex_of_normal (o : P) (ρ φ φ' : ℝ) (n k k' : ℕ)
    (hN : polyEdgesNormal φ' n k' = polyEdgesNormal φ n k) :
    polyVertex o ρ φ' n k' = polyVertex o ρ φ n k ∧
      polyVertex o ρ φ' n (k' + 1) = polyVertex o ρ φ n (k + 1) := by
  have hc := congrArg (fun v : P => v.ofLp 0) hN
  have hs := congrArg (fun v : P => v.ofLp 1) hN
  simp only [polyEdgesNormal] at hc hs
  simp at hc hs
  have hcos : ∀ t, Real.cos (φ' + Real.pi * (2 * k' + 1) / n + t) =
      Real.cos (φ + Real.pi * (2 * k + 1) / n + t) := by
    intro t
    rw [Real.cos_add (φ' + Real.pi * (2 * k' + 1) / n) t,
      Real.cos_add (φ + Real.pi * (2 * k + 1) / n) t, hc, hs]
  have hsin : ∀ t, Real.sin (φ' + Real.pi * (2 * k' + 1) / n + t) =
      Real.sin (φ + Real.pi * (2 * k + 1) / n + t) := by
    intro t
    rw [Real.sin_add (φ' + Real.pi * (2 * k' + 1) / n) t,
      Real.sin_add (φ + Real.pi * (2 * k + 1) / n) t, hc, hs]
  have a1 : ∀ (ψ : ℝ) (j : ℕ), ψ + 2 * Real.pi * (j : ℝ) / n =
      ψ + Real.pi * (2 * j + 1) / n + -(Real.pi / n) := by intro ψ j; ring
  have a2 : ∀ (ψ : ℝ) (j : ℕ), ψ + 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / n =
      ψ + Real.pi * (2 * j + 1) / n + Real.pi / n := by intro ψ j; push_cast; ring
  constructor
  · simp only [polyVertex]
    rw [a1 φ' k', a1 φ k, hcos, hsin]
  · simp only [polyVertex]
    rw [a2 φ' k', a2 φ k, hcos, hsin]

/-- Companions shared by both polygons lie on edges with the same outward normal. -/
theorem supUnique_normal_eq {S : Finset P} {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ}
    (hn : 6 ≤ S.card) (h : IsMarkedSupporting S o ρ φ m) (h' : IsMarkedSupporting S o' ρ' φ' m')
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) {j' a : ℕ}
    (hx' : x ∈ supEdge o' ρ' φ' S.card (2 * j' + m'))
    (hy' : y ∈ supEdge o' ρ' φ' S.card (2 * j' + m'))
    (hxa : x ∈ supEdge o ρ φ S.card (2 * a + m)) (hya : y ∈ supEdge o ρ φ S.card (2 * a + m)) :
    polyEdgesNormal φ' S.card (2 * j' + m') = polyEdgesNormal φ S.card (2 * a + m) := by
  classical
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp h.2.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨w, hw⟩ : ((S.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  simp only [Finset.mem_erase] at hw
  obtain ⟨hwy, hwx, hwS⟩ := hw
  obtain ⟨b, hb⟩ := supUnique_cover hn h hwS
  have hba : (2 * b + m) % S.card ≠ (2 * a + m) % S.card := by
    intro e
    have hwa : w ∈ supEdge o ρ φ S.card (2 * a + m) := by
      rw [← supUnique_edge_mod o ρ φ hn0 e]; exact hb
    rcases supUnique_two (h.2.2 a).1 (Finset.mem_filter.2 ⟨hx, hxa⟩)
        (Finset.mem_filter.2 ⟨hy, hya⟩) hxy (Finset.mem_filter.2 ⟨hwS, hwa⟩) with e' | e'
    · exact hwx e'
    · exact hwy e'
  obtain ⟨c, hc⟩ := supUnique_cover hn h' hwS
  have sw := supUnique_sv_lt o φ (by omega) he2 h.1 hba (by omega) hb
  have sx := supUnique_sv_eq o ρ φ S.card _ hxa
  have sy := supUnique_sv_eq o ρ φ S.card _ hya
  have sw' := supUnique_sv_le o' φ' hn0 h'.1 (2 * j' + m') (2 * c + m') hc
  have sx' := supUnique_sv_eq o' ρ' φ' S.card _ hx'
  have sy' := supUnique_sv_eq o' ρ' φ' S.card _ hy'
  have hv : inner ℝ (y - x) (polyEdgesNormal φ S.card (2 * a + m)) = 0 := by
    rw [show y - x = (y - o) - (x - o) by abel, inner_sub_left, sx, sy, sub_self]
  have hv' : inner ℝ (y - x) (polyEdgesNormal φ' S.card (2 * j' + m')) = 0 := by
    rw [show y - x = (y - o') - (x - o') by abel, inner_sub_left, sx', sy', sub_self]
  have hwu : inner ℝ (w - x) (polyEdgesNormal φ S.card (2 * a + m)) < 0 := by
    rw [show w - x = (w - o) - (x - o) by abel, inner_sub_left, sx]; linarith
  have hwu' : inner ℝ (w - x) (polyEdgesNormal φ' S.card (2 * j' + m')) ≤ 0 := by
    rw [show w - x = (w - o') - (x - o') by abel, inner_sub_left, sx']; linarith
  rcases supUnique_par (sub_ne_zero.2 hxy.symm) hv hv' with he | he
  · exact he
  · have he' : polyEdgesNormal φ' S.card (2 * j' + m') =
        -polyEdgesNormal φ S.card (2 * a + m) := he
    rw [he', inner_neg_right] at hwu'
    linarith

/-- Lemma 5.2.34: the marked edges of a supporting polygon of a non-Regular Pre-regular set with
at least five points are determined by the set. -/
theorem markedSupporting_edge_unique {S : Finset P} (hn : 5 ≤ S.card) (hreg : ¬ IsRegular S)
    {o o' : P} {ρ ρ' φ φ' : ℝ} {m m' : ℕ} (h : IsMarkedSupporting S o ρ φ m)
    (h' : IsMarkedSupporting S o' ρ' φ' m') (j' : ℕ) :
    ∃ j : ℕ,
      (polyVertex o' ρ' φ' S.card (2 * j' + m') = polyVertex o ρ φ S.card (2 * j + m) ∧
        polyVertex o' ρ' φ' S.card (2 * j' + m' + 1) = polyVertex o ρ φ S.card (2 * j + m + 1)) ∨
      (polyVertex o' ρ' φ' S.card (2 * j' + m') = polyVertex o ρ φ S.card (2 * j + m + 1) ∧
        polyVertex o' ρ' φ' S.card (2 * j' + m' + 1) = polyVertex o ρ φ S.card (2 * j + m)) := by
  have hn6 : 6 ≤ S.card := by
    obtain ⟨r, hr⟩ := h.2.1
    omega
  have hn0 : 0 < S.card := by omega
  have hA := supUnique_stepA hn6 hreg h h'
  have hD : ∀ j : ℕ, inner ℝ (o' - o) (polyEdgesNormal φ' S.card (2 * j + m')) =
      ρ * Real.cos (Real.pi / S.card) - ρ' * Real.cos (Real.pi / S.card) := by
    intro j
    obtain ⟨x, hx, y, hy, hxy, hx', hy', a, hxa, hya⟩ := hA j
    have hN := supUnique_normal_eq hn6 h h' hx hy hxy hx' hy' hxa hya
    rw [show o' - o = (x - o) - (x - o') by abel, inner_sub_left,
      supUnique_sv_eq o' ρ' φ' S.card _ hx', hN, supUnique_sv_eq o ρ φ S.card _ hxa]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = φ' + Real.pi * (2 * m' + 1) / S.card := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 4 * Real.pi / S.card := ⟨_, rfl⟩
  have hNj : ∀ j : ℕ, polyEdgesNormal φ' S.card (2 * j + m') =
      !₂[Real.cos (β + j * θ), Real.sin (β + j * θ)] := by
    intro j
    unfold polyEdgesNormal
    rw [show φ' + Real.pi * (2 * ((2 * j + m' : ℕ) : ℝ) + 1) / (S.card : ℝ) = β + j * θ by
      rw [hβ, hθ]; push_cast; ring]
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast hn0
  have hn6R : (6 : ℝ) ≤ S.card := by exact_mod_cast hn6
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθπ : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  rw [hNj] at h0 h1 h2
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h0 h1 h2
  obtain ⟨hD0, hcc⟩ := supUnique_three hθ0 hθπ h0 h1 h2
  have hoo : o' = o := sub_eq_zero.1 hD0
  have hcpos : 0 < Real.cos (Real.pi / S.card) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / S.card := by positivity
      linarith
    · rw [div_lt_div_iff₀ hnR two_pos]; nlinarith [Real.pi_pos]
  have hρρ : ρ' = ρ := by
    have h3 : (ρ - ρ') * Real.cos (Real.pi / S.card) = 0 := by linear_combination hcc
    have := (mul_eq_zero.1 h3).resolve_right hcpos.ne'
    linarith
  obtain ⟨x, hx, y, hy, hxy, hx', hy', a, hxa, hya⟩ := hA j'
  have hN := supUnique_normal_eq hn6 h h' hx hy hxy hx' hy' hxa hya
  obtain ⟨e1, e2⟩ := supUnique_vertex_of_normal o ρ φ φ' S.card (2 * a + m) (2 * j' + m') hN
  rw [hoo, hρρ]
  exact ⟨a, Or.inl ⟨e1, e2⟩⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
