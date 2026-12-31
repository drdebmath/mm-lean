module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC: companions of the six-point normal form are consecutive

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 p. 51 (n = 6), Lemma 5.2.7. Subtask of #1173 (`pt3_six`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.7 (n = 6 normal form) | `p6_pair` | PROVED |

Proof (no use of `α ≠ π/3`). Every point lies on a marked edge (`supUnique_cover`), alternate
edges are disjoint, so the three marked edges hold three disjoint pairs (`p6p_idx`, `p6p_uniq`,
`p6p_partner`, `p6p_three`). The centre `c`, midpoint of the antipodal `xb`, `xe`, lies strictly
inside every marked edge line (`p6p_cin`). Two points of one marked edge cannot have a third
point in the cone they span from `c` (`p6p_cone`, from the support functionals of the edges) and
cannot be antipodal from `c` (`p6p_anti`); this excludes the nine non-consecutive pairs.
Orientation: one point from each of the edges `m`, `m + 2`, `m + 4` forms a counterclockwise
triangle (`p6p_tri`, an explicit computation on the regular hexagon), which fixes the cyclic
order of the pairs (`p6p_arith`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cross product (signed area form) of two plane vectors. -/
def p6pCross (v w : P) : ℝ := v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0

/-- The signed area form `p6pCross` is antisymmetric: swapping its two vectors `v` and `w` negates the value. No hypotheses are needed. -/
theorem p6p_cross_anti (v w : P) : p6pCross v w = - p6pCross w v := by
  unfold p6pCross; ring

/-- If the six-element finset `{a, b, c, d, e, f}` has cardinality `6`, then the list `[a, b, c, d, e, f]` has no duplicates: `h` says the six entries are pairwise distinct, so the list has length `6` and no repeated entry. -/
theorem p6p_nodup {a b c d e f : P} (h : ({a, b, c, d, e, f} : Finset P).card = 6) :
    [a, b, c, d, e, f].Nodup := by
  have e1 : [a, b, c, d, e, f].toFinset = ({a, b, c, d, e, f} : Finset P) := by simp
  have hl : [a, b, c, d, e, f].dedup.length = [a, b, c, d, e, f].length := by
    rw [← List.card_toFinset, e1, h]; rfl
  have := (List.dedup_sublist [a, b, c, d, e, f]).eq_of_length hl
  rw [← this]; exact List.nodup_dedup _

/-- The `k`-th vertex of the regular hexagon with centre `o`, radius `ρ` and initial angle `φ` is `o` shifted by the vector of length `ρ` at angle `φ + k * (π / 3)`. The factor `2 * π * k / 6` in the definition of `polyVertex` is rewritten as `k * (π / 3)`. -/
theorem p6p_vert (o : P) (ρ φ : ℝ) (k : ℕ) :
    polyVertex o ρ φ 6 k =
      o + !₂[ρ * Real.cos (φ + k * (Real.pi / 3)), ρ * Real.sin (φ + k * (Real.pi / 3))] := by
  unfold polyVertex
  have e : φ + 2 * Real.pi * (k : ℝ) / ((6 : ℕ) : ℝ) = φ + k * (Real.pi / 3) := by
    push_cast; ring
  rw [e]

/-- Three points on the alternate edges `m`, `m + 2`, `m + 4` of a regular hexagon are in
counterclockwise order. -/
theorem p6p_tri {o x y z : P} {ρ φ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hx : x ∈ supEdge o ρ φ 6 m) (hy : y ∈ supEdge o ρ φ 6 (m + 2))
    (hz : z ∈ supEdge o ρ φ 6 (m + 4)) : 0 < p6pCross (y - x) (z - x) := by
  obtain ⟨s0, t0, hs0, ht0, hst0, rfl⟩ := hx
  obtain ⟨s1, t1, hs1, ht1, hst1, rfl⟩ := hy
  obtain ⟨s2, t2, hs2, ht2, hst2, rfl⟩ := hz
  set ψ := φ + (m : ℝ) * (Real.pi / 3) with hψ
  have hV : ∀ i : ℕ, ∀ cc ss : ℝ, Real.cos ((i : ℝ) * (Real.pi / 3)) = cc →
      Real.sin ((i : ℝ) * (Real.pi / 3)) = ss →
      polyVertex o ρ φ 6 (m + i) = o + !₂[ρ * (Real.cos ψ * cc - Real.sin ψ * ss),
        ρ * (Real.sin ψ * cc + Real.cos ψ * ss)] := by
    intro i cc ss hc hs
    rw [p6p_vert, ← hc, ← hs, ← Real.cos_add, ← Real.sin_add, hψ]
    push_cast
    ring_nf
  have q3 : Real.sin (Real.pi / 3) = √3 / 2 := Real.sin_pi_div_three
  have c3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have V0 := hV 0 1 0 (by simp) (by simp)
  have V1 := hV 1 (1 / 2) (√3 / 2) (by simp [c3]) (by simp [q3])
  have V2 := hV 2 (-1 / 2) (√3 / 2)
    (by rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, c3]; ring)
    (by rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, q3])
  have V3 := hV 3 (-1) 0
    (by rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi])
    (by rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.sin_pi])
  have V4 := hV 4 (-1 / 2) (-(√3 / 2))
    (by rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, c3]; ring)
    (by rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.sin_add_pi, q3])
  have V5 := hV 5 (1 / 2) (-(√3 / 2))
    (by rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = (Real.pi - Real.pi / 3) + Real.pi by
        push_cast; ring, Real.cos_add_pi, Real.cos_pi_sub, c3]; ring)
    (by rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = (Real.pi - Real.pi / 3) + Real.pi by
        push_cast; ring, Real.sin_add_pi, Real.sin_pi_sub, q3])
  rw [add_zero] at V0
  rw [show m + 2 + 1 = m + 3 from rfl, show m + 4 + 1 = m + 5 from rfl, V0, V1, V2, V3, V4, V5]
  obtain rfl : t0 = 1 - s0 := by linarith
  obtain rfl : t1 = 1 - s1 := by linarith
  obtain rfl : t2 = 1 - s2 := by linarith
  have hCS := Real.cos_sq_add_sin_sq ψ
  have key : p6pCross
      ((s1 • (o + !₂[ρ * (Real.cos ψ * (-1 / 2) - Real.sin ψ * (√3 / 2)),
          ρ * (Real.sin ψ * (-1 / 2) + Real.cos ψ * (√3 / 2))]) +
        (1 - s1) • (o + !₂[ρ * (Real.cos ψ * (-1) - Real.sin ψ * 0),
          ρ * (Real.sin ψ * (-1) + Real.cos ψ * 0)])) -
       (s0 • (o + !₂[ρ * (Real.cos ψ * 1 - Real.sin ψ * 0), ρ * (Real.sin ψ * 1 + Real.cos ψ * 0)]) +
        (1 - s0) • (o + !₂[ρ * (Real.cos ψ * (1 / 2) - Real.sin ψ * (√3 / 2)),
          ρ * (Real.sin ψ * (1 / 2) + Real.cos ψ * (√3 / 2))])))
      ((s2 • (o + !₂[ρ * (Real.cos ψ * (-1 / 2) - Real.sin ψ * -(√3 / 2)),
          ρ * (Real.sin ψ * (-1 / 2) + Real.cos ψ * -(√3 / 2))]) +
        (1 - s2) • (o + !₂[ρ * (Real.cos ψ * (1 / 2) - Real.sin ψ * -(√3 / 2)),
          ρ * (Real.sin ψ * (1 / 2) + Real.cos ψ * -(√3 / 2))])) -
       (s0 • (o + !₂[ρ * (Real.cos ψ * 1 - Real.sin ψ * 0), ρ * (Real.sin ψ * 1 + Real.cos ψ * 0)]) +
        (1 - s0) • (o + !₂[ρ * (Real.cos ψ * (1 / 2) - Real.sin ψ * (√3 / 2)),
          ρ * (Real.sin ψ * (1 / 2) + Real.cos ψ * (√3 / 2))]))) =
      ρ ^ 2 * (√3 / 2) * (s0 * s1 + (1 - s0) * s1 + (1 - s0) * (1 - s1) + s1 * s2 +
        (1 - s1) * s2 + (1 - s1) * (1 - s2) + s2 * s0 + (1 - s2) * s0 + (1 - s2) * (1 - s0)) := by
    simp only [p6pCross, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (ρ ^ 2 * (√3 / 2) * (s0 * s1 + (1 - s0) * s1 + (1 - s0) * (1 - s1) +
      s1 * s2 + (1 - s1) * s2 + (1 - s1) * (1 - s2) + s2 * s0 + (1 - s2) * s0 +
      (1 - s2) * (1 - s0))) * hCS
  rw [key]
  have h3 : 0 < √3 := by positivity
  have hK : 0 < s0 * s1 + (1 - s0) * s1 + (1 - s0) * (1 - s1) + s1 * s2 +
      (1 - s1) * s2 + (1 - s1) * (1 - s2) + s2 * s0 + (1 - s2) * s0 + (1 - s2) * (1 - s0) := by
    nlinarith [mul_nonneg (mul_nonneg ht0 ht1) ht2, mul_nonneg (mul_nonneg hs0 hs1) hs2,
      mul_nonneg hs0 hs1, mul_nonneg hs1 hs2, mul_nonneg hs2 hs0]
  positivity


/-- The inner product of `x - c` with `N` splits at the intermediate point `o`: it equals the inner product of `x - o` with `N` minus that of `c - o` with `N`. Purely linear in the first argument, for arbitrary `x c o N : P`. -/
theorem p6p_inr (x c o N : P) : inner ℝ (x - c) N = inner ℝ (x - o) N - inner ℝ (c - o) N := by
  rw [← inner_sub_left]; congr 1; abel

/-- Membership in a closed edge of the hexagon is periodic in the edge index modulo `6`: if `x ∈ supEdge o ρ φ 6 k` and `l % 6 = k % 6`, then `x ∈ supEdge o ρ φ 6 l`, since the two indices denote the same edge. -/
theorem p6p_move {o x : P} {ρ φ : ℝ} {k l : ℕ} (hx : x ∈ supEdge o ρ φ 6 k) (h : l % 6 = k % 6) :
    x ∈ supEdge o ρ φ 6 l := by
  rwa [supUnique_edge_mod o ρ φ (by norm_num) h]

/-- Every point `x ∈ T` of a six-point set `T` supported by the marked hexagon `(o, ρ, φ)` with marking `p` (`hsup`, and `hTc : T.card = 6`) lies on one of the three marked edges: there is an `i < 3` with `x ∈ supEdge o ρ φ 6 (2 * i + p)`. -/
theorem p6p_idx {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hTc : T.card = 6) {x : P} (hx : x ∈ T) : ∃ i < 3, x ∈ supEdge o ρ φ 6 (2 * i + p) := by
  obtain ⟨a, ha⟩ := supUnique_cover (by omega) hsup hx
  rw [hTc] at ha
  exact ⟨a % 3, Nat.mod_lt _ (by norm_num), p6p_move ha (by omega)⟩

/-- A point `x` lies on at most one marked edge of the hexagon: if `0 < ρ`, `i < 3` and `j < 3`, and `x` lies on both `supEdge o ρ φ 6 (2 * i + p)` and `supEdge o ρ φ 6 (2 * j + p)`, then `i = j`. The marked edges `2 * i + p` for `i < 3` are pairwise disjoint. -/
theorem p6p_uniq {o x : P} {ρ φ : ℝ} {p : ℕ} (hρ : 0 < ρ) {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (h1 : x ∈ supEdge o ρ φ 6 (2 * i + p)) (h2 : x ∈ supEdge o ρ φ 6 (2 * j + p)) : i = j := by
  have := supUnique_idx o φ (by norm_num : 3 ≤ 6) (by norm_num : 2 ∣ 6) hρ (k := 2 * i + p)
    (l := 2 * j + p) (by omega) h1 h2
  omega

/-- A point `x` on the marked edge `2 * i + p` lies strictly on the inner side of the line of a different marked edge `2 * k + p`: for `0 < ρ`, `i < 3`, `k < 3` and `i ≠ k`, the support functional `inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p))` is strictly below `ρ * Real.cos (π / 6)`, the value attained on the edge `2 * k + p` itself. -/
theorem p6p_strict {o x : P} {ρ φ : ℝ} {p : ℕ} (hρ : 0 < ρ) {i k : ℕ} (hi : i < 3) (hk : k < 3)
    (hik : i ≠ k) (hx : x ∈ supEdge o ρ φ 6 (2 * i + p)) :
    inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p)) < ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) :=
  supUnique_sv_lt o φ (by norm_num : 3 ≤ 6) (by norm_num : 2 ∣ 6) hρ (k := 2 * k + p)
    (l := 2 * i + p) (by omega) (by omega) hx

/-- Every point `x ∈ T` of a six-point set `T` supported by the marked hexagon `(o, ρ, φ)` with marking `p` lies on the inner side of every marked edge line: for each `k`, `inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p)) ≤ ρ * Real.cos (π / 6)`. -/
theorem p6p_le {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hTc : T.card = 6) {x : P} (hx : x ∈ T) (k : ℕ) :
    inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p)) ≤ ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) := by
  obtain ⟨i, -, hi⟩ := p6p_idx hsup hTc hx
  exact supUnique_sv_le o φ (by norm_num) hsup.1 _ _ hi

/-- For `k < 3`, a point `x ∈ T` of a six-point set `T` supported by the marked hexagon `(o, ρ, φ)` with marking `p` either lies on the marked edge `2 * k + p` or lies strictly on the inner side of its line: `x ∈ supEdge o ρ φ 6 (2 * k + p)` or `inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p)) < ρ * Real.cos (π / 6)`. -/
theorem p6p_side {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hTc : T.card = 6) {x : P} (hx : x ∈ T) {k : ℕ} (hk : k < 3) :
    x ∈ supEdge o ρ φ 6 (2 * k + p) ∨
      inner ℝ (x - o) (polyEdgesNormal φ 6 (2 * k + p)) < ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) := by
  obtain ⟨i, hi3, hi⟩ := p6p_idx hsup hTc hx
  by_cases h : i = k
  · subst h; exact Or.inl hi
  · exact Or.inr (p6p_strict hsup.1 hi3 hk h hi)

/-- A marked edge holds at most two points of `T`: three pairwise distinct points `x y z ∈ T` cannot all lie on the same marked edge `supEdge o ρ φ 6 (2 * k + p)` when `T` has cardinality `6` and is supported by the marked hexagon `(o, ρ, φ)` with marking `p` (`hsup`, `hTc`). This is the `EdgePair` condition for marked edges. -/
theorem p6p_three {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hTc : T.card = 6) {x y z : P} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {k : ℕ} (hxk : x ∈ supEdge o ρ φ 6 (2 * k + p))
    (hyk : y ∈ supEdge o ρ φ 6 (2 * k + p)) (hzk : z ∈ supEdge o ρ φ 6 (2 * k + p)) : False := by
  have h2 := (hsup.2.2 k).1
  unfold EdgePair at h2
  rw [hTc] at h2
  rcases supUnique_two h2 (Finset.mem_filter.2 ⟨hx, hxk⟩) (Finset.mem_filter.2 ⟨hy, hyk⟩) hxy
    (Finset.mem_filter.2 ⟨hz, hzk⟩) with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- Every point `x ∈ T` on a marked edge has a companion on the same edge: if `T` has cardinality `6`, is supported by the marked hexagon `(o, ρ, φ)` with marking `p` (`hsup`, `hTc`), `x ∈ T` and `x ∈ supEdge o ρ φ 6 (2 * k + p)`, then there is a `y ∈ T` with `y ≠ x` on the same marked edge. This is the `EdgePair` condition for marked edges. -/
theorem p6p_partner {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hTc : T.card = 6) {x : P} (hx : x ∈ T) {k : ℕ} (hxk : x ∈ supEdge o ρ φ 6 (2 * k + p)) :
    ∃ y ∈ T, y ≠ x ∧ y ∈ supEdge o ρ φ 6 (2 * k + p) := by
  have h2 := (hsup.2.2 k).1
  unfold EdgePair at h2
  rw [hTc] at h2
  obtain ⟨y, hy, hyx⟩ := supUnique_partner h2 (Finset.mem_filter.2 ⟨hx, hxk⟩)
  obtain ⟨hyT, hyk⟩ := Finset.mem_filter.1 hy
  exact ⟨y, hyT, hyx, hyk⟩

/-- The centre `c` (midpoint of the antipodal `xb`, `xe`) lies strictly inside every marked edge
line: otherwise `xb`, `xe` lie on that edge, and `xa`, `xc` (on both sides of line `xb xe`)
strictly inside it, against the cone relation. -/
theorem p6p_cin {T : Finset P} {o c xa xb xc xe : P} {ρ φ : ℝ} {p : ℕ}
    (hsup : IsMarkedSupporting T o ρ φ p) (hTc : T.card = 6) (haT : xa ∈ T) (hbT : xb ∈ T)
    (hcT : xc ∈ T) (heT : xe ∈ T) (hab : xa ≠ xb) (hae : xa ≠ xe) (hbe : xb ≠ xe)
    (hcb : xc ≠ xb) (hce : xc ≠ xe) (hBE : (xb - c) + (xe - c) = 0) {κ s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hrel : κ • (xb - c) = s • (xa - c) + t • (xc - c)) :
    ∀ k < 3, inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) <
      ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) := by
  intro k hk
  by_contra hge
  push Not at hge
  have h1 := congrArg (fun v => inner ℝ v (polyEdgesNormal φ 6 (2 * k + p))) hBE
  simp only [inner_add_left, inner_zero_left] at h1
  rw [p6p_inr xb c o, p6p_inr xe c o] at h1
  have h2 := congrArg (fun v => inner ℝ v (polyEdgesNormal φ 6 (2 * k + p))) hrel
  simp only [inner_add_left, real_inner_smul_left] at h2
  rw [p6p_inr xb c o, p6p_inr xa c o, p6p_inr xc c o] at h2
  have hb := p6p_le hsup hTc hbT k
  have he := p6p_le hsup hTc heT k
  rcases p6p_side hsup hTc hbT hk with hbE | hbl
  swap
  · linarith
  rcases p6p_side hsup hTc heT hk with heE | hel
  swap
  · linarith
  rcases p6p_side hsup hTc haT hk with haE | hal
  · exact p6p_three hsup hTc haT hbT heT hab hae hbe haE hbE heE
  rcases p6p_side hsup hTc hcT hk with hcE | hcl
  · exact p6p_three hsup hTc hcT hbT heT hcb hce hbe hcE hbE heE
  have hBc : inner ℝ (xb - o) (polyEdgesNormal φ 6 (2 * k + p)) -
      inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) = 0 := by linarith
  rw [hBc, mul_zero] at h2
  nlinarith [mul_pos hs (by linarith : (0 : ℝ) < inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) -
      inner ℝ (xa - o) (polyEdgesNormal φ 6 (2 * k + p))),
    mul_pos ht (by linarith : (0 : ℝ) < inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) -
      inner ℝ (xc - o) (polyEdgesNormal φ 6 (2 * k + p)))]

/-- Cone lemma: if `x`, `y` share a marked edge and `z - c` is a nonnegative combination of
`x - c` and `y - c` (`c` strictly inside every marked edge line), then contradiction. -/
theorem p6p_cone {T : Finset P} {o c x y z : P} {ρ φ : ℝ} {p : ℕ}
    (hsup : IsMarkedSupporting T o ρ φ p) (hTc : T.card = 6) (hxT : x ∈ T) (hyT : y ∈ T)
    (hzT : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcin : ∀ k < 3, inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) <
      ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)))
    {i j : ℕ} (hi3 : i < 3) (hx : x ∈ supEdge o ρ φ 6 (2 * i + p))
    (hy : y ∈ supEdge o ρ φ 6 (2 * j + p)) (hij : i = j) {κ s t : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (heq : κ • (z - c) = s • (x - c) + t • (y - c)) : False := by
  subst hij
  obtain ⟨l, hl3, hz⟩ := p6p_idx hsup hTc hzT
  by_cases hli : l = i
  · subst hli; exact p6p_three hsup hTc hxT hyT hzT hxy hxz hyz hx hy hz
  have hρ := hsup.1
  have hci := hcin i hi3
  have hcl := hcin l hl3
  have hxi := supUnique_sv_eq o ρ φ 6 _ hx
  have hyi := supUnique_sv_eq o ρ φ 6 _ hy
  have hzl := supUnique_sv_eq o ρ φ 6 _ hz
  have hzi := p6p_strict hρ hl3 hi3 hli hz
  have hxl := supUnique_sv_le o φ (by norm_num) hρ (2 * l + p) _ hx
  have hyl := supUnique_sv_le o φ (by norm_num) hρ (2 * l + p) _ hy
  have e1 := congrArg (fun v => inner ℝ v (polyEdgesNormal φ 6 (2 * i + p))) heq
  have e2 := congrArg (fun v => inner ℝ v (polyEdgesNormal φ 6 (2 * l + p))) heq
  simp only [inner_add_left, real_inner_smul_left] at e1 e2
  rw [p6p_inr z c o, p6p_inr x c o, p6p_inr y c o] at e1 e2
  have hpos : 0 < κ - s - t := by
    by_contra h
    push Not at h
    rw [hxi, hyi] at e1
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(κ - s - t)) (sub_pos.2 hci).le,
      mul_pos hκ (sub_pos.2 hzi)]
  rw [hzl] at e2
  nlinarith [mul_pos hpos (sub_pos.2 hcl), mul_nonneg hs (sub_nonneg.2 hxl),
    mul_nonneg ht (sub_nonneg.2 hyl)]

/-- Antipodal pairs: `c` on the segment `xy` cannot lie strictly inside the line of the edge
holding `x` and `y`. -/
theorem p6p_anti {o c x y : P} {ρ φ : ℝ} {p : ℕ}
    (hcin : ∀ k < 3, inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * k + p)) <
      ρ * Real.cos (Real.pi / ((6 : ℕ) : ℝ)))
    {i j : ℕ} (hi3 : i < 3) (hx : x ∈ supEdge o ρ φ 6 (2 * i + p))
    (hy : y ∈ supEdge o ρ φ 6 (2 * j + p)) (hij : i = j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (heq : s • (x - c) + t • (y - c) = 0) : False := by
  subst hij
  have hci := hcin i hi3
  have hxi := supUnique_sv_eq o ρ φ 6 _ hx
  have hyi := supUnique_sv_eq o ρ φ 6 _ hy
  have e1 := congrArg (fun v => inner ℝ v (polyEdgesNormal φ 6 (2 * i + p))) heq
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at e1
  rw [p6p_inr x c o, p6p_inr y c o, hxi, hyi] at e1
  nlinarith [mul_pos hs (sub_pos.2 hci), mul_pos ht (sub_pos.2 hci)]

theorem p6p_arith {i1 i2 i3 i4 i5 i6 : ℕ} (h1 : i1 < 3) (h2 : i2 < 3) (h3 : i3 < 3) (h4 : i4 < 3)
    (h5 : i5 < 3) (h6 : i6 < 3) (n13 : i1 ≠ i3) (n24 : i2 ≠ i4) (n35 : i3 ≠ i5) (n46 : i4 ≠ i6)
    (n51 : i5 ≠ i1) (n62 : i6 ≠ i2) (pa : i1 = i2 ∨ i1 = i6) (pb : i2 = i1 ∨ i2 = i3)
    (pc : i3 = i2 ∨ i3 = i4) (pe : i5 = i4 ∨ i5 = i6)
    (or1 : ¬ (i3 = (i1 + 2) % 3 ∧ i5 = (i1 + 1) % 3))
    (or2 : ¬ (i4 = (i2 + 2) % 3 ∧ i6 = (i2 + 1) % 3)) :
    (i2 = i1 ∧ i3 = (i1 + 1) % 3 ∧ i4 = (i1 + 1) % 3 ∧ i5 = (i1 + 2) % 3 ∧
      i6 = (i1 + 2) % 3) ∨ (i3 = i2 ∧ i4 = (i2 + 1) % 3 ∧ i5 = (i2 + 1) % 3 ∧
      i6 = (i2 + 2) % 3 ∧ i1 = (i2 + 2) % 3) := by
  interval_cases i1 <;> interval_cases i2 <;> interval_cases i3 <;> interval_cases i4 <;>
    interval_cases i5 <;> interval_cases i6 <;> simp_all

theorem p6_pair {T : Finset P} {c o xa xb xc xd xe xf : P} {R θ α r1 r2 r3 r4 ρ φ : ℝ} {p : ℕ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hr1 : R / 3 ≤ r1) (hr1' : r1 ≤ R) (hr2 : R / 3 ≤ r2) (hr2' : r2 ≤ R)
    (hr3 : R / 3 ≤ r3) (hr3' : r3 ≤ R) (hr4 : R / 3 ≤ r4) (hr4' : r4 ≤ R)
    (hxa : xa = c + !₂[r4 * Real.cos (θ - α), r4 * Real.sin (θ - α)])
    (hxb : xb = c + !₂[R * Real.cos θ, R * Real.sin θ])
    (hxc : xc = c + !₂[r1 * Real.cos (θ + α), r1 * Real.sin (θ + α)])
    (hxd : xd = c + !₂[r2 * Real.cos (θ + Real.pi - α), r2 * Real.sin (θ + Real.pi - α)])
    (hxe : xe = c + !₂[R * Real.cos (θ + Real.pi), R * Real.sin (θ + Real.pi)])
    (hxf : xf = c + !₂[r3 * Real.cos (θ + Real.pi + α), r3 * Real.sin (θ + Real.pi + α)])
    (hT : T = {xa, xb, xc, xd, xe, xf}) (hTc : T.card = 6)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    ∃ j : ℕ,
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
        xa ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1))) := by
  have hρ := hsup.1
  have p1 : 0 < r1 := by linarith
  have p2 : 0 < r2 := by linarith
  have p3 : 0 < r3 := by linarith
  have p4 : 0 < r4 := by linarith
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have haT : xa ∈ T := by rw [hT]; simp
  have hbT : xb ∈ T := by rw [hT]; simp
  have hcT : xc ∈ T := by rw [hT]; simp
  have hdT : xd ∈ T := by rw [hT]; simp
  have heT : xe ∈ T := by rw [hT]; simp
  have hfT : xf ∈ T := by rw [hT]; simp
  have hnd := p6p_nodup (hT ▸ hTc)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef, -⟩ := hnd
  -- vector relations
  have rel1 : (2 * r1 * r4 * Real.cos α) • (xb - c) = (R * r1) • (xa - c) + (R * r4) • (xc - c) := by
    rw [hxa, hxb, hxc]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have rel2 : (R * r2) • (xc - c) = (2 * r1 * r2 * Real.cos α) • (xb - c) + (R * r1) • (xd - c) := by
    rw [hxb, hxc, hxd]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have rel3 : (R * r1) • (xd - c) = (R * r2) • (xc - c) + (2 * r1 * r2 * Real.cos α) • (xe - c) := by
    rw [hxc, hxd, hxe]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have rel4 : (2 * r2 * r3 * Real.cos α) • (xe - c) = (R * r3) • (xd - c) + (R * r2) • (xf - c) := by
    rw [hxd, hxe, hxf]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have rel5 : (R * r4) • (xf - c) = (2 * r3 * r4 * Real.cos α) • (xe - c) + (R * r3) • (xa - c) := by
    rw [hxe, hxf, hxa]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have rel6 : (R * r3) • (xa - c) = (R * r4) • (xf - c) + (2 * r3 * r4 * Real.cos α) • (xb - c) := by
    rw [hxf, hxa, hxb]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have anti1 : r2 • (xa - c) + r4 • (xd - c) = 0 := by
    rw [hxa, hxd]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  have hBE : (xb - c) + (xe - c) = 0 := by
    rw [hxb, hxe]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add]
  have anti2 : (1 : ℝ) • (xb - c) + (1 : ℝ) • (xe - c) = 0 := by simpa using hBE
  have anti3 : r3 • (xc - c) + r1 • (xf - c) = 0 := by
    rw [hxc, hxf]; ext i; fin_cases i <;>
      simp [Real.cos_add, Real.sin_add] <;> ring
  have k14 : 0 < 2 * r1 * r4 * Real.cos α := by positivity
  have k12 : 0 < 2 * r1 * r2 * Real.cos α := by positivity
  have k23 : 0 < 2 * r2 * r3 * Real.cos α := by positivity
  have k34 : 0 < 2 * r3 * r4 * Real.cos α := by positivity
  have hcin := p6p_cin hsup hTc haT hbT hcT heT hab hae hbe (Ne.symm hbc) hce hBE
    (mul_pos hR p1) (mul_pos hR p4) rel1
  -- edges of the six points
  obtain ⟨i1, h13, hia⟩ := p6p_idx hsup hTc haT
  obtain ⟨i2, h23, hib⟩ := p6p_idx hsup hTc hbT
  obtain ⟨i3, h33, hic⟩ := p6p_idx hsup hTc hcT
  obtain ⟨i4, h43, hid⟩ := p6p_idx hsup hTc hdT
  obtain ⟨i5, h53, hie⟩ := p6p_idx hsup hTc heT
  obtain ⟨i6, h63, hif⟩ := p6p_idx hsup hTc hfT
  -- non-adjacent points never share an edge
  have n13 : i1 ≠ i3 := fun h => p6p_cone hsup hTc haT hcT hbT hac hab (Ne.symm hbc) hcin h13 hia hic h
    k14 (mul_pos hR p1).le (mul_pos hR p4).le rel1
  have n24 : i2 ≠ i4 := fun h => p6p_cone hsup hTc hbT hdT hcT hbd hbc (Ne.symm hcd) hcin h23 hib hid h
    (mul_pos hR p2) k12.le (mul_pos hR p1).le rel2
  have n35 : i3 ≠ i5 := fun h => p6p_cone hsup hTc hcT heT hdT hce hcd (Ne.symm hde) hcin h33 hic hie h
    (mul_pos hR p1) (mul_pos hR p2).le k12.le rel3
  have n46 : i4 ≠ i6 := fun h => p6p_cone hsup hTc hdT hfT heT hdf hde (Ne.symm hef) hcin h43 hid hif h
    k23 (mul_pos hR p3).le (mul_pos hR p2).le rel4
  have n51 : i5 ≠ i1 := fun h => p6p_cone hsup hTc heT haT hfT (Ne.symm hae) hef haf hcin h53 hie hia h
    (mul_pos hR p4) k34.le (mul_pos hR p3).le rel5
  have n62 : i6 ≠ i2 := fun h => p6p_cone hsup hTc hfT hbT haT (Ne.symm hbf) (Ne.symm haf) (Ne.symm hab) hcin h63
    hif hib h (mul_pos hR p3) (mul_pos hR p4).le k34.le rel6
  have n14 : i1 ≠ i4 := fun h => p6p_anti hcin h13 hia hid h p2 p4 anti1
  have n25 : i2 ≠ i5 := fun h => p6p_anti hcin h23 hib hie h one_pos one_pos anti2
  have n36 : i3 ≠ i6 := fun h => p6p_anti hcin h33 hic hif h p3 p1 anti3
  -- partners
  have pa : i1 = i2 ∨ i1 = i6 := by
    obtain ⟨y, hyT, hyx, hy⟩ := p6p_partner hsup hTc haT hia
    rw [hT] at hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with h | h | h | h | h | h <;> rw [h] at hy hyx
    · exact absurd rfl hyx
    · have := p6p_uniq hρ h13 h23 hy hib; omega
    · have := p6p_uniq hρ h13 h33 hy hic; omega
    · have := p6p_uniq hρ h13 h43 hy hid; omega
    · have := p6p_uniq hρ h13 h53 hy hie; omega
    · have := p6p_uniq hρ h13 h63 hy hif; omega
  have pb : i2 = i1 ∨ i2 = i3 := by
    obtain ⟨y, hyT, hyx, hy⟩ := p6p_partner hsup hTc hbT hib
    rw [hT] at hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with h | h | h | h | h | h <;> rw [h] at hy hyx
    · have := p6p_uniq hρ h23 h13 hy hia; omega
    · exact absurd rfl hyx
    · have := p6p_uniq hρ h23 h33 hy hic; omega
    · have := p6p_uniq hρ h23 h43 hy hid; omega
    · have := p6p_uniq hρ h23 h53 hy hie; omega
    · have := p6p_uniq hρ h23 h63 hy hif; omega
  have pc : i3 = i2 ∨ i3 = i4 := by
    obtain ⟨y, hyT, hyx, hy⟩ := p6p_partner hsup hTc hcT hic
    rw [hT] at hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with h | h | h | h | h | h <;> rw [h] at hy hyx
    · have := p6p_uniq hρ h33 h13 hy hia; omega
    · have := p6p_uniq hρ h33 h23 hy hib; omega
    · exact absurd rfl hyx
    · have := p6p_uniq hρ h33 h43 hy hid; omega
    · have := p6p_uniq hρ h33 h53 hy hie; omega
    · have := p6p_uniq hρ h33 h63 hy hif; omega
  have pe : i5 = i4 ∨ i5 = i6 := by
    obtain ⟨y, hyT, hyx, hy⟩ := p6p_partner hsup hTc heT hie
    rw [hT] at hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with h | h | h | h | h | h <;> rw [h] at hy hyx
    · have := p6p_uniq hρ h53 h13 hy hia; omega
    · have := p6p_uniq hρ h53 h23 hy hib; omega
    · have := p6p_uniq hρ h53 h33 hy hic; omega
    · have := p6p_uniq hρ h53 h43 hy hid; omega
    · exact absurd rfl hyx
    · have := p6p_uniq hρ h53 h63 hy hif; omega
  -- orientation
  have crACE : 0 < p6pCross (xc - xa) (xe - xa) := by
    have e : p6pCross (xc - xa) (xe - xa) = 2 * r1 * r4 * Real.cos α * Real.sin α +
        r1 * R * Real.sin α + R * r4 * Real.sin α := by
      rw [hxa, hxc, hxe]
      simp [p6pCross, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      linear_combination (2 * r1 * r4 * Real.cos α * Real.sin α + r1 * R * Real.sin α +
        R * r4 * Real.sin α) * Real.cos_sq_add_sin_sq θ
    rw [e]; positivity
  have crBDF : 0 < p6pCross (xd - xb) (xf - xb) := by
    have e : p6pCross (xd - xb) (xf - xb) = R * r2 * Real.sin α +
        2 * r2 * r3 * Real.cos α * Real.sin α + r3 * R * Real.sin α := by
      rw [hxb, hxd, hxf]
      simp [p6pCross, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      linear_combination (R * r2 * Real.sin α + 2 * r2 * r3 * Real.cos α * Real.sin α +
        r3 * R * Real.sin α) * Real.cos_sq_add_sin_sq θ
    rw [e]; positivity
  have or1 : ¬ (i3 = (i1 + 2) % 3 ∧ i5 = (i1 + 1) % 3) := by
    rintro ⟨h1, h2⟩
    have := p6p_tri hρ hia (p6p_move hie (by omega)) (p6p_move hic (by omega))
    rw [p6p_cross_anti] at this
    linarith
  have or2 : ¬ (i4 = (i2 + 2) % 3 ∧ i6 = (i2 + 1) % 3) := by
    rintro ⟨h1, h2⟩
    have := p6p_tri hρ hib (p6p_move hif (by omega)) (p6p_move hid (by omega))
    rw [p6p_cross_anti] at this
    linarith
  have key : (i2 = i1 ∧ i3 = (i1 + 1) % 3 ∧ i4 = (i1 + 1) % 3 ∧ i5 = (i1 + 2) % 3 ∧
      i6 = (i1 + 2) % 3) ∨ (i3 = i2 ∧ i4 = (i2 + 1) % 3 ∧ i5 = (i2 + 1) % 3 ∧
      i6 = (i2 + 2) % 3 ∧ i1 = (i2 + 2) % 3) :=
    p6p_arith h13 h23 h33 h43 h53 h63 n13 n24 n35 n46 n51 n62 pa pb pc pe or1 or2
  rcases key with ⟨e2, e3, e4, e5, e6⟩ | ⟨e3, e4, e5, e6, e1⟩
  · exact ⟨i1, Or.inl ⟨hia, p6p_move hib (by omega), p6p_move hic (by omega),
      p6p_move hid (by omega), p6p_move hie (by omega), p6p_move hif (by omega)⟩⟩
  · exact ⟨i2, Or.inr ⟨hib, p6p_move hic (by omega), p6p_move hid (by omega),
      p6p_move hie (by omega), p6p_move hif (by omega), p6p_move hia (by omega)⟩⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
