module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 8 flat companion completions (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.21 pp. 48-49 (the flat completion
`{a*, b*, c, d, e*, f*, g, h}`), Obs. 5.2.13 and Lemma 5.2.14 p. 44. Subtask of #1345 (#1282).

The set is the flat half of `d8_comp_finite` with `d8_nc` and `d8_flat` unfolded (that file
imports this one).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.21 (flat companion completions are finitely many) | `d8_flat_fin` | PROVED |
| Obs. 5.2.13 / Lemma 5.2.14: a marked edge with two still points and two further marked edges with a still point fix the completion (`pfs_unique`); otherwise the two reflected still points share the opposite edge | `d8f_cases` | PROVED |
| Lemma 5.2.21 (flat case: the common distance `s` of the movers is fixed by `s * X = 2 A`) | `d8f_unique` | PROVED |

Proof. Let `T` be such a completion, `c` the centre of `SED(S)`, and take a marked supporting
polygon of `T`; by `¬ nc` a marked edge `E₁` holds two still points `p ≠ q`. Their reflections
`p' = 2c - p`, `q' = 2c - q` are still points (`hsym`) that do not lie on the line of `E₁`, since
`c` lies strictly inside every edge line (`pfs_inside`). If `p'`, `q'` lie on two different marked
edges, `pfsGood T p q p' q' dj dk` holds and `pfs_unique` applies. Otherwise they share a marked
edge `E₂`; its normal is perpendicular to `q - p`, so it is `±n₁` (`pfs_perp`), and `+n₁` is
excluded, so `E₂` is opposite to `E₁` and `⟨c - o, n₁⟩ = 0`. The other two marked edges (normals
`±n₁^⊥`) carry no still point (the four still points are `p, q, p', q'`), so they hold movers `m`
and `e`. Flatness and `R/3 ≤ dist ≤ R` give one distance `s` from `c` for all movers' images, so
`g x = c + (s / |x - c|) (x - c)` for every mover. Adding the edge equations of `m` and `e` gives
`s * X = 2A` with `A = ⟨p - c, n₁⟩ > 0`, and `X` is fixed by `(p, q, m, e)`; so `s`, hence `T`,
is fixed by the data `(p, q, m, e) ∈ S⁴` (`d8f_unique`). Both families of data are finite.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The normal of the marked edge two steps on (a quarter turn for `n = 8`). -/
theorem d8f_n2 (v w : P) (φ : ℝ) (k : ℕ) :
    inner ℝ (v - w) (polyEdgesNormal φ 8 (k + 2)) =
      -(v.ofLp 0 - w.ofLp 0) * Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) +
        (v.ofLp 1 - w.ofLp 1) * Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) := by
  rw [pfs_nrm, show φ + Real.pi * (2 * ((k + 2 : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) =
      (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) + Real.pi / 2 by push_cast; ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/-- The normal of the marked edge six steps on (three quarter turns for `n = 8`). -/
theorem d8f_n6 (v w : P) (φ : ℝ) (k : ℕ) :
    inner ℝ (v - w) (polyEdgesNormal φ 8 (k + 6)) =
      (v.ofLp 0 - w.ofLp 0) * Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) -
        (v.ofLp 1 - w.ofLp 1) * Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) := by
  rw [pfs_nrm, show φ + Real.pi * (2 * ((k + 6 : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) =
      ((φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) + Real.pi / 2) + Real.pi by
      push_cast; ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/-- A vector orthogonal to a unit vector and to its quarter turn is zero. -/
theorem d8f_pq {d0 d1 a : ℝ} (h1 : d0 * Real.cos a + d1 * Real.sin a = 0)
    (h2 : d0 * Real.sin a - d1 * Real.cos a = 0) : d0 = 0 ∧ d1 = 0 := by
  have h := Real.sin_sq_add_cos_sq a
  constructor
  · linear_combination Real.cos a * h1 + Real.sin a * h2 - d0 * h
  · linear_combination Real.sin a * h1 - Real.cos a * h2 - d1 * h

/-- A marked supporting polygon of `T` has, on each marked edge `2 * a + pm`, a point of `T` (the edge holds the required pair of points, so it is nonempty). -/
theorem d8f_pt {T : Finset P} {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (a : ℕ) : ∃ y ∈ T, y ∈ supEdge o ρ φ T.card (2 * a + pm) := by
  have h := (hms.2.2 a).1
  unfold EdgePair at h
  have hne : (T.filter fun x => x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * a + pm))
      (polyVertex o ρ φ T.card (2 * a + pm + 1))).Nonempty := Finset.card_pos.1 (by rw [h]; norm_num)
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2⟩

/-- A set `K` of four points cannot contain five pairwise distinct points `x, p, q, u, v` (cardinality). -/
theorem d8f_five {K : Finset P} (hK : K.card = 4) {x p q u v : P} (hx : x ∈ K) (hp : p ∈ K)
    (hq : q ∈ K) (hu : u ∈ K) (hv : v ∈ K) (hxp : x ≠ p) (hxq : x ≠ q) (hxu : x ≠ u)
    (hxv : x ≠ v) (hpq : p ≠ q) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (huv : u ≠ v) : False := by
  have hsub : ({x, p, q, u, v} : Finset P) ⊆ K := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({x, p, q, u, v} : Finset P).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair huv]
    all_goals simp [hxp, hxq, hxu, hxv, hpq, hpu, hpv, hqu, hqv]
  have := Finset.card_le_card hsub
  omega

/-- If `y - c = k • (x - c)` with `k > 0` and `x ≠ c`, then `y = c + (dist y c / dist x c) • (x - c)`. -/
theorem d8f_ray {c x y : P} {k : ℝ} (hk : 0 < k) (h : y - c = k • (x - c)) (hx : 0 < dist x c) :
    y = c + (dist y c / dist x c) • (x - c) := by
  have hd : dist y c = k * dist x c := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos hk, ← dist_eq_norm]
  rw [hd, mul_div_cancel_right₀ _ hx.ne', ← h]
  abel

/-- For `0 < dist y c ≤ radius S` (with `c = center S`), the distance from `y` to `foot S y` is `radius S - dist y c`. -/
theorem d8f_footd {S : Finset P} {y : P} (hd : 0 < dist y (center S))
    (h2 : dist y (center S) ≤ radius S) : dist y (foot S y) = radius S - dist y (center S) := by
  unfold foot
  rw [pcd_dist_x, div_mul_cancel₀ _ hd.ne', abs_of_nonpos (by linarith)]
  ring

/-- For `y ≠ center S` with `radius S / 3 ≤ dist y (center S)`, the distance from `y` to `antiFoot S y` is `dist y (center S) - radius S / 3`. -/
theorem d8f_antid {S : Finset P} {y : P} (hd : 0 < dist y (center S))
    (h1 : radius S / 3 ≤ dist y (center S)) :
    dist y (antiFoot S y) = dist y (center S) - radius S / 3 := by
  unfold antiFoot
  rw [pcd_dist_x, div_mul_cancel₀ _ hd.ne', abs_of_nonneg (by linarith)]

/-- The flat data: still points `p ≠ q` on marked edge `E₁` whose line has the centre `c` at
signed distance `0` from the polygon's mid-line, movers `m`, `e` on the marked edges with normals
`n₁^⊥` and `-n₁^⊥`, and all movers' images at one distance `s` from `c`. -/
def d8fGood (S M T : Finset P) (p q m e : P) : Prop :=
  m ∈ M ∧ e ∈ M ∧ ∃ (g : P → P) (s : ℝ), T = S.image g ∧ (∀ x ∈ S, x ∉ M → g x = x) ∧
    (∀ x ∈ M, g x = center S + (s / dist x (center S)) • (x - center S)) ∧
    ∃ (o : P) (ρ φ : ℝ) (pm i : ℕ), 0 < ρ ∧ p ≠ q ∧
      p ∈ supEdge o ρ φ 8 (2 * i + pm) ∧ q ∈ supEdge o ρ φ 8 (2 * i + pm) ∧
      inner ℝ (center S - o) (polyEdgesNormal φ 8 (2 * i + pm)) = 0 ∧
      g m ∈ supEdge o ρ φ 8 (2 * i + pm + 2) ∧ g e ∈ supEdge o ρ φ 8 (2 * i + pm + 6)

/-- Lemma 5.2.21, flat case: the data `(p, q, m, e)` fix the completion. -/
theorem d8f_unique {S M T1 T2 : Finset P} {p q m e : P} (h1 : d8fGood S M T1 p q m e)
    (h2 : d8fGood S M T2 p q m e) : T1 = T2 := by
  obtain ⟨hm, he, g1, s1, hT1, hf1, hg1, o1, ρ1, φ1, pm1, i1, hρ1, hpq, hp1, hq1, hc1, hm1,
    he1⟩ := h1
  obtain ⟨-, -, g2, s2, hT2, hf2, hg2, o2, ρ2, φ2, pm2, i2, hρ2, -, hp2, hq2, hc2, hm2, he2⟩ := h2
  have hcos : 0 < Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
    rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have ep1 := supUnique_sv_eq o1 ρ1 φ1 8 _ hp1
  have eq1 := supUnique_sv_eq o1 ρ1 φ1 8 _ hq1
  have em1 := supUnique_sv_eq o1 ρ1 φ1 8 _ hm1
  have ee1 := supUnique_sv_eq o1 ρ1 φ1 8 _ he1
  have ep2 := supUnique_sv_eq o2 ρ2 φ2 8 _ hp2
  have eq2 := supUnique_sv_eq o2 ρ2 φ2 8 _ hq2
  have em2 := supUnique_sv_eq o2 ρ2 φ2 8 _ hm2
  have ee2 := supUnique_sv_eq o2 ρ2 φ2 8 _ he2
  rw [hg1 m hm] at em1
  rw [hg1 e he] at ee1
  rw [hg2 m hm] at em2
  rw [hg2 e he] at ee2
  rw [pfs_nrm] at ep1 eq1 hc1 ep2 eq2 hc2
  rw [d8f_n2] at em1 em2
  rw [d8f_n6] at ee1 ee2
  obtain ⟨θ1, hθ1⟩ : ∃ θ : ℝ,
      θ = φ1 + Real.pi * (2 * ((2 * i1 + pm1 : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨θ2, hθ2⟩ : ∃ θ : ℝ,
      θ = φ2 + Real.pi * (2 * ((2 * i2 + pm2 : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hθ1] at ep1 eq1 hc1 em1 ee1
  rw [← hθ2] at ep2 eq2 hc2 em2 ee2
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at em1 ee1 em2 ee2
  have hd : ¬ (p.ofLp 0 - q.ofLp 0 = 0 ∧ p.ofLp 1 - q.ofLp 1 = 0) := fun h =>
    hpq (pfs_ext (by linarith [h.1]) (by linarith [h.2]))
  have hA1 : (p.ofLp 0 - q.ofLp 0) * Real.cos θ1 + (p.ofLp 1 - q.ofLp 1) * Real.sin θ1 = 0 := by
    linear_combination ep1 - eq1
  have hA2 : (p.ofLp 0 - q.ofLp 0) * Real.cos θ2 + (p.ofLp 1 - q.ofLp 1) * Real.sin θ2 = 0 := by
    linear_combination ep2 - eq2
  have hP1 := mul_pos hρ1 hcos
  have hP2 := mul_pos hρ2 hcos
  rcases pfs_perp hd hA1 hA2 with ⟨hc, hs⟩ | ⟨hc, hs⟩
  swap
  · exfalso
    rw [hc, hs] at ep2 hc2
    have : (0 : ℝ) = ρ1 * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) +
        ρ2 * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
      linear_combination ep1 - hc1 + ep2 - hc2
    linarith
  rw [hc, hs] at ep2 hc2 em2 ee2
  have hA : ρ2 * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) = ρ1 * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
    linear_combination (ep1 - hc1) - (ep2 - hc2)
  have k1 : s1 * (-((m.ofLp 0 - (center S).ofLp 0) / dist m (center S) -
        (e.ofLp 0 - (center S).ofLp 0) / dist e (center S)) * Real.sin θ1 +
      ((m.ofLp 1 - (center S).ofLp 1) / dist m (center S) -
        (e.ofLp 1 - (center S).ofLp 1) / dist e (center S)) * Real.cos θ1) =
      2 * (ρ1 * Real.cos (Real.pi / ((8 : ℕ) : ℝ))) := by
    linear_combination em1 + ee1
  have k2 : s2 * (-((m.ofLp 0 - (center S).ofLp 0) / dist m (center S) -
        (e.ofLp 0 - (center S).ofLp 0) / dist e (center S)) * Real.sin θ1 +
      ((m.ofLp 1 - (center S).ofLp 1) / dist m (center S) -
        (e.ofLp 1 - (center S).ofLp 1) / dist e (center S)) * Real.cos θ1) =
      2 * (ρ2 * Real.cos (Real.pi / ((8 : ℕ) : ℝ))) := by
    linear_combination em2 + ee2
  have hX : (-((m.ofLp 0 - (center S).ofLp 0) / dist m (center S) -
        (e.ofLp 0 - (center S).ofLp 0) / dist e (center S)) * Real.sin θ1 +
      ((m.ofLp 1 - (center S).ofLp 1) / dist m (center S) -
        (e.ofLp 1 - (center S).ofLp 1) / dist e (center S)) * Real.cos θ1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at k1
    linarith
  have hs12 : s1 = s2 := mul_right_cancel₀ hX (by rw [k1, k2, hA])
  rw [hT1, hT2]
  refine Finset.image_congr fun x hx => ?_
  by_cases hxM : x ∈ M
  · rw [hg1 x hxM, hg2 x hxM, hs12]
  · rw [hf1 x hx hxM, hf2 x hx hxM]

/-- The case split of Lemma 5.2.21: the still points either give `pfsGood` data (Lemma 5.2.14) or
flat data `d8fGood`. -/
theorem d8f_cases {S M T : Finset P} (dir : Bool) (h8 : S.card = 8) (hH : ¬ IsHalfDisk S)
    (hMS : M ⊆ S) (hK : (S \ M).card = 4)
    (hsym : ∀ x ∈ S, x ∉ M → center S - (x - center S) ∈ S ∧ center S - (x - center S) ∉ M)
    (hT : T ∈ pfsComp S M)
    (hnc : ¬ (∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
        ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
          p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q))
    (hflat : ∀ y ∈ T \ (S \ M), ∀ z ∈ T \ (S \ M),
        dist y (if dir then foot S y else antiFoot S y) =
          dist z (if dir then foot S z else antiFoot S z)) :
    (∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S, ∃ dj < 8, ∃ dk < 8,
        pfsGood T p1 p2 p3 p5 dj dk) ∨
      (∃ p ∈ S, ∃ q ∈ S, ∃ m ∈ S, ∃ e ∈ S, d8fGood S M T p q m e) := by
  have hc8 : T.card = 8 := (pfs_card hT).trans h8
  have hS6 : 6 ≤ S.card := by omega
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hT.1
  have hT' := hT
  obtain ⟨-, g, hinj, hTe, hfix, hrayM⟩ := hT'
  have hρ := hms.1
  obtain ⟨i, p, q, hpS, hqS, hpM, hqM, hpE, hqE, hpq⟩ : ∃ (i : ℕ) (p q : P), p ∈ S ∧ q ∈ S ∧
      p ∉ M ∧ q ∉ M ∧ p ∈ supEdge o ρ φ T.card (2 * i + pm) ∧
      q ∈ supEdge o ρ φ T.card (2 * i + pm) ∧ p ≠ q := by
    by_contra hno
    exact hnc ⟨o, ρ, φ, pm, hms, fun i p q hp hq hpM hqM hpE hqE =>
      by_contra fun hne => hno ⟨i, p, q, hp, hq, hpM, hqM, hpE, hqE, hne⟩⟩
  rw [hc8] at hpE hqE
  have hstill : ∀ x ∈ S, x ∉ M → x ∈ T := fun x hx hxM => by
    rw [hTe]; exact Finset.mem_image.2 ⟨x, hx, hfix x hx hxM⟩
  obtain ⟨hσpS, hσpM⟩ := hsym p hpS hpM
  obtain ⟨hσqS, hσqM⟩ := hsym q hqS hqM
  have hin : ∀ E, inner ℝ (center S - o) (polyEdgesNormal φ 8 E) <
      ρ * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
    intro E
    have := pfs_inside hS6 hH hT hms E
    rwa [hc8] at this
  have ep := supUnique_sv_eq o ρ φ 8 _ hpE
  have eqq := supUnique_sv_eq o ρ φ 8 _ hqE
  have hσv : ∀ x : P, inner ℝ (center S - (x - center S) - o) (polyEdgesNormal φ 8 (2 * i + pm)) =
      2 * inner ℝ (center S - o) (polyEdgesNormal φ 8 (2 * i + pm)) -
        inner ℝ (x - o) (polyEdgesNormal φ 8 (2 * i + pm)) := by
    intro x
    rw [show center S - (x - center S) - o = (2 : ℝ) • (center S - o) - (x - o) by
        rw [two_smul]; abel, inner_sub_left, real_inner_smul_left]
  have hσpv : inner ℝ (center S - (p - center S) - o) (polyEdgesNormal φ 8 (2 * i + pm)) <
      ρ * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
    rw [hσv]; linarith [hin (2 * i + pm)]
  have hσqv : inner ℝ (center S - (q - center S) - o) (polyEdgesNormal φ 8 (2 * i + pm)) <
      ρ * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) := by
    rw [hσv]; linarith [hin (2 * i + pm)]
  obtain ⟨j, hj⟩ := supUnique_cover (by omega : 6 ≤ T.card) hms (hstill _ hσpS hσpM)
  obtain ⟨k, hk⟩ := supUnique_cover (by omega : 6 ≤ T.card) hms (hstill _ hσqS hσqM)
  rw [hc8] at hj hk
  have hoff : ∀ (x : P) (l : ℕ), x ∈ supEdge o ρ φ 8 l →
      inner ℝ (x - o) (polyEdgesNormal φ 8 (2 * i + pm)) <
        ρ * Real.cos (Real.pi / ((8 : ℕ) : ℝ)) → l % 8 ≠ (2 * i + pm) % 8 := by
    intro x l hx hlt h
    rw [supUnique_edge_mod o ρ φ (by norm_num) h] at hx
    have := supUnique_sv_eq o ρ φ 8 _ hx
    linarith
  have hji := hoff _ _ hj hσpv
  have hki := hoff _ _ hk hσqv
  have hpσp : p ≠ center S - (p - center S) := fun h => by rw [← h] at hσpv; linarith
  have hqσp : q ≠ center S - (p - center S) := fun h => by rw [← h] at hσpv; linarith
  have hpσq : p ≠ center S - (q - center S) := fun h => by rw [← h] at hσqv; linarith
  have hqσq : q ≠ center S - (q - center S) := fun h => by rw [← h] at hσqv; linarith
  have hσpq : center S - (p - center S) ≠ center S - (q - center S) := fun h =>
    hpq (sub_left_inj.1 (sub_right_inj.1 h))
  by_cases hjk : (2 * k + pm) % 8 = (2 * j + pm) % 8
  swap
  · left
    refine ⟨p, hpS, q, hqS, _, hσpS, _, hσqS, (2 * j + pm + 8 * (2 * i + pm) - (2 * i + pm)) % 8,
      Nat.mod_lt _ (by norm_num), (2 * k + pm + 8 * (2 * i + pm) - (2 * i + pm)) % 8,
      Nat.mod_lt _ (by norm_num), ?_⟩
    unfold pfsGood
    rw [hc8]
    exact ⟨o, ρ, φ, pm, 2 * i + pm, 2 * j + pm, 2 * k + pm, hms, by omega, by omega, hji, hki, hjk,
      hpq, hpE, hqE, hj, hk, rfl, rfl⟩
  -- the reflected still points share a marked edge: it is the opposite one
  rw [supUnique_edge_mod o ρ φ (by norm_num) hjk] at hk
  have esp := supUnique_sv_eq o ρ φ 8 _ hj
  have esq := supUnique_sv_eq o ρ φ 8 _ hk
  rw [pfs_nrm] at esp esq ep eqq hσpv
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ,
      θ = φ + Real.pi * (2 * ((2 * i + pm : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨θj, hθj⟩ : ∃ θ : ℝ,
      θ = φ + Real.pi * (2 * ((2 * j + pm : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hθ] at ep eqq hσpv
  rw [← hθj] at esp esq
  simp only [PiLp.sub_apply] at esp esq hσpv
  have hd : ¬ (p.ofLp 0 - q.ofLp 0 = 0 ∧ p.ofLp 1 - q.ofLp 1 = 0) := fun h =>
    hpq (pfs_ext (by linarith [h.1]) (by linarith [h.2]))
  have hA : (p.ofLp 0 - q.ofLp 0) * Real.cos θ + (p.ofLp 1 - q.ofLp 1) * Real.sin θ = 0 := by
    linear_combination ep - eqq
  have hB : (p.ofLp 0 - q.ofLp 0) * Real.cos θj + (p.ofLp 1 - q.ofLp 1) * Real.sin θj = 0 := by
    linear_combination esq - esp
  rcases pfs_perp hd hA hB with ⟨hcj, hsj⟩ | ⟨hcj, hsj⟩
  · exfalso
    rw [hcj, hsj] at esp
    linarith
  rw [hcj, hsj] at esp esq
  have hc0 : ((center S).ofLp 0 - o.ofLp 0) * Real.cos θ +
      ((center S).ofLp 1 - o.ofLp 1) * Real.sin θ = 0 := by
    linear_combination (-1 / 2 : ℝ) * (esp - ep)
  -- no still point lies on the two remaining marked edges
  have hnoK : ∀ l, (l = 2 * i + pm + 2 ∨ l = 2 * i + pm + 6) → ∀ x ∈ S, x ∉ M →
      x ∉ supEdge o ρ φ 8 l := by
    intro l hl x hxS hxM hxE
    have hpair : ¬ (center S - (p - center S) ∈ supEdge o ρ φ 8 l ∧
        center S - (q - center S) ∈ supEdge o ρ φ 8 l) := by
      rintro ⟨f1, f2⟩
      have g1 := supUnique_sv_eq o ρ φ 8 _ f1
      have g2 := supUnique_sv_eq o ρ φ 8 _ f2
      rcases hl with rfl | rfl
      · rw [d8f_n2, ← hθ] at g1 g2
        simp only [PiLp.sub_apply] at g1 g2
        exact hd (d8f_pq (a := θ) hA (by linear_combination g1 - g2))
      · rw [d8f_n6, ← hθ] at g1 g2
        simp only [PiLp.sub_apply] at g1 g2
        exact hd (d8f_pq (a := θ) hA (by linear_combination g2 - g1))
    have hxp : x ≠ p := fun h => by
      rw [h] at hxE
      have := supUnique_idx (k := 2 * i + pm) (l := l) o φ (by norm_num) (by norm_num) hρ
        (by omega) hpE hxE
      omega
    have hxq : x ≠ q := fun h => by
      rw [h] at hxE
      have := supUnique_idx (k := 2 * i + pm) (l := l) o φ (by norm_num) (by norm_num) hρ
        (by omega) hqE hxE
      omega
    have hxσp : x ≠ center S - (p - center S) := fun h => by
      rw [h] at hxE
      have hidx := supUnique_idx (k := 2 * j + pm) (l := l) o φ (by norm_num) (by norm_num) hρ
        (by omega) hj hxE
      exact hpair ⟨hxE, by rw [supUnique_edge_mod o ρ φ (by norm_num) hidx]; exact hk⟩
    have hxσq : x ≠ center S - (q - center S) := fun h => by
      rw [h] at hxE
      have hidx := supUnique_idx (k := 2 * j + pm) (l := l) o φ (by norm_num) (by norm_num) hρ
        (by omega) hk hxE
      exact hpair ⟨by rw [supUnique_edge_mod o ρ φ (by norm_num) hidx]; exact hj, hxE⟩
    exact d8f_five hK (Finset.mem_sdiff.2 ⟨hxS, hxM⟩) (Finset.mem_sdiff.2 ⟨hpS, hpM⟩)
      (Finset.mem_sdiff.2 ⟨hqS, hqM⟩) (Finset.mem_sdiff.2 ⟨hσpS, hσpM⟩)
      (Finset.mem_sdiff.2 ⟨hσqS, hσqM⟩) hxp hxq hxσp hxσq hpq hpσp hpσq hqσp hqσq hσpq
  -- so the remaining two marked edges hold movers
  have hmov : ∀ a, (a = i + 1 ∨ a = i + 3) → ∃ x ∈ M, x ∈ S ∧ g x ∈ supEdge o ρ φ 8 (2 * a + pm) := by
    intro a ha
    obtain ⟨y, hyT, hyE⟩ := d8f_pt hms a
    rw [hc8] at hyE
    rw [hTe] at hyT
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hyT
    by_cases hxM : x ∈ M
    · exact ⟨x, hxM, hxS, hyE⟩
    · rw [hfix x hxS hxM] at hyE
      exact absurd hyE (hnoK (2 * a + pm) (by omega) x hxS hxM)
  obtain ⟨m, hmM, hmS, hgm⟩ := hmov (i + 1) (Or.inl rfl)
  obtain ⟨e, heM, heS, hge⟩ := hmov (i + 3) (Or.inr rfl)
  rw [show 2 * (i + 1) + pm = 2 * i + pm + 2 by ring] at hgm
  rw [show 2 * (i + 3) + pm = 2 * i + pm + 6 by ring] at hge
  -- flatness: one distance from the centre for all movers
  have hR : 0 < radius S := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact radius_pos ha hb hab
  have hpos : ∀ x ∈ M, 0 < dist x (center S) ∧ radius S / 3 ≤ dist (g x) (center S) ∧
      dist (g x) (center S) ≤ radius S ∧
      g x = center S + (dist (g x) (center S) / dist x (center S)) • (x - center S) := by
    intro x hx
    obtain ⟨κ, hκ, hke, hlo, hhi⟩ := hrayM x hx
    have hx0 : 0 < dist x (center S) := by
      by_contra h0
      have hxc : x = center S := dist_le_zero.1 (not_lt.1 h0)
      rw [hxc] at hke hlo
      rw [sub_self, smul_zero, sub_eq_zero] at hke
      rw [hke, dist_self] at hlo
      linarith
    exact ⟨hx0, hlo, hhi, d8f_ray hκ hke hx0⟩
  have hTK : ∀ y ∈ M, g y ∈ T \ (S \ M) := by
    intro y hy
    refine Finset.mem_sdiff.2 ⟨by rw [hTe]; exact Finset.mem_image_of_mem g (hMS hy), fun h => ?_⟩
    obtain ⟨hwS, hwM⟩ := Finset.mem_sdiff.1 h
    have := hinj (hMS hy) hwS (hfix _ hwS hwM).symm
    rw [← this] at hwM
    exact hwM hy
  have hflatd : ∀ x ∈ M, dist (g x) (center S) = dist (g m) (center S) := by
    intro x hx
    have h := hflat _ (hTK x hx) _ (hTK m hmM)
    obtain ⟨-, hxl, hxh, -⟩ := hpos x hx
    obtain ⟨-, hml, hmh, -⟩ := hpos m hmM
    have hx0 : 0 < dist (g x) (center S) := by linarith
    have hm0 : 0 < dist (g m) (center S) := by linarith
    cases dir
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, d8f_antid hx0 hxl,
        d8f_antid hm0 hml] at h
      linarith
    · rw [ite_eq_left rfl, ite_eq_left rfl, d8f_footd hx0 hxh, d8f_footd hm0 hmh] at h
      linarith
  have hgform : ∀ x ∈ M, g x = center S + (dist (g m) (center S) / dist x (center S)) •
      (x - center S) := fun x hx => by
    rw [← hflatd x hx]; exact (hpos x hx).2.2.2
  right
  refine ⟨p, hpS, q, hqS, m, hmS, e, heS, hmM, heM, g, dist (g m) (center S), hTe, hfix, hgform,
    o, ρ, φ, pm, i, hρ, hpq, hpE, hqE, ?_, hgm, hge⟩
  rw [pfs_nrm, ← hθ]
  exact hc0

/-- Lemma 5.2.21 (flat case): for eight points `S`, not a half-disk, `M ⊆ S` with four still points `S \ M` closed under reflection through the centre, only finitely many completions `T ∈ pfsComp S M` are non-`nc` and flat (all movers' images equidistant from the foot or anti-foot, by `dir`). Proof: `d8f_cases` splits into `pfsGood` data (`pfs_unique`) or `d8fGood` data (`d8f_unique`), each a finite family. -/
theorem d8_flat_fin {S M : Finset P} (dir : Bool) (h8 : S.card = 8) (hH : ¬ IsHalfDisk S)
    (hMS : M ⊆ S) (hK : (S \ M).card = 4)
    (hsym : ∀ x ∈ S, x ∉ M → center S - (x - center S) ∈ S ∧ center S - (x - center S) ∉ M) :
    {T : Finset P | T ∈ pfsComp S M ∧
      ¬ (∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
        ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
          p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q) ∧
      ∀ y ∈ T \ (S \ M), ∀ z ∈ T \ (S \ M),
        dist y (if dir then foot S y else antiFoot S y) =
          dist z (if dir then foot S z else antiFoot S z)}.Finite := by
  have hS6 : 6 ≤ S.card := by omega
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range 8 ×ˢ Finset.range 8
  set D' : Finset (P × P × P × P) := S ×ˢ S ×ˢ S ×ˢ S
  have hA : (⋃ d ∈ (D : Set (P × P × P × P × ℕ × ℕ)), {T | T ∈ pfsComp S M ∧
      pfsGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}).Finite :=
    D.finite_toSet.biUnion fun d _ => Set.Subsingleton.finite fun T1 h1 T2 h2 =>
      pfs_unique hS6 hH h1.1 h2.1 h1.2 h2.2
  have hB : (⋃ d ∈ (D' : Set (P × P × P × P)),
      {T | d8fGood S M T d.1 d.2.1 d.2.2.1 d.2.2.2}).Finite :=
    D'.finite_toSet.biUnion fun d _ => Set.Subsingleton.finite fun T1 h1 T2 h2 =>
      d8f_unique h1 h2
  refine (hA.union hB).subset ?_
  rintro T ⟨hT, hnc, hflat⟩
  rcases d8f_cases dir h8 hH hMS hK hsym hT hnc hflat with
    ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ | ⟨p, hp, q, hq, m, hm, e, he, hg⟩
  · left
    simp only [Set.mem_iUnion]
    exact ⟨(p1, p2, p3, p5, dj, dk), by simp [D, hp1, hp2, hp3, hp5, hdj, hdk], hT, hg⟩
  · right
    simp only [Set.mem_iUnion]
    exact ⟨(p, q, m, e), by simp [D', hp, hq, hm, he], hg⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
