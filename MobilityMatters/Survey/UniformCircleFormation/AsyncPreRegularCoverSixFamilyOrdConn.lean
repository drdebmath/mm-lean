module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyHex
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyBuild
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyType
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyRays

@[expose] public section

/-!
# n = 6 companion continuum: the level set of each mover is order-connected (#1204 piece V)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (intervals `aa'`, `bb'`).
Subtask of #1204 (#1185 G2), conditional on the common hexagon type (`SixHexType`, piece U).

| Source | Lean name | Status |
| --- | --- | --- |
| the level set of each mover is order-connected | `sixLevels_ordConnected` | PROVED (CONDITIONAL: hypothesis `SixHexType`, piece U) |
| edge incidences survive convex interpolation of hexagons | `oc_edge`, `oc_fix` | PROVED |
| data of a companion completion through a moved point | `oc_gk`, `oc_data` | PROVED |

Proof: `M = {a, b}` (`sixFamily_pair`), and by symmetry `m = a`. Two levels `u1 < u2` of `a` come
from companion completions `T1`, `T2`; their moved points are `{qa_i, qb_i}` on the rays of `a`, `b`
(`sixFamily_rays`, the radial-completion map), with hexagons `(o_i, ρ_i, φ0)` of the common type
(`SixHexType`). For `t ∈ [0, 1]` with `u = t u1 + (1 - t) u2` the convex combinations of the
centres, radii and moved points satisfy the same linear edge constraints (`supUnique_sv_eq`,
`supUnique_sv_le`, `hex_edge_of_ineq`); the moved points stay on their rays with level
`t u1 + (1 - t) u2` (inside the window), are distinct (else `qb1` would lie on the ray of `a`), and
`sixFamily_build` gives a companion completion with the mover at level `u`.
Axioms: propext, Classical.choice, Quot.sound (plus those of the imported stubs).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The interpolated radius `t * r1 + (1 - t) * r2` is positive for `t ∈ [0, 1]` when both radii are. Supplies the positivity hypothesis of `hex_edge_of_ineq` in the convex interpolation of hexagons (`oc_edge`, `oc_fix`). -/
theorem oc_pos {r1 r2 t : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < t * r1 + (1 - t) * r2 := by
  rcases ht0.lt_or_eq with h | h
  · have := mul_pos h h1
    have := mul_nonneg (sub_nonneg.2 ht1) h2.le
    linarith
  · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
    exact h2

/-- Edge incidences survive convex interpolation: if `x1` lies on edge `k` of the hexagon `(o1, ρ1, φ)` and `x2` on edge `k` of `(o2, ρ2, φ)` (same phase and edge index), then `t • x1 + (1 - t) • x2` lies on edge `k` of the hexagon `(t • o1 + (1 - t) • o2, t * ρ1 + (1 - t) * ρ2, φ)` for `t ∈ [0, 1]`. The defining line equation and two half-plane inequalities of `hex_edge_of_ineq` are affine in `(x, o, ρ)`, so they are preserved. -/
theorem oc_edge {o1 o2 x1 x2 : P} {ρ1 ρ2 t : ℝ} (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (φ : ℝ) (k : ℕ) (h1 : x1 ∈ supEdge o1 ρ1 φ 6 k)
    (h2 : x2 ∈ supEdge o2 ρ2 φ 6 k) :
    t • x1 + (1 - t) • x2 ∈ supEdge (t • o1 + (1 - t) • o2) (t * ρ1 + (1 - t) * ρ2) φ 6 k := by
  have hd : t • x1 + (1 - t) • x2 - (t • o1 + (1 - t) • o2) =
      t • (x1 - o1) + (1 - t) • (x2 - o2) := by module
  have key : ∀ j, inner ℝ (t • x1 + (1 - t) • x2 - (t • o1 + (1 - t) • o2))
      (polyEdgesNormal φ 6 j) = t * inner ℝ (x1 - o1) (polyEdgesNormal φ 6 j) +
        (1 - t) * inner ℝ (x2 - o2) (polyEdgesNormal φ 6 j) := by
    intro j
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1t := sub_nonneg.2 ht1
  apply hex_edge_of_ineq _ (oc_pos hρ1 hρ2 ht0 ht1)
  · rw [key, supUnique_sv_eq _ _ _ _ _ h1, supUnique_sv_eq _ _ _ _ _ h2]
    ring
  · rw [key]
    have a1 := supUnique_sv_le o1 φ (by norm_num) hρ1 (k + 1) k h1
    have a2 := supUnique_sv_le o2 φ (by norm_num) hρ2 (k + 1) k h2
    nlinarith [mul_le_mul_of_nonneg_left a1 ht0, mul_le_mul_of_nonneg_left a2 h1t]
  · rw [key]
    have a1 := supUnique_sv_le o1 φ (by norm_num) hρ1 (k + 5) k h1
    have a2 := supUnique_sv_le o2 φ (by norm_num) hρ2 (k + 5) k h2
    nlinarith [mul_le_mul_of_nonneg_left a1 ht0, mul_le_mul_of_nonneg_left a2 h1t]

/-- A point common to edge `k` of two hexagons of the same phase stays on edge `k` of every convex interpolation of them. Special case of `oc_edge` at `x1 = x2`; it keeps the fixed points of the companion completion (edges 0 and 2) on their edges after interpolation. -/
theorem oc_fix {o1 o2 x : P} {ρ1 ρ2 t : ℝ} (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (φ : ℝ) (k : ℕ) (h1 : x ∈ supEdge o1 ρ1 φ 6 k)
    (h2 : x ∈ supEdge o2 ρ2 φ 6 k) :
    x ∈ supEdge (t • o1 + (1 - t) • o2) (t * ρ1 + (1 - t) * ρ2) φ 6 k := by
  have h := oc_edge hρ1 hρ2 ht0 ht1 φ k h1 h2
  rwa [← add_smul, add_sub_cancel, one_smul] at h

/-- Radial rescaling of distances: if `q - c = k • (v - c)` with `k > 0`, then `dist q c = k * ‖v - c‖`. Reads the level of an interpolated moved point from its ray coefficient. -/
theorem oc_norm {q v c : P} {k : ℝ} (hk : 0 < k) (h : q - c = k • (v - c)) :
    dist q c = k * ‖v - c‖ := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hk.le]

/-- A moved point of a radial completion that is not on the ray of `b` is the image of `a`. -/
theorem oc_gk {S M T : Finset P} {a b q : P} (hM : M = {a, b}) (hT : T ∈ radialCompletions S M)
    (hq : q ∈ T \ (S \ M)) (hnb : ¬ OnRay (center S) b q) :
    ∃ k : ℝ, 0 < k ∧ q - center S = k • (a - center S) ∧
      radius S / 3 ≤ dist q (center S) ∧ dist q (center S) ≤ radius S := by
  obtain ⟨-, g, -, rfl, hfix, hmv⟩ := hT
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hq).1
  have hq2 := (Finset.mem_sdiff.1 hq).2
  have hxM : x ∈ M := by
    by_contra h
    exact hq2 (by rw [hfix x hx h]; exact Finset.mem_sdiff.2 ⟨hx, h⟩)
  have hxM' := hxM
  rw [hM] at hxM'
  rcases Finset.mem_insert.1 hxM' with rfl | h
  · exact hmv x hxM
  · obtain rfl := Finset.mem_singleton.1 h
    obtain ⟨k, hk, he, -⟩ := hmv x hxM
    exact absurd ⟨k, hk.le, sub_eq_iff_eq_add'.1 he⟩ hnb

/-- The data of a companion completion through a moved point on the ray of `a`. -/
theorem oc_data {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {a b : P} (hab : a ≠ b) (hM : M = {a, b})
    {T : Finset P} (hT : T ∈ sixCompanion S M) {p : P} (hp : p ∈ T \ (S \ M))
    (hray : OnRay (center S) a p) :
    ∃ qb : P, T \ (S \ M) = {p, qb} ∧ ¬ OnRay (center S) a qb ∧
      (∃ k : ℝ, 0 < k ∧ p - center S = k • (a - center S) ∧
        radius S / 3 ≤ dist p (center S) ∧ dist p (center S) ≤ radius S) ∧
      (∃ k : ℝ, 0 < k ∧ qb - center S = k • (b - center S) ∧
        radius S / 3 ≤ dist qb (center S) ∧ dist qb (center S) ≤ radius S) := by
  obtain ⟨qa, qb, hE, -, -, -, -, hna, hnb⟩ := sixFamily_rays h6 hC h4 hjob hinf hab hM hT
  have hpq : p = qa := by
    rw [hE] at hp
    rcases Finset.mem_insert.1 hp with h | h
    · exact h
    · rw [Finset.mem_singleton.1 h] at hray
      exact absurd hray hna
  rw [hpq] at hp ⊢
  refine ⟨qb, hE, hna, oc_gk hM hT.1 hp hnb, ?_⟩
  exact oc_gk (by rw [hM, Finset.pair_comm]) hT.1 (by rw [hE]; simp) hna

/-- The level set of the mover `a` is order-connected (case `m = a`). -/
theorem oc_main {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {a b : P} (hab : a ≠ b) (hM : M = {a, b})
    {φ0 : ℝ} {A1 A2 : Finset P} (hA1c : A1.card = 2) (hA2c : A2.card = 2) (hA : A1 ∪ A2 = S \ M)
    (hH : ∀ T ∈ sixCompanion S M, ∃ (o : P) (ρ : ℝ), IsMarkedSupporting T o ρ φ0 0 ∧
      (∀ x ∈ A1, x ∈ supEdge o ρ φ0 6 0) ∧ (∀ x ∈ A2, x ∈ supEdge o ρ φ0 6 2) ∧
      (∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ0 6 4)) :
    (sixLevels S M a).OrdConnected := by
  refine ⟨fun u1 hu1 u2 hu2 u hu => ?_⟩
  obtain ⟨T1, hT1, p1, hp1, hp1c, hr1, rfl⟩ := hu1
  obtain ⟨T2, hT2, p2, hp2, hp2c, hr2, rfl⟩ := hu2
  rcases (hu.1.trans hu.2).eq_or_lt with heq | hlt
  · have : u = dist p1 (center S) := by linarith [hu.1, hu.2]
    exact ⟨T1, hT1, p1, hp1, hp1c, hr1, this⟩
  obtain ⟨qb1, hE1, hna1, ⟨ka1, hka1, hpa1, hw1l, hw1h⟩, ⟨kb1, hkb1, hpb1, hv1l, hv1h⟩⟩ :=
    oc_data h6 hC h4 hjob hinf hab hM hT1 hp1 hr1
  obtain ⟨qb2, hE2, -, ⟨ka2, hka2, hpa2, hw2l, hw2h⟩, ⟨kb2, hkb2, hpb2, hv2l, hv2h⟩⟩ :=
    oc_data h6 hC h4 hjob hinf hab hM hT2 hp2 hr2
  obtain ⟨o1, ρ1, hMk1, hx1, hy1, hm1⟩ := hH T1 hT1
  obtain ⟨o2, ρ2, hMk2, hx2, hy2, hm2⟩ := hH T2 hT2
  have hρ1 : 0 < ρ1 := hMk1.1
  have hρ2 : 0 < ρ2 := hMk2.1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (dist p2 (center S) - u) /
      (dist p2 (center S) - dist p1 (center S)) := ⟨_, rfl⟩
  have hden : 0 < dist p2 (center S) - dist p1 (center S) := sub_pos.2 hlt
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith [hu.2]) hden.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    linarith [hu.1]
  have htu : t * dist p1 (center S) + (1 - t) * dist p2 (center S) = u := by
    have h := div_mul_cancel₀ (dist p2 (center S) - u) hden.ne'
    rw [← ht] at h
    linear_combination -h
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hca : 0 < t * ka1 + (1 - t) * ka2 := oc_pos hka1 hka2 ht0 ht1
  have hcb : 0 < t * kb1 + (1 - t) * kb2 := oc_pos hkb1 hkb2 ht0 ht1
  have hqa : t • p1 + (1 - t) • p2 - center S = (t * ka1 + (1 - t) * ka2) • (a - center S) := by
    have e : t • p1 + (1 - t) • p2 - center S =
        t • (p1 - center S) + (1 - t) • (p2 - center S) := by module
    rw [e, hpa1, hpa2]
    module
  have hqb : t • qb1 + (1 - t) • qb2 - center S =
      (t * kb1 + (1 - t) * kb2) • (b - center S) := by
    have e : t • qb1 + (1 - t) • qb2 - center S =
        t • (qb1 - center S) + (1 - t) • (qb2 - center S) := by module
    rw [e, hpb1, hpb2]
    module
  have hdqa : dist (t • p1 + (1 - t) • p2) (center S) =
      t * dist p1 (center S) + (1 - t) * dist p2 (center S) := by
    rw [oc_norm hca hqa, oc_norm hka1 hpa1, oc_norm hka2 hpa2]
    ring
  have hdqb : dist (t • qb1 + (1 - t) • qb2) (center S) =
      t * dist qb1 (center S) + (1 - t) * dist qb2 (center S) := by
    rw [oc_norm hcb hqb, oc_norm hkb1 hpb1, oc_norm hkb2 hpb2]
    ring
  have hqab : t • p1 + (1 - t) • p2 ≠ t • qb1 + (1 - t) • qb2 := by
    intro hE
    have hEq : (t * ka1 + (1 - t) * ka2) • (a - center S) =
        (t * kb1 + (1 - t) * kb2) • (b - center S) := by rw [← hqa, ← hqb, hE]
    have hb : b - center S =
        ((t * ka1 + (1 - t) * ka2) / (t * kb1 + (1 - t) * kb2)) • (a - center S) := by
      rw [div_eq_inv_mul, mul_smul, hEq, inv_smul_smul₀ hcb.ne']
    apply hna1
    refine ⟨kb1 * ((t * ka1 + (1 - t) * ka2) / (t * kb1 + (1 - t) * kb2)),
      (mul_pos hkb1 (div_pos hca hcb)).le, ?_⟩
    rw [← smul_smul, ← hb, ← hpb1]
    abel
  have hqb1 : qb1 ∈ T1 \ (S \ M) := by rw [hE1]; simp
  have hqb2 : qb2 ∈ T2 \ (S \ M) := by rw [hE2]; simp
  obtain ⟨hTc, hTm⟩ := sixFamily_build h6 hC h4 hjob hinf hab hM hA1c hA2c hA
    (oc_pos hρ1 hρ2 ht0 ht1) hqab
    (fun x hx => oc_fix hρ1 hρ2 ht0 ht1 φ0 0 (hx1 x hx) (hx2 x hx))
    (fun x hx => oc_fix hρ1 hρ2 ht0 ht1 φ0 2 (hy1 x hx) (hy2 x hx))
    (oc_edge hρ1 hρ2 ht0 ht1 φ0 4 (hm1 p1 hp1) (hm2 p2 hp2))
    (oc_edge hρ1 hρ2 ht0 ht1 φ0 4 (hm1 qb1 hqb1) (hm2 qb2 hqb2))
    ⟨_, hca, hqa, by
      rw [hdqa]
      nlinarith [mul_le_mul_of_nonneg_left hw1l ht0, mul_le_mul_of_nonneg_left hw2l h1t], by
      rw [hdqa]
      nlinarith [mul_le_mul_of_nonneg_left hw1h ht0, mul_le_mul_of_nonneg_left hw2h h1t]⟩
    ⟨_, hcb, hqb, by
      rw [hdqb]
      nlinarith [mul_le_mul_of_nonneg_left hv1l ht0, mul_le_mul_of_nonneg_left hv2l h1t], by
      rw [hdqb]
      nlinarith [mul_le_mul_of_nonneg_left hv1h ht0, mul_le_mul_of_nonneg_left hv2h h1t]⟩
  refine ⟨_, hTc, t • p1 + (1 - t) • p2, by rw [hTm]; simp, ?_,
    ⟨_, hca.le, by rw [← hqa]; abel⟩, by rw [hdqa, htu]⟩
  intro h
  apply hp1c
  have ha : a - center S = 0 := by
    have h' := hqa
    rw [h, sub_self] at h'
    exact (smul_eq_zero.1 h'.symm).resolve_left hca.ne'
  rw [← sub_eq_zero, hpa1, ha, smul_zero]

/-- the level set of each mover is order-connected, given the common hexagon type. -/
theorem sixLevels_ordConnected {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {φ0 : ℝ} {A1 A2 : Finset P} (hU : SixHexType S M φ0 A1 A2) {m : P} (hm : m ∈ M) :
    (sixLevels S M m).OrdConnected := by
  obtain ⟨hA1c, hA2c, hA, hH⟩ := hU
  obtain ⟨a, -, b, -, hab, hM⟩ := sixFamily_pair h6 hC h4 hjob hinf
  have hmab : m = a ∨ m = b := by
    rw [hM] at hm
    simpa using hm
  rcases hmab with rfl | rfl
  · exact oc_main h6 hC h4 hjob hinf hab hM hA1c hA2c hA hH
  · exact oc_main h6 hC h4 hjob hinf hab.symm (by rw [hM, Finset.pair_comm]) hA1c hA2c hA hH

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
