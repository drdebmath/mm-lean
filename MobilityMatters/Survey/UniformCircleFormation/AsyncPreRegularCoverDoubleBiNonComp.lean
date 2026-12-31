module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiCenter
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiPolyFinite

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, non-companion Double-biangular completions

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (with Lemma 5.2.3,
Obs. 5.2.6, Lemma 5.2.7, Obs. 5.2.13). Subtask of #1127 (#1109).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (at most one Pre-regular configuration in which sliding points are not companions; here: finitely many) | `dbf_noncomp_finite` | PROVED from `dbf_center` (#1348), `dbf_poly_finite` (#1349) |
| Lemma 5.2.3 (a sliding point meets the supporting polygon once: the polygon determines the completion) | `dbf_poly_det` | PROVED |

Proof. Every non-companion completion has a marked supporting polygon centred at the centre of
`SED(S)` (`dbf_center`) whose (radius, rotation) lies in a finite set (`dbf_poly_finite`); two
completions with the same polygon coincide (`dbf_poly_det`: the centre of `SED(S)` lies strictly
inside the polygon, `pfs_inside`, so each ray meets its boundary once). Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A radial completion is determined by its marked supporting polygon: each point of `S` moves
on its own ray from the centre of `SED(S)`, which lies strictly inside the polygon
(`pfs_inside`), so the ray meets the boundary of the polygon only once (Lemma 5.2.3). -/
theorem dbf_poly_det {S M T1 T2 : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT1 : T1 ∈ pfsComp S M) (hT2 : T2 ∈ pfsComp S M) {o : P} {ρ φ : ℝ} {pm1 pm2 : ℕ}
    (hm1 : IsMarkedSupporting T1 o ρ φ pm1) (hm2 : IsMarkedSupporting T2 o ρ φ pm2) :
    T1 = T2 := by
  have hc1 := pfs_card hT1
  have hc2 := pfs_card hT2
  have hρ := hm1.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨f1, -, hT1e, -, hk1⟩ := pfs_mem hT1
  obtain ⟨f2, -, hT2e, -, hk2⟩ := pfs_mem hT2
  have heq : ∀ x ∈ S, f1 x = f2 x := by
    intro x hx
    obtain ⟨k1, hk1p, hk1e⟩ := hk1 x hx
    obtain ⟨k2, hk2p, hk2e⟩ := hk2 x hx
    have hq1 : f1 x ∈ T1 := hT1e ▸ Finset.mem_image_of_mem f1 hx
    have hq2 : f2 x ∈ T2 := hT2e ▸ Finset.mem_image_of_mem f2 hx
    obtain ⟨a1, ha1⟩ := supUnique_cover (by omega) hm1 hq1
    obtain ⟨a2, ha2⟩ := supUnique_cover (by omega) hm2 hq2
    rw [hc1] at ha1
    rw [hc2] at ha2
    have q11 := supUnique_sv_eq o ρ φ S.card _ ha1
    have q21 := supUnique_sv_le o φ hn0 hρ (2 * a1 + pm1) _ ha2
    have q22 := supUnique_sv_eq o ρ φ S.card _ ha2
    have q12 := supUnique_sv_le o φ hn0 hρ (2 * a2 + pm2) _ ha1
    have i1 := pfs_inside hn6 hH hT1 hm1 (2 * a1 + pm1)
    have i2 := pfs_inside hn6 hH hT1 hm1 (2 * a2 + pm2)
    rw [hc1] at i1 i2
    have d1 : f1 x - o = (center S - o) + k1 • (x - center S) := by rw [← hk1e]; abel
    have d2 : f2 x - o = (center S - o) + k2 • (x - center S) := by rw [← hk2e]; abel
    rw [d1, inner_add_left, real_inner_smul_left] at q11 q12
    rw [d2, inner_add_left, real_inner_smul_left] at q21 q22
    set b1 := inner ℝ (x - center S) (polyEdgesNormal φ S.card (2 * a1 + pm1))
    set b2 := inner ℝ (x - center S) (polyEdgesNormal φ S.card (2 * a2 + pm2))
    have hb1 : 0 < b1 := pos_of_mul_pos_right (by linarith : 0 < k1 * b1) hk1p.le
    have hb2 : 0 < b2 := pos_of_mul_pos_right (by linarith : 0 < k2 * b2) hk2p.le
    have hle1 : k2 ≤ k1 := le_of_mul_le_mul_right (by linarith : k2 * b1 ≤ k1 * b1) hb1
    have hle2 : k1 ≤ k2 := le_of_mul_le_mul_right (by linarith : k1 * b2 ≤ k2 * b2) hb2
    have hk : k1 = k2 := le_antisymm hle2 hle1
    rw [hk] at hk1e
    exact sub_left_inj.1 (hk1e.trans hk2e.symm)
  rw [hT1e, hT2e]
  exact Finset.image_congr fun x hx => heq x hx

theorem dbf_noncomp_finite {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x) :
    {T : Finset P | T ∈ pfsComp S M ∧ center T = center S ∧ radius T = radius S ∧
      ∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
        ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
          p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) →
            p = q}.Finite := by
  obtain ⟨Φ, hΦ, hΦT⟩ := dbf_poly_finite h5 hC h2 hH hMS hMc hF
  refine Set.Finite.subset (hΦ.biUnion (t := fun q => {T | T ∈ pfsComp S M ∧
      ∃ pm, IsMarkedSupporting T (center S) q.1 q.2 pm}) fun q _ => ?_) ?_
  · apply Set.Subsingleton.finite
    rintro T1 ⟨hT1, pm1, hm1⟩ T2 ⟨hT2, pm2, hm2⟩
    exact dbf_poly_det (by omega) hH hT1 hT2 hm1 hm2
  · rintro T ⟨hT, hcT, hrT, o, ρ, φ, pm, hms, hnc⟩
    have ho := dbf_center h5 hC h2 hH hMS hMc hF hT hcT hrT hms hnc
    subst ho
    obtain ⟨q, hq, pm', hq'⟩ := hΦT T ρ φ pm hT hcT hrT hms hnc
    exact Set.mem_biUnion hq ⟨hT, pm', hq'⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
