module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor

@[expose] public section

/-!
# Uniform circle formation in ASYNC, n = 6 companion continuum: one moved point on each ray

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (the movers `a`, `b` slide
on their rays; companions lie on one marked edge, whose line misses the centre). Subtask of #1185
(G1).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30: a companion completion moves `a` to `qa` on ray `a`, `b` to `qb` on ray `b`, rays distinct | `sixFamily_rays` | PROVED |
| two companions are never on one ray from the centre (edge line misses the centre) | `sfr_collinear` | PROVED |

Proof: the cautious job has `M ⊆ S` (`apf_job`, `apf_select`, `apf_walker`) and `center S ∉ S`
(`pcd_job`), so `radius S > 0` (`pcd_radius_pos`). A radial completion `T = S.image g` fixes the
still points and moves `x ∈ M` to `g x - c = k (x - c)`, `k > 0`, at distance `≥ radius / 3`, hence
off the centre; `InjOn g S` gives `T \ (S \ M) = {g a, g b}`. If two distinct moved points lay on
one ray from `c`, both on one marked edge (`supUnique_sv_eq`), the edge's support value would be
attained at `c` as well, against `apf_inside`. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Two distinct points of one marked edge of a supporting polygon of a radial completion never
lie on one line `c + s (x - c)` through the centre `c` of `SED(S)` (`apf_inside`). -/
theorem sfr_collinear {S M T A : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT : T ∈ radialCompletions S M) (hA : OnMarkedEdge T A) {x p q : P} (hp : p ∈ A)
    (hq : q ∈ A) (hpq : p ≠ q) {s t : ℝ} (hps : p = center S + s • (x - center S))
    (hqt : q = center S + t • (x - center S)) : False := by
  obtain ⟨o, ρ, φ, pm, j, hms, hAe⟩ := hA
  have h1 := supUnique_sv_eq o ρ φ T.card (2 * j + pm) (hAe p hp)
  have h2 := supUnique_sv_eq o ρ φ T.card (2 * j + pm) (hAe q hq)
  have h3 := apf_inside hn6 hH hT hms (2 * j + pm)
  have e1 : p - o = (center S - o) + s • (x - center S) := by rw [hps]; abel
  have e2 : q - o = (center S - o) + t • (x - center S) := by rw [hqt]; abel
  rw [e1, inner_add_left, real_inner_smul_left] at h1
  rw [e2, inner_add_left, real_inner_smul_left] at h2
  have hst : s ≠ t := by
    intro h
    exact hpq (hps.trans (h ▸ hqt.symm))
  have hI : inner ℝ (x - center S) (polyEdgesNormal φ T.card (2 * j + pm)) = 0 := by
    have : (s - t) * inner ℝ (x - center S) (polyEdgesNormal φ T.card (2 * j + pm)) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hst
    · exact h
  rw [hI, mul_zero, add_zero] at h1
  linarith

/-- n = 6, class 4, moving class `{a, b}`: in every companion completion `T` the moved points
are `qa` on the ray of `a` and `qb` on the ray of `b` (both off the centre), and neither lies
on the other's ray (two moved points on one ray from the centre would put the centre on the line
of their marked edge, against `apf_inside`). -/
theorem sixFamily_rays {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {a b : P} (hab : a ≠ b) (hM : M = {a, b}) {T : Finset P} (hT : T ∈ sixCompanion S M) :
    ∃ qa qb : P, T \ (S \ M) = {qa, qb} ∧ qa ≠ center S ∧ qb ≠ center S ∧
      OnRay (center S) a qa ∧ OnRay (center S) b qb ∧
      ¬ OnRay (center S) a qb ∧ ¬ OnRay (center S) b qa := by
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hRpos : 0 < radius S := pcd_radius_pos hSne hcen
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hinjα := apf_alpha_inj h4 hSne
  have hMS : M ⊆ S := by
    rcases hMc with h | h <;> rw [h]
    · exact (apf_select hinjα h4).1
    · exact (apf_walker hSne hC hcen hinjα).1
  have haM : a ∈ M := by rw [hM]; simp
  have hbM : b ∈ M := by rw [hM]; simp
  have haS : a ∈ S := hMS haM
  have hbS : b ∈ S := hMS hbM
  obtain ⟨hrc, hOn⟩ := hT
  have hrc' := hrc
  obtain ⟨-, g, hinj, hTe, hfix, hray⟩ := hrc'
  obtain ⟨ka, hka, hea, hla, -⟩ := hray a haM
  obtain ⟨kb, hkb, heb, hlb, -⟩ := hray b hbM
  have hga : g a ≠ center S := by
    intro h; rw [h, dist_self] at hla; linarith
  have hgb : g b ≠ center S := by
    intro h; rw [h, dist_self] at hlb; linarith
  have hgab : g a ≠ g b := fun h => hab (hinj haS hbS h)
  have hstill : ∀ x ∈ S, x ∈ M → g x ∉ S \ M := by
    intro x hx hxM hgx
    rw [Finset.mem_sdiff] at hgx
    have e : x = g x := hinj hx hgx.1 (hfix _ hgx.1 hgx.2).symm
    exact hgx.2 (by rw [← e]; exact hxM)
  have hset : T \ (S \ M) = {g a, g b} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzT, hz⟩
      rw [hTe] at hzT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hzT
      by_cases hxM : x ∈ M
      · have hxM' := hxM
        rw [hM] at hxM'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxM'
        rcases hxM' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hfix x hx hxM] at hz
        exact (hz ⟨hx, hxM⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨hTe ▸ Finset.mem_image_of_mem g haS, by
          simpa only [Finset.mem_sdiff] using hstill a haS haM⟩
      · exact ⟨hTe ▸ Finset.mem_image_of_mem g hbS, by
          simpa only [Finset.mem_sdiff] using hstill b hbS hbM⟩
  have hmemA : g a ∈ T \ (S \ M) := by rw [hset]; simp
  have hmemB : g b ∈ T \ (S \ M) := by rw [hset]; simp
  have hpa : g a = center S + ka • (a - center S) := by rw [← hea]; abel
  have hpb : g b = center S + kb • (b - center S) := by rw [← heb]; abel
  refine ⟨g a, g b, hset, hga, hgb, ⟨ka, hka.le, hpa⟩, ⟨kb, hkb.le, hpb⟩, ?_, ?_⟩
  · rintro ⟨t, -, ht⟩
    exact sfr_collinear (by omega) hH hrc hOn hmemA hmemB hgab hpa ht
  · rintro ⟨t, -, ht⟩
    exact sfr_collinear (by omega) hH hrc hOn hmemB hmemA hgab.symm hpb ht

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
