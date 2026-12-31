module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 6 non-companion completions are finite (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1135 (sixRule_cover, #1123).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 non-companion cases (Lemmas 5.2.14, 5.2.23, 5.2.7, 5.2.3, Obs 5.2.13) | `sixNonCompanion_finite` | PROVED |
| (helper) a non-companion completion has a marked edge of two still points and two further marked edges with a still point each | `snc_exists` | PROVED |

Proof. As in `aperiodic_completions_finite` (n > 6): the moving class has at most two points
(`apf_select`, `apf_walker`), so the moved points `T \ (S \ M)` of a completion `T` are among the
at most two images of the movers. `T` has six points and a marked supporting hexagon with three
marked edges, each holding two points of `T`, every point of `T` on one of them
(`supUnique_cover`). Non-companion means the moved points do not lie on one marked edge, so every
marked edge holds at most one mover image, and some marked edge holds none (three edges, at most
two images): that edge holds two still points `p₁ ≠ p₂`, the other two edges a still point each
(`snc_exists`). These data determine `T` (`apf_unique`: the full edge fixes the rotation, three
edge lines fix centre and apothem, Obs. 5.2.13; each mover is the unique point of its ray on the
polygon since the centre of `SED(S)` lies inside every edge line, `apf_inside`). The data range over
a finite set, so the non-companion completions are finitely many. This replaces the paper's case
split (|A| = 1 or A = {r0, r2}: Lemma 5.2.14; A = {r0, r3}: Lemma 5.2.23; A = {r0, r1} not
companions: Lemmas 5.2.7, 5.2.3, Obs. 5.2.13) by one argument; only finiteness is stated, not the
paper's bounds "at most one / at most two".

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A non-companion completion of a six-point set has a marked edge holding two still points and
two further marked edges holding a still point each. -/
theorem snc_exists {S M T : Finset P} (h6 : S.card = 6) (hM2 : M.card ≤ 2)
    (hT : T ∈ sixNonCompanion S M) :
    ∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S, ∃ dj < S.card, ∃ dk < S.card,
      apfGood T p1 p2 p3 p5 dj dk := by
  obtain ⟨hrc, hnc⟩ := hT
  have hc := apf_card hrc
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hrc.1
  obtain ⟨g, -, hTe, hfix, -⟩ := apf_mem hrc
  have hev := hms.2.1
  have he2 : 2 ∣ T.card := even_iff_two_dvd.mp hev
  set G := M.image g
  have hG2 : G.card ≤ 2 := Finset.card_image_le.trans hM2
  have hnotG : ∀ t ∈ T, t ∉ G → t ∈ S := by
    intro t ht htG
    rw [hTe] at ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    by_cases hm : y ∈ M
    · exact absurd (Finset.mem_image_of_mem g hm) htG
    · rw [hfix y hy hm]; exact hy
  have hmovG : T \ (S \ M) ⊆ G := by
    intro t ht
    obtain ⟨ht, htS⟩ := Finset.mem_sdiff.1 ht
    rw [hTe] at ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    by_cases hm : y ∈ M
    · exact Finset.mem_image_of_mem g hm
    · exfalso
      apply htS
      rw [hfix y hy hm]
      exact Finset.mem_sdiff.2 ⟨hy, hm⟩
  set E : ℕ → Finset P := fun a => T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + pm)
  have hE2 : ∀ a, (E a).card = 2 := fun a => (hms.2.2 a).1
  have hdisj : ∀ a b, a < T.card / 2 → b < T.card / 2 → a ≠ b → Disjoint (E a) (E b) := by
    intro a b ha hb hab
    refine Finset.disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [E, Finset.mem_filter] at hxa hxb
    have e := supUnique_idx o φ (by omega) he2 hms.1 (k := 2 * a + pm) (l := 2 * b + pm)
      (by omega) hxa.2 hxb.2
    exact (apf_idx_inj he2 hb ha e).symm
  set cnt : ℕ → ℕ := fun a => (E a ∩ G).card
  -- no marked edge holds all mover images
  have hlt : ∀ a, cnt a < G.card := by
    intro a
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun heq => hnc ?_⟩
    refine ⟨o, ρ, φ, pm, a, hms, fun z hz => ?_⟩
    have hzG := hmovG hz
    rw [← heq] at hzG
    exact (Finset.mem_filter.1 (Finset.mem_inter.1 hzG).1).2
  have hsum : cnt 0 + cnt 1 + cnt 2 ≤ 2 := by
    have hb : ((Finset.range 3).biUnion fun a => E a ∩ G).card = ∑ a ∈ Finset.range 3, cnt a := by
      rw [Finset.card_biUnion]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left
          (hdisj a b (by omega) (by omega) hab))
    have hsub : ((Finset.range 3).biUnion fun a => E a ∩ G) ⊆ G := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
      obtain ⟨_, _, _, h⟩ := hx
      exact h
    have := Finset.card_le_card hsub
    rw [hb] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    omega
  have hl0 := hlt 0
  have hl1 := hlt 1
  have hl2 := hlt 2
  obtain ⟨a, b, e, hab, hae, hbe, ha3, hb3, he3, hca, hcb, hce⟩ :
      ∃ a b e : ℕ, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ a < 3 ∧ b < 3 ∧ e < 3 ∧
        cnt a = 0 ∧ cnt b ≤ 1 ∧ cnt e ≤ 1 := by
    by_cases h0 : cnt 0 = 0
    · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, h0,
        by omega, by omega⟩
    by_cases h1 : cnt 1 = 0
    · exact ⟨1, 0, 2, by omega, by omega, by omega, by omega, by omega, by omega, h1,
        by omega, by omega⟩
    · exact ⟨2, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
  have hfree : ∀ x, cnt x ≤ 1 → ∃ p ∈ S, p ∈ supEdge o ρ φ T.card (2 * x + pm) := by
    intro x hx
    by_contra hno
    push Not at hno
    have hsub : E x ⊆ E x ∩ G := by
      intro p hp
      refine Finset.mem_inter.2 ⟨hp, ?_⟩
      by_contra hpG
      simp only [E, Finset.mem_filter] at hp
      exact hno p (hnotG p hp.1 hpG) hp.2
    have := Finset.card_le_card hsub
    simp only [cnt] at hx
    rw [hE2 x] at this
    omega
  obtain ⟨p1, p2, h12, hpair⟩ := Finset.card_eq_two.1 (hE2 a)
  have hp1 : p1 ∈ E a := by rw [hpair]; simp
  have hp2 : p2 ∈ E a := by rw [hpair]; simp
  have hempty : E a ∩ G = ∅ := Finset.card_eq_zero.1 hca
  have hnG : ∀ p ∈ E a, p ∉ G := fun p hp hpG => by
    have : p ∈ E a ∩ G := Finset.mem_inter.2 ⟨hp, hpG⟩
    rw [hempty] at this; simp at this
  have hp1S := hnotG p1 (Finset.mem_filter.1 hp1).1 (hnG p1 hp1)
  have hp2S := hnotG p2 (Finset.mem_filter.1 hp2).1 (hnG p2 hp2)
  obtain ⟨p3, hp3S, hp3⟩ := hfree b hcb
  obtain ⟨p5, hp5S, hp5⟩ := hfree e hce
  have hTpos : 0 < T.card := by omega
  refine ⟨p1, hp1S, p2, hp2S, p3, hp3S, p5, hp5S, _, hc ▸ Nat.mod_lt _ hTpos, _,
    hc ▸ Nat.mod_lt _ hTpos, o, ρ, φ, pm, 2 * a + pm, 2 * b + pm, 2 * e + pm, hms,
    by omega, by omega, ?_, ?_, ?_, h12, (Finset.mem_filter.1 hp1).2, (Finset.mem_filter.1 hp2).2,
    hp3, hp5, rfl, rfl⟩
  · intro h; exact hab (apf_idx_inj he2 (by omega) (by omega) h).symm
  · intro h; exact hae (apf_idx_inj he2 (by omega) (by omega) h).symm
  · intro h; exact hbe (apf_idx_inj he2 (by omega) (by omega) h).symm

/-- Lemma 5.2.31, every case but the companion continuum: for n = 6 the radial completions in which
the mover positions do not lie on one marked edge are finitely many. -/
theorem sixNonCompanion_finite {S M : Finset P} {dir : Bool} (h6 : S.card = 6)
    (hC : ¬ IsCoRadial S) (h4 : ucfClass S = 4)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (sixNonCompanion S M).Finite := by
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hM2 : M.card ≤ 2 := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).2
    · exact (apf_walker hSne hC hcen hinjα).2
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range S.card ×ˢ Finset.range S.card
  refine Set.Finite.subset (D.finite_toSet.biUnion (t := fun d =>
      {T | T ∈ radialCompletions S M ∧
        apfGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_) ?_
  · apply Set.Subsingleton.finite
    intro T1 h1 T2 h2
    exact apf_unique (by omega) hH h1.1 h2.1 h1.2 h2.2
  · intro T hT
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ := snc_exists h6 hM2 hT
    simp only [Set.mem_iUnion]
    refine ⟨(p1, p2, p3, p5, dj, dk), ?_, hT.1, hg⟩
    simp [D, hp1, hp2, hp3, hp5, hdj, hdk]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
