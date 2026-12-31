module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall

@[expose] public section

/-!
# Uniform circle formation in ASYNC: counting fixed points on marked edges with n/2 movers

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.13 and Lemma 5.2.14 p. 44, Lemmas 5.2.20,
5.2.21 (n >= 12) pp. 46-48. Subtask of #1127 (#1109). Class-neutral.

| Source | Lean name | Status |
| --- | --- | --- |
| counting: with at most `n/2` movers and `n >= 12`, either an edge holds two fixed points and two more edges hold a fixed point (polygon data `pfsGood`), or no marked edge holds two fixed points (the non-companion case of Lemma 5.2.20) | `dbf_exists` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- With at most `n/2` movers and `n >= 12`, a radial completion either carries polygon data
`pfsGood` from four fixed points (two on one marked edge, one on each of two further marked edges),
or has a marked supporting polygon none of whose marked edges holds two fixed points. -/
theorem dbf_exists {S M T : Finset P} (h12 : 12 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (h2 : 2 * M.card ≤ S.card) (hT : T ∈ pfsComp S M) :
    (∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S, ∃ dj < S.card, ∃ dk < S.card,
      pfsGood T p1 p2 p3 p5 dj dk) ∨
    ∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
      ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
        p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) →
          p = q := by
  have _ := hH
  have hc := pfs_card hT
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hT.1
  by_cases hR : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q
  · exact Or.inr ⟨o, ρ, φ, pm, hms, hR⟩
  left
  push Not at hR
  obtain ⟨i, p1, p2, hp1S, hp2S, -, -, hp1, hp2, h12⟩ := hR
  have hT' := hT
  obtain ⟨-, g, -, hTe, hfix, -⟩ := hT'
  have hev := hms.2.1
  have he2 : 2 ∣ T.card := even_iff_two_dvd.mp hev
  set G := M.image g
  have hG : G.card ≤ M.card := Finset.card_image_le
  have hnotG : ∀ t ∈ T, t ∉ G → t ∈ S := by
    intro t ht htG
    rw [hTe] at ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    by_cases hm : y ∈ M
    · exact absurd (Finset.mem_image_of_mem g hm) htG
    · rw [hfix y hy hm]; exact hy
  set E : ℕ → Finset P := fun a => T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + pm)
  have hE2 : ∀ a, (E a).card = 2 := fun a => (hms.2.2 a).1
  have hdisj : ∀ a b, a < T.card / 2 → b < T.card / 2 → a ≠ b → Disjoint (E a) (E b) := by
    intro a b ha hb hab
    refine Finset.disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [E, Finset.mem_filter] at hxa hxb
    have e := supUnique_idx o φ (by omega) he2 hms.1 (k := 2 * a + pm) (l := 2 * b + pm)
      (by omega) hxa.2 hxb.2
    exact (pfs_idx_inj he2 hb ha e).symm
  set h := T.card / 2 with hhdef
  set cnt : ℕ → ℕ := fun a => (E a ∩ G).card
  have hsum : ∑ a ∈ Finset.range h, cnt a ≤ M.card := by
    have hb : ((Finset.range h).biUnion fun a => E a ∩ G).card = ∑ a ∈ Finset.range h, cnt a := by
      rw [Finset.card_biUnion]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj a b ha hb hab))
    have hsub : ((Finset.range h).biUnion fun a => E a ∩ G) ⊆ G := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
      obtain ⟨_, _, _, h⟩ := hx
      exact h
    have := Finset.card_le_card hsub
    rw [hb] at this
    omega
  have hT2 : T.card = 2 * h := by omega
  have hm : M.card ≤ h := by omega
  have hh : 6 ≤ h := by omega
  set O := (Finset.range h).filter (fun a => cnt a ≤ 1)
  have hO : h ≤ O.card + M.card / 2 := by
    have h1 : O.card + ((Finset.range h).filter (fun a => ¬ cnt a ≤ 1)).card =
        (Finset.range h).card := (Finset.range h).card_filter_add_card_filter_not _
    have h2 : ((Finset.range h).filter (fun a => ¬ cnt a ≤ 1)).card • 2 ≤
        ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a ≤ 1), cnt a :=
      Finset.card_nsmul_le_sum _ _ _ (fun x hx => by
        have := (Finset.mem_filter.1 hx).2; omega)
    have h3 : ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a ≤ 1), cnt a ≤
        ∑ a ∈ Finset.range h, cnt a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    simp only [smul_eq_mul] at h2
    omega
  have hO3 : 3 ≤ O.card := by omega
  set a0 := i % h with ha0def
  have ha0 : a0 < h := Nat.mod_lt _ (by omega)
  have hidx : (2 * i + pm) % T.card = (2 * a0 + pm) % T.card := by
    have hdiv := Nat.mod_add_div i h
    have e : 2 * i + pm = (2 * a0 + pm) + 2 * h * (i / h) := by
      rw [ha0def]; linarith
    rw [e, hT2, Nat.add_mul_mod_self_left]
  have hcard : 1 < (O.erase a0).card := by
    have := Finset.pred_card_le_card_erase (s := O) (a := a0)
    omega
  obtain ⟨b, hb, e, he, hbe⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨hba, hbO⟩ := Finset.mem_erase.1 hb
  obtain ⟨hea, heO⟩ := Finset.mem_erase.1 he
  have hbO' := Finset.mem_filter.1 hbO
  have heO' := Finset.mem_filter.1 heO
  have hbh : b < h := Finset.mem_range.1 hbO'.1
  have heh : e < h := Finset.mem_range.1 heO'.1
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
  obtain ⟨p3, hp3S, hp3⟩ := hfree b hbO'.2
  obtain ⟨p5, hp5S, hp5⟩ := hfree e heO'.2
  have hTpos : 0 < T.card := by omega
  refine ⟨p1, hp1S, p2, hp2S, p3, hp3S, p5, hp5S, _, hc ▸ Nat.mod_lt _ hTpos, _,
    hc ▸ Nat.mod_lt _ hTpos, o, ρ, φ, pm, 2 * i + pm, 2 * b + pm, 2 * e + pm, hms,
    by omega, by omega, ?_, ?_, ?_, h12, hp1, hp2, hp3, hp5, rfl, rfl⟩
  · intro h'; rw [hidx] at h'; exact hba (pfs_idx_inj he2 hbh ha0 h')
  · intro h'; rw [hidx] at h'; exact hea (pfs_idx_inj he2 heh ha0 h')
  · intro h'; exact hbe (pfs_idx_inj he2 heh hbh h').symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
