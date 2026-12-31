module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.AuConcSymm

@[expose] public section

/-!
# Locked asymmetric set: a heaviest class passing the `pool1` relocation filter gives an improvable class

Source: [Flocchini2017Uniform] (arXiv version), targets in non-Ready Valid sets pp. 25–26 (case 1,
`pool1`, `ChosenClass`), Proposition 4.1.18 p. 27, Observation 4.1.2 p. 22. Subtask of #1035 (step 3).

| Source | Lean name | Status |
| --- | --- | --- |
| Def. of target pp. 25–26 with Prop. 4.1.18 | `mlta_pool1_improvable` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Concordance of two points with respect to a set `S` is symmetric. -/
private theorem mlta_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x :=
  ucf_conc_symm h

/-- Adding points inside the disk of a subset with the same disk keeps the disk. -/
private theorem mlta_sed {A E B : Finset P} (hE : E ⊆ B) (hEne : E.Nonempty)
    (hrE : radius E = radius A) (hB : ∀ y ∈ B, dist y (center A) ≤ radius A) :
    center B = center A ∧ radius B = radius A := by
  have hBne : B.Nonempty := hEne.mono hE
  have hsed : IsSED B (center A) (radius A) := by
    refine ⟨hB, fun c' ρ' h => ?_⟩
    rw [← hrE]
    exact (isSED_center hEne).2 c' ρ' fun y hy => h y (hE hy)
  exact isSED_unique (isSED_center hBne) hsed

/-- Moving `x` to a point `r` of its open sector keeps the clockwise comparison from `c`. -/
private theorem mlta_rank_iff {o c x r e : P}
    (hs : (cw o x r < cw o x c ∧ cw o x r < cw o x e) ∨
      (cw o r x < cw o r c ∧ cw o r x < cw o r e)) :
    cw o c e < cw o c x ↔ cw o c e < cw o c r := by
  have hc0 := fc_cw_self o c
  obtain ⟨ha0, ha1⟩ := fc_cw_mem o c x
  obtain ⟨hr0, hr1⟩ := fc_cw_mem o c r
  obtain ⟨he0, he1⟩ := fc_cw_mem o c e
  have h1 := (fc_cw_mem o x r).1
  have h2 := (fc_cw_mem o r x).1
  rcases hs with ⟨hxc, hxe⟩ | ⟨hrc, hre⟩
  · have hrx : cw o c x ≤ cw o c r := by
      rcases acc_cw_cases o c x c with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
        rcases acc_cw_cases o c x r with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
    constructor <;> intro h <;>
      rcases acc_cw_cases o c x e with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases acc_cw_cases o c x r with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
  · have hrx : cw o c r ≤ cw o c x := by
      rcases acc_cw_cases o c r c with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
        rcases acc_cw_cases o c r x with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
    constructor <;> intro h <;>
      rcases acc_cw_cases o c r e with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases acc_cw_cases o c r x with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith

/-- Locked asymmetric case: for a valid set `A` with all points on its smallest enclosing circle, no axis and locked, no heaviest concordance class `D` can be disjoint from a movable set `A₀` whose relocation `R` makes `D ∪ R` a concordance class. The hypotheses give such a class passing the `pool1` filter; the proof derives an improving move of a single point, contradicting locking. Conclusion: `False`. -/
theorem mlta_pool1_improvable {A D A₀ R : Finset P} (hv : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (ha : ¬ HasAxis A) (hl : IsLocked A)
    (hD : D ∈ heaviestClasses A Finset.card) (hA₀ : IsMovable A A₀) (hdis : Disjoint A₀ D)
    (hR : IsRelocation ((A \ A₀) ∪ A₀.image (antiFoot A)) R)
    (hDR : IsConcordanceClass ((A \ A₀) ∪ R) (D ∪ R)) : False := by
  have hr := ft_radius_pos hv
  have hn5 : 5 ≤ A.card := hv.1
  have hn0 : 0 < A.card := by omega
  have hnR : (0 : ℝ) < A.card := by exact_mod_cast hn0
  have hC : ¬ IsCoRadial A := fc_noCoRad_onSEC hsec
  have hAp := locked_sec_aperiodic hv hsec hl
  have hU : IsUniAperiodic A := by
    refine ⟨hAp, fun hB => ha ?_⟩
    obtain ⟨v, hv', -⟩ := lcl_bi_axis hv hsec ⟨hAp, hB⟩
    exact ⟨v, hv'⟩
  have hex : ∃ τ, IsTargetMap A τ := acc_exists_target hv hsec ha
  have htarget : ∀ x, target A x = Classical.choose hex x := fun x => by
    unfold target
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hR0 := acc_not_ready hsec
  have hP := acc_primeSet hr hsec
  have hE : extPts A = A := Finset.filter_true_of_mem hsec
  obtain ⟨σ, φ, τ', hbody⟩ := Classical.choose_spec hex
  dsimp only at hbody
  rw [hP] at hbody
  obtain ⟨-, h2, h3, h4, h5⟩ := hbody
  obtain ⟨C, hCh, hCfix⟩ : ∃ C, ChosenClass A (pool1 A) C ∧ ∀ x ∈ C, τ' x = x := by
    rcases h5 with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hR0
    · exact absurd h ha
    · exact absurd h ha
  have hτ : ∀ x ∈ A, target A x = τ' x := fun x hx => by
    rw [htarget, h4 x hx, h2 x (by rw [hE]; exact hx)]
  have hmem : C ∈ (heaviestClasses A Finset.card).filter fun C => ∃ A₁, IsMovable A A₁ ∧
      Disjoint A₁ C ∧ ∃ R₁, IsRelocation ((A \ A₁) ∪ A₁.image (antiFoot A)) R₁ ∧
        IsConcordanceClass ((A \ A₁) ∪ R₁) (C ∪ R₁) := by
    have h := hCh.1
    unfold pool1 at h
    dsimp only at h
    split_ifs at h with hne
    · exact h
    · exact absurd ⟨D, Finset.mem_filter.2 ⟨hD, A₀, hA₀, hdis, R, hR, hDR⟩⟩ hne
  obtain ⟨hCH, A₁, hA₁, hdis1, R₁, hR₁, hCR⟩ := Finset.mem_filter.1 hmem
  obtain ⟨⟨w, hwA, hCw⟩, -⟩ := acc_class_of_heavy hCH
  obtain ⟨c, hcC, -⟩ := hCh.2
  have hCA : C ⊆ A := by rw [hCw]; exact Finset.filter_subset _ _
  have hcA := hCA hcC
  obtain ⟨x, hxA, hA₁x⟩ := hA₁.1
  rw [uni_aperiodic_class hv hU hxA] at hA₁x
  subst hA₁x
  have hxC : x ∉ C := Finset.disjoint_left.1 hdis1 (Finset.mem_singleton_self x)
  have hcx : c ≠ x := fun h => hxC (h ▸ hcC)
  have hAx : A \ {x} = A.erase x := Finset.sdiff_singleton_eq_erase x A
  have hcAx : c ∈ A \ {x} := Finset.mem_sdiff.2 ⟨hcA, by simpa using hcx⟩
  have hxd : dist x (center A) = radius A := hsec x hxA
  have hxsub := mlg_anti_sub hr (hsec x hxA)
  have hx'd : dist (antiFoot A x) (center A) = radius A / 3 := by
    rw [dist_eq_norm, hxsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), ← dist_eq_norm, hxd]
    ring
  have harg : argAt (center A) (antiFoot A x) = argAt (center A) x :=
    mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) hxsub
  have hcw1 : ∀ y, cw (center A) (antiFoot A x) y = cw (center A) x y := fun y => by
    unfold cw; rw [harg]
  have hcw2 : ∀ y, cw (center A) y (antiFoot A x) = cw (center A) y x := fun y => by
    unfold cw; rw [harg]
  have hM : center ((A \ {x}) ∪ {antiFoot A x}) = center A ∧
      radius ((A \ {x}) ∪ {antiFoot A x}) = radius A := by
    refine mlta_sed Finset.subset_union_left ⟨c, hcAx⟩ hA₁.2.2.2 fun y hy => ?_
    rcases Finset.mem_union.1 hy with h | h
    · exact (hsec y (Finset.mem_sdiff.1 h).1).le
    · rw [Finset.mem_singleton.1 h, hx'd]; linarith
  have hint : intPts ((A \ {x}) ∪ {antiFoot A x}) = {antiFoot A x} := by
    ext y
    unfold intPts OnSEC
    rw [hM.1, hM.2, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hn⟩
      rcases Finset.mem_union.1 hy with h | h
      · exact absurd (hsec y (Finset.mem_sdiff.1 h).1) hn
      · exact Finset.mem_singleton.1 h
    · rintro rfl
      refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
      rw [hx'd]
      intro h
      linarith
  have hext : ∀ e ∈ A \ {x}, e ∈ extPts ((A \ {x}) ∪ {antiFoot A x}) := fun e he => by
    unfold extPts OnSEC
    rw [hM.1, hM.2]
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ he, hsec e (Finset.mem_sdiff.1 he).1⟩
  rw [Finset.image_singleton] at hR₁
  obtain ⟨f, ⟨-, hf⟩, hR₁eq⟩ := hR₁
  rw [hint, Finset.image_singleton] at hR₁eq
  subst hR₁eq
  obtain ⟨hrsec, hss⟩ := hf (antiFoot A x) (by rw [hint]; exact Finset.mem_singleton_self _)
  generalize f (antiFoot A x) = r at hCR hrsec hss
  have hrd : dist r (center A) = radius A := by
    have h := hrsec
    unfold OnSEC at h
    rwa [hM.1, hM.2] at h
  have hss' : (∀ e ∈ A \ {x}, cw (center A) x r < cw (center A) x e) ∨
      (∀ e ∈ A \ {x}, cw (center A) r x < cw (center A) r e) := by
    unfold SameSector at hss
    rw [hM.1] at hss
    rcases hss with h | h
    · left
      intro e he
      have := h e (hext e he)
      rwa [hcw1, hcw1] at this
    · right
      intro e he
      have := h e (hext e he)
      rwa [hcw2] at this
  have hreach : Reachable A x r := by
    unfold Reachable SameSector
    rw [← hAx]
    exact hss'
  have hrn : r ∉ A \ {x} := by
    intro h
    rcases hss' with h' | h'
    · exact lt_irrefl _ (h' r h)
    · have := h' r h
      rw [fc_cw_self] at this
      linarith [(fc_cw_mem (center A) r x).1]
  have hrx : r ≠ x := by
    intro hrx
    rw [hrx, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.2 hxA)] at hCR
    obtain ⟨u, huA, hCu⟩ := hCR
    have hux : x ∈ concordanceClass A u := by
      rw [← hCu]; exact Finset.mem_union_right _ (Finset.mem_singleton_self x)
    have huc : c ∈ concordanceClass A u := by
      rw [← hCu]; exact Finset.mem_union_left _ hcC
    have hwc : c ∈ concordanceClass A w := by rw [← hCw]; exact hcC
    have hwx : Concordant A w x :=
      concordant_trans hsec hwA hcA hxA (Finset.mem_filter.1 hwc).2
        (concordant_trans hsec hcA huA hxA (mlta_symm (Finset.mem_filter.1 huc).2)
          (Finset.mem_filter.1 hux).2)
    apply hxC
    rw [hCw]
    exact Finset.mem_filter.2 ⟨hxA, hwx⟩
  have hB : center ((A \ {x}) ∪ {r}) = center A ∧ radius ((A \ {x}) ∪ {r}) = radius A := by
    refine mlta_sed Finset.subset_union_left ⟨c, hcAx⟩ hA₁.2.2.2 fun y hy => ?_
    rcases Finset.mem_union.1 hy with h | h
    · exact (hsec y (Finset.mem_sdiff.1 h).1).le
    · rw [Finset.mem_singleton.1 h, hrd]
  have hBsec : ∀ y ∈ (A \ {x}) ∪ {r}, OnSEC ((A \ {x}) ∪ {r}) y := by
    intro y hy
    show dist y (center _) = radius _
    rw [hB.1, hB.2]
    rcases Finset.mem_union.1 hy with h | h
    · exact hsec y (Finset.mem_sdiff.1 h).1
    · rw [Finset.mem_singleton.1 h]; exact hrd
  have hCB := fc_noCoRad_onSEC hBsec
  have hcardB : ((A \ {x}) ∪ {r}).card = A.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hrn), hAx,
      Finset.card_erase_of_mem hxA, Finset.card_singleton]
    omega
  have hcB : c ∈ (A \ {x}) ∪ {r} := Finset.mem_union_left _ hcAx
  have hrB : r ∈ (A \ {x}) ∪ {r} := Finset.mem_union_right _ (Finset.mem_singleton_self r)
  have hcr : Concordant ((A \ {x}) ∪ {r}) c r := by
    obtain ⟨u, huB, hCu⟩ := hCR
    have huc : c ∈ concordanceClass ((A \ {x}) ∪ {r}) u := by
      rw [← hCu]; exact Finset.mem_union_left _ hcC
    have hur : r ∈ concordanceClass ((A \ {x}) ∪ {r}) u := by
      rw [← hCu]; exact Finset.mem_union_right _ (Finset.mem_singleton_self r)
    exact concordant_trans hBsec hcB huB hrB (mlta_symm (Finset.mem_filter.1 huc).2)
      (Finset.mem_filter.1 hur).2
  obtain ⟨k, hk1, hk2⟩ := acc_of_res hCB c hcB hrB ((acc_concordant_iff hCB c hcB hrB).1 hcr)
  rw [acc_le_card hCB hrB] at hk2
  rw [hB.1, hcardB] at hk1
  rw [hB.1] at hk2
  have hk : k < A.card := by
    have h := (fc_cw_mem (center A) c r).2
    rw [hk1, div_lt_iff₀ hnR] at h
    have h3 : (k : ℝ) < A.card := by nlinarith [Real.pi_pos]
    exact_mod_cast h3
  have hiff : ∀ e ∈ A, e ≠ x →
      (cw (center A) c e < cw (center A) c x ↔ cw (center A) c e < cw (center A) c r) := by
    intro e he hex
    have heAx : e ∈ A \ {x} := Finset.mem_sdiff.2 ⟨he, by simpa using hex⟩
    apply mlta_rank_iff
    rcases hss' with h | h
    · exact Or.inl ⟨h c hcAx, h e heAx⟩
    · exact Or.inr ⟨h c hcAx, h e heAx⟩
  have hfeq : (A.filter fun z => cw (center A) c z < cw (center A) c x) =
      ((A \ {x}) ∪ {r}).filter fun z => cw (center A) c z < cw (center A) c r := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hlt⟩
      have hzx : z ≠ x := by rintro rfl; exact lt_irrefl _ hlt
      exact ⟨Or.inl ⟨hz, hzx⟩, (hiff z hz hzx).1 hlt⟩
    · rintro ⟨h | rfl, hlt⟩
      · exact ⟨h.1, (hiff z h.1 h.2).2 hlt⟩
      · exact absurd hlt (lt_irrefl _)
  have hseqA : cwSeq A c k = x := by
    apply acc_seq_rank_eq hC hcA hxA
    rw [hfeq]
    omega
  have hcT := h3.1.mapsTo hcA
  rw [hCfix c hcC] at hcT
  obtain ⟨a, -, hca⟩ := Finset.mem_image.1 hcT
  have hw := acc_poly_w (center A) hr φ hn0 a hk
  rw [hca] at hw
  have hlt := acc_poly_card_lt (center A) hr φ hn0 a hk.le
  rw [hca] at hlt
  have hcTc := (acc_poly_center (center A) hr φ (by omega : 2 ≤ A.card)).1
  have hCT := acc_poly_noCoRad (center A) hr φ (by omega : 2 ≤ A.card)
  have hvT : polyVertex (center A) (radius A) φ A.card ((a + A.card - k) % A.card) ∈
      (Finset.range A.card).image (polyVertex (center A) (radius A) φ A.card) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
  have hseqT := acc_seq_rank_eq (i := k) hCT hcT hvT (by rw [hcTc, hw]; exact hlt)
  have hvr : polyVertex (center A) (radius A) φ A.card ((a + A.card - k) % A.card) = r :=
    mlg_eq_of_cw (c := center A) (p := c)
      (by rw [acc_poly_norm _ hr.le, ← dist_eq_norm, hrd]) (by rw [hw, hk1])
  have hiso := mlg_seq_iso h3 hcA k
  rw [hCfix c hcC, hseqA, hseqT, hvr] at hiso
  have htx : target A x = r := (hτ x hxA).trans hiso
  apply hl.2
  refine ⟨{x}, hA₁, ⟨x, Finset.mem_singleton_self x, fun hsat => hrx ?_⟩, fun y hy => ?_⟩
  · unfold Satisfied at hsat
    rw [mlg_foot_self hr (hsec x hxA), htx] at hsat
    exact hsat.symm
  · rw [Finset.mem_singleton.1 hy, htx]
    exact hreach

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
