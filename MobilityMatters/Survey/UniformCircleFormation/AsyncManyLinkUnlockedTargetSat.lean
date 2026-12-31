module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedTargetConc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAxisTargetFix
public import MobilityMatters.Survey.UniformCircleFormation.Shared.AuConcSymm

@[expose] public section

/-!
# Unlocked many-link step: the target landings are satisfied

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68, finish rules pp. 29–30, pools pp. 25–26 | `mlug_target_satisfied` | PROVED (axis case through `mlug_axis_target_fix`, subtask #1098, proved) |

With `U = E(M) ∪ R` (`R` the target image, a relocation): `U` lies on its SEC with the centre of
`M` (`mlug_reloc_data`), so `foot U x = x` (`mlug_foot_on`). Concordance between external points
passes from `U` to `A` through order isomorphisms fixing `E` (`acc_iso`, `mlg_rad_facts`,
`mlg_concordant`), so a class of `U` missing `R` has at most `maxConc A ≤ |K|` points, while the
class of `R` has at least `|K| + |R|` (`mlug_target_conc`, #1069): it is the unique heaviest class.
Without an axis the target clause of `U` is the first one (`U` is not Ready, `primeSet U = U`) and
`pool1 U` contains only that class, which every target map fixes; with an axis
`mlug_axis_target_fix` (#1098) gives the same. The hypotheses `hsep` and `hu` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Concordance is symmetric: `Concordant S x y` is a disjunction over the two orientations
(from `x` to `y` and from `y` to `x`), so exchanging `x` and `y` swaps the disjuncts. No hypothesis
on `S` is needed. `mlug_target_satisfied` uses it to go both ways through a point of `R` when it
shows that a heaviest class meeting `R` is the class of `y`. -/
theorem mlug_conc_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x :=
  ucf_conc_symm h

/-- A point on `SEC(S)` is its own footprint: `foot S x = x`. If the radius is `0`, then `x` is
the centre and the footprint is the centre too. Unlike `mlg_foot_self`, it does not need
`0 < radius S`. `mlug_target_satisfied` uses it to reduce `Satisfied U x` to `x = target U x`
for the points of `U = E ∪ R`, which all lie on `SEC(U)`. -/
theorem mlug_foot_on {S : Finset P} {x : P} (h : OnSEC S x) : foot S x = x := by
  have hd : dist x (center S) = radius S := h
  unfold foot
  rw [hd]
  by_cases h0 : radius S = 0
  · rw [h0] at hd
    have hx : x = center S := dist_eq_zero.1 hd
    rw [← hx, sub_self, smul_zero, add_zero]
  · rw [div_self h0, one_smul]
    abel

/-- A set with at least two points, all on its `SEC`, has positive radius: two distinct points
at distance `radius S` from the centre cannot both be the centre. `mlug_target_satisfied` uses it
for `U = E ∪ R` to get `0 < radius U`, which `acc_primeSet` and `mlug_axis_target_fix` need. -/
theorem mlug_radius_pos {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) (h2 : 2 ≤ S.card) :
    0 < radius S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  have h1 : dist a (center S) = radius S := hS a ha
  have h2' : dist b (center S) = radius S := hS b hb
  rcases (dist_nonneg.trans_eq h1).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hab
    rw [← h] at h1 h2'
    exact (dist_eq_zero.1 h1).trans (dist_eq_zero.1 h2').symm

/-- Lemma 5.3.11 (pp. 67–68), unlocked many-link step, target landings
([Flocchini2017Uniform]). Let `M = manyLinkMiddle A`, `E = extPts M` and
`R = (intPts M).image (target M)`, a relocation of `I(M)` by `hR`. Then every point of `R` is
satisfied in `E ∪ R`, i.e. its target there is itself. The proof uses `mlug_target_conc` (#1069)
to show that the class of `R` is the unique heaviest concordance class of `E ∪ R`. Every target
map fixes that class: through `pool1` when there is no axis, through `mlug_axis_target_fix`
(#1098) when there is one. The hypotheses `hsep` and `hu` are not used. -/
theorem mlug_target_satisfied {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) (hT : ¬ HasAxis (primeSet (manyLinkMiddle A)))
    (hR : IsRelocation (manyLinkMiddle A)
      ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)))) :
    ∀ x ∈ (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)),
      Satisfied (extPts (manyLinkMiddle A) ∪
        (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) x := by
  classical
  have hAv : IsValid A := h.2.1
  have hsec : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hAcard : A.card = n := h.1
  obtain ⟨K, hKE, hKle, y, hyR, hKR⟩ := mlug_target_conc hn h hm hg hp ha hb hT hR
  set M := manyLinkMiddle A with hMdef
  set E := extPts M with hEdef
  set R := (intPts M).image (target M) with hRdef
  set U := E ∪ R with hUdef
  have hM5 : 5 ≤ M.card := hm.valid.1
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hd := mlug_reloc_data hMne hR
  have hcU : center U = center M := hd.1
  have hUon : ∀ z ∈ U, OnSEC U z := hd.2.1
  have hUcard : U.card = M.card := hd.2.2.1
  have hdisj : Disjoint R E := hd.2.2.2.1
  have hRank : ∀ k ∈ E, ∀ e ∈ E,
      (mlugCut U (center U) k e).card = (mlugCut M (center M) k e).card := hd.2.2.2.2
  have hCU : ¬ IsCoRadial U := fc_noCoRad_onSEC hUon
  have hUA : U.card = A.card := hUcard.trans hm.card_eq
  have hcUA : center U = center A := hcU.trans hm.center_eq
  have hEW : ∀ x ∈ E, x ∈ A \ stdWalker A := fun x hx => by
    have he : extPts (manyLinkMiddle A) = A \ stdWalker A := hm.external
    rw [← he]
    exact hx
  have hEA : ∀ x ∈ E, x ∈ A := fun x hx => (Finset.mem_sdiff.1 (hEW x hx)).1
  have hEU : E ⊆ U := Finset.subset_union_left
  have hRU : R ⊆ U := Finset.subset_union_right
  have hyU : y ∈ U := hRU hyR
  have hU3 : 3 ≤ U.card := by omega
  have hrU : 0 < radius U := mlug_radius_pos hUon (by omega)
  have hrad : IsOrderIso A M (mlgRad A) := mlg_rad_facts hAv hsec hm
  have hradE : ∀ x ∈ E, mlgRad A x = x := by
    intro x hx
    simp only [mlgRad, (Finset.mem_sdiff.1 (hEW x hx)).2, ↓reduceIte]
  have hCM : ¬ IsCoRadial M := hm.valid.2.1
  -- concordance between external points transfers from `U` to `A`
  have htr : ∀ x ∈ E, ∀ z ∈ E, Concordant U x z → Concordant A x z := by
    intro x hx z hz hxz
    have hxA := hEA x hx
    have hg' := acc_iso hAv.2.1 hCU hUA hxA (hEU hx)
    have hfix : ∀ e ∈ E,
        cwSeq U x ((A.filter fun w => cw (center A) x w < cw (center A) x e).card) = e := by
      intro e he
      have h1 := hRank x hx e he
      have h2 := mlug_iso_cut_card hrad hAv.2.1 hCM hxA (hEA e he)
      rw [hradE x hx, hradE e he] at h2
      have h3 : (A.filter fun w => cw (center A) x w < cw (center A) x e).card =
          (mlugCut U (center U) x e).card := h2.symm.trans h1.symm
      rw [h3]
      exact acc_seq_rank_eq hCU (hEU hx) (hEU he) rfl
    exact (mlg_concordant hg' hcUA hAv.2.1 hCU hUA hxA (hEA z hz) (hfix x hx)
      (hfix z hz)).1 hxz
  -- the class of `y` is the unique heaviest concordance class of `U`
  have huniq : ∀ D ∈ heaviestClasses U Finset.card, D = concordanceClass U y := by
    intro D hD
    obtain ⟨⟨w, hwU, rfl⟩, hmax⟩ := acc_class_of_heavy hD
    by_cases hmeet : ∃ r ∈ R, Concordant U w r
    · obtain ⟨r, hr, hwr⟩ := hmeet
      have hyr : Concordant U y r :=
        (Finset.mem_filter.1 (hKR (Finset.mem_union_right _ hr))).2
      have hrU := hRU hr
      unfold concordanceClass
      apply Finset.filter_congr
      intro z hz
      constructor
      · intro hwz
        exact concordant_trans hUon hyU hrU hz hyr
          (concordant_trans hUon hrU hwU hz (mlug_conc_symm hwr) hwz)
      · intro hyz
        exact concordant_trans hUon hwU hrU hz hwr
          (concordant_trans hUon hrU hyU hz (mlug_conc_symm hyr) hyz)
    · exfalso
      push Not at hmeet
      have hsubE : concordanceClass U w ⊆ E := by
        intro z hz
        obtain ⟨hzU, hwz⟩ := Finset.mem_filter.1 hz
        rcases Finset.mem_union.1 hzU with h1 | h1
        · exact h1
        · exact (hmeet z h1 hwz).elim
      have hwE : w ∈ E := hsubE (Finset.mem_filter.2 ⟨hwU, concordant_refl hUon hwU⟩)
      have hsubA : concordanceClass U w ⊆ concordanceClass A w := by
        intro z hz
        have hzE := hsubE hz
        exact Finset.mem_filter.2 ⟨hEA z hzE, htr w hwE z hzE (Finset.mem_filter.1 hz).2⟩
      have h1 : (concordanceClass U w).card ≤ maxConc A :=
        (Finset.card_le_card hsubA).trans
          (Finset.le_sup (f := fun z => (concordanceClass A z).card) (hEA w hwE))
      have h2 : (concordanceClass U y).card ≤ (concordanceClass U w).card :=
        hmax _ (Finset.mem_image_of_mem _ hyU)
      have hKRd : Disjoint K R := Finset.disjoint_of_subset_left hKE hdisj.symm
      have h3 : K.card + R.card ≤ (concordanceClass U y).card := by
        rw [← Finset.card_union_of_disjoint hKRd]
        exact Finset.card_le_card hKR
      have h4 : 0 < R.card := Finset.card_pos.2 ⟨y, hyR⟩
      omega
  intro x hx
  have hxU := hRU hx
  have hxC : x ∈ concordanceClass U y := hKR (Finset.mem_union_right _ hx)
  unfold Satisfied
  rw [mlug_foot_on (hUon x hxU)]
  unfold target
  split_ifs with hex
  · by_cases hax : HasAxis U
    · exact (mlug_axis_target_fix hUon hrU hU3 hyU huniq hax (Classical.choose_spec hex)
        x hxC).symm
    · obtain ⟨σ, φ, τ', hbody⟩ := Classical.choose_spec hex
      dsimp only at hbody
      rw [acc_primeSet hrU hUon] at hbody
      obtain ⟨-, hσfix, -, hcomp, hcases⟩ := hbody
      rw [hcomp x hxU, hσfix x (Finset.mem_filter.2 ⟨hxU, hUon x hxU⟩)]
      rcases hcases with ⟨-, -, C, hch, hCfix⟩ | ⟨-, hrd, -⟩ | ⟨hax', -⟩ | ⟨hax', -⟩
      · have hCeq := huniq C (acc_pool1_sub U hch.1)
        exact (hCfix x (by rw [hCeq]; exact hxC)).symm
      · exact (acc_not_ready hUon hrd).elim
      · exact (hax hax').elim
      · exact (hax hax').elim
  · rfl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
