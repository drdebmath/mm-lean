module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SatisfiedConcordance

@[expose] public section

/-!
# Unlocked many-link step: the target relocation joins a heaviest external concordance class

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68, pools pp. 25–26, Obs. 4.1.15 p. 26 | `mlug_target_conc` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise cut of `S` at `x` from the base point `k` around `c`: the points `z ∈ S`
whose clockwise angle from `k` is strictly smaller than that of `x`. -/
noncomputable def mlugCut (S : Finset P) (c k x : P) : Finset P :=
  S.filter fun z => cw c k z < cw c k x

/-- For `x ∈ S`, the cut sizes compare strictly exactly as the clockwise angles from `k`:
`|cut x| < |cut y| ↔ cw c k x < cw c k y`. Used in `mlug_target_conc` to read clockwise order
off ranks. -/
theorem mlug_cut_lt {S : Finset P} {c k x y : P} (hx : x ∈ S) :
    (mlugCut S c k x).card < (mlugCut S c k y).card ↔ cw c k x < cw c k y := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro hge
    apply (not_le_of_gt h)
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hzS, hzlt.trans_le hge⟩
  · intro h
    have hsub : mlugCut S c k x ⊆ mlugCut S c k y := by
      intro z hz
      obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzS, hzlt.trans h⟩
    apply lt_of_le_of_ne (Finset.card_le_card hsub)
    intro hcard
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard] <;> exact le_rfl)
    have hxy : x ∈ mlugCut S c k y := Finset.mem_filter.2 ⟨hx, h⟩
    rw [← heq] at hxy
    exact (lt_irrefl _) (Finset.mem_filter.1 hxy).2

/-- A bijection of `S` onto `T` (as sets) gives `T.card = S.card`. -/
theorem mlug_bij_card {S T : Finset P} {f : P → P}
    (hf : Set.BijOn f (S : Set P) (T : Set P)) : T.card = S.card :=
  (Finset.card_nbij f (fun x hx => hf.mapsTo hx) hf.injOn hf.surjOn).symm

/-- If a bijection `f` of `S` onto `T` sends exactly the points of `S` before `x` (from `k`
around `c`) to points of `T` before `y` (from `l` around `d`), the two cuts have the same
size. -/
theorem mlug_cut_card {S T : Finset P} {f : P → P} {c d k l x y : P}
    (hf : Set.BijOn f (S : Set P) (T : Set P))
    (hcut : ∀ z ∈ S, cw c k z < cw c k x ↔ cw d l (f z) < cw d l y) :
    (mlugCut T d l y).card = (mlugCut S c k x).card := by
  symm
  apply Finset.card_nbij f
  · intro z hz
    obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hf.mapsTo hzS, (hcut z hzS).1 hzlt⟩
  · intro a ha b hb hab
    exact hf.injOn (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab
  · intro z hz
    obtain ⟨hzT, hzlt⟩ := Finset.mem_filter.1 hz
    obtain ⟨w, hw, heq⟩ := hf.surjOn hzT
    exact ⟨w, Finset.mem_filter.2 ⟨hw, (hcut w hw).2 (by rw [heq]; exact hzlt)⟩, heq⟩

/-- A clockwise order isomorphism `f` between sets without co-radial points preserves ranks:
the cut of `T` at `f x` from `f k` around `center T` has the size of the cut of `S` at `x`
from `k` around `center S`. -/
theorem mlug_iso_cut_card {S T : Finset P} {f : P → P} (hf : IsOrderIso S T f)
    (hS : ¬ IsCoRadial S) (hT : ¬ IsCoRadial T) {k x : P} (hk : k ∈ S) (hx : x ∈ S) :
    (mlugCut T (center T) (f k) (f x)).card = (mlugCut S (center S) k x).card := by
  obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hS hk hx
  rw [mlg_seq_iso hf hk i]
  have hiT : i < T.card := by rwa [mlug_bij_card hf.1]
  exact (fc_seq_rank hT (hf.1.mapsTo hk) i hiT).trans (fc_seq_rank hS hk i hi).symm

/-- If `x` and `y` lie in the same main sector of `E` around `c`, then for `k, e ∈ E` the point
`x` comes before `e` clockwise from `k` iff `y` does: moving a point inside its sector does not
change its position relative to `E`. -/
theorem mlug_sector_cut {E : Finset P} {c k e x y : P}
    (hs : SameSector c E x y) (hk : k ∈ E) (he : e ∈ E) :
    cw c k x < cw c k e ↔ cw c k y < cw c k e := by
  suffices hforward : ∀ a b : P, (∀ v ∈ E, cw c a b < cw c a v) →
      (cw c k a < cw c k e ↔ cw c k b < cw c k e) by
    rcases hs with hs | hs
    · exact hforward x y hs
    · exact (hforward y x hs).symm
  intro a b hab
  rcases acc_cw_cases c k a b with ⟨hab₁, hab₂⟩ | ⟨hab₁, hab₂⟩
  · rcases acc_cw_cases c k a e with ⟨hae₁, hae₂⟩ | ⟨hae₁, hae₂⟩
    · have h := hab e he
      rw [hab₂, hae₂] at h
      constructor <;> intro h' <;> linarith
    · constructor <;> intro h' <;> linarith
  · exfalso
    have h := hab k hk
    rcases acc_cw_cases c k a k with ⟨-, hak⟩ | ⟨-, hak⟩ <;>
      rw [fc_cw_self] at hak <;> rw [hab₂, hak] at h <;>
      linarith [(fc_cw_mem c k b).1, Real.pi_pos]

/-- For a relocation `R` of the internal points of a nonempty `S`, the set `U = E(S) ∪ R` has
the centre of `SED(S)`, all its points on its SEC, `|U| = |S|`, `R` disjoint from `E(S)`, and
for external base and end points the clockwise cut sizes in `U` and in `S` agree. -/
theorem mlug_reloc_data {S R : Finset P} (hne : S.Nonempty) (hrel : IsRelocation S R) :
    let U := extPts S ∪ R
    center U = center S ∧ (∀ x ∈ U, OnSEC U x) ∧ U.card = S.card ∧
      Disjoint R (extPts S) ∧
      ∀ k ∈ extPts S, ∀ e ∈ extPts S,
        (mlugCut U (center U) k e).card = (mlugCut S (center S) k e).card := by
  obtain ⟨f, hf, rfl⟩ := hrel
  let E := extPts S
  let I := intPts S
  let U := E ∪ I.image f
  change center U = center S ∧ (∀ x ∈ U, OnSEC U x) ∧ U.card = S.card ∧
    Disjoint (I.image f) E ∧
    ∀ k ∈ E, ∀ e ∈ E,
      (mlugCut U (center U) k e).card = (mlugCut S (center S) k e).card
  have hfE : ∀ x ∈ I, f x ∉ E := by
    intro x hx he
    rcases (hf.2 x hx).2 with h | h
    · exact (lt_irrefl _) (h (f x) he)
    · have hlt := h (f x) he
      rw [fc_cw_self] at hlt
      exact (not_lt_of_ge (fc_cw_mem _ _ _).1) hlt
  have hEU : E ⊆ U := Finset.subset_union_left
  have hon : ∀ z ∈ U, OnSEC S z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact (fc_ext_mem hz).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact (hf.2 x hx).1
  obtain ⟨hc, hr⟩ := ft_center_radius hne hEU hon
  let q : P → P := fun x => if x ∈ E then x else f x
  have hqe : ∀ x ∈ E, q x = x := fun x hx => if_pos hx
  have hqi : ∀ x ∈ I, q x = f x := by
    intro x hx
    exact if_neg (fun he => (fc_int_mem hx).2 (fc_ext_mem he).2)
  have hsplit : ∀ x ∈ S, x ∈ E ∨ x ∈ I := by
    intro x hx
    by_cases h : OnSEC S x
    · exact Or.inl (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hx, h⟩)
  have hbij : Set.BijOn q (S : Set P) (U : Set P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change q x ∈ U
      rcases hsplit x hx with he | hi
      · rw [hqe x he]
        exact hEU he
      · rw [hqi x hi]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem f hi)
    · intro x hx y hy hxy
      rcases hsplit x hx with hx | hx <;> rcases hsplit y hy with hy | hy
      · simpa only [hqe x hx, hqe y hy] using hxy
      · rw [hqe x hx, hqi y hy] at hxy
        exact (hfE y hy (hxy ▸ hx)).elim
      · rw [hqi x hx, hqe y hy] at hxy
        exact (hfE x hx (hxy.symm ▸ hy)).elim
      · exact hf.1 hx hy (by simpa only [hqi x hx, hqi y hy] using hxy)
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact ⟨x, (fc_ext_mem hx).1, hqe x hx⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨y, (fc_int_mem hy).1, hqi y hy⟩
  refine ⟨hc, ?_, mlug_bij_card hbij, ?_, ?_⟩
  · intro x hx
    unfold OnSEC
    rw [hc, hr]
    exact hon x hx
  · apply Finset.disjoint_left.2
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hfE y hy
  · intro k hk e he
    rw [hc]
    apply mlug_cut_card hbij
    intro x hx
    rcases hsplit x hx with hx | hx
    · rw [hqe x hx]
    · rw [hqi x hx]
      exact mlug_sector_cut (hf.2 x hx).2 hk he

/-- In a Valid set on its SEC with no axis, any two satisfied points are concordant: both are
fixed by the target map, hence vertices of the target regular polygon. -/
theorem mlug_satisfied_pair {S : Finset P} (hv : IsValid S)
    (hS : ∀ z ∈ S, OnSEC S z) (ha : ¬ HasAxis S) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hsx : Satisfied S x) (hsy : Satisfied S y) :
    Concordant S x y := by
  exact satisfied_concordant_pair hv hS ha hx hy hsx hsy

/-- Lemma 5.3.11 (pp. 67–68), unlocked many-link step, with the pools of pp. 25–26: with
`M = manyLinkMiddle A` and `R` the target image of `I(M)` (assumed a relocation), some
`K ⊆ E(M)` with `maxConc A ≤ |K|` and some `y ∈ R` satisfy `K ∪ R ⊆` the concordance class of
`y` in `E(M) ∪ R`. The hypotheses `hn` and `hb` are not used by the proof. -/
theorem mlug_target_conc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hT : ¬ HasAxis (primeSet (manyLinkMiddle A)))
    (hR : IsRelocation (manyLinkMiddle A)
      ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)))) :
    ∃ K ⊆ extPts (manyLinkMiddle A), maxConc A ≤ K.card ∧
      ∃ y ∈ (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)),
        K ∪ (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) ⊆
          concordanceClass (extPts (manyLinkMiddle A) ∪
            (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) y := by
  classical
  obtain ⟨-, hAv, hsec, -, -⟩ := h
  let M := manyLinkMiddle A
  let E := extPts M
  let R := (intPts M).image (target M)
  let T := primeSet M
  let U := E ∪ R
  have hM₅ : 5 ≤ M.card := hm.valid.1
  have hM₂ : 2 ≤ M.card := by omega
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hIne : (intPts M).Nonempty := by
    obtain ⟨w, hw, -⟩ := hm.some_unsatisfied
    change (intPts (manyLinkMiddle A)).Nonempty
    rw [hm.internal]
    exact ⟨antiFoot A w, Finset.mem_image_of_mem _ hw⟩
  have hex : ∃ τ, IsTargetMap M τ := by
    by_contra hnone
    obtain ⟨x, hx⟩ := hIne
    have ht : target M x = x := by unfold target; rw [dif_neg hnone]
    have hxR : x ∈ R := Finset.mem_image.2 ⟨x, hx, ht⟩
    obtain ⟨f, hf, heq⟩ := hR
    change R = (intPts M).image f at heq
    rw [heq] at hxR
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hxR
    exact (fc_int_mem hx).2 (hf.2 z hz).1
  have ht : ∀ z, target M z = Classical.choose hex z := by
    intro z
    unfold target
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨σ, φ, τ, hbody⟩ := Classical.choose_spec hex
  dsimp only at hbody
  obtain ⟨hσ, hσfix, hτ, hcomp, hcases⟩ := hbody
  obtain ⟨C, hchosen, hCfix⟩ :
      ∃ C, ChosenClass T (pool2 M T) C ∧ ∀ x ∈ C ∩ E, τ x = x := by
    rcases hcases with ⟨-, hnr, -⟩ | ⟨-, -, hc⟩ | ⟨hax, -⟩ | ⟨hax, -⟩
    · exact (hnr hm.ready).elim
    · exact hc
    · exact (hT hax).elim
    · exact (hT hax).elim
  let K := C ∩ E
  have hKE : K ⊆ E := fun x hx => (Finset.mem_inter.1 hx).2
  have hHeavy : C ∈ heaviestClasses T (fun D => (D ∩ E).card) := by
    have hmem := hchosen.1
    unfold pool2 at hmem
    dsimp only at hmem
    split_ifs at hmem
    · exact (Finset.mem_filter.1 hmem).1
    · exact hmem
  have hmax : ∀ D ∈ T.image (concordanceClass T), (D ∩ E).card ≤ K.card := by
    unfold heaviestClasses at hHeavy
    exact (Finset.mem_filter.1 hHeavy).2
  have hTform : T = E ∪ principalReloc M := by
    change primeSet M = _
    unfold primeSet
    rw [if_pos hm.ready]
  have hET : E ⊆ T := by rw [hTform]; exact Finset.subset_union_left
  have hTd := mlug_reloc_data hMne hp.1
  have hcT : center T = center M := by rw [hTform]; exact hTd.1
  have hCT : ¬ IsCoRadial T := by
    rw [hTform]
    exact fc_noCoRad_onSEC hTd.2.1
  have htransport : ∀ x ∈ E, ∀ y ∈ E, Concordant A x y → Concordant T x y := by
    intro x hx y hy hxy
    have hxA : x ∈ A \ stdWalker A := by rw [← hm.external]; exact hx
    have hyA : y ∈ A \ stdWalker A := by rw [← hm.external]; exact hy
    have hf := mlg_iso_comp (mlg_rad_facts hAv hsec hm) hσ
    exact (mlg_concordant hf (hcT.trans hm.center_eq) hAv.2.1 hCT (mlug_bij_card hf.1)
      (Finset.sdiff_subset hxA) (Finset.sdiff_subset hyA)
      (by rw [mlgRad, if_neg (Finset.mem_sdiff.1 hxA).2, hσfix x hx])
      (by rw [mlgRad, if_neg (Finset.mem_sdiff.1 hyA).2, hσfix y hy])).2 hxy
  let Q := A.filter (Satisfied A)
  have hQcard : Q.card = maxConc A := satisfied_card_eq_maxConc hAv hsec ha
  have hQE : Q ⊆ E := by
    intro x hx
    obtain ⟨hxA, hxs⟩ := Finset.mem_filter.1 hx
    change x ∈ extPts (manyLinkMiddle A)
    rw [hm.external]
    exact Finset.mem_sdiff.2 ⟨hxA, fun hw => hg.walkers_unsatisfied x hw hxs⟩
  have hA₅ : 5 ≤ A.card := hAv.1
  obtain ⟨a, haA⟩ := Finset.card_pos.1 (show 0 < A.card by omega)
  have hself : a ∈ concordanceClass A a :=
    Finset.mem_filter.2 ⟨haA, concordant_refl hsec haA⟩
  have hpos : 0 < maxConc A := (Finset.card_pos.2 ⟨a, hself⟩).trans_le
    (Finset.le_sup (f := fun z => (concordanceClass A z).card) haA)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (show 0 < Q.card by rw [hQcard]; exact hpos)
  have hQsub : Q ⊆ concordanceClass T a₀ ∩ E := by
    intro x hx
    obtain ⟨ha₀A, ha₀s⟩ := Finset.mem_filter.1 ha₀
    obtain ⟨hxA, hxs⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hET (hQE hx),
      htransport a₀ (hQE ha₀) x (hQE hx)
        (mlug_satisfied_pair hAv hsec ha ha₀A hxA ha₀s hxs)⟩, hQE hx⟩
  have hle : maxConc A ≤ K.card := hQcard.symm.le.trans
    ((Finset.card_le_card hQsub).trans (hmax _ (Finset.mem_image_of_mem _ (hET (hQE ha₀)))))
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (hpos.trans_le hle)
  have hkE := hKE hk
  have hkM : k ∈ M := (fc_ext_mem hkE).1
  let G := (Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card)
  let F : P → P := fun x => τ (σ x)
  have hF : IsOrderIso M G F := mlg_iso_comp hσ hτ
  have hFfix : ∀ z ∈ K, F z = z := by
    intro z hz
    change τ (σ z) = z
    rw [hσfix z (hKE hz), hCfix z hz]
  have hkG : k ∈ G := by rw [← hFfix k hk]; exact hF.1.mapsTo hkM
  have hFR : (intPts M).image F = R := by
    apply Finset.image_congr
    intro x hx
    exact (ht x |>.trans (hcomp x (fc_int_mem hx).1)).symm
  obtain ⟨hcU, hUon, hUcard, hdisj, hRank⟩ := mlug_reloc_data hMne hR
  have hCU : ¬ IsCoRadial U := fc_noCoRad_onSEC hUon
  have hrM := ft_radius_pos hm.valid
  have hCG : ¬ IsCoRadial G := acc_poly_noCoRad (center M) hrM φ hM₂
  have hcG : center G = center U := (acc_poly_center (center M) hrM φ hM₂).1.trans hcU.symm
  have hcard : G.card = U.card := (mlug_bij_card hF.1).trans hUcard.symm
  have hEU : E ⊆ U := Finset.subset_union_left
  have hRU : R ⊆ U := Finset.subset_union_right
  have hkU := hEU hkE
  let g : P → P := fun z => cwSeq G k (mlugCut U (center U) k z).card
  have hgo : IsOrderIso U G g := acc_iso hCU hCG hcard hkU hkG
  have hgE : ∀ x ∈ E, g x = F x := by
    intro x hx
    have hs : cwSeq M k (mlugCut M (center M) k x).card = x :=
      acc_seq_rank_eq hm.valid.2.1 hkM (fc_ext_mem hx).1 rfl
    calc
      g x = cwSeq G k (mlugCut M (center M) k x).card :=
        congrArg (cwSeq G k) (hRank k hkE x hx)
      _ = F (cwSeq M k (mlugCut M (center M) k x).card) := by
        rw [mlg_seq_iso hF hkM, hFfix k hk]
      _ = F x := congrArg F hs
  have hgk : g k = k := (hgE k hkE).trans (hFfix k hk)
  have hgR : ∀ x ∈ R, g x ∈ R := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := hF.1.surjOn (hgo.1.mapsTo (hRU hx))
    by_cases he : z ∈ E
    · have hzx : z = x := hgo.1.injOn (hEU he) (hRU hx) ((hgE z he).trans heq)
      exact (Finset.disjoint_left.1 hdisj hx (hzx ▸ he)).elim
    · have hi : z ∈ intPts M := Finset.mem_filter.2 ⟨hz, fun hon =>
        he (Finset.mem_filter.2 ⟨hz, hon⟩)⟩
      rw [← heq, ← hFR]
      exact Finset.mem_image_of_mem F hi
  have hginj : Set.InjOn g (R : Set P) := hgo.1.injOn.mono (Finset.coe_subset.2 hRU)
  have hImg : R.image g = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hgR z hz
    · rw [Finset.card_image_of_injOn hginj] <;> exact le_rfl
  have hgb : Set.BijOn g (R : Set P) (R : Set P) := by
    refine ⟨hgR, hginj, ?_⟩
    intro x hx
    change x ∈ R at hx
    rw [← hImg] at hx
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.1 hx
    exact ⟨z, hz, heq⟩
  have hgrank : ∀ x ∈ U, (mlugCut G (center G) k (g x)).card =
      (mlugCut U (center U) k x).card := by
    intro x hx
    have hrank := mlug_iso_cut_card hgo hCU hCG hkU hx
    rw [hgk] at hrank
    exact hrank
  have hglt : ∀ x ∈ R, ∀ z ∈ R, cw (center U) k x < cw (center U) k z ↔
      cw (center U) k (g x) < cw (center U) k (g z) := by
    intro x hx z hz
    have hgx : g x ∈ G := hgo.1.mapsTo (hRU hx)
    have he := mlug_cut_lt (c := center G) (k := k) (y := g z) hgx
    rw [hgrank x (hRU hx), hgrank z (hRU hz), hcG] at he
    exact (mlug_cut_lt (hRU hx)).symm.trans he
  have hgRfix : ∀ z ∈ R, g z = z := by
    intro z hz
    have heq := mlug_cut_card hgb (fun x hx => hglt x hx z hz)
    have hang : cw (center U) k (g z) = cw (center U) k z := by
      rcases lt_trichotomy (cw (center U) k (g z)) (cw (center U) k z) with hlt | he | hgt
      · have hh := (mlug_cut_lt (c := center U) (k := k) (y := z) (hgR z hz)).2 hlt
        omega
      · exact he
      · have hh := (mlug_cut_lt (c := center U) (k := k) (y := g z) hz).2 hgt
        omega
    exact fc_theta_inj hCU (hRU (hgR z hz)) (hRU hz) hang
  have hfix : ∀ z ∈ K ∪ R, z ∈ U ∧ g z = z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact ⟨hEU (hKE hz), (hgE z (hKE hz)).trans (hFfix z hz)⟩
    · exact ⟨hRU hz, hgRfix z hz⟩
  obtain ⟨y, hy⟩ := hIne.image (target M)
  refine ⟨K, hKE, hle, y, hy, ?_⟩
  change K ∪ R ⊆ concordanceClass U y
  intro x hx
  obtain ⟨hxU, hgx⟩ := hfix x hx
  obtain ⟨hyU, hgy⟩ := hfix y (Finset.mem_union_right _ hy)
  have hxG : x ∈ G := by rw [← hgx]; exact hgo.1.mapsTo hxU
  have hyG : y ∈ G := by rw [← hgy]; exact hgo.1.mapsTo hyU
  exact Finset.mem_filter.2 ⟨hxU,
    (mlg_concordant hgo hcG hCU hCG hcard hyU hxU hgy hgx).1
      (acc_poly_conc (center M) hrM φ hM₂ hyG hxG)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
