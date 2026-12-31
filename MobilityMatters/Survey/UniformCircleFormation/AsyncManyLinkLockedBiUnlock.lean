module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupBuWalkerUnlocks
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiWalkerPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiUnlockStay

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: `P` is unlocking in a locked `T`; `T` is not Uni-aperiodic

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68-69 (first bullet of the
locked part), with the finish-set definition p. 30 and Proposition 4.1.18. Subtask of #1013.
`M = manyLinkMiddle A`, `P = principalReloc M`, `T = E(M) ∪ P`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 (U stays non-movable in T, n = 6 alternative excluded) | `mllb_unlocking` | PROVED (via subtask #1053 `mllb_nonmovable_stays`, proved; axioms: propext, Classical.choice, Quot.sound) |
| Lemma 5.3.12 p. 69 (T keeps the axis, so is Bi-aperiodic) | `mllb_not_uni` | PROVED (via subtask #1052 `mllb_unlocking_class_two` and `lcl_uni_class`, both proved; standard axioms only) |

Proved here: the relocated walkers `P` form one movable class of `T = B` (classes of `A` map onto
classes of `B` because the class counts agree), the classes of `A \ W` are unchanged, and a
non-movable class of `T` is `U`, to which a relocated walker is consecutive. `T` is not
Uni-aperiodic because `P` would then be a single point while `|P| = |W| ≥ 2`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The lift of `x ↦ mu B (f x)` to the class labels of `A`. -/
noncomputable def buLift (A B : Finset P) (f : P → P) (m : List ℝ) : List ℝ :=
  if hm : ∃ z ∈ A, mu A z = m then mu B (f (Classical.choose hm)) else m

/-- If a bijection maps classes into classes and the class counts agree, it reflects classes. -/
private theorem bu_mu_inj {A B : Finset P} {f : P → P} (hf : Set.BijOn f (A : Set P) (B : Set P))
    (hcl : ∀ x ∈ A, ∀ y ∈ A, mu A x = mu A y → mu B (f x) = mu B (f y))
    (hc : numClasses B = numClasses A) {x y : P} (hx : x ∈ A) (hy : y ∈ A)
    (he : mu B (f x) = mu B (f y)) : mu A x = mu A y := by
  have hh : ∀ z ∈ A, buLift A B f (mu A z) = mu B (f z) := by
    intro z hz
    have hm : ∃ w ∈ A, mu A w = mu A z := ⟨z, hz, rfl⟩
    rw [buLift]
    split
    · rename_i h
      obtain ⟨hw, hwe⟩ := Classical.choose_spec h
      exact hcl _ hw z hz hwe
    · exact absurd hm ‹_›
  have himg : (A.image (mu A)).image (buLift A B f) = B.image (mu B) := by
    ext m
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨f z, hf.mapsTo hz, (hh z hz).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hf.surjOn hb
      exact ⟨mu A z, ⟨z, hz, rfl⟩, hh z hz⟩
  have hinj : Set.InjOn (buLift A B f) ↑(A.image (mu A)) := by
    apply Finset.card_image_iff.1
    rw [himg]
    exact hc
  exact hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)) (by rw [hh x hx, hh y hy, he])

/-- Thin application of `dupbu_walker_unlocks` (cleanup #6611). -/
private theorem bu_walker_unlocks {A : Finset P} (hv : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hl : IsLocked A) (hn : 5 < A.card)
    (hw : (stdWalker A).Nonempty) : IsUnlocking A (stdWalker A) :=
  dupbu_walker_unlocks hv hsec hl hn hw

/-- Thin application of `dupbu_consecutive_map` (cleanup #6611). -/
private theorem bu_consecutive_map {S T : Finset P} {f : P → P}
    (hf : IsOrderIso S T f) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive T (f x) (f y) ↔ Consecutive S x y :=
  dupbu_consecutive_map hf hx hy

/-- Points of a relocation are not external points. -/
private theorem bu_reloc_not_ext {S R : Finset P} (hR : IsRelocation S R) {x : P} (hx : x ∈ R) :
    x ∉ extPts S := by
  obtain ⟨g, hg, hRe⟩ := hR
  intro hxE
  rw [hRe] at hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  rcases (hg.2 z hz).2 with hs | hs
  · exact lt_irrefl _ (hs _ hxE)
  · have h0 := hs _ hxE
    rw [fc_cw_self] at h0
    exact absurd h0 (not_lt_of_ge (fc_cw_mem _ _ _).1)

/-- `manyLinkMap A` fixes every point that is not a standard walker of `A`. -/
private theorem bu_map_fix {A : Finset P} {x : P} (hx : x ∉ stdWalker A) :
    manyLinkMap A x = x := by
  simp only [manyLinkMap, hx, ite_false]

/-- The walker class of `A` is a class: membership is equality of `μ` with any walker. -/
private theorem bu_walker_iff {A : Finset P} (hW : IsAnalogyClass A (stdWalker A)) {w z : P}
    (hw : w ∈ stdWalker A) (hz : z ∈ A) : z ∈ stdWalker A ↔ mu A z = mu A w := by
  obtain ⟨x0, -, hx0⟩ := hW
  rw [hx0] at hw ⊢
  have hw' := (Finset.mem_filter.1 hw).2
  simp only [analogyClass, Finset.mem_filter, hz, true_and]
  exact ⟨fun h => h.trans hw'.symm, fun h => h.trans hw'⟩

/-- Lemma 5.3.12 (Bi-aperiodic locked case): if `A` is locked, `T = E(M) ∪ P` is locked and `A` has equal alpha and beta minima, then the principal relocation `P` is an unlocking class of `T`. -/
theorem mllb_unlocking {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hBT : B = extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
    (hT : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))) :
    IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
      (principalReloc (manyLinkMiddle A)) := by
  rw [← hBT] at hT ⊢
  have hB0 : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
  have hext := hm.external
  have hWA : stdWalker A ⊆ A := Finset.filter_subset _ _
  have hPE : ∀ x ∈ principalReloc (manyLinkMiddle A), x ∉ extPts (manyLinkMiddle A) :=
    fun x hx => bu_reloc_not_ext hp.1 hx
  have hLE : ∀ x ∈ manyLinkLanding A, x ∉ extPts (manyLinkMiddle A) := by
    intro x hx hxE
    rw [hext] at hxE
    exact Finset.disjoint_left.1 hg.landing_disjoint hx hxE
  have hPL : principalReloc (manyLinkMiddle A) = manyLinkLanding A := by
    ext x
    constructor
    · intro hx
      have hxB : x ∈ B := by rw [hBT]; exact Finset.mem_union_right _ hx
      rw [hB0] at hxB
      exact (Finset.mem_union.1 hxB).resolve_left (hPE x hx)
    · intro hx
      have hxB : x ∈ B := by rw [hB0]; exact Finset.mem_union_right _ hx
      rw [hBT] at hxB
      exact (Finset.mem_union.1 hxB).resolve_left (hLE x hx)
  have hBP : B \ principalReloc (manyLinkMiddle A) = A \ stdWalker A := by
    rw [← hext]
    ext x
    rw [hBT, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact hx
      · exact (hn hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hP => hPE x hP hx⟩
  have hf := hg.order
  have hinj : ∀ x ∈ A, ∀ y ∈ A, mu B (manyLinkMap A x) = mu B (manyLinkMap A y) →
      mu A x = mu A y := fun x hx y hy he => bu_mu_inj hf.1 hg.classes hc hx hy he
  have hWcl := hm.movable.1
  obtain ⟨w0, hw0⟩ := h.2.2.2.1
  have hw0A : w0 ∈ A := hWA hw0
  -- the relocated walkers form the class of `manyLinkMap A w0`
  have hPcl : analogyClass B (manyLinkMap A w0) = principalReloc (manyLinkMiddle A) := by
    rw [hPL, ← hg.landing_image]
    ext b
    simp only [analogyClass, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hb, hbe⟩
      obtain ⟨z, hz, rfl⟩ := hf.1.surjOn hb
      exact ⟨z, (bu_walker_iff hWcl hw0 hz).2 (hinj z hz w0 hw0A hbe), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hf.1.mapsTo (hWA hz),
        hg.classes z (hWA hz) w0 hw0A ((bu_walker_iff hWcl hw0 (hWA hz)).1 hz)⟩
  have hPm : IsMovable B (principalReloc (manyLinkMiddle A)) := by
    refine ⟨⟨manyLinkMap A w0, hf.1.mapsTo hw0A, hPcl.symm⟩, ?_, ?_, ?_⟩
    · intro heq
      have h0 : B \ principalReloc (manyLinkMiddle A) = ∅ := by
        rw [heq, Finset.sdiff_self]
      rw [hBP, Finset.sdiff_eq_empty_iff_subset] at h0
      exact hm.movable.2.1 (Finset.Subset.antisymm hWA h0)
    · rw [hBP, hm.movable.2.2.1, hg.center_eq]
    · rw [hBP, hm.movable.2.2.2, hg.radius_eq]
  -- classes of the fixed points do not change
  have hcl : ∀ x ∈ A \ stdWalker A, analogyClass B x = analogyClass A x := by
    intro x hx
    obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.1 hx
    have hfx := bu_map_fix hxW
    ext b
    simp only [analogyClass, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hbe⟩
      obtain ⟨y, hy, rfl⟩ := hf.1.surjOn hb
      have hyx : mu A y = mu A x := hinj y hy x hxA (by rw [hfx]; exact hbe)
      have hyW : y ∉ stdWalker A := by
        intro hyW
        exact hxW ((bu_walker_iff hWcl hyW hxA).2 hyx.symm)
      rw [bu_map_fix hyW]
      exact ⟨hy, hyx⟩
    · rintro ⟨hb, hbe⟩
      have hbW : b ∉ stdWalker A := by
        intro hbW
        exact hxW ((bu_walker_iff hWcl hbW hxA).2 hbe.symm)
      have h1 := hg.classes b hb x hxA hbe
      rw [bu_map_fix hbW, hfx] at h1
      have h2 := hf.1.mapsTo hb
      rw [bu_map_fix hbW] at h2
      exact ⟨h2, h1⟩
  have hWU := bu_walker_unlocks h.2.1 h.2.2.1 hl (by rw [h.1]; exact hn) ⟨w0, hw0⟩
  -- a non-movable class of `B`
  obtain ⟨x, hxB, hxnm⟩ := lcl_locked_has_nonmovable hg.valid hg.onSEC hT
  obtain ⟨z, hzA, rfl⟩ := hf.1.surjOn hxB
  have hzW : z ∉ stdWalker A := by
    intro hzW
    apply hxnm
    have : analogyClass B (manyLinkMap A z) = principalReloc (manyLinkMiddle A) := by
      rw [← hPcl]
      simp only [analogyClass, hg.classes z hzA w0 hw0A ((bu_walker_iff hWcl hw0 hzA).1 hzW)]
    rw [this]
    exact hPm
  have hz : z ∈ A \ stdWalker A := Finset.mem_sdiff.2 ⟨hzA, hzW⟩
  rw [bu_map_fix hzW] at hxnm
  have hAnm := mllb_nonmovable_stays hn h hm hg hp hl hc hsep hR hbi hBT hT hWU hPL hPm hcl hz
    hxnm
  obtain ⟨p, hpA, q, hqA, -, -, -, huniq⟩ := locked_bi_nonmovable h.2.1 h.2.2.1 hl hbi
  obtain ⟨-, -, w, hwW, y, hyA, hcons, hynm⟩ := hWU
  have hyz : mu A y = mu A z := by
    have hy1 := huniq y hyA hynm
    have hz1 := huniq z hzA hAnm
    have hmem : y ∈ analogyClass A z := by
      rw [hz1, ← hy1]
      exact Finset.mem_filter.2 ⟨hyA, rfl⟩
    exact (Finset.mem_filter.1 hmem).2
  have hyW : y ∉ stdWalker A := fun hyW => hzW ((bu_walker_iff hWcl hyW hzA).2 hyz.symm)
  have hcon : Consecutive B (manyLinkMap A w) (manyLinkMap A y) :=
    (bu_consecutive_map hf (hWA hwW) hyA).2 hcons
  rw [bu_map_fix hyW] at hcon
  have hmuB : mu B y = mu B z := by
    have := hg.classes y hyA z hzA hyz
    rwa [bu_map_fix hyW, bu_map_fix hzW] at this
  refine ⟨hT, hPm, manyLinkMap A w, ?_, y, ?_, hcon, ?_⟩
  · rw [hPL, ← hg.landing_image]
    exact Finset.mem_image_of_mem _ hwW
  · have := hf.1.mapsTo hyA
    rwa [bu_map_fix hyW] at this
  · have : analogyClass B y = analogyClass B z := by
      simp only [analogyClass, hmuB]
    rw [this]
    exact hxnm

/-- Lemma 5.3.12 (Bi-aperiodic locked case): under the same hypotheses, with `T = E(M) ∪ P` locked and `P` unlocking in `T`, `T` is not Uni-aperiodic, since `P` would be a single point while `|P| = |W| ≥ 2`. -/
theorem mllb_not_uni {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hLU : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A))) :
    ¬ IsUniAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) := by
  intro hU
  have hTv := (std_relocation_valid hm.valid hp.1).1
  obtain ⟨x, hxT, hPx⟩ := hLU.2.2.1.1
  have hP1 : (principalReloc (manyLinkMiddle A)).card = 1 := by
    rw [hPx, lcl_uni_class hTv hU hxT, Finset.card_singleton]
  have hWA : stdWalker A ⊆ A := Finset.filter_subset _ _
  have hW2 : 2 ≤ (stdWalker A).card :=
    mllb_unlocking_class_two h.2.1 h.2.2.1 hbi
      (bu_walker_unlocks h.2.1 h.2.2.1 hl (by rw [h.1]; exact hn) h.2.2.2.1)
  -- `|P| = |I(M)| = |M| - |E(M)| = |A| - |A \ W| = |W|`
  obtain ⟨g, hgm, hPg⟩ := hp.1
  have hPI : (principalReloc (manyLinkMiddle A)).card = (intPts (manyLinkMiddle A)).card := by
    rw [hPg, Finset.card_image_of_injOn hgm.1]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := manyLinkMiddle A) (OnSEC (manyLinkMiddle A))
  have hE : (extPts (manyLinkMiddle A)).card + (intPts (manyLinkMiddle A)).card =
      (manyLinkMiddle A).card := hsplit
  rw [hm.external, hm.card_eq] at hE
  have hAW := Finset.card_sdiff_add_card_eq_card hWA
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
