module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymmetric
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAsymmetric
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLocked

@[expose] public section

/-!
# Progress across one standard Uniform Circle Formation link

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.11 p. 66 | `many_link_classes`, `many_link_axis` | PROVED |
| Flocchini2017Uniform, Lemma 5.3.11 pp. 66–68 | `many_link_satisfied` | PROVED |
| Flocchini2017Uniform, Lemma 5.3.12 pp. 68–70 | `many_link_locked` | PROVED |

The proofs combine the radial, relocation, target, and locked-case lemmas of the imported
`AsyncManyLink*` files. A class maps to one class across the link and an equal class count rules out mergers.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open Classical

/-- The number of satisfied points of `S`, the measure that Lemma 5.3.11 shows does not
decrease across a link (strictly increases from an unlocked set). -/
noncomputable def manySatisfiedCount (S : Finset P) : ℕ :=
  (S.filter (Satisfied S)).card

/-- The number of analogy classes of `S` that are not movable, the measure used for a locked
set in Lemma 5.3.12. -/
noncomputable def manyNonmovableCount (S : Finset P) : ℕ :=
  ((S.image (analogyClass S)).filter fun C => ¬ IsMovable S C).card

private theorem many_link_geometry {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) :
    ManyLinkRadialFacts A ∧ ManyLinkRelocationFacts A B := by
  have hm := many_link_radial hn h
  have hcard := hm.card_eq.trans h.1
  have hCorr := stdFinish_corr hn (manyLinkMiddle A) hcard hm.valid hm.ready
  have hAnalog := stdFinish_analogous hn (manyLinkMiddle A) hcard hm.valid hm.ready
  have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
  refine ⟨hm, many_link_relocation h hm hCorr ?_ finishEquivariant_stdFinish ?_⟩
  · rw [hB]
    exact hAnalog
  · intro F S hS x hx
    exact std_target_frame F hS hx

private theorem many_link_class_image {A B : Finset P} (hg : ManyLinkRelocationFacts A B) :
    ∃ push : List ℝ → List ℝ,
      (A.image (mu A)).image push = B.image (mu B) ∧
        ∀ x ∈ A, push (mu A x) = mu B (manyLinkMap A x) := by
  classical
  let push (l : List ℝ) :=
    if h : ∃ x ∈ A, mu A x = l then mu B (manyLinkMap A (Classical.choose h)) else []
  have hpush (x : P) (hx : x ∈ A) : push (mu A x) = mu B (manyLinkMap A x) := by
    have h : ∃ y ∈ A, mu A y = mu A x := ⟨x, hx, rfl⟩
    unfold push
    rw [dite_eq_left h]
    exact hg.classes _ (Classical.choose_spec h).1 x hx (Classical.choose_spec h).2
  refine ⟨push, ?_, hpush⟩
  ext l
  constructor
  · intro hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨manyLinkMap A x, hg.order.1.mapsTo hx, (hpush x hx).symm⟩
  · intro hl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨x, hx, hxy⟩ := hg.order.1.surjOn hy
    exact Finset.mem_image.mpr ⟨mu A x, Finset.mem_image_of_mem _ hx, by
      rw [hpush x hx, hxy]⟩

private theorem many_link_no_merge {A B : Finset P} (hm : ManyLinkRadialFacts A)
    (hg : ManyLinkRelocationFacts A B) (hc : numClasses B = numClasses A) :
    ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e := by
  classical
  obtain ⟨push, himg, hpush⟩ := many_link_class_image hg
  have hcard : ((A.image (mu A)).image push).card = (A.image (mu A)).card := by
    rw [himg]
    exact hc
  have hinj := Finset.card_image_iff.mp hcard
  intro l hl e he hle
  have he' := Finset.mem_sdiff.mp he
  rw [← hg.landing_image] at hl
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨p, -, hW⟩ := hm.movable.1
  have hw' : w ∈ A ∧ mu A w = mu A p := by
    rw [hW] at hw
    exact Finset.mem_filter.mp hw
  have hf : manyLinkMap A e = e := by simp [manyLinkMap, he'.2]
  have hwe : mu A w = mu A e := hinj
    (Finset.mem_image_of_mem _ hw'.1) (Finset.mem_image_of_mem _ he'.1) (by
      rw [hpush w hw'.1, hpush e he'.1, hf]
      exact hle)
  apply he'.2
  rw [hW]
  exact Finset.mem_filter.mpr ⟨he'.1, hwe.symm.trans hw'.2⟩

private theorem many_link_foot_eq {S : Finset P} (hS : IsValid S) {x : P}
    (hx : OnSEC S x) : foot S x = x := by
  unfold foot
  rw [show dist x (center S) = radius S from hx, div_self (ft_radius_pos hS).ne', one_smul]
  abel

/-- Lemma 5.3.11 (p. 66): across one standard link `A → B` with more than five robots, the
number of analogy classes does not increase. Each class of `A` is sent to one class of `B`, and
every class of `B` is reached. Used by `many_link_locked` to split off the merger case. -/
theorem many_link_classes {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) :
    numClasses B ≤ numClasses A := by
  obtain ⟨_, hg⟩ := many_link_geometry hn h
  obtain ⟨push, himg, _⟩ := many_link_class_image hg
  rw [numClasses, numClasses, ← himg]
  exact Finset.card_image_le

/-- Lemma 5.3.11 (p. 66): across one standard link `A → B` with more than five robots, an axis
`v` of `A` is an axis of `B`, the targets of `A` and of `B` have the same image, and every
non-walker of `A` keeps its target. -/
theorem many_link_axis {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) {v : P} (hv : IsAxis A v) :
    IsAxis B v ∧ A.image (target A) = B.image (target B) ∧
      ∀ x ∈ A \ stdWalker A, target A x = target B x := by
  obtain ⟨hm, hg⟩ := many_link_geometry hn h
  exact ⟨hg.axes v hv, many_link_symmetric_targets hn h hm hg ⟨v, hv⟩⟩

/-- Lemma 5.3.11 (pp. 66–68): across one standard link `A → B` with more than five robots that
keeps the number of analogy classes, and where `A` has an axis exactly when `B` has one, the number
of satisfied points does not decrease, and it strictly increases when `A` is not locked.
The symmetric case uses `many_link_symmetric_targets`/`many_link_symmetric_gain`, the asymmetric
case `many_link_asymmetric_satisfaction`. -/
theorem many_link_satisfied {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hc : numClasses B = numClasses A) (ha : HasAxis A ↔ HasAxis B) :
    manySatisfiedCount A ≤ manySatisfiedCount B ∧
      (¬ IsLocked A → manySatisfiedCount A < manySatisfiedCount B) := by
  obtain ⟨hm, hg⟩ := many_link_geometry hn h
  have hp := std_principalReloc_spec hm.valid
  have hsep := many_link_no_merge hm hg hc
  by_cases hAxis : HasAxis A
  · have htargets := (many_link_symmetric_targets hn h hm hg hAxis).2
    have hfixed : A.filter (Satisfied A) ⊆ A \ stdWalker A := by
      intro x hx
      obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hx, fun hw => hg.walkers_unsatisfied x hw hs⟩
    have hsub : A.filter (Satisfied A) ⊆ B.filter (Satisfied B) := by
      intro x hx
      have hstay := hfixed hx
      obtain ⟨hmem, hnW⟩ := Finset.mem_sdiff.mp hstay
      have hBx : x ∈ B := by
        have hmapped := hg.order.1.mapsTo hmem
        simpa [manyLinkMap, hnW] using hmapped
      refine Finset.mem_filter.mpr ⟨hBx, ?_⟩
      have hs := (Finset.mem_filter.mp hx).2
      unfold Satisfied at hs ⊢
      rw [many_link_foot_eq hg.valid (hg.onSEC x hBx), ← htargets x hstay]
      rwa [many_link_foot_eq h.2.1 (h.2.2.1 x hmem)] at hs
    refine ⟨Finset.card_le_card hsub, fun hu => ?_⟩
    obtain ⟨l, hl, hs⟩ := many_link_symmetric_gain hn h hm hg hp hAxis hu hsep
    have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
    have hlB : l ∈ B.filter (Satisfied B) :=
      Finset.mem_filter.mpr ⟨hB ▸ Finset.mem_union_right _ hl, hs⟩
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
      Finset.disjoint_left.mp hg.landing_disjoint hl (hfixed (heq ▸ hlB))⟩)
  · exact many_link_asymmetric_satisfaction hn h hm hg hp hAxis (hAxis ∘ ha.mpr) hsep

/-- Lemma 5.3.12 (pp. 68–70): across one standard link `A → B` with more than five robots from a
locked `A`, either `B` is not locked, or the number of analogy classes drops, or the number of
non-movable analogy classes drops. Without a merger it rests on
`many_link_locked_without_merge`. -/
theorem many_link_locked {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hl : IsLocked A) :
    ¬ IsLocked B ∨ numClasses B < numClasses A ∨
      manyNonmovableCount B < manyNonmovableCount A := by
  have hc := many_link_classes hn h
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact Or.inr (Or.inl hlt)
  · obtain ⟨hm, hg⟩ := many_link_geometry hn h
    rcases many_link_locked_without_merge hn h hm hg (std_principalReloc_spec hm.valid)
        hl heq (many_link_no_merge hm hg heq) with hu | hnm
    · exact Or.inl hu
    · exact Or.inr (Or.inr hnm)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
