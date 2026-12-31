module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses

@[expose] public section

/-!
# Locked asymmetric link: the target of `manyLinkMiddle A` is the `pool2` case

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69, targets in Ready Valid sets
pp. 25–26 (case 2, `pool2`), Observation 4.1.2 p. 22. Subtask of #1035 (step 1).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 with the target definition pp. 25–26 | `mlta_target_case2` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Clockwise iteration splits additively: advancing `i + j` steps from `x` equals advancing `j` steps from `x`, then `i` more steps. -/
private theorem mlta_seq_add (S : Finset P) (x : P) (i j : ℕ) :
    cwSeq S x (i + j) = cwSeq S (cwSeq S x j) i :=
  Function.iterate_add_apply _ _ _ _

/-- If `x` and `y` in `S` have the same angle sequence `alphaSeq` and `S` is not co-radial, then their clockwise successors `cwNext S x` and `cwNext S y` also have the same angle sequence (a cyclic shift of the common sequence). -/
private theorem mlta_alpha_next {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (h : alphaSeq S x = alphaSeq S y) :
    alphaSeq S (cwNext S x) = alphaSeq S (cwNext S y) := by
  have hentry (i : ℕ) (hi : i < S.card) :
      theta S (cwSeq S x i) (cwSeq S x (i + 1)) =
        theta S (cwSeq S y i) (cwSeq S y (i + 1)) := by
    have get_eq (l r : List ℝ) (he : l = r) (hl : i < l.length) (hr : i < r.length) :
        l[i] = r[i] := by subst r; rfl
    have he := get_eq _ _ h (by simpa [alphaSeq] using hi) (by simpa [alphaSeq] using hi)
    simpa only [alphaSeq, List.getElem_ofFn] using he
  have hfirst (z : P) (i : ℕ) : cwSeq S (cwNext S z) i = cwSeq S z (i + 1) :=
    (mlta_seq_add S z i 1).symm
  apply List.ext_getElem
  · simp [alphaSeq]
  · intro i hi _
    have hi' : i < S.card := by simpa [alphaSeq] using hi
    simp only [alphaSeq, List.getElem_ofFn, hfirst]
    by_cases hn : i + 1 < S.card
    · exact hentry _ hn
    · have he : i + 1 = S.card := by omega
      rw [he, fc_seq_succ S x S.card, fc_seq_succ S y S.card,
        fc_seq_card hC hx, fc_seq_card hC hy]
      exact hentry 0 (Finset.card_pos.2 ⟨x, hx⟩)

/-- If `S` is valid and some node `q` of `S` has analogy class `{q}` (a singleton), then `S` is aperiodic: the angle sequences of distinct nodes are pairwise distinct. -/
private theorem mlta_aperiodic_of_singleton {S : Finset P} (hS : IsValid S)
    {q : P} (hq : q ∈ S) (hs : analogyClass S q = {q}) : IsAperiodic S := by
  change (S.image (alphaSeq S)).card = S.card
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  have hshift (k : ℕ) : alphaSeq S (cwSeq S x k) = alphaSeq S (cwSeq S y k) := by
    induction k with
    | zero => exact hxy
    | succ k ih =>
      rw [fc_seq_succ, fc_seq_succ]
      exact mlta_alpha_next hS.2.1 (fc_seq_mem hx' k) (fc_seq_mem hy' k) ih
  -- Shift both starting points until the first reaches the singleton class.
  obtain ⟨k, hk, hkq⟩ := mlg_seq_surj hS.2.1 hx' hq
  have he := hshift k
  rw [hkq] at he
  have hyq : cwSeq S y k = q := by
    have hmem : cwSeq S y k ∈ analogyClass S q :=
      Finset.mem_filter.2 ⟨fc_seq_mem hy' k, by simp only [mu, betaSeq, he]⟩
    simpa only [hs, Finset.mem_singleton] using hmem
  have heq := congrArg (fun z => cwSeq S z (S.card - k)) (hkq.trans hyq.symm)
  change cwSeq S (cwSeq S x k) (S.card - k) = cwSeq S (cwSeq S y k) (S.card - k) at heq
  rwa [← mlta_seq_add, ← mlta_seq_add, Nat.sub_add_cancel hk.le,
    fc_seq_card hS.2.1 hx', fc_seq_card hS.2.1 hy'] at heq

/-- If `S` is valid and has a reflection axis (`HasAxis S`), then the minimal angle sequences coincide: `alphaMin S = betaMin S`. -/
private theorem mlta_min_eq_of_axis {S : Finset P} (hS : IsValid S) :
    HasAxis S → alphaMin S = betaMin S := by
  rintro ⟨v, hv, himage⟩
  have hvv : dot v v ≠ 0 := by rw [← mlg_norm_sq]; positivity
  let F := mlgFrame (center S) (mlgRef v v) (mlgRef_orth hvv rfl)
  have hF : S.image F.toLocal = S := by
    convert himage using 1
    exact Finset.image_congr fun x _ => mlgRef_reflect hvv x
  have hd : ¬ 0 < F.R.det := mlgRef_det hvv rfl
  have hnon : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  simpa only [hF, ite_eq_right hd] using fc_alphaMin F hnon hS.2.1

/-- Lemma 5.3.12 (p. 69) for a locked `A` without axis, with a principal relocation of `manyLinkMiddle A` that has no strictly larger analogy class and is not bi-aperiodic with differing minima: the walker is a single node `p`, the principal relocation is a single node `q`, and the target map falls in the `pool2` case. Concretely there are `φ`, an order isomorphism `τ'` from the extended points together with the relocation onto the polygon vertices, and a heaviest class `C` fixed pointwise by `τ'` on its extended points, with `τ' q = target (manyLinkMiddle A) (antiFoot A p)`. -/
theorem mlta_target_case2 {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hnp : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C)
    (ha : ¬ HasAxis A) (hUB : ¬ (alphaMin A ≠ betaMin A ∧ IsBiAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))))
    (hR : IsRelocation (manyLinkMiddle A) ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)))) :
    ∃ p q : P, stdWalker A = {p} ∧ principalReloc (manyLinkMiddle A) = {q} ∧
      ∃ (φ : ℝ) (τ' : P → P) (C : Finset P),
        IsOrderIso (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
          ((Finset.range (manyLinkMiddle A).card).image
            (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)) τ' ∧
        C ∈ heaviestClasses (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
          (fun K => (K ∩ extPts (manyLinkMiddle A)).card) ∧
        (∀ x ∈ C ∩ extPts (manyLinkMiddle A), τ' x = x) ∧
        τ' q = target (manyLinkMiddle A) (antiFoot A p) := by
  classical
  clear hn hg hc hsep
  let M := manyLinkMiddle A
  let T := extPts M ∪ principalReloc M
  have hA := h.2.1
  have hsecA := h.2.2.1
  have hAp := locked_sec_aperiodic hA hsecA hl
  have hU : IsUniAperiodic A := by
    refine ⟨hAp, fun he => ha ?_⟩
    obtain ⟨v, hv, _⟩ := lcl_bi_axis hA hsecA ⟨hAp, he⟩
    exact ⟨v, hv⟩
  obtain ⟨p, hpA, hW⟩ := hm.movable.1
  rw [uni_aperiodic_class hA hU hpA] at hW
  have hI : intPts M = {antiFoot A p} := by rw [hm.internal, hW, Finset.image_singleton]
  have hin : antiFoot A p ∈ intPts M := by rw [hI]; exact Finset.mem_singleton_self _
  obtain ⟨f, hf, hP⟩ := hp.1
  let q := f (antiFoot A p)
  have hQ : principalReloc M = {q} := by rw [hP, hI, Finset.image_singleton]
  have hq : q ∈ T := Finset.mem_union_right _ (by rw [hQ]; exact Finset.mem_singleton_self _)
  have hclass : analogyClass T q = {q} := by
    apply le_antisymm
    · by_contra hnsub
      apply hnp
      refine ⟨analogyClass T q, ⟨q, hq, rfl⟩, ?_⟩
      rw [hQ]
      exact lt_of_le_of_ne (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hq, rfl⟩))
        (fun he => hnsub he.ge)
    · exact Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hq, rfl⟩)
  have hTv : IsValid T := (std_relocation_valid hm.valid hp.1).1
  have haper := mlta_aperiodic_of_singleton hTv hq hclass
  have hnoAxis : ¬ HasAxis T := fun haT => hUB ⟨hU.2, haper, mlta_min_eq_of_axis hTv haT⟩
  have hready : IsReady M := hm.ready
  have hprime : primeSet M = T := by rw [primeSet, ite_eq_left hready]
  have ht : IsTargetMap M (target M) := by
    by_cases hex : ∃ τ, IsTargetMap M τ
    · have htarget : target M = Classical.choose hex := by
        funext x
        rw [target, dite_eq_left hex]
      rw [htarget]
      exact Classical.choose_spec hex
    · exfalso
      obtain ⟨g, hg', hgimg⟩ := hR
      have hgmem : g (antiFoot A p) ∈ (intPts M).image (target M) := by
        rw [hgimg]
        exact Finset.mem_image_of_mem _ hin
      rw [hI, Finset.image_singleton, Finset.mem_singleton, target, dite_eq_right hex] at hgmem
      exact (Finset.mem_filter.1 hin).2 (hgmem ▸ (hg'.2 _ hin).1)
  obtain ⟨σ, φ, τ', hσ, hfix, hτ', hτ, hcases⟩ := ht
  rw [hprime] at hσ hτ' hcases
  have hpM : antiFoot A p ∈ M := (Finset.mem_filter.1 hin).1
  have hσq : σ (antiFoot A p) = q := by
    have hs := hσ.1.mapsTo (show antiFoot A p ∈ (M : Set P) from hpM)
    rcases Finset.mem_union.1 (show σ (antiFoot A p) ∈ T from hs) with he | he
    · have heM : σ (antiFoot A p) ∈ M := (Finset.mem_filter.1 he).1
      have heq := hσ.1.injOn hpM heM (hfix _ he).symm
      exact False.elim ((Finset.mem_filter.1 hin).2 (heq ▸ (Finset.mem_filter.1 he).2))
    · rwa [hQ, Finset.mem_singleton] at he
  rcases hcases with h1 | h2 | h3 | h4
  · exact (h1.2.1 hm.ready).elim
  · obtain ⟨C, hC, hCfix⟩ := h2.2.2
    have hheavy : C ∈ heaviestClasses T (fun K => (K ∩ extPts M).card) := by
      have hmC := hC.1
      simp only [pool2] at hmC
      split at hmC
      · exact Finset.mem_of_mem_filter C hmC
      · exact hmC
    exact ⟨p, q, hW, hQ, φ, τ', C, hτ', hheavy, hCfix, by rw [hτ _ hpM, hσq]⟩
  · exact (hnoAxis h3.1).elim
  · exact (hnoAxis h4.1).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
