module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTargetAlignment

@[expose] public section

/-!
# Locked many-robot link, Uni-aperiodic to Bi-aperiodic: the target is the principal relocation

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 68 (second paragraph of the proof),
with target case 3 (pp. 25–26) and Observation 4.1.2 (p. 22). Subtask of #1012. `A` is locked and
Uni-aperiodic, `M = manyLinkMiddle A`, `P = principalReloc M` is not a proper subset of an analogy
class of `S* = E(M) ∪ P`, and `S*` is Bi-aperiodic. Then `W(A)` and `P` are single points, the point of
`P` lies on the axis of `S*`, and the target of the single internal point of `M` is that point.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 68 | `many_link_tentative_uni_bi` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Relocating the single internal point `z` of a valid `S` (`intPts S = {z}`) by a relocation map `f` gives an order isomorphism from `S` to `T = extPts S ∪ {f z}`. The map `σ` sends `z` to `f z` and fixes every other point; it fixes `extPts S` pointwise, and `T` has the same cardinality as `S`. -/
private theorem singleton_relocation_order {S : Finset P} (hS : IsValid S)
    {z : P} (hI : intPts S = {z}) {f : P → P} (hf : IsRelocationMap S f) :
    let T := extPts S ∪ {f z}
    let σ := fun x => if x = z then f z else x
    IsOrderIso S T σ ∧ (∀ x ∈ extPts S, σ x = x) ∧ T.card = S.card := by
  classical
  dsimp only
  let E := extPts S
  let p := f z
  let T := E ∪ {p}
  let σ := fun x => if x = z then p else x
  change IsOrderIso S T σ ∧ (∀ x ∈ E, σ x = x) ∧ T.card = S.card
  have hzI : z ∈ intPts S := by rw [hI]; exact Finset.mem_singleton_self _
  have hzE : z ∉ E := fun h => (fc_int_mem hzI).2 (fc_ext_mem h).2
  have hpE : p ∉ E := fr_sameSector_ne (hf.2 z hzI).2
  have hS' : S = insert z E := by
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      by_cases he : OnSEC S x
      · exact Or.inr (Finset.mem_filter.2 ⟨hx, he⟩)
      · exact Or.inl (Finset.mem_singleton.1 (hI ▸ Finset.mem_filter.2 ⟨hx, he⟩))
    · rintro (rfl | he)
      · exact (fc_int_mem hzI).1
      · exact (fc_ext_mem he).1
  have hT' : T = insert p E := by ext x; simp [T]
  have hcard : T.card = S.card := by
    rw [hT', hS', Finset.card_insert_of_notMem hpE, Finset.card_insert_of_notMem hzE]
  have hpR : IsRelocation S ({p} : Finset P) := ⟨f, hf, by rw [hI, Finset.image_singleton]⟩
  have hTv : IsValid T := (std_relocation_valid hS hpR).1
  have hTon : ∀ x ∈ T, OnSEC S x := by
    simpa only [hI, Finset.image_singleton] using fc_union_onSEC hf
  have hc : center T = center S :=
    (ft_center_radius (ft_valid_nonempty hS) Finset.subset_union_left hTon).1
  have hE (x : P) (hx : x ∈ E) : dist x (center S) = radius S := (fc_ext_mem hx).2
  have hEne : E.Nonempty := by
    by_contra hempty
    have hcardS := hS.1
    rw [hS', Finset.not_nonempty_iff_eq_empty.1 hempty] at hcardS
    simp at hcardS
  -- Cut the clockwise order at the common start of the relocation sector.
  obtain ⟨a, ha⟩ := fr_start_exists (c := center S) hEne z
  have hap := (fr_start_sector hS hf hzI a).1 ha
  have hgap := fr_gap_spec hE ha.1 (fr_ext_two hS a ha.1)
  have hzg := (fr_isStart_iff hE ha.1 (fr_ext_two hS a ha.1) z).1 ha
  have hpg := (fr_isStart_iff hE ha.1 (fr_ext_two hS a ha.1) p).1 hap
  have hpos (x : P) (hx : argAt (center S) a ≠ argAt (center S) x) :
      0 < cw (center S) a x :=
    lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun he => hx (fc_cw_eq_zero he.symm))
  have hzpos := hpos z (fr_gen_int hS hzI a ha.1)
  have hppos := hpos p (fr_gen_circ (hf.2 z hzI).1 hpE a ha.1)
  have hbefore (x : P) (hx : x ∈ E) :
      (cw (center S) a x < cw (center S) a p ↔ x = a) ∧
      (cw (center S) a x < cw (center S) a z ↔ x = a) := by
    by_cases hxa : x = a
    · subst x
      simp [fc_cw_self, hzpos, hppos]
    · have hgx := hgap.2.2.2 x (Finset.mem_erase.2 ⟨hxa, hx⟩)
      simp [hxa, not_lt_of_ge (hpg.le.trans hgx), not_lt_of_ge (hzg.le.trans hgx)]
  have hfix (x : P) (hx : x ∈ E) : σ x = x := by
    have hne : x ≠ z := fun he => hzE (he ▸ hx)
    simp [σ, hne]
  have hsz : σ z = p := by simp [σ]
  have haS : a ∈ S := (fc_ext_mem ha.1).1
  have haT : a ∈ T := Finset.mem_union_left _ ha.1
  refine ⟨mlg_iso_congr (acc_iso hS.2.1 hTv.2.1 hcard haS haT) ?_, hfix, hcard⟩
  intro x hx
  apply acc_seq_rank_eq (X := T) hTv.2.1 haT
  · rw [hS', Finset.mem_insert] at hx
    rcases hx with rfl | he
    · rw [hsz, hT']; exact Finset.mem_insert_self _ _
    · rw [hfix x he]; exact Finset.mem_union_left _ he
  rw [hc, hT', congrArg (Finset.filter fun y => cw (center S) a y < cw (center S) a x) hS']
  rw [hS', Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · rw [hsz, Finset.filter_insert, Finset.filter_insert, ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _)]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    exact and_congr_right fun hy => ((hbefore y hy).1).trans ((hbefore y hy).2).symm
  · rw [hfix x hx, Finset.filter_insert, Finset.filter_insert]
    by_cases he : x = a
    · subst x
      rw [fc_cw_self, ite_eq_right (not_lt_of_ge hppos.le), ite_eq_right (not_lt_of_ge hzpos.le)]
    · have hgx := hgap.2.2.2 x (Finset.mem_erase.2 ⟨he, hx⟩)
      rw [ite_eq_left (hpg.trans_le hgx), ite_eq_left (hzg.trans_le hgx),
        Finset.card_insert_of_notMem (fun hy => hpE (Finset.mem_filter.1 hy).1),
        Finset.card_insert_of_notMem (fun hy => hzE (Finset.mem_filter.1 hy).1)]

/-- If `T` is valid, all its points lie on its smallest enclosing circle, and `T` is Bi-aperiodic, then a point `p ∈ T` whose analogy class in `T` is the singleton `{p}` lies on some axis of `T`: the axis reflection fixes the class of `p`, hence fixes `p`. -/
private theorem singleton_class_on_axis {T : Finset P} (hT : IsValid T)
    (hsec : ∀ x ∈ T, OnSEC T x) (hBi : IsBiAperiodic T) {p : P} (hp : p ∈ T)
    (hcl : analogyClass T p = {p}) : OnSomeAxis T p := by
  obtain ⟨v, hv, hclass⟩ := lcl_bi_axis hT hsec hBi
  have href : reflect (center T) v p = p := by
    have hm : reflect (center T) v p ∈ ({p, reflect (center T) v p} : Finset P) := by simp
    rwa [← hclass p hp, hcl, Finset.mem_singleton] at hm
  have h0 := congrArg (fun x : P => x.ofLp 0) href
  have h1 := congrArg (fun x : P => x.ofLp 1) href
  refine ⟨v, hv, ?_⟩
  simp only [reflect, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [OnLine, cross, PiLp.sub_apply]
  linear_combination (v.ofLp 1 * h0 - v.ofLp 0 * h1) / 2

/-- Lemma 5.3.12 (Uni-aperiodic to Bi-aperiodic, locked many-robot link). Assume the chain link hypotheses and the radial and relocation facts, `A` locked and Uni-aperiodic (`alphaMin A ≠ betaMin A`), the principal relocation `P` of the middle `M` not a proper subset of an analogy class of `S* = E(M) ∪ P`, and `S*` Bi-aperiodic. Then the image of the internal points of `M` under `target M` equals `P`: the target of the single internal point is the point of `P`. -/
theorem many_link_tentative_uni_bi {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hnp : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C)
    (hU : alphaMin A ≠ betaMin A) (hBi : IsBiAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))) :
    (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) = principalReloc (manyLinkMiddle A) := by
  classical
  let M := manyLinkMiddle A
  let T := extPts M ∪ principalReloc M
  change (intPts M).image (target M) = principalReloc M
  have hUni : IsUniAperiodic A := ⟨locked_sec_aperiodic h.2.1 h.2.2.1 hl, hU⟩
  obtain ⟨w, hw, hwclass⟩ := hm.movable.1
  have hW : stdWalker A = {w} := hwclass.trans (uni_aperiodic_class h.2.1 hUni hw)
  let z := antiFoot A w
  have hI : intPts M = {z} := by rw [hm.internal, hW, Finset.image_singleton]
  obtain ⟨f, hf, hR⟩ := hp.1
  let p := f z
  have hP : principalReloc M = {p} := by rw [hR, hI, Finset.image_singleton]
  have hpT : p ∈ T := Finset.mem_union_right _ (hP.symm ▸ Finset.mem_singleton_self p)
  have hclass : analogyClass T p = {p} := by
    have hmem : p ∈ analogyClass T p := Finset.mem_filter.2 ⟨hpT, rfl⟩
    have hsub : ({p} : Finset P) ⊆ analogyClass T p := Finset.singleton_subset_iff.2 hmem
    apply (hsub.antisymm ?_).symm
    by_contra hnot
    apply hnp
    exact ⟨analogyClass T p, ⟨p, hpT, rfl⟩, hP.symm ▸ ssubset_of_subset_not_subset hsub hnot⟩
  obtain ⟨hTv, hTsec⟩ := std_relocation_valid hm.valid hp.1
  have hpAxis := singleton_class_on_axis hTv hTsec hBi hpT hclass
  have hAxis : HasAxis T := by
    obtain ⟨v, hv, -⟩ := hpAxis
    exact ⟨v, hv⟩
  have hOcc : ∃ x ∈ T, OnSomeAxis T x := ⟨p, hpT, hpAxis⟩
  have hTon : ∀ x ∈ T, OnSEC M x := by
    intro x hx
    apply fc_union_onSEC hf x
    rwa [← hR]
  have hcr := ft_center_radius (ft_valid_nonempty hm.valid) Finset.subset_union_left hTon
  have hprime : primeSet M = T := ite_eq_left hm.ready
  let σ := fun x => if x = z then p else x
  obtain ⟨hσ, hσE, hcard⟩ := singleton_relocation_order hm.valid hI hf
  have hσ : IsOrderIso M T σ := by simpa only [T, hP] using hσ
  have hcard : T.card = M.card := by simpa only [T, hP] using hcard
  obtain ⟨τ, σT, φ, τ', -, -, hτ', -, hCase⟩ := lct_axis_exists_target hTv hTsec hAxis
  have hprimeT := acc_primeSet (ft_radius_pos hTv) hTsec
  rw [hprimeT] at hτ' hCase
  have hfix : ∀ x ∈ T, OnSomeAxis T x → τ' x = x := by
    rcases hCase with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, hfix⟩ | ⟨-, hn, -⟩
    · exact absurd hAxis hn
    · exact absurd hAxis hn
    · exact hfix
    · exact absurd hOcc hn
  have hMap : IsTargetMap M (fun x => τ' (σ x)) := by
    refine ⟨σ, φ, τ', ?_⟩
    dsimp only
    rw [hprime, ← hcr.1, ← hcr.2, ← hcard]
    exact ⟨hσ, hσE, hτ', fun _ _ => rfl, Or.inr (Or.inr (Or.inl ⟨hAxis, hOcc, hfix⟩))⟩
  have hzI : z ∈ intPts M := by rw [hI]; exact Finset.mem_singleton_self _
  have htz := target_eq_of_isTargetMap_axis hm.valid (hprime.symm ▸ hAxis) hMap z
    (fc_int_mem hzI).1
  have hz : target M z = p := by simpa [σ, hfix p hpT hpAxis] using htz
  rw [hI, Finset.image_singleton, hz, hP]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
