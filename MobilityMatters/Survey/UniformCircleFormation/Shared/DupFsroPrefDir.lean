module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsroPrefOne

@[expose] public section

/-!
# Shared sorting lemmas of `AsyncCircleFinishSectors` and `AsyncCircleRelocationOrder`

The clockwise-order helpers and the order-preserving correspondence from a relocation
(Proposition 4.1.20, sorting argument), proved once here.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv, Prop. 4.1.20, PDF p. 30 | `dup_fsro_finish_corr` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `w` follows `z` clockwise before both `a` and `e`, then `z` and `w` compare the same way with
`e` in the clockwise order from `a`. -/
theorem dup_fsro_pref_dir {c a e w z : P} (hz : argAt c a ≠ argAt c z) (hza : cw c z w < cw c z a)
    (hze : cw c z w < cw c z e) :
    (cw c a z < cw c a e ↔ cw c a w < cw c a e) := by
  have hle := dup_fsro_pref_one hz hza
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    have h1 := (fr_cw_split c a z e).1 h.le
    have h2 := (fr_cw_split c a z w).1 hle
    linarith
  · intro h
    exact lt_of_le_of_lt hle h

/-- Two points of one main sector of `E` have the same external points above them, clockwise
from any anchor `a ∈ E`. -/
theorem dup_fsro_pref {c a : P} {E : Finset P} (ha : a ∈ E) {z w : P}
    (hz : argAt c a ≠ argAt c z) (hw : argAt c a ≠ argAt c w) (h : SameSector c E z w)
    {e : P} (he : e ∈ E) : (cw c a z < cw c a e ↔ cw c a w < cw c a e) := by
  rcases h with h | h
  · exact dup_fsro_pref_dir hz (h a ha) (h e he)
  · exact (dup_fsro_pref_dir hw (h a ha) (h e he)).symm

/-- Conversely, two points off the rays of `E` with the same external points above them
(clockwise from a fixed anchor) lie in the same main sector of `E`. -/
theorem dup_fsro_sector_of_pref {c a : P} {E : Finset P} {p q : P}
    (hp : ∀ e ∈ E, argAt c e ≠ argAt c p) (hq : ∀ e ∈ E, argAt c e ≠ argAt c q)
    (hiff : ∀ e ∈ E, (cw c a p < cw c a e ↔ cw c a q < cw c a e)) : SameSector c E p q := by
  rcases le_total (cw c a p) (cw c a q) with h | h
  · exact Or.inl (dup_fsro_sector_of_pref_dir hp h hiff)
  · exact Or.inr (dup_fsro_sector_of_pref_dir hq h fun e he => (hiff e he).symm)

/-- Clockwise order from an anchor is the order of the ranks. -/
theorem dup_fsro_rank_iff {A : Finset P} {c a x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    cw c a x < cw c a y ↔
      (A.filter fun z => cw c a z < cw c a x).card <
        (A.filter fun z => cw c a z < cw c a y).card := by
  refine ⟨dup_fsro_rank_lt hx, fun h => ?_⟩
  by_contra hn
  rw [not_lt] at hn
  rcases hn.lt_or_eq with hlt | hq
  · exact absurd h (not_lt.2 (dup_fsro_rank_lt hy hlt).le)
  · rw [hq] at h
    exact lt_irrefl _ h

/-- A relocation admits an order-preserving within-sector correspondence. -/
theorem dup_fsro_finish_corr {S F : Finset P} (hS : IsValid S) (hF : IsRelocation S F) :
    ∃ g, IsFinishCorr S g F := by
  obtain ⟨f, hf, rfl⟩ := hF
  obtain ⟨T, hTdef⟩ : ∃ T : Finset P, T = extPts S ∪ (intPts S).image f := ⟨_, rfl⟩
  have hSne : S.Nonempty := fr_valid_ne hS
  have hCS : ¬ IsCoRadial S := hS.2.1
  have hTon : ∀ t ∈ T, OnSEC S t := by
    rw [hTdef]
    exact fc_union_onSEC hf
  have hcT : center T = center S := by
    rw [hTdef]
    exact (fr_center_radius hSne Finset.subset_union_left (fc_union_onSEC hf)).1
  have hCT : ¬ IsCoRadial T := fc_noCoRad_onSEC hTon
  obtain ⟨a, ha⟩ := fr_ext_ne hSne
  have haS : a ∈ S := (fc_ext_mem ha).1
  have hET : ∀ e ∈ extPts S, e ∈ T := by
    intro e he
    rw [hTdef]
    exact Finset.mem_union_left _ he
  have haT : a ∈ T := hET a ha
  have hfE : ∀ x ∈ intPts S, f x ∉ extPts S := fun x hx => fr_sameSector_ne (hf.2 x hx).2
  have hdisj : Disjoint (extPts S) ((intPts S).image f) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
    exact hfE x hx hy
  have hdisjS : Disjoint (extPts S) (intPts S) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact (fc_int_mem hy').2 (fc_ext_mem hy).2
  have hSeq : S = extPts S ∪ intPts S := by
    ext y
    simp only [Finset.mem_union, extPts, intPts, Finset.mem_filter]
    tauto
  have hcard : T.card = S.card := by
    have h1 := Finset.card_union_of_disjoint hdisjS
    rw [← hSeq] at h1
    rw [hTdef, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf.1, h1]
  have surjS : ∀ x ∈ S, ∃ i < S.card, cwSeq S a i = x := fun x hx => dup_fsro_seq_surj hCS haS hx
  have surjT : ∀ x ∈ T, ∃ i < T.card, cwSeq T a i = x := fun x hx => dup_fsro_seq_surj hCT haT hx
  have hrS : ∀ i < S.card,
      (S.filter fun z => cw (center S) a z < cw (center S) a (cwSeq S a i)).card = i :=
    fun i hi => by convert fc_seq_rank hCS haS i hi
  have hrT : ∀ i < T.card,
      (T.filter fun z => cw (center S) a z < cw (center S) a (cwSeq T a i)).card = i := by
    intro i hi
    have h := fc_seq_rank hCT haT i hi
    rw [hcT] at h
    convert h
  have hPf : ∀ e ∈ extPts S, ∀ x ∈ intPts S,
      (cw (center S) a x < cw (center S) a e ↔ cw (center S) a (f x) < cw (center S) a e) :=
    fun e he x hx => dup_fsro_pref ha (fr_gen_int hS hx a ha)
      (fr_gen_circ (hf.2 x hx).1 (hfE x hx) a ha) (hf.2 x hx).2 he
  have hkey : ∀ e ∈ extPts S,
      (S.filter fun z => cw (center S) a z < cw (center S) a e).card =
        (T.filter fun z => cw (center S) a z < cw (center S) a e).card := by
    intro e he
    have himg : ((intPts S).image f).filter (fun z => cw (center S) a z < cw (center S) a e) =
        ((intPts S).filter fun z => cw (center S) a z < cw (center S) a e).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, (hPf e he x hx).2 hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hPf e he x hx).1 hxe⟩
    have h1 : (S.filter fun z => cw (center S) a z < cw (center S) a e).card =
        ((extPts S).filter fun z => cw (center S) a z < cw (center S) a e).card +
          ((intPts S).filter fun z => cw (center S) a z < cw (center S) a e).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjS),
        ← Finset.filter_union, ← hSeq]
    have h2 : (T.filter fun z => cw (center S) a z < cw (center S) a e).card =
        ((extPts S).filter fun z => cw (center S) a z < cw (center S) a e).card +
          ((intPts S).filter fun z => cw (center S) a z < cw (center S) a e).card := by
      rw [hTdef, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), himg,
        Finset.card_image_of_injOn (hf.1.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    rw [h1, h2]
  obtain ⟨g, hg⟩ : ∃ g : P → P, ∀ x, g x =
      cwSeq T a ((S.filter fun z => cw (center S) a z < cw (center S) a x).card) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : P → P, ∀ x, H x = if x ∈ extPts S then x else g x :=
    ⟨_, fun _ => rfl⟩
  have hHseq : ∀ i < S.card, H (cwSeq S a i) = cwSeq T a i := by
    intro i hi
    rw [hH]
    split_ifs with hx
    · obtain ⟨j, hj, hjx⟩ := surjT _ (hET _ hx)
      have h1 := hkey _ hx
      rw [hrS i hi, ← hjx, hrT j hj] at h1
      rw [← hjx, h1]
    · rw [hg, hrS i hi]
  have hHle : ∀ i ≤ S.card, H (cwSeq S a i) = cwSeq T a i := by
    intro i hi
    rcases hi.lt_or_eq with hlt | hq
    · exact hHseq i hlt
    · subst hq
      rw [fc_seq_card hCS haS, ← hcard, fc_seq_card hCT haT, hH]
      simp only [ha, ↓reduceIte]
  have hHinj : ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := surjS x hx
    obtain ⟨j, hj, rfl⟩ := surjS y hy
    rw [hHseq i hi, hHseq j hj] at hxy
    have h1 := hrT i (by rw [hcard]; exact hi)
    rw [hxy, hrT j (by rw [hcard]; exact hj)] at h1
    rw [h1]
  have hMain : IsOrderIso S T H ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x) := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := surjS x hx
      rw [hHseq i hi]
      exact fc_seq_mem haT i
    · intro x hx y hy hxy
      exact hHinj x hx y hy hxy
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := surjT t ht
      exact ⟨cwSeq S a j, fc_seq_mem haS j, hHseq j (by rw [← hcard]; exact hj)⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := surjS x hx
      rw [← fc_seq_succ, hHle (i + 1) hi, hHseq i hi, fc_seq_succ]
    · intro x hx
      have hxS : x ∈ S := (fc_int_mem hx).1
      have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
      have hgx := fr_gen_int hS hx
      obtain ⟨i, hi, rfl⟩ := surjS x hxS
      have hHx : H (cwSeq S a i) = g (cwSeq S a i) := by
        rw [hH]
        simp only [hxE, ↓reduceIte]
      have hy : g (cwSeq S a i) = cwSeq T a i := by rw [← hHx, hHseq i hi]
      have hyT : cwSeq T a i ∈ T := fc_seq_mem haT i
      have hyE : cwSeq T a i ∉ extPts S := by
        intro hyE
        have hyS : cwSeq T a i ∈ S := (fc_ext_mem hyE).1
        have h1 : H (cwSeq T a i) = H (cwSeq S a i) := by
          rw [hH, hHseq i hi]
          simp only [hyE, ↓reduceIte]
        have h2 := hHinj _ hyS _ (fc_seq_mem haS i) h1
        rw [h2] at hyE
        exact hxE hyE
      rw [hy]
      have hgy := fr_gen_circ (hTon _ hyT) hyE
      refine dup_fsro_sector_of_pref (a := a) hgx hgy ?_
      intro e he
      have heS := (fc_ext_mem he).1
      rw [dup_fsro_rank_iff (fc_seq_mem haS i) heS, dup_fsro_rank_iff hyT (hET e he), hrS i hi,
        hrT i (by rw [hcard]; exact hi), hkey e he]
  refine ⟨g, ?_⟩
  unfold IsFinishCorr
  rw [← hTdef]
  convert hMain using 3
  rw [hH]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
