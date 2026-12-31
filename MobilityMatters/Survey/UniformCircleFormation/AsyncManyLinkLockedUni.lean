module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupBuWalkerUnlocks
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentAsym
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMlbwSeqNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMlbwOtherNeighbour

@[expose] public section

/-!
# Lemma 5.3.12, Uni-aperiodic locked case

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 69–70 (second case of the
locked part), with Observations 4.1.2 and 4.1.10 and Propositions 4.1.17, 4.1.18 and 4.1.21.
Subtask of #985. Here `M = manyLinkMiddle A`, `P = principalReloc M`, the tentative finish set of
`M` is `P` (`hR`) and `B = E(M) ∪ finishSet M` (`hB`), both supplied by #985.

Classes are single points; the walker is `{q}`, consecutive to a non-movable `{p}`; `r` is the
other neighbour of `p` and `p'` the other neighbour of `q`. A proper-subset `P`, a change from
Uni- to Bi-aperiodic, or `B` not Uni-aperiodic each lowers the class count, contradicting `hc`. By
Observation 4.1.10 (`sec_singleton_nonmovable_iff`) a single point is non-movable iff its two
adjacent gaps sum to more than `π`, so only `{p}`, `{p'}` and `{r}` can be non-movable in
`E(M) ∪ P`. If `E(M) ∪ P` is not locked, or `P` is not unlocking in it, `B = E(M) ∪ P` and the
claim follows. Otherwise the finish set is the antipode `r'` of `r` (`UniFinishPt`; its uniqueness
is part of this proof), the neighbours of `r'` in `B` are `p` and `p'` (Proposition 4.1.21), and,
`r` and `r'` being antipodal, only `{r}` can be non-movable in `B`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 pp. 69–70 | `many_link_locked_uni` | PROVED |
| finish-set guard (#984 deviation of `finishSet`), Uni-aperiodic locked case | `mllu_override` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `S` is not co-radial, the clockwise enumeration `cwSeq S x i` starting from `x ∈ S` does not return to `x` for a positive index `i` strictly below `S.card`; i.e. the first `S.card` iterates are distinct. -/
private theorem lu_seq_ne {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i : ℕ} (hi : 0 < i) (hcard : i < S.card) : cwSeq S x i ≠ x :=
  dupmlbw_seq_ne hC hx hi hcard

/-- The point preceding `x` in the clockwise enumeration, `cwSeq S x (S.card - 1)`, has `x` as its clockwise successor: one more `cwNext S` step completes the cycle back to `x`, for `x ∈ S` in a non-co-radial `S`. -/
private theorem lu_prev_spec {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwNext S (cwSeq S x (S.card - 1)) = x := ucf_lc_prev hC hx

/-- In a non-co-radial `S`, `cwNext S` is injective on `S`: if `x, y ∈ S` have the same clockwise successor, then `x = y`. -/
private theorem lu_next_inj {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (he : cwNext S x = cwNext S y) : x = y :=
  dupmlbw_next_inj hC hx hy he

/-- `Consecutive S x y` is symmetric: consecutiveness in the clockwise cycle does not depend on the order in which the two points are named. -/
private theorem lu_consecutive_symm {S : Finset P} {x y : P} (h : Consecutive S x y) :
    Consecutive S y x := ⟨h.1.symm, h.2.symm⟩

/-- In a valid `S`, a point `p` consecutive to `q` has a second neighbour `r ∈ S`, distinct from `q` and not consecutive to `q`, which is the unique neighbour of `p` other than `q`: any `z ∈ S` consecutive to `p` with `z ≠ q` equals `r`. -/
private theorem lu_other_neighbour {S : Finset P} (hS : IsValid S) {q p : P}
    (hq : q ∈ S) (hp : p ∈ S) (hqp : Consecutive S q p) :
    ∃ r ∈ S, Consecutive S p r ∧ r ≠ q ∧ ¬ Consecutive S q r ∧
      ∀ z ∈ S, Consecutive S p z → z ≠ q → z = r :=
  dupmlbw_other_neighbour hS hq hp hqp


/-- If `numClasses S = S.card`, then `mu S` is injective on `S`, so every analogy class is a singleton: for `x ∈ S`, `analogyClass S x = {x}`. -/
private theorem lu_singleton_class_of_card {S : Finset P} (hcard : numClasses S = S.card)
    {x : P} (hx : x ∈ S) : analogyClass S x = {x} := by
  have hi := Finset.card_image_iff.1 (show (S.image (mu S)).card = S.card from hcard)
  ext y
  simp only [analogyClass, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => hi h.1 hx h.2, fun h => h.symm ▸ ⟨hx, rfl⟩⟩

/-- If every analogy class of `S` is a singleton, then there are as many classes as points: `numClasses S = S.card`. This is the converse of `lu_singleton_class_of_card`. -/
private theorem lu_card_of_singletons {S : Finset P}
    (hcl : ∀ x ∈ S, analogyClass S x = {x}) : numClasses S = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hm : x ∈ analogyClass S y := Finset.mem_filter.2 ⟨hx, he⟩
  simpa only [hcl _ hy, Finset.mem_singleton] using hm

/-- An order isomorphism `f` from `S` onto `T` is a bijection between the two finsets, so `T.card = S.card`. -/
private theorem lu_card_iso {S T : Finset P} {f : P → P} (hf : IsOrderIso S T f) :
    T.card = S.card := by
  have hi : S.image f = T := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hf.1.mapsTo hx
    · intro hy
      obtain ⟨x, hx, he⟩ := hf.1.surjOn hy
      exact Finset.mem_image.2 ⟨x, hx, he⟩
  rw [← hi, Finset.card_image_of_injOn hf.1.injOn]

/-- When every analogy class of `S` is a singleton, counting non-movable classes and counting non-movable singletons agree: the number of analogy classes `C` of `S` with `¬ IsMovable S C` equals the number of `x ∈ S` with `¬ IsMovable S {x}`. -/
private theorem lu_count {S : Finset P} (hcl : ∀ x ∈ S, analogyClass S x = {x}) :
    ((S.image (analogyClass S)).filter fun C => ¬ IsMovable S C).card =
      (S.filter fun x => ¬ IsMovable S {x}).card := by
  have he : (S.image (analogyClass S)).filter (fun C => ¬ IsMovable S C) =
      (S.filter fun x => ¬ IsMovable S {x}).image (fun x => ({x} : Finset P)) := by
    ext C
    constructor
    · intro hC
      obtain ⟨hc, hn⟩ := Finset.mem_filter.1 hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      rw [hcl x hx] at hn ⊢
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hn⟩)
    · intro hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hx, hcl x hx⟩, hn⟩
  rw [he, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Thin application of `dupbu_walker_unlocks` (cleanup #6611). -/
private theorem lu_walker_unlocks {A : Finset P} (hv : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hl : IsLocked A) (hn : 5 < A.card)
    (hw : (stdWalker A).Nonempty) : IsUnlocking A (stdWalker A) :=
  dupbu_walker_unlocks hv hsec hl hn hw

/-- Non-movability of a singleton is preserved when `S` is transported to `T` by an order isomorphism `f` fixing every point of `S` except possibly `q`. For `x ∈ S` with `x ≠ q` and `¬ Consecutive S q x`, assuming both `S` and `T` are valid with all points on their `SEC`, have the same centre, and `{x}` is an analogy class in both, `¬ IsMovable T {x}` holds iff `¬ IsMovable S {x}` holds. -/
private theorem lu_gap_movable {S T : Finset P} {f : P → P} {q x : P}
    (hS : IsValid S) (hT : IsValid T) (hs : ∀ y ∈ S, OnSEC S y) (ht : ∀ y ∈ T, OnSEC T y)
    (hc : center T = center S) (hf : IsOrderIso S T f)
    (hfix : ∀ y ∈ S, y ≠ q → f y = y)
    (hx : x ∈ S) (hxq : x ≠ q) (hn : ¬ Consecutive S q x)
    (hcl : analogyClass S x = {x}) (hcl' : analogyClass T x = {x}) :
    ¬ IsMovable T {x} ↔ ¬ IsMovable S {x} := by
  let p := cwSeq S x (S.card - 1)
  have hp : p ∈ S := fc_seq_mem hx _
  have hpx : cwNext S p = x := lu_prev_spec hS.2.1 hx
  have hpq : p ≠ q := by
    intro he
    exact hn ⟨hxq.symm, Or.inl (he ▸ hpx)⟩
  have hnext : cwNext S x ≠ q := fun he => hn ⟨hxq.symm, Or.inr he⟩
  have hpT : p ∈ T := hfix p hp hpq ▸ hf.1.mapsTo hp
  have hxT : x ∈ T := hfix x hx hxq ▸ hf.1.mapsTo hx
  have hpr := hf.2 p hp
  rw [hpx, hfix x hx hxq, hfix p hp hpq] at hpr
  have hne := hf.2 x hx
  rw [hfix _ (fc_next_mem hx) hnext, hfix x hx hxq] at hne
  rw [sec_singleton_nonmovable_iff hT ht hpT hxT hpr.symm hcl',
    sec_singleton_nonmovable_iff hS hs hp hx hpx hcl, hc, ← hne]

/-- Thin application of `dupbu_consecutive_map` (cleanup #6611). -/
private theorem lu_consecutive_map {S T : Finset P} {f : P → P}
    (hf : IsOrderIso S T f) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive T (f x) (f y) ↔ Consecutive S x y :=
  dupbu_consecutive_map hf hx hy

private theorem lu_cw_lt {c a x y z : P} :
    cw c x y < cw c x z ↔
      (¬ cw c a y < cw c a x ∧ ¬ cw c a z < cw c a x ∧ cw c a y < cw c a z) ∨
      (cw c a y < cw c a x ∧ cw c a z < cw c a x ∧ cw c a y < cw c a z) ∨
      (¬ cw c a y < cw c a x ∧ cw c a z < cw c a x) := by
  have hy := fc_cw_mem c a y
  have hz := fc_cw_mem c a z
  have hx := fc_cw_mem c a x
  rw [fc_cw_trans c a x y, fc_cw_trans c a x z]
  rcases lt_or_ge (cw c a y) (cw c a x) with hyx | hyx <;>
    rcases lt_or_ge (cw c a z) (cw c a x) with hzx | hzx
  · rw [fc_tm_neg (by linarith [hy.1, hx.2]) (sub_neg.2 hyx),
      fc_tm_neg (by linarith [hz.1, hx.2]) (sub_neg.2 hzx)]
    simp [hyx, hzx]
  · rw [fc_tm_neg (by linarith [hy.1, hx.2]) (sub_neg.2 hyx),
      fc_tm_nonneg (sub_nonneg.2 hzx) (by linarith [hz.2, hx.1])]
    simp [hyx, hzx.not_gt]
    linarith [hy.1, hz.2]
  · rw [fc_tm_nonneg (sub_nonneg.2 hyx) (by linarith [hy.2, hx.1]),
      fc_tm_neg (by linarith [hz.1, hx.2]) (sub_neg.2 hzx)]
    simp [hyx.not_gt, hzx]
    linarith [hy.2, hz.1]
  · rw [fc_tm_nonneg (sub_nonneg.2 hyx) (by linarith [hy.2, hx.1]),
      fc_tm_nonneg (sub_nonneg.2 hzx) (by linarith [hz.2, hx.1])]
    simp [hyx.not_gt, hzx.not_gt]

/-- Replacing one point within the same open sector preserves clockwise order. -/
private theorem lu_replacement_order {S T E : Finset P} {q w : P}
    (hS : S = insert q E) (hT : T = insert w E) (hq : q ∉ E) (hw : w ∉ E)
    (hc : center T = center S) (hC : ¬ IsCoRadial T) (hsec : SameSector (center S) E q w) :
    IsOrderIso S T (fun x => if x = q then w else x) := by
  let f : P → P := fun x => if x = q then w else x
  have hfix (x : P) (hx : x ∈ E) : f x = x :=
    ite_eq_right (fun he : x = q => hq (he ▸ hx))
  have hmaps : Set.MapsTo f (S : Set P) (T : Set P) := by
    intro x hx
    change x ∈ S at hx
    change f x ∈ T
    rw [hS, Finset.mem_insert] at hx
    rw [hT]
    rcases hx with he | hx
    · subst x
      simp [f]
    · rw [hfix x hx]
      exact Finset.mem_insert_of_mem hx
  have hbij : Set.BijOn f (S : Set P) (T : Set P) := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro x hx y hy he
      change x ∈ S at hx
      change y ∈ S at hy
      rw [hS, Finset.mem_insert] at hx hy
      rcases hx with h | hx <;> rcases hy with k | hy
      · exact h.trans k.symm
      · subst x
        rw [hfix y hy] at he
        have hwy : w = y := by simpa [f] using he
        exact (hw (hwy.symm ▸ hy)).elim
      · subst y
        rw [hfix x hx] at he
        have hxw : x = w := by simpa [f] using he
        exact (hw (hxw ▸ hx)).elim
      · rwa [hfix x hx, hfix y hy] at he
    · intro y hy
      change y ∈ T at hy
      rw [hT, Finset.mem_insert] at hy
      rcases hy with he | hy
      · subst y
        exact ⟨q, by change q ∈ S; simp [hS], by simp [f]⟩
      · exact ⟨y, by change y ∈ S; exact hS ▸ Finset.mem_insert_of_mem hy, hfix y hy⟩
  have hanchored : ∃ a : P, ∀ x ∈ E,
      cw (center S) a q < cw (center S) a x ∧ cw (center S) a w < cw (center S) a x := by
    rcases hsec with h | h
    · refine ⟨q, fun x hx => ⟨?_, h x hx⟩⟩
      rw [fc_cw_self]
      exact lt_of_le_of_lt (fc_cw_mem _ _ _).1 (h x hx)
    · refine ⟨w, fun x hx => ⟨h x hx, ?_⟩⟩
      rw [fc_cw_self]
      exact lt_of_le_of_lt (fc_cw_mem _ _ _).1 (h x hx)
  obtain ⟨a, ha⟩ := hanchored
  have hlt (x y : P) (hx : x ∈ S) (hy : y ∈ S) :
      cw (center S) a (f x) < cw (center S) a (f y) ↔ cw (center S) a x < cw (center S) a y := by
    rw [hS, Finset.mem_insert] at hx hy
    rcases hx with h | hx <;> rcases hy with k | hy
    · simp only [h, k, lt_self_iff_false]
    · rw [h, hfix y hy]
      simp only [f, ite_eq_left rfl, (ha y hy).1, (ha y hy).2]
    · rw [k, hfix x hx]
      simp only [f, ite_eq_left rfl, (ha x hx).1.not_gt, (ha x hx).2.not_gt]
    · rw [hfix x hx, hfix y hy]
  have horder (x y z : P) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
      cw (center T) (f x) (f y) < cw (center T) (f x) (f z) ↔
      cw (center S) x y < cw (center S) x z := by
    rw [hc, lu_cw_lt (a := a) (x := f x) (y := f y) (z := f z),
      lu_cw_lt (a := a) (x := x) (y := y) (z := z)]
    simp only [hlt y x hy hx, hlt z x hz hx, hlt y z hy hz]
  refine ⟨hbij, fun x hx => ?_⟩
  by_cases he : (S.erase x).Nonempty
  · have hn := (fc_next_spec he).1
    symm
    refine fc_next_eq hC (Finset.mem_erase.2 ⟨?_, hmaps (Finset.mem_of_mem_erase hn)⟩) ?_
    · exact fun h => Finset.ne_of_mem_erase hn (hbij.injOn (Finset.mem_of_mem_erase hn) hx h)
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := hbij.surjOn (Finset.mem_of_mem_erase hz)
      have hyx : y ≠ x := fun he => Finset.ne_of_mem_erase hz (congrArg f he)
      apply le_of_not_gt
      intro h
      have h' := (horder x y (cwNext S x) hx hy (Finset.mem_of_mem_erase hn)).1 h
      exact not_lt_of_ge ((fc_next_spec he).2 y (Finset.mem_erase.2 ⟨hyx, hy⟩)) h'
  · rw [fc_next_self he, fc_next_self]
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn (Finset.mem_of_mem_erase hz)
    exact he ⟨y, Finset.mem_erase.2 ⟨fun he => Finset.ne_of_mem_erase hz (congrArg f he), hy⟩⟩

private theorem lu_aperiodic_of_nonmovable {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hl : IsLocked S) {x : P} (hx : x ∈ S)
    (hnm : ¬ IsMovable S (analogyClass S x)) : IsAperiodic S := by
  change period S = S.card
  by_contra hne
  exact hnm (lcl_periodic_movable hS hsec (lt_of_le_of_ne Finset.card_image_le hne) hl.1 hx)

private theorem lu_movable_of_sed {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S)
    (hcl : analogyClass S x = {x}) (hd : IsSED (S.erase x) (center S) (radius S)) :
    IsMovable S {x} := by
  have hn := hS.1
  have he : (S.erase x).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega)
  refine ⟨⟨x, hx, hcl.symm⟩, ?_, ?_⟩
  · intro heq
    rw [← heq, Finset.card_singleton] at hn
    omega
  · simpa only [Finset.sdiff_singleton_eq_erase] using isSED_unique (isSED_center he) hd

private theorem lu_antipodal_sed {S C : Finset P} (hs : ∀ x ∈ C, OnSEC S x) {r l : P}
    (hr : r ∈ C) (hl : l ∈ C) (ha : l = antipode S r) : IsSED C (center S) (radius S) := by
  have hrl : r - l = (2 : ℝ) • (r - center S) := by rw [ha, antipode]; module
  have hd : dist r l = 2 * radius S := by
    rw [dist_eq_norm, hrl, norm_smul, ← dist_eq_norm, hs r hr, Real.norm_of_nonneg (by norm_num)]
  refine ⟨fun x hx => (hs x hx).le, fun c rad hc => ?_⟩
  have h := dist_triangle_right r l c
  rw [hd] at h
  linarith [hc r hr, hc l hl]

private theorem lu_finish_unique {M T : Finset P} {w : P}
    (hT : IsValid T) (hs : ∀ x ∈ T, OnSEC T x) (hU : IsUniAperiodic T)
    (hw : w ∈ T) (hu : IsUnlocking T {w}) :
    ∃ r ∈ T, r ≠ w ∧ ¬ Consecutive T w r ∧ UniFinishPt M T {w} (antipode M r) ∧
      ∀ l, UniFinishPt M T {w} l → l = antipode M r := by
  obtain ⟨v, hv, p, hp, hwp, hpn⟩ := hu.2.2
  rw [Finset.mem_singleton.1 hv] at hwp
  obtain ⟨r, hr, hpr, hrw, hn, hother⟩ := lu_other_neighbour hT hw hp hwp
  refine ⟨r, hr, hrw, hn, ⟨w, by simp, p, hp, r, hr, hwp, hpn, hpr, hrw, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨v', hv', p', hp', r', hr', hwp', hpn', hpr', hrw', he⟩ := hl
  rw [Finset.mem_singleton.1 hv'] at hwp' hrw'
  have hpp : p' = p := by
    by_contra hne
    have hcl := uni_aperiodic_class hT hU hp
    have hcl' := uni_aperiodic_class hT hU hp'
    rw [hcl] at hpn
    rw [hcl'] at hpn'
    have hcon := lcl_nonmovable_singletons_consecutive hT hs hp hp' hcl hcl' hpn hpn' (Ne.symm hne)
    have heq := hother p' hp' hcon hwp'.1.symm
    exact hn (heq ▸ hwp')
  rw [hpp] at hpr'
  rw [he, hother r' hr' hpr' hrw']

private theorem lu_finishes {M : Finset P} {w : P} (hR : tentativeFinish M = {w})
    (hI : (intPts M).card = 1)
    (hG : IsLocked (extPts M ∪ {w}) ∧ IsUnlocking (extPts M ∪ {w}) {w} → FinishOverride M {w}) :
    let T := extPts M ∪ {w}
    (¬ (IsLocked T ∧ IsUnlocking T {w}) ∧ finishSet M = {w}) ∨
      (¬ IsUniAperiodic T ∧ finishSet M = {w}) ∨
      (IsLocked T ∧ IsUnlocking T {w} ∧ IsUniAperiodic T) := by
  dsimp only
  let T : Finset P := extPts M ∪ {w}
  by_cases hlock : IsLocked T ∧ IsUnlocking T {w}
  · by_cases hU : IsUniAperiodic T
    · exact Or.inr (Or.inr ⟨hlock.1, hlock.2, hU⟩)
    · -- A relocation of a singleton has one point, so the two-point guard fails.
      have hno : ¬ (∃! R', IsRelocation M R' ∧ R'.card = 2 ∧
          (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal M x y) ∧ IsAnalogyClass (extPts M ∪ R') R') := by
        intro hex
        obtain ⟨R', ⟨f, hf, rfl⟩, hc, -⟩ := hex.exists
        rw [Finset.card_image_of_injOn hf.1, hI] at hc
        omega
      right
      left
      exact ⟨hU, by
        have hlock' : IsLocked T ∧ IsUnlocking T {w} ∧ FinishOverride M {w} :=
          ⟨hlock.1, hlock.2, hG hlock⟩
        dsimp only [T] at hlock' hU
        simp only [finishSet, hR, ite_eq_left hlock', ite_eq_right hU, dite_eq_right hno]⟩
  · exact Or.inl ⟨hlock, by
      have hlock' : ¬ (IsLocked T ∧ IsUnlocking T {w} ∧ FinishOverride M {w}) :=
        fun h => hlock ⟨h.1, h.2.1⟩
      dsimp only [T] at hlock'
      simp only [finishSet, hR, ite_eq_right hlock']⟩

private theorem lu_aperiodic_of_card {S : Finset P} (hc : numClasses S = S.card) :
    IsAperiodic S := by
  change (S.image (alphaSeq S)).card = S.card
  have he : (S.image (alphaSeq S)).image (fun a : List ℝ => min a a.reverse) =
      S.image (mu S) := by rw [Finset.image_image]; rfl
  apply le_antisymm Finset.card_image_le
  rw [← hc, numClasses, ← he]
  exact Finset.card_image_le

/-- After replacing the walker in its sector, a non-movable point other than its two
neighbours must already have been non-movable. -/
private theorem lu_tentative_candidates {A T : Finset P} {f : P → P} {q p p' r : P}
    (hA : IsValid A) (hT : IsValid T) (hsecA : ∀ x ∈ A, OnSEC A x)
    (hsecT : ∀ x ∈ T, OnSEC T x) (hc : center T = center A) (hf : IsOrderIso A T f)
    (hfix : ∀ x ∈ A, x ≠ q → f x = x)
    (hclA : ∀ x ∈ A, analogyClass A x = {x}) (hclT : ∀ x ∈ T, analogyClass T x = {x})
    (hp : p ∈ A) (hpn : ¬ IsMovable A {p})
    (hotherQ : ∀ x ∈ A, Consecutive A q x → x ≠ p → x = p')
    (hotherP : ∀ x ∈ A, Consecutive A p x → x ≠ q → x = r)
    {x : P} (hx : x ∈ A) (hxq : x ≠ q) (hn : ¬ IsMovable T {x}) :
    x = p ∨ x = p' ∨ (x = r ∧ ¬ IsMovable A {x}) := by
  by_cases hxp : x = p
  · exact Or.inl hxp
  by_cases hq : Consecutive A q x
  · exact Or.inr (Or.inl (hotherQ x hx hq hxp))
  have hxT : x ∈ T := hfix x hx hxq ▸ hf.1.mapsTo hx
  have hnA := (lu_gap_movable hA hT hsecA hsecT hc hf hfix hx hxq hq
    (hclA x hx) (hclT x hxT)).1 hn
  have hpx := lcl_nonmovable_singletons_consecutive hA hsecA hp hx
    (hclA p hp) (hclA x hx) hpn hnA (Ne.symm hxp)
  exact Or.inr (Or.inr ⟨hotherP x hx hpx hxq, hnA⟩)

private theorem lu_no_axis {S : Finset P} (hS : IsValid S)
    (hmin : alphaMin S ≠ betaMin S) : ¬ HasAxis S := by
  rintro ⟨v, hv, himage⟩
  have hvv : dot v v ≠ 0 := by rw [← mlg_norm_sq]; positivity
  let F := mlgFrame (center S) (mlgRef v v) (mlgRef_orth hvv rfl)
  have hF : S.image F.toLocal = S := by
    convert himage using 1
    exact Finset.image_congr fun x _ => mlgRef_reflect hvv x
  have hd : ¬ 0 < F.R.det := mlgRef_det hvv rfl
  apply hmin
  simpa only [hF, ite_eq_right hd] using fc_alphaMin F (ft_valid_nonempty hS) hS.2.1

private theorem lu_not_bi_of_singletons {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hcl : ∀ x ∈ S, analogyClass S x = {x}) :
    ¬ IsBiAperiodic S := by
  intro hbi
  obtain ⟨v, hv, hcls⟩ := lcl_bi_axis hS hsec hbi
  apply hS.2.2.1
  refine ⟨v, hv.1, fun x hx => ?_⟩
  have hm : reflect (center S) v x ∈ analogyClass S x := by rw [hcls x hx]; simp
  have he : reflect (center S) v x = x := by rwa [hcl x hx, Finset.mem_singleton] at hm
  have hcoord (i : Fin 2) := congrArg (fun x : P => x.ofLp i) he
  simp only [reflect, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  simp only [cross, PiLp.sub_apply]
  have hzero : v.ofLp 0 * (x.ofLp 1 - (center S).ofLp 1) -
      v.ofLp 1 * (x.ofLp 0 - (center S).ofLp 0) = 0 := by
    linear_combination (v.ofLp 1 / 2) * hcoord 0 - (v.ofLp 0 / 2) * hcoord 1
  exact hzero.le

/-- The guard of the amended finish set (`FinishOverride`, #984 deviation) holds in the
Uni-aperiodic locked case whenever `E(M) ∪ P` is locked and `P` unlocking (coordinator stub,
24 Nov 2026). -/
theorem mllu_override {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (huni : alphaMin A ≠ betaMin A) :
    IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A)) →
    FinishOverride (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)) := by
  intro _
  let M := manyLinkMiddle A
  let R := principalReloc M
  let T := extPts M ∪ R
  change FinishOverride M R
  by_contra hG
  have htarget : R = (intPts M).image (target M) := by
    by_contra hne
    exact hG (Or.inr (Or.inl hne))
  have hguard : ¬ (IsLocked T ∧ IsUnlocking T R ∧ FinishOverride M R) :=
    fun hg' => hG hg'.2.2
  have hBT : B = T := by
    rw [hB]
    change extPts M ∪ finishSet M = extPts M ∪ R
    have hRM : tentativeFinish M = R := hR
    have hguard' : ¬ (IsLocked (extPts M ∪ tentativeFinish M) ∧
        IsUnlocking (extPts M ∪ tentativeFinish M) (tentativeFinish M) ∧
        FinishOverride M (tentativeFinish M)) := by
      rw [hRM]
      exact hguard
    unfold finishSet
    dsimp only
    rw [ite_eq_right hguard', hRM]
  have hA := h.2.1
  have hsec := h.2.2.1
  have hUa : IsUniAperiodic A := ⟨locked_sec_aperiodic hA hsec hl, huni⟩
  have hclA (x : P) (hx : x ∈ A) := uni_aperiodic_class hA hUa hx
  have hcB : numClasses B = B.card :=
    hc.trans ((lu_card_of_singletons hclA).trans (lu_card_iso hg.order).symm)
  have hclT (x : P) (hx : x ∈ T) : analogyClass T x = {x} := by
    rw [← hBT] at hx ⊢
    exact lu_singleton_class_of_card hcB hx
  obtain ⟨q, hqA, hW⟩ := hm.movable.1
  rw [hclA q hqA] at hW
  have hI : intPts M = {antiFoot A q} := by rw [hm.internal, hW, Finset.image_singleton]
  obtain ⟨f, _, hP⟩ := hp.1
  have hsingleton : R = {f (antiFoot A q)} := by
    change principalReloc M = _
    rw [hP, hI, Finset.image_singleton]
  have hnp : ¬ ∃ C, IsAnalogyClass T C ∧ R ⊂ C := by
    rintro ⟨C, ⟨x, hx, rfl⟩, hsub⟩
    rw [hsingleton, hclT x hx] at hsub
    have he : f (antiFoot A q) = x :=
      Finset.mem_singleton.1 (hsub.le (Finset.mem_singleton_self _))
    rw [he] at hsub
    exact lt_irrefl _ hsub
  have ha : ¬ HasAxis A := lu_no_axis hA huni
  have hUB : ¬ (alphaMin A ≠ betaMin A ∧ IsBiAperiodic T) := by
    rintro ⟨_, hbi⟩
    rw [← hBT] at hbi
    exact lu_not_bi_of_singletons hg.valid hg.onSEC
      (fun x hx => lu_singleton_class_of_card hcB hx) hbi
  have hrel : IsRelocation M R := hp.1
  rw [htarget] at hrel
  exact (many_link_tentative_asym hn h hm hg hp hl hc hsep hnp ha hUB) hrel

theorem many_link_locked_uni {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (huni : alphaMin A ≠ betaMin A) :
    ¬ IsLocked B ∨
      ((B.image (analogyClass B)).filter fun C => ¬ IsMovable B C).card <
        ((A.image (analogyClass A)).filter fun C => ¬ IsMovable A C).card := by
  have hG0 := mllu_override hn h hm hg hp hl hc hsep hR hB huni
  obtain ⟨hAn, hA, hsec, hw, -⟩ := h
  have hbig : 5 < A.card := hAn ▸ hn
  have hUa := lu_walker_unlocks hA hsec hl hbig hw
  obtain ⟨v, hv, p, hpA, hvp, hpn⟩ := hUa.2.2
  have haper := lu_aperiodic_of_nonmovable hA hsec hl hpA hpn
  have hclA (x : P) (hx : x ∈ A) := uni_aperiodic_class hA ⟨haper, huni⟩ hx
  obtain ⟨q, hqA, hW⟩ := hm.movable.1
  rw [hclA q hqA] at hW
  have hmvq : IsMovable A {q} := hW ▸ hm.movable
  have hvq : v = q := Finset.mem_singleton.1 (hW ▸ hv)
  have hqp : Consecutive A q p := hvq ▸ hvp
  have hpN : ¬ IsMovable A {p} := by simpa only [hclA p hpA] using hpn
  obtain ⟨p', _, hqp', _, _, hotherQ⟩ := lu_other_neighbour hA hpA hqA
    (lu_consecutive_symm hqp)
  obtain ⟨r₀, _, _, _, _, hotherP⟩ := lu_other_neighbour hA hqA hpA hqp
  let M := manyLinkMiddle A
  let E := extPts M
  have hE : E = A.erase q := by rw [show E = A \ stdWalker A from hm.external, hW,
    Finset.sdiff_singleton_eq_erase]
  have hqE : q ∉ E := by rw [hE]; exact Finset.notMem_erase q A
  have hEin (x : P) (hx : x ∈ E) : x ∈ A ∧ x ≠ q := by
    rw [hE] at hx
    exact ⟨Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx⟩
  have hAins : A = insert q E := by rw [hE, Finset.insert_erase hqA]
  have hI : intPts M = {antiFoot A q} := by
    rw [show intPts M = (stdWalker A).image (antiFoot A) from hm.internal, hW, Finset.image_singleton]
  obtain ⟨f, hf, hP⟩ := hp.1
  let w := f (antiFoot A q)
  let T := E ∪ {w}
  have hPw : principalReloc M = {w} := by rw [hP, hI, Finset.image_singleton]
  have hRT : tentativeFinish M = {w} := hR.trans hPw
  have hG : IsLocked (extPts M ∪ {w}) ∧ IsUnlocking (extPts M ∪ {w}) {w} → FinishOverride M {w} := by
    rw [← hPw]; exact hG0
  have hTrel : IsRelocation M {w} := hPw ▸ hp.1
  have hvalidT := std_relocation_valid hm.valid hTrel
  have hont (x : P) (hx : x ∈ T) : OnSEC M x := by
    apply fc_union_onSEC hf
    rwa [← hP, hPw]
  have hmidne : M.Nonempty := Finset.card_pos.1 (by rw [hm.card_eq]; omega)
  have hcT : center T = center A :=
    (ft_center_radius hmidne Finset.subset_union_left hont).1.trans hm.center_eq
  have hnear : SameSector (center A) E q w := by
    have h := (hf.2 (antiFoot A q) (by rw [hI]; exact Finset.mem_singleton_self _)).2
    have ha := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3)
      (mlg_anti_sub (ft_radius_pos hA) (hsec q hqA))
    rw [hm.center_eq] at h
    simpa only [SameSector, cw, ha, w] using h
  have hwE : w ∉ E := by
    intro he
    rcases hnear with h | h
    · exact lt_irrefl _ (h w he)
    · exact (not_lt_of_ge (fc_cw_mem _ _ _).1) (by simpa only [fc_cw_self] using h w he)
  have hTins : T = insert w E := by ext x; simp [T]
  have hTord := lu_replacement_order hAins hTins hqE hwE hcT hvalidT.1.2.1 hnear
  have hcB : numClasses B = B.card :=
    hc.trans ((lu_card_of_singletons hclA).trans (lu_card_iso hg.order).symm)
  have hclB := fun x hx => lu_singleton_class_of_card hcB (x := x) hx
  have hBfix (x : P) (_ : x ∈ A) (hne : x ≠ q) : manyLinkMap A x = x := by
    simp [manyLinkMap, hW, hne]
  have hqL : manyLinkMap A q ∈ manyLinkLanding A := by
    rw [← hg.landing_image]
    exact Finset.mem_image_of_mem _ (by rw [hW]; exact Finset.mem_singleton_self _)
  have hqBE : manyLinkMap A q ∉ E := by
    rw [show E = A \ stdWalker A from hm.external]
    exact fun he => hsep _ hqL _ he rfl
  have hqB : manyLinkMap A q ∈ B := hg.order.1.mapsTo hqA
  have hBinsert (l : P) (hL : finishSet M = {l}) :
      B = insert l E ∧ manyLinkMap A q = l ∧ l ∉ E := by
    have hBin : B = insert l E := by rw [hB, hL]; ext x; simp [E, M]
    have he : manyLinkMap A q = l := by
      rw [hBin, Finset.mem_insert] at hqB
      exact hqB.resolve_right hqBE
    exact ⟨hBin, he, he ▸ hqBE⟩
  have hBs (l : P) (hL : finishSet M = {l}) : IsMovable B {l} := by
    obtain ⟨hBin, _, hlE⟩ := hBinsert l hL
    have hlB : l ∈ B := by rw [hBin]; exact Finset.mem_insert_self _ _
    have hEr : B.erase l = E := by rw [hBin, Finset.erase_insert hlE]
    apply lu_movable_of_sed hg.valid hlB (hclB l hlB)
    rw [hEr, hE, ← Finset.sdiff_singleton_eq_erase, hg.center_eq, hg.radius_eq,
      ← hmvq.2.2.1, ← hmvq.2.2.2]
    exact isSED_center (Finset.card_pos.1 (by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hqA]
      omega))
  by_cases hBl : IsLocked B
  · right
    rw [lu_count hclB, lu_count hclA]
    have hUcount : ((B.filter fun x => ¬ IsMovable B {x}) ⊆
        (A.filter fun x => ¬ IsMovable A {x})) →
        p ∉ (B.filter fun x => ¬ IsMovable B {x}) →
        (B.filter fun x => ¬ IsMovable B {x}).card < (A.filter fun x => ¬ IsMovable A {x}).card := by
      intro hsub hnot
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩)
      exact fun he => hnot (he ▸ Finset.mem_filter.2 ⟨hpA, hpN⟩)
    have hneighbours (l : P) (hl : manyLinkMap A q = l) {x : P} (hx : x ∈ E) :
        Consecutive B l x ↔ x = p ∨ x = p' := by
      obtain ⟨hxA, hxq⟩ := hEin x hx
      have hmap := lu_consecutive_map hg.order hqA hxA
      rw [hl, hBfix x hxA hxq] at hmap
      rw [hmap]
      constructor
      · intro h
        by_cases he : x = p
        · exact Or.inl he
        · exact Or.inr (hotherQ x hxA h he)
      · rintro (rfl | rfl)
        · exact hqp
        · exact hqp'
    have hnoOverride (hL : finishSet M = {w}) (hnot : ¬ IsLocked T ∨ ¬ IsUnlocking T {w}) :
        (B.filter fun x => ¬ IsMovable B {x}).card < (A.filter fun x => ¬ IsMovable A {x}).card := by
      obtain ⟨hBin, hqw, _⟩ := hBinsert w hL
      have hTB : T = B := hTins.trans hBin.symm
      have hnotUn : ¬ IsUnlocking B {w} := (hnot.resolve_left (fun hLT => hLT (hTB.symm ▸ hBl))) ∘
        (fun h => hTB.symm ▸ h)
      have hnotAdj (x : P) (hx : x ∈ B) (hnm : ¬ IsMovable B {x}) : ¬ Consecutive B w x := by
        intro hadj
        apply hnotUn
        exact ⟨hBl, hBs w hL, w, Finset.mem_singleton_self _, x, hx, hadj, by
          rwa [hclB x hx]⟩
      have hpE : p ∈ E := by rw [hE]; exact Finset.mem_erase.2 ⟨hqp.1.symm, hpA⟩
      have hep : p ∈ B := by rw [hBin]; exact Finset.mem_insert_of_mem hpE
      refine hUcount ?_ (fun hn => ?_)
      · intro x hx
        obtain ⟨hxB, hxN⟩ := Finset.mem_filter.1 hx
        have hxw : x ≠ w := fun he => hxN (he.symm ▸ hBs w hL)
        have hxE : x ∈ E := (Finset.mem_insert.1 (hBin ▸ hxB)).resolve_left hxw
        obtain ⟨hxA, hxq⟩ := hEin x hxE
        rcases lu_tentative_candidates hA hg.valid hsec hg.onSEC hg.center_eq hg.order
          hBfix hclA hclB hpA hpN hotherQ hotherP hxA hxq hxN with he | he | ⟨_, hnA⟩
        · exact (hnotAdj x hxB hxN ((hneighbours w hqw hxE).2 (Or.inl he))).elim
        · exact (hnotAdj x hxB hxN ((hneighbours w hqw hxE).2 (Or.inr he))).elim
        · exact Finset.mem_filter.2 ⟨hxA, hnA⟩
      · have hadj := (hneighbours w hqw hpE).2 (Or.inl rfl)
        exact hnotAdj p hep (Finset.mem_filter.1 hn).2 hadj
    rcases lu_finishes hRT (by rw [hI, Finset.card_singleton]) hG with ⟨hn, hL⟩ | ⟨hn, hL⟩ | hcase
    · exact hnoOverride hL (not_and_or.1 hn)
    · have hTB : T = B := hTins.trans (hBinsert w hL).1.symm
      change ¬ IsUniAperiodic T at hn
      rw [hTB] at hn
      have haperB := lu_aperiodic_of_card hcB
      have hbi : alphaMin B = betaMin B := Classical.not_not.1 (fun hne => hn ⟨haperB, hne⟩)
      exact (lu_not_bi_of_singletons hg.valid hg.onSEC hclB ⟨haperB, hbi⟩).elim
    · obtain ⟨_, hu, hUT⟩ := hcase
      have hwT : w ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      obtain ⟨r, hrT, hrw, hrCon, hF, hFu⟩ := lu_finish_unique hvalidT.1 hvalidT.2 hUT hwT hu
      let l := antipode M r
      have huniq : ∃! y, UniFinishPt M T {w} y := ⟨l, hF, hFu⟩
      have hL : finishSet M = {l} := by
        have hguard : IsLocked T ∧ IsUnlocking T {w} ∧ FinishOverride M {w} := ⟨hu.1, hu, hG ⟨hu.1, hu⟩⟩
        have hl' : Classical.choose huniq.exists = l := hFu _ (Classical.choose_spec huniq.exists)
        dsimp only [T, E] at hguard hUT huniq hl'
        simp only [finishSet, hRT, ite_eq_left hguard, ite_eq_left hUT, dite_eq_left huniq, hl']
      obtain ⟨hBin, hql, hlE⟩ := hBinsert l hL
      have hrE : r ∈ E := (Finset.mem_insert.1 (hTins ▸ (show r ∈ T from hrT))).resolve_left hrw
      obtain ⟨hrA, hrq⟩ := hEin r hrE
      have hrB : r ∈ B := by rw [hBin]; exact Finset.mem_insert_of_mem hrE
      have hrn : ¬ Consecutive A q r := by
        intro h
        have h' := (lu_consecutive_map hTord hqA hrA).2 h
        exact hrCon (by simpa only [ite_true, eq_self, ite_eq_right hrq] using h')
      have hnotAdj : ¬ Consecutive B l r := by
        intro h
        rcases (hneighbours l hql hrE).1 h with he | he
        · exact hrn (he.symm ▸ hqp)
        · exact hrn (he.symm ▸ hqp')
      have hlB : l ∈ B := hql ▸ hqB
      have ha : l = antipode B r := by unfold l antipode; rw [hm.center_eq, hg.center_eq]
      have hrp : r ≠ p := by
        intro he
        exact hnotAdj ((hneighbours l hql hrE).2 (Or.inl he))
      -- The antipodal endpoints alone suffice to keep the disk after any other deletion.
      have hBnonmov (x : P) (hxB : x ∈ B) (hxN : ¬ IsMovable B {x}) : x = r := by
        by_contra hxr
        have hxl : x ≠ l := fun he => hxN (he.symm ▸ hBs l hL)
        refine hxN (lu_movable_of_sed hg.valid hxB (hclB x hxB) ?_)
        exact lu_antipodal_sed (fun y hy => hg.onSEC y (Finset.mem_of_mem_erase hy))
          (Finset.mem_erase.2 ⟨Ne.symm hxr, hrB⟩) (Finset.mem_erase.2 ⟨hxl.symm, hlB⟩) ha
      refine hUcount ?_ (fun hn => ?_)
      · intro x hx
        obtain ⟨hxB, hxN⟩ := Finset.mem_filter.1 hx
        have he := hBnonmov x hxB hxN
        subst x
        exact Finset.mem_filter.2 ⟨hrA, (lu_gap_movable hA hg.valid hsec hg.onSEC hg.center_eq hg.order
          hBfix hrA hrq hrn (hclA r hrA) (hclB r hrB)).1 hxN⟩
      · obtain ⟨hpB, hpN⟩ := Finset.mem_filter.1 hn
        exact hrp (hBnonmov p hpB hpN).symm
  · exact Or.inl hBl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
