module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PolySeqCw
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiUnlock
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPair
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupLcBlockLtPi

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (first case of the locked
part), with Observations 4.1.2 and 4.1.10 and Proposition 4.1.18. Subtask of #985. Here
`M = manyLinkMiddle A`, `P = principalReloc M`, the tentative finish set of `M` is `P` (`hR`) and
`B = E(M) ∪ finishSet M` (`hB`), both supplied by #985.

`A` has a unique non-movable class `U = {p, q}` of consecutive points and a two-point walker
class. If `E(M) ∪ P` is not locked, or `P` is not unlocking in it, then `B = E(M) ∪ P`. A
proper-subset `P`, or any change of the class count, contradicts `hc`. Otherwise `U` stays the
non-movable class of `E(M) ∪ P` (the `n = 6` alternative contradicts that `A` is locked, since the
walkers could reach their targets on the perpendicular `ℓ'` to the axis `ℓ`), `P` is unlocking,
the finish set is the antipodal pair on `ℓ'` (its uniqueness is part of this proof), and `B` keeps
the axis `ℓ` with two points on `ℓ'`, so no class of `B` lies alone on one side of `ℓ'` and `B` is
not locked.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 | `many_link_locked_bi` | PROVED (standard axioms only; for `finishSet` with the `FinishOverride` guard, the #984 deviation) |
| finish-set guard (#984 deviation of `finishSet`), Bi-aperiodic locked case | `mllb_override` | PROVED (third disjunct: a point of `P` is not satisfied in `E(M) ∪ P`; `P` holds both mirror neighbours of the non-movable pair, and Obs. 4.1.15, p. 27, forbids both being satisfied) |
| Obs. 4.1.15 (two satisfied points of a block), reflection order | `mlbo_two_sat_false`, `mlbo_reflect_next`, `mlbo_bi_core` (private) | PROVED (copied from `AsyncCircleLockedCore`, whose public names clash with `AsyncManyLinkLockedClasses`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The dot product is odd in its second argument: `dot d (-v) = -dot d v`. -/
private theorem mllb_dot_neg (d v : P) : dot d (-v) = -dot d v := by
  simp only [dot, WithLp.ofLp_neg, Pi.neg_apply]
  ring

/-- `B = E(M) ∪ L` with `L` an antipodal pair relocating `I(M)` is not locked: a non-movable
class of `B` would leave either both points of `L` or all of `A \ W` in an open half-plane. -/
private theorem mllb_not_locked {n : ℕ} {A B L : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hB0 : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A)
    (hBL : B = extPts (manyLinkMiddle A) ∪ L)
    (hrel : IsRelocation (manyLinkMiddle A) L) (hcard : L.card = 2)
    (hanti : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Antipodal (manyLinkMiddle A) x y) :
    ¬ IsLocked B := by
  intro hBl
  have hext := hm.external
  have hLE : ∀ x ∈ L, x ∉ extPts (manyLinkMiddle A) := by
    obtain ⟨f, hf, rfl⟩ := hrel
    intro x hx hxE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    rcases (hf.2 z hz).2 with hs | hs
    · exact lt_irrefl _ (hs _ hxE)
    · have h0 := hs _ hxE
      rw [fc_cw_self] at h0
      exact absurd h0 (not_lt_of_ge (fc_cw_mem _ _ _).1)
  have hLB : ∀ x ∈ L, x ∈ B := fun x hx => by
    rw [hBL]; exact Finset.mem_union_right _ hx
  have hLland : ∀ x ∈ L, x ∈ manyLinkLanding A := by
    intro x hx
    have hxB := hLB x hx
    rw [hB0] at hxB
    rcases Finset.mem_union.1 hxB with he | hl
    · exact absurd he (hLE x hx)
    · exact hl
  obtain ⟨y, hy, hnm⟩ := lcl_locked_has_nonmovable hg.valid hg.onSEC hBl
  have hC : IsAnalogyClass B (analogyClass B y) := ⟨y, hy, rfl⟩
  have hproper : analogyClass B y ≠ B := by
    intro heq
    have h1 := hBl.1
    have hle : numClasses B ≤ 1 := by
      unfold numClasses
      apply Finset.card_le_one.2
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hb
      have h1 : x ∈ analogyClass B y := by rw [heq]; exact hx
      have h2 : x' ∈ analogyClass B y := by rw [heq]; exact hx'
      exact (Finset.mem_filter.1 h1).2.trans (Finset.mem_filter.1 h2).2.symm
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hg.valid hg.onSEC hC hproper).1 hnm
  have hmem : ∀ x ∈ B, x ∉ analogyClass B y → 0 < dot d (x - center B) :=
    fun x hx hxn => hd x (Finset.mem_sdiff.2 ⟨hx, hxn⟩)
  have hy' := hy
  rw [hBL] at hy'
  rcases Finset.mem_union.1 hy' with hyE | hyL
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < L.card)
    have hyA : y ∈ A \ stdWalker A := by rw [← hext]; exact hyE
    have hout : ∀ x ∈ L, x ∉ analogyClass B y := by
      intro x hx hxC
      exact hsep x (hLland x hx) y hyA (Finset.mem_filter.1 hxC).2
    have h1 := hmem a (hLB a ha) (hout a ha)
    have h2 := hmem b (hLB b hb) (hout b hb)
    obtain ⟨-, -, he⟩ := hanti a ha b hb hab
    rw [hg.center_eq, ← hm.center_eq] at h1 h2
    rw [he, mllb_dot_neg] at h1
    linarith
  · have hout : ∀ e ∈ A \ stdWalker A, e ∉ analogyClass B y := by
      intro e he heC
      exact hsep y (hLland y hyL) e he (Finset.mem_filter.1 heC).2.symm
    apply (lcl_nonmovable_halfplane h.2.1 h.2.2.1 hm.movable.1 hm.movable.2.1).2 ⟨d, ?_⟩
      hm.movable
    intro e he
    have heB : e ∈ B := by
      rw [hBL, hext]; exact Finset.mem_union_left _ he
    have h0 := hmem e heB (hout e he)
    rwa [hg.center_eq] at h0

/-! ### Helpers for `mllb_override` (Obs. 4.1.15/4.1.19, copied from `AsyncCircleLockedCore`,
whose public names clash with `AsyncManyLinkLockedClasses`; `mlbo_block_lt_pi` applies
`Shared/DupLcBlockLtPi`) -/

/-- No point of a relocation `R` of `S` is an external point of `S`: the points of `R` are images of internal points under a map moving them strictly clockwise (or strictly keeping order relative to `S`'s external points), so none coincides with a point of `extPts S`. -/
private theorem mlbo_reloc_not_ext {S R : Finset P} (hR : IsRelocation S R) :
    ∀ x ∈ R, x ∉ extPts S := by
  obtain ⟨f, hf, rfl⟩ := hR
  intro x hx hxE
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  rcases (hf.2 z hz).2 with hs | hs
  · exact lt_irrefl _ (hs _ hxE)
  · have h0 := hs _ hxE
    rw [fc_cw_self] at h0
    exact absurd h0 (not_lt_of_ge (fc_cw_mem _ _ _).1)

/-- For a valid configuration `S` with all points on the smallest enclosing circle and an axis, the chosen map `target S` is a target map of `S` (`IsTargetMap S (target S)`); it is the choice made by `target` from the existence result `lct_axis_exists_target`. -/
private theorem mlbo_actual_map {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (ha : HasAxis S) : IsTargetMap S (target S) := by
  have hex : ∃ τ, IsTargetMap S τ := lct_axis_exists_target hv hsec ha
  have heq : target S = Classical.choose hex := by
    funext x
    unfold target
    rw [dite_eq_left hex]
  rw [heq]
  exact Classical.choose_spec hex

/-- In a regular polygon with `n ≥ 2` vertices (centre `c`, radius `r > 0`, phase `φ`), the clockwise successor of any vertex `x` lies at clockwise angle exactly `2π / n` from `x`. -/
private theorem mlbo_poly_step (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r φ n)) x) = 2 * Real.pi / n := by
  exact lct_poly_step c hr φ hn hx

/-- Application of `ucf_seq_inj`. -/
private theorem mlbo_seq_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i j : ℕ} (hi : i < S.card) (hj : j < S.card) (h : cwSeq S x i = cwSeq S x j) : i = j :=
  ucf_seq_inj hC hx hi hj h

/-- If `S` is not co-radial and `x ∈ S`, the clockwise successor of `cwSeq S x (S.card - 1)` (the last point of the sequence) is `x` again. -/
private theorem mlbo_prev {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwNext S (cwSeq S x (S.card - 1)) = x := ucf_lc_prev hC hx

/-- Application of `ucf_poly_seq_cw`. -/
private theorem mlbo_poly_seq_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    ∀ m, m < n → cw c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x m) =
      2 * m * Real.pi / n :=
  ucf_poly_seq_cw c hr φ hn hx

/-- If `S` is valid with all points on the circle, `a ∈ S`, `m < S.card`, and the points `cwSeq S a i` for `i ≤ m` all lie in the open half-plane `0 < dot d (· - center S)`, then the clockwise angle from `a` to `cwSeq S a m` is less than `π`. -/
private theorem mlbo_block_lt_pi {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {a : P} (ha : a ∈ S) {m : ℕ} (hm : m < S.card) {d : P}
    (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S)) :
    cw (center S) a (cwSeq S a m) < Real.pi :=
  ucf_lc_block_lt_pi hS hsec ha hm hd

/-- Observation 4.1.15 for two points of a block in an open half-plane (with an axis): they are
not both satisfied. -/
private theorem mlbo_two_sat_false {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hax : HasAxis S) (hn : 5 < S.card) {a : P} (ha : a ∈ S) {m : ℕ} (hm1 : S.card ≤ m + 3)
    (hm2 : m < S.card) {d : P} (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S))
    (hsa : Satisfied S a) (hsb : Satisfied S (cwSeq S a m)) : False := by
  have hr := ft_radius_pos hS
  have hlt := mlbo_block_lt_pi hS hsec ha hm2 hd
  have hτ := mlbo_actual_map hS hsec hax
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  have hfa : target S a = a := hsa.symm.trans (mlg_foot_self hr (hsec a ha))
  have hfb : target S (cwSeq S a m) = cwSeq S a m :=
    hsb.symm.trans (mlg_foot_self hr (hsec _ (fc_seq_mem ha m)))
  have hseq := mlg_seq_iso hiso ha m
  rw [hfb, hfa] at hseq
  have haT : a ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) := by
    have := hiso.1.1 ha
    rw [hfa] at this
    exact this
  have hn2 : 2 ≤ S.card := by omega
  have hw := mlbo_poly_seq_cw (center S) hr φ hn2 haT m hm2
  rw [← hseq] at hw
  rw [hw] at hlt
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hle : (S.card : ℝ) ≤ 2 * m := by exact_mod_cast (show S.card ≤ 2 * m by omega)
  rw [div_lt_iff₀ hnpos] at hlt
  have := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  nlinarith [Real.pi_pos]

/-- Reflection in an axis reverses the clockwise order. -/
private theorem mlbo_reflect_next {S : Finset P} (hS : IsValid S) {v : P} (hv : IsAxis S v)
    {y : P} (hy : y ∈ S) :
    cwNext S (reflect (center S) v (cwNext S y)) = reflect (center S) v y :=
  mlbw_reflect_next hS hv hy

/-- Locked Bi-aperiodic case of Observation 4.1.19 for a given unlocking class: with the
non-movable pair `{p, q}` (`q` after `p`), an unlocking class contains both neighbours of the pair
(they are mirror images), and these are not both satisfied. -/
private theorem mlbo_bi_core {S C : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) {v : P} (hax : IsAxis S v)
    (hcl2 : ∀ x ∈ S, analogyClass S x = {x, reflect (center S) v x})
    {p q : P} (hp : p ∈ S) (hnext : cwNext S p = q) (hcl : analogyClass S p = {p, q})
    (hpn : ¬ IsMovable S {p, q})
    (huniq : ∀ x ∈ S, ¬ IsMovable S (analogyClass S x) → analogyClass S x = {p, q})
    (hu : IsUnlocking S C) : ∃ y ∈ C, ¬ Satisfied S y := by
  have hC := hS.2.1
  have hq1 : cwSeq S p 1 = q := hnext
  have hq : q ∈ S := hq1 ▸ fc_seq_mem hp 1
  have hpq : p ≠ q := by
    intro h
    have := mlbo_seq_inj hC hp (by omega : 0 < S.card) (by omega : 1 < S.card)
      (show cwSeq S p 0 = cwSeq S p 1 by rw [hq1]; exact h)
    omega
  -- the two neighbours of the pair
  set a := cwSeq S p (S.card - 1) with ha_def
  set b := cwSeq S p 2 with hb_def
  have haS : a ∈ S := fc_seq_mem hp _
  have hbS : b ∈ S := fc_seq_mem hp _
  have hna : cwNext S a = p := mlbo_prev hC hp
  have hnb : cwNext S q = b := by rw [← hq1, ← fc_seq_succ]
  -- the reflection swaps `p` and `q`, hence `a` and `b`
  have hρp : reflect (center S) v p = q := by
    have h1 : reflect (center S) v p ∈ ({p, q} : Finset P) := by
      rw [← hcl, hcl2 p hp]; simp
    have h2 : q ∈ ({p, reflect (center S) v p} : Finset P) := by
      rw [← hcl2 p hp, hcl]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2
      rcases h2 with h2 | h2 <;> exact absurd h2.symm hpq
    · exact h1
  have hρa : reflect (center S) v a = b := by
    have h := mlbo_reflect_next hS hax haS
    rw [hna, hρp, hnb] at h
    exact h.symm
  have hclab : analogyClass S a = {a, b} := by rw [hcl2 a haS, hρa]
  -- the unlocking class is the class of `a`
  obtain ⟨-, hmov, x, hxC, y, hy, hxy, hynm⟩ := hu
  obtain ⟨z, -, hCz⟩ := hmov.1
  have hxC' : x ∈ analogyClass S z := hCz ▸ hxC
  have hxS : x ∈ S := (Finset.mem_filter.1 hxC').1
  have hCx : C = analogyClass S x := ((fc_analogy_uniq S z x hxC').trans hCz.symm).symm
  have hyc : y = p ∨ y = q := by
    have hm : y ∈ analogyClass S y := Finset.mem_filter.2 ⟨hy, rfl⟩
    rw [huniq y hy hynm] at hm
    simpa using hm
  have hxpq : x ≠ p ∧ x ≠ q := by
    have key : x ∉ analogyClass S p := by
      intro hx
      apply hynm
      rw [huniq y hy hynm, ← hcl, ← fc_analogy_uniq S p x hx, ← hCx]
      exact hmov
    rw [hcl] at key
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at key
    exact key
  obtain ⟨j, hj, rfl⟩ := ucf_seq_surj hC hp hxS
  have hj0 : j ≠ 0 := fun h => hxpq.1 (by rw [h]; rfl)
  have hj1 : j ≠ 1 := fun h => hxpq.2 (by rw [h, hq1])
  have hxab : cwSeq S p j = a ∨ cwSeq S p j = b := by
    rcases hxy.2 with h | h
    · rw [← fc_seq_succ] at h
      by_cases hjc : j + 1 < S.card
      · rcases hyc with rfl | rfl
        · have := mlbo_seq_inj hC hp hjc (by omega : 0 < S.card) h
          omega
        · have := mlbo_seq_inj hC hp hjc (by omega : 1 < S.card) (h.trans hq1.symm)
          omega
      · left
        rw [ha_def, show j = S.card - 1 by omega]
    · rcases hyc with rfl | rfl
      · exact absurd (h.symm.trans hnext) hxpq.2
      · right
        have h' : cwSeq S p 2 = cwSeq S p j := hnb.symm.trans h
        rw [hb_def]
        exact h'.symm
  have hxa : cwSeq S p j ∈ analogyClass S a := by
    rw [hclab]
    rcases hxab with h | h <;> simp [h]
  have hCa : C = analogyClass S a := hCx.trans (fc_analogy_uniq S a _ hxa)
  have haC : a ∈ C := by rw [hCa, hclab]; simp
  have hbC : b ∈ C := by rw [hCa, hclab]; simp
  -- the pair is non-movable: the other points lie in an open half-plane
  have hproper : ({p, q} : Finset P) ≠ S := by
    intro h
    have := Finset.card_le_two (a := p) (b := q)
    rw [h] at this
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec ⟨p, hp, hcl.symm⟩ hproper).1 hpn
  have hb3 : cwSeq S b (S.card - 3) = a := by
    rw [hb_def, ucf_seq_add, show S.card - 3 + 2 = S.card - 1 by omega]
  by_contra hall
  have hsat : ∀ w ∈ C, Satisfied S w := fun w hw => by
    by_contra h
    exact hall ⟨w, hw, h⟩
  refine mlbo_two_sat_false hS hsec ⟨v, hax⟩ hn hbS (m := S.card - 3) (by omega) (by omega)
    (d := d) ?_ (hsat b hbC) (by rw [hb3]; exact hsat a haC)
  intro i hi
  rw [hb_def, ucf_seq_add]
  apply hd
  rw [Finset.mem_sdiff]
  refine ⟨fc_seq_mem hp _, ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · have := mlbo_seq_inj hC hp (by omega : i + 2 < S.card) (by omega : 0 < S.card) h
    omega
  · rw [← hq1] at h
    have := mlbo_seq_inj hC hp (by omega : i + 2 < S.card) (by omega : 1 < S.card) h
    omega

/-- The guard of the amended finish set (`FinishOverride`, #984 deviation) holds in the
Bi-aperiodic locked case when `E(M) ∪ P` is locked and `P` unlocking (coordinator stub,
24 Nov 2026). -/
theorem mllb_override {n : ℕ} (hn : 5 < n) {A B : Finset P}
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
    FinishOverride (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)) := by
  unfold FinishOverride
  refine Or.inr (Or.inr ?_)
  obtain ⟨hTv, hTsec⟩ := std_relocation_valid hm.valid hp.1
  have hlT := hLU.1
  -- `|E(M) ∪ P| = |E(M)| + |I(M)| = |M| = |A| = n`
  have hdisj : Disjoint (extPts (manyLinkMiddle A)) (principalReloc (manyLinkMiddle A)) :=
    Finset.disjoint_right.2 (mlbo_reloc_not_ext hp.1)
  have hPI : (principalReloc (manyLinkMiddle A)).card = (intPts (manyLinkMiddle A)).card := by
    obtain ⟨g, hgm, hPg⟩ := hp.1
    rw [hPg, Finset.card_image_of_injOn hgm.1]
  have hE : (extPts (manyLinkMiddle A)).card + (intPts (manyLinkMiddle A)).card =
      (manyLinkMiddle A).card :=
    Finset.card_filter_add_card_filter_not (s := manyLinkMiddle A) (OnSEC (manyLinkMiddle A))
  have hU := Finset.card_union_add_card_inter (extPts (manyLinkMiddle A))
    (principalReloc (manyLinkMiddle A))
  rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty] at hU
  have hTn : 5 < (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)).card := by
    have h1 := hm.card_eq
    have h2 : A.card = n := h.1
    omega
  have hap := locked_sec_aperiodic hTv hTsec hlT
  have hbiT : alphaMin (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) =
      betaMin (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) := by
    by_contra hne
    exact mllb_not_uni hn h hm hg hp hl hc hsep hR hB hbi hLU ⟨hap, hne⟩
  obtain ⟨v, hax, hcl2⟩ := lcl_bi_axis hTv hTsec ⟨hap, hbiT⟩
  obtain ⟨p, hp', q, hq', hcon, hcl, hpn, huniq⟩ := locked_bi_nonmovable hTv hTsec hlT hbiT
  rcases hcon.2 with hpq | hqp
  · exact mlbo_bi_core hTv hTsec hTn hax hcl2 hp' hpq hcl hpn huniq hLU.2
  · have hqc : q ∈ analogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        p := by rw [hcl]; simp
    have hpair : ({p, q} : Finset P) = {q, p} := Finset.pair_comm p q
    refine mlbo_bi_core hTv hTsec hTn hax hcl2 hq' hqp ?_ (hpair ▸ hpn) ?_ hLU.2
    · rw [fc_analogy_uniq _ p q hqc, hcl, hpair]
    · intro x hx hxm
      rw [huniq x hx hxm, hpair]

/-- Lemma 5.3.12, Bi-aperiodic locked case ([Flocchini2017Uniform], p. 69). For `n > 5`, a valid chain link `A → B` with the radial and relocation facts, `A` locked with `alphaMin A = betaMin A`, `numClasses B = numClasses A`, separated landing classes, tentative finish set `P = principalReloc M` of `M = manyLinkMiddle A` and `B = E(M) ∪ finishSet M`: either `B` is not locked, or `B` has fewer non-movable classes than `A`. Case split on whether `E(M) ∪ P` is locked with `P` unlocking: if not, `finishSet = P` and `B = E(M) ∪ P` is not locked; if so, the finish set is the antipodal pair of `mllb_pair_unique` (guard `mllb_override`) and `B` is not locked by `mllb_not_locked`. -/
theorem many_link_locked_bi {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A) :
    ¬ IsLocked B ∨
      ((B.image (analogyClass B)).filter fun C => ¬ IsMovable B C).card <
        ((A.image (analogyClass A)).filter fun C => ¬ IsMovable A C).card := by
  have hB0 : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
  by_cases hLU : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A))
  · have hnu := mllb_not_uni hn h hm hg hp hl hc hsep hR hB hbi hLU
    have hex := mllb_pair_unique hn h hm hg hp hl hc hsep hR hB hbi hLU hnu
    have hLU' : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
        IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
          (principalReloc (manyLinkMiddle A)) ∧
        FinishOverride (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)) :=
      ⟨hLU.1, hLU.2, mllb_override hn h hm hg hp hl hc hsep hR hB hbi hLU⟩
    have hfs : finishSet (manyLinkMiddle A) = Classical.choose hex.exists := by
      simp only [finishSet, hR]
      rw [ite_eq_left hLU', ite_eq_right hnu, dite_eq_left hex]
    obtain ⟨hrel, hcard, hanti, -⟩ := Classical.choose_spec hex.exists
    exact Or.inl (mllb_not_locked h hm hg hsep hB0 (by rw [hB, hfs]) hrel hcard hanti)
  · have hfs : finishSet (manyLinkMiddle A) = principalReloc (manyLinkMiddle A) := by
      have hLU' : ¬ (IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
          IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
            (principalReloc (manyLinkMiddle A)) ∧
          FinishOverride (manyLinkMiddle A) (principalReloc (manyLinkMiddle A))) :=
        fun h => hLU ⟨h.1, h.2.1⟩
      simp only [finishSet, hR]
      rw [ite_eq_right hLU']
    have hBT : B = extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
      rw [hB, hfs]
    refine Or.inl fun hBl => hLU ?_
    have hT : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) := by
      rw [← hBT]; exact hBl
    exact ⟨hT, mllb_unlocking hn h hm hg hp hl hc hsep hR hbi hBT hT⟩


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
