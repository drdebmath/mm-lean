module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupLcBlockLtPi

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PolySeqCw

@[expose] public section

/-!
# Locked Valid sets on `SEC`: Proposition 4.1.18, Observation 4.1.19 and the locked finish set

Source: [Flocchini2017Uniform] (arXiv version), §4.1: Observations 4.1.2, 4.1.10 and 4.1.15,
Propositions 4.1.16-4.1.18 pp. 26-29, Observation 4.1.19 p. 29 and the proof of Proposition 4.1.20
pp. 30-31 (soundness of the locked/unlocking override of the finish set). Subtask (A) of #1059.
The first three statements are the Prop. 4.1.18 statements of `AsyncManyLinkLockedClasses` (#1011),
imported from there (hub task #6502: the copies that used to be stated here once are removed).

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.18 p. 27 (locked sets are Aperiodic) | `locked_sec_aperiodic` | PROVED |
| Prop. 4.1.18 p. 27, Uni-aperiodic case (with Prop. 4.1.17) | `locked_uni_nonmovable` | PROVED |
| Prop. 4.1.18 pp. 27-28, Bi-aperiodic case | `locked_bi_nonmovable` | PROVED |
| Prop. 4.1.18 p. 29 (n > 5) with Obs. 4.1.15, Obs. 4.1.19 locked case | `lc_unlocking_unsatisfied` | PROVED |
| proof of Prop. 4.1.20 pp. 30-31 (finish set is a relocation) | `lc_finishSet_reloc` | PROVED |

Provenance. The first three statements are imported from `AsyncManyLinkLockedClasses`
(#1011, children #1030-#1032). Part of their supporting lemmas is imported through
`AsyncCircleLockedGeom`, which re-exports `AsyncManyLinkGeometry`, `AsyncManyLinkLockedGap`,
`AsyncManyLinkLockedOrbit`, `AsyncManyLinkConcordance`, `AsyncCircleRegularDisk` and
`AsyncManyLinkSymmetryShift` (hub task 6423), and now also `AsyncManyLinkAxisCut` (hub task 6473:
`lac_cut` and `lac_unoccupied_exists` are used from there). The suffixed copies of the frames,
rotations, reflections, rank residue, `mlg_iso`, `lcl_*`, `acc_*`, `lss_*` and the whole `lac_*`
block, and the `lte_*` lemmas through `lte_equivariant`, were removed here in #6473; the `lte_*`
lemmas are stated once in `AsyncCircleLockedGeom`. `lca_occupied_target`, `lct_axis_exists_target`, `lct_transport`, `lct_actual_map`,
`lcl_locked_has_nonmovable`, `lcl_bi_singleton_improves` and `lte_sameSector_trans` are stated once
in `AsyncCircleLockedGeom` (hub task 6477); `mlg_seq_iso` replaces the former `lc_iso_seq`.

New proofs (`lc_*`):
* `lc_unlocking_unsatisfied`: the non-movable points form a block `L` of one or two consecutive
  points (Prop. 4.1.18); its two outer neighbours `a`, `b` lie in unlocking classes. All of
  `S \ L` lies in an open half-plane through the centre (Obs. 4.1.10, `lcl_nonmovable_halfplane`),
  so the clockwise span from `a` to `b` is below `π` (`lc_block_lt_pi`). If `a` and `b` were both
  satisfied, they would be fixed by the target map, an order isomorphism onto a regular `n`-gon,
  so the span would be `2π(n - |L| - 1)/n ≥ π` for `n > 5` (Obs. 4.1.15, `lc_two_sat_false`).
  The hypothesis `IsWaiting S` of the fixed statement is not needed.
* `lc_finishSet_reloc`: outside the override, and when its guards fail, the finish set is the
  tentative finish set, a relocation. In the Bi-aperiodic override `R'` is a relocation by
  `Classical.choose_spec`. In the Uni-aperiodic override `R = {r}` (Obs. 4.1.2), so `I(S)` is a
  single point; with `r, r', r''` consecutive in `T = E(S) ∪ R` (either orientation), Obs. 4.1.10
  gives `cw(r, r'') > π` and Half-disk exclusion gives `cw(r', r'') < π`, so the antipode of `r''`
  lies strictly between `r` and `r'`, in the occupied sector of the internal point
  (`lte_sameSector_trans`). The hypothesis `IsReady S` is not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


-- copied from AsyncCircleStdEquivariant
private theorem std_reloc_sec {S R : Finset P} (h : IsRelocation S R) :
    ∀ x ∈ extPts S ∪ R, OnSEC S x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact fc_union_onSEC hg

-- copied from AsyncCircleStdEquivariant
private theorem std_tentative_reloc {S : Finset P} (hS : IsValid S) :
    IsRelocation S (tentativeFinish S) := by
  classical
  have hp := (std_principalReloc_spec hS).1
  unfold tentativeFinish
  split_ifs <;> assumption

-- copied from AsyncCircleStdEquivariant
private theorem std_antipode_sec {S : Finset P} {x : P} (hx : OnSEC S x) :
    OnSEC S (antipode S x) := by
  have h : antipode S x - center S = -(x - center S) := by unfold antipode; abel
  simpa only [OnSEC, dist_eq_norm, h, norm_neg] using hx

/-! ## Proposition 4.1.18, last claim (new) -/

private theorem lc_seq_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i j : ℕ} (hi : i < S.card) (hj : j < S.card) (h : cwSeq S x i = cwSeq S x j) : i = j :=
  ucf_seq_inj hC hx hi hj h

private theorem lc_prev {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwNext S (cwSeq S x (S.card - 1)) = x := ucf_lc_prev hC hx

private theorem lc_poly_seq_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    ∀ m, m < n → cw c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x m) =
      2 * m * Real.pi / n :=
  ucf_poly_seq_cw c hr φ hn hx

/-- The points `a, …, cwSeq S a m` all in an open half-plane through the centre, with the rest of
`S` beyond them: their clockwise span is less than `π`. -/
private theorem lc_block_lt_pi {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {a : P} (ha : a ∈ S) {m : ℕ} (hm : m < S.card) {d : P}
    (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S)) :
    cw (center S) a (cwSeq S a m) < Real.pi :=
  ucf_lc_block_lt_pi hS hsec ha hm hd

/-- Observation 4.1.15 for two points of the block: satisfied points are at their targets, which
are concordant; this contradicts a span below `π` for `n > 5`. -/
private theorem lc_two_sat_false {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) {a : P} (ha : a ∈ S) {m : ℕ} (hm1 : S.card ≤ m + 3) (hm2 : m < S.card)
    {d : P} (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S))
    (hsa : Satisfied S a) (hsb : Satisfied S (cwSeq S a m)) : False := by
  have hr := ft_radius_pos hS
  have hlt := lc_block_lt_pi hS hsec ha hm2 hd
  have hτ := lct_actual_map hS hsec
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
  have hw := lc_poly_seq_cw (center S) hr φ hn2 haT m hm2
  rw [← hseq] at hw
  rw [hw] at hlt
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hle : (S.card : ℝ) ≤ 2 * m := by exact_mod_cast (show S.card ≤ 2 * m by omega)
  rw [div_lt_iff₀ hnpos] at hlt
  have := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  nlinarith [Real.pi_pos]

private theorem lc_unlock {S : Finset P} (hl : IsLocked S) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hmov : IsMovable S (analogyClass S x)) (hcons : Consecutive S x y)
    (hyn : ¬ IsMovable S (analogyClass S y)) : IsUnlocking S (analogyClass S x) :=
  ⟨hl, hmov, x, Finset.mem_filter.2 ⟨hx, rfl⟩, y, hy, hcons, hyn⟩

private theorem lc_finish {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) {a : P} (ha : a ∈ S) {m : ℕ} (hm1 : S.card ≤ m + 3) (hm2 : m < S.card)
    {d : P} (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S))
    (hua : IsUnlocking S (analogyClass S a))
    (hub : IsUnlocking S (analogyClass S (cwSeq S a m))) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  by_cases hsa : Satisfied S a
  · by_cases hsb : Satisfied S (cwSeq S a m)
    · exact (lc_two_sat_false hS hsec hn ha hm1 hm2 hd hsa hsb).elim
    · exact ⟨_, fc_seq_mem ha m, hub, _, Finset.mem_filter.2 ⟨fc_seq_mem ha m, rfl⟩, hsb⟩
  · exact ⟨a, ha, hua, a, Finset.mem_filter.2 ⟨ha, rfl⟩, hsa⟩

private theorem lc_class_eq {S : Finset P} {p q : P} (hq : q ∈ analogyClass S p) :
    analogyClass S q = analogyClass S p := by
  have h := (Finset.mem_filter.1 hq).2
  unfold analogyClass
  rw [h]

private theorem lc_bi_case {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) (hl : IsLocked S) {p : P} (hp : p ∈ S)
    (hcl : analogyClass S p = {p, cwNext S p}) (hpn : ¬ IsMovable S {p, cwNext S p})
    (huniq : ∀ x ∈ S, ¬ IsMovable S (analogyClass S x) → analogyClass S x = {p, cwNext S p}) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  have hC := hS.2.1
  have hproper : ({p, cwNext S p} : Finset P) ≠ S := by
    intro h
    have := Finset.card_le_two (a := p) (b := cwNext S p)
    rw [h] at this
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec ⟨p, hp, hcl.symm⟩ hproper).1 hpn
  have hq : cwNext S p ∈ S := fc_next_mem hp
  have hq1 : cwSeq S p 1 = cwNext S p := rfl
  -- a point outside the pair `{p, q}` has a movable class
  have hmov : ∀ k, 2 ≤ k → k < S.card → IsMovable S (analogyClass S (cwSeq S p k)) := by
    intro k hk2 hk
    by_contra hm
    have h := huniq _ (fc_seq_mem hp k) hm
    have hmem : cwSeq S p k ∈ analogyClass S (cwSeq S p k) :=
      Finset.mem_filter.2 ⟨fc_seq_mem hp k, rfl⟩
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · have := lc_seq_inj hC hp hk (by omega : 0 < S.card) h0
      omega
    · rw [← hq1] at h1
      have := lc_seq_inj hC hp hk (by omega : 1 < S.card) h1
      omega
  have hqn : ¬ IsMovable S (analogyClass S (cwNext S p)) := by
    rw [lc_class_eq (by rw [hcl]; simp), hcl]
    exact hpn
  have hpn' : ¬ IsMovable S (analogyClass S p) := by rw [hcl]; exact hpn
  have hb : cwSeq S (cwSeq S p 2) (S.card - 3) = cwSeq S p (S.card - 1) := by
    rw [ucf_seq_add, show S.card - 3 + 2 = S.card - 1 by omega]
  refine lc_finish hS hsec hn (fc_seq_mem hp 2) (m := S.card - 3) (by omega) (by omega) (d := d)
    ?_ ?_ ?_
  · intro i hi
    rw [ucf_seq_add]
    apply hd
    rw [Finset.mem_sdiff]
    refine ⟨fc_seq_mem hp _, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := lc_seq_inj hC hp (by omega : i + 2 < S.card) (by omega : 0 < S.card) h
      omega
    · rw [← hq1] at h
      have := lc_seq_inj hC hp (by omega : i + 2 < S.card) (by omega : 1 < S.card) h
      omega
  · refine lc_unlock hl (fc_seq_mem hp 2) hq (hmov 2 le_rfl (by omega)) ⟨?_, Or.inr rfl⟩ hqn
    intro h
    rw [← hq1] at h
    have := lc_seq_inj hC hp (by omega : 2 < S.card) (by omega : 1 < S.card) h
    omega
  · rw [hb]
    refine lc_unlock hl (fc_seq_mem hp _) hp (hmov _ (by omega) (by omega))
      ⟨?_, Or.inl (lc_prev hC hp)⟩ hpn'
    intro h
    have := lc_seq_inj hC hp (by omega : S.card - 1 < S.card) (by omega : 0 < S.card) h
    omega

private theorem lc_uni_one {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) (hl : IsLocked S) (huc : ∀ x ∈ S, analogyClass S x = {x}) {c : P}
    (hc : c ∈ S) (hcn : ¬ IsMovable S {c})
    (h1 : IsMovable S (analogyClass S (cwSeq S c 1)))
    (h2 : IsMovable S (analogyClass S (cwSeq S c (S.card - 1)))) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  have hC := hS.2.1
  have hproper : ({c} : Finset P) ≠ S := by
    intro h
    have := Finset.card_singleton c
    rw [h] at this
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec ⟨c, hc, (huc c hc).symm⟩ hproper).1 hcn
  have hcn' : ¬ IsMovable S (analogyClass S c) := by rw [huc c hc]; exact hcn
  have hb : cwSeq S (cwSeq S c 1) (S.card - 2) = cwSeq S c (S.card - 1) := by
    rw [ucf_seq_add, show S.card - 2 + 1 = S.card - 1 by omega]
  refine lc_finish hS hsec hn (fc_seq_mem hc 1) (m := S.card - 2) (by omega) (by omega) (d := d)
    ?_ ?_ ?_
  · intro i hi
    rw [ucf_seq_add]
    apply hd
    rw [Finset.mem_sdiff]
    refine ⟨fc_seq_mem hc _, ?_⟩
    rw [Finset.mem_singleton]
    intro h
    have := lc_seq_inj hC hc (by omega : i + 1 < S.card) (by omega : 0 < S.card) h
    omega
  · refine lc_unlock hl (fc_seq_mem hc 1) hc h1 ⟨?_, Or.inr rfl⟩ hcn'
    intro h
    have := lc_seq_inj hC hc (by omega : 1 < S.card) (by omega : 0 < S.card) h
    omega
  · rw [hb]
    refine lc_unlock hl (fc_seq_mem hc _) hc h2 ⟨?_, Or.inl (lc_prev hC hc)⟩ hcn'
    intro h
    have := lc_seq_inj hC hc (by omega : S.card - 1 < S.card) (by omega : 0 < S.card) h
    omega

private theorem lc_uni_two {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hn : 5 < S.card) (hl : IsLocked S) (huc : ∀ x ∈ S, analogyClass S x = {x}) {c : P}
    (hc : c ∈ S) (hcn : ¬ IsMovable S {c}) (hc'n : ¬ IsMovable S {cwSeq S c 1})
    (hcons : ∀ p ∈ S, ∀ q ∈ S, ¬ IsMovable S {p} → ¬ IsMovable S {q} → p ≠ q →
      Consecutive S p q) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  have hC := hS.2.1
  have hproper : ({c} : Finset P) ≠ S := by
    intro h
    have := Finset.card_singleton c
    rw [h] at this
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec ⟨c, hc, (huc c hc).symm⟩ hproper).1 hcn
  have hcn' : ¬ IsMovable S (analogyClass S c) := by rw [huc c hc]; exact hcn
  have hc'S : cwSeq S c 1 ∈ S := fc_seq_mem hc 1
  have hc'n' : ¬ IsMovable S (analogyClass S (cwSeq S c 1)) := by
    rw [huc _ hc'S]; exact hc'n
  have hinj := fun {i j : ℕ} (hi : i < S.card) (hj : j < S.card) (h : cwSeq S c i = cwSeq S c j) =>
    lc_seq_inj hC hc hi hj h
  have hb : cwSeq S (cwSeq S c 2) (S.card - 3) = cwSeq S c (S.card - 1) := by
    rw [ucf_seq_add, show S.card - 3 + 2 = S.card - 1 by omega]
  have hprev := lc_prev hC hc
  refine lc_finish hS hsec hn (fc_seq_mem hc 2) (m := S.card - 3) (by omega) (by omega) (d := d)
    ?_ ?_ ?_
  · intro i hi
    rw [ucf_seq_add]
    apply hd
    rw [Finset.mem_sdiff]
    refine ⟨fc_seq_mem hc _, ?_⟩
    rw [Finset.mem_singleton]
    intro h
    have := hinj (by omega : i + 2 < S.card) (by omega : 0 < S.card) h
    omega
  · have ha : cwSeq S c 2 ∈ S := fc_seq_mem hc 2
    have hmov : IsMovable S (analogyClass S (cwSeq S c 2)) := by
      by_contra hm
      rw [huc _ ha] at hm
      have hne : c ≠ cwSeq S c 2 := by
        intro h
        have := hinj (by omega : 0 < S.card) (by omega : 2 < S.card) h
        omega
      rcases (hcons c hc _ ha hcn hm hne).2 with h | h
      · have := hinj (by omega : 1 < S.card) (by omega : 2 < S.card) h
        omega
      · rw [← fc_seq_succ] at h
        have := hinj (by omega : 2 + 1 < S.card) (by omega : 0 < S.card) h
        omega
    refine lc_unlock hl ha hc'S hmov ⟨?_, Or.inr rfl⟩ hc'n'
    intro h
    have := hinj (by omega : 2 < S.card) (by omega : 1 < S.card) h
    omega
  · rw [hb]
    have hbS : cwSeq S c (S.card - 1) ∈ S := fc_seq_mem hc _
    have hmov : IsMovable S (analogyClass S (cwSeq S c (S.card - 1))) := by
      by_contra hm
      rw [huc _ hbS] at hm
      have hne : cwSeq S c 1 ≠ cwSeq S c (S.card - 1) := by
        intro h
        have := hinj (by omega : 1 < S.card) (by omega : S.card - 1 < S.card) h
        omega
      rcases (hcons _ hc'S _ hbS hc'n hm hne).2 with h | h
      · rw [← fc_seq_succ] at h
        have := hinj (by omega : 1 + 1 < S.card) (by omega : S.card - 1 < S.card) h
        omega
      · rw [hprev] at h
        have := hinj (by omega : 0 < S.card) (by omega : 1 < S.card) h
        omega
    refine lc_unlock hl hbS hc hmov ⟨?_, Or.inl hprev⟩ hcn'
    intro h
    have := hinj (by omega : S.card - 1 < S.card) (by omega : 0 < S.card) h
    omega

/-- Proposition 4.1.18, last claim (via Observation 4.1.15), i.e. Observation 4.1.19 in the
locked case: a locked Valid set with more than five points, all on its `SEC`, has an unlocking
analogy class containing a point that is not satisfied. -/
theorem lc_unlocking_unsatisfied {n : ℕ} (hn : 5 < n) {S : Finset P} (hcard : S.card = n)
    (hS : IsValid S) (hW : IsWaiting S) (hsec : ∀ x ∈ S, OnSEC S x) (hl : IsLocked S) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  have hn' : 5 < S.card := hcard ▸ hn
  have hC := hS.2.1
  have hap := locked_sec_aperiodic hS hsec hl
  by_cases hU : alphaMin S = betaMin S
  · obtain ⟨p, hp, q, hq, hcon, hcl, hpn, huniq⟩ := locked_bi_nonmovable hS hsec hl hU
    rcases hcon.2 with h | h
    · subst h
      exact lc_bi_case hS hsec hn' hl hp hcl hpn huniq
    · have hpair : ({p, q} : Finset P) = {q, cwNext S q} := by rw [h, Finset.pair_comm]
      have hclq : analogyClass S q = {q, cwNext S q} := by
        rw [lc_class_eq (by rw [hcl]; simp), hcl, hpair]
      refine lc_bi_case hS hsec hn' hl hq hclq (by rw [← hpair]; exact hpn) ?_
      intro x hx hxm
      rw [← hpair]
      exact huniq x hx hxm
  · have hUni : IsUniAperiodic S := ⟨hap, hU⟩
    have huc : ∀ x ∈ S, analogyClass S x = {x} := fun x hx => uni_aperiodic_class hS hUni hx
    obtain ⟨⟨c, hc, hcn⟩, hcons⟩ := locked_uni_nonmovable hS hsec hl hU
    by_cases h1 : IsMovable S (analogyClass S (cwSeq S c 1))
    · by_cases h2 : IsMovable S (analogyClass S (cwSeq S c (S.card - 1)))
      · exact lc_uni_one hS hsec hn' hl huc hc hcn h1 h2
      · have he : cwSeq S (cwSeq S c (S.card - 1)) 1 = c := lc_prev hC hc
        have hbS := fc_seq_mem hc (S.card - 1)
        refine lc_uni_two hS hsec hn' hl huc hbS ?_ ?_ hcons
        · rw [← huc _ hbS]; exact h2
        · rw [he]; exact hcn
    · exact lc_uni_two hS hsec hn' hl huc hc hcn (by rw [← huc _ (fc_seq_mem hc 1)]; exact h1)
        hcons

/-! ## The finish set is a relocation (proof of Proposition 4.1.20, new) -/

private theorem lc_cw_antipode (S : Finset P) {y : P} (hy : y ≠ center S) :
    cw (center S) y (antipode S y) = Real.pi := by
  have hz : antipode S y - center S = -(y - center S) := by unfold antipode; abel
  have hne := ft_cplx_ne hy
  unfold cw argAt
  rw [hz]
  have hneg : (⟨(-(y - center S)).ofLp 0, (-(y - center S)).ofLp 1⟩ : ℂ) =
      -(⟨(y - center S).ofLp 0, (y - center S).ofLp 1⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [hneg]
  generalize (⟨(y - center S).ofLp 0, (y - center S).ofLp 1⟩ : ℂ) = z at hne ⊢
  have hpi := Real.pi_pos
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
      show z.arg - (z.arg + Real.pi) = -Real.pi by ring, fc_tm_neg (by linarith) (by linarith)]
    ring
  · rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun hr => hne (Complex.ext hr h)) with hr | hr
    · have h1 : z.arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hr, h⟩
      have h2 : (-z).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h]⟩
      rw [h1, h2, sub_zero, fc_tm_nonneg hpi.le (by linarith)]
    · have h1 : z.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hr.le, h⟩
      have h2 : (-z).arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨by simp; linarith, by simp [h]⟩
      rw [h1, h2, zero_sub, fc_tm_neg (by linarith) (by linarith)]
      ring
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,
      show z.arg - (z.arg - Real.pi) = Real.pi by ring, fc_tm_nonneg hpi.le (by linarith)]

private theorem lc_not_all_nonneg {S : Finset P} (hH : ¬ IsHalfDisk S) {d : P}
    (h0 : ∃ x0 ∈ S, 0 < dot d (x0 - center S)) : ∃ x ∈ S, dot d (x - center S) < 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨x0, hx0, hpos⟩ := h0
  have e0 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 0 = -(d.ofLp 1) := rfl
  have e1 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 1 = d.ofLp 0 := rfl
  apply hH
  refine ⟨WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0], ?_, fun x hx => ?_⟩
  · intro hv
    have h0 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 0 = 0 := by rw [hv]; simp
    have h1 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 1 = 0 := by rw [hv]; simp
    have hd0 : d.ofLp 0 = 0 := e1.symm.trans h1
    have hd1 : d.ofLp 1 = 0 := neg_eq_zero.1 (e0.symm.trans h0)
    unfold dot at hpos
    rw [hd0, hd1] at hpos
    simp at hpos
  · have := hall x hx
    unfold dot at this
    unfold cross
    rw [e0, e1]
    linarith

/-- A Valid set on its `SEC` whose points other than `a` all lie at least `π` clockwise from `a`
(from `b` onwards) would lie in a closed half-disk. -/
private theorem lc_halfdisk_false {T : Finset P} (hTv : IsValid T)
    (hTsec : ∀ x ∈ T, OnSEC T x) {a b : P} (ha : a ∈ T) (hb : b ∈ T)
    (hpos : ∀ z ∈ T, z ≠ a → cw (center T) a b ≤ cw (center T) a z)
    (hge : Real.pi ≤ cw (center T) a b) : False := by
  have hr := ft_radius_pos hTv
  have hC := hTv.2.1
  have hpi := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = argAt (center T) a - (cw (center T) a b + 2 * Real.pi) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨d, hd0, hd1⟩ : ∃ d : P, d.ofLp 0 = 1 * Real.cos ψ ∧ d.ofLp 1 = 1 * Real.sin ψ :=
    ⟨WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ], by simp, by simp⟩
  have hθ : argAt (center T) a - ψ = (cw (center T) a b + 2 * Real.pi) / 2 := by rw [hψ]; ring
  have hdot : ∀ x ∈ T, dot d (x - center T) =
      1 * radius T * Real.cos ((cw (center T) a b + 2 * Real.pi) / 2 - cw (center T) a x) := by
    intro x hx
    have hxr : ‖x - center T‖ = radius T := by rw [← dist_eq_norm]; exact hTsec x hx
    have hxne : x ≠ center T := by
      intro h
      rw [h, sub_self, norm_zero] at hxr
      linarith
    rw [lcl_dot_cos hd0 hd1 hxne a, hxr, hθ]
  have mb := fc_cw_mem (center T) a b
  have hnn : ∀ x ∈ T, 0 ≤ dot d (x - center T) := by
    intro x hx
    rw [hdot x hx]
    apply mul_nonneg (by positivity)
    by_cases hxa : x = a
    · subst hxa
      rw [fc_cw_self, sub_zero, ← Real.cos_sub_two_pi]
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith
    · have h1 := hpos x hx hxa
      have h2 := (fc_cw_mem (center T) a x).2
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith
  obtain ⟨z, hz⟩ : ((T.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos]
    have h5 := hTv.1
    have := Finset.pred_card_le_card_erase (s := T.erase a) (a := b)
    have := Finset.pred_card_le_card_erase (s := T) (a := a)
    omega
  have hzb := Finset.ne_of_mem_erase hz
  have hz' := Finset.mem_of_mem_erase hz
  have hza := Finset.ne_of_mem_erase hz'
  have hzT := Finset.mem_of_mem_erase hz'
  have hzpos : 0 < dot d (z - center T) := by
    rw [hdot z hzT]
    apply mul_pos (by positivity)
    have h1 := hpos z hzT hza
    have h1' : cw (center T) a b < cw (center T) a z := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hzb
        have htr := fc_cw_trans (center T) a b z
        rw [h, sub_self, fc_tm_nonneg le_rfl Real.two_pi_pos] at htr
        exact (fc_inj hC hb hzT htr).symm
    have h2 := (fc_cw_mem (center T) a z).2
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  obtain ⟨x, hx, hxneg⟩ := lc_not_all_nonneg hTv.2.2.1 ⟨z, hzT, hzpos⟩
  linarith [hnn x hx]

private theorem lc_next_le {T : Finset P} (h2 : 2 ≤ T.card) {a : P} (ha : a ∈ T) :
    ∀ z ∈ T, z ≠ a → cw (center T) a (cwNext T a) ≤ cw (center T) a z := by
  have hne : (T.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
    omega
  intro z hz hza
  exact (fc_next_spec hne).2 z (Finset.mem_erase.2 ⟨hza, hz⟩)

private theorem lc_next_inj {T : Finset P} (hC : ¬ IsCoRadial T) {a b : P} (ha : a ∈ T)
    (hb : b ∈ T) (h : cwNext T a = cwNext T b) : a = b := by
  have key : ∀ z ∈ T, cwSeq T (cwNext T z) (T.card - 1) = z := by
    intro z hz
    rw [show cwNext T z = cwSeq T z 1 from rfl, ucf_seq_add,
      Nat.sub_add_cancel (Finset.card_pos.2 ⟨z, hz⟩), fc_seq_card hC hz]
  rw [← key a ha, h, key b hb]

/-- The locked Uni-aperiodic override (paper p. 30): `R` is a single point `r`, and the antipode
of `r''` lies in the occupied sector of the internal point. -/
private theorem lc_uni_override {S R : Finset P} (hS : IsValid S) (hR : IsRelocation S R)
    (hunl : IsUnlocking (extPts S ∪ R) R) (hU : IsUniAperiodic (extPts S ∪ R)) {q : P}
    (hq : UniFinishPt S (extPts S ∪ R) R q) : IsRelocation S {q} := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = extPts S ∪ R := ⟨_, rfl⟩
  rw [← hTdef] at hunl hU hq
  obtain ⟨hTv, hTsec⟩ := std_relocation_valid hS hR
  rw [← hTdef] at hTv hTsec
  have hsecS : ∀ t ∈ T, OnSEC S t := hTdef ▸ std_reloc_sec hR
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  obtain ⟨hcen, -⟩ := ft_center_radius hSn (hTdef ▸ Finset.subset_union_left) hsecS
  have hr := ft_radius_pos hS
  have hC := hTv.2.1
  have hT2 : 2 ≤ T.card := by have := hTv.1; omega
  have hpi := Real.pi_pos
  obtain ⟨r, hrR, r', hr'T, r'', hr''T, hc1, hnm, hc2, hne, rfl⟩ := hq
  have hRr : R = {r} := by
    obtain ⟨y, hy, hRy⟩ := hunl.2.1.1
    rw [uni_aperiodic_class hTv hU hy] at hRy
    rw [hRy] at hrR ⊢
    rw [Finset.mem_singleton.1 hrR]
  obtain ⟨f, hf, hRf⟩ := hR
  have hcardI : (intPts S).card = 1 := by
    rw [← Finset.card_image_of_injOn hf.1, ← hRf, hRr, Finset.card_singleton]
  obtain ⟨x, hIx⟩ := Finset.card_eq_one.1 hcardI
  have hxI : x ∈ intPts S := by rw [hIx]; exact Finset.mem_singleton_self x
  have hfx : f x = r := by
    have : f x ∈ R := by rw [hRf]; exact Finset.mem_image_of_mem f hxI
    rw [hRr] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨-, hxr⟩ := hf.2 x hxI
  rw [hfx] at hxr
  have hrE : r ∉ extPts S := fr_sameSector_ne hxr
  have hrT : r ∈ T := by rw [hTdef]; exact Finset.mem_union_right _ hrR
  have hmemT : ∀ e ∈ extPts S, e ∈ T := fun e he => by rw [hTdef]; exact Finset.mem_union_left _ he
  have hcl' := uni_aperiodic_class hTv hU hr'T
  rw [hcl'] at hnm
  have hr''c : r'' ≠ center S := by
    intro h
    have := hsecS r'' hr''T
    unfold OnSEC at this
    rw [h, dist_self] at this
    linarith
  have hanti := lc_cw_antipode S hr''c
  rw [← hcen] at hanti
  suffices hss : SameSector (center T) (extPts S) r (antipode S r'') by
    rw [hcen] at hss
    refine ⟨fun _ => antipode S r'', ⟨?_, ?_⟩, ?_⟩
    · rw [hIx, Finset.coe_singleton]
      exact Set.injOn_singleton _ _
    · intro z hz
      rw [hIx, Finset.mem_singleton] at hz
      subst hz
      exact ⟨std_antipode_sec (hsecS r'' hr''T), lte_sameSector_trans hxr hss⟩
    · rw [hIx, Finset.image_singleton]
  rcases hc1.2 with h1 | h1 <;> rcases hc2.2 with h2 | h2
  · -- `r → r' → r''` clockwise
    have hobs := (sec_singleton_nonmovable_iff hTv hTsec hrT hr'T h1 hcl').1 hnm
    rw [h2] at hobs
    have hlt : cw (center T) r' r'' < Real.pi := by
      by_contra hge
      push Not at hge
      have hp := lc_next_le hT2 hr'T
      rw [h2] at hp
      exact lc_halfdisk_false hTv hTsec hr'T hr''T hp hge
    have hp := lc_next_le hT2 hrT
    rw [h1] at hp
    have h12 := hp r'' hr''T hne
    have t1 := fc_cw_trans (center T) r r' r''
    rw [fc_tm_nonneg (by linarith)
      (by linarith [(fc_cw_mem (center T) r r'').2, (fc_cw_mem (center T) r r').1])] at t1
    have t2 := fc_cw_trans (center T) r r'' (antipode S r'')
    have mq := fc_cw_mem (center T) r (antipode S r'')
    have m2 := fc_cw_mem (center T) r r''
    have hq : cw (center T) r (antipode S r'') = cw (center T) r r'' - Real.pi := by
      by_cases hd : 0 ≤ cw (center T) r (antipode S r'') - cw (center T) r r''
      · rw [fc_tm_nonneg hd (by linarith)] at t2
        linarith
      · push Not at hd
        rw [fc_tm_neg (by linarith) hd] at t2
        linarith
    left
    intro e he
    have hle := hp e (hmemT e he) (fun h => hrE (h ▸ he))
    linarith
  · exact absurd (lc_next_inj hC hrT hr''T (h1.trans h2.symm)) hne.symm
  · exact absurd (h1.symm.trans h2) hne.symm
  · -- `r'' → r' → r` clockwise
    have hobs := (sec_singleton_nonmovable_iff hTv hTsec hr''T hr'T h2 hcl').1 hnm
    rw [h1] at hobs
    have hlt : cw (center T) r'' r' < Real.pi := by
      by_contra hge
      push Not at hge
      have hp := lc_next_le hT2 hr''T
      rw [h2] at hp
      exact lc_halfdisk_false hTv hTsec hr''T hr'T hp hge
    have m1 := fc_cw_mem (center T) r'' r'
    have m2 := fc_cw_mem (center T) r'' r
    have tq := fc_cw_trans (center T) r'' r' (antipode S r'')
    rw [hanti, fc_tm_nonneg (by linarith) (by linarith)] at tq
    have tr := fc_cw_trans (center T) r'' r' r
    rw [fc_tm_nonneg (by linarith) (by linarith)] at tr
    have hp := lc_next_le hT2 hr'T
    rw [h1] at hp
    have hq0 : 0 < cw (center T) r' (antipode S r'') := by rw [tq]; linarith
    have hqr : cw (center T) r' (antipode S r'') < cw (center T) r' r := by rw [tq, tr]; linarith
    right
    intro e he
    have heT := hmemT e he
    have mz := fc_cw_mem (center T) r' r
    have t1 := fc_cw_trans (center T) r' (antipode S r'') r
    rw [fc_tm_nonneg (by linarith) (by linarith)] at t1
    by_cases her : e = r'
    · subst her
      have t2 := fc_cw_trans (center T) e (antipode S r'') e
      rw [fc_cw_self, zero_sub, fc_tm_neg (by linarith) (by linarith)] at t2
      linarith
    · have hle := hp e heT her
      have hlt' : cw (center T) r' r < cw (center T) r' e := by
        rcases hle.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hrE
          have htr := fc_cw_trans (center T) r' r e
          rw [h, sub_self, fc_tm_nonneg le_rfl Real.two_pi_pos] at htr
          rw [fc_inj hC hrT heT htr]
          exact he
      have me := fc_cw_mem (center T) r' e
      have t2 := fc_cw_trans (center T) r' (antipode S r'') e
      rw [fc_tm_nonneg (by linarith) (by linarith)] at t2
      linarith

/-- Proof of Proposition 4.1.20 (pp. 30-31): the finish set of a Valid and Ready set is a
relocation of `I(S)` (in the locked Uni-aperiodic case the antipode of `r''` is reachable by the
single internal point; in the Bi-aperiodic case `R'` is a relocation). The proof needs only
`IsValid S`: no size bound and no Ready hypothesis. -/
theorem finishSet_reloc_of_valid {S : Finset P} (hS : IsValid S) :
    IsRelocation S (finishSet S) := by
  have hT := std_tentative_reloc hS
  unfold finishSet
  dsimp only
  split_ifs with hc hU hq hb
  · exact lc_uni_override hS hT hc.2.1 hU (Classical.choose_spec hq.exists)
  · exact hT
  · exact (Classical.choose_spec hb.exists).1
  · exact hT
  · exact hT

/-- Proposition 4.1.20 (pp. 30-31) for `n > 5`, Valid and Ready sets: an instance of the
size-independent `finishSet_reloc_of_valid`. -/
theorem lc_finishSet_reloc {S : Finset P} (hn : 5 < S.card) (hS : IsValid S) (hR : IsReady S) :
    IsRelocation S (finishSet S) :=
  finishSet_reloc_of_valid hS

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
