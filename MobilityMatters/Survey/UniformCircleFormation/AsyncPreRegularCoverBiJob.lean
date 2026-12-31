module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMasPar

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the cautious job of a Biangular set (Thm 5.2.19)

Source: [Flocchini2017Uniform] (arXiv version), Move All to SEC / selectC p. 35, walkers p. 29,
Thm 5.2.19 pp. 45-46. Subtask of #1128 (#1108, Thm 5.2.19).

`bi_job_cases` sorts the selected cautious job of a Biangular set (`ucfClass S = 1`, `n > 5`, not
Co-radial) into the cases of the proof of Thm 5.2.19: the walkers branch moves nobody (a Biangular
set, and its footprint set, have one analogy class, so `walkersOnSEC (footSet S) = ∅`); otherwise
the move goes to `SEC` and either (a) two points on `SEC` are not strongly analogous, (b) the points
on `SEC` lie in one strong class `strongClass S e` that holds the moving set (`extClass` branch of
`selectC`), or (c) the points on `SEC` form a whole strong class and the moving set is `S`
(`pickClass` with the single analogy class).

| Source | Lean name | Status |
| --- | --- | --- |
| walkers p. 29 (period 2: alternating angles, one analogy class) | `bj_mu`, `bj_num` | PROVED |
| walkers p. 29 (footprint set of a Biangular set has no walkers) | `bj_walker_empty` | PROVED |
| Thm 5.2.19 case split, selectC p. 35, walkers p. 29 | `bi_job_cases` | PROVED |

Proof: on the walkers branch, `footSet S` has the angle sequences of `S` (`pcd_alpha`), hence
period 2; a sequence with exactly two distinct cyclic shifts satisfies `A.rotate 2 = A` with `n`
even, so `A.reverse = A.rotate 1` and every point has the same `μ`, so `numClasses ≤ 1` and
`walkersOnSEC = ∅`. On the Move-All-to-SEC branch `IsDoubleBiangular` fails (period 2 ≠ 4);
`extClass (strongClass S) S = some C` gives case (b); otherwise either case (a), or all points on
`SEC` lie in `strongClass S e`, which (as `extClass` failed) lies on `SEC`, and `pickClass` (one
analogy class) is `∅` (case (b)) or `S` (case (c)). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers: a period-2 angle sequence alternates, so all points are analogous -/

/-- A period-2 angle sequence depends only on the parity of its index: the j-th entry equals the (j mod 2)-th entry. Thin application of `dup_mas_par` (Shared/DupMasPar.lean, cleanup #6676). -/
theorem bj_par {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length) {j : ℕ}
    (hj : j < A.length) : A[j]? = A[j % 2]? := dup_mas_par h2 hl hj

/-- For an even-length period-2 sequence, the reverse is the rotation by one (reversal of an alternating sequence shifts it by one position). Thin application of `dup_mas_rev` (Shared/DupMasPar.lean, cleanup #6676). -/
theorem bj_rev {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length)
    (hev : A.length % 2 = 0) : A.reverse = A.rotate 1 := dup_mas_rev h2 hl hev

/-- For a non-co-radial Biangular set (period 2), every point has the same mu (the lexicographically smaller of alpha and beta), so all points in S are analogous. -/
theorem bj_mu {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 2)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) : mu S y = mu S x := by
  have hlen : (alphaSeq S x).length = S.card := List.length_ofFn
  have hmem : ∀ i, (alphaSeq S x).rotate i ∈ S.image (alphaSeq S) := fun i => by
    rw [← p4s_alpha_rot hC hx i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hx i)
  have hp' : (S.image (alphaSeq S)).card = 2 := hp
  have h1 : (alphaSeq S x).rotate 1 ≠ alphaSeq S x := by
    intro h
    have hs : S.image (alphaSeq S) ⊆ {alphaSeq S x} := by
      intro L hL
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨i, -, rfl⟩ := p4s_seq_surj hC hx hz
      rw [p4s_alpha_rot hC hx i, p4s_rot_mod h i, Nat.mod_one, List.rotate_zero]
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card hs
    rw [hp', Finset.card_singleton] at this
    omega
  have h2 : (alphaSeq S x).rotate 2 = alphaSeq S x := by
    have hm2 := hmem 2
    have hs : S.image (alphaSeq S) = {alphaSeq S x, (alphaSeq S x).rotate 1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro L hL
        rw [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl
        · simpa using hmem 0
        · exact hmem 1
      · rw [Finset.card_pair h1.symm, hp']
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with h | h
    · exact h
    · exact absurd (by simpa using p4s_rot_cancel (by norm_num : 1 ≤ 2) h.symm) h1
  have hev : S.card % 2 = 0 := by
    have e : (alphaSeq S x).rotate S.card = alphaSeq S x := by
      rw [← hlen, List.rotate_length]
    rw [p4s_rot_mod h2 S.card] at e
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h
    · exact h
    · rw [h] at e; exact absurd e h1
  have hrev := bj_rev h2 (by omega) (by omega)
  obtain ⟨i, -, rfl⟩ := p4s_seq_surj hC hx hy
  unfold mu betaSeq
  rw [p4s_alpha_rot hC hx i, p4s_rot_mod h2 i]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0 <;> rw [h0]
  · rw [List.rotate_zero]
  · rw [← hrev, List.reverse_reverse]
    exact min_comm _ _

/-- A non-co-radial Biangular set has at most one analogy class. -/
theorem bj_num {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 2) :
    numClasses S ≤ 1 := by
  unfold numClasses
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  exact bj_mu h5 hC hp hy hx

/-- Walkers p. 29: the footprint set of a Biangular set is Biangular (`pcd_alpha`), so it has one
analogy class and no walkers (pattern of `eqc_walker_empty`). -/
theorem bj_walker_empty {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hc : center S ∉ S) (hB : IsBiangular S) : stdWalker S = ∅ := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  set c := center S
  set R := radius S
  obtain ⟨hcT, hRT⟩ := eqc_foot_sed hS hc
  have hRpos : 0 < R := pcd_radius_pos hS hc
  have hne : ∀ x ∈ S, x ≠ c := fun x hx h => hc (h ▸ hx)
  have hray : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ foot S x - c = k • (x - c) := by
    intro x hx
    exact ⟨R / dist x c, div_pos hRpos (dist_pos.2 (hne x hx)),
      by unfold foot; rw [add_sub_cancel_left]⟩
  have hinj : Set.InjOn (foot S) S := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨k, hk, hkx⟩ := hray x hx
    obtain ⟨l, hl, hly⟩ := hray y hy
    have hkl : k • (x - c) = l • (y - c) := by rw [← hkx, ← hly, hxy]
    have e : x - c = (l / k) • (y - c) := by
      calc x - c = k⁻¹ • (k • (x - c)) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        _ = (l / k) • (y - c) := by rw [hkl, smul_smul, div_eq_inv_mul]
    exact hC ⟨x, hx, y, hy, hne',
      by rw [e]; exact SameRay.sameRay_pos_smul_left _ (div_pos hl hk)⟩
  have hCT : ¬ IsCoRadial (footSet S) := by
    rintro ⟨x', hx', y', hy', hne'', hsr⟩
    rw [hcT] at hsr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hn : ‖foot S x - c‖ = ‖foot S y - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, eqc_foot_dist (hne x hx) hRpos.le,
        eqc_foot_dist (hne y hy) hRpos.le]
    exact hne'' (sub_left_inj.1 (hsr.eq_of_norm_eq hn))
  have halpha : ∀ x ∈ S, alphaSeq (footSet S) (foot S x) = alphaSeq S x := fun x hx =>
    pcd_alpha rfl hinj hcT hCT hray hx
  have himg : (footSet S).image (alphaSeq (footSet S)) = S.image (alphaSeq S) := by
    ext L
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨x, hx, (halpha x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨foot S x, Finset.mem_image_of_mem _ hx, halpha x hx⟩
  have hcard : (footSet S).card = S.card := Finset.card_image_of_injOn hinj
  have hper : period (footSet S) = 2 := by
    unfold period
    rw [himg]
    exact hB
  have hnum : numClasses (footSet S) ≤ 1 := bj_num (by omega) hCT hper
  unfold stdWalker walkersOnSEC
  rw [ite_eq_left hnum]
  simp

theorem bj_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (dir = false ∧ M = stdWalker S) ∨ (dir = true ∧ M = selectC S) := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> simp_all

theorem bj_pick {S : Finset P} (Q : Finset P → Prop)
    (hall : ∀ x ∈ S, ∀ y ∈ S, mu S y = mu S x) :
    pickClass S Q = ∅ ∨ pickClass S Q = S := by
  rcases pjc_pick S Q with h | ⟨z, hz, h⟩
  · exact Or.inl h
  · right
    rw [h]
    unfold analogyClass
    exact Finset.filter_true_of_mem fun y hy => hall z hz y hy

/-- The cautious job of a Biangular set: no movers on the walkers branch, otherwise a move to
`SEC` in case (a) two non-strongly-analogous points on `SEC`, (b) the points on `SEC` inside one
strong class containing the movers, or (c) the points on `SEC` forming a whole strong class, with
moving set `S`. -/
theorem bi_job_cases {S M : Finset P} {dir : Bool} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (dir = false ∧ M = ∅) ∨
    (dir = true ∧ M ⊆ S ∧
      ∃ x ∈ S, ∃ y ∈ S, OnSEC S x ∧ OnSEC S y ∧ alphaSeq S x ≠ alphaSeq S y) ∨
    (dir = true ∧ ∃ e ∈ S, OnSEC S e ∧ extPts S ⊆ strongClass S e ∧ M ⊆ strongClass S e) ∨
    (dir = true ∧ M = S ∧ ∃ e ∈ S, OnSEC S e ∧ extPts S = strongClass S e) := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hB : IsBiangular S := by
    unfold ucfClass at h1
    by_cases a : IsEquiangular S
    · rw [ite_eq_left a] at h1; exact absurd h1 (by norm_num)
    · rw [ite_eq_right a] at h1
      by_cases b : IsBiangular S
      · exact b
      · rw [ite_eq_right b] at h1
        split_ifs at h1 <;> omega
  have hDB : ¬ IsDoubleBiangular S := fun h => by
    have h4 := h.2.1
    unfold IsBiangular at hB
    omega
  obtain ⟨hcen, -⟩ := pcd_job hjob
  rcases bj_job hjob with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, bj_walker_empty h5 hC hcen hB⟩
  · right
    cases hE : extClass (strongClass S) S with
    | some C =>
      have hM : selectC S = C := by simp only [selectC, ite_eq_left hB, ite_eq_right hDB, hE]
      unfold extClass at hE
      split_ifs at hE with hx
      obtain ⟨⟨e, he, hCe⟩, hsub, -⟩ := Classical.choose_spec hx
      have hCC : C = Classical.choose hx := (Option.some.inj hE).symm
      right; left
      refine ⟨rfl, e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2, ?_, ?_⟩
      · rw [← hCe]; exact hsub
      · intro z hz
        rw [hM, hCC, hCe] at hz
        exact hz
    | none =>
      have hall : ∀ x ∈ S, ∀ y ∈ S, mu S y = mu S x := fun x hx y hy =>
        bj_mu h5 hC hB hx hy
      have hM : selectC S = ∅ ∨ selectC S = S := by
        simp only [selectC, ite_eq_left hB, ite_eq_right hDB, hE]
        exact bj_pick _ hall
      have hMS : selectC S ⊆ S := by
        rcases hM with h0 | h0 <;> rw [h0]
        · exact Finset.empty_subset _
      by_cases hdiff : ∃ x ∈ S, ∃ y ∈ S, OnSEC S x ∧ OnSEC S y ∧ alphaSeq S x ≠ alphaSeq S y
      · exact Or.inl ⟨rfl, hMS, hdiff⟩
      · push Not at hdiff
        obtain ⟨e, he, heS⟩ := eqc_sec_pt hS
        have hext : extPts S ⊆ strongClass S e := by
          intro y hy
          obtain ⟨hyS, hyO⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2 ⟨hyS, hdiff y hyS e he hyO heS⟩
        have hcls : strongClass S e ⊆ extPts S := by
          intro y hy
          by_contra hny
          unfold extClass at hE
          split_ifs at hE with hx
          apply hx
          refine ⟨strongClass S e, ⟨e, Finset.mem_filter.2 ⟨he, heS⟩, rfl⟩, hext, y, hy, ?_⟩
          exact fun h => hny (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, h⟩)
        rcases hM with h0 | h0
        · exact Or.inr (Or.inl ⟨rfl, e, he, heS, hext, by rw [h0]; exact Finset.empty_subset _⟩)
        · exact Or.inr (Or.inr ⟨rfl, h0, e, he, heS, Finset.Subset.antisymm hext hcls⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
