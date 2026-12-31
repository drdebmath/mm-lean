module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEntry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMasPar

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the start of Move All to SEC

Source: [Flocchini2017Uniform] (arXiv version), p. 35 (Move All to SEC), p. 36 (Valid and Waiting),
§3 (angle sequences). Subtask of #1268.

| Source | Lean name | Status |
| --- | --- | --- |
| §3, period 2: alternating angles, one analogy class (any `n ≥ 2`) | `mas_mu` | PROVED |
| p. 35, analogy class / `pickClass` of Move All to SEC under Waiting | `mas_class`, `mas_pick` | PROVED |
| p. 35, footprints of a Biangular set: one analogy class | `mas_foot_num` | PROVED |
| p. 35-36, Move All to SEC from Valid and Waiting | `moveAll_start_job` | PROVED |

Proof: (1) unfold `cautiousJob`: Valid excludes Half-disk and Co-radial, Waiting excludes points
inside `SED/3`, `hFL` excludes the off-finish-line branch of a Ready set, and `hsub` excludes the
walkers branch. (2)-(3) by the branch of `selectC`: in the Double-biangular and `pickClass` branches
the class is an analogy class holding an internal point (`cj_extClass_spec`; for `pickClass` a class
with a point off `SEC` of minimal size exists as `intPts I` is nonempty), so Waiting (one `μ` on the
internal points) puts every internal point in it. In the Biangular branch the class is a strong class
holding an internal point, and `footSet I` (a radial image, `radial_alphaSeq`) has period 2, hence
one analogy class (`mas_mu`: a sequence with two cyclic shifts has `A.rotate 2 = A`, even length,
and `A.reverse = A.rotate 1`; the proof of `bj_mu` (#1128) without its `n > 5` bound).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A real list invariant under `rotate 2` (length at least 2) has period 2: at every index `j` inside the list, `A[j]? = A[j % 2]?`. Thin application of `dup_mas_par` (Shared/DupMasPar.lean, cleanup #6676). -/
theorem mas_par {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length) {j : ℕ}
    (hj : j < A.length) : A[j]? = A[j % 2]? := dup_mas_par h2 hl hj

/-- A real list of even length at least 2 invariant under `rotate 2` is its own reverse up to one cyclic shift: `A.reverse = A.rotate 1`. Thin application of `dup_mas_rev` (Shared/DupMasPar.lean, cleanup #6676). -/
theorem mas_rev {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length)
    (hev : A.length % 2 = 0) : A.reverse = A.rotate 1 := dup_mas_rev h2 hl hev

open Classical in
/-- A set of period 2 has a single angle sequence `μ` (§3: the two kinds of points have mutually
reverse clockwise sequences). -/
theorem mas_mu {S : Finset P} (h2c : 2 ≤ S.card) (hC : ¬ IsCoRadial S) (hp : period S = 2)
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
  have hrev := mas_rev h2 (by omega) (by omega)
  obtain ⟨i, -, rfl⟩ := p4s_seq_surj hC hx hy
  unfold mu betaSeq
  rw [p4s_alpha_rot hC hx i, p4s_rot_mod h2 i]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0 <;> rw [h0]
  · rw [List.rotate_zero]
  · rw [← hrev, List.reverse_reverse]
    exact min_comm _ _

open Classical in
/-- Under Waiting, a class cut out by one value of `μ` and holding an internal point holds every
internal point. -/
theorem mas_class {I C : Finset P} {m : List ℝ} (hW : IsWaiting I)
    (hC : C = I.filter fun z => mu I z = m) {y : P} (hy : y ∈ C) (hyo : ¬ OnSEC I y) :
    (intPts I ∩ C).Nonempty ∧ intPts I ⊆ C := by
  subst hC
  obtain ⟨hyI, hym⟩ := Finset.mem_filter.1 hy
  have hyi : y ∈ intPts I := Finset.mem_filter.2 ⟨hyI, hyo⟩
  refine ⟨⟨y, Finset.mem_inter.2 ⟨hyi, hy⟩⟩, fun x hx => ?_⟩
  exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (hW.2 x hx y hyi).trans hym⟩

open Classical in
/-- The `pickClass` branch of `selectC` under Waiting. -/
theorem mas_pick {I : Finset P} {Q : Finset P → Prop} (hW : IsWaiting I)
    (hQ : ∀ C, Q C → ∃ y ∈ C, ¬ OnSEC I y)
    (hex : ∃ x ∈ I, Q (analogyClass I x)) :
    (intPts I ∩ pickClass I Q).Nonempty ∧ intPts I ⊆ pickClass I Q := by
  obtain ⟨x0, hx0, hq0⟩ := hex
  have hne : (I.filter fun x => Q (analogyClass I x)).Nonempty :=
    ⟨x0, Finset.mem_filter.2 ⟨hx0, hq0⟩⟩
  unfold pickClass
  rw [dite_eq_left hne]
  obtain ⟨x1, hx1, hm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image (mu I)))
  obtain ⟨y, hy, hyo⟩ := hQ _ (Finset.mem_filter.1 hx1).2
  obtain ⟨hyI, hym⟩ := Finset.mem_filter.1 hy
  exact mas_class hW rfl (Finset.mem_filter.2 ⟨hyI, hym.trans hm⟩) hyo

open Classical in
/-- The footprint set of a Valid Biangular set has a single analogy class. -/
theorem mas_foot_num {I : Finset P} (hV : IsValid I) (hB : IsBiangular I) :
    numClasses (footSet I) = 1 := by
  have hr := ft_radius_pos hV
  have hIn : I.Nonempty := Finset.card_pos.1 (by have := hV.1; omega)
  set c := center I
  have hne : ∀ x ∈ I, x ≠ c := fun x hx => ft_ne_center hV hx
  have hon : ∀ t ∈ footSet I, OnSEC I t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact ft_foot_onSEC hr.le (hne x hx)
  have hE : extPts I ⊆ footSet I := by
    intro e he
    obtain ⟨heS, heo⟩ := fc_ext_mem he
    refine Finset.mem_image.2 ⟨e, heS, ?_⟩
    have h1 : dist e (center I) = radius I := heo
    unfold foot
    rw [h1, div_self hr.ne', one_smul]; abel
  have hcT : center (footSet I) = center I := (ft_center_radius hIn hE hon).1
  have hFV := std_footSet_valid hV
  have hCT : ¬ IsCoRadial (footSet I) := hFV.1.2.1
  have hray : ∀ x ∈ I, ∃ k : ℝ, 0 < k ∧ foot I x - c = k • (x - c) := by
    intro x hx
    exact ⟨radius I / dist x c, div_pos hr (dist_pos.2 (hne x hx)),
      by unfold foot; rw [add_sub_cancel_left]⟩
  have hinj : Set.InjOn (foot I) I := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨k, hk, hkx⟩ := hray x hx
    obtain ⟨l, hl, hly⟩ := hray y hy
    have hkl : k • (x - c) = l • (y - c) := by rw [← hkx, ← hly, hxy]
    have e : x - c = (l / k) • (y - c) := by
      calc x - c = k⁻¹ • (k • (x - c)) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        _ = (l / k) • (y - c) := by rw [hkl, smul_smul, div_eq_inv_mul]
    exact hV.2.1 ⟨x, hx, y, hy, hne',
      by rw [e]; exact SameRay.sameRay_pos_smul_left _ (div_pos hl hk)⟩
  have halpha : ∀ x ∈ I, alphaSeq (footSet I) (foot I x) = alphaSeq I x :=
    radial_alphaSeq hcT hV.2.1 hCT (by have := hV.1; omega) rfl hinj hray
  have himg : (footSet I).image (alphaSeq (footSet I)) = I.image (alphaSeq I) := by
    ext L
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨x, hx, (halpha x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨foot I x, Finset.mem_image_of_mem _ hx, halpha x hx⟩
  have hper : period (footSet I) = 2 := by
    unfold period
    rw [himg]
    exact hB
  have h2 : 2 ≤ (footSet I).card := by have := hFV.1.1; omega
  have hle : numClasses (footSet I) ≤ 1 := by
    unfold numClasses
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact mas_mu h2 hCT hper hy hx
  have hpos : 0 < numClasses (footSet I) :=
    Finset.card_pos.2 ((hIn.image (foot I)).image _)
  omega

open Classical in
/-- The class of Move All to SEC of a Valid and Waiting set with an internal point (p. 35). -/
theorem mas_select {I : Finset P} (hV : IsValid I) (hW : IsWaiting I) (hint : (intPts I).Nonempty) :
    (intPts I ∩ selectC I).Nonempty ∧ (intPts I ⊆ selectC I ∨ numClasses (footSet I) = 1) := by
  unfold selectC
  rcases hb : (if IsBiangular I then extClass (strongClass I) I else none) with _ | C
  · rcases hd : (if IsDoubleBiangular I then extClass (analogyClass I) I else none) with _ | D
    · dsimp only
      obtain ⟨x0, hx0⟩ := hint
      obtain ⟨hx0I, hx0o⟩ := Finset.mem_filter.1 hx0
      have hT : (I.filter fun z => ∃ y ∈ analogyClass I z, ¬ OnSEC I y).Nonempty :=
        ⟨x0, Finset.mem_filter.2 ⟨hx0I, x0, Finset.mem_filter.2 ⟨hx0I, rfl⟩, hx0o⟩⟩
      obtain ⟨z0, hz0, hmin⟩ := Finset.exists_min_image _ (fun z => (analogyClass I z).card) hT
      obtain ⟨hz0I, hz0y⟩ := Finset.mem_filter.1 hz0
      have h := mas_pick (Q := fun C => (∃ y ∈ C, ¬ OnSEC I y) ∧
          ∀ z ∈ I, (∃ y ∈ analogyClass I z, ¬ OnSEC I y) → C.card ≤ (analogyClass I z).card)
        hW (fun C hC => hC.1)
        ⟨z0, hz0I, hz0y, fun z hz hzy => hmin z (Finset.mem_filter.2 ⟨hz, hzy⟩)⟩
      exact ⟨h.1, Or.inl h.2⟩
    · dsimp only
      split_ifs at hd with hdb
      obtain ⟨⟨e, -, he⟩, -, y, hy, hyo⟩ := cj_extClass_spec hd
      have h := mas_class (m := mu I e) hW (by rw [he]; rfl) hy hyo
      exact ⟨h.1, Or.inl h.2⟩
  · dsimp only
    split_ifs at hb with hbi
    obtain ⟨⟨e, -, he⟩, -, y, hy, hyo⟩ := cj_extClass_spec hb
    have hyI : y ∈ I := by rw [he] at hy; exact (Finset.mem_filter.1 hy).1
    exact ⟨⟨y, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hyI, hyo⟩, hy⟩⟩,
      Or.inr (mas_foot_num hV hbi)⟩


/-- Start of Move All to SEC (Lemma 5.3.9): in a Valid and Waiting configuration (internal robots
on their finish lines if it is also Ready) with an internal robot that is not a walker, the
algorithm runs Move All to SEC on `selectC`, which holds an internal robot; either it holds every
internal robot, or the footprint set has a single analogy class (Biangular case, p. 35). -/
theorem moveAll_start_job {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {I : Finset P} (hcard : I.card = n) (hV : IsValid I)
    (hW : IsWaiting I) (hFL : IsReady I → ∀ x ∈ intPts I, OnFinishLine Fs I x)
    (hsub : ¬ intPts I ⊆ W I) (hNR : ¬ IsRegular I) (hNP : ¬ IsPreRegular I)
    (hNC : ¬ IsCentral I) :
    cautiousJob W Fs I = some (true, selectC I) ∧ (intPts I ∩ selectC I).Nonempty ∧
      (intPts I ⊆ selectC I ∨ numClasses (footSet I) = 1) := by
  -- the team size and the rules are not needed for this purely geometric step
  have _ : 5 ≤ n ∧ RulesOk W Fs n ∧ I.card = n := ⟨hn, hR, hcard⟩
  have hNH : ¬ IsHalfDisk I := hV.2.2.1
  have hNCo : ¬ IsCoRadial I := hV.2.1
  have hno3 : ¬ ∃ x ∈ I, InInt3 I x := fun ⟨x, hx, h⟩ => hW.1 x hx h
  have hint : (intPts I).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hsub
    rw [h]
    exact Finset.empty_subset _
  refine ⟨?_, mas_select hV hW hint⟩
  unfold cautiousJob
  dsimp only
  rw [ite_eq_right hNR, ite_eq_right hNP, ite_eq_right hNC, ite_eq_right hNH, ite_eq_right hNCo]
  by_cases hRd : IsValid I ∧ IsReady I
  · have hfl : ¬ ∃ x ∈ intPts I, ¬ OnFinishLine Fs I x :=
      fun ⟨x, hx, h⟩ => h (hFL hRd.2 x hx)
    rw [ite_eq_left hRd, ite_eq_right hno3, ite_eq_right hfl, ite_eq_right hsub,
      ite_eq_right hno3]
  · rw [ite_eq_right hRd, ite_eq_left ⟨hV, hW⟩, ite_eq_right hsub, ite_eq_right hno3]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
