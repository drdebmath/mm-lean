module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinalWalkers

@[expose] public section

/-!
# Five robots in ASYNC: walkers on SEC/3 keep SED(A)

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75).

The antipodal pair is the walker class (`five_sym_final_walkers`); it is movable, since the three
satisfied points are three vertices of the regular pentagon target and keep the disk
(`fsm_movable`). Moving the pair radially to `SEC/3` therefore keeps `SED(A)` and leaves the three
satisfied points external (`movable_class_radial_geometry`).

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_sym_final_middle` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The antipodal pair of `A` is a movable analogy class: it is the class of `A` and removing it
keeps `SED(A)`, because the three satisfied points are three vertices of the regular pentagon
`target(A)` whose centre is `center A`. -/
theorem fsm_movable {A : Finset P} (hA5 : A.card = 5) (hA : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) {v : P} (hvA : IsAxis A v)
    (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    IsMovable A (antipodalPts A) := by
  have hr := ft_radius_pos hA
  have hC := hA.2.1
  have hH := hA.2.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  set c := center A with hc
  set r := radius A with hrr
  have hfoot : ∀ x ∈ A, foot A x = x := fun x hx => mlg_foot_self hr (hon x hx)
  have hfs : footSet A = A := by
    show A.image (foot A) = A
    rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  have hnA : ∀ x ∈ A, ‖x - c‖ = r := fun x hx => (dist_eq_norm x c).symm.trans (hon x hx)
  obtain ⟨a, ha, b, hb, hab, hbe, hAP⟩ := wop_pair hA hon hpair
  have hsub : antipodalPts A ⊆ A := Finset.filter_subset _ _
  have haP : a ∈ antipodalPts A := by rw [hAP]; exact Finset.mem_insert_self a {b}
  have hbP : b ∈ antipodalPts A := by
    rw [hAP]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hnotP : ∀ x, x ≠ a → x ≠ b → x ∉ antipodalPts A := by
    intro x hxa hxb h
    rw [hAP, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hxa h
    · exact hxb h
  have hantiMem : ∀ y ∈ A, antipode A y ∈ A → y ∈ antipodalPts A := by
    intro y hy h
    refine Finset.mem_filter.2 ⟨hy, antipode A y, h, hon y hy, hon _ h, ?_⟩
    unfold antipode; abel
  have hba : antipode A a = b := by rw [hbe]; rfl
  have hab' : antipode A b = a := by rw [hbe]; unfold antipode; abel
  -- not consecutive
  have hnc : ∀ x ∈ A, cwNext A x ≠ antipode A x := by
    intro x hx h
    have hne' : (A.erase x).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hx]; omega)
    have h1 := mlg_gap_lt_pi hC hH hx hne'
    rw [h, show antipode A x = c - (x - c) from rfl,
      mht_cw_pi (fc_sec_ne hr (hon x hx))] at h1
    exact lt_irrefl _ h1
  -- the clockwise sequence from `a`
  set s : ℕ → P := cwSeq A a with hs
  have hsmem : ∀ i, s i ∈ A := fun i => fc_seq_mem ha i
  have hsucc : ∀ i, cwNext A (s i) = s (i + 1) := fun i => (fc_seq_succ A a i).symm
  have hs5 : s 5 = a := by
    have := lcl_seq_mul hC ha 1
    rw [hA5] at this
    exact this
  have hsinj : ∀ i j, i < 5 → j < 5 → s i = s j → i = j := by
    intro i j hi hj h
    have h1 := fc_seq_rank hC ha i (by omega)
    rw [show cwSeq A a i = s i from rfl, h, show s j = cwSeq A a j from rfl,
      fc_seq_rank hC ha j (by omega)] at h1
    exact h1.symm
  have hs0 : s 0 = a := rfl
  obtain ⟨ib, hib, hsb⟩ := mlg_seq_surj hC ha hb
  rw [hA5] at hib
  have hib1 : ib ≠ 1 := by
    rintro rfl
    apply hnc a ha
    rw [hba, ← hsb]
    exact hsucc 0
  have hib4 : ib ≠ 4 := by
    rintro rfl
    apply hnc b hb
    rw [hab', ← hsb]
    show cwNext A (s 4) = a
    rw [hsucc 4, hs5]
  have hib0 : ib ≠ 0 := by
    rintro rfl
    exact hab hsb
  have hsb' : s ib = b := hsb
  -- the target map
  have hnsa : ¬ Satisfied A a := fun h => (hsat a ha).1 h haP
  have hex : ∃ τ, IsTargetMap A τ := by
    by_contra hex
    apply hnsa
    show foot A a = target A a
    rw [hfoot a ha]
    unfold target
    rw [dite_eq_right hex]
  have htgt : ∀ x, target A x = Classical.choose hex x := fun x => by
    unfold target; rw [dite_eq_left hex]
  obtain ⟨σ, φ, τ', hσ, hσfix, hτ, hcomp, -⟩ := Classical.choose_spec hex
  have hσid : ∀ x ∈ A, σ x = x := fun x hx => hσfix x (Finset.mem_filter.2 ⟨hx, hon x hx⟩)
  have hT : primeSet A = A := by
    apply Finset.coe_injective
    rw [← hσ.1.image_eq]
    exact (Set.image_congr (g := id) (fun x hx => hσid x hx)).trans (Set.image_id _)
  set Tg := (Finset.range 5).image (polyVertex c r φ 5) with hTg
  have hτA : IsOrderIso A Tg τ' := by
    have h := hτ
    rw [hT, hA5] at h
    exact h
  have hg : IsOrderIso A Tg (target A) :=
    mlg_iso_congr hτA (fun x hx => by rw [htgt x, hcomp x hx, hσid x hx])
  have hTgc := acc_poly_center c hr φ (n := 5) (by norm_num)
  have hnT : ∀ t ∈ Tg, ‖t - c‖ = r := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact acc_poly_norm c hr.le φ 5 j
  have hfix : ∀ x ∈ A, x ≠ a → x ≠ b → target A x = x := by
    intro x hx hxa hxb
    have h := (hsat x hx).2 (hnotP x hxa hxb)
    rw [← h, hfoot x hx]
  obtain ⟨m, hm, hma⟩ : ∃ m < 5, polyVertex c r φ 5 m = target A a := by
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 (hg.1.mapsTo ha)
    exact ⟨m, Finset.mem_range.1 hm, e⟩
  have hts : ∀ i < 5, target A (s i) = polyVertex c r φ 5 ((m + 5 - i) % 5) := by
    intro i hi
    rw [show s i = cwSeq A a i from rfl, mlg_seq_iso hg ha i, ← hma]
    exact rgc_poly_seq c hr φ (by norm_num) hm hi
  have hV : ∀ i j, i % 5 = j % 5 → polyVertex c r φ 5 i = polyVertex c r φ 5 j := by
    intro i j h
    rw [polyVertex_mod c r φ (n := 5) (by norm_num) i,
      polyVertex_mod c r φ (n := 5) (by norm_num) j, h]
  have hsne : ∀ i j, i < 5 → j < 5 → i ≠ j → s i ≠ s j :=
    fun i j hi hj hij h => hij (hsinj i j hi hj h)
  have hsfix : ∀ i < 5, i ≠ 0 → i ≠ ib → target A (s i) = s i := by
    intro i hi h0 hb'
    refine hfix _ (hsmem i) ?_ ?_
    · rw [← hs0]; exact hsne i 0 hi (by norm_num) h0
    · rw [← hsb']; exact hsne i ib hi hib hb'
  have hcos : 0 < 2 * Real.cos (Real.pi / 5) := by
    have := Real.cos_pos_of_mem_Ioo (x := Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hdA : ∀ x ∈ A \ antipodalPts A, dist x c ≤ r :=
    fun x hx => (hon x (Finset.mem_sdiff.1 hx).1).le
  have hmemR : ∀ i < 5, i ≠ 0 → i ≠ ib → s i ∈ A \ antipodalPts A := by
    intro i hi h0 hb'
    refine Finset.mem_sdiff.2 ⟨hsmem i, hnotP _ ?_ ?_⟩
    · rw [← hs0]; exact hsne i 0 hi (by norm_num) h0
    · rw [← hsb']; exact hsne i ib hi hib hb'
  have hpt : ∀ i < 5, i ≠ 0 → i ≠ ib → ∀ k, (m + 5 - i) % 5 = k % 5 →
      s i = polyVertex c r φ 5 k := by
    intro i hi h0 hb' k hk
    rw [← hsfix i hi h0 hb', hts i hi]
    exact hV _ _ (by rw [Nat.mod_mod]; exact hk)
  have hreach : ∀ u x w : P, u ∈ A → x ∈ A → w ∈ A → cwNext A u = x → cwNext A x = w →
      u ≠ x → x ≠ w → u ≠ w → target A u = u → target A w = w → Reachable A x (target A x) :=
    fun u x w hu hx hw h1 h2 h3 h4 h5 h6 h7 =>
      fsw_reach hg hTgc.1 hnT hC hu hx hw h1 h2 h3 h4 h5 h6 h7
  have hreach_a : Reachable A a (target A a) := by
    refine hreach (s 4) a (s 1) (hsmem 4) ha (hsmem 1) (by rw [hsucc 4, hs5]) (hsucc 0)
      ?_ ?_ (hsne 4 1 (by norm_num) (by norm_num) (by norm_num))
      (hsfix 4 (by norm_num) (by norm_num) (Ne.symm hib4))
      (hsfix 1 (by norm_num) (by norm_num) (Ne.symm hib1))
    · rw [← hs0]; exact hsne 4 0 (by norm_num) (by norm_num) (by norm_num)
    · rw [← hs0]; exact hsne 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hmain : IsSED (A \ antipodalPts A) c r ∧ Reachable A b (target A b) := by
    have hib23 : ib = 2 ∨ ib = 3 := by omega
    rcases hib23 with rfl | rfl
    · refine ⟨fsw_sed3 hr hdA (hmemR 4 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 3 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 1 (by norm_num) (by norm_num) (by norm_num))
        (hnA _ (hsmem 4)) (hnA _ (hsmem 3)) (hnA _ (hsmem 1)) hcos ?_, ?_⟩
      · rw [hpt 4 (by norm_num) (by norm_num) (by norm_num) (m + 1) (by omega),
          hpt 3 (by norm_num) (by norm_num) (by norm_num) (m + 1 + 1) (by omega),
          hpt 1 (by norm_num) (by norm_num) (by norm_num) (m + 1 + 3) (by omega)]
        exact fsw_poly_id c r φ (m + 1)
      · rw [← hsb']
        exact hreach (s 1) (s 2) (s 3) (hsmem 1) (hsmem 2) (hsmem 3) (hsucc 1) (hsucc 2)
          (hsne 1 2 (by norm_num) (by norm_num) (by norm_num))
          (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
          (hsne 1 3 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 1 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 3 (by norm_num) (by norm_num) (by norm_num))
    · refine ⟨fsw_sed3 hr hdA (hmemR 2 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 1 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 4 (by norm_num) (by norm_num) (by norm_num))
        (hnA _ (hsmem 2)) (hnA _ (hsmem 1)) (hnA _ (hsmem 4)) hcos ?_, ?_⟩
      · rw [hpt 2 (by norm_num) (by norm_num) (by norm_num) (m + 3) (by omega),
          hpt 1 (by norm_num) (by norm_num) (by norm_num) (m + 3 + 1) (by omega),
          hpt 4 (by norm_num) (by norm_num) (by norm_num) (m + 3 + 3) (by omega)]
        exact fsw_poly_id c r φ (m + 3)
      · rw [← hsb']
        exact hreach (s 2) (s 3) (s 4) (hsmem 2) (hsmem 3) (hsmem 4) (hsucc 2) (hsucc 3)
          (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
          (hsne 3 4 (by norm_num) (by norm_num) (by norm_num))
          (hsne 2 4 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 2 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 4 (by norm_num) (by norm_num) (by norm_num))
  -- the axis reflection keeps `μ`
  obtain ⟨hv, hvS⟩ := hvA
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame c (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect c v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hvS]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  have hFmem : ∀ x ∈ A, F.toLocal x ∈ A := fun x hx => by
    rw [← hFS]; exact Finset.mem_image_of_mem _ hx
  have hFanti : ∀ x, antipode A (F.toLocal x) = F.toLocal (antipode A x) := by
    intro x
    have := antipode_frame F hne x
    rwa [hFS] at this
  have hFmu : ∀ x ∈ A, mu A (F.toLocal x) = mu A x := by
    intro x hx
    have hal : alphaSeq A (F.toLocal x) = betaSeq A x := by
      have := alphaSeq_frame F hne hC hx
      rwa [ite_eq_right hdet, hFS] at this
    unfold mu
    rw [show betaSeq A (F.toLocal x) = alphaSeq A x by
      unfold betaSeq; rw [hal]; unfold betaSeq; exact List.reverse_reverse _, hal]
    exact min_comm _ _
  have hmuab : mu A b = mu A a := by
    have hFaP : F.toLocal a ∈ antipodalPts A := by
      apply hantiMem _ (hFmem a ha)
      rw [hFanti, hba]
      exact hFmem b hb
    rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hFaP
    rcases hFaP with h | h
    · exfalso
      have hFb : F.toLocal b = b := by rw [← hba, ← hFanti, h]
      have hinj := frame_injective F
      have hRa : reflect c v a = a := by rw [← hFv]; exact h
      have hfree : ∀ t ∈ (A.erase a).erase b, F.toLocal t ∈ (A.erase a).erase b ∧
          F.toLocal t ≠ t := by
        intro t ht
        have htb := Finset.ne_of_mem_erase ht
        have hta := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
        have htA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
        refine ⟨Finset.mem_erase.2 ⟨fun e => htb (hinj (e.trans hFb.symm)),
          Finset.mem_erase.2 ⟨fun e => hta (hinj (e.trans h.symm)), hFmem t htA⟩⟩, ?_⟩
        intro e
        rw [hFv] at e
        rcases fsw_reflect_fix hvv e hRa (by rw [hnA t htA, hnA a ha]) with e2 | e2
        · exact hta e2
        · exact htb (e2.trans hbe.symm)
      have hinv : ∀ t, F.toLocal (F.toLocal t) = t := fun t => by
        rw [hFv, hFv]; exact ucf_reflect_reflect c v t hvv
      have h3 : ((A.erase a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
          Finset.card_erase_of_mem ha, hA5]
      obtain ⟨x, y, z, hxy, hxz, hyz, hR⟩ := Finset.card_eq_three.1 h3
      have hx : x ∈ (A.erase a).erase b := by rw [hR]; simp
      have hy : y ∈ (A.erase a).erase b := by rw [hR]; simp
      have hz : z ∈ (A.erase a).erase b := by rw [hR]; simp
      have mem3 : ∀ t ∈ (A.erase a).erase b, t = x ∨ t = y ∨ t = z := by
        intro t ht; rw [hR] at ht; simpa using ht
      obtain ⟨hFx, hFx'⟩ := hfree x hx
      obtain ⟨hFy, hFy'⟩ := hfree y hy
      obtain ⟨hFz, hFz'⟩ := hfree z hz
      rcases mem3 _ hFx with e | e | e
      · exact hFx' e
      · have ey : F.toLocal y = x := by rw [← e, hinv]
        rcases mem3 _ hFz with f | f | f
        · exact hyz (hinj (ey.trans f.symm))
        · exact hxz (hinj (e.trans f.symm))
        · exact hFz' f
      · have ez : F.toLocal z = x := by rw [← e, hinv]
        rcases mem3 _ hFy with f | f | f
        · exact hyz (hinj (f.trans ez.symm))
        · exact hFy' f
        · exact hxy (hinj (e.trans f.symm))
    · rw [← h, hFmu a ha]
  -- the analogy class of the pair
  have hcls : analogyClass A a = antipodalPts A := by
    ext y
    simp only [analogyClass, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hmu⟩
      obtain ⟨G, hGA, hGa⟩ := mlg_iso hA hon ha hy hmu.symm
      apply hantiMem y hy
      have := antipode_frame G hne a
      rw [hGA, hGa, hba] at this
      rw [this, ← hGA]
      exact Finset.mem_image_of_mem _ hb
    · intro hy
      have hyA := hsub hy
      rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨hyA, rfl⟩
      · exact ⟨hyA, hmuab⟩
  have hclsx : ∀ x ∈ antipodalPts A, analogyClass A x = antipodalPts A := by
    intro x hx
    have hmx : mu A x = mu A a := by
      have := hx; rw [← hcls] at this; exact (Finset.mem_filter.1 this).2
    rw [← hcls]
    unfold analogyClass
    rw [hmx]
  -- the pair is improvable
  have hmov : IsMovable A (antipodalPts A) := by
    have hne' : (A \ antipodalPts A).Nonempty :=
      ⟨s 1, hmemR 1 (by norm_num) (by norm_num) (Ne.symm hib1)⟩
    obtain ⟨h1, h2⟩ := isSED_unique (isSED_center hne') hmain.1
    refine ⟨⟨a, ha, hcls.symm⟩, fun h => ?_, h1, h2⟩
    rw [h] at hpair; omega
  exact hmov

/-- Flocchini2017Uniform, Thm 5.4.3 (pp. 73–75), the five-robot symmetric final case. Let `A` be a
valid configuration of five robots, all on `SEC(A)`, with an axis of symmetry `v`, whose antipodal
points form a pair (`(antipodalPts A).card = 2`), and in which exactly the points outside that pair
are satisfied. Let `M` be the configuration obtained by moving each robot of the pair to
`antiFoot A` of it and keeping the other three. Then `M` has the same centre and radius as `A`,
its external points (those on `SEC(M)`) are exactly the three satisfied robots `A \ antipodalPts A`,
and its internal points are exactly the moved pair `(antipodalPts A).image (antiFoot A)`. The proof
uses that the pair is a movable class (`fsm_movable`) and `movable_class_radial_geometry`. -/
theorem five_sym_final_middle {A : Finset P} (hA5 : A.card = 5) (hA : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) {v : P} (hvA : IsAxis A v)
    (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    let M := (A \ antipodalPts A) ∪ (antipodalPts A).image (antiFoot A)
    center M = center A ∧ radius M = radius A ∧ extPts M = A \ antipodalPts A ∧
      intPts M = (antipodalPts A).image (antiFoot A) := by
  have hmov := fsm_movable hA5 hA hon hvA hpair hsat
  have hgeo := movable_class_radial_geometry (S := A) (C := antipodalPts A) hA hon hmov
  obtain ⟨-, -, -, hcen, -, -, -, -, -, hint, hext, -⟩ := hgeo
  set M := (A \ antipodalPts A) ∪ (antipodalPts A).image (antiFoot A) with hM
  -- `extPts M = A \ antipodalPts A` is nonempty, so its points fix the radius
  have hapA : antipodalPts A ⊆ A := Finset.filter_subset _ _
  have hne : (A \ antipodalPts A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : (A \ antipodalPts A).card = 0 := by rw [h]; simp
    rw [Finset.card_sdiff_of_subset hapA] at hc
    omega
  obtain ⟨x, hx⟩ := hne
  have hxext : x ∈ extPts M := by rw [hext]; exact hx
  have hsecM : dist x (center M) = radius M := (Finset.mem_filter.1 hxext).2
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  have hsecA : dist x (center A) = radius A := hon x hxA
  have hrad : radius M = radius A := by
    rw [hcen] at hsecM
    rw [hsecM] at hsecA
    exact hsecA
  dsimp only
  exact ⟨hcen, hrad, hext, hint⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
