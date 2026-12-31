module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinalWalkers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishImage
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishReach
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkersSet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots in ASYNC: the ordinary finish lands the pair on its targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_sym_final_finish` | PROVED |
| helper: the target map is an order isomorphism onto a pentagon, reachable by the pair | `fsff_core` | PROVED |

Proof. The walkers of `A` are its antipodal pair (`five_sym_final_walkers`), so `M` is the set
of Lemma 5.3.7 (`walkers_set_ready`): Valid, with `SED(M) = SED(A)`, `E(M) = A \ P` and
`I(M)` the anti-footprints of the pair (`movable_class_radial_geometry`). The target map of `A`
is an order isomorphism onto a regular pentagon fixing the three satisfied points, and each
point of the pair reaches its target (`fsff_core`, the argument of `five_sym_final_walkers`).
Hence the targets of the pair form a relocation `Q` of `I(M)`, and `E(M) ∪ Q = target(A)` is the
regular pentagon, where every point is a midpoint: `Q` is the principal relocation of `M`
(unique, `fr_principalReloc_unique`). The pentagon has one analogy class, so it is neither
Uni- nor Bi-aperiodic and not locked, its class strictly contains `Q`, and
`finishSet5 M = finishSet M = tentativeFinish M = Q`. Finally `(I(M)).image (fiveFinish M)` is
the finish set (`five_finish_image_eq`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The target map of `A` is an order isomorphism onto a regular pentagon of `SEC(A)`, and each
point of the antipodal pair reaches its target (from the proof of `five_sym_final_walkers`). -/
theorem fsff_core {A : Finset P} (hA5 : A.card = 5) (hA : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    ∃ φ : ℝ, IsOrderIso A ((Finset.range 5).image (polyVertex (center A) (radius A) φ 5))
      (target A) ∧ ∀ x ∈ antipodalPts A, Reachable A x (target A x) := by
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
  have hreach_b : Reachable A b (target A b) := by
    have hib23 : ib = 2 ∨ ib = 3 := by omega
    rcases hib23 with rfl | rfl
    · rw [← hsb']
      exact hreach (s 1) (s 2) (s 3) (hsmem 1) (hsmem 2) (hsmem 3) (hsucc 1) (hsucc 2)
        (hsne 1 2 (by norm_num) (by norm_num) (by norm_num))
        (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
        (hsne 1 3 (by norm_num) (by norm_num) (by norm_num))
        (hsfix 1 (by norm_num) (by norm_num) (by norm_num))
        (hsfix 3 (by norm_num) (by norm_num) (by norm_num))
    · rw [← hsb']
      exact hreach (s 2) (s 3) (s 4) (hsmem 2) (hsmem 3) (hsmem 4) (hsucc 2) (hsucc 3)
        (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
        (hsne 3 4 (by norm_num) (by norm_num) (by norm_num))
        (hsne 2 4 (by norm_num) (by norm_num) (by norm_num))
        (hsfix 2 (by norm_num) (by norm_num) (by norm_num))
        (hsfix 4 (by norm_num) (by norm_num) (by norm_num))
  refine ⟨φ, hg, fun x hx => ?_⟩
  rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hreach_a
  · exact hreach_b

theorem five_sym_final_finish {A : Finset P} (hA5 : A.card = 5) (hA : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) {v : P} (hvA : IsAxis A v)
    (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    let M := (A \ antipodalPts A) ∪ (antipodalPts A).image (antiFoot A)
    (intPts M).image (fiveFinish M) = (antipodalPts A).image (target A) := by
  intro M
  have hr := ft_radius_pos hA
  have hsub : antipodalPts A ⊆ A := Finset.filter_subset _ _
  obtain ⟨φ, hg, hreach⟩ := fsff_core hA5 hA hon hpair hsat
  have hW := five_sym_final_walkers hA5 hA hon hvA hpair hsat
  -- `A` is Waiting with more than one class
  have hWait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have h1 : dist x (center A) = radius A := hon x hx
      unfold InInt3 at hlt
      linarith
    · exact absurd (hon x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2
  have hk : 1 < numClasses A := by
    by_contra hk
    have hpos : 0 < numClasses A :=
      Finset.card_pos.2 ((Finset.card_pos.1 (by omega : 0 < A.card)).image _)
    have h0 := fiveWalker_none A hA5 hA hWait (by omega)
    rw [hW] at h0
    rw [h0] at hpair
    simp at hpair
  have hRok : RulesOk fiveWalker fiveFinish 5 :=
    ⟨fiveWalker_foot, fiveWalker_none, fiveWalker_movable, fiveFinish_corr,
      fiveFinish_analogous, fiveFinish_reach, fiveFinish_stable⟩
  have hready := walkers_set_ready hRok hA5 hA hWait hon hk
  rw [hW] at hready
  have hMc : M.card = 5 := hready.1
  have hMV : IsValid M := hready.2.1
  have hMov : IsMovable A (antipodalPts A) := by
    have h := fiveWalker_movable A hA5 hA hWait hon hk
    rwa [hW] at h
  obtain ⟨-, -, hray, hcen, -, -, -, hfootM, -, hint, hext, -⟩ :=
    movable_class_radial_geometry hA hon hMov
  have hcen' : center M = center A := hcen
  have hint' : intPts M = (antipodalPts A).image (antiFoot A) := hint
  have hext' : extPts M = A \ antipodalPts A := hext
  have hfb : ∀ b ∈ antipodalPts A, foot M (antiFoot A b) = b := by
    intro b hb
    have h := hfootM b (hsub hb)
    simp only [hb, ↓reduceIte] at h
    exact h
  have hcard3 : (A \ antipodalPts A).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨e0, he0⟩ : (A \ antipodalPts A).Nonempty := Finset.card_pos.1 (by omega)
  have hrad : radius M = radius A := by
    have he : e0 ∈ extPts M := by rw [hext']; exact he0
    have h1 : dist e0 (center M) = radius M := (Finset.mem_filter.1 he).2
    have h2 : dist e0 (center A) = radius A := hon e0 (Finset.mem_sdiff.1 he0).1
    rw [← h1, hcen', h2]
  -- the target pentagon
  set U := (Finset.range 5).image (polyVertex (center A) (radius A) φ 5) with hU
  have himg : A.image (target A) = U :=
    Finset.coe_injective (by rw [Finset.coe_image]; exact hg.1.image_eq)
  have hfix : ∀ x ∈ A \ antipodalPts A, target A x = x := by
    intro x hx
    obtain ⟨hxA, hxn⟩ := Finset.mem_sdiff.1 hx
    have h := (hsat x hxA).2 hxn
    unfold Satisfied at h
    rw [← h, mlg_foot_self hr (hon x hxA)]
  have hTU : (A \ antipodalPts A) ∪ (antipodalPts A).image (target A) = U := by
    have hsplit : A.image (target A) =
        (A \ antipodalPts A).image (target A) ∪ (antipodalPts A).image (target A) := by
      rw [← Finset.image_union, Finset.sdiff_union_of_subset hsub]
    rw [← himg, hsplit, Finset.image_congr (g := id) (fun x hx => hfix x (Finset.mem_coe.1 hx)),
      Finset.image_id]
  have hU5 : U.card = 5 := by
    rw [← himg, Finset.card_image_of_injOn hg.1.injOn, hA5]
  have hUnum : numClasses U = 1 := rgc_numClasses (center A) hr φ (by norm_num)
  have hUmu : ∀ x ∈ U, ∀ y ∈ U, mu U x = mu U y := by
    obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hUnum
    intro x hx y hy
    have h1 : mu U x ∈ U.image (mu U) := Finset.mem_image_of_mem _ hx
    have h2 : mu U y ∈ U.image (mu U) := Finset.mem_image_of_mem _ hy
    rw [hm, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hUap : ¬ IsAperiodic U := fwo_not_aperiodic_of_one_class (by omega) hUnum
  have hmid : ∀ x ∈ U, IsMidpointIn U x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have ha5 := Finset.mem_range.1 ha
    have hent : ∀ i : Fin U.card,
        theta U (cwSeq U (polyVertex (center A) (radius A) φ 5 a) i)
          (cwSeq U (polyVertex (center A) (radius A) φ 5 a) (i + 1)) =
          Real.arccos (Real.cos (2 * Real.pi / 5)) := by
      intro i
      have hi : (i : ℕ) < 5 := by have := i.isLt; omega
      have h := rgc_entry (center A) hr φ (n := 5) (by norm_num) ha5 hi
      exact h
    have hl : alphaSeq U (polyVertex (center A) (radius A) φ 5 a) =
        List.replicate U.card (Real.arccos (Real.cos (2 * Real.pi / 5))) := by
      unfold alphaSeq
      simp only [hent, List.ofFn_const]
    unfold IsMidpointIn betaSeq
    rw [hl, List.reverse_replicate]
  -- the targets of the pair are the principal relocation of `M`
  let f : P → P := fun y => target A (foot M y)
  have hQrel : IsRelocation M ((antipodalPts A).image (target A)) := by
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro y hy z hz hyz
      rw [Finset.mem_coe, hint'] at hy hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hz
      simp only [f, hfb b hb, hfb b' hb'] at hyz
      rw [hg.1.injOn (hsub hb) (hsub hb') hyz]
    · intro y hy
      rw [hint'] at hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      simp only [f, hfb b hb]
      constructor
      · unfold OnSEC
        rw [hcen', hrad, dist_eq_norm]
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hg.1.mapsTo (hsub hb))
        rw [← hj]
        exact acc_poly_norm _ hr.le _ _ _
      · rw [hcen', hext']
        obtain ⟨t, ht, hte⟩ := hray b (hsub hb)
        simp only [hb, ↓reduceIte] at hte
        have harg := wg_argAt_smul ht hte
        have hcw : ∀ z, cw (center A) (antiFoot A b) z = cw (center A) b z := by
          intro z; unfold cw; rw [harg]
        have hcw' : ∀ z, cw (center A) z (antiFoot A b) = cw (center A) z b := by
          intro z; unfold cw; rw [harg]
        have hR := hreach b hb
        unfold Reachable SameSector at hR
        unfold SameSector
        simp only [hcw, hcw']
        have hmem : ∀ e ∈ A \ antipodalPts A, e ∈ A.erase b := by
          intro e he
          obtain ⟨heA, hen⟩ := Finset.mem_sdiff.1 he
          exact Finset.mem_erase.2 ⟨fun h => hen (h ▸ hb), heA⟩
        rcases hR with h | h
        · exact Or.inl fun e he => h e (hmem e he)
        · exact Or.inr fun e he => h e (hmem e he)
    · rw [hint', Finset.image_image]
      refine Finset.image_congr (fun b hb => ?_)
      simp only [Function.comp, f, hfb b (Finset.mem_coe.1 hb)]
  have hTU' : extPts M ∪ (antipodalPts A).image (target A) = U := by rw [hext', hTU]
  have hQ : IsPrincipalRelocation M ((antipodalPts A).image (target A)) := by
    refine ⟨hQrel, fun x hx => ?_⟩
    rw [hTU']
    exact hmid x (hTU' ▸ Finset.mem_union_right _ hx)
  have hPr : principalReloc M = (antipodalPts A).image (target A) :=
    fr_principalReloc_unique hMV (std_principalReloc_spec hMV) hQ
  -- the finish set
  have hcond : ∃ C, IsAnalogyClass (extPts M ∪ principalReloc M) C ∧ principalReloc M ⊂ C := by
    rw [hPr, hTU']
    obtain ⟨x0, hx0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨U, ⟨x0, hx0, (Finset.filter_true_of_mem fun y hy => hUmu y hy x0 hx0).symm⟩, ?_⟩
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => hTU' ▸ Finset.mem_union_right _ hy,
      fun h => ?_⟩
    have h1 := Finset.card_image_le (s := antipodalPts A) (f := target A)
    rw [h, hU5, hpair] at h1
    omega
  have hTent : tentativeFinish M = (antipodalPts A).image (target A) := by
    unfold tentativeFinish
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hPr]
  have hNL : ¬ IsLocked U := fun h => by have := h.1; omega
  have hFS : finishSet M = (antipodalPts A).image (target A) := by
    unfold finishSet
    simp only [hTent, hTU']
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hNL h.1)]
  have hF5 : finishSet5 M = (antipodalPts A).image (target A) := by
    unfold finishSet5
    simp only [hPr, hTU']
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hUap h.2.1.1),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hUap h.2.1.1), hFS]
  rw [five_finish_image_eq hMV, hF5]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
