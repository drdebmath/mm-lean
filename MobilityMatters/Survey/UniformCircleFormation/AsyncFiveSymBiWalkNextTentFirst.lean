module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextPrincipal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: the first branch of the tentative finish set does not fire

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `fbwn_tent_first` | PROVED |
| helper: the shape of `T' = E(M) ∪ principalReloc M` | `fbtf_setup` | PROVED |

Proof. As in `fbwn_principal` (sibling #2143), `T' = E(M) ∪ R` (`R = principalReloc M`) has the
centre of `A`, is not co-radial, and its points are `a, b, b'` at clockwise angles `0, π/2, 3π/2`
from `a` and the two points `x, y` of `R`, with `π/2 < φ(x) < φ(y) < 3π/2` (`fbtf_setup`). So the
clockwise cycle of `T'` is `a → b → x → y → b' → a`. Both points of `R` are midpoints of `T'`, so
the three gaps `b x`, `x y`, `y b'` are equal, hence `π/3` each (the points at `150°`, `210°`).
The angle sequence of `x` is `(π/3, π/3, π/2, π/2, π/3)`; those of `a`, `b`, `b'` are
`(π/2, π/3, π/3, π/3, π/2)`, `(π/3, π/3, π/3, π/2, π/2)`, `(π/2, π/2, π/3, π/3, π/3)`, none equal
to that of `x` or its reverse. So no point outside `R` shares the analogy class of `x`, and `R` lies
strictly inside no analogy class of `T'`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The shape of `T' = E(M) ∪ principalReloc M` in the Bi walker exception: points `a, b, b'`
at clockwise angles `0, π/2, 3π/2` from `a`, and the two midpoints `x, y` of the principal
relocation, with `π/2 < φ(x) < φ(y) < 3π/2`. -/
theorem fbtf_setup {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    ∃ a b b' x y : P, center (extPts M ∪ principalReloc M) = center A ∧
      ¬ IsCoRadial (extPts M ∪ principalReloc M) ∧
      a ∈ extPts M ∪ principalReloc M ∧ b ∈ extPts M ∪ principalReloc M ∧
      b' ∈ extPts M ∪ principalReloc M ∧ x ∈ principalReloc M ∧ y ∈ principalReloc M ∧
      (∀ z ∈ extPts M ∪ principalReloc M, z = a ∨ z = b ∨ z = b' ∨ z = x ∨ z = y) ∧
      (∀ z ∈ extPts M ∪ principalReloc M, z ≠ center A) ∧
      cw (center A) a b = Real.pi / 2 ∧ cw (center A) a b' = 2 * Real.pi - Real.pi / 2 ∧
      Real.pi / 2 < cw (center A) a x ∧ cw (center A) a x < cw (center A) a y ∧
      cw (center A) a y < 2 * Real.pi - Real.pi / 2 ∧
      IsMidpointIn (extPts M ∪ principalReloc M) x ∧
      IsMidpointIn (extPts M ∪ principalReloc M) y := by
  obtain ⟨a, b, b', c, c', θ, haA, hbA, hb'A, hcA, hc'A, hmem, hb, hc, hc', hb', hθ1, hθ2,
    hWiff⟩ := fbwn_shape hn hval hon hcase
  have hr := ft_radius_pos hval
  have hpi := Real.pi_pos
  have hC := hval.2.1
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hon x hx
      unfold InInt3 at hlt
      linarith
    · exact False.elim ((fc_int_mem hx).2 (hon x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      show 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 (hAne.image _)
    by_contra hk
    have hw : c ∈ fiveWalker A := (hWiff c).2 (Or.inl rfl)
    rw [fiveWalker_none A hn hval hAwait (by omega)] at hw
    exact Finset.notMem_empty _ hw
  have hMov := fiveWalker_movable A hn hval hAwait hon hk
  obtain ⟨himg, hinj, hray, hcen, hnCR, hnHD, hon', -, -, hintEq, hext, -⟩ :=
    movable_class_radial_geometry hval hon hMov
  subst hM
  set W := fiveWalker A with hWdef
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  set rad : P → P := fun x => if x ∈ W then antiFoot A x else x with hrad
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hMov.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hne : ∀ p q : P, cw (center A) a p ≠ cw (center A) a q → p ≠ q :=
    fun p q h e => h (by rw [e])
  have hbW : b ∉ W := by
    intro h
    rcases (hWiff b).1 h with h | h
    · exact hne b c (by rw [hb, hc]; intro h; linarith) h
    · exact hne b c' (by rw [hb, hc']; intro h; linarith) h
  have hb'W : b' ∉ W := by
    intro h
    rcases (hWiff b').1 h with h | h
    · exact hne b' c (by rw [hb', hc]; intro h; linarith) h
    · exact hne b' c' (by rw [hb', hc']; intro h; linarith) h
  have hEne : (A \ W).Nonempty := ⟨b, Finset.mem_sdiff.2 ⟨hbA, hbW⟩⟩
  have hrM : radius M = radius A := by
    obtain ⟨e, he⟩ := hEne
    have h1 : OnSEC M e := (fc_ext_mem (show e ∈ extPts M by rw [hext]; exact he)).2
    have h2 : dist e (center A) = radius A := hon e (Finset.mem_sdiff.1 he).1
    unfold OnSEC at h1
    rw [hcen] at h1
    linarith
  have hCclass : ∀ c ∈ W, ∀ c' ∈ W, mu A c = mu A c' := by
    obtain ⟨x, -, hCx⟩ := hMov.1
    intro c hc c' hc'
    rw [hCx] at hc hc'
    unfold analogyClass at hc hc'
    rw [(Finset.mem_filter.1 hc).2, (Finset.mem_filter.1 hc').2]
  have hmuT : ∀ x ∈ A, mu M (rad x) = mu A x :=
    walkers_radial_mu hcen hC hnCR (by omega) himg hinj hray
  have hgC : ∀ c ∈ W, mu M (antiFoot A c) = mu A c := by
    intro c hc
    have h := hmuT c (hWsub hc)
    simp only [hrad, hc, ite_true] at h
    exact h
  have hWait : IsWaiting M := by
    refine ⟨fun x hx hlt => ?_, fun x hx y hy => ?_⟩
    · unfold InInt3 at hlt
      have hd := dist_nonneg (x := x) (y := center M)
      rcases hon' x hx with h | h
      · unfold OnSEC at h; linarith
      · unfold OnSEC3 at h; linarith
    · rw [hintEq] at hx hy
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc'', rfl⟩ := Finset.mem_image.1 hy
      rw [hgC c hc', hgC c' hc'']
      exact hCclass c hc' c' hc''
  have hcardM : M.card = 5 := by rw [← himg, Finset.card_image_of_injOn hinj, hn]
  have hMv : IsValid M := ⟨by omega, hnCR, hnHD, Or.inr hWait⟩
  -- the principal relocation is a relocation
  obtain ⟨⟨f, ⟨hfinj, hfmap⟩, hReq⟩, hmid⟩ := std_principalReloc_spec hMv
  set R := principalReloc M with hRdef
  have hnorm : ∀ x ∈ A, ‖x - center A‖ = radius A := fun x hx => by
    rw [← dist_eq_norm]; exact hon x hx
  have hargAF : ∀ x ∈ A, ∀ e, cw (center A) e (antiFoot A x) = cw (center A) e x := by
    intro x hx e
    have h := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hon x hx))
    unfold cw
    rw [h]
  have hzint : ∀ z ∈ intPts M,
      Real.pi / 2 < cw (center A) a z ∧ cw (center A) a z < 2 * Real.pi - Real.pi / 2 := by
    intro z hz
    rw [hintEq] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [hargAF w (hWsub hw)]
    rcases (hWiff w).1 hw with h | h
    · rw [h, hc]; constructor <;> linarith
    · rw [h, hc']; constructor <;> linarith
  have hbE : b ∈ extPts M := by rw [hext]; exact Finset.mem_sdiff.2 ⟨hbA, hbW⟩
  have hb'E : b' ∈ extPts M := by rw [hext]; exact Finset.mem_sdiff.2 ⟨hb'A, hb'W⟩
  have hRang : ∀ x ∈ R, (Real.pi / 2 < cw (center A) a x ∧
      cw (center A) a x < 2 * Real.pi - Real.pi / 2) ∧ ‖x - center A‖ = radius A := by
    intro x hx
    rw [hReq] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hfsec, hfsect⟩ := hfmap z hz
    rw [hcen] at hfsect
    refine ⟨fbwn_sector hb hb' (hzint z hz).1 (hzint z hz).2 hfsect hbE hb'E, ?_⟩
    have h : dist (f z) (center M) = radius M := hfsec
    rw [hcen, hrM, dist_eq_norm] at h
    exact h
  -- `|R| = 2`
  have hWeq : W = {c, c'} := by
    ext w
    rw [hWiff w]
    simp
  have hcc' : c ≠ c' := hne c c' (by rw [hc, hc']; intro h; linarith)
  have hRcard : R.card = 2 := by
    rw [hReq, Finset.card_image_of_injOn hfinj, hintEq, Finset.card_image_of_injOn, hWeq,
      Finset.card_pair hcc']
    intro p hp q hq hpq
    have hpA : p ∈ A := hWsub hp
    have hqA : q ∈ A := hWsub hq
    refine mlg_eq_of_cw (p := a) ((hnorm p hpA).trans (hnorm q hqA).symm) ?_
    rw [← hargAF p hpA a, ← hargAF q hqA a]
    exact congrArg _ hpq
  -- the set `T = E(M) ∪ R`
  set T := extPts M ∪ R with hTdef
  have hTsec : ∀ t ∈ T, ‖t - center A‖ = radius A := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · rw [hext] at h
      exact hnorm t (Finset.mem_sdiff.1 h).1
    · exact (hRang t h).2
  have hcT : center T = center A := by
    have hsed := ft_sed_super (S := A \ W) (T := T) hEne
      (by
        intro x hx
        apply Finset.mem_union_left
        rw [hext]
        exact (Finset.mem_filter.1 hx).1)
      (by
        intro t ht
        rw [hMov.2.2.1, hMov.2.2.2, dist_eq_norm, hTsec t ht])
    have hTne : T.Nonempty := ⟨b, Finset.mem_union_left _ hbE⟩
    exact (isSED_unique (isSED_center hTne) hsed).1.trans hMov.2.2.1
  have hTnc : ¬ IsCoRadial T := by
    rintro ⟨x, hx, y, hy, hxy, hray⟩
    rw [hcT] at hray
    exact hxy (sub_left_inj.1 (hray.eq_of_norm_eq ((hTsec x hx).trans (hTsec y hy).symm)))
  have hTmem : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ∀ z ∈ T, z = a ∨ z = b ∨ z = b' ∨ z = x ∨ z = y := by
    intro x hx y hy hxy z hz
    rcases Finset.mem_union.1 hz with h | h
    · rw [hext] at h
      obtain ⟨hzA, hzW⟩ := Finset.mem_sdiff.1 h
      rcases hmem z hzA with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact absurd ((hWiff z).2 (Or.inl h1)) hzW
      · exact absurd ((hWiff z).2 (Or.inr h1)) hzW
      · exact Or.inr (Or.inr (Or.inl h1))
    · by_contra hne3
      push Not at hne3
      have hsub : ({x, y, z} : Finset P) ⊆ R := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h' | h' | h' <;> rw [h'] <;> assumption
      have h3 : ({x, y, z} : Finset P).card = 3 :=
        Finset.card_eq_three.2 ⟨x, y, z, hxy, Ne.symm hne3.2.2.2.1, Ne.symm hne3.2.2.2.2, rfl⟩
      have := Finset.card_le_card hsub
      omega

  have haW : a ∉ W := by
    intro h
    rcases (hWiff a).1 h with h | h
    · exact hne a c (by rw [fc_cw_self, hc]; intro h; linarith) h
    · exact hne a c' (by rw [fc_cw_self, hc']; intro h; linarith) h
  have haT : a ∈ T := Finset.mem_union_left _ (by rw [hext]; exact Finset.mem_sdiff.2 ⟨haA, haW⟩)
  have hTc : ∀ z ∈ T, z ≠ center A := by
    intro z hz h
    have h1 := hTsec z hz
    rw [h, sub_self, norm_zero] at h1
    linarith
  obtain ⟨x0, y0, hx0y0, hReq2⟩ := Finset.card_eq_two.1 hRcard
  have hx0R : x0 ∈ R := by rw [hReq2]; simp
  have hy0R : y0 ∈ R := by rw [hReq2]; simp
  have hfin : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → cw (center A) a x < cw (center A) a y →
      ∃ a b b' x y : P, center T = center A ∧ ¬ IsCoRadial T ∧ a ∈ T ∧ b ∈ T ∧ b' ∈ T ∧
        x ∈ R ∧ y ∈ R ∧ (∀ z ∈ T, z = a ∨ z = b ∨ z = b' ∨ z = x ∨ z = y) ∧
        (∀ z ∈ T, z ≠ center A) ∧
        cw (center A) a b = Real.pi / 2 ∧ cw (center A) a b' = 2 * Real.pi - Real.pi / 2 ∧
        Real.pi / 2 < cw (center A) a x ∧ cw (center A) a x < cw (center A) a y ∧
        cw (center A) a y < 2 * Real.pi - Real.pi / 2 ∧ IsMidpointIn T x ∧ IsMidpointIn T y := by
    intro x hx y hy hxy hlt
    exact ⟨a, b, b', x, y, hcT, hTnc, haT, Finset.mem_union_left _ hbE,
      Finset.mem_union_left _ hb'E, hx, hy, hTmem x hx y hy hxy, hTc, hb, hb',
      (hRang x hx).1.1, hlt, (hRang y hy).1.2, hmid x hx, hmid y hy⟩
  rcases lt_trichotomy (cw (center A) a x0) (cw (center A) a y0) with h | h | h
  · exact hfin x0 hx0R y0 hy0R hx0y0 h
  · exact absurd (mlg_eq_of_cw ((hRang x0 hx0R).2.trans (hRang y0 hy0R).2.symm) h) hx0y0
  · exact hfin y0 hy0R x0 hx0R (Ne.symm hx0y0) h

theorem fbwn_tent_first {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    ¬ ∃ C, IsAnalogyClass (extPts M ∪ principalReloc M) C ∧ principalReloc M ⊂ C := by
  obtain ⟨a, b, b', x, y, hcT, hTnc, haT, hbT, hb'T, hxR, hyR, hmem, hTc, hb, hb', hx1, hxy,
    hy2, hmx, hmy⟩ := fbtf_setup hn hval hon hcase hM
  set T := extPts M ∪ principalReloc M with hTdef
  have hpi := Real.pi_pos
  have hxT : x ∈ T := Finset.mem_union_right _ hxR
  have hyT : y ∈ T := Finset.mem_union_right _ hyR
  have ha0 : cw (center A) a a = 0 := fc_cw_self _ _
  have hne : ∀ p q : P, cw (center A) a p ≠ cw (center A) a q → p ≠ q :=
    fun p q h e => h (by rw [e])
  -- the clockwise cycle `a → b → x → y → b' → a`
  have hab : cwNext T a = b := by
    refine fsla_next hTnc haT hbT (by rw [hcT, ha0, hb]; linarith) (fun z hz hlt => ?_)
    rw [hcT] at hlt ⊢
    rcases hmem z hz with h | h | h | h | h <;> subst h <;> linarith
  have hbx : cwNext T b = x := by
    refine fsla_next hTnc hbT hxT (by rw [hcT, hb]; linarith) (fun z hz hlt => ?_)
    rw [hcT] at hlt ⊢
    rcases hmem z hz with h | h | h | h | h <;> subst h <;> linarith
  have hxy' : cwNext T x = y := by
    refine fsla_next hTnc hxT hyT (by rw [hcT]; linarith) (fun z hz hlt => ?_)
    rw [hcT] at hlt ⊢
    rcases hmem z hz with h | h | h | h | h <;> subst h <;> linarith
  have hyb' : cwNext T y = b' := by
    refine fsla_next hTnc hyT hb'T (by rw [hcT, hb']; linarith) (fun z hz hlt => ?_)
    rw [hcT] at hlt ⊢
    rcases hmem z hz with h | h | h | h | h <;> subst h <;> linarith
  have hab' : a ≠ b := hne a b (by rw [ha0, hb]; intro h; linarith)
  have hax : a ≠ x := hne a x (by rw [ha0]; intro h; linarith)
  have hay : a ≠ y := hne a y (by rw [ha0]; intro h; linarith)
  have hab'' : a ≠ b' := hne a b' (by rw [ha0, hb']; intro h; linarith)
  have hbx' : b ≠ x := hne b x (by rw [hb]; intro h; linarith)
  have hby : b ≠ y := hne b y (by rw [hb]; intro h; linarith)
  have hbb' : b ≠ b' := hne b b' (by rw [hb, hb']; intro h; linarith)
  have hxy'' : x ≠ y := hne x y (by intro h; linarith)
  have hxb' : x ≠ b' := hne x b' (by rw [hb']; intro h; linarith)
  have hyb'' : y ≠ b' := hne y b' (by rw [hb']; intro h; linarith)
  have hTeq : T = {a, b, x, y, b'} := by
    ext z
    constructor
    · intro hz
      rcases hmem z hz with h | h | h | h | h <;> simp [h]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h | h <;> rw [h] <;> assumption
  have hcard : T.card = 5 := by
    rw [hTeq]
    simp [hab', hax, hay, hab'', hbx', hby, hbb', hxy'', hxb', hyb'']
  have hb'a : cwNext T b' = a := by
    have h5 := fc_seq_card hTnc haT
    rw [hcard] at h5
    simp only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply, hab, hbx, hxy',
      hyb'] at h5
    exact h5
  -- angular distances
  have hth : ∀ p ∈ T, ∀ q ∈ T, cw (center A) a p ≤ cw (center A) a q →
      cw (center A) a q - cw (center A) a p ≤ Real.pi →
      theta T p q = cw (center A) a q - cw (center A) a p := by
    intro p hp q hq hle hpi'
    have hq2 := (fc_cw_mem (center A) a q).2
    have hp0 := (fc_cw_mem (center A) a p).1
    have hpq : cw (center A) p q = cw (center A) a q - cw (center A) a p := by
      rw [fc_cw_trans (center A) a p q, fc_tm_nonneg (by linarith) (by linarith)]
    rw [mlg_theta_eq_cw T (by rw [hcT]; exact hTc p hp) (by rw [hcT]; exact hTc q hq)
      (by rw [hcT, hpq]; exact hpi'), hcT, hpq]
  have tab : theta T a b = Real.pi / 2 := by
    rw [hth a haT b hbT (by rw [ha0, hb]; linarith) (by rw [ha0, hb]; linarith), ha0, hb]; ring
  have tbx : theta T b x = cw (center A) a x - Real.pi / 2 := by
    rw [hth b hbT x hxT (by rw [hb]; linarith) (by rw [hb]; linarith), hb]
  have txy : theta T x y = cw (center A) a y - cw (center A) a x :=
    hth x hxT y hyT (by linarith) (by linarith)
  have tyb : theta T y b' = 2 * Real.pi - Real.pi / 2 - cw (center A) a y := by
    rw [hth y hyT b' hb'T (by rw [hb']; linarith) (by rw [hb']; linarith), hb']
  have tba : theta T b' a = Real.pi / 2 := by
    have hcw : cw (center A) b' a = Real.pi / 2 := by
      rw [fc_cw_trans (center A) a b' a, ha0, hb',
        fc_tm_neg (d := 0 - (2 * Real.pi - Real.pi / 2)) (by linarith) (by linarith)]
      ring
    rw [mlg_theta_eq_cw T (by rw [hcT]; exact hTc b' hb'T) (by rw [hcT]; exact hTc a haT)
      (by rw [hcT, hcw]; linarith), hcT, hcw]
  -- the midpoint conditions: the three gaps are equal
  have hm1 : theta T x y = theta T b x := by
    have h := (fr_midpoint_iff hTnc hxT hbT hbx).1 hmx
    rwa [hxy'] at h
  have hm2 : theta T y b' = theta T x y := by
    have h := (fr_midpoint_iff hTnc hyT hxT hxy').1 hmy
    rwa [hyb'] at h
  rw [txy, tbx] at hm1
  rw [tyb, txy] at hm2
  -- angle sequences
  have hαx := fsla_alpha5 hcard hxy' hyb' hb'a hab hbx
  have hαa := fsla_alpha5 hcard hab hbx hxy' hyb' hb'a
  have hαb := fsla_alpha5 hcard hbx hxy' hyb' hb'a hab
  have hαb' := fsla_alpha5 hcard hb'a hab hbx hxy' hyb'
  have hrx : (alphaSeq T x).reverse =
      [theta T b x, theta T a b, theta T b' a, theta T y b', theta T x y] := by
    rw [hαx]; rfl
  rw [tab, tbx, txy, tyb, tba] at hαx hαa hαb hαb' hrx
  rintro ⟨C, ⟨z0, -, rfl⟩, hsub⟩
  obtain ⟨w, hwC, hwR⟩ := Finset.exists_of_ssubset hsub
  obtain ⟨hwT, hw⟩ := Finset.mem_filter.1 hwC
  have hx' := (Finset.mem_filter.1 (hsub.subset hxR)).2
  have hmu : mu T x = mu T w := hx'.trans hw.symm
  have hcases := osc_alpha_cases hmu
  rcases hmem w hwT with h | h | h | h | h
  · rw [h, hαa, hrx, hαx] at hcases
    rcases hcases with h' | h' <;> obtain ⟨h1, h2, h3, h4, h5⟩ := fsla_list5.1 h' <;> linarith
  · rw [h, hαb, hrx, hαx] at hcases
    rcases hcases with h' | h' <;> obtain ⟨h1, h2, h3, h4, h5⟩ := fsla_list5.1 h' <;> linarith
  · rw [h, hαb', hrx, hαx] at hcases
    rcases hcases with h' | h' <;> obtain ⟨h1, h2, h3, h4, h5⟩ := fsla_list5.1 h' <;> linarith
  · exact absurd (h ▸ hxR) hwR
  · exact absurd (h ▸ hyR) hwR

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
