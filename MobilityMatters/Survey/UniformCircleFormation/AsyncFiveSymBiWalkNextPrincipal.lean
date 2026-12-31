module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkShape
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: the principal relocation of the middle configuration is a consecutive pair

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `fbwn_principal` | PROVED |
| helper: the reflection in a line is an involution | `ucf_reflect_reflect` | PROVED |
| helper: the shape of `A` and its walkers | `fbwn_shape` | PROVED |
| helper: a relocated point stays in the arc `(π/2, 3π/2)` | `fbwn_sector` | PROVED |
| helper: two points alone in that arc are consecutive | `fbwn_next` | PROVED |

Proof. As in `five_bi_walk_shape`, `A = {a, b, c, c', b'}` at clockwise angles
`0, π/2, θ, 2π - θ, 3π/2` from `a` (`π/2 < θ < π`), and the walkers are `c, c'`. The walkers form
a movable class, so the middle configuration `M` has the centre and radius of `A`,
`E(M) = {a, b, b'}`, `I(M) = {F'(c), F'(c')}` (at angles `θ`, `2π - θ`), and is Valid (as in
`five_sym_finish_middle`). The principal relocation `R` of `M` is a relocation: an injective image
of the two internal points, each in the main sector of `E(M)` of its internal point, which is the
open arc `(π/2, 3π/2)` between `b` and `b'` (`fbwn_sector`). So `|R| = 2`, `E(M) ∪ R` has centre
`center A` (it contains the antipodal pair `b, b'`), and its two points of `R` are the only points
of `E(M) ∪ R` in that arc, hence consecutive (`fbwn_next`). No midpoint computation is needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The shape of `A` in the Bi walker exception: `a, b, c, c', b'` at clockwise angles
`0, π/2, θ, 2π - θ, 3π/2` from `a`, with walkers `c, c'` (the argument of `five_bi_walk_shape`). -/
theorem fbwn_shape {A : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A) :
    ∃ a b b' c c' : P, ∃ θ : ℝ, a ∈ A ∧ b ∈ A ∧ b' ∈ A ∧ c ∈ A ∧ c' ∈ A ∧
      (∀ z ∈ A, z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b') ∧
      cw (center A) a b = Real.pi / 2 ∧ cw (center A) a c = θ ∧
      cw (center A) a c' = 2 * Real.pi - θ ∧
      cw (center A) a b' = 2 * Real.pi - Real.pi / 2 ∧
      Real.pi / 2 < θ ∧ θ < Real.pi ∧ (∀ w, w ∈ fiveWalker A ↔ w = c ∨ w = c') := by
  have hr := ft_radius_pos hval
  have hpi := Real.pi_pos
  have hcase0 := hcase
  obtain ⟨hBi, -, x0, hx0, y0, hy0, hxy, hmuxy, hanti⟩ := hcase
  obtain ⟨v0, hax, hcl⟩ := lcl_bi_axis hval hon hBi
  have hs : dot v0 v0 ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hax.1)
  obtain ⟨a, b, c, β, θ, hA, ha, hb, hc, hc', hb', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hn hval hon hax
  obtain ⟨c', hc'def⟩ : ∃ c', c' = reflect (center A) v0 c := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', b' = reflect (center A) v0 b := ⟨_, rfl⟩
  rw [← hc'def, ← hb'def] at hA
  rw [← hc'def] at hc'
  rw [← hb'def] at hb'
  have hmem : ∀ z ∈ A, z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b' := by
    intro z hz
    rw [hA] at hz
    simpa using hz
  have hin : ∀ z, (z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b') → z ∈ A := by
    intro z hz
    have h : z ∈ ({a, b, c, c', b'} : Finset P) := by simpa using hz
    rwa [← hA] at h
  have haA := hin a (by simp)
  have hbA := hin b (by simp)
  have hcA := hin c (by simp)
  have hc'A := hin c' (by simp)
  have hb'A := hin b' (by simp)
  have haa : cw (center A) a a = 0 := fc_cw_self _ _
  have hne : ∀ p q : P, cw (center A) a p ≠ cw (center A) a q → p ≠ q :=
    fun p q h e => h (by rw [e])
  have hang : ∀ p ∈ A, ∀ q : P, q - center A = -(p - center A) →
      cw (center A) a q = cw (center A) a p + Real.pi ∨
        cw (center A) a q = cw (center A) a p - Real.pi :=
    fun p hp q h => fbws_anti (fc_sec_ne hr (hon p hp)) h
  have hfoot : ∀ x, OnSEC A x → foot A x = x := by
    intro x hx
    have h' : dist x (center A) = radius A := hx
    unfold foot
    rw [h', div_self hr.ne', one_smul, add_sub_cancel]
  -- the analogous antipodal pair is `b, R b`, and `β = π/2`
  have hy0R : y0 = reflect (center A) v0 x0 := by
    have h : y0 ∈ analogyClass A x0 := Finset.mem_filter.2 ⟨hy0, hmuxy.symm⟩
    rw [hcl x0 hx0] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left (Ne.symm hxy)
  have hpair : β = Real.pi / 2 ∧ Antipodal A b b' := by
    rcases hmem x0 hx0 with h | h | h | h | h
    · rw [h, ha] at hy0R
      exact absurd (h.trans hy0R.symm) hxy
    · rw [h, ← hb'def] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang b' hb'A b hanti.2.2
      rw [hb, hb'] at hh
      refine ⟨?_, hanti⟩
      rcases hh with hh | hh <;> linarith
    · rw [h, ← hc'def] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang c' hc'A c hanti.2.2
      rw [hc, hc'] at hh
      exfalso
      rcases hh with hh | hh <;> linarith
    · rw [h, hc'def, ucf_reflect_reflect _ _ _ hs] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang c hcA c' hanti.2.2
      rw [hc, hc'] at hh
      exfalso
      rcases hh with hh | hh <;> linarith
    · rw [h, hb'def, ucf_reflect_reflect _ _ _ hs] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang b hbA b' hanti.2.2
      rw [hb, hb'] at hh
      refine ⟨?_, ⟨hanti.2.1, hanti.1, by rw [hanti.2.2, neg_neg]⟩⟩
      rcases hh with hh | hh <;> linarith
  obtain ⟨hβ2, hbb⟩ := hpair
  rw [hβ2] at hb hb'
  -- the antipodal points are `b` and `b'`
  have hAP : ∀ z, z ∈ antipodalPts A ↔ z = b ∨ z = b' := by
    intro z
    constructor
    · intro hz
      obtain ⟨hzA, y, hyA, hzy⟩ := Finset.mem_filter.1 hz
      have hh := hang y hyA z hzy.2.2
      rcases hmem z hzA with h1 | h1 | h1 | h1 | h1 <;>
        rcases hmem y hyA with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hh <;>
        simp only [haa, hb, hc, hc', hb'] at hh <;>
        first
          | exact Or.inl h1
          | exact Or.inr h1
          | (exfalso; rcases hh with hh | hh <;> linarith)
    · rintro (h | h) <;> rw [h]
      · exact Finset.mem_filter.2 ⟨hbA, b', hb'A, hbb⟩
      · exact Finset.mem_filter.2 ⟨hb'A, b, hbA, ⟨hbb.2.1, hbb.1, by rw [hbb.2.2, neg_neg]⟩⟩
  -- the walkers
  have hff : footSet A = A := by
    show A.image (foot A) = A
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun t ht => hfoot t (hon t ht))
  have hW5 : walkersOnSEC5 A =
      A.filter fun x => x ∉ antipodalPts A ∧ ∃ y ∈ A, y ≠ x ∧ mu A y = mu A x := by
    unfold walkersOnSEC5
    rw [ite_eq_right (show ¬ (A.card = 5 ∧ IsUniAperiodic A) from fun h => h.2.2 hBi.2),
      ite_eq_left (show A.card = 5 ∧ FiveBiWalkerCase A from ⟨hn, hcase0⟩)]
  have hW : ∀ w, w ∈ fiveWalker A ↔
      w ∈ A ∧ w ∉ antipodalPts A ∧ ∃ y ∈ A, y ≠ w ∧ mu A y = mu A w := by
    intro w
    show w ∈ A.filter (fun x => foot A x ∈ walkersOnSEC5 (footSet A)) ↔ _
    simp only [Finset.mem_filter]
    rw [hff, hW5]
    constructor
    · rintro ⟨hwA, h⟩
      rw [hfoot w (hon w hwA), Finset.mem_filter] at h
      exact ⟨hwA, h.2⟩
    · rintro ⟨hwA, h⟩
      rw [hfoot w (hon w hwA), Finset.mem_filter]
      exact ⟨hwA, hwA, h⟩
  have hcc' : c' ≠ c := hne c' c (by rw [hc, hc']; intro h; linarith)
  have hcW : c ∈ fiveWalker A := by
    refine (hW c).2 ⟨hcA, ?_, c', hc'A, hcc', ?_⟩
    · rw [hAP]
      rintro (h | h)
      · exact hne c b (by rw [hc, hb]; intro h; linarith) h
      · exact hne c b' (by rw [hc, hb']; intro h; linarith) h
    · have h : c' ∈ analogyClass A c := by
        rw [hcl c hcA, ← hc'def]
        simp
      exact (Finset.mem_filter.1 h).2
  have hc'W : c' ∈ fiveWalker A := by
    refine (hW c').2 ⟨hc'A, ?_, c, hcA, hcc'.symm, ?_⟩
    · rw [hAP]
      rintro (h | h)
      · exact hne c' b (by rw [hc', hb]; intro h; linarith) h
      · exact hne c' b' (by rw [hc', hb']; intro h; linarith) h
    · have h : c ∈ analogyClass A c' := by
        rw [hcl c' hc'A, hc'def, ucf_reflect_reflect _ _ _ hs]
        simp
      exact (Finset.mem_filter.1 h).2
  have hWcc : ∀ w ∈ fiveWalker A, w = c ∨ w = c' := by
    intro w hw
    obtain ⟨hwA, hwP, y, hyA, hyw, hmu⟩ := (hW w).1 hw
    rcases hmem w hwA with h | h | h | h | h
    · exfalso
      have hy : y ∈ analogyClass A w := Finset.mem_filter.2 ⟨hyA, hmu⟩
      rw [hcl w hwA, h, ha] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hy
      exact hyw (hy.trans h.symm)
    · exact absurd ((hAP w).2 (Or.inl h)) hwP
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ((hAP w).2 (Or.inr h)) hwP
  refine ⟨a, b, b', c, c', θ, haA, hbA, hb'A, hcA, hc'A, hmem, hb, hc, hc', hb', hθ1, hθ2,
    fun w => ⟨hWcc w, ?_⟩⟩
  rintro (h | h) <;> rw [h]
  · exact hcW
  · exact hc'W

/-- A point `q` in the main sector of `E ∋ b, b'` of a point `z` of the open arc
`(π/2, 3π/2)` (clockwise from `a`, with `b` at `π/2`, `b'` at `3π/2`) is in that arc. -/
theorem fbwn_sector {o a b b' z q : P} {E : Finset P}
    (hb : cw o a b = Real.pi / 2) (hb' : cw o a b' = 2 * Real.pi - Real.pi / 2)
    (hz1 : Real.pi / 2 < cw o a z) (hz2 : cw o a z < 2 * Real.pi - Real.pi / 2)
    (hS : SameSector o E z q) (hbE : b ∈ E) (hb'E : b' ∈ E) :
    Real.pi / 2 < cw o a q ∧ cw o a q < 2 * Real.pi - Real.pi / 2 := by
  have hpi := Real.pi_pos
  have hq := fc_cw_mem o a q
  rcases hS with h | h
  · have h1 := h b' hb'E
    rw [fc_cw_trans o a z q, fc_cw_trans o a z b', hb',
      fc_tm_nonneg (d := 2 * Real.pi - Real.pi / 2 - cw o a z) (by linarith) (by linarith)] at h1
    rcases lt_or_ge (cw o a q - cw o a z) 0 with h2 | h2
    · rw [fc_tm_neg (d := cw o a q - cw o a z) (by linarith) h2] at h1
      exfalso
      linarith
    · rw [fc_tm_nonneg (d := cw o a q - cw o a z) h2 (by linarith)] at h1
      constructor <;> linarith
  · have h1 := h b hbE
    rw [fc_cw_trans o a q z, fc_cw_trans o a q b, hb] at h1
    rcases le_or_gt (cw o a q) (Real.pi / 2) with h2 | h2
    · rw [fc_tm_nonneg (d := Real.pi / 2 - cw o a q) (by linarith) (by linarith),
        fc_tm_nonneg (d := cw o a z - cw o a q) (by linarith) (by linarith)] at h1
      exfalso
      linarith
    · rcases le_or_gt (cw o a q) (cw o a z) with h3 | h3
      · exact ⟨h2, by linarith⟩
      · rw [fc_tm_neg (d := Real.pi / 2 - cw o a q) (by linarith) (by linarith),
          fc_tm_neg (d := cw o a z - cw o a q) (by linarith) (by linarith)] at h1
        exfalso
        linarith

/-- In a non-co-radial set `T` centred at `o` whose points are `a, b, b', x, y` (with `b` at
`π/2` and `b'` at `3π/2` clockwise from `a`), if `π/2 < φ(x) < φ(y) < 3π/2` then `y` follows
`x` clockwise. -/
theorem fbwn_next {T : Finset P} {o a b b' x y : P} (hC : ¬ IsCoRadial T) (hcT : center T = o)
    (hb : cw o a b = Real.pi / 2) (hb' : cw o a b' = 2 * Real.pi - Real.pi / 2)
    (hmem : ∀ z ∈ T, z = a ∨ z = b ∨ z = b' ∨ z = x ∨ z = y)
    (hyT : y ∈ T) (hxy : x ≠ y) (hlt : cw o a x < cw o a y)
    (hx1 : Real.pi / 2 < cw o a x) (hy2 : cw o a y < 2 * Real.pi - Real.pi / 2) :
    cwNext T x = y := by
  have hpi := Real.pi_pos
  have hx := fc_cw_mem o a x
  have hy := fc_cw_mem o a y
  have hL : cw o x y = cw o a y - cw o a x := by
    rw [fc_cw_trans o a x y,
      fc_tm_nonneg (d := cw o a y - cw o a x) (by linarith) (by linarith)]
  refine fc_next_eq hC (Finset.mem_erase.2 ⟨hxy.symm, hyT⟩) (fun z hz => ?_)
  have hzx := Finset.ne_of_mem_erase hz
  rw [hcT, hL]
  rcases hmem z (Finset.mem_of_mem_erase hz) with h | h | h | h | h
  · rw [h, fc_cw_trans o a x a, fc_cw_self,
      fc_tm_neg (d := 0 - cw o a x) (by linarith) (by linarith)]
    linarith
  · rw [h, fc_cw_trans o a x b, hb,
      fc_tm_neg (d := Real.pi / 2 - cw o a x) (by linarith) (by linarith)]
    linarith
  · rw [h, fc_cw_trans o a x b', hb',
      fc_tm_nonneg (d := 2 * Real.pi - Real.pi / 2 - cw o a x) (by linarith) (by linarith)]
    linarith
  · exact absurd h hzx
  · rw [h, hL]

theorem fbwn_principal {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    (principalReloc M).card = 2 ∧
      ∀ x ∈ principalReloc M, ∀ y ∈ principalReloc M, x ≠ y →
        Consecutive (extPts M ∪ principalReloc M) x y := by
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
  obtain ⟨⟨f, ⟨hfinj, hfmap⟩, hReq⟩, -⟩ := std_principalReloc_spec hMv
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
  refine ⟨hRcard, fun x hx y hy hxy => ⟨hxy, ?_⟩⟩
  have hmemT := hTmem x hx y hy hxy
  obtain ⟨⟨hx1, hx2⟩, hxn⟩ := hRang x hx
  obtain ⟨⟨hy1, hy2⟩, hyn⟩ := hRang y hy
  have hxT : x ∈ T := Finset.mem_union_right _ hx
  have hyT : y ∈ T := Finset.mem_union_right _ hy
  rcases lt_trichotomy (cw (center A) a x) (cw (center A) a y) with h | h | h
  · exact Or.inl (fbwn_next hTnc hcT hb hb' hmemT hyT hxy h hx1 hy2)
  · exact absurd (mlg_eq_of_cw (hxn.trans hyn.symm) h) hxy
  · refine Or.inr (fbwn_next hTnc hcT hb hb' (fun z hz => ?_) hxT hxy.symm h hy1 hx2)
    rcases hmemT z hz with h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
