module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: the walkers of the locked symmetric five-point set are b and b'

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_locked_walkers` | PROVED |
| helper: clockwise angles read from a reference point | `fslw_if` | PROVED |

Proof. All points lie on `SEC`, so `footSet A = A` and `fiveWalker A = walkersOnSEC5 A`. The
axis reflection carries `α` to `β` (`alphaSeq_frame`), so `mu b' = mu b`, `mu c' = mu c` and
`alphaMin A = betaMin A`: `A` is not Uni-aperiodic. The clockwise order is `a, b, c, c', b'`
(angles `0 < 2π/5 < θ < 2π - θ < 8π/5`). The class of `c` is proper (`A` is locked, so it has two
classes) and non-movable: `a, b, b'` lie in the open half-plane `dot (a - o) (· - o) > 0`
(`lcl_nonmovable_halfplane`). So `A` is Aperiodic (`lcl_periodic_movable`), hence Bi-aperiodic;
its classes have at most two points (`lcl_bi_axis`), so they are `{a}`, `{b, b'}`, `{c, c'}`, and
`{c, c'}` is the only non-movable class (`lcl_bi_nonmovable_shape`). The analogous pairs are not
antipodal (`cw b b' = 6π/5`, `cw c c' = 2π - 2θ`), so `FiveBiWalkerCase A` fails and the walkers
are `pickClass A (IsUnlocking A)`. `{b, b'}` is unlocking (`b` precedes `c`); `{a}` is not (its
neighbours `b, b'` have a movable class), nor is `{c, c'}`. The hypothesis `θ ≠ 4π/5` and the
fixed point `a` of the reflection are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle from `x` to `y`, read from a reference point `a`. -/
theorem fslw_if (o a x y : P) :
    cw o x y = if cw o a x ≤ cw o a y then cw o a y - cw o a x
      else cw o a y - cw o a x + 2 * Real.pi := by
  split_ifs with h
  · exact mht_cw_ge h
  · exact mht_cw_lt (not_le.1 h)

theorem fsl_locked_walkers {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {v : P} (hv : IsAxis A v) {a b c : P} {θ : ℝ}
    (hA : A = {a, b, c, reflect (center A) v c, reflect (center A) v b})
    (ha : reflect (center A) v a = a)
    (hb : cw (center A) a b = 2 * Real.pi / 5) (hc : cw (center A) a c = θ)
    (hc' : cw (center A) a (reflect (center A) v c) = 2 * Real.pi - θ)
    (hb' : cw (center A) a (reflect (center A) v b) = 2 * Real.pi - 2 * Real.pi / 5)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) (hθ3 : θ ≠ 4 * Real.pi / 5)
    (hl : IsLocked A) :
    fiveWalker A = {b, reflect (center A) v b} := by
  have _u := ha
  have _u' := hθ3
  have hpi := Real.pi_pos
  have hr := ft_radius_pos hS
  have hC : ¬ IsCoRadial A := hS.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  -- the axis reflection keeps the angle sequences
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv.1
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center A) (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect (center A) v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hv.2]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  have hrA : ∀ x ∈ A, reflect (center A) v x ∈ A := by
    intro x hx
    rw [← hFv, ← hFS]
    exact Finset.mem_image_of_mem _ hx
  have hal : ∀ x ∈ A, alphaSeq A (reflect (center A) v x) = betaSeq A x := by
    intro x hx
    have := alphaSeq_frame F hne hC hx
    rwa [ite_eq_right hdet, hFS, hFv] at this
  have hmu : ∀ x ∈ A, mu A (reflect (center A) v x) = mu A x := by
    intro x hx
    have h := hal x hx
    simp only [mu, betaSeq] at h ⊢
    rw [h, List.reverse_reverse, min_comm]
  have haA : a ∈ A := by rw [hA]; simp
  have hbA : b ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  have hmin : alphaMin A = betaMin A := lcl_min_eq hne (lcl_img_eq hC haA (hrA a haA) (hal a haA))
  have hmub := hmu b hbA
  have hmuc := hmu c hcA
  -- name the reflected points
  obtain ⟨b', hb'e⟩ : ∃ b', reflect (center A) v b = b' := ⟨_, rfl⟩
  obtain ⟨c', hc'e⟩ : ∃ c', reflect (center A) v c = c' := ⟨_, rfl⟩
  rw [hb'e, hc'e] at hA
  rw [hb'e] at hb' hmub ⊢
  rw [hc'e] at hc' hmuc
  have hc'A : c' ∈ A := by rw [hA]; simp
  have hb'A : b' ∈ A := by rw [hA]; simp
  have hmem : ∀ z ∈ A, z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b' := by
    intro z hz
    rw [hA] at hz
    simpa using hz
  have haa : cw (center A) a a = 0 := fc_cw_self _ _
  have hdi : ∀ x y : P, cw (center A) a x ≠ cw (center A) a y → x ≠ y :=
    fun x y h e => h (by rw [e])
  have hab : a ≠ b := hdi a b (by rw [haa, hb]; intro h; linarith)
  have hac : a ≠ c := hdi a c (by rw [haa, hc]; intro h; linarith)
  have hac' : a ≠ c' := hdi a c' (by rw [haa, hc']; intro h; linarith)
  have hab' : a ≠ b' := hdi a b' (by rw [haa, hb']; intro h; linarith)
  have hbc : b ≠ c := hdi b c (by rw [hb, hc]; intro h; linarith)
  have hbc' : b ≠ c' := hdi b c' (by rw [hb, hc']; intro h; linarith)
  have hbb' : b ≠ b' := hdi b b' (by rw [hb, hb']; intro h; linarith)
  have hcc' : c ≠ c' := hdi c c' (by rw [hc, hc']; intro h; linarith)
  have hcb' : c ≠ b' := hdi c b' (by rw [hc, hb']; intro h; linarith)
  have hc'b' : c' ≠ b' := hdi c' b' (by rw [hc', hb']; intro h; linarith)
  -- the clockwise successors
  have nxt : ∀ y m : P, m ∈ A → m ≠ y →
      (∀ z ∈ A, z ≠ y → cw (center A) y m ≤ cw (center A) y z) → cwNext A y = m :=
    fun y m hm hmy h => fc_next_eq hC (Finset.mem_erase.2 ⟨hmy, hm⟩)
      (fun z hz => h z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
  have na : cwNext A a = b := nxt a b hbA hab.symm (by
    intro z hz hzy
    rw [fslw_if (center A) a a b, fslw_if (center A) a a z]
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hzy ⊢ <;> (try exact absurd rfl hzy) <;>
      simp only [haa, hb, hc, hc', hb'] <;> split_ifs <;> linarith)
  have nb : cwNext A b = c := nxt b c hcA hbc.symm (by
    intro z hz hzy
    rw [fslw_if (center A) a b c, fslw_if (center A) a b z]
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hzy ⊢ <;> (try exact absurd rfl hzy) <;>
      simp only [haa, hb, hc, hc', hb'] <;> split_ifs <;> linarith)
  have nc : cwNext A c = c' := nxt c c' hc'A hcc'.symm (by
    intro z hz hzy
    rw [fslw_if (center A) a c c', fslw_if (center A) a c z]
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hzy ⊢ <;> (try exact absurd rfl hzy) <;>
      simp only [haa, hb, hc, hc', hb'] <;> split_ifs <;> linarith)
  have nc' : cwNext A c' = b' := nxt c' b' hb'A hc'b'.symm (by
    intro z hz hzy
    rw [fslw_if (center A) a c' b', fslw_if (center A) a c' z]
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hzy ⊢ <;> (try exact absurd rfl hzy) <;>
      simp only [haa, hb, hc, hc', hb'] <;> split_ifs <;> linarith)
  have nb' : cwNext A b' = a := nxt b' a haA hab' (by
    intro z hz hzy
    rw [fslw_if (center A) a b' a, fslw_if (center A) a b' z]
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hzy ⊢ <;> (try exact absurd rfl hzy) <;>
      simp only [haa, hb, hc, hc', hb'] <;> split_ifs <;> linarith)
  -- analogy classes
  have hself : ∀ x ∈ A, x ∈ analogyClass A x := fun x hx => Finset.mem_filter.2 ⟨hx, rfl⟩
  have hcleq : ∀ x y : P, mu A x = mu A y → analogyClass A x = analogyClass A y := by
    intro x y h
    unfold analogyClass
    rw [h]
  have hc'c : c' ∈ analogyClass A c := Finset.mem_filter.2 ⟨hc'A, hmuc⟩
  have hproper : analogyClass A c ≠ A := by
    intro h
    have h1 : numClasses A ≤ 1 := by
      unfold numClasses
      apply Finset.card_le_one.2
      intro p hp q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      rw [← h] at hx hy
      exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
    have := hl.1
    omega
  have hnp : ∀ x ∈ A, 0 < ‖(⟨(x - center A).ofLp 0, (x - center A).ofLp 1⟩ : ℂ)‖ := by
    intro x hx
    apply norm_pos_iff.2
    intro h0
    apply fc_sec_ne hr (hsec x hx)
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact sub_eq_zero.1 (mlg_pt_ext (by simpa using h1) (by simpa using h2))
  have hdot : ∀ x ∈ A, 0 < Real.cos (cw (center A) a x) → 0 < dot (a - center A) (x - center A) := by
    intro x hx hcos
    rw [← mlg_cos_cw (fc_sec_ne hr (hsec a haA)) (fc_sec_ne hr (hsec x hx))]
    exact mul_pos hcos (mul_pos (hnp a haA) (hnp x hx))
  have hnmc : ¬ IsMovable A (analogyClass A c) := by
    rw [lcl_nonmovable_halfplane hS hsec ⟨c, hcA, rfl⟩ hproper]
    refine ⟨a - center A, fun x hx => ?_⟩
    obtain ⟨hxA, hxn⟩ := Finset.mem_sdiff.1 hx
    rcases hmem x hxA with h | h | h | h | h <;> rw [h] at hxn ⊢
    · exact hdot a haA (by rw [haa, Real.cos_zero]; norm_num)
    · exact hdot b hbA (by rw [hb]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · exact absurd (hself c hcA) hxn
    · exact absurd hc'c hxn
    · refine hdot b' hb'A ?_
      rw [hb', ← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hap : IsAperiodic A := by
    change period A = A.card
    by_contra hne'
    exact hnmc (lcl_periodic_movable hS hsec (lt_of_le_of_ne Finset.card_image_le hne') hl.1 hcA)
  have hBi : IsBiAperiodic A := ⟨hap, hmin⟩
  obtain ⟨w, -, hclw⟩ := lcl_bi_axis hS hsec hBi
  have hcl2 : ∀ x ∈ A, (analogyClass A x).card ≤ 2 := by
    intro x hx
    rw [hclw x hx]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hpair : ∀ x y : P, x ∈ A → y ∈ A → x ≠ y → mu A y = mu A x →
      analogyClass A x = {x, y} := by
    intro x y hx hy hxy hm
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.2 ⟨hself x hx,
        Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hy, hm⟩)⟩
    · rw [Finset.card_pair hxy]
      exact hcl2 x hx
  have hclb : analogyClass A b = {b, b'} := hpair b b' hbA hb'A hbb' hmub
  have hclc : analogyClass A c = {c, c'} := hpair c c' hcA hc'A hcc' hmuc
  have hclb' : analogyClass A b' = {b, b'} := (hcleq b' b hmub).trans hclb
  have hclc' : analogyClass A c' = {c, c'} := (hcleq c' c hmuc).trans hclc
  have hcla : ∀ y ∈ analogyClass A a, y = a := by
    intro y hy
    obtain ⟨hyA, hym⟩ := Finset.mem_filter.1 hy
    have hay : a ∈ analogyClass A y := Finset.mem_filter.2 ⟨haA, hym.symm⟩
    rcases hmem y hyA with h | h | h | h | h <;> rw [h] at hay ⊢
    · rw [hclb] at hay; simp [hab, hab'] at hay
    · rw [hclc] at hay; simp [hac, hac'] at hay
    · rw [hclc'] at hay; simp [hac, hac'] at hay
    · rw [hclb'] at hay; simp [hab, hab'] at hay
  -- the unique non-movable class is `{c, c'}`
  have hsh := (lcl_bi_nonmovable_shape hS hsec hBi hcA hnmc).2
  have hmb : IsMovable A (analogyClass A b) := by
    by_contra h
    have h1 := hsh b hbA h
    have h2 := hself b hbA
    rw [h1, hclc] at h2
    simp [hbc, hbc'] at h2
  have hunlb : IsUnlocking A (analogyClass A b) :=
    ⟨hl, hmb, b, hself b hbA, c, hcA, ⟨hbc, Or.inl nb⟩, hnmc⟩
  have hunl : ∀ z ∈ A, IsUnlocking A (analogyClass A z) →
      analogyClass A z = analogyClass A b := by
    rintro z - ⟨-, hmov, x, hx, y, hy, hcons, hnm⟩
    have hyc : y = c ∨ y = c' := by
      have h2 := hself y hy
      rw [hsh y hy hnm, hclc] at h2
      simpa using h2
    obtain ⟨hxA, hxm⟩ := Finset.mem_filter.1 hx
    rw [hcleq z x hxm.symm] at hmov ⊢
    rcases hmem x hxA with h | h | h | h | h <;> rw [h] at hmov hcons ⊢
    · exfalso
      obtain ⟨-, h1 | h1⟩ := hcons
      · rw [na] at h1
        rcases hyc with rfl | rfl
        · exact hbc h1
        · exact hbc' h1
      · rcases hyc with rfl | rfl
        · rw [nc] at h1; exact hac' h1.symm
        · rw [nc'] at h1; exact hab' h1.symm
    · exact absurd hmov hnmc
    · rw [hcleq c' c hmuc] at hmov; exact absurd hmov hnmc
    · exact hcleq b' b hmub
  have hpick : pickClass A (IsUnlocking A) = analogyClass A b := by
    have hne2 : (A.filter fun x => IsUnlocking A (analogyClass A x)).Nonempty :=
      ⟨b, Finset.mem_filter.2 ⟨hbA, hunlb⟩⟩
    unfold pickClass
    rw [dite_eq_left hne2]
    obtain ⟨z, hz, hzm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne2.image (mu A)))
    obtain ⟨hzA, hzQ⟩ := Finset.mem_filter.1 hz
    rw [← hzm]
    exact hunl z hzA hzQ
  -- not the Bi-aperiodic walker case: the analogous pairs are not antipodal
  have hnFB : ¬ FiveBiWalkerCase A := by
    rintro ⟨-, -, x, hx, y, hy, hxy, hmxy, hant⟩
    have hpi' : cw (center A) x y = Real.pi := by
      have e : y = center A - (x - center A) := by
        obtain ⟨-, -, h⟩ := hant
        rw [h]; abel
      rw [e]
      exact mht_cw_pi (fc_sec_ne hr (hsec x hx))
    have hyx : y ∈ analogyClass A x := Finset.mem_filter.2 ⟨hy, hmxy.symm⟩
    rcases hmem x hx with h | h | h | h | h <;> rw [h] at hyx hpi' hxy
    · exact hxy (hcla y hyx).symm
    · rw [hclb] at hyx
      have hy' : y = b' := by simpa [Ne.symm hxy] using hyx
      rw [hy', fslw_if (center A) a b b', hb, hb'] at hpi'
      split_ifs at hpi' <;> linarith
    · rw [hclc] at hyx
      have hy' : y = c' := by simpa [Ne.symm hxy] using hyx
      rw [hy', fslw_if (center A) a c c', hc, hc'] at hpi'
      split_ifs at hpi' <;> linarith
    · rw [hclc'] at hyx
      have hy' : y = c := by simpa [Ne.symm hxy] using hyx
      rw [hy', fslw_if (center A) a c' c, hc, hc'] at hpi'
      split_ifs at hpi' <;> linarith
    · rw [hclb'] at hyx
      have hy' : y = b := by simpa [Ne.symm hxy] using hyx
      rw [hy', fslw_if (center A) a b' b, hb, hb'] at hpi'
      split_ifs at hpi' <;> linarith
  -- the walkers
  have hfoot : ∀ x ∈ A, foot A x = x := fun x hx => mlg_foot_self hr (hsec x hx)
  have hfs : footSet A = A := by
    show A.image (foot A) = A
    rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  have hW5 : walkersOnSEC5 A = analogyClass A b := by
    unfold walkersOnSEC5
    rw [ite_eq_right (by rintro ⟨-, hU⟩; exact hU.2 hmin), ite_eq_right (by rintro ⟨-, h⟩; exact hnFB h)]
    unfold walkersOnSEC
    rw [ite_eq_right (not_le.2 hl.1), ite_eq_right (not_not.2 hl), ite_eq_right (by omega)]
    exact hpick
  show A.filter (fun x => foot A x ∈ walkersOnSEC5 (footSet A)) = _
  rw [hfs, hW5, ← hclb]
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rwa [hfoot x hx] at h
  · intro h
    have hx := (Finset.mem_filter.1 h).1
    exact ⟨hx, by rwa [hfoot x hx]⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
