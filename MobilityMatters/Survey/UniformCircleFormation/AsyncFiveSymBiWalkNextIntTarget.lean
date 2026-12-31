module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextPrincipal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTValid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: the targets of the internal points of the middle configuration

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `fbwn_int_target` | PROVED |

The two principal midpoints divide the half-circle between the antipodal external points
into three equal gaps. Their axis passes through the first external point, so the target
pentagon is anchored there. Clockwise order assigns its third and fourth vertices to
the two walkers, both before and after their radial move.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For a non-co-radial set `S = {a, b, x, y, e}` whose clockwise angles from `a` are `0 < π/2 = b < x < y < 3π/2 = e`, the clockwise successor map is the cycle `a → b → x → y → e → a`. -/
private theorem fbit_cycle {S : Finset P} {a b x y e : P}
    (hC : ¬ IsCoRadial S) (hS : S = {a, b, x, y, e})
    (hb : cw (center S) a b = Real.pi / 2)
    (he : cw (center S) a e = 2 * Real.pi - Real.pi / 2)
    (hx : Real.pi / 2 < cw (center S) a x)
    (hxy : cw (center S) a x < cw (center S) a y)
    (hy : cw (center S) a y < 2 * Real.pi - Real.pi / 2) :
    cwNext S a = b ∧ cwNext S b = x ∧ cwNext S x = y ∧
      cwNext S y = e ∧ cwNext S e = a := by
  have hpi := Real.pi_pos
  have ha0 := fc_cw_self (center S) a
  have hm : ∀ z ∈ S, z = a ∨ z = b ∨ z = x ∨ z = y ∨ z = e := by
    intro z hz
    simpa only [hS, Finset.mem_insert, Finset.mem_singleton] using hz
  have haS : a ∈ S := by rw [hS]; simp
  have hbS : b ∈ S := by rw [hS]; simp
  have hxS : x ∈ S := by rw [hS]; simp
  have hyS : y ∈ S := by rw [hS]; simp
  have heS : e ∈ S := by rw [hS]; simp
  refine ⟨fsla_next hC haS hbS (by rw [ha0, hb]; linarith) ?_,
    fsla_next hC hbS hxS (by rw [hb]; linarith) ?_,
    fsla_next hC hxS hyS hxy ?_, fsla_next hC hyS heS (by rw [he]; linarith) ?_,
    fsla_next_wrap hC haS heS (by rw [he]; linarith) ?_⟩
  all_goals
    intro z hz
    first
    | intro hlt
      rcases hm z hz with h | h | h | h | h <;> subst z <;> linarith
    | rcases hm z hz with h | h | h | h | h <;> subst z <;> linarith

/-- If `T = {a, b, x, y, e}` has clockwise angles `b = π/2`, `e = 3π/2` and `π/2 < x < y < 3π/2` from `a`, and `x` and `y` are both midpoints in `T`, then `x` and `y` lie at clockwise angles `5π/6` and `7π/6` from `a`, `{x, y}` is an analogy class of `T`, and `T` has 5 elements. -/
private theorem fbit_midpoints {T : Finset P} {a b x y e : P}
    (hT : T = {a, b, x, y, e}) (hC : ¬ IsCoRadial T)
    (hne : ∀ z ∈ T, z ≠ center T)
    (hb : cw (center T) a b = Real.pi / 2)
    (he : cw (center T) a e = 2 * Real.pi - Real.pi / 2)
    (hx : Real.pi / 2 < cw (center T) a x)
    (hxy : cw (center T) a x < cw (center T) a y)
    (hy : cw (center T) a y < 2 * Real.pi - Real.pi / 2)
    (hmx : IsMidpointIn T x) (hmy : IsMidpointIn T y) :
    cw (center T) a x = 5 * Real.pi / 6 ∧
    cw (center T) a y = 7 * Real.pi / 6 ∧
    IsAnalogyClass T {x, y} ∧ T.card = 5 := by
  have hpi := Real.pi_pos
  have ha0 := fc_cw_self (center T) a
  have haT : a ∈ T := by rw [hT]; simp
  have hbT : b ∈ T := by rw [hT]; simp
  have hxT : x ∈ T := by rw [hT]; simp
  have hyT : y ∈ T := by rw [hT]; simp
  have heT : e ∈ T := by rw [hT]; simp
  obtain ⟨n₀, n₁, n₂, n₃, n₄⟩ := fbit_cycle hC hT hb he hx hxy hy
  have hcard : T.card = 5 := by
    have hd {u v : P} (h : cw (center T) a u < cw (center T) a v) : u ≠ v :=
      fun h' => h.ne (congrArg _ h')
    rw [hT]
    simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      hd (show cw (center T) a a < cw (center T) a b by linarith),
      hd (show cw (center T) a a < cw (center T) a x by linarith),
      hd (show cw (center T) a a < cw (center T) a y by linarith),
      hd (show cw (center T) a a < cw (center T) a e by linarith),
      hd (show cw (center T) a b < cw (center T) a x by linarith),
      hd (show cw (center T) a b < cw (center T) a y by linarith),
      hd (show cw (center T) a b < cw (center T) a e by linarith),
      hd hxy, hd (show cw (center T) a x < cw (center T) a e by linarith),
      hd (show cw (center T) a y < cw (center T) a e by linarith),
      or_false, not_false_eq_true, Finset.card_singleton]
  have hθ {p q : P} (hp : p ∈ T) (hq : q ∈ T)
      (h : cw (center T) p q ≤ Real.pi) := mlg_theta_eq_cw T (hne p hp) (hne q hq) h
  have hab : theta T a b = Real.pi / 2 := by rw [hθ haT hbT (by linarith), hb]
  have hbx : theta T b x = cw (center T) a x - Real.pi / 2 := by
    have h := mht_cw_ge (e := a) (p := b) (q := x) (by linarith)
    rw [hθ hbT hxT (by rw [h]; linarith), h, hb]
  have hxy' : theta T x y = cw (center T) a y - cw (center T) a x := by
    have h := mht_cw_ge hxy.le
    rw [hθ hxT hyT (by rw [h]; linarith), h]
  have hye : theta T y e = 2 * Real.pi - Real.pi / 2 - cw (center T) a y := by
    have h := mht_cw_ge (e := a) (p := y) (q := e) (by linarith)
    rw [hθ hyT heT (by rw [h]; linarith), h, he]
  have hea : theta T e a = Real.pi / 2 := by
    have h := mht_cw_lt (e := a) (p := e) (q := a) (by linarith)
    rw [hθ heT haT (by rw [h]; linarith), h, ha0, he]
    ring
  have hm₁ := (fr_midpoint_iff hC hxT hbT n₁).1 hmx
  have hm₂ := (fr_midpoint_iff hC hyT hxT n₂).1 hmy
  rw [n₂, hxy', hbx] at hm₁
  rw [n₃, hye, hxy'] at hm₂
  have hx' : cw (center T) a x = 5 * Real.pi / 6 := by linarith
  have hy' : cw (center T) a y = 7 * Real.pi / 6 := by linarith
  rw [hx'] at hbx
  rw [hx', hy'] at hxy'
  rw [hy'] at hye
  have hbGap : theta T b x = Real.pi / 3 := by linarith
  have hxyGap : theta T x y = Real.pi / 3 := by linarith
  have heGap : theta T y e = Real.pi / 3 := by linarith
  have αa := fsla_alpha5 hcard n₀ n₁ n₂ n₃ n₄
  have αb := fsla_alpha5 hcard n₁ n₂ n₃ n₄ n₀
  have αx := fsla_alpha5 hcard n₂ n₃ n₄ n₀ n₁
  have αy := fsla_alpha5 hcard n₃ n₄ n₀ n₁ n₂
  have αe := fsla_alpha5 hcard n₄ n₀ n₁ n₂ n₃
  simp only [hab, hbGap, hxyGap, heGap, hea] at αa αb αx αy αe
  have hrx : (alphaSeq T x).reverse =
      [Real.pi / 3, Real.pi / 2, Real.pi / 2, Real.pi / 3, Real.pi / 3] := by rw [αx]; rfl
  have hμ : mu T y = mu T x := by
    unfold mu betaSeq
    rw [show alphaSeq T y = (alphaSeq T x).reverse from αy.trans hrx.symm,
      List.reverse_reverse, min_comm]
  refine ⟨hx', hy', ⟨x, hxT, ?_⟩, hcard⟩
  ext z
  simp only [analogyClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hxT, rfl⟩
    · exact ⟨hyT, hμ⟩
  · rintro ⟨hz, hzμ⟩
    have hcases := osc_alpha_cases hzμ.symm
    have hz' : z = a ∨ z = b ∨ z = x ∨ z = y ∨ z = e := by simpa [hT] using hz
    rcases hz' with rfl | rfl | rfl | rfl | rfl
    · rw [αa, hrx, αx] at hcases
      rcases hcases with h | h <;> have := (fsla_list5.1 h).1 <;> linarith
    · rw [αb, hrx, αx] at hcases
      rcases hcases with h | h <;> obtain ⟨h1, h2, h3, h4, h5⟩ := fsla_list5.1 h <;> linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [αe, hrx, αx] at hcases
      rcases hcases with h | h <;> have := (fsla_list5.1 h).1 <;> linarith

/-- If `S = {a, b, x, y, e}` lies on its smallest enclosing circle with positive radius, `b` and `e` sit at clockwise angles `π/2` and `3π/2` from `a`, and `x`, `y` at `θ` and `2π − θ` with `0 < θ`, then `S` has an axis of symmetry through `a`: the reflection in the line through the centre and `a` fixes `S`. -/
private theorem fbit_axis {S : Finset P} {a b x y e : P} {θ : ℝ}
    (hS : S = {a, b, x, y, e}) (hon : ∀ z ∈ S, OnSEC S z) (hr : 0 < radius S)
    (hb : cw (center S) a b = Real.pi / 2)
    (he : cw (center S) a e = 2 * Real.pi - Real.pi / 2)
    (hx : cw (center S) a x = θ) (hy : cw (center S) a y = 2 * Real.pi - θ)
    (hθ : 0 < θ) : HasAxis S ∧ OnSomeAxis S a := by
  have haS : a ∈ S := by rw [hS]; simp
  have hbS : b ∈ S := by rw [hS]; simp
  have hxS : x ∈ S := by rw [hS]; simp
  have hyS : y ∈ S := by rw [hS]; simp
  have heS : e ∈ S := by rw [hS]; simp
  let v := a - center S
  have hv : v ≠ 0 := sub_ne_zero.2 (fc_sec_ne hr (hon a haS))
  have hs := axf_dot_ne hv
  have hline : OnLine (center S) v a := by change cross v v = 0; simp [cross]; ring
  let R := reflect (center S) v
  have ha : R a = a := axf_fix hs hline
  have hpair {p q : P} (hp : p ∈ S) (hq : q ∈ S) (hp0 : cw (center S) a p ≠ 0)
      (hqang : cw (center S) a q = 2 * Real.pi - cw (center S) a p) : R p = q := by
    apply mlg_eq_of_cw (p := a)
    · rw [← dist_eq_norm, ← dist_eq_norm, fslv_reflect_dist hv]
      exact (hon p hp).trans (hon q hq).symm
    · have h := axf_cw hs (fc_sec_ne hr (hon a haS)) (fc_sec_ne hr (hon p hp))
      change cw (center S) (R a) (R p) = _ at h
      rwa [ha, fsas_swap hp0, ← hqang] at h
  have hbe := hpair hbS heS (by rw [hb]; linarith [Real.pi_pos]) (by rw [he, hb])
  have hxy := hpair hxS hyS (by rw [hx]; exact hθ.ne') (by rw [hy, hx])
  have hyx : R y = x := by rw [← hxy]; exact axf_invol hs x
  have heb : R e = b := by rw [← hbe]; exact axf_invol hs b
  have hax : IsAxis S v := by
    refine ⟨hv, ?_⟩
    change S.image R = S
    rw [hS]
    simp only [Finset.image_insert, Finset.image_singleton, ha, hbe, hxy, hyx, heb]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact ⟨⟨v, hax⟩, ⟨v, hax, hline⟩⟩

/-- On an all-external set, extract the polygon isomorphism from the target map. -/
private theorem fbit_anchored {S : Finset P} (hS : IsValid S)
    (hon : ∀ x ∈ S, OnSEC S x) (hax : HasAxis S) {a : P} (ha : a ∈ S)
    (haxis : OnSomeAxis S a) :
    ∃ (φ : ℝ) (τ : P → P),
      IsOrderIso S ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) τ ∧
      (∀ x ∈ S, OnSomeAxis S x → τ x = x) ∧ (∀ x ∈ S, target S x = τ x) := by
  obtain ⟨f, hf⟩ := lct_axis_exists_target hS hon hax
  have htarget := ft_target_eq hS hf
  obtain ⟨σ, φ, τ, -, hσ, hτ, hcomp, hcase⟩ := hf
  rw [acc_primeSet (ft_radius_pos hS) hon] at hτ hcase
  have hext : extPts S = S := Finset.filter_true_of_mem hon
  rw [hext] at hσ
  refine ⟨φ, τ, hτ, ?_, fun x hx => by rw [htarget x hx, hcomp x hx, hσ x hx]⟩
  rcases hcase with h | h | h | h
  · exact (h.1 hax).elim
  · exact (h.1 hax).elim
  · exact h.2.2
  · exact (h.2.1 ⟨a, ha, haxis⟩).elim

/-- For a valid five-point set `S` on its smallest enclosing circle, with an axis through `a ∈ S`, the target of the `k`-th point clockwise from `a` (`k < 5`) lies on the circle at clockwise angle `2kπ/5` from `a`. -/
private theorem fbit_target_angles {S : Finset P} (hS : IsValid S) (hn : S.card = 5)
    (hon : ∀ x ∈ S, OnSEC S x) (hax : HasAxis S) {a : P} (ha : a ∈ S)
    (haxis : OnSomeAxis S a) (k : ℕ) (hk : k < 5) :
    OnSEC S (target S (cwSeq S a k)) ∧
      cw (center S) a (target S (cwSeq S a k)) = 2 * k * Real.pi / 5 := by
  obtain ⟨φ, τ, hτ, hfix, heq⟩ := fbit_anchored hS hon hax ha haxis
  rw [hn] at hτ
  have hτa := hfix a ha haxis
  have hmem := fc_seq_mem ha k
  rw [heq _ hmem]
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hτ.1.mapsTo hmem)
    rw [← hi]
    show dist _ _ = _
    rw [dist_eq_norm]
    exact acc_poly_norm _ (ft_radius_pos hS).le _ _ _
  · obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 (hτ.1.mapsTo ha)
    rw [hτa] at hia
    rw [fslt_iso_seq hτ ha k, hτa, ← hia,
      fslt_poly_seq (center S) (ft_radius_pos hS) φ (by norm_num) (Finset.mem_range.1 hi) hk]
    exact acc_poly_w (center S) (ft_radius_pos hS) φ (by norm_num) i hk

/-- Replacing the walkers of a five-point all-external set `A` by their antipodal feet (`antiFoot`) gives a valid five-point set `M` with the same centre and radius, whose external points are `A \ fiveWalker A` and whose internal points are the images of the walkers; every point of `M` lies on the circle or on the radius-third circle. -/
private theorem fbit_middle {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hW : (fiveWalker A).Nonempty)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    IsValid M ∧ M.card = 5 ∧ center M = center A ∧ radius M = radius A ∧
    extPts M = A \ fiveWalker A ∧ intPts M = (fiveWalker A).image (antiFoot A) ∧
    (∀ x ∈ M, OnSEC M x ∨ OnSEC3 M x) := by
  have hAwait := ft_waiting (ft_radius_pos hval) hon ⟨rfl, rfl⟩
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := Finset.card_pos.2 ((ft_valid_nonempty hval).image _)
    by_contra h
    exact hW.ne_empty (fiveWalker_none A hn hval hAwait (by omega))
  have hMov := fiveWalker_movable A hn hval hAwait hon hk
  obtain ⟨x, hx, hWx⟩ := hMov.1
  have hsub : fiveWalker A ⊆ A := by rw [hWx]; exact Finset.filter_subset _ _
  obtain ⟨himg, hinj, hray, hcenter, hnc, hhalf, hsec, -, -, hI, hE, -⟩ :=
    movable_class_radial_geometry hval hon hMov
  subst M
  have hcard : ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)).card = 5 := by
    rw [← himg, Finset.card_image_of_injOn hinj, hn]
  have hs : (A \ fiveWalker A).Nonempty := by
    by_contra h
    have he : A \ fiveWalker A = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    exact hMov.2.1 (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 he))
  obtain ⟨e, he⟩ := hs
  have hr : radius ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = radius A := by
    have h := (fc_ext_mem (hE.symm ▸ he)).2
    exact h.symm.trans (hcenter.symm ▸ hon e (Finset.mem_sdiff.1 he).1)
  have hmu := walkers_radial_mu hcenter hval.2.1 hnc (show 2 ≤ A.card by omega) himg hinj hray
  refine ⟨⟨by omega, hnc, hhalf, Or.inr ⟨?_, ?_⟩⟩, hcard, hcenter, hr, hE, hI, hsec⟩
  · intro z hz hlt
    unfold InInt3 at hlt
    rw [hr] at hlt
    rcases hsec z hz with h | h
    · unfold OnSEC at h
      rw [hr] at h
      linarith [ft_radius_pos hval]
    · unfold OnSEC3 at h
      rw [hr] at h
      linarith
  · intro p hp q hq
    rw [hI] at hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    have hu' := hmu u (hsub hu)
    have hv' := hmu v (hsub hv)
    simp only [hu, hv, ite_true] at hu' hv'
    rw [hu', hv']
    rw [hWx] at hu hv
    exact (Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm

/-- In the Bi walker case of five robots in ASYNC (Flocchini2017Uniform, Thm 5.4.3, pp. 73–75), let `M` be the middle configuration obtained by moving the walkers of `A` radially to their antipodal feet. Then the targets of the internal points of `M` are exactly the targets in `A` of the walkers, and these form a relocation of `M`. -/
theorem fbwn_int_target {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    (intPts M).image (target M) = (fiveWalker A).image (target A) ∧
      IsRelocation M ((fiveWalker A).image (target A)) := by
  obtain ⟨a, b, e, c, d, θ, ha, hb, he, hc, hd, hmem, βb, βc, βd, βe, hθ₁, hθ₂, hW⟩ :=
    fbwn_shape hn hval hon hcase
  have hpi := Real.pi_pos
  have βa := fc_cw_self (center A) a
  have hA : A = {a, b, c, d, e} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hmem z, by rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
  have hWeq : fiveWalker A = {c, d} := by ext z; simpa using hW z
  obtain ⟨hMv, hMc, hMo, hMr, hE, hI, hMsec⟩ :=
    fbit_middle hn hval hon ⟨c, (hW c).2 (Or.inl rfl)⟩ hM
  have hEeq : extPts M = {a, b, e} := by
    rw [hE, hWeq, hA]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · intro hz
      refine ⟨by tauto, ?_⟩
      intro hz'
      rcases hz with h | h | h <;> subst z <;> rcases hz' with h | h <;>
        have hh := congrArg (cw (center A) a) h <;>
        simp only [βa, βb, βc, βd, βe] at hh <;> linarith
  let u := antiFoot A c
  let v := antiFoot A d
  have hIeq : intPts M = {u, v} := by rw [hI, hWeq, Finset.image_insert, Finset.image_singleton]
  have hu : u ∈ intPts M := by rw [hIeq]; simp
  have hv : v ∈ intPts M := by rw [hIeq]; simp
  have βu : cw (center A) a u = θ := by
    unfold cw at βc ⊢
    rwa [mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub (ft_radius_pos hval) (hon c hc))]
  have βv : cw (center A) a v = 2 * Real.pi - θ := by
    unfold cw at βd ⊢
    rwa [mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub (ft_radius_pos hval) (hon d hd))]
  have huv : u ≠ v := fun h => by linarith [congrArg (cw (center A) a) h]
  have hMshape : M = {a, b, u, v, e} := by
    have hsplit : extPts M ∪ intPts M = M := Finset.filter_union_filter_not_eq _ _
    rw [← hsplit, hEeq, hIeq]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  let R := principalReloc M
  let T := extPts M ∪ R
  have hP : IsPrincipalRelocation M R := std_principalReloc_spec hMv
  obtain ⟨f, hf, hRf⟩ := hP.1
  have hRpair : R = {f u, f v} := by rw [hRf, hIeq, Finset.image_insert, Finset.image_singleton]
  have hfuv : f u ≠ f v := fun h => huv (hf.1 hu hv h)
  have hangle {z : P} (hz : z ∈ intPts M)
      (h₁ : Real.pi / 2 < cw (center A) a z)
      (h₂ : cw (center A) a z < 2 * Real.pi - Real.pi / 2) :
      Real.pi / 2 < cw (center A) a (f z) ∧ cw (center A) a (f z) < 2 * Real.pi - Real.pi / 2 := by
    have h := (hf.2 z hz).2
    rw [hMo] at h
    exact fbwn_sector βb βe h₁ h₂ h (by rw [hEeq]; simp) (by rw [hEeq]; simp)
  have hfu := hangle hu (by linarith) (by linarith)
  have hfv := hangle hv (by linarith) (by linarith)
  obtain ⟨hTv, hTon⟩ := std_relocation_valid hMv hP.1
  have honT : ∀ z ∈ T, OnSEC M z := by
    change ∀ z ∈ extPts M ∪ R, OnSEC M z
    rw [hRf]
    exact fc_union_onSEC hf
  obtain ⟨hTo, hTr⟩ := ft_center_radius (T := T) (ft_valid_nonempty hMv) Finset.subset_union_left honT
  have hTosec {z : P} (hz : z ∈ T) : dist z (center A) = radius A := by
    have h : dist z (center M) = radius M := honT z hz
    simpa only [hMo, hMr] using h
  obtain ⟨x, y, hRxy, hx, hxy, hy⟩ :
      ∃ x y : P, R = {x, y} ∧ Real.pi / 2 < cw (center A) a x ∧
        cw (center A) a x < cw (center A) a y ∧ cw (center A) a y < 2 * Real.pi - Real.pi / 2 := by
    rcases lt_trichotomy (cw (center A) a (f u)) (cw (center A) a (f v)) with h | h | h
    · exact ⟨_, _, hRpair, hfu.1, h, hfv.2⟩
    · have hfuT : f u ∈ T := Finset.mem_union_right _ (hRpair.symm ▸ by simp)
      have hfvT : f v ∈ T := Finset.mem_union_right _ (hRpair.symm ▸ by simp)
      exact (hfuv (mlg_eq_of_cw (by rw [← dist_eq_norm, ← dist_eq_norm, hTosec hfuT, hTosec hfvT]) h)).elim
    · exact ⟨_, _, hRpair.trans (Finset.pair_comm _ _), hfv.1, h, hfu.2⟩
  have hTshape : T = {a, b, x, y, e} := by
    change extPts M ∪ R = _
    rw [hEeq, hRxy]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hoTA : center T = center A := hTo.trans hMo
  have hxMid : IsMidpointIn T x := hP.2 x (by rw [hRxy]; simp)
  have hyMid : IsMidpointIn T y := hP.2 y (by rw [hRxy]; simp)
  obtain ⟨βx, βy, hclass, hTc⟩ := fbit_midpoints hTshape hTv.2.1
    (fun z hz => fc_sec_ne (ft_radius_pos hTv) (hTon z hz))
    (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA]) hxMid hyMid
  have hReady : IsReady M := by
    refine ⟨fun z hz => (hMsec z hz).imp id (fun h => le_of_eq h), R, hP.1, ?_⟩
    change IsAnalogyClass (extPts M ∪ R) {x, y} at hclass
    rw [hRxy] at hclass ⊢
    exact hclass
  have hprime : primeSet M = T := by unfold primeSet; rw [ite_eq_left hReady]
  have haM : a ∈ M := by rw [hMshape]; simp
  have haT : a ∈ T := by rw [hTshape]; simp
  obtain ⟨haxA, hlineA⟩ := fbit_axis hA hon (ft_radius_pos hval) βb βe βc βd (by linarith)
  obtain ⟨haxT, hlineT⟩ := fbit_axis hTshape hTon (ft_radius_pos hTv)
    (by rwa [hoTA]) (by rwa [hoTA]) βx (by rw [βy]; ring) (by linarith)
  obtain ⟨nA₀, nA₁, nA₂, nA₃, -⟩ := fbit_cycle hval.2.1 hA βb βe
    (by linarith) (by linarith) (by linarith)
  obtain ⟨nM₀, nM₁, nM₂, nM₃, -⟩ := fbit_cycle hMv.2.1 hMshape
    (by rwa [hMo]) (by rwa [hMo]) (by rw [hMo]; linarith) (by rw [hMo]; linarith) (by rw [hMo]; linarith)
  obtain ⟨nT₀, nT₁, nT₂, nT₃, -⟩ := fbit_cycle (S := T) hTv.2.1 hTshape
    (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA]) (by rwa [hoTA])
  let σ := fun z => cwSeq T a ((M.filter fun w => cw (center M) a w < cw (center M) a z).card)
  have hσ : IsOrderIso M T σ := acc_iso hMv.2.1 hTv.2.1 (hTc.trans hMc.symm) haM haT
  have hσSeq (k : ℕ) (hk : k < 5) : σ (cwSeq M a k) = cwSeq T a k := by
    change cwSeq T a _ = _
    rw [fc_seq_rank hMv.2.1 haM k (by rwa [hMc])]
  have hσE : ∀ z ∈ extPts M, σ z = z := by
    intro z hz
    rw [hEeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> subst z
    · exact hσSeq 0 (by decide)
    · simpa only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply, nM₀, nT₀]
        using hσSeq 1 (by decide)
    · simpa only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply,
        nM₀, nM₁, nM₂, nM₃, nT₀, nT₁, nT₂, nT₃] using hσSeq 4 (by decide)
  obtain ⟨φ, τ, hτ, hfix, hτT⟩ := fbit_anchored (S := T) hTv hTon haxT haT hlineT
  have hmap : IsTargetMap M (fun z => τ (σ z)) := by
    unfold IsTargetMap
    refine ⟨σ, φ, τ, ?_⟩
    dsimp only
    rw [hprime]
    refine ⟨hσ, hσE, ?_, fun _ _ => rfl,
      Or.inr (Or.inr (Or.inl ⟨haxT, ⟨a, haT, hlineT⟩, hfix⟩))⟩
    simpa only [hTo, hTr, hTc, hMc] using hτ
  have htarget (k : ℕ) (hk : k < 5) : target M (cwSeq M a k) = target T (cwSeq T a k) := by
    rw [ft_target_eq hMv hmap _ (fc_seq_mem haM k), hσSeq k hk, hτT _ (fc_seq_mem haT k)]
  have hmatch (k : ℕ) (hk : k < 5) : target M (cwSeq M a k) = target A (cwSeq A a k) := by
    rw [htarget k hk]
    obtain ⟨hTsec, hTang⟩ := fbit_target_angles (S := T) hTv hTc hTon haxT haT hlineT k hk
    obtain ⟨hAsec, hAang⟩ := fbit_target_angles hval hn hon haxA ha hlineA k hk
    apply mlg_eq_of_cw (p := a) (c := center A)
    · unfold OnSEC at hTsec hAsec
      rw [hoTA, hTr, hMr] at hTsec
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hTsec.trans hAsec.symm
    · rw [hoTA] at hTang
      exact hTang.trans hAang.symm
  have huc : target M u = target A c := by
    simpa only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply,
      nM₀, nM₁, nA₀, nA₁] using hmatch 2 (by decide)
  have hvd : target M v = target A d := by
    simpa only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply,
      nM₀, nM₁, nM₂, nA₀, nA₁, nA₂] using hmatch 3 (by decide)
  have hA2 := fbit_target_angles hval hn hon haxA ha hlineA 2 (by decide)
  have hA3 := fbit_target_angles hval hn hon haxA ha hlineA 3 (by decide)
  simp only [cwSeq, Function.iterate_succ_apply', Function.iterate_zero_apply,
    nA₀, nA₁, nA₂, Nat.cast_ofNat] at hA2 hA3
  have himage : (intPts M).image (target M) = (fiveWalker A).image (target A) := by
    rw [hIeq, hWeq, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, Finset.image_singleton, huc, hvd]
  have hsec {p q : P} (hp : Real.pi / 2 < cw (center A) a p)
      (hp' : cw (center A) a p < 2 * Real.pi - Real.pi / 2)
      (hq : Real.pi / 2 < cw (center A) a q)
      (hq' : cw (center A) a q < 2 * Real.pi - Real.pi / 2) :
      SameSector (center M) (extPts M) p q := by
    rw [hMo]
    have hforward {s t : P} (hs : Real.pi / 2 < cw (center A) a s)
        (ht : cw (center A) a t < 2 * Real.pi - Real.pi / 2)
        (hle : cw (center A) a s ≤ cw (center A) a t) :=
      fsla_sector hle (E := extPts M) (by
        intro z hz
        rw [hEeq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · right; linarith
        · right; linarith
        · left; linarith)
    rcases le_total (cw (center A) a p) (cw (center A) a q) with h | h
    · exact Or.inl (hforward hp hq' h)
    · exact Or.inr (hforward hq hp' h)
  refine ⟨himage, target M, ⟨?_, ?_⟩, himage.symm⟩
  · intro z hz w hw h
    have hz' : z = u ∨ z = v := by simpa [hIeq] using Finset.mem_coe.1 hz
    have hw' : w = u ∨ w = v := by simpa [hIeq] using Finset.mem_coe.1 hw
    rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl
    · rfl
    · rw [huc, hvd] at h
      linarith [congrArg (cw (center A) a) h, hA2.2, hA3.2]
    · rw [hvd, huc] at h
      linarith [congrArg (cw (center A) a) h, hA2.2, hA3.2]
    · rfl
  · intro z hz
    rw [hIeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [huc]
      exact ⟨by simpa only [OnSEC, hMo, hMr] using hA2.1,
        hsec (by linarith) (by linarith) (by linarith [hA2.2]) (by linarith [hA2.2])⟩
    · rw [hvd]
      exact ⟨by simpa only [OnSEC, hMo, hMr] using hA3.1,
        hsec (by linarith) (by linarith) (by linarith [hA3.2]) (by linarith [hA3.2])⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
