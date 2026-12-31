module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdFinishUni
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLocked
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdMiddleCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAxisTargetFix

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the locked/unlocking override of finishSet does not fire on the walker targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #2131, #1657) | `fsuo_fs_notLocked` | PROVED |
| helper: the angle from the axis point to a reflected point | `fsuol_cw_reflect` | PROVED |
| helper: `a, p, c, c', p'` at `0, φ, θ, 2π-θ, 2π-φ` is Valid with SED `(o, r)` | `fsuol_T_valid` | PROVED |
| helper: if that set is locked, `φ = 2π/5` and `θ ≠ 4π/5` | `fsuol_locked` | PROVED |
| helpers: finset bookkeeping | `fsuol_union_ac`, `fsuol_union_ab`, `fsuol_union_ab'`, `fsuol_union_abb` | PROVED |

Proof. `A = {a, b, c, c', b'}` at angles `0, β, θ, 2π-θ, 2π-β` from the axis point `a`
(`fsl_axis_shape`), with targets at `0, 2π/5, 4π/5, 6π/5, 8π/5` (`fsl_axis_targets`). `A` has
two classes at least, so it is not equiangular, hence aperiodic (`fslb_period`) and, with its axis,
Bi-aperiodic: every class is `{x, x*}` (`lcl_bi_axis`). The walkers `W` form a class closed under
the reflection in `v`, so `W = {a}`, `{b, b'}` or `{c, c'}`; write `T' = E(M) ∪ R = (A \ W) ∪ R`.
* `W = {a}`: `T' = A`, which is not locked.
* `W = {b, b'}`: `T' = {a, t_b, c, c', t_b'}` at `0, 2π/5, θ, 2π-θ, 8π/5`. If `T'` is locked then
  `θ ≠ 4π/5` (`fsuol_locked`, i.e. `fsl_locked_angles`), and then the principal relocation of `M`
  lies at `θ/2, 2π-θ/2` (`fsl_middle_reloc`) and `FiveBiFinishCase` holds for it
  (`fsl_T_valid`, `fsl_T_bi`, `fsl_T_nonconsec`, `fsl_T_unsat`), against `hguard`.
* `W = {c, c'}`: `T' = {a, b, b', t_c, t_c'}`, `t_c` at `4π/5`. If `β < 4π/5`, a locked `T'` has
  its outer pair at an angle `≠ 4π/5`; if `β > 4π/5`, its inner pair at `2π/5`: both false. If
  `β = 4π/5`, then `R = {b, b'}` and `T' \ R = {a}`, whose SED centre `a` is not the centre of `T'`,
  so `R` is not movable and not unlocking.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The angle from a point `a` of the axis to the reflection of `x`. -/
theorem fsuol_cw_reflect {o v a x : P} (hs : dot v v ≠ 0) (ha : reflect o v a = a)
    (hao : a ≠ o) (hxo : x ≠ o) (h0 : cw o a x ≠ 0) :
    cw o a (reflect o v x) = 2 * Real.pi - cw o a x := by
  have h1 := axf_cw (c := o) (v := v) hs hao hxo
  rw [ha] at h1
  rw [h1, fsas_swap h0]

/-- `fsl_T_valid` with the inner pair at any angle `φ ∈ (0, θ)`. -/
theorem fsuol_T_valid {o v a p c : P} {r φ θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = φ) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - φ)
    (hφ0 : 0 < φ) (hφθ : φ < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p}) :
    T.card = 5 ∧ IsValid T ∧ center T = o ∧ radius T = r := by
  have _u := ha
  have hpi := Real.pi_pos
  have hc'o : dist (reflect o v c) o = r := by rw [fslv_reflect_dist hv, hco]
  have hp'o : dist (reflect o v p) o = r := by rw [fslv_reflect_dist hv, hpo]
  set c' := reflect o v c with hc'def
  set p' := reflect o v p with hp'def
  have ha0 : cw o a a = 0 := fc_cw_self o a
  have hne : ∀ x y : P, cw o a x ≠ cw o a y → x ≠ y := fun x y h e => h (by rw [e])
  have n1 : a ≠ p := hne _ _ (by rw [ha0, hp]; intro h; linarith)
  have n2 : a ≠ c := hne _ _ (by rw [ha0, hc]; intro h; linarith)
  have n3 : a ≠ c' := hne _ _ (by rw [ha0, hc']; intro h; linarith)
  have n4 : a ≠ p' := hne _ _ (by rw [ha0, hp']; intro h; linarith)
  have n5 : p ≠ c := hne _ _ (by rw [hp, hc]; intro h; linarith)
  have n6 : p ≠ c' := hne _ _ (by rw [hp, hc']; intro h; linarith)
  have n7 : p ≠ p' := hne _ _ (by rw [hp, hp']; intro h; linarith)
  have n8 : c ≠ c' := hne _ _ (by rw [hc, hc']; intro h; linarith)
  have n9 : c ≠ p' := hne _ _ (by rw [hc, hp']; intro h; linarith)
  have n10 : c' ≠ p' := hne _ _ (by rw [hc', hp']; intro h; linarith)
  have hcard : T.card = 5 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [n1, n2, n3, n4]),
      Finset.card_insert_of_notMem (by simp [n5, n6, n7]),
      Finset.card_insert_of_notMem (by simp [n8, n9]), Finset.card_pair n10]
  have hTr : ∀ x ∈ T, dist x o = r := by
    intro x hx
    rw [hT] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have haT : a ∈ T := by rw [hT]; simp
  have hcT : c ∈ T := by rw [hT]; simp
  have hc'T : c' ∈ T := by rw [hT]; simp
  have hSED : IsSED T o r := by
    refine ⟨fun x hx => (hTr x hx).le, fun c0 ρ hcov => ?_⟩
    by_contra hlt
    push Not at hlt
    have hpos : ∀ x ∈ T, 0 < dot (c0 - o) (x - o) := by
      intro x hx
      have h1 := ft_dist_sq x o (c0 - o) 1
      rw [show o + (1 : ℝ) • (c0 - o) = c0 by simp, hTr x hx] at h1
      have hd : dist x c0 < r := lt_of_le_of_lt (hcov x hx) hlt
      have h0 := dist_nonneg (x := x) (y := c0)
      have hww := ft_dot_self_nonneg (c0 - o)
      nlinarith [mul_self_lt_mul_self h0 hd]
    obtain ⟨u, hcu⟩ : ∃ u : P, ∀ y, cross u y = -dot (c0 - o) y :=
      ⟨!₂[-(c0 - o).ofLp 1, (c0 - o).ofLp 0], fun y => by simp [cross, dot]; ring⟩
    have hu0 : u = 0 := fslv_key hr hao hco hc'o hc hc' hθ1 hθ2
      (by rw [hcu]; linarith [hpos a haT]) (by rw [hcu]; linarith [hpos c hcT])
      (by rw [hcu]; linarith [hpos c' hc'T])
    have h0 : cross u (a - o) = 0 := by rw [hu0]; simp [cross]
    linarith [hcu (a - o), hpos a haT]
  obtain ⟨hcen, hrad⟩ := isSED_unique (isSED_center ⟨a, haT⟩) hSED
  refine ⟨hcard, ⟨by omega, ?_, ?_, Or.inr ?_⟩, hcen, hrad⟩
  · unfold IsCoRadial IsCoRadialPt CoRadialWith
    rintro ⟨x, hx, y, hy, hxy, hray⟩
    rw [hcen] at hray
    apply hxy
    exact sub_left_injective (hray.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, hTr x hx, hTr y hy]))
  · unfold IsHalfDisk IsPrincipalDir
    rintro ⟨w, hw0, hw⟩
    rw [hcen] at hw
    exact hw0 (fslv_key hr hao hco hc'o hc hc' hθ1 hθ2 (hw a haT) (hw c hcT) (hw c' hc'T))
  · exact ft_waiting (S := T) (by rw [hrad]; exact hr)
      (fun t ht => by unfold OnSEC; rw [hcen, hrad]; exact hTr t ht) ⟨rfl, rfl⟩

/-- A locked set `a, p, c, c', p'` at `0, φ, θ, 2π-θ, 2π-φ` has `φ = 2π/5` and `θ ≠ 4π/5`
(`fsl_locked_angles`). -/
theorem fsuol_locked {o v a p c : P} {r φ θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = φ) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - φ)
    (hφ0 : 0 < φ) (hφθ : φ < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p}) (hl : IsLocked T) :
    φ = 2 * Real.pi / 5 ∧ θ ≠ 4 * Real.pi / 5 := by
  obtain ⟨hcard, hval, hcen, hrad⟩ :=
    fsuol_T_valid hr hv hao hpo hco ha hp hc hc' hp' hφ0 hφθ hθ1 hθ2 hT
  have hs : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hv
  have hsec : ∀ x ∈ T, OnSEC T x := by
    intro x hx
    unfold OnSEC
    rw [hcen, hrad]
    rw [hT] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hao
    · exact hpo
    · exact hco
    · rw [fslv_reflect_dist hv, hco]
    · rw [fslv_reflect_dist hv, hpo]
  have hax : IsAxis T v := by
    refine ⟨hv, ?_⟩
    rw [hcen, hT]
    simp only [Finset.image_insert, Finset.image_singleton, ha, ucf_reflect_reflect o v c hs,
      ucf_reflect_reflect o v p hs]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  subst hcen
  obtain ⟨hta, hton, htb, htc, htc', htb'⟩ :=
    fsl_axis_targets hcard hval hsec hax hT ha hp hc hc' hp' hφ0 hφθ hθ1 hθ2
  exact fsl_locked_angles hcard hval hsec hax hT ha hp hc hc' hp' hφ0 hφθ hθ1 hθ2
    hta hton htb htc htc' htb' hl

/-- Finset bookkeeping for five named points. -/
theorem fsuol_union_ac (a q c c' q' : P) :
    ({a, c, c'} ∪ {q, q'} : Finset P) = {a, q, c, c', q'} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Finset bookkeeping: the union of `{a, b, b'}` and `{q, q'}` is the five-point set `{a, b, q, q', b'}` (any five points, no distinctness needed). -/
theorem fsuol_union_ab (a b b' q q' : P) :
    ({a, b, b'} ∪ {q, q'} : Finset P) = {a, b, q, q', b'} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Finset bookkeeping: the union of `{a, b, b'}` and `{q, q'}` is the five-point set `{a, q, b, b', q'}`, the same union as `fsuol_union_ab` listed in angular order when `q` lies between `a` and `b`. -/
theorem fsuol_union_ab' (a b b' q q' : P) :
    ({a, b, b'} ∪ {q, q'} : Finset P) = {a, q, b, b', q'} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Finset bookkeeping: adding `{b, b'}` to `{a, b, b'}` changes nothing, i.e. the union is `{a, b, b'}`. -/
theorem fsuol_union_abb (a b b' : P) :
    ({a, b, b'} ∪ {b, b'} : Finset P) = {a, b, b'} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

-- The fixed contract carries hypotheses that this proof does not need.
set_option linter.unusedVariables false in
/-- For five robots in ASYNC with an axis `v` shared by `A` and `B`, an unlocked `A` and the ordinary walkers `fiveWalker A = walkersOnSEC A`, the tentative finish set (the extension points of the middle set together with the walkers' targets) is never both locked and unlocked by those targets: the locked/unlocking override of `finishSet` does not fire. The hypothesis `hguard` excludes the Bi finish case of the principal relocation and `hb` the Bi walker case; the conclusion is the negation of `IsLocked ∧ IsUnlocking` for that set. The proof splits on the walker class `{a}`, `{b, b'}` or `{c, c'}`. -/
theorem fsuo_fs_notLocked {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A)
    (htent : tentativeFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A)) :
    ¬ (IsLocked (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
          (fiveWalker A).image (target A)) ∧
        IsUnlocking (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
          (fiveWalker A).image (target A)) ((fiveWalker A).image (target A))) := by
  obtain ⟨hA5, hAv, hsec, hWne, -⟩ := h
  have hr := ft_radius_pos hAv
  have hC := hAv.2.1
  have hpi := Real.pi_pos
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hsec x hx
      unfold InInt3 at hlt
      linarith
    · exact False.elim ((fc_int_mem hx).2 (hsec x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      show 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 (hAne.image _)
    by_contra hk
    have hw := hWne
    rw [fiveWalker_none A hA5 hAv hAwait (by omega)] at hw
    exact Finset.not_nonempty_empty hw
  have hM := fiveWalker_movable A hA5 hAv hAwait hsec hk
  obtain ⟨himg, -, -, hcen, -, -, -, -, -, -, hext, -⟩ :=
    movable_class_radial_geometry hAv hsec hM
  set W := fiveWalker A with hWdef
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hs : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hvA.1
  -- `W` is closed under the reflection in the axis `v`
  have hWF : W.image (reflect (center A) v) = W := by
    let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
    have hFe : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
    have hFA : A.image F.toLocal = A := by
      rw [hFe]
      exact hvA.2
    obtain ⟨x1, hx1, hWx⟩ := hM.1
    have hmu := mu_frame F hAne hC hx1
    rw [hFA] at hmu
    have hclass := analogyClass_frame F hAne hC hx1
    rw [hFA] at hclass
    have he : analogyClass A (F.toLocal x1) = analogyClass A x1 := by
      unfold analogyClass
      rw [hmu]
    rw [← hFe, hWx, ← hclass, he]
  have hrW : ∀ y ∈ W, reflect (center A) v y ∈ W := fun y hy => by
    rw [← hWF]
    exact Finset.mem_image_of_mem _ hy
  -- the shape of `A` and its targets
  obtain ⟨a, b, c, β, θ, hA, ha, hb, hc, hc', hb', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hA5 hAv hsec hvA
  obtain ⟨hta, hton, htb, htc, htc', htb'⟩ :=
    fsl_axis_targets hA5 hAv hsec hvA hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
  have haA : a ∈ A := by rw [hA]; simp
  have hbA : b ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  have hc'A : reflect (center A) v c ∈ A := by
    have h : reflect (center A) v c ∈
        ({a, b, c, reflect (center A) v c, reflect (center A) v b} : Finset P) := by simp
    rwa [← hA] at h
  have hb'A : reflect (center A) v b ∈ A := by
    have h : reflect (center A) v b ∈
        ({a, b, c, reflect (center A) v c, reflect (center A) v b} : Finset P) := by simp
    rwa [← hA] at h
  have hmem : ∀ x ∈ A, x = a ∨ x = b ∨ x = c ∨ x = reflect (center A) v c ∨
      x = reflect (center A) v b := by
    intro x hx
    rw [hA] at hx
    simpa using hx
  have rb' : reflect (center A) v (reflect (center A) v b) = b := ucf_reflect_reflect _ v b hs
  have rc' : reflect (center A) v (reflect (center A) v c) = c := ucf_reflect_reflect _ v c hs
  have hac : a ≠ center A := fc_sec_ne hr (hsec a haA)
  set b' := reflect (center A) v b with hb'def
  set c' := reflect (center A) v c with hc'def
  have ha0 : cw (center A) a a = 0 := fc_cw_self _ a
  have hne : ∀ x y : P, cw (center A) a x ≠ cw (center A) a y → x ≠ y :=
    fun x y h e => h (by rw [e])
  have nab : a ≠ b := hne _ _ (by rw [ha0, hb]; intro h; linarith)
  have nac : a ≠ c := hne _ _ (by rw [ha0, hc]; intro h; linarith)
  have nac' : a ≠ c' := hne _ _ (by rw [ha0, hc']; intro h; linarith)
  have nab' : a ≠ b' := hne _ _ (by rw [ha0, hb']; intro h; linarith)
  have nbc : b ≠ c := hne _ _ (by rw [hb, hc]; intro h; linarith)
  have nbc' : b ≠ c' := hne _ _ (by rw [hb, hc']; intro h; linarith)
  have nbb' : b ≠ b' := hne _ _ (by rw [hb, hb']; intro h; linarith)
  have ncc' : c ≠ c' := hne _ _ (by rw [hc, hc']; intro h; linarith)
  have ncb' : c ≠ b' := hne _ _ (by rw [hc, hb']; intro h; linarith)
  have nc'b' : c' ≠ b' := hne _ _ (by rw [hc', hb']; intro h; linarith)
  -- points of `SEC(A)` with the same angle from `a`, or opposite angles, are equal or mirrored
  have hsame : ∀ x y : P, OnSEC A x → OnSEC A y → cw (center A) a x = cw (center A) a y →
      x = y := fun x y hx hy h =>
    mlg_eq_of_cw (by rw [← dist_eq_norm, ← dist_eq_norm]; exact hx.trans hy.symm) h
  have hmir : ∀ x y : P, OnSEC A x → OnSEC A y → cw (center A) a x ≠ 0 →
      cw (center A) a y = 2 * Real.pi - cw (center A) a x → y = reflect (center A) v x := by
    intro x y hx hy h0 hxy
    apply mlg_eq_of_cw (c := center A) (p := a)
    · rw [← dist_eq_norm, ← dist_eq_norm, fslv_reflect_dist hvA.1]
      exact hy.trans hx.symm
    · rw [fsuol_cw_reflect hs ha hac (fc_sec_ne hr hx) h0]
      exact hxy
  -- `A` is Bi-aperiodic: its classes are pairs `{x, x*}`
  have hper : period A = A.card := by
    rcases fslb_period hA5 hC with h1 | h5
    · exfalso
      have := fsuomc_equi_numClasses hAne h1
      omega
    · rw [h5, hA5]
  have hBi : IsBiAperiodic A := ⟨hper, fsuon_axis_min hC hAne ⟨v, hvA⟩⟩
  obtain ⟨w, -, hclw⟩ := lcl_bi_axis hAv hsec hBi
  obtain ⟨x0, hx0, hWx0⟩ := hM.1
  obtain ⟨z, hzA, hmemW⟩ : ∃ z ∈ A, ∀ y, y ∈ W ↔ y = x0 ∨ y = z := by
    refine ⟨reflect (center A) w x0, hWsub ?_, fun y => ?_⟩
    · rw [hWx0, hclw x0 hx0]
      simp
    · rw [hWx0, hclw x0 hx0]
      simp
  have hcls : W = {a} ∨ W = {b, b'} ∨ W = {c, c'} := by
    have hx0W : x0 ∈ W := (hmemW x0).2 (Or.inl rfl)
    rcases hmem x0 hx0 with h | h | h | h | h <;> rw [h] at hmemW hx0W
    · by_cases hza : z = a
      · left
        ext y
        rw [hmemW, hza]
        simp
      · exfalso
        have hzW : z ∈ W := (hmemW z).2 (Or.inr rfl)
        have h2 := (hmemW _).1 (hrW z hzW)
        rcases hmem z hzA with h' | h' | h' | h' | h' <;> rw [h'] at h2 hza
        · exact hza rfl
        · rcases h2 with h2 | h2
          · exact nab' h2.symm
          · exact nbb' h2.symm
        · rcases h2 with h2 | h2
          · exact nac' h2.symm
          · exact ncc' h2.symm
        · rw [rc'] at h2
          rcases h2 with h2 | h2
          · exact nac h2.symm
          · exact ncc' h2
        · rw [rb'] at h2
          rcases h2 with h2 | h2
          · exact nab h2.symm
          · exact nbb' h2
    · have h2 := (hmemW _).1 (hrW b hx0W)
      have hz : z = b' := by
        rcases h2 with h2 | h2
        · exact absurd h2.symm nbb'
        · exact h2.symm
      right; left
      ext y
      rw [hmemW, hz]
      simp
    · have h2 := (hmemW _).1 (hrW c hx0W)
      have hz : z = c' := by
        rcases h2 with h2 | h2
        · exact absurd h2.symm ncc'
        · exact h2.symm
      right; right
      ext y
      rw [hmemW, hz]
      simp
    · have h2 := (hmemW _).1 (hrW c' hx0W)
      rw [rc'] at h2
      have hz : z = c := by
        rcases h2 with h2 | h2
        · exact absurd h2 ncc'
        · exact h2.symm
      right; right
      rw [Finset.pair_comm]
      ext y
      rw [hmemW, hz]
      simp
    · have h2 := (hmemW _).1 (hrW b' hx0W)
      rw [rb'] at h2
      have hz : z = b := by
        rcases h2 with h2 | h2
        · exact absurd h2 nbb'
        · exact h2.symm
      right; left
      rw [Finset.pair_comm]
      ext y
      rw [hmemW, hz]
      simp
  have hon : ∀ x ∈ A, OnSEC A (target A x) := hton
  rintro ⟨hl, hunl⟩
  rcases hcls with hWa | hWbb | hWcc
  · -- `W = {a}`: `T' = A`
    rw [hext, hWa, Finset.image_singleton, hta,
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.2 haA)] at hl
    exact hu hl
  · -- `W = {b, b'}`
    set p := target A b with hpdef
    have hpb' : target A b' = reflect (center A) v p :=
      hmir p _ (hon b hbA) (hon b' hb'A) (by rw [htb]; intro h; linarith)
        (by rw [htb', htb]; ring)
    have hp' : cw (center A) a (reflect (center A) v p) = 2 * Real.pi - 2 * Real.pi / 5 := by
      rw [← hpb', htb']
      ring
    have hT : extPts ((A \ W) ∪ W.image (antiFoot A)) ∪ W.image (target A) =
        {a, p, c, c', reflect (center A) v p} := by
      rw [hext, hWbb, Finset.image_insert, Finset.image_singleton, hpb']
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hy, hyn⟩ | h | h)
        · rcases hmem y hy with h | h | h | h | h
          · exact Or.inl h
          · exact absurd (Or.inl h) hyn
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact absurd (Or.inr h) hyn
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · rw [h]
          exact Or.inl ⟨haA, by rintro (h | h); exact nab h; exact nab' h⟩
        · exact Or.inr (Or.inl h)
        · rw [h]
          exact Or.inl ⟨hcA, by rintro (h | h); exact nbc h.symm; exact ncb' h⟩
        · rw [h]
          exact Or.inl ⟨hc'A, by rintro (h | h); exact nbc' h.symm; exact nc'b' h⟩
        · exact Or.inr (Or.inr h)
    rw [hT] at hl
    have hao : dist a (center A) = radius A := hsec a haA
    have hpo : dist p (center A) = radius A := hon b hbA
    have hco : dist c (center A) = radius A := hsec c hcA
    obtain ⟨-, hθ4⟩ := fsuol_locked hr hvA.1 hao hpo hco ha htb hc hc' hp'
      (by positivity) (by linarith) hθ1 hθ2 rfl hl
    obtain ⟨-, -, hext', q, hqon, hq, hq', hPr⟩ :=
      fsl_middle_reloc hA5 hAv hsec hvA hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
    have hqo : dist q (center A) = radius A := hqon
    have hFB : FiveBiFinishCase (extPts ((A \ W) ∪ W.image (antiFoot A)) ∪
        principalReloc ((A \ W) ∪ W.image (antiFoot A)))
        (principalReloc ((A \ W) ∪ W.image (antiFoot A))) := by
      rw [hWbb, hext', hPr]
      have hTdef : ({a, c, reflect (center A) v c} ∪ {q, reflect (center A) v q} : Finset P) =
          {a, q, c, reflect (center A) v c, reflect (center A) v q} := fsuol_union_ac _ _ _ _ _
      obtain ⟨hTc, hTv, hTo, hTr⟩ :=
        fsl_T_valid hr hvA.1 hao hqo hco ha hq hc hc' hq' hθ1 hθ2 hTdef
      have hbi := fsl_T_bi hr hvA.1 hao hqo hco ha hq hc hc' hq' hθ1 hθ2 hθ4 hTdef hTc hTv hTo hTr
      refine ⟨hbi, ?_, fsl_T_nonconsec hr hvA.1 hao hqo hco ha hq hc hc' hq' hθ1 hθ2 hTdef hTc hTv
        hTo hTr, fsl_T_unsat hr hvA.1 hao hqo hco ha hq hc hc' hq' hθ1 hθ2 hθ4 hTdef hTc hTv hTo hTr
        hbi⟩
      have hne2 : q ≠ reflect (center A) v q := by
        intro he
        rw [← he, hq] at hq'
        linarith
      exact Finset.card_pair hne2
    exact hguard hFB
  · -- `W = {c, c'}`
    set q := target A c with hqdef
    have hqc' : target A c' = reflect (center A) v q :=
      hmir q _ (hon c hcA) (hon c' hc'A) (by rw [htc]; intro h; linarith)
        (by rw [htc', htc]; ring)
    have hq' : cw (center A) a (reflect (center A) v q) = 2 * Real.pi - 4 * Real.pi / 5 := by
      rw [← hqc', htc']
      ring
    have hR : W.image (target A) = {q, reflect (center A) v q} := by
      rw [hWcc, Finset.image_insert, Finset.image_singleton, hqc']
    have hE : extPts ((A \ W) ∪ W.image (antiFoot A)) = {a, b, b'} := by
      rw [hext, hWcc]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hyn⟩
        rcases hmem y hy with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (Or.inl h) hyn
        · exact absurd (Or.inr h) hyn
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h) <;> rw [h]
        · exact ⟨haA, by rintro (h | h); exact nac h; exact nac' h⟩
        · exact ⟨hbA, by rintro (h | h); exact nbc h; exact nbc' h⟩
        · exact ⟨hb'A, by rintro (h | h); exact ncb' h.symm; exact nc'b' h.symm⟩
    have hao : dist a (center A) = radius A := hsec a haA
    have hbo : dist b (center A) = radius A := hsec b hbA
    have hqo : dist q (center A) = radius A := hon c hcA
    rcases lt_trichotomy β (4 * Real.pi / 5) with hlt | heq | hgt
    · have hT : extPts ((A \ W) ∪ W.image (antiFoot A)) ∪ W.image (target A) =
          {a, b, q, reflect (center A) v q, b'} := by
        rw [hE, hR]
        exact fsuol_union_ab _ _ _ _ _
      rw [hT] at hl
      obtain ⟨-, h4⟩ := fsuol_locked hr hvA.1 hao hbo hqo ha hb htc hq' hb' hβ hlt
        (by linarith) (by linarith) rfl hl
      exact h4 rfl
    · -- `β = 4π/5`: `R = {b, b'}` and `T' \ R = {a}`
      have hqb : q = b := hsame q b (hon c hcA) (hsec b hbA) (by rw [htc, hb, heq])
      have hR' : W.image (target A) = {b, b'} := by
        rw [hR, hqb]
      obtain ⟨-, hmov, -⟩ := hunl
      rw [hR', hE] at hmov
      have hU : ({a, b, b'} ∪ {b, b'} : Finset P) = {a, b, b'} := fsuol_union_abb _ _ _
      have hD : ({a, b, b'} \ {b, b'} : Finset P) = {a} := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h | h | h, hn⟩
          · exact h
          · exact absurd (Or.inl h) hn
          · exact absurd (Or.inr h) hn
        · intro h
          rw [h]
          exact ⟨Or.inl rfl, by rintro (h | h); exact nab h; exact nab' h⟩
      rw [hU] at hmov
      obtain ⟨-, -, hcenEq, -⟩ := hmov
      rw [hD] at hcenEq
      have hSa : IsSED ({a} : Finset P) a 0 :=
        ⟨fun x hx => by rw [Finset.mem_singleton.1 hx, dist_self],
          fun c0 ρ hcov => le_trans dist_nonneg (hcov a (Finset.mem_singleton_self a))⟩
      have hca : center ({a} : Finset P) = a :=
        (isSED_unique (isSED_center (Finset.singleton_nonempty a)) hSa).1
      have hMne : ((A \ W) ∪ W.image (antiFoot A)).Nonempty := by
        rw [← himg]
        exact hAne.image _
      have hEc := (ft_center_radius hMne (subset_refl _)
        (fun t ht => (Finset.mem_filter.1 ht).2)).1
      rw [hE] at hEc
      apply hac
      rw [← hca, hcenEq, hEc, hcen]
    · have hT : extPts ((A \ W) ∪ W.image (antiFoot A)) ∪ W.image (target A) =
          {a, q, b, b', reflect (center A) v q} := by
        rw [hE, hR]
        exact fsuol_union_ab' _ _ _ _ _
      rw [hT] at hl
      obtain ⟨h4, -⟩ := fsuol_locked hr hvA.1 hao hqo hbo ha htc hb hb' hq'
        (by positivity) hgt (by linarith) (by linarith) rfl hl
      linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

