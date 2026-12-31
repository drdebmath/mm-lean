module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoIsoUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoAccIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoPolyStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: each walker's anti-footprint lands on its target

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75, Lemma 5.3.11 p. 67, Prop. 4.1.20 (subtask of #1657) | `fsuo_landing` | PROVED |

Proof (the five-point version of `many_link_symmetric_landing_corr` / `_target`, whose
`5 < n` is used only for `2π/n < π`). Since `A` is on `SEC`, unlocked and `W = walkersOnSEC A`,
the walkers form an improvable class: each walker reaches its target and the class is movable.
`movable_class_radial_geometry` gives the middle set `M`, with `extPts M = A \ W`,
`intPts M = W.image (antiFoot A)` and `center M = center A`; the radial move is an order
isomorphism `A → M` (`mlg_radial_iso`). Measured clockwise from a fixed point `e₀ ∈ A \ W`, the
map `k` (walkers to their targets, others fixed) is strictly monotone: a walker stays in its slot
(`dfps_slot`), and two walkers cannot cross since crossing walkers are consecutive, `2π/5 < π`
apart as targets, while crossing forces a gap above `π`. Hence `k` is an order isomorphism
`A → (A \ W) ∪ W.image (target A) = extPts M ∪ finishSet5 M` (`hF`), and composing with the
radial isomorphism gives a finish correspondence of `M` sending `antiFoot A w` to `target A w`
(sector condition from reachability). Order isomorphisms agreeing at an external point agree
everywhere, so `fiveFinish M (antiFoot A w) = target A w`. The polygon, `iso_of_mono`, `iso_transfer` and slot helpers are the shared
`dfps_*` lemmas of `Shared/DupFsuoPolyStep` (they do not use `5 < n`). The hypotheses `hvA`, `hvB`,
`ht`, `hfix`, `hguard`, `hb` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For points `c, b, x, w`, the clockwise angle `cw c x w` from `x` to `w` around `c`, measured from the reference point `b`, is expressed through `cw c b x` and `cw c b w`: if `cw c b x ≤ cw c b w` it is the difference `cw c b w - cw c b x`; if `cw c b w < cw c b x` it is that difference plus `2 * Real.pi`. No positivity or distinctness hypothesis is imposed. -/
private theorem fsuo_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := ucf_cw_cases c b x w

/-! ### The source: improvable walkers and its target polygon (copied from #999 lanes) -/


private theorem fsuo_sec_ext {S : Finset P} (hsec : ∀ x ∈ S, OnSEC S x) : extPts S = S :=
  Finset.filter_true_of_mem hsec

/-- The candidate correspondence on the source: walkers to their targets, others fixed. -/
noncomputable def fsuoK (A W : Finset P) (x : P) : P :=
  if x ∈ W then target A x else x

/-- The candidate finish correspondence: an anti-footprint to its walker's target. -/
noncomputable def fsuoG (A W : Finset P) (z : P) : P :=
  if hz : ∃ w ∈ W, antiFoot A w = z then target A (Classical.choose hz) else z

/-- If `S` is not co-radial (`¬ IsCoRadial S`) and `f` and `g` are both order isomorphisms from `S` onto `T` (`IsOrderIso S T f` and `IsOrderIso S T g`), then they agree at one point `e ∈ S` (`f e = g e`) only if they agree at every point of `S`. -/
private theorem fsuo_iso_unique {S T : Finset P} (hC : ¬ IsCoRadial S) {f g : P → P}
    (hf : IsOrderIso S T f) (hg : IsOrderIso S T g) {e : P} (he : e ∈ S) (hfe : f e = g e) :
    ∀ x ∈ S, f x = g x := by
  exact ucf_iso_unique hC hf hg he hfe

/-- Let `A` and `B` be linked by `ValidChainLink fiveWalker fiveFinish 5 A B`, with axis hypotheses `hvA : IsAxis A v` and `hvB : IsAxis B v`, target-image equality `ht`, target-fixing on non-walkers `hfix`, `hu : ¬ IsLocked A`, the guard `hguard` excluding the five bi-finish case for the middle set `(A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)`, `hb : ¬ FiveBiWalkerCase (footSet A)`, `hW : fiveWalker A = walkersOnSEC A`, and `hF` identifying `finishSet5` of that middle set with `(fiveWalker A).image (target A)`. Then for every walker `w ∈ fiveWalker A`, `fiveFinish` of the middle set sends `antiFoot A w` to `target A w`. -/
theorem fsuo_landing {A B : Finset P}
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
    (hF : finishSet5 ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A)) :
    ∀ w ∈ fiveWalker A, fiveFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) (antiFoot A w) = target A w := by
  classical
  have _u1 := hvA
  have _u2 := hvB
  have _u3 := ht
  have _u4 := hfix
  have _u5 := hguard
  have _u6 := hb
  obtain ⟨hA5, hA, hon, hWne, -⟩ := h
  have hr := ft_radius_pos hA
  have hC := hA.2.1
  set W := fiveWalker A with hWdef
  have hWsub : ∀ x ∈ W, x ∈ A := fun x hx => (Finset.mem_filter.1 hx).1
  -- the walkers form an improvable class
  have himp : IsImprovable A W := by
    have hne : (walkersOnSEC A).Nonempty := hW ▸ hWne
    have hn : ¬ numClasses A ≤ 1 := by
      intro hn
      simp [walkersOnSEC, hn] at hne
    rw [hW, walkersOnSEC, ite_eq_right hn, ite_eq_left hu]
    let F := A.filter fun x => IsImprovable A (analogyClass A x)
    by_cases hF' : F.Nonempty
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hF'.image (mu A)))
      rw [pickClass, dite_eq_left hF', ← he]
      exact (Finset.mem_filter.mp hx).2
    · have hnone : pickClass A (IsImprovable A) = ∅ := dite_eq_right hF'
      rw [walkersOnSEC, ite_eq_right hn, ite_eq_left hu, hnone] at hne
      simp at hne
  obtain ⟨himg, hinj, hray, hcen, hnCR, -, -, -, -, hintEq, hext, -⟩ :=
    movable_class_radial_geometry hA hon himp.1
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  set rad : P → P := fun x => if x ∈ W then antiFoot A x else x with hraddef
  -- a fixed point
  obtain ⟨e0, he0A, he0W⟩ : ∃ e0 ∈ A, e0 ∉ W := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact himp.1.2.1 (Finset.Subset.antisymm (fun x hx => hWsub x hx) hcon)
  have he0E : e0 ∈ extPts M := by rw [hext]; exact Finset.mem_sdiff.2 ⟨he0A, he0W⟩
  have hrM : radius M = radius A := by
    have h1 : OnSEC M e0 := (fc_ext_mem he0E).2
    have h2 : dist e0 (center A) = radius A := hon e0 he0A
    unfold OnSEC at h1
    rw [hcen] at h1
    linarith
  -- the target polygon of the source
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    obtain ⟨w, hw, hns⟩ := himp.2.1
    apply hns
    exact (mlg_foot_self hr (hon w (hWsub w hw))).trans
      (show target A w = w from dite_eq_right hnone).symm
  have htt : target A = Classical.choose htarget := by
    funext x
    exact dite_eq_left htarget
  obtain ⟨σ, φ, τ', hσ, hσE, hτ', hcomp, -⟩ := Classical.choose_spec htarget
  have hτ'' : IsOrderIso A ((Finset.range A.card).image
      (polyVertex (center A) (radius A) φ A.card)) τ' := by
    have hP := primeSet_eq_of_onSEC hA hon
    rw [hP] at hτ'
    exact hτ'
  have htiso : IsOrderIso A ((Finset.range A.card).image
      (polyVertex (center A) (radius A) φ A.card)) (target A) := by
    refine mlg_iso_congr hτ'' (fun x hx => ?_)
    rw [htt, hcomp x hx, hσE x (by rw [fsuo_sec_ext hon]; exact hx)]
  have hnorm : ∀ x ∈ A, ‖target A x - center A‖ = radius A := fun x hx => by
    rw [← dist_eq_norm]; exact std_target_onSEC hA hon hx
  have hslot : ∀ w ∈ W, ∀ e ∈ A, e ≠ w →
      (cw (center A) e0 e < cw (center A) e0 w →
        cw (center A) e0 e < cw (center A) e0 (target A w)) ∧
      (cw (center A) e0 w < cw (center A) e0 e →
        cw (center A) e0 (target A w) < cw (center A) e0 e) := by
    intro w hw
    have hwA := hWsub w hw
    have hne : e0 ≠ w := fun h => he0W (by rw [h]; exact hw)
    have hpw : 0 < cw (center A) e0 w :=
      lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h => hne (fc_inj hC he0A hwA h.symm))
    exact dfps_slot he0A hne hpw (himp.2.2 w hw)
  -- two walkers do not cross
  have hWW : ∀ x ∈ W, ∀ y ∈ W,
      cw (center A) e0 x < cw (center A) e0 y →
        cw (center A) e0 (target A x) < cw (center A) e0 (target A y) := by
    intro x hxW y hyW hlt
    have hxA := hWsub x hxW
    have hyA := hWsub y hyW
    have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ hlt
    by_contra hge
    push Not at hge
    have hsx := hslot x hxW
    have hsy := hslot y hyW
    have s1 := (hsx y hyA (Ne.symm hxy)).2 hlt
    have s2 := (hsy x hxA hxy).1 hlt
    have hne : target A y ≠ target A x := fun he => hxy (htiso.1.injOn hxA hyA he.symm)
    have hstrict : cw (center A) e0 (target A y) < cw (center A) e0 (target A x) :=
      lt_of_le_of_ne hge (fun he => hne (mlg_eq_of_cw
        ((hnorm y hyA).trans (hnorm x hxA).symm) he))
    have hnext : cwNext A x = y := by
      apply fc_next_eq hC (Finset.mem_erase.2 ⟨Ne.symm hxy, hyA⟩)
      intro e he
      obtain ⟨hex, heA⟩ := Finset.mem_erase.1 he
      have hcwe := fc_cw_mem (center A) e0 e
      have hcwy := fc_cw_mem (center A) e0 y
      rcases fsuo_cw_cases (center A) e0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases fsuo_cw_cases (center A) e0 x e with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h2, h4]
          by_contra hlt'
          push Not at hlt'
          have hpe : cw (center A) e0 e < cw (center A) e0 y := by linarith
          have hxe : cw (center A) e0 x < cw (center A) e0 e :=
            lt_of_le_of_ne h3 (fun h => hex (fc_theta_inj hC hxA heA h).symm)
          have hey : e ≠ y := by rintro rfl; exact lt_irrefl _ hpe
          have k1 := (hsx e heA hex).2 hxe
          have k2 := (hsy e heA hey).1 hpe
          linarith
        · rw [h2, h4]; linarith
      · linarith
    have hgap : cw (center A) x y < Real.pi := by
      have := mlg_gap_lt_pi hC hA.2.2.1 hxA ⟨y, Finset.mem_erase.2 ⟨Ne.symm hxy, hyA⟩⟩
      rwa [hnext] at this
    have hcxy : cw (center A) x y = cw (center A) e0 y - cw (center A) e0 x := by
      rcases fsuo_cw_cases (center A) e0 x y with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · linarith
    have hstep := dfps_poly_step hr φ (show 2 ≤ A.card by omega)
      (Finset.mem_coe.1 (htiso.1.mapsTo (Finset.mem_coe.2 hxA)))
    rw [← htiso.2 x hxA, hnext] at hstep
    have hcw2 : cw (center A) (target A x) (target A y) =
        cw (center A) e0 (target A y) - cw (center A) e0 (target A x) + 2 * Real.pi := by
      rcases fsuo_cw_cases (center A) e0 (target A x) (target A y) with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith
      · exact h2
    have hsmall : 2 * Real.pi / A.card < Real.pi := by
      have hc5 : (5 : ℝ) ≤ A.card := by exact_mod_cast (show 5 ≤ A.card by omega)
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    linarith
  -- the source correspondence is an order isomorphism
  have hmono : ∀ x ∈ A, ∀ y ∈ A, cw (center A) e0 x < cw (center A) e0 y →
      cw (center A) e0 (fsuoK A W x) < cw (center A) e0 (fsuoK A W y) := by
    intro x hxA y hyA hlt
    unfold fsuoK
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · rw [ite_eq_left hxW, ite_eq_left hyW]; exact hWW x hxW y hyW hlt
    · rw [ite_eq_left hxW, ite_eq_right hyW]
      exact (hslot x hxW y hyA (fun h => hyW (by rw [h]; exact hxW))).2 hlt
    · rw [ite_eq_right hxW, ite_eq_left hyW]
      exact (hslot y hyW x hxA (fun h => hxW (by rw [h]; exact hyW))).1 hlt
    · rw [ite_eq_right hxW, ite_eq_right hyW]; exact hlt
  have hMne : M.Nonempty := ⟨e0, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨he0A, he0W⟩)⟩
  have hT : ∀ t ∈ (A \ W) ∪ W.image (target A), OnSEC M t := by
    intro t ht'
    show dist t (center M) = radius M
    rw [hcen, hrM]
    rcases Finset.mem_union.1 ht' with h1 | h1
    · exact hon t (Finset.mem_sdiff.1 h1).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
      exact std_target_onSEC hA hon (hWsub w hw)
  have hE : extPts M ⊆ (A \ W) ∪ W.image (target A) := by
    rw [hext]; exact Finset.subset_union_left
  have hcB : center ((A \ W) ∪ W.image (target A)) = center A :=
    (ft_center_radius hMne hE hT).1.trans hcen
  have hCB := fc_noCoRad_onSEC hT
  have hkiso : IsOrderIso A ((A \ W) ∪ W.image (target A)) (fsuoK A W) := by
    refine dfps_iso_of_mono hC hCB hcB (fun x hx => ?_) (fun y hy => ?_) he0A
      (by unfold fsuoK; rw [ite_eq_right he0W]) hmono
    · unfold fsuoK
      by_cases hw : x ∈ W
      · rw [ite_eq_left hw]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
      · rw [ite_eq_right hw]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hw⟩)
    · rcases Finset.mem_union.1 hy with h1 | h1
      · obtain ⟨hyA, hyW⟩ := Finset.mem_sdiff.1 h1
        exact ⟨y, hyA, by unfold fsuoK; rw [ite_eq_right hyW]⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
        exact ⟨w, hWsub w hw, by unfold fsuoK; rw [ite_eq_left hw]⟩
  -- the radial move is an order isomorphism
  have hrad : IsOrderIso A M rad := by
    refine mlg_radial_iso rad hcen hC hnCR (by omega) himg hinj (fun x hx => ?_)
    obtain ⟨t, ht0, hteq⟩ := hray x hx
    exact mlg_arg ht0 hteq
  have hantiInj : ∀ w ∈ W, ∀ w' ∈ W, antiFoot A w = antiFoot A w' → w = w' := by
    intro w hw w' hw' he
    apply hinj (hWsub w hw) (hWsub w' hw')
    simp only [hraddef, ite_eq_left hw, ite_eq_left hw']
    exact he
  have hgw : ∀ w ∈ W, fsuoG A W (antiFoot A w) = target A w := by
    intro w hw
    have hz : ∃ w' ∈ W, antiFoot A w' = antiFoot A w := ⟨w, hw, rfl⟩
    unfold fsuoG
    rw [dite_eq_left hz]
    obtain ⟨hw', he⟩ := Classical.choose_spec hz
    rw [hantiInj _ hw' w hw he]
  have hEI : ∀ z, z ∈ intPts M → z ∉ extPts M :=
    fun z hz he => (fc_int_mem hz).2 (fc_ext_mem he).2
  have hhe : ∀ x ∈ A, (fun z => if z ∈ extPts M then z else fsuoG A W z) (rad x) =
      fsuoK A W x := by
    intro x hx
    show (if rad x ∈ extPts M then rad x else fsuoG A W (rad x)) = fsuoK A W x
    unfold fsuoK
    simp only [hraddef]
    by_cases hw : x ∈ W
    · have hi : antiFoot A x ∈ intPts M := by
        rw [hintEq]; exact Finset.mem_image_of_mem _ hw
      rw [ite_eq_left hw, ite_eq_left hw, ite_eq_right (hEI _ hi), hgw x hw]
    · have he : x ∈ extPts M := by
        rw [hext]; exact Finset.mem_sdiff.2 ⟨hx, hw⟩
      rw [ite_eq_right hw, ite_eq_right hw, ite_eq_left he]
  have hBeq : extPts M ∪ finishSet5 M = (A \ W) ∪ W.image (target A) := by
    rw [hext, hF]
  have hg0 : IsFinishCorr M (fsuoG A W) (finishSet5 M) := by
    refine ⟨?_, ?_⟩
    · rw [hBeq]
      exact dfps_iso_transfer hrad hkiso hhe
    · intro z hz
      rw [hintEq] at hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      rw [hgw w hw]
      have hreach := himp.2.2 w hw
      have harg : argAt (center A) (antiFoot A w) = argAt (center A) w :=
        mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hon w (hWsub w hw)))
      have hsub (e : P) (he : e ∈ extPts M) : e ∈ A.erase w := by
        rw [hext] at he
        obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp he
        exact Finset.mem_erase.mpr ⟨fun h => heW (by rw [h]; exact hw), heA⟩
      rw [hcen]
      unfold Reachable SameSector at hreach
      unfold SameSector
      rcases hreach with hreach | hreach
      · exact Or.inl fun e he' => by
          simpa only [cw, harg] using hreach e (hsub e he')
      · exact Or.inr fun e he' => by
          simpa only [cw, harg] using hreach e (hsub e he')
  -- uniqueness of the finish correspondence
  intro w hw
  have hx : antiFoot A w ∈ intPts M := by
    rw [hintEq]; exact Finset.mem_image_of_mem _ hw
  have hxE : antiFoot A w ∉ extPts M := hEI _ hx
  have huniq : ∃! y, ∃ g', IsFinishCorr M g' (finishSet5 M) ∧ g' (antiFoot A w) = y := by
    refine ⟨fsuoG A W (antiFoot A w), ⟨fsuoG A W, hg0, rfl⟩, ?_⟩
    rintro y ⟨g', hg', rfl⟩
    have := fsuo_iso_unique hnCR hg'.1 hg0.1 (fc_ext_mem he0E).1
      (by simp only [ite_eq_left he0E]) (antiFoot A w) (fc_int_mem hx).1
    simpa only [ite_eq_right hxE] using this
  have hst : fiveFinish M (antiFoot A w) = Classical.choose huniq.exists :=
    dite_eq_left huniq
  rw [hst, ← hgw w hw]
  exact huniq.unique (Classical.choose_spec huniq.exists) ⟨fsuoG A W, hg0, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
