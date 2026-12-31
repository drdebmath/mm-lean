module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoAccIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoPolyStep
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MsgImprovable

@[expose] public section

/-!
# Symmetric unlocked link: the walker targets give a finish correspondence

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (p. 67), Proposition 4.1.20 (p. 30). Subtask of #1058.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 67, Prop. 4.1.20 (walker targets are a finish correspondence) | `many_link_symmetric_landing_corr` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Status after #1076

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 67, Prop. 4.1.20 (walker targets are a finish correspondence) | `many_link_symmetric_landing_corr` | PROVED |

Proof. Fix a fixed point `e₀ ∈ A \ W` and measure clockwise angles from it. Every walker `w`
reaches its target (`W` is improvable in the unlocked source), so `target A w` stays strictly
between the clockwise positions of the other points of `A` around `w` (`dfps_slot`). Two walkers
cannot cross: crossing walkers are consecutive in `A`, so their targets are consecutive vertices of
the target polygon, `2π/n < π` apart (`dfps_poly_step`), while crossing forces a clockwise gap
`> 2π - (gap of A) > π` (`mlg_gap_lt_pi`). Hence `k = (e ↦ e, w ↦ target A w)` is strictly
monotone from `e₀` and is an order isomorphism `A → (A \ W) ∪ W.image (target A)`
(`dfps_iso_of_mono`, by clockwise ranks). Composed with the inverse of the radial order isomorphism
`mlg_rad_facts` it gives the finish correspondence; the sector condition is reachability read
through the radial map (arguments are kept). The polygon, `iso_of_mono`, `iso_transfer` and slot helpers are the shared
`dfps_*` lemmas of `Shared/DupFsuoPolyStep`.
-/

private theorem mslc_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := ucf_cw_cases c b x w

/-! ### The source: improvable walkers and its target polygon (copied from #999 lanes) -/

/-- An unlocked source with walkers selects an improvable analogy class (thin application of the
shared `stdWalker_isImprovable_of_unlocked`, Shared/MsgImprovable.lean). -/
private theorem mslc_improvable {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hu : ¬ IsLocked A) :
    IsImprovable A (stdWalker A) :=
  stdWalker_isImprovable_of_unlocked h hu

/-- If every `x ∈ S` lies on the smallest enclosing circle of `S` (`OnSEC S x`), then the external points `extPts S` — the points of `S` on that circle — are all of `S`. -/
private theorem mslc_sec_ext {S : Finset P} (hsec : ∀ x ∈ S, OnSEC S x) : extPts S = S :=
  Finset.filter_true_of_mem hsec

/-- The candidate correspondence on the source: walkers to their targets, others fixed. -/
noncomputable def mslcK (A : Finset P) (x : P) : P :=
  if x ∈ stdWalker A then target A x else x

/-- The candidate finish correspondence: an anti-footprint to its walker's target. -/
noncomputable def mslcG (A : Finset P) (z : P) : P :=
  if hz : ∃ w ∈ stdWalker A, antiFoot A w = z then target A (Classical.choose hz) else z

/-- For `5 < n`, a valid chain link `h` from `stdWalker` to `stdFinish` on `A` to `B`, with radial facts `hm` and relocation facts `hg`, an unlocked source (`hu`), and `hF` identifying the finish set of `manyLinkMiddle A` with the walker targets, there is a finish correspondence `g` for `manyLinkMiddle A` onto its finish set, and for every walker `w ∈ stdWalker A`, `g (antiFoot A w) = target A w`. -/
theorem many_link_symmetric_landing_corr {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hu : ¬ IsLocked A)
    (hF : finishSet (manyLinkMiddle A) = (stdWalker A).image (target A)) :
    ∃ g, IsFinishCorr (manyLinkMiddle A) g (finishSet (manyLinkMiddle A)) ∧
      ∀ w ∈ stdWalker A, g (antiFoot A w) = target A w := by
  classical
  have hA := h.2.1
  have hon := h.2.2.1
  have hr := ft_radius_pos hA
  have hC := hA.2.1
  have hcardA : 5 < A.card := by have := h.1; omega
  have hWsub : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => (Finset.mem_filter.1 hx).1
  have himp := mslc_improvable h hu
  -- the target polygon of the source
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    obtain ⟨w, hw, hns⟩ := hm.some_unsatisfied
    apply hns
    exact (mlg_foot_self hr (hon w (hWsub w hw))).trans
      (show target A w = w from dite_eq_right hnone).symm
  have ht : target A = Classical.choose htarget := by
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
    rw [ht, hcomp x hx, hσE x (by rw [mslc_sec_ext hon]; exact hx)]
  have hnorm : ∀ x ∈ A, ‖target A x - center A‖ = radius A := fun x hx => by
    rw [← dist_eq_norm]; exact std_target_onSEC hA hon hx
  -- a fixed point
  obtain ⟨e0, he0A, he0W⟩ : ∃ e0 ∈ A, e0 ∉ stdWalker A := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hm.movable.2.1 (Finset.Subset.antisymm (fun x hx => hWsub x hx) hcon)
  have hslot : ∀ w ∈ stdWalker A, ∀ e ∈ A, e ≠ w →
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
  have hsmall : 2 * Real.pi / A.card < Real.pi := by
    have hc6 : (6 : ℝ) ≤ A.card := by exact_mod_cast (show 6 ≤ A.card by omega)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  -- two walkers do not cross
  have hWW : ∀ x ∈ stdWalker A, ∀ y ∈ stdWalker A,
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
      rcases mslc_cw_cases (center A) e0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases mslc_cw_cases (center A) e0 x e with ⟨h3, h4⟩ | ⟨h3, h4⟩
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
      rcases mslc_cw_cases (center A) e0 x y with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · linarith
    have hstep := dfps_poly_step hr φ (show 2 ≤ A.card by omega)
      (Finset.mem_coe.1 (htiso.1.mapsTo (Finset.mem_coe.2 hxA)))
    rw [← htiso.2 x hxA, hnext] at hstep
    have hcw2 : cw (center A) (target A x) (target A y) =
        cw (center A) e0 (target A y) - cw (center A) e0 (target A x) + 2 * Real.pi := by
      rcases mslc_cw_cases (center A) e0 (target A x) (target A y) with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith
      · exact h2
    linarith
  -- the source correspondence is an order isomorphism
  have hmono : ∀ x ∈ A, ∀ y ∈ A, cw (center A) e0 x < cw (center A) e0 y →
      cw (center A) e0 (mslcK A x) < cw (center A) e0 (mslcK A y) := by
    intro x hxA y hyA hlt
    unfold mslcK
    by_cases hxW : x ∈ stdWalker A <;> by_cases hyW : y ∈ stdWalker A
    · rw [ite_eq_left hxW, ite_eq_left hyW]; exact hWW x hxW y hyW hlt
    · rw [ite_eq_left hxW, ite_eq_right hyW]
      exact (hslot x hxW y hyA (fun h => hyW (by rw [h]; exact hxW))).2 hlt
    · rw [ite_eq_right hxW, ite_eq_left hyW]
      exact (hslot y hyW x hxA (fun h => hxW (by rw [h]; exact hyW))).1 hlt
    · rw [ite_eq_right hxW, ite_eq_right hyW]; exact hlt
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; omega)
  have hT : ∀ t ∈ (A \ stdWalker A) ∪ (stdWalker A).image (target A),
      OnSEC (manyLinkMiddle A) t := by
    intro t ht
    show dist t (center (manyLinkMiddle A)) = radius (manyLinkMiddle A)
    rw [hm.center_eq, hm.radius_eq]
    rcases Finset.mem_union.1 ht with h1 | h1
    · exact hon t (Finset.mem_sdiff.1 h1).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
      exact std_target_onSEC hA hon (hWsub w hw)
  have hE : extPts (manyLinkMiddle A) ⊆ (A \ stdWalker A) ∪ (stdWalker A).image (target A) := by
    rw [hm.external]; exact Finset.subset_union_left
  have hcB : center ((A \ stdWalker A) ∪ (stdWalker A).image (target A)) = center A :=
    (ft_center_radius hMne hE hT).1.trans hm.center_eq
  have hCB := fc_noCoRad_onSEC hT
  have hkiso : IsOrderIso A ((A \ stdWalker A) ∪ (stdWalker A).image (target A)) (mslcK A) := by
    refine dfps_iso_of_mono hC hCB hcB (fun x hx => ?_) (fun y hy => ?_) he0A
      (by unfold mslcK; rw [ite_eq_right he0W]) hmono
    · unfold mslcK
      by_cases hw : x ∈ stdWalker A
      · rw [ite_eq_left hw]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
      · rw [ite_eq_right hw]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hw⟩)
    · rcases Finset.mem_union.1 hy with h1 | h1
      · obtain ⟨hyA, hyW⟩ := Finset.mem_sdiff.1 h1
        exact ⟨y, hyA, by unfold mslcK; rw [ite_eq_right hyW]⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
        exact ⟨w, hWsub w hw, by unfold mslcK; rw [ite_eq_left hw]⟩
  -- the finish correspondence on the intermediate set
  have hrad := mlg_rad_facts hA hon hm
  have hantiInj : ∀ w ∈ stdWalker A, ∀ w' ∈ stdWalker A, antiFoot A w = antiFoot A w' →
      w = w' := by
    intro w hw w' hw' he
    apply hrad.1.injOn (hWsub w hw) (hWsub w' hw')
    simp only [mlgRad, ite_eq_left hw, ite_eq_left hw']
    exact he
  have hgw : ∀ w ∈ stdWalker A, mslcG A (antiFoot A w) = target A w := by
    intro w hw
    have hz : ∃ w' ∈ stdWalker A, antiFoot A w' = antiFoot A w := ⟨w, hw, rfl⟩
    unfold mslcG
    rw [dite_eq_left hz]
    obtain ⟨hw', he⟩ := Classical.choose_spec hz
    rw [hantiInj _ hw' w hw he]
  have hEI : ∀ z, z ∈ intPts (manyLinkMiddle A) → z ∉ extPts (manyLinkMiddle A) :=
    fun z hz he => (fc_int_mem hz).2 (fc_ext_mem he).2
  have hhe : ∀ x ∈ A, (fun z => if z ∈ extPts (manyLinkMiddle A) then z else mslcG A z)
      (mlgRad A x) = mslcK A x := by
    intro x hx
    show (if mlgRad A x ∈ extPts (manyLinkMiddle A) then mlgRad A x
      else mslcG A (mlgRad A x)) = mslcK A x
    unfold mslcK mlgRad
    by_cases hw : x ∈ stdWalker A
    · have hi : antiFoot A x ∈ intPts (manyLinkMiddle A) := by
        rw [hm.internal]; exact Finset.mem_image_of_mem _ hw
      rw [ite_eq_left hw, ite_eq_left hw, ite_eq_right (hEI _ hi), hgw x hw]
    · have he : x ∈ extPts (manyLinkMiddle A) := by
        rw [hm.external]; exact Finset.mem_sdiff.2 ⟨hx, hw⟩
      rw [ite_eq_right hw, ite_eq_right hw, ite_eq_left he]
  have hBeq : extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A) =
      (A \ stdWalker A) ∪ (stdWalker A).image (target A) := by
    rw [hm.external, hF]
  refine ⟨mslcG A, ⟨?_, ?_⟩, hgw⟩
  · rw [hBeq]
    exact dfps_iso_transfer hrad hkiso hhe
  · intro z hz
    rw [hm.internal] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [hgw w hw]
    have hreach := himp.2.2 w hw
    have harg : argAt (center A) (antiFoot A w) = argAt (center A) w :=
      mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hon w (hWsub w hw)))
    have hsub (e : P) (he : e ∈ extPts (manyLinkMiddle A)) : e ∈ A.erase w := by
      rw [hm.external] at he
      obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_erase.mpr ⟨fun h => heW (by rw [h]; exact hw), heA⟩
    rw [hm.center_eq]
    unfold Reachable SameSector at hreach
    unfold SameSector
    rcases hreach with hreach | hreach
    · exact Or.inl fun e he' => by
        simpa only [cw, harg] using hreach e (hsub e he')
    · exact Or.inr fun e he' => by
        simpa only [cw, harg] using hreach e (hsub e he')

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
