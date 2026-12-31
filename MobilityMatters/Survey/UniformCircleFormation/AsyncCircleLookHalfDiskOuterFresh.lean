module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths

@[expose] public section

/-!
# UCF ASYNC (#1329): fresh Look in the Half-disk transfer state

| Source | Lean name | Status |
| --- | --- | --- |
| procedure Half-disk p. 36, fresh Look | `hdg_fresh` | PROVED |

Proof (Flocchini2017Uniform, procedure Half-disk p. 36, Lemma 5.3.6 pp. 61-63). The fresh path lies
on `[x k, d]` with `d ∈ genDest`; staying, Regular, Pre-regular (`hpre`) and Central (`hnc`) leave
`d = x k` or `d ∈ halfDiskDest`. Every principal direction is a multiple of `x a - o`
(`hdo_principal`). Case A: `d = F'(x k)` (no robot in `SED/3`), `k` is closest on its ray, strictly
by injectivity (`hfr_ray_eq`); an anchor closest on its ray would make that ray a singleton
(`hfr_line_eq`), so the two rays would hold at most `2 + 1 < 5` robots. Case B: off the line it
is `CentralHalfCaseB`; on the line `k` lies on the ray of `e` strictly inside `SEC` (the opposite ray
would put every robot on the line with a singleton ray, i.e. case A), and `F'(e) = F'(x k)`: a
radial transfer. The remaining case needs a robot in `SED/3`. Imports unchanged. Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem hfr_cross_par {v w z : P} (hv : v ≠ 0) (hw : cross v w = 0) (hz : cross v z = 0) :
    cross w z = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, w = l • v := ⟨_, hdo_parallel hv hw⟩
  rw [hl, hdo_cross_comm, hdo_cross_smul, hdo_cross_comm z v, hz]
  ring

/-- Two points on one ray from `o` at the same distance coincide. -/
theorem hfr_ray_eq {o y z : P} (hsr : SameRay ℝ (y - o) (z - o)) (hy : y ≠ o) (hz : z ≠ o)
    (hd : dist y o = dist z o) : y = z := by
  obtain ⟨m, hm, hmk⟩ := hsr.exists_pos_left (sub_ne_zero.2 hy) (sub_ne_zero.2 hz)
  rw [dist_eq_norm, dist_eq_norm, ← hmk, norm_smul, Real.norm_of_nonneg hm.le] at hd
  have hn : ‖y - o‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have hm1 : m = 1 := by
    have h2 : m * ‖y - o‖ = 1 * ‖y - o‖ := by linarith
    exact mul_right_cancel₀ hn h2
  rw [hm1, one_smul] at hmk
  exact sub_left_injective hmk

/-- Two points of the line of `v` through `o`, on the same side of `o` and at the same distance,
coincide. -/
theorem hfr_line_eq {o v y z : P} (hv : v ≠ 0) (hy : cross v (y - o) = 0)
    (hz : cross v (z - o) = 0) (hn : dist y o = dist z o)
    (hs : 0 < dot v (y - o) * dot v (z - o)) : y = z := by
  have iy := hdo_id v (y - o)
  have iz := hdo_id v (z - o)
  rw [hy] at iy
  rw [hz] at iz
  have hyy : dot (y - o) (y - o) = dot (z - o) (z - o) := by
    rw [← hdo_norm_sq, ← hdo_norm_sq, ← dist_eq_norm, ← dist_eq_norm, hn]
  have hsq : dot v (y - o) ^ 2 = dot v (z - o) ^ 2 := by
    linear_combination iy - iz + dot v v * hyy
  have hD : dot v (y - o) = dot v (z - o) := by
    have hf : (dot v (y - o) - dot v (z - o)) * (dot v (y - o) + dot v (z - o)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hf with h | h
    · linarith
    · exfalso
      have h2 : dot v (z - o) = -dot v (y - o) := by linarith
      rw [h2] at hs
      nlinarith [sq_nonneg (dot v (y - o))]
  have e1 := hdo_parallel hv hy
  have e2 := hdo_parallel hv hz
  rw [hD] at e1
  exact sub_left_injective (e1.trans e2.symm)

/-- A fresh Look in the Half-disk transfer state with no robot in `SED/3` (procedure Half-disk,
p. 36): the robot stays, or (not being an anchor) starts a radial transfer as the robot closest on
its ray (case A, or case B on the ray of its anchor), or an off-line case-B transfer. -/
theorem hdg_fresh {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (s : ℕ)
    {a b k : Fin n} (hinj : Function.Injective (r.posAt s))
    (hS : IsHalfDisk (cfgAt r s)) (hnc : ¬ IsCentral (cfgAt r s)) (hr : 0 < radius (cfgAt r s))
    (hab : Antipodal (cfgAt r s) (r.posAt s a) (r.posAt s b))
    (hout : ∀ j, ¬ InSED3 (cfgAt r s) (r.posAt s j))
    (hpre : ¬ IsPreRegular (cfgAt r s))
    (hidle : (r.state s).phase k = .idle) (hlook : r.ev s = .look k) :
    path (s + 1) k = {r.posAt s k} ∨
      (k ≠ a ∧ k ≠ b ∧
        ((cross (r.posAt s a - center (cfgAt r s)) (r.posAt s k - center (cfgAt r s)) = 0 ∧
        ¬ InSED3 (cfgAt r s) (r.posAt s k) ∧
        path (s + 1) k ⊆ segment ℝ (r.posAt s k) (antiFoot (cfgAt r s) (r.posAt s k)) ∧
        ∀ j, j ≠ k → SameRay ℝ (r.posAt s j - center (cfgAt r s)) (r.posAt s k - center (cfgAt r s)) →
          dist (r.posAt s k) (center (cfgAt r s)) < dist (r.posAt s j) (center (cfgAt r s))) ∨
          ∃ e, CentralHalfCaseB (cfgAt r s) (r.posAt s) (path (s + 1)) (r.posAt s a - center (cfgAt r s)) k e)) := by
  obtain ⟨hpos, d, hd, hpsub⟩ := laws.fresh s k hidle hlook
  have hkmem : r.posAt s k ∈ path (s + 1) k := by
    have := laws.pos_mem (s + 1) k
    rwa [hpos] at this
  have hstay : d = r.posAt s k → path (s + 1) k = {r.posAt s k} := by
    intro hdx
    apply Set.Subset.antisymm
    · intro q hq
      have := hpsub hq
      rwa [hdx, segment_same] at this
    · exact Set.singleton_subset_iff.2 hkmem
  have hd' : d = r.posAt s k ∨ d ∈ halfDiskDest (cfgAt r s) (r.posAt s k) := by
    unfold genDest orStay at hd
    split_ifs at hd with hne
    · unfold genStep at hd
      by_cases hReg : IsRegular (cfgAt r s)
      · rw [ite_eq_left hReg, Set.mem_singleton_iff] at hd
        exact Or.inl hd
      rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_left hS] at hd
      exact Or.inr hd
    · exact Or.inl (Set.mem_singleton_iff.1 hd)
  rcases hd' with hdx | hdh
  · left; exact hstay hdx
  right
  have hmemS : ∀ j, r.posAt s j ∈ cfgAt r s :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hxo : ∀ j, r.posAt s j ≠ center (cfgAt r s) := fun j h =>
    hnc (show center (cfgAt r s) ∈ cfgAt r s from h ▸ hmemS j)
  have hdisk : ∀ z ∈ cfgAt r s, dist z (center (cfgAt r s)) ≤ radius (cfgAt r s) :=
    fun z hz => (isSED_center ⟨_, hmemS a⟩).1 z hz
  have hS5 : 5 ≤ (cfgAt r s).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hn
  set S := cfgAt r s with hSdef
  have hu0 : r.posAt s a - center S ≠ 0 := sub_ne_zero.2 (hxo a)
  obtain ⟨v, hv, hdv⟩ := hdh
  obtain ⟨c, hc, rfl⟩ := hdo_principal (hmemS a) (hmemS b) hab.2.2 hu0 hv
  have hV0 : c • (r.posAt s a - center S) ≠ 0 := smul_ne_zero hc hu0
  have hcv : ∀ z, cross (c • (r.posAt s a - center S)) z = c * cross (r.posAt s a - center S) z :=
    fun z => cross_smul_left c _ z
  unfold halfDiskMoves at hdv
  by_cases hA : HalfCaseA S (c • (r.posAt s a - center S))
  · -- case A: all collinear, radial move of the closest robot of a ray
    rw [ite_eq_left hA] at hdv
    obtain ⟨σ, hσ, hcard, ⟨hxk, hmin⟩, hif⟩ := hdv
    rw [ite_eq_right (hout k)] at hif
    subst hif
    have hxk' := hxk
    simp only [rayPts, Finset.mem_filter] at hxk'
    obtain ⟨-, hxv, hxσ⟩ := hxk'
    have hci : cross (r.posAt s a - center S) (r.posAt s k - center S) = 0 := by
      rw [hcv] at hxv; exact (mul_eq_zero.1 hxv).resolve_left hc
    have hcl : ∀ j, j ≠ k → SameRay ℝ (r.posAt s j - center S) (r.posAt s k - center S) →
        dist (r.posAt s k) (center S) < dist (r.posAt s j) (center S) := by
      intro j hj hsr
      have hjray : r.posAt s j ∈ rayPts S (c • (r.posAt s a - center S)) (-σ) := by
        simp only [rayPts, Finset.mem_filter]
        obtain ⟨m, hm, hmk⟩ :=
          hsr.exists_pos_left (sub_ne_zero.2 (hxo j)) (sub_ne_zero.2 (hxo k))
        refine ⟨hmemS j, ?_, ?_⟩
        · have h1 := hxv; rw [← hmk, hdo_cross_smul] at h1
          exact (mul_eq_zero.1 h1).resolve_left hm.ne'
        · have h1 := hxσ; rw [← hmk, hdo_dot_smul] at h1
          by_contra hneg; push Not at hneg
          nlinarith [mul_nonneg hm.le (neg_nonneg.2 hneg)]
      rcases (hmin _ hjray).lt_or_eq with h | h
      · exact h
      · exfalso
        exact hj (hinj (hfr_ray_eq hsr (hxo j) (hxo k) h.symm))
    have hk_not : dist (r.posAt s k) (center S) ≠ radius S := by
      intro hkR
      have hsub1 : rayPts S (c • (r.posAt s a - center S)) (-σ) ⊆ {r.posAt s k} := by
        intro z hz
        have hz' := hz
        simp only [rayPts, Finset.mem_filter] at hz'
        obtain ⟨hzS, hzc, hzd⟩ := hz'
        rw [Finset.mem_singleton]
        have hzR : dist z (center S) = radius S :=
          le_antisymm (hdisk z hzS) (by rw [← hkR]; exact hmin z hz)
        refine hfr_line_eq hV0 hzc hxv (hzR.trans hkR.symm) ?_
        rcases hσ with h | h <;> subst h <;> nlinarith [mul_pos hzd hxσ]
      have hc1 : (rayPts S (c • (r.posAt s a - center S)) (-σ)).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le
      have hcov : S ⊆ rayPts S (c • (r.posAt s a - center S)) σ ∪
          rayPts S (c • (r.posAt s a - center S)) (-σ) := by
        intro z hz
        have hzc : cross (c • (r.posAt s a - center S)) (z - center S) = 0 := hA.1 z hz
        have hz0 : z - center S ≠ 0 :=
          sub_ne_zero.2 (fun h => hnc (show center S ∈ S from h ▸ hz))
        have hD : dot (c • (r.posAt s a - center S)) (z - center S) ≠ 0 := by
          intro h0
          have i := hdo_id (c • (r.posAt s a - center S)) (z - center S)
          rw [hzc, h0] at i
          have := mul_pos (hdo_dot_pos hV0) (hdo_dot_pos hz0)
          nlinarith
        simp only [Finset.mem_union, rayPts, Finset.mem_filter]
        rcases hσ with h | h <;> subst h <;> rcases lt_or_gt_of_ne hD with h1 | h1
        · right; exact ⟨hz, hzc, by linarith⟩
        · left; exact ⟨hz, hzc, by linarith⟩
        · left; exact ⟨hz, hzc, by linarith⟩
        · right; exact ⟨hz, hzc, by linarith⟩
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    have hka : k ≠ a := fun h => hk_not (by rw [h]; exact hab.1)
    have hkb : k ≠ b := fun h => hk_not (by rw [h]; exact hab.2.1)
    exact ⟨hka, hkb, Or.inl ⟨hci, hout k, hpsub, hcl⟩⟩
  rw [ite_eq_right hA] at hdv
  by_cases hB : HalfCaseB S (c • (r.posAt s a - center S))
  · -- case B: the angularly closest robot moves to the anchor's `SEC/3` point
    rw [ite_eq_left hB] at hdv
    obtain ⟨σ, hσ, -, e, he, heS, hxe, hclo, htie, rfl⟩ := hdv
    simp only [rayPts, Finset.mem_filter] at he
    obtain ⟨heS', hev, heσ⟩ := he
    have hce : cross (r.posAt s a - center S) (e - center S) = 0 := by
      rw [hcv] at hev; exact (mul_eq_zero.1 hev).resolve_left hc
    have heo : e ≠ center S := fun h => hnc (show center S ∈ S from h ▸ heS')
    have hw : e - center S ≠ 0 := sub_ne_zero.2 heo
    by_cases hci : cross (r.posAt s a - center S) (r.posAt s k - center S) = 0
    · obtain ⟨t, ht⟩ : ∃ t : ℝ, r.posAt s k - center S = t • (e - center S) :=
        ⟨_, hdo_parallel hw (hfr_cross_par hu0 hce hci)⟩
      rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
      · exfalso
        apply hA
        have hpi : theta S e (r.posAt s k) = Real.pi := by
          rw [hdo_theta, ht, InnerProductGeometry.angle_smul_right_of_neg _ _ ht0,
            InnerProductGeometry.angle_self_neg_of_nonzero hw]
        have hall' : ∀ z ∈ S, z ≠ e → ∃ ρ1 : ℝ, ρ1 < 0 ∧ z - center S = ρ1 • (e - center S) := by
          intro z hz hze
          have h1 := hclo z hz hze
          rw [hpi] at h1
          have h2 : theta S e z = Real.pi := le_antisymm (InnerProductGeometry.angle_le_pi _ _) h1
          rw [hdo_theta] at h2
          exact (InnerProductGeometry.angle_eq_pi_iff.1 h2).2
        refine ⟨fun z hz => ?_, σ, hσ, ?_⟩
        · by_cases hze : z = e
          · rw [hze]; exact hev
          · obtain ⟨ρ1, -, hρ1⟩ := hall' z hz hze
            rw [hρ1, hdo_cross_smul, hev, mul_zero]
        · have hsub : rayPts S (c • (r.posAt s a - center S)) σ ⊆ {e} := by
            intro z hz
            simp only [rayPts, Finset.mem_filter] at hz
            rw [Finset.mem_singleton]
            by_contra hze
            obtain ⟨ρ1, hρ1, hzr⟩ := hall' z hz.1 hze
            have h1 := hz.2.2
            rw [hzr, hdo_dot_smul] at h1
            nlinarith [mul_pos_of_neg_of_neg hρ1 hρ1]
          calc (rayPts S (c • (r.posAt s a - center S)) σ).card ≤ ({e} : Finset P).card :=
                Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton e
            _ < 3 := by norm_num
      · exfalso
        exact hxo k (sub_eq_zero.1 (by rw [ht, ht0, zero_smul]))
      · have hR := hr.ne'
        have ht' := ht0.ne'
        have hd : dist (r.posAt s k) (center S) = t * radius S := by
          rw [dist_eq_norm, ht, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm,
            show dist e (center S) = radius S from heS]
        have hAe' : antiFoot S e - center S = (1 / 3 : ℝ) • (e - center S) := by
          unfold antiFoot
          rw [add_sub_cancel_left, show dist e (center S) = radius S from heS]
          congr 1
          field_simp
        have hAi : antiFoot S (r.posAt s k) - center S = (1 / 3 : ℝ) • (e - center S) := by
          unfold antiFoot
          rw [hd, ht, smul_smul, add_sub_cancel_left]
          congr 1
          field_simp
        have hAe : antiFoot S e = antiFoot S (r.posAt s k) :=
          sub_left_injective (hAe'.trans hAi.symm)
        have ht1 : t < 1 := by
          have hle : t * radius S ≤ 1 * radius S := by
            rw [← hd, one_mul]; exact hdisk _ (hmemS k)
          rcases lt_or_eq_of_le (le_of_mul_le_mul_right hle hr) with h | h
          · exact h
          · exfalso
            apply hxe
            exact sub_left_inj.1
              (show r.posAt s k - center S = e - center S by rw [ht, h, one_smul])
        have hkR : dist (r.posAt s k) (center S) < radius S := by
          rw [hd]; nlinarith
        have hka : k ≠ a := fun h => by
          rw [h] at hkR
          linarith [show dist (r.posAt s a) (center S) = radius S from hab.1]
        have hkb : k ≠ b := fun h => by
          rw [h] at hkR
          linarith [show dist (r.posAt s b) (center S) = radius S from hab.2.1]
        refine ⟨hka, hkb, Or.inl ⟨hci, hout k, ?_, ?_⟩⟩
        · rw [← hAe]; exact hpsub
        · intro j hj hsr
          by_cases hje : r.posAt s j = e
          · rw [hje, show dist e (center S) = radius S from heS]
            exact hkR
          · have hθ : theta S e (r.posAt s j) = theta S e (r.posAt s k) := by
              rw [hdo_theta, hdo_theta]
              exact hdo_angle_sameRay hsr (sub_ne_zero.2 (hxo j)) (sub_ne_zero.2 (hxo k))
            rcases (htie _ (hmemS j) hje hθ).lt_or_eq with h | h
            · exact h
            · exfalso
              exact hj (hinj (hfr_ray_eq hsr (hxo j) (hxo k) h.symm))
    · have hka : k ≠ a := fun h => hci (by rw [h, hdo_cross_self])
      have hkb : k ≠ b := fun h => hci (by
        rw [h, show r.posAt s b - center S = -(r.posAt s a - center S) by rw [hab.2.2, neg_neg],
          hdo_cross_neg_right, hdo_cross_self, neg_zero])
      exact ⟨hka, hkb, Or.inr ⟨e, heS', heS, hce, hci, hpsub,
        fun j _ hje => ⟨hclo _ (hmemS j) hje, htie _ (hmemS j) hje⟩⟩⟩
  · -- the turn case needs a principal ray meeting `SED/3`
    exfalso
    apply hB
    refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
    simp only [rayPts, Finset.mem_filter] at hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz.1
    exact hout j

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
