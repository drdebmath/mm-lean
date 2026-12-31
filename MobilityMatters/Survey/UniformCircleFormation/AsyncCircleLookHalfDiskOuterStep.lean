module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterRadialStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterCaseBStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterFresh
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# UCF ASYNC (#1272): preserve Half-disk transfer state for one event

Source: Flocchini et al. 2017 (arXiv), procedure Half-disk p. 36 and Lemma 5.3.6 pp. 61–63.
A fresh *Look* moves no robot and starts a transfer described by `hdg_fresh`; any other event moves
each robot inside its path (`hdo_step`), which keeps the smallest enclosing disk (`hdo_frame`), the
radial transfers (`hdg_radial_step`) and the off-line case-B transfers (`hdg_caseB_step`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, outer transfer step | `halfDisk_transfer_step` | PROVED (with subtasks #1690, #1692–#1694, all sorry-free) |
| engine: a *Move* keeps its target | `hdo_step` | PROVED |
| engine: a *Look* moves no robot | `hdo_look_pos` | PROVED |
| Lemma 5.3.6, stationary antipodal anchors keep SED | `hdo_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem hdst_seg_decomp {o y f z : P} (h : z ∈ segment ℝ y f) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ z - o = α • (y - o) + β • (f - o) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  refine ⟨α, β, hα, hβ, hαβ, ?_⟩
  calc α • y + β • f - o = α • y + β • f - (α + β) • o := by rw [hαβ, one_smul]
    _ = α • (y - o) + β • (f - o) := by rw [add_smul, smul_sub, smul_sub]; abel

theorem hdst_cross_comb (v y w : P) (α β : ℝ) :
    cross v (α • y + β • w) = α * cross v y + β * cross v w := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem hdst_cross_par {u v w : P} (hu : u ≠ 0) (h1 : cross u v = 0) (h2 : cross u w = 0) :
    cross v w = 0 := by
  have hid : dot u u * cross v w = cross u w * dot u v - cross u v * dot u w := by
    simp only [dot, cross]; ring
  have huu : dot u u ≠ 0 := fun h0 => hu (chg_zero_of hu (by simp only [cross]; ring) h0)
  rw [h1, h2] at hid
  have : dot u u * cross v w = 0 := by rw [hid]; ring
  exact (mul_eq_zero.1 this).resolve_left huu

/-- One event that moves every robot inside its current path keeps the smallest enclosing disk
(the stationary antipodal anchors pin it), the Half-disk property and non-centrality. -/
theorem hdo_frame {n : ℕ} {x x' : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hS : IsHalfDisk (Finset.univ.image x)) (hnc : ¬ IsCentral (Finset.univ.image x))
    (hr : 0 < radius (Finset.univ.image x))
    (hab : Antipodal (Finset.univ.image x) (x a) (x b)) (hpa : p a = {x a}) (hpb : p b = {x b})
    (hall : ∀ k, p k = {x k} ∨
      (cross (x a - center (Finset.univ.image x)) (x k - center (Finset.univ.image x)) = 0 ∧
        ¬ InSED3 (Finset.univ.image x) (x k) ∧
        p k ⊆ segment ℝ (x k) (antiFoot (Finset.univ.image x) (x k)) ∧
        ∀ j, j ≠ k → SameRay ℝ (x j - center (Finset.univ.image x))
            (x k - center (Finset.univ.image x)) →
          dist (x k) (center (Finset.univ.image x)) < dist (x j) (center (Finset.univ.image x))) ∨
      ∃ e, CentralHalfCaseB (Finset.univ.image x) x p (x a - center (Finset.univ.image x)) k e)
    (hpos : ∀ k, x' k ∈ p k) :
    center (Finset.univ.image x') = center (Finset.univ.image x) ∧
      radius (Finset.univ.image x') = radius (Finset.univ.image x) ∧
      IsHalfDisk (Finset.univ.image x') ∧ ¬ IsCentral (Finset.univ.image x') := by
  classical
  set S := Finset.univ.image x with hSd
  set S' := Finset.univ.image x' with hS'd
  set o := center S with ho
  set ρ := radius S with hρd
  obtain ⟨v, hv0, hv⟩ := hS
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem x (Finset.mem_univ k)
  have hmemS' : ∀ k, x' k ∈ S' := fun k => Finset.mem_image_of_mem x' (Finset.mem_univ k)
  have hsed : IsSED S o ρ := isSED_center ⟨x a, hmemS a⟩
  have hdist : ∀ k, dist (x k) o ≤ ρ := fun k => hsed.1 _ (hmemS k)
  obtain ⟨hA1, hA2, hA3⟩ := hab
  have hA1' : dist (x a) o = ρ := hA1
  have hab' : x b - o = -(x a - o) := by rw [hA3, neg_neg]
  have hva : cross v (x a - o) = 0 := by
    have h1 := hv _ (hmemS a)
    have h2 := hv _ (hmemS b)
    rw [hab'] at h2
    have : cross v (-(x a - o)) = -cross v (x a - o) := by
      simp only [cross, PiLp.neg_apply]; ring
    linarith
  have hua : x a - o ≠ 0 := by
    intro h
    have : dist (x a) o = 0 := by rw [dist_eq_norm, h, norm_zero]
    linarith
  have hxo : ∀ k, x k ≠ o := fun k h0 => hnc (by show o ∈ S; rw [← h0]; exact hmemS k)
  have hkey : ∀ k, dist (x' k) o ≤ ρ ∧ cross v (x' k - o) ≤ 0 ∧ x' k ≠ o := by
    intro k
    rcases hall k with h | ⟨-, -, h3, -⟩ | ⟨e, -, he2, he3, he4, he5, -⟩
    · have hk : x' k = x k := by have := hpos k; rw [h] at this; exact this
      rw [hk]
      exact ⟨hdist k, hv _ (hmemS k), hxo k⟩
    · obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hdst_seg_decomp (o := o) (h3 (hpos k))
      have hd : 0 < dist (x k) o := dist_pos.2 (hxo k)
      have hf : antiFoot S (x k) - o = (ρ / 3 / dist (x k) o) • (x k - o) :=
        add_sub_cancel_left _ _
      rw [hf, smul_smul, ← add_smul] at hz
      have hc' : 0 < ρ / 3 / dist (x k) o := by positivity
      have hc : 0 < α + β * (ρ / 3 / dist (x k) o) := by
        rcases eq_or_lt_of_le hα with h0 | h0
        · have hb1 : β = 1 := by linarith
          rw [← h0, hb1]; linarith
        · have := mul_nonneg hβ hc'.le
          linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← dist_eq_norm]
        have h' : (α + β * (ρ / 3 / dist (x k) o)) * dist (x k) o =
            α * dist (x k) o + β * (ρ / 3) := by field_simp
        rw [h']
        have := hdist k
        nlinarith
      · rw [hz, ucf_cross_smul_right]
        have := hv _ (hmemS k)
        nlinarith
      · intro h0
        have h00 : x' k - o = 0 := by rw [h0, sub_self]
        rw [hz] at h00
        rcases smul_eq_zero.1 h00 with h | h
        · linarith
        · exact hxo k (sub_eq_zero.1 h)
    · obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hdst_seg_decomp (o := o) (he5 (hpos k))
      have he2' : dist e o = ρ := he2
      have hf : antiFoot S e - o = (1 / 3 : ℝ) • (e - o) := by
        have : antiFoot S e - o = (ρ / 3 / dist e o) • (e - o) := add_sub_cancel_left _ _
        rw [this, he2']
        congr 1
        field_simp
      rw [hf, smul_smul] at hz
      have hve : cross v (e - o) = 0 :=
        hdst_cross_par hua (by rw [ucf_cross_swap, hva, neg_zero]) he3
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, hz]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα,
          abs_of_nonneg (by positivity), ← dist_eq_norm, ← dist_eq_norm, he2']
        have := hdist k
        nlinarith
      · rw [hz, hdst_cross_comb, hve]
        have := hv _ (hmemS k)
        nlinarith
      · intro h0
        have h00 : x' k - o = 0 := by rw [h0, sub_self]
        rw [hz] at h00
        have hcr := congrArg (cross (x a - o)) h00
        rw [hdst_cross_comb, he3] at hcr
        have hc0 : cross (x a - o) 0 = 0 := by simp only [cross, PiLp.zero_apply]; ring
        rw [hc0] at hcr
        have hα0 : α = 0 := by
          have : α * cross (x a - o) (x k - o) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right he4
        have hb1 : β = 1 := by linarith
        rw [hα0, hb1, zero_smul, zero_add] at h00
        rcases smul_eq_zero.1 h00 with h | h
        · norm_num at h
        · have : dist e o = 0 := by rw [dist_eq_norm, h, norm_zero]
          linarith
  have ha' : x' a = x a := by have := hpos a; rw [hpa] at this; exact this
  have hb' : x' b = x b := by have := hpos b; rw [hpb] at this; exact this
  have hsed' : IsSED S' o ρ := by
    refine ⟨fun z hz => ?_, fun c' ρ' hcov => ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hkey k).1
    · have h1 := hcov _ (hmemS' a)
      have h2 := hcov _ (hmemS' b)
      rw [ha'] at h1
      rw [hb'] at h2
      have h3 : dist (x a) (x b) = 2 * ρ := by
        have : x a - x b = (x a - o) - (x b - o) := by abel
        rw [dist_eq_norm, this, hab', sub_neg_eq_add, ← two_smul ℝ, norm_smul, ← dist_eq_norm,
          hA1']
        norm_num
      have := dist_triangle (x a) c' (x b)
      rw [dist_comm c' (x b)] at this
      linarith
  obtain ⟨hc1, hc2⟩ := isSED_unique (isSED_center ⟨x' a, hmemS' a⟩) hsed'
  refine ⟨hc1, hc2, ⟨v, hv0, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hc1]
    exact (hkey k).2.1
  · intro hcen
    unfold IsCentral at hcen
    rw [hc1] at hcen
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hcen
    exact (hkey k).2.2 hk

/-- One event of the engine, with the target kept by a *Move* that advances (refines `chg_step`). -/
theorem hdo_step {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨ (r.state (w + 1)).phase i = .idle ∨
      ∃ y : P, (r.state w).phase i = .moving y ∧ (r.state (w + 1)).phase i = .moving y ∧
        r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs]
  generalize r.ev w = e
  cases e with
  | idle => exact Or.inl rfl
  | look j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · exact Or.inl rfl
    · exact Or.inl rfl
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · left
      delta Function.update
      dsimp only
      split
      · rename_i h
        subst h
        rfl
      · rfl
    · exact Or.inl rfl
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      split
      · rename_i hon
        by_cases hij : i = j
        · subst hij
          refine Or.inr (Or.inr ⟨y, hj, hj, ?_⟩)
          delta Function.update
          dsimp only
          split
          · exact hon
          · rename_i h
            exact absurd rfl h
        · left
          delta Function.update
          dsimp only
          split
          · rename_i h
            exact absurd h hij
          · rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | arrive j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inl (Function.update_self _ _ _))
      · left
        delta Function.update
        dsimp only
        split
        · rename_i h
          exact absurd h hij
        · rfl
    · exact Or.inl rfl

/-- A *Look* moves no robot. -/
theorem hdo_look_pos {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (k : Fin n) (h : r.ev w = .look k) : r.posAt (w + 1) = r.posAt w := by
  funext i
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs, h]
  simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
  split <;> rfl

/-- Lemma 5.3.6: one event keeps the Half-disk transfer state while no robot is in `SED/3`. -/
theorem halfDisk_transfer_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (laws : CentralHalfPathLaws r W Fs Cr path) (s : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hD' : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    (hstate : HalfDiskTransferState r path s)
    (hout : ∀ k, ¬ InSED3 (cfgAt r s) (r.posAt s k))
    (hpre : ¬ IsPreRegular (cfgAt r s)) :
    HalfDiskTransferState r path (s + 1) := by
  classical
  have hinj : Function.Injective (r.posAt s) := by
    intro i j hij
    by_contra hne
    have hj := laws.pos_mem s j
    rw [← hij] at hj
    exact Set.disjoint_left.1 (hD i j hne) (laws.pos_mem s i) hj
  obtain ⟨hS, hnc, hr, a, b, hab, hpa, hpb, hall⟩ := hstate
  by_cases hfr : ∃ k, (r.state s).phase k = .idle ∧ r.ev s = .look k
  · obtain ⟨k, hk, hev⟩ := hfr
    have hpos := hdo_look_pos r s k hev
    have hcfg : cfgAt r (s + 1) = cfgAt r s := by unfold cfgAt; rw [hpos]
    have hsh : ∀ i, i ≠ k → path (s + 1) i ⊆ path s i := fun i hi =>
      laws.shrink s i (by rintro ⟨h1, -⟩; rw [hev] at h1; cases h1; exact hi rfl)
    have hmem : ∀ i, r.posAt s i ∈ path (s + 1) i := fun i => by
      have := laws.pos_mem (s + 1) i; rwa [hpos] at this
    have hsing : ∀ i, i ≠ k → path s i = {r.posAt s i} → path (s + 1) i = {r.posAt s i} :=
      fun i hi h => Set.Subset.antisymm (h ▸ hsh i hi) (Set.singleton_subset_iff.2 (hmem i))
    have hF := hdg_fresh hn r path laws s (a := a) (b := b) (k := k) hinj hS hnc hr hab hout hpre
      hk hev
    simp only [HalfDiskTransferState, hcfg, hpos]
    have hanc : ∀ c, path s c = {r.posAt s c} → (c = a ∨ c = b) →
        path (s + 1) c = {r.posAt s c} := by
      intro c hc hcab
      by_cases hck : c = k
      · subst hck
        rcases hF with h | ⟨h1, h2, -⟩
        · exact h
        · rcases hcab with h | h
          · exact absurd h h1
          · exact absurd h h2
      · exact hsing c hck hc
    refine ⟨hS, hnc, hr, a, b, hab, hanc a hpa (Or.inl rfl), hanc b hpb (Or.inr rfl), ?_⟩
    intro i
    by_cases hik : i = k
    · subst hik
      rcases hF with h | ⟨-, -, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hall i with h | ⟨h1, h2, h3, h4⟩ | ⟨e, he⟩
      · exact Or.inl (hsing i hik h)
      · exact Or.inr (Or.inl ⟨h1, h2, (hsh i hik).trans h3, h4⟩)
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := he
        exact Or.inr (Or.inr ⟨e, c1, c2, c3, c4, (hsh i hik).trans c5, c6⟩)
  · push Not at hfr
    have hsh : ∀ i, path (s + 1) i ⊆ path s i := fun i =>
      laws.shrink s i (fun h => hfr i h.2 h.1)
    have hseg : ∀ k, r.posAt (s + 1) k ≠ r.posAt s k → path (s + 1) k = {r.posAt (s + 1) k} ∨
        ∃ y, path s k = segment ℝ (r.posAt s k) y ∧
          path (s + 1) k = segment ℝ (r.posAt (s + 1) k) y := by
      intro k hk
      rcases hdo_step r s k with h | h | ⟨y, h1, h2, -⟩
      · exact absurd h hk
      · exact Or.inl (laws.idle _ _ h)
      · exact Or.inr ⟨y, laws.moving _ _ _ h1, laws.moving _ _ _ h2⟩
    have hpos : ∀ k, r.posAt (s + 1) k ∈ path s k := fun k => hsh k (laws.pos_mem _ _)
    obtain ⟨hc, hρ, hS', hnc'⟩ := hdo_frame (x := r.posAt s) (x' := r.posAt (s + 1))
      (p := path s) hS hnc hr hab hpa hpb hall hpos
    have hfix : ∀ c, path s c = {r.posAt s c} → r.posAt (s + 1) c = r.posAt s c := by
      intro c hc
      have := hpos c
      rwa [hc] at this
    have hsing : ∀ c, path s c = {r.posAt s c} →
        path (s + 1) c = {r.posAt (s + 1) c} := by
      intro c hc
      rw [hfix c hc]
      exact Set.Subset.antisymm (hc ▸ hsh c)
        (Set.singleton_subset_iff.2 (hfix c hc ▸ laws.pos_mem (s + 1) c))
    simp only [HalfDiskTransferState]
    refine ⟨hS', hnc', ?_, a, b, ?_, hsing a hpa, hsing b hpb, ?_⟩
    · show 0 < radius (Finset.univ.image (r.posAt (s + 1)))
      rw [hρ]; exact hr
    · show Antipodal (Finset.univ.image (r.posAt (s + 1))) _ _
      unfold Antipodal OnSEC
      rw [hfix a hpa, hfix b hpb, hc, hρ]
      exact hab
    · intro i
      rcases hall i with h | h | ⟨e, he⟩
      · exact Or.inl (hsing i h)
      · rcases hdg_radial_step (x := r.posAt s) (x' := r.posAt (s + 1)) (p := path s)
          (p' := path (s + 1)) hinj hS hnc hr hab hpa hpb hall (laws.pos_mem (s + 1)) hsh hseg
          hc hρ h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases hdg_caseB_step (x := r.posAt s) (x' := r.posAt (s + 1)) (p := path s)
          (p' := path (s + 1)) hinj hS hnc hr hab hpa hpb hall (laws.pos_mem (s + 1)) hsh hseg
          hc hρ he with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr ⟨e, h'⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
