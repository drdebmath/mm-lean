module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfRaysFreshA
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfRaysFreshB
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfRaysFreshC
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfRaysCaseBStatic
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfRaysCaseBMover

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (ray clause)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_rays` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If two configurations have the same smallest enclosing circle centre and radius, `antiFoot` of any point is the same in both. -/
theorem chr_af {S S1 : Finset P} (hc : center S1 = center S) (hr : radius S1 = radius S) (e : P) :
    antiFoot S1 e = antiFoot S e := by
  unfold antiFoot
  rw [hc, hr]

/-- Transfers a Case B witness from the configuration `S` to `S1` when centre and radius agree: if `e` lies in `S1` and on the circle of `S`, is collinear with `v` and the centre, robot `m` is off that line, its path lies in the segment to the anti-foot of `e`, and `m` minimises `theta` around `e` among the other robots, then `CentralHalfCaseBCore S1 x1 p1 v m e` holds. -/
theorem chr_mk {n : ℕ} {S S1 : Finset P} {x1 : Fin n → P} {p1 : Fin n → Set P} {v : P}
    {m : Fin n} {e : P} (hc : center S1 = center S) (hr : radius S1 = radius S) (heS : e ∈ S1)
    (hon : OnSEC S e) (hce : cross v (e - center S) = 0) (hcx : cross v (x1 m - center S) ≠ 0)
    (hp : p1 m ⊆ segment ℝ (x1 m) (antiFoot S e))
    (hth : ∀ j, j ≠ m → x1 j ≠ e → theta S e (x1 m) ≤ theta S e (x1 j) ∧
      (theta S e (x1 j) = theta S e (x1 m) → dist (x1 m) (center S) ≤ dist (x1 j) (center S))) :
    CentralHalfCaseBCore S1 x1 p1 v m e := by
  have hth' : ∀ u w, theta S1 u w = theta S u w := by
    intro u w
    unfold theta
    rw [hc]
  refine ⟨heS, ?_, by rw [hc]; exact hce, by rw [hc]; exact hcx, by rw [chr_af hc hr]; exact hp,
    fun j hj hje => by rw [hth', hth', hc]; exact hth j hj hje⟩
  show dist e (center S1) = radius S1
  rw [hc, hr]
  exact hon

/-- A point `e` on the smallest enclosing circle that is collinear with the centre and the anchor `xa` of an antipodal pair `(xa, xb)` (positive radius) is one of the two anchors: `e = xa` or `e = xb`. -/
theorem chr_anchor_pt {S : Finset P} {xa xb e : P} (hR : 0 < radius S) (hab : Antipodal S xa xb)
    (he : OnSEC S e) (hce : cross (xa - center S) (e - center S) = 0) : e = xa ∨ e = xb := by
  set o := center S
  have hdA : dist xa o = radius S := hab.1
  have hdB : dist xb o = radius S := hab.2.1
  have hBA : xb - o = -(xa - o) := by rw [hab.2.2, neg_neg]
  have hxao : xa - o ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, dist_self] at hdA
    linarith
  have heR : dist e o = radius S := he
  have heo : e - o ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, dist_self] at heR
    linarith
  have hca : cross (xa - o) (xa - o) = 0 := by simp only [cross]; ring
  have hde : dot (xa - o) (e - o) ≠ 0 := fun h0 => heo (chg_zero_of hxao hce h0)
  have hda : dot (xa - o) (xa - o) ≠ 0 := fun h0 => hxao (chg_zero_of hxao hca h0)
  have hl : ∀ z, dist z o = radius S → dot (z - o) (z - o) = radius S ^ 2 := by
    intro z hz
    rw [← chg_dist_sq_dot, hz]
  rcases lt_or_gt_of_ne (mul_ne_zero hde hda) with h | h
  · right
    have heq := chsf_eq_of_ray hxao hce (q := xb - o) (by rw [hBA, ch4_cross_neg_right, hca, neg_zero])
      (by rw [hBA, chsf_dot_neg, mul_neg]; linarith) (by rw [hl e heR, hl xb hdB])
    exact sub_left_injective heq
  · left
    exact sub_left_injective (chsf_eq_of_ray hxao hce hca h (by rw [hl e heR, hl xa hdA]))

/-- If `x1` lies on `[x, y]` and `q` lies on `[x1, y]`, then `x1` lies on `[x, q]`. -/
theorem chr_seg_order {x x1 y q : P} (h1 : x1 ∈ segment ℝ x y) (h2 : q ∈ segment ℝ x1 y) :
    x1 ∈ segment ℝ x q := by
  rw [mem_segment_iff_wbtw] at *
  exact h1.trans_right_left h2

/-- If `x1` lies on `[x, y]` and `y` lies on `[x, A]`, then the segment `[x1, y]` is contained in `[x1, A]`. -/
theorem chr_seg_sub {x x1 y A : P} (h1 : x1 ∈ segment ℝ x y) (h2 : y ∈ segment ℝ x A) :
    segment ℝ x1 y ⊆ segment ℝ x1 A := by
  have hy : y ∈ segment ℝ x1 A := by
    rw [mem_segment_iff_wbtw] at *
    exact h2.trans_left_right h1
  exact (convex_segment x1 A).segment_subset (left_mem_segment ℝ x1 A) hy

/-- If `x - o` and `q - o` point in the same direction and `x1` lies on the segment `[x, q]`, then `x1 - o` also points in the same direction as `q - o`. -/
theorem chr_sameRay_seg {o x x1 q : P} (h : SameRay ℝ (x - o) (q - o)) (h1 : x1 ∈ segment ℝ x q) :
    SameRay ℝ (x1 - o) (q - o) := by
  obtain ⟨t, u, ht, hu, htu, rfl⟩ := h1
  have e1 : t • (x - o) + u • (q - o) = t • x + u • q - (t + u) • o := by
    rw [smul_sub, smul_sub, add_smul]
    abel
  rw [htu, one_smul] at e1
  rw [← e1]
  exact (h.nonneg_smul_left ht).add_left ((SameRay.refl (q - o)).nonneg_smul_left hu)

theorem chr_engine_mover {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) (y : P)
    (hy : (r.state w).phase i = .moving y) :
    (r.state (w + 1)).phase i = .moving y ∨ (r.state (w + 1)).phase i = .idle := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  rw [hs]
  generalize r.ev w = e
  cases e with
  | idle => exact Or.inl hy
  | look j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i hj
      left
      simp only [Function.update_apply]
      split_ifs with h
      · subst h
        rw [hy] at hj
        cases hj
      · exact hy
    · exact Or.inl hy
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf hj
      left
      simp only [Function.update_apply]
      split_ifs with h
      · subst h
        rw [hy] at hj
        cases hj
      · exact hy
    · exact Or.inl hy
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact Or.inl hy
      · exact Or.inl hy
    · exact Or.inl hy
  | arrive j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · simp only [Function.update_apply]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl hy
    · exact Or.inl hy

theorem chr_fresh {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {n : ℕ} (hn : 5 ≤ n)
    {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hS : S = Finset.univ.image x) (hH : IsHalfDisk S) (hC : ¬ IsCentral S)
    (hR : 0 < radius S) (h3 : ∃ k, InSED3 S (x k)) (hcard : 5 ≤ S.card)
    (havoid : ∀ i q, q ∈ p i → q ≠ center S) (hmem : ∀ i, x i ∈ p i)
    (hseg : ∀ i, ∃ d, p i = segment ℝ (x i) d) (hD : ∀ i j, i ≠ j → Disjoint (p i) (p j))
    (hab : let o := center S;
      Antipodal S (x a) (x b) ∧ p a = {x a} ∧ p b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, p i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ p i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            p i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x p (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ p k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ p i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ p j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    (k : Fin n) (hk : p k = {x k}) {d : P} (hd : d ∈ genDest W Fs Cr S (x k)) :
    ∀ q ∈ segment ℝ (x k) d, q ≠ center S ∧
      (SameRay ℝ (x k - center S) (q - center S) ∨
        (q = d ∧ ∃ e ∈ S, OnSEC S e ∧ cross (x a - center S) (e - center S) = 0 ∧
          cross (x a - center S) (x k - center S) ≠ 0 ∧ d = antiFoot S e ∧
          ∀ j, j ≠ k → x j ≠ e → theta S e (x k) ≤ theta S e (x j) ∧
            (theta S e (x j) = theta S e (x k) →
              dist (x k) (center S) ≤ dist (x j) (center S))) ∨
        ∀ j, j ≠ k → ∀ q' ∈ p j, ¬ SameRay ℝ (q - center S) (q' - center S)) := by
  classical
  have hxS : ∀ i, x i ∈ S := fun i => by
    rw [hS]
    exact Finset.mem_image_of_mem x (Finset.mem_univ i)
  have htriv : ∀ q ∈ segment ℝ (x k) (x k), q ≠ center S ∧
      (SameRay ℝ (x k - center S) (q - center S) ∨
        (q = x k ∧ ∃ e ∈ S, OnSEC S e ∧ cross (x a - center S) (e - center S) = 0 ∧
          cross (x a - center S) (x k - center S) ≠ 0 ∧ x k = antiFoot S e ∧
          ∀ j, j ≠ k → x j ≠ e → theta S e (x k) ≤ theta S e (x j) ∧
            (theta S e (x j) = theta S e (x k) →
              dist (x k) (center S) ≤ dist (x j) (center S))) ∨
        ∀ j, j ≠ k → ∀ q' ∈ p j, ¬ SameRay ℝ (q - center S) (q' - center S)) := by
    intro q hq
    rw [segment_same, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨havoid k _ (hmem k), Or.inl (SameRay.refl _)⟩
  unfold genDest genStep at hd
  by_cases hReg : IsRegular S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hReg)] at hd
    have : d = x k := by
      unfold orStay at hd
      split_ifs at hd <;> exact hd
    subst this
    exact htriv
  rw [ite_eq_right_of_eq_false _ _ (eq_false hReg)] at hd
  by_cases hPre : IsPreRegular S
  · obtain ⟨k0, hk0⟩ := h3
    exact absurd hk0 (preRegular_not_inSED3 hcard hPre _ (hxS k0))
  rw [ite_eq_right_of_eq_false _ _ (eq_false hPre), ite_eq_right_of_eq_false _ _ (eq_false hC),
    ite_eq_left_of_eq_true _ _ (eq_true hH)] at hd
  unfold orStay at hd
  split_ifs at hd
  · obtain ⟨v, hv, hdv⟩ := hd
    by_cases hA : HalfCaseA S v
    · exact centralHalf_rays_fresh_caseA hn hS hH hC hR h3 havoid hmem hseg hD hab k hk hv hA hdv
    by_cases hB : HalfCaseB S v
    · exact centralHalf_rays_fresh_caseB hn hS hH hC hR h3 havoid hmem hseg hD hab k hk hv hA hB hdv
    · exact centralHalf_rays_fresh_caseC hn hS hH hC hR h3 havoid hmem hseg hD hab k hk hv hA hB hdv
  · have : d = x k := hd
    subst this
    exact htriv

/-- One Half-disk event keeps the ray clause of the invariant (for the same anchors). -/
theorem centralHalf_step_rays {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInvCore r path start s) (hhalf : IsHalfDisk (cfgAt r (s + 1)))
    (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    (hE : (∀ i j, i ≠ j → r.posAt (s + 1) i ≠ r.posAt s i → r.posAt (s + 1) j = r.posAt s j) ∧
      (∀ k i, r.ev s = .look k → r.posAt (s + 1) i = r.posAt s i) ∧
      (∀ i, r.posAt (s + 1) i ≠ r.posAt s i → ∃ y : P, (r.state s).phase i = .moving y ∧
        r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y))
    (hfr : let S := cfgAt r s; let S' := cfgAt r (s + 1); let x' := r.posAt (s + 1);
        center S' = center S ∧ radius S' = radius S ∧ x' a = r.posAt s a ∧ x' b = r.posAt s b ∧
        path (s + 1) a = {x' a} ∧ path (s + 1) b = {x' b} ∧ Antipodal S' (x' a) (x' b) ∧
        ¬ IsCentral S' ∧ 0 < radius S' ∧ ∃ k, InSED3 S' (x' k)) :
    let S := cfgAt r (s + 1); let x := r.posAt (s + 1); let o := center S;
      (∀ i j, i ≠ j → ∀ q ∈ path (s + 1) i, ∀ q' ∈ path (s + 1) j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path (s + 1)) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path (s + 1)) (x a - o) j e ∧ q' = antiFoot S e)) := by
  classical
  dsimp only at hab hfr ⊢
  have hinv' := hinv
  unfold CentralHalfInvCore at hinv'
  dsimp only at hinv'
  obtain ⟨-, hH, hC, hR, -, -, h3, havoid, -⟩ := hinv'
  obtain ⟨hc1, hr1, hxa1, hxb1, hpa1, hpb1, -, -, -, -⟩ := hfr
  have hab0 := hab
  obtain ⟨hanti, -, -, hray, -⟩ := hab0
  set S := cfgAt r s
  set S1 := cfgAt r (s + 1)
  set x := r.posAt s
  set x1 := r.posAt (s + 1)
  set o := center S
  have hseg : ∀ i, ∃ d, path s i = segment ℝ (x i) d := by
    intro i
    rcases hph : (r.state s).phase i with _ | ⟨a', cf⟩ | d
    · exact ⟨x i, by rw [laws.idle s i hph, segment_same]⟩
    · exact ⟨_, laws.looked s i a' cf hph⟩
    · exact ⟨d, laws.moving s i d hph⟩
  have hD0 : ∀ i j, i ≠ j → Disjoint (path s i) (path s j) := hD s le_rfl (Nat.le_succ s)
  have hv0 : x a - o ≠ 0 := fun h => by
    have hd : dist (x a) o = radius S := hanti.1
    rw [sub_eq_zero.1 h, dist_self] at hd
    linarith
  have hx1S : ∀ i, x1 i ∈ S1 := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have heS1 : ∀ e, OnSEC S e → cross (x a - o) (e - o) = 0 → e ∈ S1 := by
    intro e hon hce
    rcases chr_anchor_pt hR hanti hon hce with rfl | rfl
    · rw [← hxa1]
      exact hx1S a
    · rw [← hxb1]
      exact hx1S b
  have pair : ∀ m m', m ≠ m' → ∀ q ∈ path s m, ∀ q' ∈ path s m', SameRay ℝ (q - o) (q' - o) →
      SameRay ℝ (x m - o) (q - o) ∨
        ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) m e ∧ q = antiFoot S e :=
    fun m m' h q hq q' hq' hs => (hray m m' h q hq q' hq' hs).1
  have key : ∀ m m', m ≠ m' → ∀ q ∈ path (s + 1) m, ∀ q' ∈ path (s + 1) m',
      SameRay ℝ (q - o) (q' - o) →
      SameRay ℝ (x1 m - o) (q - o) ∨
        ∃ e, CentralHalfCaseBCore S1 x1 (path (s + 1)) (x a - o) m e ∧ q = antiFoot S e := by
    by_cases hfresh : ∃ k, r.ev s = .look k ∧ (r.state s).phase k = .idle
    · obtain ⟨k, hev, hidle⟩ := hfresh
      have hx1 : ∀ i, x1 i = x i := fun i => hE.2.1 k i hev
      have hinj : Function.Injective x := by
        intro i j hij
        by_contra hne
        have heq : x1 i = x1 j := by rw [hx1 i, hx1 j, hij]
        have hj : x1 i ∈ path (s + 1) j := by
          rw [heq]
          exact laws.pos_mem (s + 1) j
        exact Set.disjoint_left.1 (hD (s + 1) (Nat.le_succ s) le_rfl i j hne)
          (laws.pos_mem (s + 1) i) hj
      have hcard : 5 ≤ S.card := by
        change 5 ≤ (Finset.univ.image x).card
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact hn
      have hshr : ∀ j, j ≠ k → path (s + 1) j ⊆ path s j := by
        intro j hj
        refine laws.shrink s j (fun h => hj ?_)
        have h1 := h.1
        rw [hev] at h1
        injection h1 with h2
        exact h2.symm
      obtain ⟨-, d, hdg, hpk⟩ := laws.fresh s k hidle hev
      have hk : path s k = {x k} := laws.idle s k hidle
      have hF := chr_fresh (S := S) (x := x) (p := path s) hn rfl hH hC hR h3 hcard
        havoid (laws.pos_mem s) hseg hD0 hab k hk hdg
      have fromPair : ∀ m c, m ≠ c → m ≠ k → ∀ q ∈ path s m, ∀ z ∈ path s c,
          SameRay ℝ (q - o) (z - o) → SameRay ℝ (x1 m - o) (q - o) ∨
            ∃ e, CentralHalfCaseBCore S1 x1 (path (s + 1)) (x a - o) m e ∧ q = antiFoot S e := by
        intro m c hmc hmk q hq z hz hsr
        rcases pair m c hmc q hq z hz hsr with h | ⟨e, hB, hqe⟩
        · left
          rw [hx1]
          exact h
        · obtain ⟨-, hon, hce, hcx, hps, hmin⟩ := hB
          right
          refine ⟨e, chr_mk hc1 hr1 (heS1 e hon hce) hon hce (by rw [hx1]; exact hcx)
            (by rw [hx1]; exact (hshr m hmk).trans hps) ?_, hqe⟩
          intro j hj hje
          rw [hx1] at hje
          rw [hx1, hx1]
          exact hmin j hj hje
      intro m m' hmm' q hq q' hq' hsr
      by_cases hmk : m = k
      · subst hmk
        obtain ⟨-, hF1⟩ := hF q (hpk hq)
        rcases hF1 with h | ⟨hqd, e, -, hon, hce, hcx, hdA, hmin⟩ | h
        · left
          rw [hx1]
          exact h
        · right
          refine ⟨e, chr_mk hc1 hr1 (heS1 e hon hce) hon hce (by rw [hx1]; exact hcx)
            (by rw [hx1, ← hdA]; exact hpk) ?_, by rw [hqd, hdA]⟩
          intro j hj hje
          rw [hx1] at hje
          rw [hx1, hx1]
          exact hmin j hj hje
        · exact absurd hsr (h m' (Ne.symm hmm') q' (hshr m' (Ne.symm hmm') hq'))
      · have hqs : q ∈ path s m := hshr m hmk hq
        by_cases hm'k : m' = k
        · rw [hm'k] at hq'
          obtain ⟨hqo', hF1⟩ := hF q' (hpk hq')
          rcases hF1 with h | ⟨hqd, e, -, hon, hce, -, hdA, -⟩ | h
          · have h2 : SameRay ℝ (q - o) (x k - o) :=
              hsr.trans h.symm (fun h0 => absurd (sub_eq_zero.1 h0) hqo')
            exact fromPair m k hmk hmk q hqs (x k) (laws.pos_mem s k) h2
          · have hAe : SameRay ℝ (q' - o) (e - o) := by
              rw [hqd, hdA]
              unfold antiFoot
              rw [add_sub_cancel_left]
              exact (SameRay.refl (e - o)).nonneg_smul_left (by positivity)
            have h2 : SameRay ℝ (q - o) (e - o) :=
              hsr.trans hAe (fun h0 => absurd (sub_eq_zero.1 h0) hqo')
            rcases chr_anchor_pt hR hanti hon hce with rfl | rfl
            · by_cases hma : m = a
              · subst hma
                rw [hpa1, Set.mem_singleton_iff] at hq
                left
                rw [hq]
              · exact fromPair m a hma hmk q hqs (x a) (laws.pos_mem s a) h2
            · by_cases hmb : m = b
              · subst hmb
                rw [hpb1, Set.mem_singleton_iff] at hq
                left
                rw [hq]
              · exact fromPair m b hmb hmk q hqs (x b) (laws.pos_mem s b) h2
          · exact absurd hsr.symm (h m hmk q hqs)
        · exact fromPair m m' hmm' hmk q hqs q' (hshr m' hm'k hq') hsr
    · have hshr : ∀ j, path (s + 1) j ⊆ path s j := fun j => laws.shrink s j (fun h => hfresh ⟨j, h⟩)
      obtain ⟨w, hw0, hwS⟩ := hhalf
      have hH' : ∀ j, cross w (x1 j - o) ≤ 0 := fun j => by
        rw [← hc1]
        exact hwS _ (hx1S j)
      intro m m' hmm' q hq q' hq' hsr
      rcases pair m m' hmm' q (hshr m hq) q' (hshr m' hq') hsr with h | ⟨e, hB, hqe⟩
      · by_cases hmv : x1 m = x m
        · left
          rw [hmv]
          exact h
        · obtain ⟨y, hph, hseg1⟩ := hE.2.2 m hmv
          rcases chr_engine_mover r s m y hph with hph1 | hph1
          · rw [laws.moving (s + 1) m y hph1] at hq
            left
            exact chr_sameRay_seg h (chr_seg_order hseg1 hq)
          · rw [laws.idle (s + 1) m hph1, Set.mem_singleton_iff] at hq
            left
            rw [hq]
      · have hB0 := hB
        obtain ⟨-, hon, hce, hcx, hps, hmin⟩ := hB
        by_cases hmv : x1 m = x m
        · right
          refine ⟨e, chr_mk hc1 hr1 (heS1 e hon hce) hon hce (by rw [hmv]; exact hcx)
            (by rw [hmv]; exact (hshr m).trans hps) ?_, hqe⟩
          intro j hj hje
          rw [hmv]
          by_cases hjv : x1 j = x j
          · rw [hjv] at hje ⊢
            exact hmin j hj hje
          · obtain ⟨y, hph, hseg1⟩ := hE.2.2 j hjv
            exact centralHalf_rays_caseB_static (S := S) (x := x) (p := path s) hn rfl hH hC hR h3
              havoid (laws.pos_mem s) hseg hD0 hab (laws.moving s j y hph) hseg1
              (fun i hi => hE.1 j i (Ne.symm hi) hjv) hw0 hH' (Ne.symm hj) hB0 hje
        · obtain ⟨y, hph, hseg1⟩ := hE.2.2 m hmv
          rcases chr_engine_mover r s m y hph with hph1 | hph1
          · by_cases hqA : x1 m = antiFoot S e
            · left
              rw [hqe, ← hqA]
            · have hpm : path s m = segment ℝ (x m) y := laws.moving s m y hph
              have hyA : y ∈ segment ℝ (x m) (antiFoot S e) :=
                hps (by rw [hpm]; exact right_mem_segment ℝ _ _)
              have hx1A : x1 m ∈ segment ℝ (x m) (antiFoot S e) :=
                (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyA hseg1
              obtain ⟨hlt, hcx1⟩ := centralHalf_rays_caseB_mover hR hon hv0 hce hcx hx1A hmv hqA
              right
              refine ⟨e, chr_mk hc1 hr1 (heS1 e hon hce) hon hce hcx1 ?_ ?_, hqe⟩
              · rw [laws.moving (s + 1) m y hph1]
                exact chr_seg_sub hseg1 hyA
              · intro j hj hje
                have hjx : x1 j = x j := hE.1 m j (Ne.symm hj) hmv
                rw [hjx] at hje ⊢
                have hle := (hmin j hj hje).1
                exact ⟨(hlt.trans_le hle).le, fun heq => False.elim ((hlt.trans_le hle).ne heq.symm)⟩
          · rw [laws.idle (s + 1) m hph1, Set.mem_singleton_iff] at hq
            left
            rw [hq]
  have hAF : ∀ e, antiFoot S1 e = antiFoot S e := chr_af hc1 hr1
  rw [hc1, hxa1]
  simp only [hAF]
  intro i j hij q hq q' hq' hsr
  exact ⟨key i j hij q hq q' hq' hsr, key j i (Ne.symm hij) q' hq' q hq hsr.symm⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
