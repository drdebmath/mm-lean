module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass1

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 5, case Fresh)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Case piece of task #2460 (`centralHalf_step_class5`), itself a piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class5_fresh` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Run-free helpers -/

/-- A point of `SEC` on the anchor line is one of the two anchors. -/
theorem c5f_onSEC_line {S : Finset P} {xa xb z : P} (hR : 0 < radius S) (hab : Antipodal S xa xb)
    (hz : cross (xa - center S) (z - center S) = 0) (hzs : OnSEC S z) : z = xa ∨ z = xb := by
  obtain ⟨hae, -, hneg⟩ := hab
  have hxa0 : xa - center S ≠ 0 := by
    intro h; rw [OnSEC, dist_eq_norm, h, norm_zero] at hae; linarith
  have h1 := cs1_line hxa0 hz
  generalize dot (xa - center S) (z - center S) / dot (xa - center S) (xa - center S) = c at h1
  rw [OnSEC, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs] at hzs
  rw [OnSEC, dist_eq_norm] at hae
  rw [hae] at hzs
  have hc : |c| = 1 := by
    have h2 : (|c| - 1) * radius S = 0 := by rw [sub_mul, one_mul]; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  rcases (abs_eq zero_le_one).1 hc with h | h
  · left; rw [h, one_smul] at h1; exact sub_left_injective h1
  · right; rw [h, neg_one_smul, hneg, neg_neg] at h1; exact sub_left_injective h1

/-- Points of one ray from the centre have the same angle to any point. -/
theorem c5f_theta_sr {S : Finset P} {e p q : P} (h : SameRay ℝ (p - center S) (q - center S))
    (hp : p ≠ center S) (hq : q ≠ center S) : theta S e q = theta S e p := by
  obtain ⟨c, hc, hce⟩ := h.exists_pos_left (sub_ne_zero.2 hp) (sub_ne_zero.2 hq)
  unfold theta EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [← hce, InnerProductGeometry.angle_smul_right_of_pos _ _ hc]

/-- A point at angle `0` from a point of the line `v` is on the line `v`. -/
theorem c5f_theta0_cross {S : Finset P} {v e z : P} (he : cross v (e - center S) = 0)
    (h : theta S e z = 0) : cross v (z - center S) = 0 := by
  unfold theta EuclideanGeometry.angle at h
  obtain ⟨-, c, -, hce⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
  simp only [vsub_eq_sub] at hce
  rw [hce, ch4_cross_smul_right, he, mul_zero]

/-- (F1) Of two points on opposite rays of the line `v`, one has angle `0` to a point `e ≠ o`
of that line. -/
theorem c5f_theta_wit {S : Finset P} {v e xi xk : P} (hv : v ≠ 0) (he : e ≠ center S)
    (hi : xi ≠ center S) (hk : xk ≠ center S) (hel : cross v (e - center S) = 0)
    (hil : cross v (xi - center S) = 0) (hkl : cross v (xk - center S) = 0)
    (hik : ¬ SameRay ℝ (xk - center S) (xi - center S)) :
    theta S e xi = 0 ∨ theta S e xk = 0 := by
  rcases cs1_theta_line hv he hi hel hil with ⟨-, h⟩ | ⟨h1, -⟩
  · exact Or.inl h
  rcases cs1_theta_line hv he hk hel hkl with ⟨-, h⟩ | ⟨h2, -⟩
  · exact Or.inr h
  exfalso
  apply hik
  apply cs1_sr hv hkl hil
  exact cs1_same_sign' (σ := -dot v (e - center S)) (by linarith) (by linarith)

/-- Case of `centralHalf_step_class5` where the event is a fresh Look of another robot `j`. A robot of class 5 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class5_fresh {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
        ¬ IsCentral S' ∧ 0 < radius S' ∧ ∃ k, InSED3 S' (x' k))
    (i : Fin n)
    (hnf : ¬ (r.ev s = .look i ∧ (r.state s).phase i = .idle))
    (hi : let S := cfgAt r s; let x := r.posAt s; let o := center S;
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
    (hfj : ∃ j, j ≠ i ∧ r.ev s = .look j ∧ (r.state s).phase j = .idle) :
    let S := cfgAt r (s + 1); let x := r.posAt (s + 1); let o := center S;
      (path (s + 1) i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path (s + 1) i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path (s + 1) i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path (s + 1)) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path (s + 1) k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path (s + 1) i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path (s + 1) j, theta S (antipode S (x i)) q ≤ Real.pi / 3)) ∧
      ∀ q ∈ path (s + 1) i, q ≠ o := by
  intro S0 x0 o0
  clear hhalf hnf
  obtain ⟨j, hji, hlook, hidle⟩ := hfj
  obtain ⟨-, hH, hnc, hR, -, -, ⟨k0, hk0⟩, hno0, -⟩ := id hinv
  dsimp only at hab hi hfr
  obtain ⟨hab1, -⟩ := hab
  obtain ⟨-, -, -, -, hpa1, hpb1, -⟩ := hfr
  obtain ⟨hl, hin, hcl, hK1, y, hy, hθ, hpi, w, hw, hwy, hK2, huniq, hbd⟩ := hi
  have hDs : ∀ i j, i ≠ j → Disjoint (path s i) (path s j) := hD s le_rfl (by omega)
  have hmem : ∀ k, r.posAt s k ∈ path s k := laws.pos_mem s
  have hx : r.posAt (s + 1) = r.posAt s := funext fun k => hE.2.1 j k hlook
  have hS : cfgAt r (s + 1) = cfgAt r s := by unfold cfgAt; rw [hx]
  have hsh : ∀ k, k ≠ j → path (s + 1) k ⊆ path s k := by
    intro k hk
    refine laws.shrink s k ?_
    rintro ⟨h1, -⟩
    rw [hlook] at h1
    injection h1 with h2
    exact hk h2.symm
  have hinj : Function.Injective (r.posAt s) := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hDs p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hS5 : 5 ≤ (cfgAt r s).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hn
  have hmemS : ∀ k, r.posAt s k ∈ cfgAt r s :=
    fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hxoi : r.posAt s i ≠ center (cfgAt r s) := hno0 i _ (hmem i)
  have hxoj : r.posAt s j ≠ center (cfgAt r s) := hno0 j _ (hmem j)
  have hsedsec : ∀ z, InSED3 (cfgAt r s) z → ¬ OnSEC (cfgAt r s) z := by
    intro z h1 h2
    unfold InSED3 at h1
    unfold OnSEC at h2
    linarith
  obtain ⟨-, d, hd, hpsub⟩ := laws.fresh s j hidle hlook
  -- the fresh robot `j` stays put, or is a new witness of the first disjunct of K1
  have key : path (s + 1) j ⊆ path s j ∨
      (cross (r.posAt s a - center (cfgAt r s)) (r.posAt s j - center (cfgAt r s)) = 0 ∧
        ¬ OnSEC (cfgAt r s) (r.posAt s j) ∧
        ¬ SameRay ℝ (r.posAt s j - center (cfgAt r s)) (r.posAt s i - center (cfgAt r s))) := by
    by_cases hja : j = a
    · left; rw [hja, hpa1, hx]; exact Set.singleton_subset_iff.2 (hmem a)
    by_cases hjb : j = b
    · left; rw [hjb, hpb1, hx]; exact Set.singleton_subset_iff.2 (hmem b)
    by_cases hQ : cross (r.posAt s a - center (cfgAt r s)) (r.posAt s j - center (cfgAt r s)) = 0 ∧
        ¬ OnSEC (cfgAt r s) (r.posAt s j) ∧
        ¬ SameRay ℝ (r.posAt s j - center (cfgAt r s)) (r.posAt s i - center (cfgAt r s))
    · exact Or.inr hQ
    left
    suffices hdj : d = r.posAt s j by
      rw [hdj, segment_same] at hpsub
      exact hpsub.trans (Set.singleton_subset_iff.2 (hmem j))
    unfold genDest orStay at hd
    split_ifs at hd with hne
    swap
    · exact Set.mem_singleton_iff.1 hd
    unfold genStep at hd
    by_cases hReg : IsRegular (cfgAt r s)
    · rw [ite_eq_left hReg, Set.mem_singleton_iff] at hd; exact hd
    have hpre : ¬ IsPreRegular (cfgAt r s) := fun hP =>
      preRegular_not_inSED3 hS5 hP _ (hmemS k0) hk0
    rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_left hH] at hd
    obtain ⟨v, hv, hdv⟩ := hd
    exfalso
    obtain ⟨l, hl0, hlv⟩ := cs1_par hv (hmemS a) (hmemS b) hab1 hR
    have hline : ∀ p, cross (r.posAt s a - center (cfgAt r s)) p = 0 → cross v p = 0 := by
      intro p hp
      rw [hlv] at hp
      exact (mul_eq_zero.1 hp).resolve_left hl0
    have hline' : ∀ p, cross v p = 0 → cross (r.posAt s a - center (cfgAt r s)) p = 0 := by
      intro p hp
      rw [hlv, hp, mul_zero]
    have hvi := hline _ hl
    by_cases hjl : cross (r.posAt s a - center (cfgAt r s)) (r.posAt s j - center (cfgAt r s)) = 0
    · -- `j` on the line, behind `i` on its ray: it is never the mover
      have hjsec : ¬ OnSEC (cfgAt r s) (r.posAt s j) := fun h =>
        (c5f_onSEC_line hR hab1 hjl h).elim (fun e => hja (hinj e)) (fun e => hjb (hinj e))
      have hsr : SameRay ℝ (r.posAt s j - center (cfgAt r s)) (r.posAt s i - center (cfgAt r s)) := by
        by_contra h
        exact hQ ⟨hjl, hjsec, h⟩
      have hlt := hcl j hji hsr
      have hray : ∀ σ, r.posAt s j ∈ rayPts (cfgAt r s) v σ →
          r.posAt s i ∈ rayPts (cfgAt r s) v σ := by
        intro σ h
        rw [rayPts, Finset.mem_filter] at h ⊢
        exact ⟨hmemS i, hvi, cs1_sr_dot hsr (sub_ne_zero.2 hxoj) (sub_ne_zero.2 hxoi) h.2.2⟩
      unfold halfDiskMoves at hdv
      by_cases hA : HalfCaseA (cfgAt r s) v
      · rw [ite_eq_left hA] at hdv
        obtain ⟨σ, -, -, hclA, -⟩ := hdv
        have := hclA.2 _ (hray _ hclA.1)
        linarith
      rw [ite_eq_right hA] at hdv
      by_cases hB : HalfCaseB (cfgAt r s) v
      · rw [ite_eq_left hB] at hdv
        obtain ⟨σ, -, -, e, -, hesec, -, -, htie, -⟩ := hdv
        have hie : r.posAt s i ≠ e := fun h => hsedsec _ hin (by rw [h]; exact hesec)
        have := htie _ (hmemS i) hie (c5f_theta_sr hsr hxoj hxoi)
        linarith
      rw [ite_eq_right hB] at hdv
      obtain ⟨σ, -, hclC, -⟩ := hdv
      have := hclC.2 _ (hray _ hclC.1)
      linarith
    · -- `j` off the line: no case of Half-disk moves it
      unfold halfDiskMoves at hdv
      by_cases hA : HalfCaseA (cfgAt r s) v
      · exact hjl (hline' _ (hA.1 _ (hmemS j)))
      rw [ite_eq_right hA] at hdv
      by_cases hB : HalfCaseB (cfgAt r s) v
      · rw [ite_eq_left hB] at hdv
        obtain ⟨σ, -, -, e, he, hesec, -, hmin, -, -⟩ := hdv
        rw [rayPts, Finset.mem_filter] at he
        obtain ⟨-, hel, -⟩ := he
        have heo : e ≠ center (cfgAt r s) := fun h => by
          rw [OnSEC, h, dist_self] at hesec; linarith
        have hz : ∃ z ∈ cfgAt r s, z ≠ e ∧ theta (cfgAt r s) e z = 0 := by
          rcases hK1 with ⟨k, hkl, hks, hkr⟩ | hall
          · rcases c5f_theta_wit hv.1 heo hxoi (hno0 k _ (hmem k)) hel hvi (hline _ hkl) hkr
              with h | h
            · exact ⟨_, hmemS i, fun h' => hsedsec _ hin (by rw [h']; exact hesec), h⟩
            · exact ⟨_, hmemS k, fun h' => hks (by rw [h']; exact hesec), h⟩
          · exact absurd (hall j hji).1 hjl
        obtain ⟨z, hzS, hze, hz0⟩ := hz
        have h1 := hmin z hzS hze
        have h0 : theta (cfgAt r s) e (r.posAt s j) = 0 :=
          le_antisymm (by linarith) (by unfold theta; exact EuclideanGeometry.angle_nonneg _ _ _)
        exact hjl (hline' _ (c5f_theta0_cross hel h0))
      rw [ite_eq_right hB] at hdv
      obtain ⟨σ, -, hclC, -⟩ := hdv
      have hjm := hclC.1
      rw [rayPts, Finset.mem_filter] at hjm
      exact hjl (hline' _ hjm.2.1)
  show (path (s + 1) i = {r.posAt (s + 1) i} ∨ _) ∧ _
  simp only [S0, x0, o0, hS, hx]
  have hpi1 : path (s + 1) i ⊆ path s i := hsh i (Ne.symm hji)
  have hsubw : ∀ k, 0 < cross w (r.posAt s k - center (cfgAt r s)) →
      path (s + 1) k ⊆ path s k := by
    intro k hk
    by_cases hkj : k = j
    · rw [hkj] at hk ⊢
      rcases key with h | ⟨hjl, -, -⟩
      · exact h
      · exfalso
        rcases hw with hw' | hw' <;> rw [hw'] at hk
        · rw [hjl] at hk; exact lt_irrefl _ hk
        · rw [cs1_cross_neg, hjl] at hk; linarith
    · exact hsh k hkj
  have hK1' : (∃ k, cross (r.posAt s a - center (cfgAt r s)) (r.posAt s k - center (cfgAt r s)) = 0 ∧
        ¬ OnSEC (cfgAt r s) (r.posAt s k) ∧
        ¬ SameRay ℝ (r.posAt s k - center (cfgAt r s)) (r.posAt s i - center (cfgAt r s))) ∨
      ∀ k, k ≠ i → cross (r.posAt s a - center (cfgAt r s)) (r.posAt s k - center (cfgAt r s)) = 0 ∧
        ∀ q ∈ path (s + 1) k, cross (r.posAt s a - center (cfgAt r s)) (q - center (cfgAt r s)) = 0 := by
    rcases key with hP | hQ
    · rcases hK1 with h | h
      · exact Or.inl h
      · right
        intro k hk
        refine ⟨(h k hk).1, fun q hq => (h k hk).2 q ?_⟩
        by_cases hkj : k = j
        · rw [hkj] at hq ⊢; exact hP hq
        · exact hsh k hkj hq
    · exact Or.inl ⟨j, hQ⟩
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, hin, hcl, hK1', y, hy, hθ, hpi1.trans hpi, w, hw, hwy,
    hK2, huniq, fun k hk q hq => hbd k hk q (hsubw k hk hq)⟩))), fun q hq => hno0 i q (hpi1 hq)⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
