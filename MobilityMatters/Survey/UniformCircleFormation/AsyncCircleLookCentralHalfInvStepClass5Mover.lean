module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupC2sPhaseMoving

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 5, case Mover)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Case piece of task #2460 (`centralHalf_step_class5`), itself a piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class5_mover` | PROVED |
| (helper) a *Move* keeps its target | `c5m_phase_moving` | PROVED |
| (helper) the angle from `u` along `segment(u, v)` | `c5m_angle_le` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event keeps a moving robot moving towards the same target, or ends its *Move*
(`c2s_phase_moving`, `Shared/DupC2sPhaseMoving.lean`). -/
theorem c5m_phase_moving {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) (y : P)
    (h : (r.state w).phase i = .moving y) :
    (r.state (w + 1)).phase i = .idle ∨ (r.state (w + 1)).phase i = .moving y :=
  c2s_phase_moving r w i y h

/-- Linearity of the planar cross product in its second argument: `cross w (a • u + b • v) = a * cross w u + b * cross w v` for all `w u v : P` and reals `a b`. Used in `centralHalf_step_class5_mover` to expand `cross w (r.posAt (s + 1) i - o)` along the convex combination `(1 - t) • (x - o) + t • (y - o)`. -/
theorem c5m_cross_comb (w u v : P) (a b : ℝ) :
    cross w (a • u + b • v) = a * cross w u + b * cross w v := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The cross product is odd in its first argument: `cross (-v) p = - cross v p`. Used in `centralHalf_step_class5_mover` for the case `w = -(x a - o)`, to get `cross w (x i - o) = 0` from `cross (x a - o) (x i - o) = 0`. -/
theorem c5m_cross_neg_left (v p : P) : cross (-v) p = - cross v p := by
  simp only [cross, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- The angle seen from `u` does not grow along the segment from `u` to `v` (at `π / 3`). -/
theorem c5m_angle_le {u v z : P} {a : ℝ} (hu : u ≠ 0) (hz : z ≠ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hzv : z = (1 - a) • u + a • v) (hv : InnerProductGeometry.angle u v = Real.pi / 3) :
    InnerProductGeometry.angle u z ≤ Real.pi / 3 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [InnerProductGeometry.angle_zero_right] at hv
    linarith [Real.pi_pos]
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcos := InnerProductGeometry.cos_angle u v
  rw [hv, Real.cos_pi_div_three] at hcos
  have huv : inner ℝ u v = ‖u‖ * ‖v‖ / 2 := by
    field_simp at hcos ⊢
    linarith
  have huz : inner ℝ u z = (1 - a) * ‖u‖ ^ 2 + a * inner ℝ u v := by
    rw [hzv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hzn : ‖z‖ ≤ (1 - a) * ‖u‖ + a * ‖v‖ := by
    rw [hzv]
    calc ‖(1 - a) • u + a • v‖ ≤ ‖(1 - a) • u‖ + ‖a • v‖ := norm_add_le _ _
      _ = (1 - a) * ‖u‖ + a * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0]
  have hge : 1 / 2 ≤ inner ℝ u z / (‖u‖ * ‖z‖) := by
    rw [le_div_iff₀ (by positivity), huz, huv]
    nlinarith
  by_contra hlt
  replace hlt := not_le.1 hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (InnerProductGeometry.angle_le_pi u z) hlt
  rw [Real.cos_pi_div_three, InnerProductGeometry.cos_angle] at this
  linarith

/-- Case of `centralHalf_step_class5` where the event moves `i` itself. A robot of class 5 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class5_mover {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
    (hmv : r.posAt (s + 1) i ≠ r.posAt s i) :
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
  dsimp only at hab hfr hi ⊢
  obtain ⟨hc, hrad, -⟩ := hfr
  obtain ⟨-, -, -, hR, -, -, -, hno, -⟩ := hinv
  obtain ⟨hline, hsed3, -, -, y, hyS, hty, hpy, w, hw, hwy, -, -, hth⟩ := hi
  set o := center (cfgAt r s) with ho
  have hsub : path (s + 1) i ⊆ path s i := laws.shrink s i hnf
  have hmem : r.posAt (s + 1) i ∈ path (s + 1) i := laws.pos_mem (s + 1) i
  have hx'seg : r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y := hpy (hsub hmem)
  have hne : ∀ q ∈ path (s + 1) i, q ≠ center (cfgAt r (s + 1)) := by
    intro q hq
    rw [hc]
    exact hno i q (hsub hq)
  refine ⟨?_, hne⟩
  obtain ⟨y0, hy0, -⟩ := hE.2.2 i hmv
  rcases c5m_phase_moving r s i y0 hy0 with h1 | h1
  · exact Or.inl (laws.idle (s + 1) i h1)
  have hps : path s i = segment ℝ (r.posAt s i) y0 := laws.moving s i y0 hy0
  have hps' : path (s + 1) i = segment ℝ (r.posAt (s + 1) i) y0 := laws.moving (s + 1) i y0 h1
  by_cases hxy : r.posAt (s + 1) i = y
  · left
    have hy0seg : y0 ∈ segment ℝ (r.posAt s i) y :=
      hpy (by rw [hps]; exact right_mem_segment ℝ _ _)
    have hyseg : y ∈ segment ℝ (r.posAt s i) y0 := by
      rw [← hps, ← hxy]
      exact hsub hmem
    have hyy : y = y0 := (wbtw_swap_right_iff ℝ (r.posAt s i)).1
      ⟨mem_segment_iff_wbtw.1 hyseg, mem_segment_iff_wbtw.1 hy0seg⟩
    rw [hps', hxy, ← hyy, segment_same]
  right
  left
  have hxi0 : r.posAt s i ≠ o := hno i _ (laws.pos_mem s i)
  have hx'0 : r.posAt (s + 1) i ≠ o := hno i _ (hsub hmem)
  have hR3 : 0 < radius (cfgAt r s) / 3 := by positivity
  have hyd : dist y o = radius (cfgAt r s) / 3 := hyS
  have hxd : dist (r.posAt s i) o ≤ radius (cfgAt r s) / 3 := hsed3
  have hxyne : r.posAt s i ≠ y := by
    intro h
    rw [h] at hty hxi0
    unfold theta at hty
    rw [EuclideanGeometry.angle_self_of_ne hxi0] at hty
    linarith [Real.pi_pos]
  have hint : dist (r.posAt (s + 1) i) o < radius (cfgAt r s) / 3 := by
    have hop : r.posAt (s + 1) i ∈ openSegment ℝ (r.posAt s i) y :=
      mem_openSegment_of_ne_left_right (Ne.symm hmv) (Ne.symm hxy) hx'seg
    have hsc := (strictConvex_closedBall ℝ o (radius (cfgAt r s) / 3)).openSegment_subset
      (Metric.mem_closedBall.2 hxd) (Metric.mem_closedBall.2 hyd.le) hxyne hop
    rw [interior_closedBall o hR3.ne'] at hsc
    exact Metric.mem_ball.1 hsc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, hz, hzne, hzray⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hc] at hzray
    have hik : i ≠ k := by
      rintro rfl
      exact hzne rfl
    have hxk : r.posAt (s + 1) k = r.posAt s k := hE.1 i k hik hmv
    rw [hxk] at hzray
    have hxk0 : r.posAt s k ≠ o := hno k _ (laws.pos_mem s k)
    obtain ⟨t, ht0, ht1, hta⟩ := chg_seg_param hx'seg
    have hzv : r.posAt (s + 1) i - o =
        (1 - t) • (r.posAt s i - o) + t • (y - o) := by
      have : r.posAt (s + 1) i - o = (r.posAt (s + 1) i - r.posAt s i) + (r.posAt s i - o) := by
        abel
      rw [this, hta]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have ht : 0 < t := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact h
      · subst h
        exact absurd (sub_eq_zero.1 (by simpa using hta)) hmv
    have hwu : cross w (r.posAt s i - o) = 0 := by
      rcases hw with rfl | rfl
      · exact hline
      · rw [c5m_cross_neg_left, hline, neg_zero]
    have hwz : 0 < cross w (r.posAt (s + 1) i - o) := by
      rw [hzv, c5m_cross_comb, hwu]
      nlinarith
    obtain ⟨c, hc0, hck⟩ := hzray.exists_nonneg_left (sub_ne_zero.2 hx'0)
    have hcpos : 0 < c := by
      rcases lt_or_eq_of_le hc0 with h | h
      · exact h
      · subst h
        rw [zero_smul] at hck
        exact absurd (sub_eq_zero.1 hck.symm) hxk0
    have hwk : 0 < cross w (r.posAt s k - o) := by
      rw [← hck, ch4_cross_smul_right]
      positivity
    have h1 := hth k hwk (r.posAt s k) (laws.pos_mem s k)
    have hang : InnerProductGeometry.angle (r.posAt s i - o) (r.posAt (s + 1) i - o) ≤
        Real.pi / 3 := by
      refine c5m_angle_le (sub_ne_zero.2 hxi0) (sub_ne_zero.2 hx'0) ht0 ht1 hzv ?_
      unfold theta EuclideanGeometry.angle at hty
      simpa only [vsub_eq_sub] using hty
    unfold theta EuclideanGeometry.angle at h1
    simp only [vsub_eq_sub] at h1
    rw [antipode, ← ho, sub_sub_cancel_left, ← hck, InnerProductGeometry.angle_smul_right_of_pos _ _ hcpos,
      InnerProductGeometry.angle_neg_left] at h1
    linarith [Real.pi_pos]
  · show dist _ _ < _
    rw [hc, hrad]
    exact hint
  · intro q hq
    show dist _ _ ≤ _
    rw [hc, hrad]
    exact (convex_closedBall o (radius (cfgAt r s) / 3)).segment_subset
      (Metric.mem_closedBall.2 hxd) (Metric.mem_closedBall.2 hyd.le) (hpy (hsub hq))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
