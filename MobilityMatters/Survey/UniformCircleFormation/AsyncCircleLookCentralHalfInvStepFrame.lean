module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (frame: centre, radius, anchors)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the
Half-disk prefix invariant `CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

Every robot ends the event on its old path, and every path lies in the closed `SED` (classes 1–5
of the invariant), so the antipodal anchors keep the smallest enclosing disk. The anchors never
move: a fresh Look by an anchor finds procedure Half-disk with no move for it (case A would need
fewer than five robots, case B's mover is angularly closest to the opposite anchor while a robot
of `SED/3` is closer, case C's mover is closest on a ray holding a robot of `SED/3`), and the set
is neither Central nor Pre-regular (`preRegular_not_inSED3`). A robot of `SED/3` stays in the
convex closed `SED/3`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk anchors | `chsf_anchor_stay` | PROVED |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A segment between two points of a closed ball lies in it. -/
theorem chsf_seg_sub {c p q : P} {ρ : ℝ} (hp : dist p c ≤ ρ) (hq : dist q c ≤ ρ) :
    segment ℝ p q ⊆ Metric.closedBall c ρ :=
  (convex_closedBall c ρ).segment_subset (Metric.mem_closedBall.2 hp) (Metric.mem_closedBall.2 hq)

/-- The anti-footprint of a point other than the centre lies on `SEC/3`. -/
theorem chsf_antiFoot_dist {S : Finset P} {z : P} (hR : 0 ≤ radius S) (hz : z ≠ center S) :
    dist (antiFoot S z) (center S) = radius S / 3 := by
  have hd : 0 < dist z (center S) := dist_pos.2 hz
  rw [antiFoot, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

/-- The dot product `dot v` is odd: `dot v (-p) = -dot v p`. Used in `chsf_anchor_stay` and in
`AsyncCircleLookCentralHalfInvStepRays.lean` to show the antipode of an anchor lies on the opposite
side of the line `v`. -/
theorem chsf_dot_neg (v p : P) : dot v (-p) = - dot v p := by
  simp only [dot, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- The cross product `cross v` is additive over differences:
`cross v (p - q) = cross v p - cross v q`. Used in `chsf_eq_of_ray`. -/
theorem chsf_cross_sub (v p q : P) : cross v (p - q) = cross v p - cross v q := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The dot product `dot v` is additive over differences: `dot v (p - q) = dot v p - dot v q`.
Used in `chsf_eq_of_ray`. -/
theorem chsf_dot_sub (v p q : P) : dot v (p - q) = dot v p - dot v q := by
  simp only [dot, PiLp.sub_apply]; ring

/-- Two vectors on one ray of the line `v`, of the same length, are equal. -/
theorem chsf_eq_of_ray {v p q : P} (hv : v ≠ 0) (hp : cross v p = 0) (hq : cross v q = 0)
    (hs : 0 < dot v p * dot v q) (hl : dot p p = dot q q) : p = q := by
  have hip : dot v v * dot p p = cross v p ^ 2 + dot v p ^ 2 := by simp only [dot, cross]; ring
  have hiq : dot v v * dot q q = cross v q ^ 2 + dot v q ^ 2 := by simp only [dot, cross]; ring
  rw [hp] at hip; rw [hq] at hiq
  have hsq : dot v p ^ 2 = dot v q ^ 2 := by rw [hl] at hip; linarith
  have heq : dot v p = dot v q := by
    have h0 : (dot v p - dot v q) * (dot v p + dot v q) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exfalso; nlinarith
  have h0 : p - q = 0 := chg_zero_of (p := p - q) hv
    (by rw [chsf_cross_sub, hp, hq, sub_self]) (by rw [chsf_dot_sub, heq, sub_self])
  exact sub_eq_zero.1 h0

/-- A Half-disk anchor (one of two antipodal points on `SEC`) gets no destination other than
its own position: procedure Half-disk never moves it (cases A, B, C), and the set is neither
Central nor Pre-regular. -/
theorem chsf_anchor_stay {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P}
    (hn : 5 ≤ S.card) (hR : 0 < radius S) (hC : ¬ IsCentral S) (hH : IsHalfDisk S)
    {k : P} (hkS : k ∈ S) (hk : InSED3 S k) {xa xb : P} (ha : xa ∈ S) (hb : xb ∈ S)
    (hab : Antipodal S xa xb) : genDest W Fs Cr S xa ⊆ {xa} := by
  classical
  have hSne : S.Nonempty := ⟨xa, ha⟩
  have hSED := isSED_center hSne
  set o := center S with ho
  set R := radius S with hRdef
  have hdA : dist xa o = R := hab.1
  have hdB : dist xb o = R := hab.2.1
  have hBA : xb - o = -(xa - o) := by rw [hab.2.2, neg_neg]
  have hxao : xa ≠ o := fun h => by rw [h, dist_self] at hdA; linarith
  have hxbo : xb ≠ o := fun h => by rw [h, dist_self] at hdB; linarith
  have hkd : dist k o ≤ R / 3 := hk
  unfold genDest genStep
  by_cases hReg : IsRegular S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hReg)]; simp [orStay]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hReg)]
  by_cases hPre : IsPreRegular S
  · exact absurd hk (preRegular_not_inSED3 hn hPre k hkS)
  rw [ite_eq_right_of_eq_false _ _ (eq_false hPre), ite_eq_right_of_eq_false _ _ (eq_false hC), ite_eq_left_of_eq_true _ _ (eq_true hH)]
  have hempty : ¬ (halfDiskDest S xa).Nonempty := by
    rintro ⟨y, v, hv, hy⟩
    have hv0 : v ≠ 0 := hv.1
    have hca : cross v (xa - o) = 0 := by
      have h1 := hv.2 xa ha
      have h2 := hv.2 xb hb
      rw [hBA, ch4_cross_neg_right] at h2
      linarith
    have hda : dot v (xa - o) ≠ 0 := fun h0 => hxao (sub_eq_zero.1 (chg_zero_of hv0 hca h0))
    -- a point of `S` on the ray of `q ∈ {xa, xb}` at distance `R` is `q`
    have huniq : ∀ q z : P, dist q o = R → cross v (q - o) = 0 → z ∈ S →
        cross v (z - o) = 0 → 0 < dot v (z - o) * dot v (q - o) → R ≤ dist z o → z = q := by
      intro q z hq hcq hz hcz hs hRz
      have hzR : dist z o ≤ R := hSED.1 z hz
      have hzq : dist z o = dist q o := by rw [hq]; linarith
      have := chsf_eq_of_ray hv0 hcz hcq hs (by rw [← chg_dist_sq_dot, ← chg_dist_sq_dot, hzq])
      exact sub_left_injective this
    have hcb : cross v (xb - o) = 0 := by rw [hBA, ch4_cross_neg_right, hca, neg_zero]
    unfold halfDiskMoves at hy
    by_cases hA : HalfCaseA S v
    · -- case A: the ray of `xa` holds only `xa`, the other fewer than three robots
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA)] at hy
      obtain ⟨s, hs, hcard, hcl, -⟩ := hy
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsub : rayPts S v (-s) ⊆ {xa} := by
        intro z hz
        obtain ⟨hzS, hcz, hpz⟩ := Finset.mem_filter.1 hz
        obtain ⟨hxm, hmin⟩ := hcl
        obtain ⟨-, -, hpa⟩ := Finset.mem_filter.1 hxm
        have hpos : 0 < dot v (z - o) * dot v (xa - o) := by
          have := mul_pos hpz hpa
          calc 0 < (-s * dot v (z - o)) * (-s * dot v (xa - o)) := this
            _ = (s * s) * (dot v (z - o) * dot v (xa - o)) := by ring
            _ = _ := by rw [hss, one_mul]
        exact Finset.mem_singleton.2
          (huniq xa z hdA hca hzS hcz hpos (by rw [← hdA]; exact hmin z hz))
      have hcover : S ⊆ rayPts S v s ∪ rayPts S v (-s) := by
        intro z hz
        have hcz : cross v (z - o) = 0 := hA.1 z hz
        have hzo : z ≠ o := fun h => hC (by show o ∈ S; rw [← h]; exact hz)
        have hdz : dot v (z - o) ≠ 0 := fun h0 => hzo (sub_eq_zero.1 (chg_zero_of hv0 hcz h0))
        have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
        rcases lt_or_gt_of_ne (mul_ne_zero hs0 hdz) with h | h
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hz, hcz, by linarith⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hcz, h⟩)
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (rayPts S v s) (rayPts S v (-s))
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h3
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hA)] at hy
    by_cases hB : HalfCaseB S v
    · -- case B: the anchor `e` is `xb`, and the robot in `SED/3` is angularly no farther
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB)] at hy
      obtain ⟨s, _hs, _hray, e, he, heS, hne, hmin, htie, _hy⟩ := hy
      obtain ⟨heS', hce, hpe⟩ := Finset.mem_filter.1 he
      have heR : dist e o = R := heS
      have heo : e ≠ o := fun h => by rw [h, dist_self] at heR; linarith
      have hde : dot v (e - o) ≠ 0 := fun h0 => heo (sub_eq_zero.1 (chg_zero_of hv0 hce h0))
      have heb : e = xb := by
        rcases lt_or_gt_of_ne (mul_ne_zero hde hda) with h | h
        · refine huniq xb e hdB hcb heS' hce ?_ heR.ge
          rw [hBA, chsf_dot_neg]; linarith
        · exact absurd (huniq xa e hdA hca heS' hce h heR.ge).symm hne
      subst heb
      have hpi : theta S e xa = Real.pi := by
        show EuclideanGeometry.angle _ _ _ = _
        rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_pi_iff, vsub_eq_sub,
          vsub_eq_sub]
        exact ⟨sub_ne_zero.2 hxbo, -1, by norm_num, by rw [hab.2.2, neg_one_smul]⟩
      have hke : k ≠ e := fun h => by rw [h] at hkd; linarith
      have hk1 := hmin k hkS hke
      have hk2 : theta S e k ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
      have := htie k hkS hke (by linarith)
      linarith
    · -- case C: the ray of `xa` holds a robot of `SED/3`, closer than `xa`
      rw [ite_eq_right_of_eq_false _ _ (eq_false hB)] at hy
      obtain ⟨s, hs, hcl, -⟩ := hy
      obtain ⟨z, hz, hz3⟩ : ∃ z ∈ rayPts S v s, InSED3 S z := by
        by_contra h
        push Not at h
        exact hB ⟨s, hs, h⟩
      have := hcl.2 z hz
      have hz3' : dist z o ≤ R / 3 := hz3
      linarith
  unfold orStay
  rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)]

/-- Frame part of the step of the Half-disk prefix invariant `CentralHalfInvCore` for `n ≥ 5` robots
(Flocchini2017Uniform, Lemmas 5.3.4–5.3.6). Given one event from `s` to `s + 1` in which every robot
ends on its old path, and assuming (hypothesis `hhalf`) that the next configuration is Half-disk:
the centre and radius of the smallest enclosing disk are unchanged, the antipodal anchors `a`, `b`
do not move and keep singleton paths, they stay antipodal in the new configuration, which is not
Central, has positive radius and still has some robot in `SED/3`. Uses `chsf_anchor_stay`.
Used by `centralHalf_inv_step_core` in `AsyncCircleLookCentralHalfInvStep.lean`. -/
theorem centralHalf_step_frame {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
        r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y)) :
    let S := cfgAt r s; let S' := cfgAt r (s + 1); let x' := r.posAt (s + 1);
      center S' = center S ∧ radius S' = radius S ∧ x' a = r.posAt s a ∧ x' b = r.posAt s b ∧
      path (s + 1) a = {x' a} ∧ path (s + 1) b = {x' b} ∧ Antipodal S' (x' a) (x' b) ∧
      ¬ IsCentral S' ∧ 0 < radius S' ∧ ∃ k, InSED3 S' (x' k) := by
  classical
  dsimp only at hab ⊢
  unfold CentralHalfInvCore at hinv
  dsimp only at hinv
  obtain ⟨-, hH, hC, hR, -, -, ⟨k, hk⟩, hno, -⟩ := hinv
  obtain ⟨hanti, hpa, hpb, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set S' := cfgAt r (s + 1) with hS'def
  set x := r.posAt s with hxdef
  set x' := r.posAt (s + 1) with hx'def
  set o := center S with ho
  set R := radius S with hRdef
  have hmem : ∀ i, x i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmem' : ∀ i, x' i ∈ S' := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hSne : S.Nonempty := ⟨x a, hmem a⟩
  have hS'ne : S'.Nonempty := ⟨x' a, hmem' a⟩
  have hSED := isSED_center hSne
  have hxR : ∀ i, dist (x i) o ≤ R := fun i => hSED.1 _ (hmem i)
  have hxo : ∀ i, x i ≠ o := fun i h => hC (by show o ∈ S; rw [← h]; exact hmem i)
  -- the configuration has `n` distinct points
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hD s le_rfl (Nat.le_succ s) i j hne) (laws.pos_mem s i)
      (by rw [show r.posAt s i = r.posAt s j from hij]; exact laws.pos_mem s j)
  have hcard : 5 ≤ S.card := by
    rw [hSdef, cfgAt, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hn
  -- every new position lies on the old path
  have hx' : ∀ i, x' i ∈ path s i := by
    intro i
    by_cases hf : r.ev s = .look i ∧ (r.state s).phase i = .idle
    · rw [hx'def, (laws.fresh s i hf.2 hf.1).1]; exact laws.pos_mem s i
    · exact laws.shrink s i hf (laws.pos_mem (s + 1) i)
  -- the anchors stay
  have hanc : ∀ c, path s c = {x c} → genDest W Fs Cr S (x c) ⊆ {x c} →
      x' c = x c ∧ path (s + 1) c = {x' c} := by
    intro c hp hg
    by_cases hf : r.ev s = .look c ∧ (r.state s).phase c = .idle
    · obtain ⟨hpos, d, hd, hsub⟩ := laws.fresh s c hf.2 hf.1
      have hdx : d = x c := hg hd
      rw [hdx, segment_same] at hsub
      refine ⟨hpos, ?_⟩
      rw [← hpos] at hsub
      exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (laws.pos_mem (s + 1) c))
    · have hsub := laws.shrink s c hf
      rw [hp] at hsub
      have hm : x' c = x c := hsub (laws.pos_mem (s + 1) c)
      refine ⟨hm, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (laws.pos_mem _ _))⟩
      rw [hm]; exact hsub
  have hab' : Antipodal S (x b) (x a) := ⟨hanti.2.1, hanti.1, by rw [hanti.2.2, neg_neg]⟩
  obtain ⟨hxa', hpa'⟩ := hanc a hpa
    (chsf_anchor_stay hcard hR hC hH (hmem k) hk (hmem a) (hmem b) hanti)
  obtain ⟨hxb', hpb'⟩ := hanc b hpb
    (chsf_anchor_stay hcard hR hC hH (hmem k) hk (hmem b) (hmem a) hab')
  -- every path lies in the closed disk
  have hball : ∀ i, path s i ⊆ Metric.closedBall o R := by
    intro i
    rcases hcls i with h | ⟨-, -, hsub⟩ | ⟨-, -, hsub, -⟩ | ⟨e, he⟩ | ⟨-, -, -, -, y, hy, -, hsub, -⟩
    · rw [h, Set.singleton_subset_iff]; exact Metric.mem_closedBall.2 (hxR i)
    · intro q hq
      have : dist q o ≤ R / 3 := hsub hq
      exact Metric.mem_closedBall.2 (by linarith)
    · exact hsub.trans (chsf_seg_sub (hxR i)
        (by rw [chsf_antiFoot_dist hR.le (hxo i)]; linarith))
    · have heR : dist e o = R := he.2.1
      have heo : e ≠ o := fun h => by rw [h, dist_self] at heR; linarith
      exact he.2.2.2.2.1.trans (chsf_seg_sub (hxR i)
        (by rw [chsf_antiFoot_dist hR.le heo]; linarith))
    · have : dist y o = R / 3 := hy
      exact hsub.trans (chsf_seg_sub (hxR i) (by linarith))
  -- the smallest enclosing disk is unchanged
  have hS'SED : IsSED S' o R := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact Metric.mem_closedBall.1 (hball i (hx' i))
    · intro c' ρ' h
      have h1 := h _ (hmem' a)
      have h2 := h _ (hmem' b)
      rw [hxa'] at h1
      rw [hxb'] at h2
      have hb' : dist (x b) o = R := hanti.2.1
      have hdab : dist (x a) (x b) = 2 * R := by
        rw [dist_eq_norm, show x a - x b = (x a - o) - (x b - o) by abel, hanti.2.2,
          show -(x b - o) - (x b - o) = -((2 : ℝ) • (x b - o)) by rw [two_smul]; abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_two, ← dist_eq_norm, hb']
      have := dist_triangle_right (x a) (x b) c'
      linarith
  obtain ⟨hc', hr'⟩ := isSED_unique (isSED_center hS'ne) hS'SED
  refine ⟨hc', hr', hxa', hxb', hpa', hpb', ?_, ?_, by rw [hr']; exact hR, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · show dist _ _ = _
      rw [hc', hr', hxa']; exact hanti.1
    · show dist _ _ = _
      rw [hc', hr', hxb']; exact hanti.2.1
    · rw [hc', hxa', hxb']; exact hanti.2.2
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show center S' ∈ S' from h)
    rw [hc'] at hi
    exact hno i _ (hx' i) hi
  · refine ⟨k, ?_⟩
    have hk3 : dist (x k) o ≤ R / 3 := hk
    have hsed3 : path s k ⊆ Metric.closedBall o (R / 3) := by
      rcases hcls k with h | ⟨-, -, hsub⟩ | ⟨-, hn3, -, -⟩ | ⟨e, he⟩ |
          ⟨-, -, -, -, y, hy, -, hsub, -⟩
      · rw [h, Set.singleton_subset_iff]; exact Metric.mem_closedBall.2 hk3
      · intro q hq; exact Metric.mem_closedBall.2 (hsub hq)
      · exact absurd hk hn3
      · have heR : dist e o = R := he.2.1
        have heo : e ≠ o := fun h => by rw [h, dist_self] at heR; linarith
        exact he.2.2.2.2.1.trans (chsf_seg_sub hk3 (chsf_antiFoot_dist hR.le heo).le)
      · have : dist y o = R / 3 := hy
        exact hsub.trans (chsf_seg_sub hk3 this.le)
    show dist _ _ ≤ _
    rw [hc', hr']
    exact Metric.mem_closedBall.1 (hsed3 (hx' k))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
