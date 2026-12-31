module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass1
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass3

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 4)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, Half-disk case-B step | `centralHalf_step_class4` | PROVED (CONDITIONAL: one-event engine and frame laws) |

A moving case-B robot strictly decreases its angle to the anchor. Only the endpoint lies
on the principal line, and landing there leaves a singleton path. A different moving robot
with a strictly larger angle would have to cross the case-B robot’s ray to reach a tie or
improve on that angle. The ray clause forbids this. An initial tie permits motion only
toward the opposite anchor, which strictly increases the angle to the original anchor.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The determinant of a vector with itself vanishes. -/
private theorem c4_cross_self (u : P) : cross u u = 0 := by
  simp only [cross]; ring

/-- The determinant is antisymmetric: swapping its two arguments negates it. -/
private theorem c4_cross_swap (u z : P) : cross u z = -cross z u := by
  simp only [cross]; ring

/-- For any `e` and `u`, `‖e‖ * ‖u‖ * sin (angle e u)` equals `|cross e u|`. It follows from `cross² + dot² = ‖e‖² ‖u‖²` and the nonnegativity of the sine on `[0, π]`. -/
private theorem c4_sin (e u : P) :
    ‖e‖ * ‖u‖ * Real.sin (InnerProductGeometry.angle e u) = |cross e u| := by
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm e u
  rw [inner_eq_dot] at hcos
  have hid : cross e u ^ 2 + dot e u ^ 2 = ‖e‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
    simp only [cross, dot]; ring
  rw [← hcos] at hid
  have hs := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle e u)
  have hsq : (‖e‖ * ‖u‖ * Real.sin (InnerProductGeometry.angle e u)) ^ 2 =
      |cross e u| ^ 2 := by
    rw [sq_abs]
    linear_combination (‖e‖ ^ 2 * ‖u‖ ^ 2) * hs - hid
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg e u)
    (InnerProductGeometry.angle_le_pi e u)
  have hp : 0 ≤ ‖e‖ * ‖u‖ * Real.sin (InnerProductGeometry.angle e u) := by positivity
  nlinarith only [hsq, hp, abs_nonneg (cross e u)]

/-- Within a closed half-plane through `e`, the signed determinant orders the angles from `e`.
The reference direction `u` is strictly off the boundary. -/
theorem c4_angle_order {e u z : P} (he : e ≠ 0) (hz : z ≠ 0)
    (hu : cross e u ≠ 0) (hside : 0 ≤ cross e u * cross e z) :
    (0 < cross e u * cross u z ↔ InnerProductGeometry.angle e u < InnerProductGeometry.angle e z) ∧
    (cross e u * cross u z < 0 ↔ InnerProductGeometry.angle e z < InnerProductGeometry.angle e u) := by
  have hu0 : u ≠ 0 := by
    intro h
    subst u
    exact hu (by simp [cross])
  let A := InnerProductGeometry.angle e u
  let B := InnerProductGeometry.angle e z
  have hsin := c4_sin e u
  change ‖e‖ * ‖u‖ * Real.sin A = |cross e u| at hsin
  have hA0 : 0 < A := by
    refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg e u) ?_
    intro h
    rw [← h, Real.sin_zero, mul_zero] at hsin
    exact (abs_pos.2 hu).ne' hsin.symm
  have hAπ : A < Real.pi := by
    refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi e u) ?_
    intro h
    rw [h, Real.sin_pi, mul_zero] at hsin
    exact (abs_pos.2 hu).ne' hsin.symm
  have hB0 : 0 ≤ B := InnerProductGeometry.angle_nonneg e z
  have hBπ : B ≤ Real.pi := InnerProductGeometry.angle_le_pi e z
  have hd : cross u z * dot e e = dot e u * cross e z - cross e u * dot e z := by
    simp only [dot, cross]; ring
  have hmul : cross e u * cross e z = |cross e u| * |cross e z| := by
    rw [← abs_mul, abs_of_nonneg hside]
  have hsq : cross e u * cross e u = |cross e u| * |cross e u| := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have hcos (q : P) := InnerProductGeometry.cos_angle_mul_norm_mul_norm e q
  simp only [inner_eq_dot] at hcos
  have hn : dot e e = ‖e‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  have hdet : cross e u * cross u z =
      |cross e u| * (‖u‖ * ‖z‖) * Real.sin (B - A) := by
    apply mul_right_cancel₀ (cs1_dot_pos he).ne'
    calc
      cross e u * cross u z * dot e e =
          (cross e u * cross e z) * dot e u - (cross e u * cross e u) * dot e z := by
        linear_combination cross e u * hd
      _ = |cross e u| * ((‖e‖ * ‖z‖ * Real.sin B) * dot e u -
          (‖e‖ * ‖u‖ * Real.sin A) * dot e z) := by
        rw [hmul, hsq, c4_sin, c4_sin]
        ring
      _ = |cross e u| * (‖u‖ * ‖z‖) * Real.sin (B - A) * dot e e := by
        rw [← hcos u, ← hcos z, hn, Real.sin_sub]
        ring
  have hfactor : 0 < |cross e u| * (‖u‖ * ‖z‖) :=
    mul_pos (abs_pos.2 hu) (mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hz))
  have hpos : ∀ t : ℝ, -Real.pi < t → t < Real.pi → (0 < Real.sin t ↔ 0 < t) := by
    intro t hlo hhi
    refine ⟨fun h => ?_, fun h => Real.sin_pos_of_pos_of_lt_pi h hhi⟩
    by_contra! hn
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -t by linarith)
      (show -t ≤ Real.pi by linarith)
    rw [Real.sin_neg] at hs
    linarith
  rw [hdet]
  have h₁ := hpos (B - A) (by linarith) (by linarith)
  have h₂ := hpos (A - B) (by linarith) (by linarith)
  rw [show A - B = -(B - A) by ring, Real.sin_neg, neg_pos] at h₂
  change (0 < _ ↔ A < B) ∧ (_ < 0 ↔ B < A)
  exact ⟨(mul_pos_iff_of_pos_left hfactor).trans (h₁.trans sub_pos),
    Iff.trans ⟨fun h => neg_of_mul_neg_right h hfactor.le, mul_neg_of_pos_of_neg hfactor⟩
      (h₂.trans ⟨fun h => by linarith, fun h => by linarith⟩)⟩

/-- If `z ≠ 0` lies in the closed half-plane of `e` on the side of `u` (with `u` strictly off the line of `e`) and `cross u z = 0`, then `u` and `z` point in the same direction (`SameRay ℝ u z`). -/
private theorem c4_sameRay {e u z : P} (hz : z ≠ 0) (hu : cross e u ≠ 0)
    (hside : 0 ≤ cross e u * cross e z) (hzl : cross u z = 0) : SameRay ℝ u z := by
  have hu0 : u ≠ 0 := by intro h; subst u; exact hu (by simp [cross])
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z = t • u := ⟨_, cs1_line hu0 hzl⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_smul] at ht
    exact hz ht
  have htp : 0 < t := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) (lt_of_le_of_ne h ht0)
    rw [ht, ch4_cross_smul_right] at hside
    nlinarith only [hneg, hside]
  rw [ht]
  exact SameRay.sameRay_pos_smul_right u htp

/-- In a half-disk configuration `S` with antipodal robots `a`, `b`, and `e` on the line of `a` through the centre, any two points `p`, `q` of `S` lie on the same closed side of that line: `cross (e - c) (p - c) * cross (e - c) (q - c) ≥ 0`, where `c = center S`. -/
private theorem c4_half_side {S : Finset P} {a b e : P} (hH : IsHalfDisk S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : Antipodal S a b) (hR : 0 < radius S)
    (ha0 : a ≠ center S) (he : cross (a - center S) (e - center S) = 0)
    {p q : P} (hp : p ∈ S) (hq : q ∈ S) :
    0 ≤ cross (e - center S) (p - center S) * cross (e - center S) (q - center S) := by
  obtain ⟨v, hv⟩ := hH
  obtain ⟨k, -, hk⟩ := cs1_par hv ha hb hab hR
  obtain ⟨c, hc⟩ : ∃ c : ℝ, e - center S = c • (a - center S) :=
    ⟨_, cs1_line (sub_ne_zero.2 ha0) he⟩
  rw [hc, ch4_cross_smul_left, ch4_cross_smul_left, hk, hk]
  have hm := mul_nonneg_of_nonpos_of_nonpos (hv.2 p hp) (hv.2 q hq)
  nlinarith only [mul_nonneg (sq_nonneg (c * k)) hm]

/-- A nonzero advance along an off-line case-B chord decreases the angle to the anchor. -/
theorem c4_chord_lt {S : Finset P} {e x z : P} (hR : 0 < radius S) (he : e ≠ center S)
    (hx : cross (e - center S) (x - center S) ≠ 0) (hz : z ≠ center S)
    (hseg : z ∈ segment ℝ x (antiFoot S e)) (hm : z ≠ x) :
    theta S e z < theta S e x := by
  obtain ⟨k, hk, hk'⟩ := cs1_antiFoot_ray hR he
  obtain ⟨t, ht0, ht1, hvec, hcross⟩ := cs1_seg_cross (u := e - center S)
    (o := center S) hseg
  have ht : 0 < t := by
    refine lt_of_le_of_ne ht0 ?_
    intro h
    rw [← h, sub_zero, one_smul, zero_smul, add_zero] at hvec
    exact hm (sub_left_injective hvec)
  have hside : 0 ≤ cross (e - center S) (x - center S) * cross (e - center S) (z - center S) := by
    rw [hcross, hk', ch4_cross_smul_right, c4_cross_self, mul_zero, mul_zero, add_zero]
    nlinarith only [mul_nonneg (sub_nonneg.2 ht1) (sq_nonneg (cross (e - center S) (x - center S)))]
  have hn : cross (e - center S) (x - center S) * cross (x - center S) (z - center S) < 0 := by
    rw [hvec, hk', chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right, ch4_cross_smul_right,
      c4_cross_self, mul_zero, zero_add, c4_cross_swap (x - center S)]
    nlinarith only [mul_pos (mul_pos ht hk) (sq_pos_of_ne_zero hx)]
  exact (c4_angle_order (sub_ne_zero.2 he) (sub_ne_zero.2 hz) hx hside).2.1 hn

/-- A robot of class 4 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class4 {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
      (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e)) :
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
  have _teamBound := hn -- The parent invariant has a team bound. The class-4 step is size-independent.
  dsimp only at hab hfr hi ⊢
  set S := cfgAt r s
  set S' := cfgAt r (s + 1)
  set x := r.posAt s
  set x' := r.posAt (s + 1)
  set o := center S
  set v := x a - o
  obtain ⟨-, hhalf0, -, hR, -, -, -, havoid, -⟩ := hinv
  obtain ⟨hanti, -, -, hray, hclass⟩ := hab
  obtain ⟨hc, hρ, hxa, hxb, -, -, hanti', -, hR', -⟩ := hfr
  obtain ⟨e, heS, heSEC, hel, hil, hp, hmin⟩ := hi
  have hsub := laws.shrink s i hnf
  refine ⟨?_, fun q hq => by rw [hc]; exact havoid i q (hsub hq)⟩
  by_cases hsing : path (s + 1) i = {x' i}
  · exact Or.inl hsing
  have hmS (j : Fin n) : x j ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ j)
  have hmS' (j : Fin n) : x' j ∈ S' := Finset.mem_image_of_mem x' (Finset.mem_univ j)
  have hxo (j : Fin n) : x j ≠ o := havoid j _ (laws.pos_mem s j)
  have hv0 : v ≠ 0 := sub_ne_zero.2 (hxo a)
  have he0 : e ≠ o := by
    intro h
    have hdist : dist e o = radius S := heSEC
    rw [h, dist_self] at hdist
    linarith
  have hD0 (j k : Fin n) (hjk : j ≠ k) : Disjoint (path s j) (path s k) :=
    hD s le_rfl (Nat.le_succ s) j k hjk
  have hne (j k : Fin n) (hjk : j ≠ k) : x j ≠ x k := by
    intro h
    exact Set.disjoint_left.1 (hD0 j k hjk) (laws.pos_mem s j)
      (by change x j ∈ path s k; rw [h]; exact laws.pos_mem s k)
  have heab : e = x a ∨ e = x b := c3s_line_sec hR hanti hel heSEC
  have hfixed (j : Fin n) (hj : x j = e) : x' j = e := by
    rcases heab with ha | hb
    · have hja : j = a := by
        by_contra h; exact hne j a h (hj.trans ha)
      rw [hja, hxa, ha]
    · have hjb : j = b := by
        by_contra h; exact hne j b h (hj.trans hb)
      rw [hjb, hxb, hb]
  have heS' : e ∈ S' := by
    rcases heab with ha | hb
    · rw [ha, ← hxa]; exact hmS' a
    · rw [hb, ← hxb]; exact hmS' b
  obtain ⟨c, hcl⟩ : ∃ c : ℝ, e - o = c • v := ⟨_, cs1_line hv0 hel⟩
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hcl
    exact he0 (sub_eq_zero.1 hcl)
  have haxis (q : P) : cross (e - o) (q - o) = c * cross v (q - o) := by
    rw [hcl, ch4_cross_smul_left]
  have hcrossi : cross (e - o) (x i - o) ≠ 0 := by
    rw [haxis]; exact mul_ne_zero hc0 hil
  have hfoot (q : P) (hq : q ≠ o) (hl : cross v (q - o) = 0) :
      cross v (antiFoot S q - o) = 0 := cs1_antiFoot_line hR hq hl
  have hnewmem : x' i ∈ path s i := hsub (laws.pos_mem (s + 1) i)
  have hres : path (s + 1) i ⊆ segment ℝ (x' i) (antiFoot S e) := by
    rcases chg_step r s i with heq | hidle | ⟨y, hy, hyseg⟩
    · rw [show x' i = x i from heq]
      exact hsub.trans hp
    · exact absurd (laws.idle _ _ hidle) hsing
    · have hpath := laws.moving _ _ _ hy
      have hyin := hp (hsub (show y ∈ path (s + 1) i by
        rw [hpath]; exact right_mem_segment _ _ _))
      rw [hpath]
      apply (convex_segment _ _).segment_subset (left_mem_segment _ _ _)
      exact mem_segment_iff_wbtw.2
        ((mem_segment_iff_wbtw.1 hyin).trans_left_right (mem_segment_iff_wbtw.1 hyseg))
  have hil' : cross v (x' i - o) ≠ 0 := by
    intro h
    obtain ⟨t, -, -, hvec, ht⟩ := cs1_seg_cross (u := v) (o := o) (hp hnewmem)
    rw [h, hfoot e he0 hel, mul_zero, add_zero] at ht
    have h1 : t = 1 := by
      have := (mul_eq_zero.1 ht.symm).resolve_right hil
      linarith
    rw [h1, sub_self, zero_smul, zero_add, one_smul] at hvec
    have hland := sub_left_injective hvec
    apply hsing
    rw [← hland, segment_same] at hres
    exact hres.antisymm (Set.singleton_subset_iff.2 (laws.pos_mem _ _))
  have hθi (h : x' i ≠ x i) : theta S e (x' i) < theta S e (x i) :=
    c4_chord_lt hR he0 hcrossi (havoid i _ hnewmem) (hp hnewmem) h
  have hθ' (u q : P) : theta S' u q = theta S u q := by unfold theta; rw [hc]
  have hAF' : antiFoot S' e = antiFoot S e := by unfold antiFoot; rw [hc, hρ]
  right; right; right; left
  refine ⟨e, heS', ?_, ?_, ?_, by rw [hAF']; exact hres, ?_⟩
  · show dist e (center S') = radius S'
    rwa [hc, hρ]
  · rwa [hc, hxa]
  · rwa [hc, hxa]
  intro j hji hje
  rw [hθ', hθ', hc]
  have hjne : x j ≠ e := fun h => hje (hfixed j h)
  have horder := hmin j hji hjne
  by_cases hjm : x' j = x j
  · rw [hjm]
    by_cases him : x' i = x i
    · rw [him]; exact horder
    · have hlt := (hθi him).trans_le horder.1
      exact ⟨hlt.le, fun h => (hlt.ne h.symm).elim⟩
  have him : x' i = x i := hE.1 j i hji hjm
  rw [him]
  obtain ⟨y, hy, hyseg⟩ := hE.2.2 j hjm
  have hpj : path s j = segment ℝ (x j) y := laws.moving s j y hy
  have hseg : segment ℝ (x j) (x' j) ⊆ path s j := by
    rw [hpj]
    exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hyseg
  have hjmem : x' j ∈ path s j := hseg (right_mem_segment _ _ _)
  have hside₀ := c4_half_side hhalf0 (hmS a) (hmS b) hanti hR (hxo a) hel (hmS i) (hmS j)
  have hside₁ : 0 ≤ cross (e - o) (x i - o) * cross (e - o) (x' j - o) := by
    have hla : cross (x' a - center S') (e - center S') = 0 := by rwa [hxa, hc]
    have ha0 : x' a ≠ center S' := by rw [hxa, hc]; exact hxo a
    have hs := c4_half_side hhalf (hmS' a) (hmS' b) hanti' hR' ha0 hla (hmS' i) (hmS' j)
    rwa [hc, him] at hs
  have hangle₀ := c4_angle_order (sub_ne_zero.2 he0) (sub_ne_zero.2 (hxo j)) hcrossi hside₀
  have hangle₁ := c4_angle_order (sub_ne_zero.2 he0) (sub_ne_zero.2 (havoid j _ hjmem)) hcrossi hside₁
  change (0 < cross (e - o) (x i - o) * cross (x i - o) (x j - o) ↔
      theta S e (x i) < theta S e (x j)) ∧
    (cross (e - o) (x i - o) * cross (x i - o) (x j - o) < 0 ↔
      theta S e (x j) < theta S e (x i)) at hangle₀
  change (0 < cross (e - o) (x i - o) * cross (x i - o) (x' j - o) ↔
      theta S e (x i) < theta S e (x' j)) ∧
    (cross (e - o) (x i - o) * cross (x i - o) (x' j - o) < 0 ↔
      theta S e (x' j) < theta S e (x i)) at hangle₁
  suffices hlt : theta S e (x i) < theta S e (x' j) from
    ⟨hlt.le, fun h => (hlt.ne h.symm).elim⟩
  rcases horder.1.lt_or_eq with hlt | heq
  · by_contra! hle
    let f : P → ℝ := fun q => cross (e - o) (x i - o) * cross (x i - o) (q - o)
    have hf₀ : 0 < f (x j) := hangle₀.1.2 hlt
    have hf₁ : f (x' j) ≤ 0 := not_lt.1 (fun hh => not_lt_of_ge hle (hangle₁.1.1 hh))
    let t := f (x j) / (f (x j) - f (x' j))
    have hd : 0 < f (x j) - f (x' j) := by linarith
    have ht0 : 0 ≤ t := (div_pos hf₀ hd).le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    let q := x j + t • (x' j - x j)
    have hqseg : q ∈ segment ℝ (x j) (x' j) :=
      (segment_eq_image' ℝ (x j) (x' j)).symm ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqmem := hseg hqseg
    have hlin (w : P) : cross w (q - o) =
        (1 - t) * cross w (x j - o) + t * cross w (x' j - o) := by
      simp only [q, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hfq : f q = 0 := by
      have heval : f q = (1 - t) * f (x j) + t * f (x' j) := by
        simp only [f, hlin]; ring
      rw [heval]
      have ht : t * (f (x j) - f (x' j)) = f (x j) := div_mul_cancel₀ _ hd.ne'
      linear_combination -ht
    have hsideq : 0 ≤ cross (e - o) (x i - o) * cross (e - o) (q - o) := by
      rw [hlin]
      nlinarith only [mul_nonneg (sub_nonneg.2 ht1) hside₀, mul_nonneg ht0 hside₁]
    have hqr := c4_sameRay (sub_ne_zero.2 (havoid j _ hqmem)) hcrossi hsideq
      ((mul_eq_zero.1 hfq).resolve_left hcrossi)
    rcases (hray i j hji.symm (x i) (laws.pos_mem s i) q hqmem hqr).2 with
      hsame | ⟨ej, hjB, hq⟩
    · have hsame' := hqr.trans hsame.symm (fun h => (havoid j _ hqmem (sub_eq_zero.1 h)).elim)
      have hz := cs1_sr_cross hsame' (sub_ne_zero.2 (hxo i)) (sub_ne_zero.2 (hxo j))
        (c4_cross_self (x i - o))
      change 0 < cross (e - o) (x i - o) * cross (x i - o) (x j - o) at hf₀
      rw [hz, mul_zero] at hf₀
      exact (lt_irrefl 0) hf₀
    · have hej0 : ej ≠ o := by
        intro h
        have heR : dist ej o = radius S := hjB.2.1
        rw [h, dist_self] at heR
        linarith
      have hqline := hfoot ej hej0 hjB.2.2.1
      rw [← hq] at hqline
      exact hil (cs1_sr_cross hqr.symm (sub_ne_zero.2 (havoid j _ hqmem))
        (sub_ne_zero.2 (hxo i)) hqline)
  · have hjl : cross (x i - o) (x j - o) = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne (mul_ne_zero hcrossi hn) with h | h
      · exact (hangle₀.2.1 h).ne heq.symm
      · exact (hangle₀.1.1 h).ne heq
    have hsame := c4_sameRay (sub_ne_zero.2 (hxo j)) hcrossi hside₀ hjl
    have hjoff : cross v (x j - o) ≠ 0 := fun h =>
      hil (cs1_sr_cross hsame.symm (sub_ne_zero.2 (hxo j)) (sub_ne_zero.2 (hxo i)) h)
    rcases hclass j with hsingle | ⟨hjco, -⟩ | ⟨hjline, -⟩ | ⟨ej, hjB⟩ | ⟨hjline, -⟩
    · rw [hsingle] at hjmem
      exact (hjm hjmem).elim
    · exact (hjco ⟨x i, hmS i, hne j i hji, hsame.symm⟩).elim
    · exact (hjoff hjline).elim
    · obtain ⟨-, hejon, hejl, -, hjpath, hjmin⟩ := hjB
      have heab' := c3s_line_sec hR hanti hejl hejon
      have hioj : x i ≠ ej := fun h => hil (by rw [h]; exact hejl)
      by_cases heq' : ej = e
      · subst ej
        have hd := le_antisymm (horder.2 heq.symm) ((hjmin i hji.symm hioj).2 heq)
        exact (hne i j hji.symm (cs1_eq_of_sr hsame hd)).elim
      have hopp : ej - o = -(e - o) := by
        rcases heab with ha | hb <;> rcases heab' with hja | hjb
        · exact (heq' (hja.trans ha.symm)).elim
        · rw [ha, hjb, hanti.2.2, neg_neg]
        · rw [hb, hja]; exact hanti.2.2
        · exact (heq' (hjb.trans hb.symm)).elim
      have hej0 : ej ≠ o := by
        intro h
        have heR : dist ej o = radius S := hejon
        rw [h, dist_self] at heR
        linarith
      have hjcross : cross (ej - o) (x j - o) ≠ 0 := by
        rw [hopp, cs1_cross_neg, haxis]
        exact neg_ne_zero.2 (mul_ne_zero hc0 hjoff)
      have ha' (q : P) : theta S ej q = Real.pi - theta S e q := by
        change InnerProductGeometry.angle (ej - o) (q - o) =
          Real.pi - InnerProductGeometry.angle (e - o) (q - o)
        rw [hopp, InnerProductGeometry.angle_neg_left]
      have hh := c4_chord_lt hR hej0 hjcross (havoid j _ hjmem) (hjpath hjmem) hjm
      rw [ha', ha'] at hh
      linarith
    · exact (hjoff hjline).elim

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
