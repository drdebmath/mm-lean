module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass5Mover
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass5Fresh

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 5, case Static)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Case piece of task #2460 (`centralHalf_step_class5`), itself a piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class5_static` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point other than `o` on the line through two antipodal points is on one of their rays. -/
theorem c5s_line_ray {o xa xb p : P} (hab : xa - o = -(xb - o)) (hv : xa - o ≠ 0) (hp : p ≠ o)
    (hpl : cross (xa - o) (p - o) = 0) :
    SameRay ℝ (p - o) (xa - o) ∨ SameRay ℝ (p - o) (xb - o) := by
  have hvv := cs1_dot_pos hv
  have hvc : cross (xa - o) (xa - o) = 0 := by simp only [cross]; ring
  have hb : xb - o = (-1 : ℝ) • (xa - o) := by rw [hab]; simp
  rcases cs1_side (σ := 1) hv hp hpl (Or.inl rfl) with h | h
  · left
    exact cs1_sr hv hpl hvc (by nlinarith)
  · right
    rw [hb]
    refine cs1_sr hv hpl (by rw [ch4_cross_smul_right, hvc, mul_zero]) ?_
    rw [ch4_dot_smul_right]
    nlinarith

/-- A point other than the centre, strictly inside `SEC`, on the line of two antipodal robots is
co-radial. -/
theorem c5s_corad {S : Finset P} {xa xb p : P} (ha : xa ∈ S) (hb : xb ∈ S)
    (hab : Antipodal S xa xb) (hp : p ≠ center S)
    (hpl : cross (xa - center S) (p - center S) = 0) (hd : dist p (center S) < radius S) :
    IsCoRadialPt S p := by
  obtain ⟨hae, hbe, hneg⟩ := hab
  have hae' : dist xa (center S) = radius S := hae
  have hbe' : dist xb (center S) = radius S := hbe
  have hv : xa - center S ≠ 0 := by
    intro h
    rw [dist_eq_norm, h, norm_zero] at hae'
    rw [← hae'] at hd
    exact absurd dist_nonneg (not_le.2 hd)
  rcases c5s_line_ray hneg hv hp hpl with h | h
  · refine ⟨xa, ha, fun he => ?_, h⟩
    rw [he] at hd
    linarith
  · refine ⟨xb, hb, fun he => ?_, h⟩
    rw [he] at hd
    linarith

/-- Two nonzero vectors of one line, not on one ray, point in opposite directions. -/
theorem c5s_opp {v p q : P} (hv : v ≠ 0) (hp : cross v p = 0) (hq : cross v q = 0)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hn : ¬ SameRay ℝ q p) : ∃ c : ℝ, 0 < c ∧ -p = c • q := by
  have hvv := cs1_dot_pos hv
  have hdp := cs1_dot_ne hv hp hp0
  have hdq := cs1_dot_ne hv hq hq0
  have hlt : dot v q * dot v p < 0 := by
    rcases lt_trichotomy (dot v q * dot v p) 0 with h | h | h
    · exact h
    · exact absurd h (mul_ne_zero hdq hdp)
    · exact absurd (cs1_sr hv hq hp h) hn
  have ep := cs1_line hv hp
  have eq' := cs1_line hv hq
  set α := dot v p
  set β := dot v q
  refine ⟨-α / β, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hdq with h | h
    · exact div_pos_of_neg_of_neg (by nlinarith) h
    · exact div_pos (by nlinarith) h
  · rw [ep, eq', smul_smul, ← neg_smul]
    congr 1
    field_simp

/-- A closed half-disk bounded by the line of two antipodal points of `SEC` puts any two points
of `S` on one closed side of that line. -/
theorem c5s_half {S : Finset P} {xa xb p q : P} (hH : IsHalfDisk S) (ha : xa ∈ S) (hb : xb ∈ S)
    (hab : Antipodal S xa xb) (hR : 0 < radius S) (hp : p ∈ S) (hq : q ∈ S) :
    0 ≤ cross (xa - center S) (p - center S) * cross (xa - center S) (q - center S) := by
  obtain ⟨v, hv⟩ := hH
  obtain ⟨l, -, hl⟩ := cs1_par hv ha hb hab hR
  rw [hl, hl]
  have hm := mul_nonneg_of_nonpos_of_nonpos (hv.2 p hp) (hv.2 q hq)
  have e : l * cross v (p - center S) * (l * cross v (q - center S)) =
      l ^ 2 * (cross v (p - center S) * cross v (q - center S)) := by ring
  rw [e]
  exact mul_nonneg (sq_nonneg l) hm

/-- A nonzero advance along a segment from a point of the line `w` to a point strictly on its
positive side stays strictly on that side. -/
theorem c5s_turn_side {w o p y q : P} (hp : cross w (p - o) = 0) (hy : 0 < cross w (y - o))
    (hq : q ∈ segment ℝ p y) (hne : q ≠ p) : 0 < cross w (q - o) := by
  obtain ⟨β, hβ0, -, hβ, hcr⟩ := cs1_seg_cross (u := w) (o := o) hq
  rw [hcr, hp, mul_zero, zero_add]
  have hb : β ≠ 0 := by
    rintro rfl
    apply hne
    rw [sub_zero, one_smul, zero_smul, add_zero] at hβ
    exact sub_left_injective hβ
  exact mul_pos (lt_of_le_of_ne hβ0 (Ne.symm hb)) hy

/-- A segment from a point strictly on the negative side of the line `w` to a point not on that
side meets the line. -/
theorem c5s_seg_mid {w o x x' : P} (h0 : cross w (x - o) < 0) (h1 : 0 ≤ cross w (x' - o)) :
    ∃ q ∈ segment ℝ x x', cross w (q - o) = 0 := by
  have hd : 0 < cross w (x' - o) - cross w (x - o) := by linarith
  set c0 := cross w (x - o)
  set c1 := cross w (x' - o)
  have hne : c1 - c0 ≠ 0 := hd.ne'
  have hs : c1 / (c1 - c0) + -c0 / (c1 - c0) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hne]
    ring
  refine ⟨(c1 / (c1 - c0)) • x + (-c0 / (c1 - c0)) • x',
    ⟨c1 / (c1 - c0), -c0 / (c1 - c0), div_nonneg h1 hd.le, div_nonneg (by linarith) hd.le,
      hs, rfl⟩, ?_⟩
  have e : (c1 / (c1 - c0)) • x + (-c0 / (c1 - c0)) • x' - o =
      (c1 / (c1 - c0)) • (x - o) + (-c0 / (c1 - c0)) • (x' - o) := by
    calc _ = (c1 / (c1 - c0)) • (x - o) + (-c0 / (c1 - c0)) • (x' - o) +
          (c1 / (c1 - c0) + -c0 / (c1 - c0)) • o - o := by
          simp only [smul_sub, add_smul]
          abel
      _ = _ := by rw [hs, one_smul]; abel
  rw [e, c5m_cross_comb, div_mul_eq_mul_div, div_mul_eq_mul_div]
  show c1 * c0 / (c1 - c0) + -c0 * c1 / (c1 - c0) = 0
  rw [← add_div, div_eq_zero_iff]
  left
  ring

/-- Along a segment from a point outside `SED/3` to its `antiFoot`, the distance to the centre
stays at least `radius / 3`, on the ray of the start. -/
theorem c5s_af_dist {S : Finset P} {x q : P} (hR : 0 < radius S) (hx : x ≠ center S)
    (hnot : ¬ InSED3 S x) (hq : q ∈ segment ℝ x (antiFoot S x)) :
    radius S / 3 ≤ dist q (center S) ∧ SameRay ℝ (x - center S) (q - center S) := by
  have hd0 : 0 < dist x (center S) := dist_pos.2 hx
  have hd : radius S / 3 < dist x (center S) := not_le.1 hnot
  have hcE : antiFoot S x - center S =
      (radius S / 3 / dist x (center S)) • (x - center S) := by
    rw [antiFoot, add_sub_cancel_left]
  obtain ⟨β, hβ0, hβ1, hβ, -⟩ := cs1_seg_cross (u := x - center S) (o := center S) hq
  rw [hcE, smul_smul, ← add_smul] at hβ
  have hc0 : 0 < radius S / 3 / dist x (center S) := by positivity
  have hc1 : radius S / 3 / dist x (center S) < 1 := (div_lt_one hd0).2 hd
  have hk : 0 < (1 - β) + β * (radius S / 3 / dist x (center S)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hc1.le)]
  constructor
  · rw [dist_eq_norm, hβ, norm_smul, Real.norm_of_nonneg hk.le, ← dist_eq_norm, add_mul,
      mul_assoc, div_mul_cancel₀ _ hd0.ne']
    nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hd.le)]
  · rw [hβ]
    exact SameRay.sameRay_pos_smul_right _ hk

/-- Case of `centralHalf_step_class5` where `i` keeps its position and the event is no fresh Look (another robot may progress). A robot of class 5 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class5_static {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
    (hst : r.posAt (s + 1) i = r.posAt s i)
    (hnf' : ∀ j, ¬ (r.ev s = .look j ∧ (r.state s).phase j = .idle)) :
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
  obtain ⟨hc, hrad, hxa', hxb', -, -, hAnt', -, hR', -⟩ := hfr
  obtain ⟨-, -, -, hR, -, -, -, hno, -⟩ := hinv
  obtain ⟨hAnt, hpa, hpb, hray, hcls⟩ := hab
  obtain ⟨hline, hsed3, hclo, hK1, y, hyS, hty, hpy, w, hw, hwy, hK2, huniq, hth⟩ := hi
  set S := cfgAt r s with hS
  set x := r.posAt s with hx
  set x' := r.posAt (s + 1) with hx'
  set o := center S with ho
  rw [hc, hst, hxa']
  -- basic facts
  have hsh : ∀ k, path (s + 1) k ⊆ path s k := fun k => laws.shrink s k (hnf' k)
  have hxmem : ∀ k, x k ∈ path s k := fun k => laws.pos_mem s k
  have hx'mem : ∀ k, x' k ∈ path s k := fun k => hsh k (laws.pos_mem (s + 1) k)
  have hx0 : ∀ k, x k ≠ o := fun k => hno k _ (hxmem k)
  have hx'0 : ∀ k, x' k ≠ o := fun k => hno k _ (hx'mem k)
  have hdis1 : ∀ j k, j ≠ k → x' j ≠ x' k := by
    intro j k hjk h
    have h1 : x' j ∈ path (s + 1) j := laws.pos_mem (s + 1) j
    have h2 : x' j ∈ path (s + 1) k := by rw [h]; exact laws.pos_mem (s + 1) k
    exact Set.disjoint_left.1 (hD (s + 1) (by omega) le_rfl j k hjk) h1 h2
  have hmv : ∀ k, x' k ≠ x k → (∀ j, j ≠ k → x' j = x j) ∧
      ∃ y0, path s k = segment ℝ (x k) y0 ∧ x' k ∈ segment ℝ (x k) y0 := by
    intro k hk
    refine ⟨fun j hjk => hE.1 k j (Ne.symm hjk) hk, ?_⟩
    obtain ⟨y0, hy0, hseg⟩ := hE.2.2 k hk
    exact ⟨y0, laws.moving s k y0 hy0, hseg⟩
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hmemS' : ∀ k, x' k ∈ cfgAt r (s + 1) := fun k =>
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hv0 : x a - o ≠ 0 := by
    have hae : dist (x a) o = radius S := hAnt.1
    intro h
    rw [dist_eq_norm, h, norm_zero] at hae
    linarith
  have hvc : cross (x a - o) (x a - o) = 0 := by simp only [cross]; ring
  have hb' : x b - o = -(x a - o) := by rw [hAnt.2.2, neg_neg]
  have hvb : cross (x a - o) (x b - o) = 0 := by rw [hb', ch4_cross_neg_right, hvc, neg_zero]
  have hwz : ∀ w' : P, (w' = x a - o ∨ w' = -(x a - o)) → ∀ p, cross (x a - o) p = 0 →
      cross w' p = 0 := by
    rintro w' (rfl | rfl) p hp
    · exact hp
    · rw [c5m_cross_neg_left, hp, neg_zero]
  have hwl : ∀ p, cross w p = 0 → cross (x a - o) p = 0 := by
    intro p hp
    rcases hw with rfl | rfl
    · exact hp
    · rw [c5m_cross_neg_left] at hp
      linarith
  have hOnS : ∀ p, OnSEC (cfgAt r (s + 1)) p → OnSEC S p := by
    intro p h
    have h' : dist p (center (cfgAt r (s + 1))) = radius (cfgAt r (s + 1)) := h
    rw [hc, hrad] at h'
    exact h'
  have hanti : ∀ p q, theta S (antipode S p) q = InnerProductGeometry.angle (-(p - o)) (q - o) := by
    intro p q
    unfold theta EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [antipode, sub_sub_cancel_left]
  -- (F1) no robot is a case-B mover at `s`
  have hF1 : ∀ k e, ¬ CentralHalfCaseBCore S x (path s) (x a - o) k e := by
    rintro k e ⟨-, heS, hel, hkl, -, hmin⟩
    have he' : dist e o = radius S := heS
    have he0 : e ≠ o := by
      intro h
      rw [h, dist_self] at he'
      linarith
    have hpos : 0 < theta S e (x k) := by
      refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (fun h => hkl ?_)
      exact c5f_theta0_cross hel h.symm
    have hik : i ≠ k := by
      rintro rfl
      exact hkl hline
    have hie : x i ≠ e := by
      intro h
      have h1 : dist (x i) o ≤ radius S / 3 := hsed3
      rw [h, he'] at h1
      linarith
    rcases hK1 with ⟨k1, hk1l, hk1s, hk1r⟩ | hall
    · have hk1k : k1 ≠ k := by
        rintro rfl
        exact hkl hk1l
      have hk1e : x k1 ≠ e := fun h => hk1s (by rw [h]; exact heS)
      rcases c5f_theta_wit hv0 he0 (hx0 i) (hx0 k1) hel hline hk1l hk1r with h | h
      · have := (hmin i hik hie).1
        linarith
      · have := (hmin k1 hk1k hk1e).1
        linarith
    · exact hkl (hall k (fun h => hik h.symm)).1
  -- (F2) the path of a robot off the anchor line misses the line
  have hF2 : ∀ k, cross (x a - o) (x k - o) ≠ 0 → ∀ q ∈ path s k, cross (x a - o) (q - o) ≠ 0 := by
    intro k hk q hq hql
    have hq0 : q ≠ o := hno k q hq
    have hka : k ≠ a := by
      rintro rfl
      exact hk hvc
    have hkb : k ≠ b := by
      rintro rfl
      exact hk hvb
    have hamem : x a ∈ path s a := by rw [hpa]; exact Set.mem_singleton _
    have hbmem : x b ∈ path s b := by rw [hpb]; exact Set.mem_singleton _
    rcases c5s_line_ray hAnt.2.2 hv0 hq0 hql with h | h
    · rcases (hray k a hka q hq (x a) hamem h).1 with h1 | ⟨e, he, -⟩
      · exact hk (cs1_sr_cross h1.symm (sub_ne_zero.2 hq0) (sub_ne_zero.2 (hx0 k)) hql)
      · exact hF1 k e he
    · rcases (hray k b hkb q hq (x b) hbmem h).1 with h1 | ⟨e, he, -⟩
      · exact hk (cs1_sr_cross h1.symm (sub_ne_zero.2 hq0) (sub_ne_zero.2 (hx0 k)) hql)
      · exact hF1 k e he
  have hF2s : ∀ k, cross w (x k - o) < 0 → cross w (x' k - o) < 0 := by
    intro k hk
    by_contra hge0
    have hge := not_lt.1 hge0
    have hne : x' k ≠ x k := by
      intro h
      rw [h] at hge
      linarith
    obtain ⟨-, y0, hp0, hs0⟩ := hmv k hne
    obtain ⟨q, hq, hq0⟩ := c5s_seg_mid hk hge
    have hqp : q ∈ path s k := by
      rw [hp0]
      exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hs0 hq
    have hkl : cross (x a - o) (x k - o) ≠ 0 := by
      intro h
      rw [hwz w hw _ h] at hk
      exact lt_irrefl _ hk
    exact hF2 k hkl q hqp (hwl _ hq0)
  -- a robot off `SEC` does not reach `SEC` on the anchor line (the anchors stay put)
  have hLsec : ∀ k, ¬ OnSEC S (x k) → cross (x a - o) (x' k - o) = 0 →
      ¬ OnSEC (cfgAt r (s + 1)) (x' k) := by
    intro k hk hl hs
    rcases c5f_onSEC_line hR hAnt hl (hOnS _ hs) with h | h
    · have hka : k ≠ a := by
        rintro rfl
        exact hk hAnt.1
      exact hdis1 k a hka (by rw [h, hxa'])
    · have hkb : k ≠ b := by
        rintro rfl
        exact hk hAnt.2.1
      exact hdis1 k b hkb (by rw [h, hxb'])
  have hcor : ∀ k, cross (x a - o) (x k - o) = 0 → InInt3 S (x k) → IsCoRadialPt S (x k) :=
    fun k hkl hint => c5s_corad (hmemS a) (hmemS b) hAnt (hx0 k) hkl
      (by have h : dist (x k) o < radius S / 3 := hint; linarith)
  -- a moving robot on the anchor line: a radial class-3 move, or a class-5 turn
  have hOL : ∀ k, x' k ≠ x k → cross (x a - o) (x k - o) = 0 →
      (SameRay ℝ (x k - o) (x' k - o) ∧ radius S / 3 ≤ dist (x' k) o) ∨
      (cross (x a - o) (x k - o) = 0 ∧ InSED3 S (x k) ∧
        (∀ k', k' ≠ k → SameRay ℝ (x k' - o) (x k - o) → dist (x k) o < dist (x k') o) ∧
        ((∃ k', cross (x a - o) (x k' - o) = 0 ∧ ¬ OnSEC S (x k') ∧
            ¬ SameRay ℝ (x k' - o) (x k - o)) ∨
          ∀ k', k' ≠ k → cross (x a - o) (x k' - o) = 0 ∧
            ∀ q ∈ path s k', cross (x a - o) (q - o) = 0) ∧
        ∃ y, OnSEC3 S y ∧ theta S (x k) y = Real.pi / 3 ∧ path s k ⊆ segment ℝ (x k) y ∧
        ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
          ((∃ k', k' ≠ k ∧ SameRay ℝ (x k' - o) (x k - o) ∧ ¬ OnSEC S (x k')) ∨
            ∃ k', cross w (x k' - o) < 0) ∧
          (∀ j k', 0 < cross w (x j - o) → 0 < cross w (x k' - o) → j = k') ∧
          ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j,
            theta S (antipode S (x k)) q ≤ Real.pi / 3) := by
    intro k hk hkl
    rcases hcls k with h1 | ⟨h2n, h2i, -⟩ | ⟨-, h3n, h3p, -⟩ | ⟨e, he⟩ | h5
    · have h := hx'mem k
      rw [h1] at h
      exact absurd (Set.mem_singleton_iff.1 h) hk
    · exact (h2n (hcor k hkl h2i)).elim
    · have h := c5s_af_dist hR (hx0 k) h3n (h3p (hx'mem k))
      exact Or.inl ⟨h.2, h.1⟩
    · exact (hF1 k e he).elim
    · exact Or.inr h5
  -- robots strictly on the `w` side at `s + 1`
  have hG : ∀ j, 0 < cross w (x' j - o) → 0 < cross w (x j - o) ∨
      (x' j ≠ x j ∧ (∀ k, ¬ 0 < cross w (x k - o)) ∧
        ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3) := by
    intro j hj
    by_cases hj0 : 0 < cross w (x j - o)
    · exact Or.inl hj0
    right
    have hne : x' j ≠ x j := by
      intro h
      rw [h] at hj
      exact hj0 hj
    have hjz : cross w (x j - o) = 0 := by
      rcases lt_trichotomy (cross w (x j - o)) 0 with h | h | h
      · exact absurd (hF2s j h) (not_lt.2 hj.le)
      · exact h
      · exact absurd h hj0
    have hjl : cross (x a - o) (x j - o) = 0 := hwl _ hjz
    rcases hOL j hne hjl with ⟨hsr, -⟩ | h5
    · exfalso
      have h1 := cs1_sr_cross hsr (sub_ne_zero.2 (hx0 j)) (sub_ne_zero.2 (hx'0 j)) hjl
      rw [hwz w hw _ h1] at hj
      exact lt_irrefl _ hj
    obtain ⟨-, -, hjc, -, yj, -, htyj, hpj, wj, hwj, hwjy, -, -, hthj⟩ := h5
    have hji : j ≠ i := by
      rintro rfl
      exact hne hst
    have hnsr : ¬ SameRay ℝ (x j - o) (x i - o) := by
      intro h
      have h1 := hclo j hji h
      have h2 := hjc i (Ne.symm hji) h.symm
      linarith
    obtain ⟨c, hc0, hcv⟩ := c5s_opp hv0 hline hjl (sub_ne_zero.2 (hx0 i)) (sub_ne_zero.2 (hx0 j)) hnsr
    have hside : 0 < cross wj (x' j - o) :=
      c5s_turn_side (hwz wj hwj _ hjl) hwjy (hpj (hx'mem j)) hne
    have hwjw : wj = w := by
      rcases hw with rfl | rfl <;> rcases hwj with rfl | rfl
      · rfl
      · exfalso
        rw [c5m_cross_neg_left] at hside
        linarith
      · exfalso
        rw [c5m_cross_neg_left] at hj
        linarith
      · rfl
    refine ⟨hne, ?_, ?_⟩
    · intro k hk
      have h1 := hth k hk (x k) (hxmem k)
      have h2 := hthj k (by rw [hwjw]; exact hk) (x k) (hxmem k)
      rw [hanti] at h1 h2
      rw [hcv, InnerProductGeometry.angle_smul_left_of_pos _ _ hc0] at h1
      rw [InnerProductGeometry.angle_neg_left] at h2
      linarith [Real.pi_pos]
    · intro q hq
      have hq0 : q ≠ o := hno j q hq
      rw [hanti, hcv, InnerProductGeometry.angle_smul_left_of_pos _ _ hc0]
      obtain ⟨t, ht0, ht1, hta⟩ := chg_seg_param (hpj hq)
      have hzv : q - o = (1 - t) • (x j - o) + t • (yj - o) := by
        have : q - o = (q - x j) + (x j - o) := by abel
        rw [this, hta]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      refine c5m_angle_le (sub_ne_zero.2 (hx0 j)) (sub_ne_zero.2 hq0) ht0 ht1 hzv ?_
      unfold theta EuclideanGeometry.angle at htyj
      simpa only [vsub_eq_sub] using htyj
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hline, ?_, ?_, ?_, y, ?_, ?_,
    fun q hq => hpy (hsh i hq), w, hw, hwy, ?_, ?_, ?_⟩))), fun q hq => hno i q (hsh i hq)⟩
  · -- `i` stays in `SED/3`
    show dist (x i) (center (cfgAt r (s + 1))) ≤ radius (cfgAt r (s + 1)) / 3
    rw [hc, hrad]
    exact hsed3
  · -- `i` stays closest on its ray
    intro k hki hsr
    by_cases hk : x' k = x k
    · rw [hk] at hsr ⊢
      exact hclo k hki hsr
    have hne : x' k ≠ x i := by
      rw [← hst]
      exact hdis1 k i hki
    have hki' : SameRay ℝ (x k - o) (x i - o) := by
      rcases (hray i k (Ne.symm hki) (x i) (hxmem i) (x' k) (hx'mem k) hsr.symm).2 with
        h | ⟨e, he, -⟩
      · exact h.trans hsr (fun h0 => absurd (sub_eq_zero.1 h0) (hx'0 k))
      · exact (hF1 k e he).elim
    have hkl : cross (x a - o) (x k - o) = 0 :=
      cs1_sr_cross hki'.symm (sub_ne_zero.2 (hx0 i)) (sub_ne_zero.2 (hx0 k)) hline
    rcases hOL k hk hkl with ⟨-, hd⟩ | ⟨-, -, h5c, -⟩
    · have h1 : dist (x i) o ≤ radius S / 3 := hsed3
      exact lt_of_le_of_ne (by linarith) (fun h => hne (cs1_eq_of_sr hsr h.symm))
    · exfalso
      have h1 := hclo k hki hki'
      have h2 := h5c i (Ne.symm hki) hki'.symm
      linarith
  · -- (K1) a witness on the anchor line off `SEC` on the other ray, or everything on the line
    rcases hK1 with ⟨k, hkl, hks, hkr⟩ | hall
    · by_cases hk : x' k = x k
      · left
        refine ⟨k, ?_, ?_, ?_⟩ <;> rw [hk]
        · exact hkl
        · exact fun h => hks (hOnS _ h)
        · exact hkr
      rcases hOL k hk hkl with ⟨hsr, -⟩ | h5
      · left
        have hk'l : cross (x a - o) (x' k - o) = 0 :=
          cs1_sr_cross hsr (sub_ne_zero.2 (hx0 k)) (sub_ne_zero.2 (hx'0 k)) hkl
        exact ⟨k, hk'l, hLsec k hks hk'l,
          fun h => hkr (hsr.trans h (fun h0 => absurd (sub_eq_zero.1 h0) (hx'0 k)))⟩
      obtain ⟨-, -, -, -, yk, -, -, hpk, wk, hwk, hwky, hK2k, -, -⟩ := h5
      have hside : 0 < cross wk (x' k - o) :=
        c5s_turn_side (hwz wk hwk _ hkl) hwky (hpk (hx'mem k)) hk
      rcases hK2k with ⟨k3, hk3k, hk3r, hk3s⟩ | ⟨k3, hk3⟩
      · left
        have hx3 : x' k3 = x k3 := (hmv k hk).1 k3 hk3k
        have hk3l : cross (x a - o) (x k3 - o) = 0 :=
          cs1_sr_cross hk3r.symm (sub_ne_zero.2 (hx0 k)) (sub_ne_zero.2 (hx0 k3)) hkl
        refine ⟨k3, ?_, ?_, ?_⟩ <;> rw [hx3]
        · exact hk3l
        · exact fun h => hk3s (hOnS _ h)
        · exact fun h => hkr (hk3r.symm.trans h (fun h0 => absurd (sub_eq_zero.1 h0) (hx0 k3)))
      · exfalso
        have hk3k : k3 ≠ k := by
          rintro rfl
          rw [hwz wk hwk _ hkl] at hk3
          exact lt_irrefl _ hk3
        have hx3 : x' k3 = x k3 := (hmv k hk).1 k3 hk3k
        have hh := c5s_half hhalf (hmemS' a) (hmemS' b) hAnt' hR' (hmemS' k) (hmemS' k3)
        rw [hc, hxa', hx3] at hh
        rcases hwk with rfl | rfl
        · nlinarith
        · rw [c5m_cross_neg_left] at hside hk3
          nlinarith
    · right
      intro k hki
      obtain ⟨-, hkp⟩ := hall k hki
      exact ⟨hkp _ (hx'mem k), fun q hq => hkp q (hsh k hq)⟩
  · -- the turn target stays on `SEC/3`
    show dist y (center (cfgAt r (s + 1))) = radius (cfgAt r (s + 1)) / 3
    rw [hc, hrad]
    exact hyS
  · show EuclideanGeometry.angle (x i) (center (cfgAt r (s + 1))) y = Real.pi / 3
    rw [hc]
    exact hty
  · -- (K2)
    rcases hK2 with ⟨k, hki, hkr, hks⟩ | ⟨k, hk⟩
    · by_cases hk : x' k = x k
      · left
        exact ⟨k, hki, by rw [hk]; exact hkr, by rw [hk]; exact fun h => hks (hOnS _ h)⟩
      have hkl : cross (x a - o) (x k - o) = 0 :=
        cs1_sr_cross hkr.symm (sub_ne_zero.2 (hx0 i)) (sub_ne_zero.2 (hx0 k)) hline
      rcases hOL k hk hkl with ⟨hsr, -⟩ | ⟨-, -, h5c, -⟩
      · left
        have hk'l : cross (x a - o) (x' k - o) = 0 :=
          cs1_sr_cross hsr (sub_ne_zero.2 (hx0 k)) (sub_ne_zero.2 (hx'0 k)) hkl
        exact ⟨k, hki, hsr.symm.trans hkr (fun h0 => absurd (sub_eq_zero.1 h0) (hx0 k)),
          hLsec k hks hk'l⟩
      · exfalso
        have h1 := hclo k hki hkr
        have h2 := h5c i (Ne.symm hki) hkr.symm
        linarith
    · right
      exact ⟨k, hF2s k hk⟩
  · -- uniqueness on the `w` side
    intro j k hj hk
    rcases hG j hj with hj1 | ⟨hjne, hnone, -⟩ <;> rcases hG k hk with hk1 | ⟨hkne, hnone', -⟩
    · exact huniq j k hj1 hk1
    · exact absurd hj1 (hnone' j)
    · exact absurd hk1 (hnone k)
    · by_contra hjk
      exact hkne ((hmv j hjne).1 k (Ne.symm hjk))
  · -- the angular bound on the `w` side
    intro j hj q hq
    have e : theta (cfgAt r (s + 1)) (antipode (cfgAt r (s + 1)) (x i)) q =
        theta S (antipode S (x i)) q := by
      unfold theta antipode
      rw [hc]
    rw [e]
    rcases hG j hj with h1 | ⟨-, -, hb⟩
    · exact hth j h1 q (hsh j hq)
    · exact hb q (hsh j hq)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
