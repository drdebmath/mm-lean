module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 3)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

A class-3 robot (a radial transfer on the anchor line towards its anti-footprint) after one
non-fresh event: either its path has shrunk to its position (class 1), or it is still in
class 3, with the same anti-footprint, still closest on its ray. The other robot that may have
moved cannot overtake it on its ray: a co-radial mover would pass through it (disjoint paths),
and a case-B mover reaching its anti-footprint would contradict the angular minimality of
case B, unless the robot is an anchor (whose path is a singleton).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class3` | PROVED |
| helper | `c3s_antiFoot_ray`, `c3s_seg_sub`, `c3s_between`, `c3s_line_sec` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The anti-footprint of a point other than the centre is on its ray. -/
theorem c3s_antiFoot_ray {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    0 < radius S / 3 / dist x (center S) ∧
      antiFoot S x - center S = (radius S / 3 / dist x (center S)) • (x - center S) := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  exact ⟨by positivity, by rw [antiFoot, add_sub_cancel_left]⟩

/-- A segment from an end to a point of a segment lies in it. -/
theorem c3s_seg_sub {p q y z : P} (hq : q ∈ segment ℝ p y) (hz : z ∈ segment ℝ p q) :
    z ∈ segment ℝ p y :=
  (convex_segment p y).segment_subset (left_mem_segment ℝ p y) hq hz

/-- On one ray from `o`, a point `m` between `p` (not farther) and `q` (strictly farther) is on
the segment `[q, p]`. -/
theorem c3s_between {o p q m : P} (hp : SameRay ℝ (p - o) (m - o))
    (hq : SameRay ℝ (q - o) (m - o)) (hm : m ≠ o) (h1 : dist p o ≤ dist m o)
    (h2 : dist m o < dist q o) : m ∈ segment ℝ q p := by
  rw [dist_eq_norm, dist_eq_norm] at h1 h2
  have hg : 0 < ‖m - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hm)
  have hpu : p - o = (‖p - o‖ / ‖m - o‖) • (m - o) := by
    have h := hp.norm_smul_eq
    rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
  have hqu : q - o = (‖q - o‖ / ‖m - o‖) • (m - o) := by
    have h := hq.norm_smul_eq
    rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
  set P' := ‖p - o‖
  set Q := ‖q - o‖
  set g := ‖m - o‖
  have hQP : 0 < Q - P' := by linarith
  rw [segment_eq_image']
  refine ⟨(Q - g) / (Q - P'), ⟨div_nonneg (by linarith) hQP.le, (div_le_one hQP).2 (by linarith)⟩, ?_⟩
  have e1 : q + ((Q - g) / (Q - P')) • (p - q) - o =
      (q - o) + ((Q - g) / (Q - P')) • ((p - o) - (q - o)) := by
    rw [sub_sub_sub_cancel_right]; abel
  have e2 : q + ((Q - g) / (Q - P')) • (p - q) - o = m - o := by
    rw [e1, hpu, hqu, ← sub_smul, smul_smul, ← add_smul]
    conv_rhs => rw [← one_smul ℝ (m - o)]
    congr 1
    field_simp
    ring
  exact sub_left_injective e2

/-- A point of `SEC` on the line through two antipodal points of `SEC` is one of them. -/
theorem c3s_line_sec {S : Finset P} (hR : 0 < radius S) {xa xb z : P} (hab : Antipodal S xa xb)
    (hz : cross (xa - center S) (z - center S) = 0) (hzS : OnSEC S z) : z = xa ∨ z = xb := by
  obtain ⟨ha, -, hneg⟩ := hab
  have hv : xa - center S ≠ 0 := by
    intro h; rw [OnSEC, dist_eq_norm, h, norm_zero] at ha; linarith
  set v := xa - center S
  set w := z - center S
  have hvv : dot v v = radius S ^ 2 := by rw [← chg_dist_sq_dot, ha]
  have hww : dot w w = radius S ^ 2 := by rw [← chg_dist_sq_dot, hzS]
  have hlag : dot v w ^ 2 + cross v w ^ 2 = dot v v * dot w w := by
    simp only [dot, cross]; ring
  rw [hz, hvv, hww] at hlag
  have hf : (dot v w - dot v v) * (dot v w + dot v v) = 0 := by rw [hvv]; nlinarith
  have hcvv : cross v v = 0 := by simp only [cross]; ring
  rcases mul_eq_zero.1 hf with h | h
  · left
    have h0 : w - v = 0 := by
      apply chg_zero_of hv
      · have := chg_cross_add v w (-v)
        rw [← sub_eq_add_neg] at this
        rw [this, show (-v) = (-1 : ℝ) • v by simp, ch4_cross_smul_right, hz, hcvv]; ring
      · have := chg_dot_add v w (-v)
        rw [← sub_eq_add_neg] at this
        rw [this, show (-v) = (-1 : ℝ) • v by simp]
        simp only [dot, PiLp.smul_apply, smul_eq_mul] at h ⊢; linarith
    exact sub_left_injective (sub_eq_zero.1 h0)
  · right
    have h0 : w + v = 0 := by
      apply chg_zero_of hv
      · rw [chg_cross_add, hz, hcvv]; ring
      · rw [chg_dot_add]; linarith
    have : w = xb - center S := by rw [eq_neg_of_add_eq_zero_left h0, hneg, neg_neg]
    exact sub_left_injective this

/-- A robot of class 3 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class3 {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
      (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o)) :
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
  dsimp only at hab hi hfr ⊢
  obtain ⟨hc, hR, hxa, -, hpa, hpb, -⟩ := hfr
  obtain ⟨-, -, -, hR0, -, -, -, hno, -⟩ := hinv
  obtain ⟨hAnt, -, -, hray, -⟩ := hab
  obtain ⟨hil, hiS, hip, hicl⟩ := hi
  have hsub : path (s + 1) i ⊆ path s i := laws.shrink s i hnf
  refine ⟨?_, fun q hq => by rw [hc]; exact hno i q (hsub hq)⟩
  by_cases hsing : path (s + 1) i = {r.posAt (s + 1) i}
  · exact Or.inl hsing
  right; right; left
  -- notation
  set o := center (cfgAt r s) with ho
  set R := radius (cfgAt r s) with hRdef
  set x := r.posAt s with hxdef
  set x' := r.posAt (s + 1) with hx'def
  have hdi : R / 3 < dist (x i) o := not_le.1 hiS
  have hxo : x i ≠ o := by
    intro h; rw [h, dist_self] at hdi; linarith
  have hD0 : 0 < dist (x i) o := dist_pos.2 hxo
  obtain ⟨hcF0, hF⟩ := c3s_antiFoot_ray hR0 hxo
  set F := antiFoot (cfgAt r s) (x i) with hFdef
  set cF := R / 3 / dist (x i) o with hcFdef
  have hcF1 : cF < 1 := by rw [hcFdef, div_lt_one hD0]; linarith
  have hx'mem : x' i ∈ path s i := hsub (laws.pos_mem _ _)
  obtain ⟨t, ht0, ht1, hxt⟩ := chg_seg_param (hip hx'mem)
  set lam := 1 - t + t * cF with hlamdef
  have hlam : x' i - o = lam • (x i - o) := by
    have e : x' i - o = (x' i - x i) + (x i - o) := by abel
    rw [e, hxt, show F - x i = (F - o) - (x i - o) by abel, hF]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlam0 : 0 < lam := by nlinarith
  have hlam1 : lam ≤ 1 := by nlinarith
  have hdist' : dist (x' i) o = lam * dist (x i) o := by
    rw [dist_eq_norm, hlam, norm_smul, Real.norm_of_nonneg hlam0.le, ← dist_eq_norm]
  have hx'o : x' i - o ≠ 0 := by rw [hlam]; exact smul_ne_zero hlam0.ne' (sub_ne_zero.2 hxo)
  -- the anti-footprint is unchanged
  have hF' : antiFoot (cfgAt r (s + 1)) (x' i) = F := by
    rw [hFdef, antiFoot, antiFoot, hc, hR, hdist', hlam, smul_smul]
    congr 2
    rw [← hRdef, ← ho]
    field_simp
  -- the residual path runs from the new position to `F`
  have hpath' : path (s + 1) i ⊆ segment ℝ (x' i) F := by
    rcases chg_step r s i with heq | hidle | ⟨y, hy, hyseg⟩
    · rw [show x' i = x i from heq]; exact hsub.trans hip
    · exact absurd (laws.idle _ _ hidle) hsing
    · have hpy := laws.moving _ _ _ hy
      have hyin : y ∈ segment ℝ (x i) F :=
        hip (hsub (by rw [hpy]; exact right_mem_segment _ _ _))
      rw [hpy]
      apply (convex_segment _ _).segment_subset (left_mem_segment _ _ _)
      exact mem_segment_iff_wbtw.2 (Wbtw.trans_left_right (mem_segment_iff_wbtw.1 hyin)
        (mem_segment_iff_wbtw.1 hyseg))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxa, hc, hlam, ch4_cross_smul_right, hil, mul_zero]
  · intro h
    unfold InSED3 at h
    rw [hc, hR, hdist'] at h
    have hle : lam * dist (x i) o ≤ cF * dist (x i) o := by
      rw [hcFdef, div_mul_cancel₀ _ hD0.ne']; exact h
    have hlc : lam ≤ cF := le_of_mul_le_mul_right hle hD0
    have ht : t = 1 := by nlinarith
    have hxF : x' i = F := by
      rw [ht, one_smul] at hxt; exact sub_left_injective hxt
    apply hsing
    apply Set.Subset.antisymm
    · intro q hq
      have := hpath' hq
      rw [← hxF, segment_same] at this
      exact this
    · exact Set.singleton_subset_iff.2 (laws.pos_mem _ _)
  · rw [hF']; exact hpath'
  · intro k hk hkr
    rw [hc] at hkr ⊢
    by_cases hkm : x' k = x k
    · rw [hkm] at hkr ⊢
      have hki : SameRay ℝ (x k - o) (x i - o) := by
        rw [hlam] at hkr
        exact hkr.trans (SameRay.sameRay_pos_smul_right (x i - o) hlam0).symm
          (fun h => absurd h (by rw [← hlam]; exact hx'o))
      have hlt := hicl k hk hki
      rw [hdist']
      nlinarith
    · have hii : x' i = x i := hE.1 k i hk hkm
      rw [hii] at hkr ⊢
      obtain ⟨y, hy, hyseg⟩ := hE.2.2 k hkm
      have hpk : path s k = segment ℝ (x k) y := laws.moving _ _ _ hy
      have hx'k : x' k ∈ path s k := by rw [hpk]; exact hyseg
      have hk'o : x' k ≠ o := hno k _ hx'k
      rcases (hray i k (Ne.symm hk) (x i) (laws.pos_mem s i) (x' k) hx'k hkr.symm).2 with
        hsr | ⟨e, hB, he⟩
      · have hki : SameRay ℝ (x k - o) (x i - o) :=
          hsr.trans hkr (fun h => absurd (sub_eq_zero.1 h) hk'o)
        have hlt := hicl k hk hki
        by_contra hle
        rw [not_lt] at hle
        have hmem : x i ∈ segment ℝ (x k) (x' k) := c3s_between hkr hki hxo hle hlt
        have hin : x i ∈ path s k := by
          rw [hpk]; exact c3s_seg_sub hyseg hmem
        exact Set.disjoint_left.1 (hD s le_rfl (Nat.le_succ s) i k (Ne.symm hk))
          (laws.pos_mem s i) hin
      · exfalso
        obtain ⟨-, heS, hel, hkl, -, hmin⟩ := hB
        have he0 : e ≠ o := by
          intro h; rw [OnSEC, h, dist_self] at heS; linarith
        have hxie : x i ≠ e := by
          intro h
          have hOn : OnSEC (cfgAt r s) (x i) := h ▸ heS
          rcases c3s_line_sec hR0 hAnt hil hOn with h1 | h1
          · have hia : i = a := by
              by_contra hne
              exact Set.disjoint_left.1 (hD s le_rfl (Nat.le_succ s) i a hne)
                (laws.pos_mem s i) (by rw [show r.posAt s i = r.posAt s a from h1]; exact laws.pos_mem s a)
            exact hsing (hia ▸ hpa)
          · have hib : i = b := by
              by_contra hne
              exact Set.disjoint_left.1 (hD s le_rfl (Nat.le_succ s) i b hne)
                (laws.pos_mem s i) (by rw [show r.posAt s i = r.posAt s b from h1]; exact laws.pos_mem s b)
            exact hsing (hib ▸ hpb)
        have hm := (hmin i (Ne.symm hk) hxie).1
        obtain ⟨hcE0, hE'⟩ := c3s_antiFoot_ray hR0 he0
        have hei : SameRay ℝ (e - o) (x i - o) := by
          rw [he, hE'] at hkr
          exact (SameRay.sameRay_pos_smul_right (e - o) hcE0).trans hkr
            (fun h => absurd h (smul_ne_zero hcE0.ne' (sub_ne_zero.2 he0)))
        have h0 : theta (cfgAt r s) e (x i) = 0 := by
          unfold theta EuclideanGeometry.angle
          obtain ⟨c, hc0, hce⟩ := hei.exists_pos_left (sub_ne_zero.2 he0) (sub_ne_zero.2 hxo)
          exact InnerProductGeometry.angle_eq_zero_iff.2
            ⟨by simpa [vsub_eq_sub] using sub_ne_zero.2 he0, c, hc0,
              by simpa [vsub_eq_sub] using hce.symm⟩
        have hk0 : theta (cfgAt r s) e (x k) = 0 :=
          le_antisymm (h0 ▸ hm) (EuclideanGeometry.angle_nonneg _ _ _)
        unfold theta EuclideanGeometry.angle at hk0
        obtain ⟨-, c, -, hce⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hk0
        have hce' : x k - o = c • (e - o) := by simpa [vsub_eq_sub] using hce
        apply hkl
        rw [show x k - center (cfgAt r s) = c • (e - o) from hce', ch4_cross_smul_right,
          show cross (x a - o) (e - o) = 0 from hel, mul_zero]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
