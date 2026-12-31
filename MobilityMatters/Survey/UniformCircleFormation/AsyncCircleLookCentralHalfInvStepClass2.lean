module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupC2sPhaseMoving

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 2)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class2` | PROVED |
| (helper) strict convexity of a disk | `c2s_int` | PROVED |
| (helper) a *Move* keeps its target (`Shared/DupC2sPhaseMoving`) | `c2s_phase_moving` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point of `segment(x, y)` other than `y`, with `x` strictly inside a disk and `y` in its
closure, is strictly inside the disk. -/
theorem c2s_int {c x y z : P} {ρ : ℝ} (hx : dist x c < ρ) (hy : dist y c ≤ ρ)
    (hz : z ∈ segment ℝ x y) (hzy : z ≠ y) : dist z c < ρ := by
  obtain ⟨a, ha0, ha1, hza⟩ := chg_seg_param hz
  have ha : a < 1 := by
    rcases lt_or_eq_of_le ha1 with h | h
    · exact h
    · subst h
      exact absurd (by simpa using hza) hzy
  have hzc : z - c = (1 - a) • (x - c) + a • (y - c) := by
    have : z - c = (z - x) + (x - c) := by abel
    rw [this, hza]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [dist_eq_norm] at hx hy ⊢
  rw [hzc]
  calc ‖(1 - a) • (x - c) + a • (y - c)‖ ≤ ‖(1 - a) • (x - c)‖ + ‖a • (y - c)‖ := norm_add_le _ _
    _ = (1 - a) * ‖x - c‖ + a * ‖y - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0]
    _ < ρ := by nlinarith

/-- A robot of class 2 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. The event is not a fresh Look of `i` (that case is class 1). -/
theorem centralHalf_step_class2 {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
      (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q})) :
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
  obtain ⟨-, -, -, hray, -⟩ := hab
  obtain ⟨hnco, hint, hsed⟩ := hi
  set o := center (cfgAt r s) with ho
  have hsub : path (s + 1) i ⊆ path s i := laws.shrink s i hnf
  have hmem : r.posAt (s + 1) i ∈ path (s + 1) i := laws.pos_mem (s + 1) i
  -- every robot's new position lies on its old path
  have hmemk : ∀ k, r.posAt (s + 1) k ∈ path s k := by
    intro k
    by_cases hk : r.ev s = .look k ∧ (r.state s).phase k = .idle
    · rw [(laws.fresh s k hk.2 hk.1).1]
      exact laws.pos_mem s k
    · exact laws.shrink s k hk (laws.pos_mem (s + 1) k)
  have hkey : path (s + 1) i = {r.posAt (s + 1) i} ∨
      dist (r.posAt (s + 1) i) o < radius (cfgAt r s) / 3 := by
    by_cases hx : r.posAt (s + 1) i = r.posAt s i
    · right
      rw [hx]
      exact hint
    · obtain ⟨y, hy, -⟩ := hE.2.2 i hx
      have hps : path s i = segment ℝ (r.posAt s i) y := laws.moving s i y hy
      rcases c2s_phase_moving r s i y hy with h1 | h1
      · exact Or.inl (laws.idle (s + 1) i h1)
      · have hps' : path (s + 1) i = segment ℝ (r.posAt (s + 1) i) y :=
          laws.moving (s + 1) i y h1
        by_cases hxy : r.posAt (s + 1) i = y
        · left
          rw [hps', hxy, segment_same]
        · right
          have hyin : y ∈ path s i := by rw [hps]; exact right_mem_segment ℝ _ _
          have hxin : r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y := by
            rw [← hps]; exact hsub hmem
          exact c2s_int hint (hsed hyin) hxin hxy
  have hne : ∀ q ∈ path (s + 1) i, q ≠ center (cfgAt r (s + 1)) := by
    intro q hq
    rw [hc]
    exact hno i q (hsub hq)
  refine ⟨?_, hne⟩
  rcases hkey with h1 | hint'
  · exact Or.inl h1
  refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
  · rintro ⟨z, hz, hzne, hzray⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hc] at hzray
    have hik : i ≠ k := by
      rintro rfl
      exact hzne rfl
    obtain ⟨hA, hB⟩ := hray i k hik _ (hmemk i) _ (hmemk k) hzray
    have hxi0 : r.posAt (s + 1) i - o ≠ 0 := sub_ne_zero.mpr (hno i _ (hmemk i))
    have hxk0 : r.posAt (s + 1) k - o ≠ 0 := sub_ne_zero.mpr (hno k _ (hmemk k))
    have hiray : SameRay ℝ (r.posAt s i - o) (r.posAt (s + 1) i - o) := by
      rcases hA with h | ⟨e, ⟨-, heOn, -⟩, he⟩
      · exact h
      · exfalso
        have hd : dist e o = radius (cfgAt r s) := heOn
        have : dist (r.posAt (s + 1) i) o = radius (cfgAt r s) / 3 := by
          rw [he, antiFoot, ← ho, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (by rw [hd]; positivity), ← dist_eq_norm, hd]
          field_simp
        linarith
    have h1 : SameRay ℝ (r.posAt s i - o) (r.posAt (s + 1) k - o) :=
      hiray.trans hzray (fun h => absurd h hxi0)
    rcases hB with h | ⟨e, he, he'⟩
    · have h2 : SameRay ℝ (r.posAt s i - o) (r.posAt s k - o) :=
        h1.trans h.symm (fun h => absurd h hxk0)
      refine hnco ⟨r.posAt s k, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, h2⟩
      intro hEq
      exact Set.disjoint_left.mp (hD s le_rfl (by omega) i k hik) (laws.pos_mem s i)
        (hEq ▸ laws.pos_mem s k)
    · obtain ⟨heS, heOn, -⟩ := he
      refine hnco ⟨e, heS, ?_, ?_⟩
      · rintro rfl
        unfold OnSEC at heOn
        unfold InInt3 at hint
        rw [← ho] at heOn
        linarith
      · have hd : dist e o = radius (cfgAt r s) := heOn
        have hpos : 0 < radius (cfgAt r s) / 3 / dist e o := by rw [hd]; positivity
        have hk' : SameRay ℝ (r.posAt (s + 1) k - o) (e - o) := by
          rw [he', antiFoot, ← ho, add_sub_cancel_left]
          exact SameRay.sameRay_pos_smul_left _ hpos
        exact h1.trans hk' (fun h => absurd h hxk0)
  · show dist _ _ < _
    rw [hc, hrad]
    exact hint'
  · intro q hq
    show dist _ _ ≤ _
    rw [hc, hrad]
    exact hsed (hsub hq)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
