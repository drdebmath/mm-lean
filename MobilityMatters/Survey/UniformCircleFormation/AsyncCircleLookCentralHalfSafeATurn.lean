module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChrfaTurnCross

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix, a safe fresh Look (case-A turn is safe)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemma 5.3.6, pp. 61–63.
Piece of task #2416 (`centralHalf_inv_safe_core`), one case of `halfDiskMoves`.

| Source | Lean name | Status |
| --- | --- | --- |
| Procedure Half-disk, case A and Lemma 5.3.6 | `centralHalf_safe_caseA_turn` | PROVED (CONDITIONAL: `CentralHalfInvCore` and disjoint current paths) |

The conclusion covers the full fresh segment and each current path at one Look.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A fresh case-A turn (all robots on the principal line, `x i` closest on the dense ray and in `SED/3`, sixty-degree turn to `y` on `SEC/3`) meets no other path. -/
theorem centralHalf_safe_caseA_turn {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s)
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v) {i : Fin n}
    (hA : HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcard : (rayPts (cfgAt r s) v σ).card < 3)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v (-σ)) (r.posAt s i))
    (hin : InSED3 (cfgAt r s) (r.posAt s i)) {y : P}
    (hy : y ∈ turnPts (cfgAt r s) (r.posAt s i) (Real.pi / 3)) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) y) (path s j) := by
  classical
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  unfold CentralHalfInvCore at hinv
  obtain ⟨_, _, _, _, _, _, _, hno, a, b, hab, hpa, hpb, _, hpaths⟩ := hinv
  have hxS (k : Fin n) : x k ∈ S := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hne (k : Fin n) : x k - o ≠ 0 :=
    sub_ne_zero.mpr (hno k (x k) (hmem k))
  have hdistinct {k l : Fin n} (hkl : k ≠ l) : x k ≠ x l := by
    intro he
    have hl : x k ∈ path s l := by
      rw [he]
      exact hmem l
    exact Set.disjoint_left.mp (hD k l hkl) (hmem k) hl
  have hline (k : Fin n) : cross v (x k - o) = 0 := hA.1 (x k) (hxS k)
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨ta, hta⟩ := ch4_parallel hv0 (hline a)
  obtain ⟨ti, hti⟩ := ch4_parallel hv0 (hline i)
  have hline_a (k : Fin n) : cross (x a - o) (x k - o) = 0 := by
    rw [hta, ch4_cross_smul_left, hline k, mul_zero]
  have hline_i (k : Fin n) : cross (x i - o) (x k - o) = 0 := by
    rw [hti, ch4_cross_smul_left, hline k, mul_zero]
  have hθ : InnerProductGeometry.angle (x i - o) (y - o) = Real.pi / 3 := hy.2
  have hyoff : cross v (y - o) ≠ 0 := by
    intro hz
    apply dup_chrfa_turn_cross (hne i) hθ
    rw [hti, ch4_cross_smul_left, hz, mul_zero]
  -- A fresh turn leaves the principal line immediately.
  have hline_hit {q : P} (hq : q ∈ segment ℝ (x i) y)
      (hz : cross v (q - o) = 0) : q = x i := by
    obtain ⟨t, _, _, ht⟩ := ch4_seg_combo (o := o) hq
    have hprod : t * cross v (y - o) = 0 := by
      simpa only [ht, chg_cross_add, ch4_cross_smul_right, hline i, mul_zero, zero_add]
        using hz
    have ht0 := (mul_eq_zero.mp hprod).resolve_right hyoff
    rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at ht
    exact sub_left_injective ht
  have hcl' : ClosestIn S (rayPts S v (-σ)) (x i) := hcl
  have hiray : 0 < -σ * dot v (x i - o) := by
    have hm := hcl'.1
    unfold rayPts at hm
    exact (Finset.mem_filter.mp hm).2.2
  intro j hji
  refine Set.disjoint_left.mpr ?_
  intro q hq hqj
  have hcollision (hz : cross v (q - o) = 0) : False := by
    have hqi : q ∈ path s i := by
      rw [hline_hit hq hz]
      exact hmem i
    exact Set.disjoint_left.mp (hD i j hji.symm) hqi hqj
  by_cases hsingle : path s j = {x j}
  · have he : q = x j := by
      simpa only [hsingle, Set.mem_singleton_iff] using hqj
    apply hcollision
    rw [he]
    exact hline j
  have hja : j ≠ a := by
    intro he
    subst j
    exact hsingle hpa
  have hjb : j ≠ b := by
    intro he
    subst j
    exact hsingle hpb
  rcases hpaths j with h | ⟨hco, _, _⟩ | ⟨_, _, hsub, _⟩ | ⟨e, he⟩ |
    ⟨_, _, hclosest, _, z, _, hθz, hsub, _⟩
  · exact hsingle h
  · obtain ⟨t, ht⟩ := ch4_parallel (hne a) (hline_a j)
    by_cases htp : 0 < t
    · apply hco
      refine ⟨x a, hxS a, hdistinct hja, ?_⟩
      rw [ht]
      exact ch4_sameRay_smul (x a - o) htp
    · have ht0 : t ≠ 0 := by
        intro he
        exact hne j (by simpa only [he, zero_smul] using ht)
      have htn : 0 < -t := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt htp) ht0)
      have ha : x a - o = -(x b - o) := hab.2.2
      have hb : x b - o = -(x a - o) := by rw [ha, neg_neg]
      have ht' : x j - o = (-t) • (x b - o) := by
        rw [ht, hb, neg_smul, smul_neg, neg_neg]
      apply hco
      refine ⟨x b, hxS b, hdistinct hjb, ?_⟩
      rw [ht']
      exact ch4_sameRay_smul (x b - o) htn
  · have hfoot : antiFoot S (x j) - o =
        (radius S / 3 / dist (x j) o) • (x j - o) := by
      dsimp [antiFoot, o]
      abel
    have hz : cross v (antiFoot S (x j) - o) = 0 := by
      rw [hfoot, ch4_cross_smul_right, hline j, mul_zero]
    obtain ⟨t, _, _, ht⟩ :=
      ch4_seg_combo (o := o) (p := x j) (y := antiFoot S (x j)) (hsub hqj)
    apply hcollision
    simp only [ht, chg_cross_add, ch4_cross_smul_right, hline j, hz, mul_zero, add_zero]
  · exact he.2.2.2.1 (hline_a j)
  · obtain ⟨t, ht⟩ := ch4_parallel (hne i) (hline_i j)
    by_cases htp : 0 < t
    · have hjray : x j ∈ rayPts S v (-σ) := by
        unfold rayPts
        refine Finset.mem_filter.mpr ⟨hxS j, hline j, ?_⟩
        change 0 < -σ * dot v (x j - o)
        rw [ht, ch4_dot_smul_right]
        calc
          0 < t * (-σ * dot v (x i - o)) := mul_pos htp hiray
          _ = -σ * (t * dot v (x i - o)) := by ring
      have hsame : SameRay ℝ (x i - o) (x j - o) := by
        rw [ht]
        exact (ch4_sameRay_smul (x i - o) htp).symm
      exact (not_lt_of_ge (hcl'.2 (x j) hjray)) (hclosest i hji.symm hsame)
    · -- The pending turn lies in the half-plane facing the opposite ray.
      have hiq := ch4_turn_seg_inner (hne i) hθ hq
      have hθj : InnerProductGeometry.angle (x j - o) (z - o) = Real.pi / 3 := hθz
      have hjq := ch4_turn_seg_inner (hne j) hθj (hsub hqj)
      rw [ht, real_inner_smul_left] at hjq
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt htp) hiq.le)) hjq

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
