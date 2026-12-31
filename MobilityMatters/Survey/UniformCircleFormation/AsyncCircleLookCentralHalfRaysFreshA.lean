module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChrfaTurnCross

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk ray clause, a fresh case-A Look keeps the ray clause

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 (halfDiskMoves, AsyncCircleAlgorithm.lean)
and Lemmas 5.3.4–5.3.6, pp. 59–63. Run-free geometry piece of task #2455
(`centralHalf_step_rays`, AsyncCircleLookCentralHalfInvStepRays.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk ray clause | `centralHalf_rays_fresh_caseA` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A vector on the ray of a vector on a line through the origin lies on that line. -/
private theorem chrfa_line_of_sameRay {v u w : P} (h : SameRay ℝ u w) (hu : u ≠ 0) (hw : w ≠ 0)
    (hz : cross v w = 0) : cross v u = 0 := by
  obtain ⟨r1, r2, h1, _, he⟩ := h.exists_pos hu hw
  have hc := congrArg (cross v) he
  rw [ch4_cross_smul_right, ch4_cross_smul_right, hz, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left h1.ne'

/-- Two vectors on one ray have inner products of the same sign with a fixed vector. -/
private theorem chrfa_inner_of_sameRay {z u w : P} (h : SameRay ℝ u w) (hu : u ≠ 0) (hw : w ≠ 0)
    (hpos : 0 < @inner ℝ P _ z u) : 0 < @inner ℝ P _ z w := by
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos hu hw
  have hc := congrArg (fun t => @inner ℝ P _ z t) he
  simp only [real_inner_smul_right] at hc
  have : 0 < r2 * @inner ℝ P _ z w := hc ▸ mul_pos h1 hpos
  exact pos_of_mul_pos_right this h2.le


/-- Ray clause for a fresh Half-disk Look in case A (all robots collinear, a principal ray with
fewer than three robots): the closest robot of the other ray either moves radially to its
anti-footprint (on its own ray), or turns sixty degrees to `SEC/3`; every point of the new segment
lies on the ray of `x k`, or on a ray that no other path meets. -/
theorem centralHalf_rays_fresh_caseA {n : ℕ} (hn : 5 ≤ n) {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hS : S = Finset.univ.image x) (hH : IsHalfDisk S) (hC : ¬ IsCentral S)
    (hR : 0 < radius S) (h3 : ∃ k, InSED3 S (x k))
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
    (k : Fin n) (hk : p k = {x k}) {v : P} (hv : IsPrincipalDir S v) (hA : HalfCaseA S v) {d : P}
    (hd : d ∈ halfDiskMoves S v (x k)) :
    ∀ q ∈ segment ℝ (x k) d, q ≠ center S ∧
      (SameRay ℝ (x k - center S) (q - center S) ∨
        (q = d ∧ ∃ e ∈ S, OnSEC S e ∧ cross (x a - center S) (e - center S) = 0 ∧
          cross (x a - center S) (x k - center S) ≠ 0 ∧ d = antiFoot S e ∧
          ∀ j, j ≠ k → x j ≠ e → theta S e (x k) ≤ theta S e (x j) ∧
            (theta S e (x j) = theta S e (x k) →
              dist (x k) (center S) ≤ dist (x j) (center S))) ∨
        ∀ j, j ≠ k → ∀ q' ∈ p j, ¬ SameRay ℝ (q - center S) (q' - center S)) := by
  classical
  have hxS (j : Fin n) : x j ∈ S := by
    rw [hS]
    exact Finset.mem_image_of_mem x (Finset.mem_univ j)
  dsimp only at hab
  obtain ⟨hanti, hpa, hpb, _, hpaths⟩ := hab
  set o := center S with ho
  have hne (j : Fin n) : x j - o ≠ 0 :=
    sub_ne_zero.mpr (havoid j (x j) (hmem j))
  have hdistinct {j l : Fin n} (hjl : j ≠ l) : x j ≠ x l := by
    intro he
    have hl : x j ∈ p l := by
      rw [he]
      exact hmem l
    exact Set.disjoint_left.mp (hD j l hjl) (hmem j) hl
  have hline (j : Fin n) : cross v (x j - o) = 0 := hA.1 (x j) (hxS j)
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨ta, hta⟩ := ch4_parallel hv0 (hline a)
  obtain ⟨tk, htk⟩ := ch4_parallel hv0 (hline k)
  have hline_a (j : Fin n) : cross (x a - o) (x j - o) = 0 := by
    rw [hta, ch4_cross_smul_left, hline j, mul_zero]
  have hline_k (j : Fin n) : cross (x k - o) (x j - o) = 0 := by
    rw [htk, ch4_cross_smul_left, hline j, mul_zero]
  simp only [halfDiskMoves, hA, ↓reduceIte] at hd
  obtain ⟨σ, _, _, hcl, hif⟩ := hd
  intro q hq
  split_ifs at hif with hin
  · -- Turn branch: sixty degrees to `SEC/3`.
    have hθ : InnerProductGeometry.angle (x k - o) (d - o) = Real.pi / 3 := hif.2
    have hiq := ch4_turn_seg_inner (hne k) hθ hq
    have hqo' : q - o ≠ 0 := by
      intro h
      rw [h, inner_zero_right] at hiq
      exact lt_irrefl _ hiq
    have hqo : q ≠ o := sub_ne_zero.mp hqo'
    refine ⟨hqo, ?_⟩
    by_cases hqk : q = x k
    · left
      rw [hqk]
    right
    right
    have hyoff : cross v (d - o) ≠ 0 := by
      intro hz
      apply dup_chrfa_turn_cross (hne k) hθ
      rw [htk, ch4_cross_smul_left, hz, mul_zero]
    have hqoff : cross v (q - o) ≠ 0 := by
      intro hz
      obtain ⟨t, _, _, ht⟩ := ch4_seg_combo (o := o) hq
      have hprod : t * cross v (d - o) = 0 := by
        simpa only [ht, chg_cross_add, ch4_cross_smul_right, hline k, mul_zero, zero_add]
          using hz
      have ht0 := (mul_eq_zero.mp hprod).resolve_right hyoff
      rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at ht
      exact hqk (sub_left_injective ht)
    have hiray : 0 < -σ * dot v (x k - o) := by
      have hm := hcl.1
      unfold rayPts at hm
      exact (Finset.mem_filter.mp hm).2.2
    intro j hjk q' hq'j hsr
    have hq'o : q' - o ≠ 0 := sub_ne_zero.mpr (havoid j q' hq'j)
    have hon (hz : cross v (q' - o) = 0) : False :=
      hqoff (chrfa_line_of_sameRay hsr hqo' hq'o hz)
    by_cases hsingle : p j = {x j}
    · rw [hsingle, Set.mem_singleton_iff] at hq'j
      subst hq'j
      exact hon (hline j)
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
        have ha : x a - o = -(x b - o) := hanti.2.2
        have hb : x b - o = -(x a - o) := by rw [ha, neg_neg]
        have ht' : x j - o = (-t) • (x b - o) := by
          rw [ht, hb, neg_smul, smul_neg, neg_neg]
        apply hco
        refine ⟨x b, hxS b, hdistinct hjb, ?_⟩
        rw [ht']
        exact ch4_sameRay_smul (x b - o) htn
    · have hfoot : antiFoot S (x j) - o =
          (radius S / 3 / dist (x j) o) • (x j - o) := by
        rw [ho]
        dsimp [antiFoot]
        abel
      have hz : cross v (antiFoot S (x j) - o) = 0 := by
        rw [hfoot, ch4_cross_smul_right, hline j, mul_zero]
      obtain ⟨t, _, _, ht⟩ :=
        ch4_seg_combo (o := o) (p := x j) (y := antiFoot S (x j)) (hsub hq'j)
      apply hon
      simp only [ht, chg_cross_add, ch4_cross_smul_right, hline j, hz, mul_zero, add_zero]
    · exact he.2.2.2.1 (hline_a j)
    · obtain ⟨t, ht⟩ := ch4_parallel (hne k) (hline_k j)
      by_cases htp : 0 < t
      · have hjray : x j ∈ rayPts S v (-σ) := by
          unfold rayPts
          refine Finset.mem_filter.mpr ⟨hxS j, hline j, ?_⟩
          rw [← ho, ht, ch4_dot_smul_right]
          calc
            0 < t * (-σ * dot v (x k - o)) := mul_pos htp hiray
            _ = -σ * (t * dot v (x k - o)) := by ring
        have hsame : SameRay ℝ (x k - o) (x j - o) := by
          rw [ht]
          exact (ch4_sameRay_smul (x k - o) htp).symm
        exact (not_lt_of_ge (hcl.2 (x j) hjray)) (hclosest k hjk.symm hsame)
      · have hθj : InnerProductGeometry.angle (x j - o) (z - o) = Real.pi / 3 := hθz
        have hjq := ch4_turn_seg_inner (hne j) hθj (hsub hq'j)
        have hkq' := chrfa_inner_of_sameRay hsr hqo' hq'o hiq
        rw [ht, real_inner_smul_left] at hjq
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt htp) hkq'.le)) hjq
  · -- Radial branch: to the anti-footprint, on the ray of `x k`.
    subst hif
    have hfoot : antiFoot S (x k) - o =
        (radius S / 3 / dist (x k) o) • (x k - o) := by
      rw [ho]
      dsimp [antiFoot]
      abel
    have hc : 0 < radius S / 3 / dist (x k) o := by
      have hdk : 0 < dist (x k) o := dist_pos.mpr (sub_ne_zero.mp (hne k))
      positivity
    obtain ⟨t, ht0, ht1, ht⟩ := ch4_seg_combo (o := o) hq
    rw [hfoot, smul_smul, ← add_smul] at ht
    have hm : 0 < 1 - t + t * (radius S / 3 / dist (x k) o) := by
      rcases lt_or_eq_of_le ht1 with h | h
      · have : 0 < 1 - t := sub_pos.mpr h
        nlinarith [mul_nonneg ht0 hc.le]
      · subst h
        linarith
    refine ⟨?_, Or.inl ?_⟩
    · intro hqo
      have h0 : q - o = 0 := sub_eq_zero.mpr hqo
      rw [ht] at h0
      exact smul_ne_zero hm.ne' (hne k) h0
    · rw [ht]
      exact (ch4_sameRay_smul (x k - o) hm).symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
