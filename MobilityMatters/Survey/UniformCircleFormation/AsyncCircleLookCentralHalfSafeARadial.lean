module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChsfRadialParameter

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix, a safe fresh Look (case-A radial transfer is safe)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.5, pp. 59–63.
Piece of task #2416 (`centralHalf_inv_safe_core`), one case of `halfDiskMoves`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.5, collision freedom | `centralHalf_safe_caseA_radial` | PROVED (CONDITIONAL: `CentralHalfInvCore` and disjoint current paths) |

The conclusion covers the full fresh segment `segment(x i, antiFoot (x i))` and each current path at
one Look. Helpers are local copies (prefix `chsar_`) of those of the sibling case-A turn file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point of `segment(x, o + c • (x - o))` with `0 < c` is a positive multiple of `x - o`,
at most `x - o` itself when `c ≤ 1`. -/
private theorem chsar_radial_param {o x q : P} {c : ℝ} (hc : 0 < c)
    (hq : q ∈ segment ℝ x (o + c • (x - o))) :
    ∃ μ : ℝ, 0 < μ ∧ (c ≤ 1 → μ ≤ 1) ∧ q - o = μ • (x - o) :=
  ucf_radial_segment_param hc hq

set_option linter.unusedVariables false in
/-- A fresh case-A radial transfer (all robots on the principal line, `x i` closest on the dense ray and outside `SED/3`, to `antiFoot (x i)`) meets no other path. -/
theorem centralHalf_safe_caseA_radial {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s)
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v) {i : Fin n}
    (hA : HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcard : (rayPts (cfgAt r s) v σ).card < 3)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v (-σ)) (r.posAt s i))
    (hout : ¬ InSED3 (cfgAt r s) (r.posAt s i)) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) (r.posAt s i))) (path s j) := by
  classical
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  unfold CentralHalfInvCore at hinv
  obtain ⟨_, _, _, hR, _, _, _, hno, a, b, hab, hpa, hpb, _, hpaths⟩ := hinv
  have hxS (k : Fin n) : x k ∈ S := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hne (k : Fin n) : x k - o ≠ 0 :=
    sub_ne_zero.mpr (hno k (x k) (hmem k))
  have hdpos (k : Fin n) : 0 < dist (x k) o :=
    dist_pos.mpr (hno k (x k) (hmem k))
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
  -- Points of a radial transfer segment are positive multiples of the start.
  have hrad (k : Fin n) {q : P} (hq : q ∈ segment ℝ (x k) (antiFoot S (x k))) :
      ∃ μ : ℝ, 0 < μ ∧ (¬ InSED3 S (x k) → μ ≤ 1) ∧ q - o = μ • (x k - o) := by
    have hc : 0 < radius S / 3 / dist (x k) o :=
      div_pos (div_pos hR (by norm_num)) (hdpos k)
    obtain ⟨μ, hμ, hμ1, hqμ⟩ := chsar_radial_param (o := o) hc hq
    refine ⟨μ, hμ, fun hk => hμ1 ?_, hqμ⟩
    rw [div_le_one (hdpos k)]
    exact le_of_lt (not_le.mp hk)
  have hcl' : ClosestIn S (rayPts S v (-σ)) (x i) := hcl
  have hiray : 0 < -σ * dot v (x i - o) := by
    have hm := hcl'.1
    unfold rayPts at hm
    exact (Finset.mem_filter.mp hm).2.2
  -- A robot on the ray of `x i` (a positive multiple) is in the dense ray set.
  have hjray {j : Fin n} {t : ℝ} (htp : 0 < t) (ht : x j - o = t • (x i - o)) :
      x j ∈ rayPts S v (-σ) := by
    unfold rayPts
    refine Finset.mem_filter.mpr ⟨hxS j, hline j, ?_⟩
    change 0 < -σ * dot v (x j - o)
    rw [ht, ch4_dot_smul_right]
    calc
      0 < t * (-σ * dot v (x i - o)) := mul_pos htp hiray
      _ = -σ * (t * dot v (x i - o)) := by ring
  intro j hji
  refine Set.disjoint_left.mpr ?_
  intro q hq hqj
  obtain ⟨μ, hμ, hμ1, hqμ⟩ := hrad i hq
  have hμle : μ ≤ 1 := hμ1 hout
  have hqi_ne : q ≠ x i := by
    intro he
    rw [he] at hqj
    exact Set.disjoint_left.mp (hD i j hji.symm) (hmem i) hqj
  by_cases hsingle : path s j = {x j}
  · have he : q = x j := by
      simpa only [hsingle, Set.mem_singleton_iff] using hqj
    have hxj : x j - o = μ • (x i - o) := by rw [← he]; exact hqμ
    have hle := hcl'.2 (x j) (hjray hμ hxj)
    have hnj : dist (x j) o = μ * dist (x i) o := by
      rw [dist_eq_norm, dist_eq_norm, hxj, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    have hdi := hdpos i
    have hμ1' : μ = 1 := by
      change dist (x i) o ≤ dist (x j) o at hle
      rw [hnj] at hle
      nlinarith
    apply hqi_ne
    rw [hμ1', one_smul] at hqμ
    exact sub_left_injective hqμ
  have hja : j ≠ a := by
    intro he
    subst j
    exact hsingle hpa
  have hjb : j ≠ b := by
    intro he
    subst j
    exact hsingle hpb
  obtain ⟨t, ht⟩ := ch4_parallel (hne i) (hline_i j)
  rcases hpaths j with h | ⟨hco, _, _⟩ | ⟨_, _, hsub, hjcl⟩ | ⟨e, he⟩ |
    ⟨_, _, hclosest, _, z, _, hθz, hsub, _⟩
  · exact hsingle h
  · obtain ⟨t', ht'⟩ := ch4_parallel (hne a) (hline_a j)
    by_cases htp : 0 < t'
    · apply hco
      refine ⟨x a, hxS a, hdistinct hja, ?_⟩
      rw [ht']
      exact ch4_sameRay_smul (x a - o) htp
    · have ht0 : t' ≠ 0 := by
        intro he
        exact hne j (by simpa only [he, zero_smul] using ht')
      have htn : 0 < -t' := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt htp) ht0)
      have ha : x a - o = -(x b - o) := hab.2.2
      have hb : x b - o = -(x a - o) := by rw [ha, neg_neg]
      have ht'' : x j - o = (-t') • (x b - o) := by
        rw [ht', hb, neg_smul, smul_neg, neg_neg]
      apply hco
      refine ⟨x b, hxS b, hdistinct hjb, ?_⟩
      rw [ht'']
      exact ch4_sameRay_smul (x b - o) htn
  · obtain ⟨μ', hμ', _, hqμ'⟩ := hrad j (hsub hqj)
    have hμt : μ = μ' * t := by
      apply smul_left_injective ℝ (hne i)
      change μ • (x i - o) = (μ' * t) • (x i - o)
      rw [← hqμ, hqμ', ht, smul_smul]
    have htp : 0 < t := by
      by_contra hneg
      have hneg' := not_lt.mp hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ'.le hneg']
    have hsame : SameRay ℝ (x i - o) (x j - o) := by
      rw [ht]
      exact (ch4_sameRay_smul (x i - o) htp).symm
    exact (not_lt_of_ge (hcl'.2 (x j) (hjray htp ht))) (hjcl i hji.symm hsame)
  · exact he.2.2.2.1 (hline_a j)
  · by_cases htp : 0 < t
    · have hsame : SameRay ℝ (x i - o) (x j - o) := by
        rw [ht]
        exact (ch4_sameRay_smul (x i - o) htp).symm
      exact (not_lt_of_ge (hcl'.2 (x j) (hjray htp ht))) (hclosest i hji.symm hsame)
    · -- The pending turn of `x j` (on the opposite ray) stays in the half-plane facing away from `x i`.
      have hθj : InnerProductGeometry.angle (x j - o) (z - o) = Real.pi / 3 := hθz
      have hjq := ch4_turn_seg_inner (hne j) hθj (hsub hqj)
      rw [ht, hqμ, real_inner_smul_left, real_inner_smul_right] at hjq
      have hnn := mul_nonneg hμ.le (real_inner_self_nonneg (x := x i - o))
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt htp) hnn)) hjq

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
