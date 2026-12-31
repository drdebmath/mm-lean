module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChsfRadialParameter
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Cs1Disk

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix, a safe fresh Look (case-B transfer from the line is safe)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.5, pp. 59–63.
Piece of task #2416 (`centralHalf_inv_safe_core`), one case of `halfDiskMoves`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.5, collision freedom | `centralHalf_safe_caseB_online` | PROVED (CONDITIONAL: `CentralHalfInvCore` and disjoint current paths) |

Proof: if `x i` were on the ray opposite to `e`, every robot would be (theta-min with
`θ(e, x i) = π`), so the configuration would be collinear with `rayPts σ = {e}`: case A, excluded.
So `x i` is on the ray of `e`, outside `SED/3`, `antiFoot e` lies on `segment(o, x i)`, and `x i`
is the closest robot of that ray (tie-break; `e` itself is on `SEC`). A point of the fresh segment
on another path gives: class 1/3 a robot of the ray closer than `x i`; class 2 a co-radial robot or a
class-4 chord; class 4 a chord meeting the line only at `antiFoot e'`, so `e'` is on the ray of
`x i` and theta-min of the chord mover fails (or `x i = e'` is on `SEC`, so `x i = e`); class 5 a
robot of ray `σ` in `SED/3` (excluded by the case-B condition) or a turn facing away from `x i`.
Helpers are local copies (prefix `chsbo_`) of those of the sibling case-A radial file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every point of `S` lies in `SED(S)`; an application of the shared `ucf_mem_sed_disk`. -/
private theorem chsbo_disk {S : Finset P} (hr : 0 < radius S) :
    ∀ x ∈ S, dist x (center S) ≤ radius S :=
  ucf_mem_sed_disk hr

/-- A point of `segment(x, o + c • (x - o))` with `0 < c` is a positive multiple of `x - o`,
at most `x - o` itself when `c ≤ 1`. -/
private theorem chsbo_radial_param {o x q : P} {c : ℝ} (hc : 0 < c)
    (hq : q ∈ segment ℝ x (o + c • (x - o))) :
    ∃ μ : ℝ, 0 < μ ∧ (c ≤ 1 → μ ≤ 1) ∧ q - o = μ • (x - o) :=
  ucf_radial_segment_param hc hq

set_option linter.unusedVariables false in
/-- A fresh case-B transfer by a robot on the principal line (a radial move to `antiFoot e`) meets no other path. -/
theorem centralHalf_safe_caseB_online {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s)
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v) {i : Fin n}
    (hnA : ¬ HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hno : ∀ z ∈ rayPts (cfgAt r s) v σ, ¬ InSED3 (cfgAt r s) z)
    {e : P} (he : e ∈ rayPts (cfgAt r s) v σ) (heS : OnSEC (cfgAt r s) e)
    (hxe : r.posAt s i ≠ e)
    (hmin : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e (r.posAt s i) ≤ theta (cfgAt r s) e z)
    (htie : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e z = theta (cfgAt r s) e (r.posAt s i) →
      dist (r.posAt s i) (center (cfgAt r s)) ≤ dist z (center (cfgAt r s)))
    (hline : cross v (r.posAt s i - center (cfgAt r s)) = 0) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) e)) (path s j) := by
  classical
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  have hinv' := hinv
  unfold CentralHalfInvCore at hinv'
  obtain ⟨_, _, _, hR, _, _, _, hnz, a, b, hab, hpa, hpb, hray, hpaths⟩ := hinv'
  have hR' : 0 < radius S := hR
  have hth (p q : P) : theta S p q = InnerProductGeometry.angle (p - o) (q - o) := rfl
  have hxS (k : Fin n) : x k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hnz' (k : Fin n) (q : P) (hq : q ∈ path s k) : q ≠ o := hnz k q hq
  have hne (k : Fin n) : x k - o ≠ 0 := sub_ne_zero.mpr (hnz' k (x k) (hmem k))
  have hdpos (k : Fin n) : 0 < dist (x k) o := dist_pos.mpr (hnz' k (x k) (hmem k))
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := chsbo_disk hR'
  have hdistinct {k l : Fin n} (hkl : k ≠ l) : x k ≠ x l := by
    intro h
    have hl : x k ∈ path s l := by
      rw [h]
      exact hmem l
    exact Set.disjoint_left.mp (hD k l hkl) (hmem k) hl
  have hv0 : v ≠ 0 := hv.1
  have hline' : cross v (x i - o) = 0 := hline
  -- The anchor `e`.
  have he' := he
  unfold rayPts at he'
  obtain ⟨heS', hel0, hes0⟩ := Finset.mem_filter.mp he'
  have hel : cross v (e - o) = 0 := hel0
  have hes : 0 < σ * dot v (e - o) := hes0
  have heR : dist e o = radius S := heS
  have hne_e : e - o ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at heR
    linarith
  -- The principal line is the anchor line.
  have hab' : x a - o = -(x b - o) := hab.2.2
  have hca : cross v (x a - o) = 0 := by
    have h1 : cross v (x a - o) ≤ 0 := hv.2 (x a) (hxS a)
    have h2 : cross v (x b - o) ≤ 0 := hv.2 (x b) (hxS b)
    have hb : x b - o = -(x a - o) := by rw [hab', neg_neg]
    rw [hb, ch4_cross_neg_right] at h2
    linarith
  obtain ⟨ta, hta⟩ := ch4_parallel hv0 hca
  have hlu (z : P) (hz : cross v z = 0) : cross (x a - o) z = 0 := by
    rw [hta, ch4_cross_smul_left, hz, mul_zero]
  -- `x i` is a multiple of `e - o`.
  obtain ⟨te, hte⟩ := ch4_parallel hv0 hel
  have hcei : cross (e - o) (x i - o) = 0 := by
    rw [hte, ch4_cross_smul_left, hline', mul_zero]
  obtain ⟨t, ht⟩ := ch4_parallel hne_e hcei
  have htp : 0 < t := by
    by_contra htn
    have ht0 : t ≠ 0 := by
      intro h0
      exact hne i (by rw [ht, h0, zero_smul])
    have htneg : t < 0 := lt_of_le_of_ne (not_lt.mp htn) ht0
    have hθi : theta S e (x i) = Real.pi := by
      rw [hth, ht, InnerProductGeometry.angle_smul_right_of_neg _ _ htneg,
        InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hne_e, sub_zero]
    have hopp : ∀ z ∈ S, z ≠ e → ∃ ρ : ℝ, ρ < 0 ∧ z - o = ρ • (e - o) := by
      intro z hz hze
      have h1 : theta S e (x i) ≤ theta S e z := hmin z hz hze
      rw [hθi, hth] at h1
      have h2 : InnerProductGeometry.angle (e - o) (z - o) = Real.pi :=
        le_antisymm (InnerProductGeometry.angle_le_pi _ _) h1
      obtain ⟨_, ρ, hρ, hz'⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h2
      exact ⟨ρ, hρ, hz'⟩
    apply hnA
    unfold HalfCaseA
    refine ⟨fun z hz => ?_, σ, hσ, ?_⟩
    · change cross v (z - o) = 0
      rcases eq_or_ne z e with hze | hze
      · rw [hze]
        exact hel
      · obtain ⟨ρ, _, hzρ⟩ := hopp z hz hze
        rw [hzρ, ch4_cross_smul_right, hel, mul_zero]
    · have hsub : rayPts S v σ ⊆ {e} := by
        intro z hz
        have hz' := hz
        unfold rayPts at hz'
        obtain ⟨hzS, _, hzs0⟩ := Finset.mem_filter.mp hz'
        have hzs : 0 < σ * dot v (z - o) := hzs0
        rw [Finset.mem_singleton]
        by_contra hze
        obtain ⟨ρ, hρ, hzρ⟩ := hopp z hzS hze
        rw [hzρ, ch4_dot_smul_right] at hzs
        nlinarith [mul_neg_of_neg_of_pos hρ hes]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (by rw [Finset.card_singleton]; norm_num)
  -- `x i` is on the ray of `e`.
  have hθi : theta S e (x i) = 0 := by
    rw [hth, ht, InnerProductGeometry.angle_smul_right_of_pos _ _ htp,
      InnerProductGeometry.angle_self hne_e]
  have hiray : 0 < σ * dot v (x i - o) := by
    rw [ht, ch4_dot_smul_right]
    nlinarith [mul_pos htp hes]
  have hiR : x i ∈ rayPts S v σ := by
    unfold rayPts
    exact Finset.mem_filter.mpr ⟨hxS i, hline', hiray⟩
  have hout : ¬ dist (x i) o ≤ radius S / 3 := hno (x i) hiR
  have hdi : dist (x i) o = t * radius S := by
    rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs, abs_of_pos htp, ← dist_eq_norm, heR]
  have ht3 : 1 ≤ 3 * t := by
    rw [hdi] at hout
    nlinarith
  -- The anti-footprint of `e` on the segment from `o` to `x i`.
  have hAF : antiFoot S e = o + (1 / (3 * t)) • (x i - o) := by
    have h1 : antiFoot S e = o + (radius S / 3 / dist e o) • (e - o) := rfl
    rw [h1, ht, smul_smul, heR]
    congr 2
    field_simp
  have hc : 0 < 1 / (3 * t) := by positivity
  have hc1 : 1 / (3 * t) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact ht3
  -- `x i` is the closest robot of its ray.
  have hclose (k : Fin n) (hki : k ≠ i) (l : ℝ) (hl : 0 < l) (hk : x k - o = l • (x i - o)) :
      dist (x i) o ≤ dist (x k) o := by
    by_cases hke : x k = e
    · rw [hke, heR]
      exact hdisk _ (hxS i)
    · have hθk : theta S e (x k) = 0 := by
        rw [hth, hk, ht, smul_smul,
          InnerProductGeometry.angle_smul_right_of_pos _ _ (mul_pos hl htp),
          InnerProductGeometry.angle_self hne_e]
      exact htie (x k) (hxS k) hke (hθk.trans hθi.symm)
  -- A point of `SEC` on the ray of `x i` is `e`.
  have hSEC (y : P) (hy : dist y o = radius S) (l : ℝ) (hl : 0 < l) (hyl : y - o = l • (x i - o)) :
      y = e := by
    have hy' : y - o = (l * t) • (e - o) := by rw [hyl, ht, smul_smul]
    have hd : dist y o = (l * t) * radius S := by
      rw [dist_eq_norm, hy', norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hl htp),
        ← dist_eq_norm, heR]
    have h0 : (l * t - 1) * radius S = 0 := by
      rw [hy] at hd
      linarith
    have h1 : l * t = 1 := by
      have := (mul_eq_zero.mp h0).resolve_right hR'.ne'
      linarith
    exact sub_left_injective (show y - o = e - o by rw [hy', h1, one_smul])
  intro j hji
  refine Set.disjoint_left.mpr ?_
  intro q hq hqj
  have hq' : q ∈ segment ℝ (x i) (o + (1 / (3 * t)) • (x i - o)) := by
    rw [← hAF]
    exact hq
  obtain ⟨μ, hμ, hμ1, hqμ⟩ := chsbo_radial_param (o := o) hc hq'
  have hqi_ne : q ≠ x i := by
    intro h
    rw [h] at hqj
    exact Set.disjoint_left.mp (hD i j hji.symm) (hmem i) hqj
  have hμlt : μ < 1 := by
    refine lt_of_le_of_ne (hμ1 hc1) (fun h => hqi_ne ?_)
    rw [h, one_smul] at hqμ
    exact sub_left_injective hqμ
  have hlui : cross (x a - o) (x i - o) = 0 := hlu _ hline'
  have hqc : cross (x a - o) (q - o) = 0 := by
    rw [hqμ, ch4_cross_smul_right, hlui, mul_zero]
  -- Class 4 (and class 2 meeting a chord): impossible.
  have hcase4 (e' : P) (hB : CentralHalfCaseBCore S x (path s) (x a - o) j e') : False := by
    obtain ⟨_, he'R0, he'l0, hjl0, hsubB, hminB⟩ := hB
    have he'R : dist e' o = radius S := he'R0
    have he'l : cross (x a - o) (e' - o) = 0 := he'l0
    have hjl : cross (x a - o) (x j - o) ≠ 0 := hjl0
    have hAo : antiFoot S e' - o = (1 / 3 : ℝ) • (e' - o) := by
      have h1 : antiFoot S e' = o + (radius S / 3 / dist e' o) • (e' - o) := rfl
      rw [h1, add_sub_cancel_left, he'R]
      congr 1
      field_simp
    obtain ⟨τ, _, _, hτ⟩ := ch4_seg_combo (o := o) (hsubB hqj)
    have hcA : cross (x a - o) (antiFoot S e' - o) = 0 := by
      rw [hAo, ch4_cross_smul_right, he'l, mul_zero]
    have hsum : cross (x a - o) (q - o) =
        (1 - τ) * cross (x a - o) (x j - o) + τ * cross (x a - o) (antiFoot S e' - o) := by
      rw [hτ, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right]
    rw [hqc, hcA, mul_zero, add_zero] at hsum
    have hτ1 : 1 - τ = 0 := (mul_eq_zero.mp hsum.symm).resolve_right hjl
    have hqe' : q - o = (1 / 3 : ℝ) • (e' - o) := by
      rw [hτ, hτ1, zero_smul, zero_add, show τ = 1 by linarith, one_smul, hAo]
    have he'i : e' - o = (3 * μ) • (x i - o) := by
      calc e' - o = (3 : ℝ) • ((1 / 3 : ℝ) • (e' - o)) := by
            rw [smul_smul]; norm_num
        _ = (3 : ℝ) • (μ • (x i - o)) := by rw [← hqe', hqμ]
        _ = (3 * μ) • (x i - o) := by rw [smul_smul]
    by_cases hie : x i = e'
    · apply hxe
      exact hSEC (x i) (by rw [hie]; exact he'R) 1 one_pos (by rw [one_smul])
    · have h0 : theta S e' (x i) = 0 := by
        rw [hth, he'i, InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
          InnerProductGeometry.angle_self (hne i)]
      have hm : theta S e' (x j) ≤ theta S e' (x i) := (hminB i hji.symm hie).1
      rw [h0] at hm
      have hj0 : InnerProductGeometry.angle (e' - o) (x j - o) = 0 :=
        le_antisymm hm (InnerProductGeometry.angle_nonneg _ _)
      obtain ⟨_, ρ, _, hjρ⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hj0
      apply hjl
      rw [hjρ, ch4_cross_smul_right, he'l, mul_zero]
  have hsr : SameRay ℝ (q - o) (x i - o) := by
    rw [hqμ]
    exact ch4_sameRay_smul _ hμ
  rcases hpaths j with h1 | ⟨hco, _, _⟩ | ⟨_, _, hsub, hjcl⟩ | ⟨e', he''⟩ |
    ⟨hcl5, hjin, _, _, z, _, hθz, hsub, _⟩
  · -- Class 1: a robot of the ray closer than `x i`.
    have hqe : q = x j := by
      rw [h1] at hqj
      exact hqj
    have hxj : x j - o = μ • (x i - o) := by rw [← hqe]; exact hqμ
    have hle := hclose j hji μ hμ hxj
    have hnj : dist (x j) o = μ * dist (x i) o := by
      rw [dist_eq_norm, dist_eq_norm, hxj, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    rw [hnj] at hle
    nlinarith [hdpos i]
  · -- Class 2: co-radial with `x i`, or a class-4 chord.
    obtain ⟨hJ, _⟩ := hray j i hji q hqj (x i) (hmem i) hsr
    rcases hJ with hJ | ⟨e', hB, _⟩
    · apply hco
      refine ⟨x i, hxS i, hdistinct hji, ?_⟩
      exact hJ.trans hsr (fun h => absurd (sub_eq_zero.mp h) (hnz' j q hqj))
    · exact hcase4 e' hB
  · -- Class 3: a radial transfer on the ray of `x i`, from closer than `x i`.
    have hcj : 0 < radius S / 3 / dist (x j) o :=
      div_pos (div_pos hR' (by norm_num)) (hdpos j)
    obtain ⟨μ', hμ', _, hqμ'⟩ := chsbo_radial_param (o := o) hcj (hsub hqj)
    have hmul : μ' • (x j - o) = μ • (x i - o) := by rw [← hqμ', hqμ]
    have hxj : x j - o = (μ / μ') • (x i - o) := by
      calc x j - o = (1 / μ') • (μ' • (x j - o)) := by
            rw [smul_smul, one_div, inv_mul_cancel₀ hμ'.ne', one_smul]
        _ = (1 / μ') • (μ • (x i - o)) := by rw [hmul]
        _ = (μ / μ') • (x i - o) := by rw [smul_smul]; congr 1; ring
    have hpos : 0 < μ / μ' := div_pos hμ hμ'
    have hle := hclose j hji _ hpos hxj
    have hsame : SameRay ℝ (x i - o) (x j - o) := by
      rw [hxj]
      exact (ch4_sameRay_smul (x i - o) hpos).symm
    have hlt : dist (x j) o < dist (x i) o := hjcl i hji.symm hsame
    linarith
  · exact hcase4 e' he''
  · -- Class 5: a pending turn on the line.
    obtain ⟨ti, hti⟩ := ch4_parallel (hne a) hlui
    have hcl5' : cross (x a - o) (x j - o) = 0 := hcl5
    have hij : cross (x i - o) (x j - o) = 0 := by
      rw [hti, ch4_cross_smul_left, hcl5', mul_zero]
    obtain ⟨t5, ht5⟩ := ch4_parallel (hne i) hij
    by_cases ht5p : 0 < t5
    · -- `x j` would be a robot of ray `σ` in `SED/3`.
      have hjR : x j ∈ rayPts S v σ := by
        unfold rayPts
        refine Finset.mem_filter.mpr ⟨hxS j, ?_, ?_⟩
        · change cross v (x j - o) = 0
          rw [ht5, ch4_cross_smul_right, hline', mul_zero]
        · change 0 < σ * dot v (x j - o)
          rw [ht5, ch4_dot_smul_right]
          nlinarith [mul_pos ht5p hiray]
      exact hno (x j) hjR hjin
    · -- The turn of `x j` (on the opposite ray) faces away from `x i`.
      have hθj : InnerProductGeometry.angle (x j - o) (z - o) = Real.pi / 3 := hθz
      have hjq := ch4_turn_seg_inner (hne j) hθj (hsub hqj)
      rw [ht5, hqμ, real_inner_smul_left, real_inner_smul_right] at hjq
      have hnn := mul_nonneg hμ.le (real_inner_self_nonneg (x := x i - o))
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht5p) hnn)) hjq

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
