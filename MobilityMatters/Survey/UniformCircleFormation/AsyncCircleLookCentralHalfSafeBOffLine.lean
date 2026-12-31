module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfCrossZero
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfChord
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfParallel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfAnglePos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfEqOfAngle
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCbrfLine

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix, a safe fresh Look (case-B chord from off the line is safe)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.5, pp. 59–63.
Piece of task #2416 (`centralHalf_inv_safe_core`), one case of `halfDiskMoves`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.5, collision freedom | `centralHalf_safe_caseB_offline` | PROVED |

Proof (helpers `cbo_*`: the geometric ones apply lemmas of `Shared/`, such as `cbo_line`,
`cbo_antiFoot` and `cbo_seg_cross` from `Shared/DupCbrfLine.lean`; small algebraic ones are local). The anchor `e` spans the principal line (`w = e - o`), every robot
lies on the closed side of the principal direction `v`, and along the chord from the off-line
`x i` to `antiFoot e` the angle from `w` strictly decreases (`cbo_chord`). An interior chord point
on another path gives a robot (class 1, or the start of a class-4 chord) closer in angle than the
theta-minimal `x i`, or two theta-minimal robots for one anchor (class 4, which coincide), or a
point on the line (classes 3, 4). A class-2 path (a segment in `SED/3`) reaching the open sector
meets the ray of `x i` (intermediate value theorem on the angle), and the ray clause then makes
its robot co-radial with `x i`. A class-5 turn cannot coexist with the case-B mover: its clause
K1 puts a non-`SEC` robot on the ray of `e` (angle `0`) or `x i` on the line. The endpoint
`antiFoot e` is handled by the ray clause against the anchor `e`'s singleton path.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers (local algebra, and applications of lemmas of `Shared/`) -/

/-- Scaling the second argument of `cross` by the real scalar `c` scales the value of
`cross w v` by the same `c`. No hypothesis on `w`, `v` or `c` is needed. -/
private theorem cbo_cross_smul (w v : P) (c : ℝ) : cross w (c • v) = c * cross w v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scaling the first argument of `cross` by the real scalar `c` scales the value of
`cross w v` by the same `c`. No hypothesis on `w`, `v` or `c` is needed. -/
private theorem cbo_cross_smul_left (w v : P) (c : ℝ) : cross (c • w) v = c * cross w v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scaling the second argument of `dot` by the real scalar `c` scales the value of
`dot w v` by the same `c`. No hypothesis on `w`, `v` or `c` is needed. -/
private theorem cbo_dot_smul (w v : P) (c : ℝ) : dot w (c • v) = c * dot w v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

/-- A vector is parallel to itself, so `cross w w` vanishes. No hypothesis on `w` is needed. -/
private theorem cbo_cross_self (w : P) : cross w w = 0 := by
  simp only [cross]; ring

/-- Negating the first argument of `cross` negates its value. No hypothesis on `w` or `v`
is needed. -/
private theorem cbo_cross_neg_left (w v : P) : cross (-w) v = -cross w v := by
  simp only [cross, PiLp.neg_apply]; ring

/-- Negating the second argument of `cross` negates its value. No hypothesis on `w` or `v`
is needed. -/
private theorem cbo_cross_neg_right (w v : P) : cross w (-v) = -cross w v := by
  simp only [cross, PiLp.neg_apply]; ring

/-- `cross` is additive in its second argument, so it distributes over the difference
`a - b` of the second argument. No hypothesis on `w`, `a` or `b` is needed. -/
private theorem cbo_cross_sub (w a b : P) : cross w (a - b) = cross w a - cross w b := by
  simp only [cross, PiLp.sub_apply]; ring

/-- `dot` is additive in its second argument, so it distributes over the difference
`a - b` of the second argument. No hypothesis on `w`, `a` or `b` is needed. -/
private theorem cbo_dot_sub (w a b : P) : dot w (a - b) = dot w a - dot w b := by
  simp only [dot, PiLp.sub_apply]; ring

/-- Thin application of the shared `ucf_cross_zero` (Shared/CbrfCrossZero.lean). -/
private theorem cbo_cross_zero (w : P) : cross w 0 = 0 := ucf_cross_zero w


/-- Under `hw : w ≠ 0`, the self-dot product `dot w w` is strictly positive. -/
private theorem cbo_dot_pos {w : P} (hw : w ≠ 0) : 0 < dot w w := by
  rw [← ucf_norm_sq]; exact pow_pos (norm_pos_iff.2 hw) 2

/-- Thin application of the shared `ucf_parallel` (Shared/CbrfParallel.lean). -/
private theorem cbo_parallel {u X : P} (hu : u ≠ 0) (h : cross u X = 0) :
    X = (dot u X / dot u u) • u := ucf_parallel hu h

/-- Thin application of the shared `ucf_angle_pos` (Shared/CbrfAnglePos.lean). -/
private theorem cbo_angle_pos {w v : P} (hc : cross w v ≠ 0) :
    0 < InnerProductGeometry.angle w v := ucf_angle_pos hc

/-- If `hw : w ≠ 0`, `hr : 0 < r` and `h : v = r • w`, then `v` lies on the same ray
from the origin as `w`, so the angle from `w` to `v` is `0`. -/
private theorem cbo_angle_zero {w v : P} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (h : v = r • w) :
    InnerProductGeometry.angle w v = 0 := by
  rw [h, InnerProductGeometry.angle_smul_right_of_pos _ _ hr, InnerProductGeometry.angle_self hw]

/-- Thin application of the shared `ucf_eq_of_angle` (Shared/CbrfEqOfAngle.lean). -/
private theorem cbo_eq_of_angle {w p q : P} (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : 0 < cross w p * cross w q)
    (h : InnerProductGeometry.angle w p = InnerProductGeometry.angle w q) :
    ‖q‖ • p = ‖p‖ • q := ucf_eq_of_angle hw hp hq hs h

/-- Thin application of the shared `ucf_chord` (Shared/CbrfChord.lean). -/
private theorem cbo_chord {o p A q w : P} {k : ℝ} (hw : w ≠ 0) (hk : 0 < k) (hA : A - o = k • w)
    (hp : cross w (p - o) ≠ 0) (hq : q ∈ segment ℝ p A) :
    q = p ∨ q = A ∨ (0 < cross w (q - o) * cross w (p - o) ∧
      InnerProductGeometry.angle w (q - o) < InnerProductGeometry.angle w (p - o)) :=
  ucf_chord hw hk hA hp hq

/-- Thin application of the shared `ucf_line` (Shared/DupCbrfLine.lean). -/
private theorem cbo_line {w z : P} (hw : w ≠ 0) (hz : ‖z‖ = ‖w‖) (h : cross w z = 0) :
    z = w ∨ z = -w := ucf_line hw hz h

/-- Thin application of the shared `ucf_antiFoot` (Shared/DupCbrfLine.lean). -/
private theorem cbo_antiFoot {S : Finset P} {e o : P} (ho : center S = o) (he : OnSEC S e)
    (hR : 0 < radius S) : antiFoot S e - o = (1 / 3 : ℝ) • (e - o) := ucf_antiFoot ho he hR

/-- Thin application of the shared `ucf_seg_cross` (Shared/DupCbrfLine.lean). -/
private theorem cbo_seg_cross {o a b q w : P} (hq : q ∈ segment ℝ a b)
    (ha : cross w (a - o) = 0) (hb : cross w (b - o) = 0) : cross w (q - o) = 0 :=
  ucf_seg_cross hq ha hb

/-! ## The core argument, on the static data -/

private theorem cbo_core {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {o : P}
    (ho : center S = o) (hmemS : ∀ k, x k ∈ S) (hmem : ∀ j, x j ∈ p j)
    (hseg : ∀ j, ∃ d, p j = segment ℝ (x j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (p i) (p j)) (hR : 0 < radius S)
    (hne : ∀ i q, q ∈ p i → q ≠ o) {a b : Fin n} (hab : Antipodal S (x a) (x b))
    (hpa : p a = {x a}) (hpb : p b = {x b})
    (hray : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
        SameRay ℝ (q - o) (q' - o) →
          (SameRay ℝ (x i - o) (q - o) ∨
            ∃ e, CentralHalfCaseBCore S x p (x a - o) i e ∧ q = antiFoot S e) ∧
          (SameRay ℝ (x j - o) (q' - o) ∨
            ∃ e, CentralHalfCaseBCore S x p (x a - o) j e ∧ q' = antiFoot S e))
    (hcls : ∀ i, p i = {x i} ∨
        (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ p i ⊆ {q | InSED3 S q}) ∨
        (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
          p i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
          ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
        (∃ e, CentralHalfCaseBCore S x p (x a - o) i e) ∨
        (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
          ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
              ¬ SameRay ℝ (x k - o) (x i - o)) ∨
            ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
              ∀ q ∈ p k, cross (x a - o) (q - o) = 0)))
    {v : P} (hv : IsPrincipalDir S v) {e : P} (heS' : e ∈ S) (hve : cross v (e - o) = 0)
    (heS : OnSEC S e) {i : Fin n} (hxe : x i ≠ e)
    (hmin : ∀ z ∈ S, z ≠ e → theta S e (x i) ≤ theta S e z)
    (htie : ∀ z ∈ S, z ≠ e → theta S e z = theta S e (x i) → dist (x i) o ≤ dist z o)
    (hline : cross v (x i - o) ≠ 0) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (x i) (antiFoot S e)) (p j) := by
  intro j hij
  -- basic facts
  have hxo : ∀ k, x k ≠ o := fun k => hne k (x k) (hmem k)
  have hinj : ∀ k l, k ≠ l → x k ≠ x l := fun k l hkl h =>
    Set.disjoint_left.1 (hD k l hkl) (hmem k) (by rw [h]; exact hmem l)
  have hRn : ∀ z, OnSEC S z → ‖z - o‖ = radius S := fun z hz => by
    rw [← dist_eq_norm, ← ho]; exact hz
  obtain ⟨w, hwe⟩ : ∃ w, e - o = w := ⟨_, rfl⟩
  have hwn : ‖w‖ = radius S := by rw [← hwe]; exact hRn e heS
  have hw : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hwn; linarith
  have hth : ∀ z, theta S e z = InnerProductGeometry.angle w (z - o) := by
    intro z; subst hwe; subst ho; rfl
  have hAF : ∀ z, ∃ c : ℝ, antiFoot S z - o = c • (z - o) := fun z =>
    ⟨radius S / 3 / dist z (center S), by rw [← ho]; unfold antiFoot; rw [add_sub_cancel_left]⟩
  -- the principal line
  have hu : ‖x a - o‖ = radius S := hRn _ hab.1
  have hb : x b - o = -(x a - o) := by
    have h := hab.2.2; rw [ho] at h; rw [h, neg_neg]
  obtain ⟨hv0, hvS⟩ := hv
  have hcvu : cross v (x a - o) = 0 := by
    have h1 := hvS _ (hmemS a); have h2 := hvS _ (hmemS b)
    rw [ho, hb, cbo_cross_neg_right] at h2; rw [ho] at h1; linarith
  have hvw0 : cross v w = 0 := by rw [← hwe]; exact hve
  obtain ⟨tv, htv⟩ : ∃ tv : ℝ, w = tv • v := ⟨_, cbo_parallel hv0 hvw0⟩
  have htv0 : tv ≠ 0 := by rintro rfl; rw [zero_smul] at htv; exact hw htv
  have hvw : ∀ z, cross w z = tv * cross v z := fun z => by rw [htv, cbo_cross_smul_left]
  have hcwu : cross w (x a - o) = 0 := by rw [hvw, hcvu, mul_zero]
  have hanch := cbo_line hw (hu.trans hwn.symm) hcwu
  have hpm : ∀ z, cross (x a - o) z = 0 ↔ cross w z = 0 := by
    intro z
    rcases hanch with h | h
    · rw [h]
    · rw [h, cbo_cross_neg_left, neg_eq_zero]
  obtain ⟨ea, eb, hea, heb, hpea⟩ :
      ∃ ea eb : Fin n, x ea = e ∧ x eb - o = -w ∧ p ea = {x ea} := by
    rcases hanch with h | h
    · refine ⟨a, b, sub_left_injective (h.trans hwe.symm), by rw [hb, h], hpa⟩
    · refine ⟨b, a, sub_left_injective ((hb.trans (by rw [h, neg_neg])).trans hwe.symm), h, hpb⟩
  -- every robot is on the closed side of `v`
  have hside : ∀ k, cross w (x k - o) ≠ 0 → 0 < cross w (x k - o) * cross w (x i - o) := by
    intro k hk
    have h1 := hvS _ (hmemS k); have h2 := hvS _ (hmemS i)
    rw [ho] at h1 h2
    rw [hvw] at hk; rw [hvw, hvw]
    have hk' : cross v (x k - o) ≠ 0 := right_ne_zero_of_mul hk
    have a1 := lt_of_le_of_ne h1 hk'
    have a2 := lt_of_le_of_ne h2 hline
    have ht2 : 0 < tv ^ 2 := lt_of_le_of_ne (sq_nonneg tv) (Ne.symm (pow_ne_zero 2 htv0))
    have h3 : tv * cross v (x k - o) * (tv * cross v (x i - o)) =
        tv ^ 2 * (cross v (x k - o) * cross v (x i - o)) := by ring
    rw [h3]; exact mul_pos ht2 (mul_pos_of_neg_of_neg a1 a2)
  have hcwi : cross w (x i - o) ≠ 0 := by rw [hvw]; exact mul_ne_zero htv0 hline
  have hθi : 0 < InnerProductGeometry.angle w (x i - o) := cbo_angle_pos hcwi
  have hmin' : ∀ k, x k ≠ e →
      InnerProductGeometry.angle w (x i - o) ≤ InnerProductGeometry.angle w (x k - o) :=
    fun k hk => by rw [← hth, ← hth]; exact hmin _ (hmemS k) hk
  have hθ0 : ∀ k, x k ≠ e → ∀ c : ℝ, 0 < c → x k - o = c • w → False := by
    intro k hk c hc h
    have h1 := hmin' k hk
    rw [h, cbo_angle_zero hw hc rfl] at h1
    linarith
  have hlt : ∀ k, x k ≠ e →
      InnerProductGeometry.angle w (x k - o) < InnerProductGeometry.angle w (x i - o) → False :=
    fun k hk h => by linarith [hmin' k hk]
  have hne_e : ∀ z, cross w (z - o) ≠ 0 → z ≠ e := fun z hz h =>
    hz (by rw [h, hwe, cbo_cross_self])
  -- two theta-minimal off-line robots for `e` coincide
  have htwo : ∀ j, j ≠ i → cross w (x j - o) ≠ 0 → theta S e (x j) ≤ theta S e (x i) →
      (theta S e (x i) = theta S e (x j) → dist (x j) o ≤ dist (x i) o) → False := by
    intro j hij hcj h1 h2
    have hxje := hne_e _ hcj
    have h3 := hmin _ (hmemS j) hxje
    have heq : theta S e (x j) = theta S e (x i) := le_antisymm h1 h3
    have hd1 := htie _ (hmemS j) hxje heq
    have hd2 := h2 heq.symm
    rw [hth, hth] at heq
    have hs := hside j hcj
    have h4 := cbo_eq_of_angle hw (sub_ne_zero.2 (hxo i)) (sub_ne_zero.2 (hxo j))
      (by rw [mul_comm]; exact hs) heq.symm
    have hn : ‖x j - o‖ = ‖x i - o‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; linarith
    rw [hn] at h4
    have hpos : ‖x i - o‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hxo i))
    exact hinj i j hij.symm (sub_left_injective (smul_right_injective P hpos h4))
  have hA : antiFoot S e - o = (1 / 3 : ℝ) • w := by rw [cbo_antiFoot ho heS hR, hwe]
  rw [Set.disjoint_left]
  intro q hq hqj
  rcases cbo_chord hw (by norm_num : (0 : ℝ) < 1 / 3) hA hcwi hq with h1 | h1 | ⟨hsd, hang⟩
  · -- the start `x i`
    exact Set.disjoint_left.1 (hD i j hij.symm) (hmem i) (by rw [← h1]; exact hqj)
  · -- the endpoint `antiFoot e`
    subst h1
    have hAo : antiFoot S e - o ≠ 0 := by rw [hA]; exact smul_ne_zero (by norm_num) hw
    by_cases hje : j = ea
    · rw [hje, hpea, Set.mem_singleton_iff, hea] at hqj
      apply hw
      have h3 : (1 / 3 : ℝ) • w - w = 0 := by rw [← hA, hqj, hwe, sub_self]
      have h4 : (1 / 3 : ℝ) • w - w = (-(2 / 3) : ℝ) • w := by module
      rw [h4] at h3
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    · have hsr : SameRay ℝ (x ea - o) (antiFoot S e - o) := by
        rw [hea, hwe, hA]; exact SameRay.sameRay_pos_smul_right w (by norm_num)
      rcases (hray ea j (Ne.symm hje) (x ea) (hmem ea) _ hqj hsr).2 with hs | ⟨e', hB, hAe⟩
      · obtain ⟨r0, hr0, hr⟩ := hs.exists_pos_left (sub_ne_zero.2 (hxo j)) hAo
        rw [hA] at hr
        have hxj : x j - o = (r0⁻¹ * (1 / 3)) • w := by
          rw [← smul_smul, ← hr, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        have hxje : x j ≠ e := by rw [← hea]; exact hinj j ea hje
        exact hθ0 j hxje _ (by positivity) hxj
      · obtain ⟨-, he', hce', hcj', -, hcl'⟩ := hB
        rw [ho] at hce' hcj' hcl'
        rcases cbo_line hw ((hRn e' he').trans hwn.symm) ((hpm _).1 hce') with h' | h'
        · have he'e : e' = e := sub_left_injective (h'.trans hwe.symm)
          rw [he'e] at hcl'
          exact htwo j hij (fun h0 => hcj' ((hpm _).2 h0)) (hcl' i hij.symm hxe).1
            (hcl' i hij.symm hxe).2
        · apply hw
          have hEq : (1 / 3 : ℝ) • w = (1 / 3 : ℝ) • (-w) := by
            rw [← hA, hAe, cbo_antiFoot ho he' hR, h']
          have h3 : (2 / 3 : ℝ) • w = 0 := by
            have h4 : (2 / 3 : ℝ) • w = (1 / 3 : ℝ) • w - (1 / 3 : ℝ) • (-w) := by module
            rw [h4, hEq, sub_self]
          exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  · -- an interior point of the chord
    have hcq : cross w (q - o) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsd; exact lt_irrefl _ hsd
    rcases hcls j with h1 | ⟨hnco, hint, -⟩ | ⟨hl, -, hsub, -⟩ | ⟨e2, hB⟩ | ⟨hl, hin, hK⟩
    · -- class 1: a robot closer in angle than `x i`
      rw [h1, Set.mem_singleton_iff] at hqj
      subst hqj
      exact hlt j (hne_e _ hcq) hang
    · -- class 2: a path in `SED/3` reaching the open sector meets the ray of `x i`
      obtain ⟨d, hd⟩ := hseg j
      have hxje : x j ≠ e := fun h => by
        have h1 : dist (x j) (center S) < radius S / 3 := hint
        rw [h, show dist e (center S) = radius S from heS] at h1; linarith
      have hcj : cross w (x j - o) ≠ 0 := by
        intro h0
        obtain ⟨l, hl⟩ : ∃ l : ℝ, x j - o = l • w := ⟨_, cbo_parallel hw h0⟩
        have hl0 : l ≠ 0 := by
          rintro rfl; rw [zero_smul, sub_eq_zero] at hl; exact hxo j hl
        rcases lt_or_gt_of_ne hl0 with hl1 | hl1
        · apply hnco
          refine ⟨x eb, hmemS eb, fun h => ?_, ?_⟩
          · have h1 : dist (x j) (center S) < radius S / 3 := hint
            have h2 : ‖x eb - o‖ = radius S := by rw [heb, norm_neg, hwn]
            rw [h, ho, dist_eq_norm, h2] at h1; linarith
          · rw [ho, hl, heb, ← neg_smul_neg]
            exact (SameRay.sameRay_pos_smul_right (-w) (neg_pos.2 hl1)).symm
        · apply hnco
          refine ⟨e, heS', hxje, ?_⟩
          rw [ho, hl, hwe]
          exact (SameRay.sameRay_pos_smul_right w hl1).symm
      have hsj := hside j hcj
      have hge := hmin' j hxje
      have hqd : q ∈ segment ℝ (x j) d := by rw [← hd]; exact hqj
      have hjd : x j ∈ segment ℝ (x j) d := left_mem_segment ℝ _ _
      obtain ⟨Y, hY⟩ : ∃ Y : ℝ → P, Y = fun t => (1 - t) • (x j - o) + t • (q - o) := ⟨_, rfl⟩
      have hcY : ∀ t, cross w (Y t) = (1 - t) * cross w (x j - o) + t * cross w (q - o) :=
        fun t => by simp only [hY]; rw [chg_cross_add, cbo_cross_smul, cbo_cross_smul]
      have hYpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cross w (x i - o) * cross w (Y t) := by
        rintro t ⟨ht0, ht1⟩
        rw [hcY]
        have hsq : 0 < cross w (q - o) * cross w (x i - o) := hsd
        rcases ht0.lt_or_eq with ht | ht
        · have h3 : cross w (x i - o) * ((1 - t) * cross w (x j - o) + t * cross w (q - o)) =
              (1 - t) * (cross w (x j - o) * cross w (x i - o)) +
                t * (cross w (q - o) * cross w (x i - o)) := by ring
          rw [h3]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) hsj.le) (mul_pos ht hsq)
        · subst ht
          have h3 : cross w (x i - o) * ((1 - 0) * cross w (x j - o) + 0 * cross w (q - o)) =
              cross w (x j - o) * cross w (x i - o) := by ring
          rw [h3]; exact hsj
      have hY0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t ≠ 0 := fun t ht h0 => by
        have h3 := hYpos t ht
        rw [h0, cbo_cross_zero, mul_zero] at h3
        exact lt_irrefl _ h3
      have hcont : ContinuousOn (fun t => InnerProductGeometry.angle w (Y t)) (Set.Icc 0 1) := by
        intro t ht
        apply ContinuousAt.continuousWithinAt
        have h1 : ContinuousAt (fun y : P × P => InnerProductGeometry.angle y.1 y.2) (w, Y t) :=
          InnerProductGeometry.continuousAt_angle hw (hY0 t ht)
        have h2 : Continuous (fun t : ℝ => (w, Y t)) := by rw [hY]; fun_prop
        exact (h1.comp (f := fun s : ℝ => (w, Y s)) (x := t) h2.continuousAt :)
      have hf0 : (fun t => InnerProductGeometry.angle w (Y t)) 0 =
          InnerProductGeometry.angle w (x j - o) := by
        simp only [hY, sub_zero, one_smul, zero_smul, add_zero]
      have hf1 : (fun t => InnerProductGeometry.angle w (Y t)) 1 =
          InnerProductGeometry.angle w (q - o) := by
        simp only [hY, sub_self, zero_smul, one_smul, zero_add]
      have hmemI : InnerProductGeometry.angle w (x i - o) ∈
          Set.Icc ((fun t => InnerProductGeometry.angle w (Y t)) 1)
            ((fun t => InnerProductGeometry.angle w (Y t)) 0) := by
        rw [hf0, hf1]; exact ⟨hang.le, hge⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont hmemI
      have hft' : InnerProductGeometry.angle w (Y t) = InnerProductGeometry.angle w (x i - o) :=
        hft
      have hzseg : x j + t • (q - x j) ∈ segment ℝ (x j) q := by
        rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
      have hzj : x j + t • (q - x j) ∈ p j := by
        rw [hd]; exact (convex_segment (x j) d).segment_subset hjd hqd hzseg
      have hzY : x j + t • (q - x j) - o = Y t := by simp only [hY]; module
      have hxi0 : x i - o ≠ 0 := sub_ne_zero.2 (hxo i)
      have heqv := cbo_eq_of_angle hw hxi0 (hY0 t ht) (hYpos t ht) hft'.symm
      have hsr' : SameRay ℝ (x i - o) (Y t) :=
        Or.inr (Or.inr ⟨_, _, norm_pos_iff.2 (hY0 t ht), norm_pos_iff.2 hxi0, heqv⟩)
      have hsr : SameRay ℝ (x i - o) (x j + t • (q - x j) - o) := by rw [hzY]; exact hsr'
      rcases (hray i j hij.symm (x i) (hmem i) _ hzj hsr).2 with hs | ⟨e', hB', hze⟩
      · apply hnco
        refine ⟨x i, hmemS i, hinj j i hij, ?_⟩
        rw [ho]
        rw [hzY] at hs
        exact hs.trans hsr'.symm (fun h0 => absurd h0 (hY0 t ht))
      · obtain ⟨-, -, hce', -⟩ := hB'
        rw [ho] at hce'
        obtain ⟨c, hc⟩ := hAF e'
        apply (hYpos t ht).ne'
        rw [← hzY, hze, hc, cbo_cross_smul, (hpm _).1 hce', mul_zero, mul_zero]
    · -- class 3: a radial path on the line
      apply hcq
      have hl' : cross w (x j - o) = 0 := (hpm _).1 hl
      obtain ⟨c, hc⟩ := hAF (x j)
      exact cbo_seg_cross (hsub hqj) hl' (by rw [hc, cbo_cross_smul, hl', mul_zero])
    · -- class 4: another case-B chord
      obtain ⟨-, he2, hce2, hcj, hsub2, hcl2⟩ := hB
      rw [ho] at hce2 hcj hcl2
      have hcj' : cross w (x j - o) ≠ 0 := fun h0 => hcj ((hpm _).2 h0)
      rcases cbo_line hw ((hRn e2 he2).trans hwn.symm) ((hpm _).1 hce2) with h2 | h2
      · have he2e : e2 = e := sub_left_injective (h2.trans hwe.symm)
        rw [he2e] at hcl2
        exact htwo j hij hcj' (hcl2 i hij.symm hxe).1 (hcl2 i hij.symm hxe).2
      · have hA2 := cbo_antiFoot ho he2 hR
        rw [h2] at hA2
        have hcw2 : cross (-w) (x j - o) ≠ 0 := by
          rw [cbo_cross_neg_left]; exact neg_ne_zero.2 hcj'
        rcases cbo_chord (neg_ne_zero.2 hw) (by norm_num : (0 : ℝ) < 1 / 3) hA2 hcw2
            (hsub2 hqj) with h3 | h3 | ⟨-, hang2⟩
        · rw [h3] at hang; exact hlt j (hne_e _ hcj') hang
        · apply hcq
          rw [h3, hA2, cbo_cross_smul, cbo_cross_neg_right, cbo_cross_self, neg_zero, mul_zero]
        · rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_left] at hang2
          exact hlt j (hne_e _ hcj') (by linarith)
    · -- class 5: a pending turn cannot coexist with this case-B mover
      rcases hK with ⟨k, hkl, hkS, hksr⟩ | hall
      · have hkl' := (hpm _).1 hkl
        have hjl' := (hpm _).1 hl
        obtain ⟨lk, hlk⟩ : ∃ l : ℝ, x k - o = l • w := ⟨_, cbo_parallel hw hkl'⟩
        obtain ⟨lj, hlj⟩ : ∃ l : ℝ, x j - o = l • w := ⟨_, cbo_parallel hw hjl'⟩
        have hlk0 : lk ≠ 0 := by
          rintro rfl; rw [zero_smul, sub_eq_zero] at hlk; exact hxo k hlk
        have hlj0 : lj ≠ 0 := by
          rintro rfl; rw [zero_smul, sub_eq_zero] at hlj; exact hxo j hlj
        have hxke : x k ≠ e := fun h => hkS (by rw [h]; exact heS)
        have hxje : x j ≠ e := fun h => by
          have h1 : dist (x j) (center S) ≤ radius S / 3 := hin
          rw [h, show dist e (center S) = radius S from heS] at h1; linarith
        rcases lt_or_gt_of_ne hlk0 with hk | hk
        · rcases lt_or_gt_of_ne hlj0 with hj' | hj'
          · apply hksr
            rw [hlk, hlj]
            exact Or.inr (Or.inr ⟨-lj, -lk, by linarith, by linarith,
              by rw [smul_smul, smul_smul]; congr 1; ring⟩)
          · exact hθ0 j hxje lj hj' hlj
        · exact hθ0 k hxke lk hk hlk
      · exact hcwi ((hpm _).1 (hall i hij.symm).1)

set_option linter.unusedVariables false in
/-- A fresh case-B transfer by a robot off the principal line (a chord to `antiFoot e`) meets no other path. -/
theorem centralHalf_safe_caseB_offline {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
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
    (hline : cross v (r.posAt s i - center (cfgAt r s)) ≠ 0) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) e)) (path s j) := by
  have hinv' := hinv
  dsimp only [CentralHalfInvCore] at hinv'
  obtain ⟨-, -, -, hR, -, -, -, hne, a, b, hab, hpa, hpb, hray, hcls⟩ := hinv'
  simp only [rayPts, Finset.mem_filter] at he
  obtain ⟨heS', hve, -⟩ := he
  have hmemS : ∀ k, r.posAt s k ∈ cfgAt r s := fun k => by
    unfold cfgAt; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact cbo_core (o := center (cfgAt r s)) rfl hmemS hmem hseg hD hR hne hab hpa hpb hray
    (fun k => (hcls k).imp id (Or.imp id (Or.imp id (Or.imp id
      (fun h => ⟨h.1, h.2.1, h.2.2.2.1⟩))))) hv heS' hve heS hxe hmin htie hline

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
